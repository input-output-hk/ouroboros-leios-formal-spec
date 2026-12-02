## Leios.Protocol

This module defines the following building blocks shared by the Leios
variants:

- the protocol state `LeiosState` and its operations,
- header and body validation,
- the state update on receiving headers and bodies (`_↑_`), and
- the channel types (`Types`), including the voting interface.
<!--
```agda
{-# OPTIONS --safe #-}
```
-->
```agda
open import Leios.Abstract
open import Leios.Config
open import Leios.FFD
open import Leios.Prelude hiding (id; _⊗_)
open import Leios.SpecStructure

open import CategoricalCrypto hiding (_∘_; id)

open import Network.BasicBroadcast using (NetworkT)

module Leios.Protocol
  (⋯           : SpecStructure) (open SpecStructure ⋯)
  (SlotUpkeep  : Type         )
  (StageUpkeep : Type         ) where

open BaseAbstract B' using (VTy; initSlot)
open GenFFD
```
High level structure:
<pre>
                                       Linear Leios
                                       /         |
+-------------------------------------+          |
| Header Diffusion     Body Diffusion |          |
+-------------------------------------+       Base Protocol
                                       \      /
                                       Network
</pre>
```agda
data LeiosInput : Type where
  INIT     : VTy → LeiosInput
  SUBMIT   : EndorserBlock ⊎ List Tx → LeiosInput
  FFD-OUT  : List (FFDAbstract.Header ffdAbstract ⊎ FFDAbstract.Body ffdAbstract) → LeiosInput
  SLOT     : LeiosInput
  FTCH-LDG : LeiosInput

data LeiosOutput : Type where
  FTCH-LDG : List Tx → LeiosOutput
  FFD-IN   : FFDAbstract.Input ffdAbstract → LeiosOutput
  EMPTY    : LeiosOutput

Block = RankingBlock ⊎ EndorserBlock

record LeiosState : Type where
  field V            : VTy
        SD           : StakeDistr
        {- RBs: the party's base chain, oldest first.  The list grows at the
           back, so `last RBs` is the tip and `take` keeps a prefix towards
           genesis.  This is the order `Blockchain.Safety` requires, since it
           compares chains with `prune k = take (length ∸ k)` under the list
           prefix order, and the order `Ledger` needs to replay transactions. -}
        RBs          : List RankingBlock
        ToPropose    : List Tx
        {- EBs': EBs together with the slot in which we received them -}
        EBs'         : List (ℕ × EndorserBlock)
        VotedEBs     : List Hash
        slot         : ℕ
        Upkeep       : List SlotUpkeep
        {- proposedEB: the EB this party diffused in the current slot, if any -}
        proposedEB   : Maybe Hash
        Upkeep-Stage : ℙ StageUpkeep
        {- PendingQuery: the certificate query awaiting an answer, if any -}
        PendingQuery : Maybe EBRef
        PubKeys      : List PubKey
        {- Successful validation answers, keyed by EB and selected chain.
           The protocol adapter is the only writer in a connected node. -}
        Validated    : List (EBRef × List Hash)

  -- An empty chain has a dummy tip that announces no EB.
  currentRB : RankingBlock
  currentRB = maybe (λ x → x) (record { txsOrEbCert = inj₁ [] ; announcedEB = nothing })
                (L.last RBs)

  validationContext : List Hash
  validationContext = L.map hash RBs

  validityChecked : EndorserBlock → Type
  validityChecked eb = (getEBRef eb , validationContext) ∈ˡ Validated

  EBs : List EndorserBlock
  EBs = map proj₂ EBs'

  lookupEB : EBRef → Maybe EndorserBlock
  lookupEB r = find (λ b → getEBRef b ≟ r) EBs

  lookupTxs : EndorserBlock → List Tx
  lookupTxs eb = let open EndorserBlockOSig eb in txs

  -- Certificates name the announcing RB, whose announcement names the EB.
  lookupTxsC : Hash → List Tx
  lookupTxsC rbRef =
    case find (λ rb → hash rb ≟ rbRef) RBs of λ where
      nothing → []
      (just rb) →
        case RankingBlock.announcedEB rb of λ where
          nothing      → []
          (just ebRef) → maybe lookupTxs [] (lookupEB ebRef)

  Ledger : List Tx
  Ledger = flip L.concatMap RBs λ rb → case RankingBlock.txsOrEbCert rb of λ where
    (inj₁ txs) → txs
    (inj₂ ebCert) → lookupTxsC (getCertRef ebCert)

  hasRB : RankingBlock → Type
  hasRB = _∈ RBs

  hasTx : Tx → Type
  hasTx = _∈ Ledger

  needsUpkeep : SlotUpkeep → Type
  needsUpkeep = _∉ˡ Upkeep

  hasUpkeep : SlotUpkeep → Type
  hasUpkeep = _∈ˡ Upkeep

  needs : ∀ {u l} → Upkeep ≡ l → u ∉ˡ l → needsUpkeep u
  needs {u} eq n = subst (u ∉ˡ_) (sym eq) n

  has : ∀ {u l} → Upkeep ≡ l → u ∈ˡ l → hasUpkeep u
  has {u} eq h = subst (u ∈ˡ_) (sym eq) h

  needsUpkeep-Stage : StageUpkeep → Set
  needsUpkeep-Stage = _∉ Upkeep-Stage

  Dec-needsUpkeep-Stage : ∀ {u : StageUpkeep} → ⦃ DecEq StageUpkeep ⦄ → needsUpkeep-Stage u ⁇
  Dec-needsUpkeep-Stage {u} .dec = ¬? (u ∈? Upkeep-Stage)

addUpkeep : LeiosState → SlotUpkeep → LeiosState
addUpkeep s u = let open LeiosState s in record s { Upkeep = u ∷ Upkeep }
{-# INJECTIVE_FOR_INFERENCE addUpkeep #-}

addUpkeep-Stage : LeiosState → StageUpkeep → LeiosState
addUpkeep-Stage s u = let open LeiosState s in record s { Upkeep-Stage = Upkeep-Stage ∪ ❴ u ❵ }

initLeiosState : VTy → StakeDistr → List PubKey → LeiosState
initLeiosState V SD pks = record
  { V            = V
  ; SD           = SD
  ; RBs          = []
  ; ToPropose    = []
  ; EBs'         = []
  ; VotedEBs     = []
  ; slot         = initSlot V
  ; Upkeep       = []
  ; proposedEB   = nothing
  ; Upkeep-Stage = ∅
  ; PendingQuery = nothing
  ; PubKeys      = pks
  ; Validated    = []
  }

stake' : PoolID → LeiosState → ℕ
stake' pid record { SD = SD } = TotalMap.lookup SD pid

stake'' : PubKey → LeiosState → ℕ
stake'' pk = stake' (poolID pk)

stake : LeiosState → ℕ
stake = stake' id

lookupPubKeyAndStake : ∀ {B} → ⦃ _ : IsBlock B ⦄ → LeiosState → B → Maybe (PubKey × ℕ)
lookupPubKeyAndStake s b =
  L.head $
    L.map (λ pk → (pk , stake'' pk s)) $
      L.filter (λ pk → producerID b ≟ poolID pk) (LeiosState.PubKeys s)

module _ (s : LeiosState)  where

  record ebValid (eb : EndorserBlock) (pk : PubKey) (st : ℕ) : Type where
    field lotteryPfValid : verify pk (slotNumber eb) st (lotteryPf eb)
          signatureValid : verifySig pk (signature eb)
    -- TODO
    -- ibRefsValid : ?
    -- ebRefsValid : ?

  ebValid? : (eb : EndorserBlock) (pk : PubKey) (st : ℕ) → Dec (ebValid eb pk st)
  ebValid? h pk st
    with verify? pk (slotNumber h) st (lotteryPf h)
  ... | no ¬p = no (¬p ∘ ebValid.lotteryPfValid)
  ... | yes p
    with verifySig? pk (signature h)
  ... | yes q = yes (record { lotteryPfValid = p ; signatureValid = q })
  ... | no ¬q = no (¬q ∘ ebValid.signatureValid)

  -- TODO
  record vsValid (vs : List Vote) : Type where

  vsValid? : (vs : List Vote) → Dec (vsValid vs)
  vsValid? _ = yes record {}

  headerValid : Header → Type
  headerValid (ebHeader h)
    with lookupPubKeyAndStake s h
  ... | just (pk , pid) = ebValid h pk (stake'' pk s)
  ... | nothing = ⊥
  headerValid (vtHeader h) = vsValid h

  headerValid? : (h : Header) → Dec (headerValid h)
  headerValid? (ebHeader h)
    with lookupPubKeyAndStake s h
  ... | just (pk , pid) = ebValid? h pk (stake'' pk s)
  ... | nothing = no λ x → x
  headerValid? (vtHeader h) = vsValid? h

  bodyValid : Body → Type
  bodyValid _ = ⊤

  bodyValid? : (b : Body) → Dec (bodyValid b)
  bodyValid? _ = yes tt

  opaque
    isValid : Header ⊎ Body → Type
    isValid (inj₁ h) = headerValid h
    isValid (inj₂ b) = bodyValid b

    isValid? : ∀ (x : Header ⊎ Body) → Dec (isValid x)
    isValid? (inj₁ h) = headerValid? h
    isValid? (inj₂ b) = bodyValid? b

module _ (s : LeiosState) (open LeiosState s) where
  upd : Header ⊎ Body → LeiosState
  upd (inj₁ (ebHeader eb)) = record s { EBs' = (slot , eb) ∷ EBs' }
  upd _                    = s

module _ {s s'} (open LeiosState s') where

  upd-preserves-Upkeep : ∀ {x} → LeiosState.Upkeep s ≡ LeiosState.Upkeep s'
                               → LeiosState.Upkeep s ≡ LeiosState.Upkeep (upd s' x)
  upd-preserves-Upkeep {inj₁ (ebHeader x)} refl = refl
  upd-preserves-Upkeep {inj₁ (vtHeader x)} refl = refl
  upd-preserves-Upkeep {inj₂ _} refl            = refl

infix 25 _↑_
_↑_ : LeiosState → List (Header ⊎ Body) → LeiosState
_↑_ = foldr (flip upd)

↑-preserves-Upkeep : ∀ {s x} → LeiosState.Upkeep s ≡ LeiosState.Upkeep (s ↑ x)
↑-preserves-Upkeep {x = []} = refl
↑-preserves-Upkeep {s = s} {x = x ∷ x₁} =
  upd-preserves-Upkeep {s = s} {x = x} (↑-preserves-Upkeep {x = x₁})

module Types (params : Params) (let open Params params) where

  Participant : Type
  Participant = Fin numberOfParties

  NetworkMessage : Type
  NetworkMessage = EndorserBlock ⊎ List Vote ⊎ RankingBlock

  Network : Channel
  Network = simpleChannel (NetworkT numberOfParties NetworkMessage)

  data IOT : Mode → Type where
    SubmitTxs : List Tx → IOT In
    FetchLdgI : IOT In
    FetchLdgO : List Tx → IOT Out

  IO : Channel
  IO = simpleChannel IOT ᵀ

  Adv : Channel
  Adv = I

  module FFDA = FFDAbstract ffdAbstract

  data FFDT : Mode → Type where
    FFD-OUT : List (FFDA.Header ⊎ FFDA.Body) → FFDT Out
    FFD-IN  : FFDA.Input → FFDT In
    SLOT    : FFDT Out
    FTCH    : FFDT Out

  FFD : Channel
  FFD = simpleChannel FFDT ᵀ
```
