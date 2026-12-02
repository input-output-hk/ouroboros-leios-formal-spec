{-# OPTIONS --safe #-}

-- Protocol-level validation adapter. Requests and responses are transitions
-- of the node, not requests manufactured by a trace translator. The core
-- voting rules consume only successful answers for the selected chain.
open import Leios.Prelude hiding (id; _⊗_; _>>=_; return)
open import Leios.Config
open import Leios.SpecStructure
open import Leios.Validation.Functionality
open import CategoricalCrypto hiding (id; _∘_; eval; Trace)
import CategoricalCrypto.Machine.Trace as MT
open import Prelude.Errors
open import Data.Bool using (if_then_else_; _∨_)

module Leios.Linear.WithValidation
  (⋯ : SpecStructure) (let open SpecStructure ⋯)
  (params : Params) ⦃ _ : Show Hash ⦄ where

import Leios.Linear.Trace.Verifier ⋯ params as V
open V using (LeiosState; LinearLeios; Action; getSlot)
open V.Types params
open BaseAbstract B'

-- The sequence of modelled chain hashes is conservative: a different
-- prefix invalidates a cached result even if the tip payload agrees.
-- Protocol parameters and stake are
-- fixed parameters of this machine instance; a new instance starts fresh.
Context = List Hash
Key = EBRef × Context
Submission = EndorserBlock × Context

module Port = Interface Submission Key
open Port public

key : LeiosState → EndorserBlock → Key
key s eb = getEBRef eb , LeiosState.validationContext s

data ReadyF : Mode → Type where
  READY : EndorserBlock → ReadyF In
  CHECK : EBRef → ReadyF In

Ready : Channel
Ready = simpleChannel ReadyF

CoreBelow = (FFD ⊗₀ BaseIO) ⊗₀ V.VotingC
CoreAbove = IO ⊗₀ Adv
Below = (CoreBelow ⊗₀ Ready) ⊗₀ ValIO

record Pending : Type where
  constructor pending
  field request : Key
        action : Maybe Action  -- nothing for a submission acknowledgement
        historical : Bool      -- a diagnostic query may inspect an older context
open Pending

record State : Type where
  constructor state
  field node : LeiosState
        available : List EndorserBlock
        submitted : List Key
        waiting : Maybe Pending
open State public

initial : LeiosState → State
initial s = state (record s { Validated = [] }) [] [] nothing

data Hint : Type where
  core : Action → Hint
  ready : EndorserBlock → Hint
  probe : EBRef → Hint
  answer : Maybe ValidationResult → Hint

Result : Type
Result = String ⊎ (Maybe (Channel.outType (Below ⊗ᵀ CoreAbove)) × State)

recordResult : Key → ValidationResult → LeiosState → LeiosState
recordResult k Valid n = record n { Validated = k ∷ LeiosState.Validated n }
recordResult k _ n = record n
  { Validated = L.filter (λ k′ → ¬? (k′ ≟ k)) (LeiosState.Validated n) }

replyState : State → Key → ValidationResult → State
replyState s k r = record s { node = recordResult k r (node s) ; waiting = nothing }

-- Use the core checker as the executable presentation of its transition
-- relation; each accepted step carries its original derivation.
opaque
  unfolding _⊗₀_

  decode : (i : MT.Input LinearLeios) → Σ[ m ∈ V.TestInput ] V.toRcvType m ≡ i
  decode (inj₁ (inj₁ (inj₁ x))) = inj₁ x , refl
  decode (inj₁ (inj₁ (inj₂ x))) = inj₂ (inj₁ x) , refl
  decode (inj₁ (inj₂ x)) = inj₂ (inj₂ (inj₂ x)) , refl
  decode (inj₂ (inj₁ x)) = inj₂ (inj₂ (inj₁ x)) , refl
  decode (inj₂ (inj₂ ()))

  coreStep : Action → MT.Input LinearLeios → LeiosState
           → String ⊎ (Maybe (MT.Output LinearLeios) × LeiosState)
  coreStep a i s with decode i
  ... | m , refl with MT.Checkable.checkStep V.checkable a m s
  ... | inj₁ e = inj₁ (errorMsg e)
  ... | inj₂ (st , _) = inj₂ (MT.out st , MT.next st)

  liftOutput : MT.Output LinearLeios → Channel.outType (Below ⊗ᵀ CoreAbove)
  liftOutput (inj₁ o) = inj₁ (inj₁ (inj₁ o))
  liftOutput (inj₂ o) = inj₂ o

  afterCore : State → Action → Maybe (MT.Output LinearLeios) → LeiosState → Result

  finishCore : Action → MT.Input LinearLeios → State → Result
  finishCore a i s with coreStep a i (node s)
  ... | inj₁ e = inj₁ e
  ... | inj₂ (o , n) = afterCore s a o n

  afterCore s (V.Chain-Action _) nothing n with V.getCurrentEBHash n
  ... | nothing = inj₂ (nothing , record s { node = n })
  ... | just h with find (λ eb → getEBRef eb ≟ h) (available s)
  ... | nothing = inj₂ (nothing , record s { node = n })
  ... | just eb with ¿ key n eb ∈ˡ submitted s ¿
  ... | yes _ = inj₂ (nothing , record s { node = n })
  ... | no _ = inj₂
    (just (inj₁ (inj₂ (SUBMIT (eb , LeiosState.validationContext n)))) ,
     record s { node = n ; submitted = key n eb ∷ submitted s
              ; waiting = just (pending (key n eb) nothing false) })
  afterCore s _ o n = inj₂ ((liftOutput <$> o) , record s { node = n })

  finishResponse : Maybe Action → State → Result
  finishResponse nothing s = inj₂ (nothing , s)
  finishResponse (just a) s = finishCore a (V.toRcvType (inj₁ FFDT.SLOT)) s

  requestVote : Action → EndorserBlock → State → Result
  requestVote a eb s with waiting s
  ... | just _ = inj₁ "validation request already pending"
  ... | nothing with getSlot a ≟ LeiosState.slot (node s)
  ... | no _ = inj₁ "validation query at the wrong slot"
  ... | yes _ with ¿ key (node s) eb ∈ˡ submitted s ¿
  ... | no _ = inj₁ "validation of EB: not submitted for the current chain context"
  ... | yes _ = inj₂ (just (inj₁ (inj₂ (QUERY (key (node s) eb)))) ,
                 record s { waiting = just (pending (key (node s) eb) (just a) false) })

  -- A Ready input submits the complete validation input in the *current*
  -- context. Repeated delivery preserves the service's original deadline.
  receive : State → Key → ValidationResult → Result

  run : Hint → State → Channel.inType (Below ⊗ᵀ CoreAbove) → Result
  run (ready eb) s (inj₁ (inj₁ (inj₂ (READY eb′)))) with getEBRef eb ≟ getEBRef eb′
  ... | no _ = inj₁ "validation acquisition hint does not match the EB"
  ... | yes _ with waiting s
  ... | just _ = inj₁ "validation request already pending"
  ... | nothing = inj₂
    (just (inj₁ (inj₂ (SUBMIT (eb′ , LeiosState.validationContext (node s))))) ,
     record s { available = eb′ ∷ available s
              ; submitted = key (node s) eb′ ∷ submitted s
              ; waiting = just (pending (key (node s) eb′) nothing false) })
  run (probe h) s (inj₁ (inj₁ (inj₂ (CHECK h′)))) with h ≟ h′ | waiting s
  ... | yes _ | nothing =
    let k = maybe (λ k → k) (h , LeiosState.validationContext (node s))
              (find (λ k → proj₁ k ≟ h) (submitted s))
    in inj₂ (just (inj₁ (inj₂ (QUERY k))) ,
             record s { waiting = just (pending k nothing true) })
  ... | _ | _ = inj₁ "validation query mismatch or request already pending"
  run (answer expected) s (inj₁ (inj₂ (RESULT k r))) with expected
  ... | just r′ with r ≟ r′
  ... | no _ = inj₁ "validation of EB: unexpected validation result"
  ... | yes _ = receive s k r
  run (answer expected) s (inj₁ (inj₂ (RESULT k r))) | nothing = receive s k r
  run (core a@(V.VT-Role-Action _ eb _)) s (inj₁ (inj₁ (inj₁ (inj₁ (inj₁ FFDT.SLOT))))) = requestVote a eb s
  run (core a@(V.No-VT-Role-Action _)) s (inj₁ (inj₁ (inj₁ (inj₁ (inj₁ FFDT.SLOT)))))
    with V.getCurrentEBHash (node s)
  ... | nothing = finishCore a (V.toRcvType (inj₁ FFDT.SLOT)) s
  ... | just h with LeiosState.lookupEB (node s) h
  ... | nothing = finishCore a (V.toRcvType (inj₁ FFDT.SLOT)) s
  ... | just eb with ¿ key (node s) eb ∈ˡ submitted s ¿
  ... | yes _ = requestVote a eb s
  ... | no _ = finishCore a (V.toRcvType (inj₁ FFDT.SLOT)) s
  run (core a) s (inj₁ (inj₁ (inj₁ i))) = finishCore a (inj₁ i) s
  run (core a) s (inj₂ i) = finishCore a (inj₂ i) s
  run _ _ _ = inj₁ "input does not match the protocol validation action"

  receive s k r with waiting s
  ... | nothing = inj₁ "unsolicited validation response"
  ... | just p with request p ≟ k
  ... | no _ = inj₁ "validation response does not match the pending request"
  ... | yes _ with historical p ∨ ⌊ proj₂ k ≟ LeiosState.validationContext (node s) ⌋
  ... | false = inj₁ "validation response belongs to a stale chain context"
  ... | true = finishResponse (action p) (replyState s k r)

data Step : MachineType Below CoreAbove State where
  execute : ∀ {h s i o s′} → run h s i ≡ inj₂ (o , s′) → Step s i o s′

Protocol : Machine Below CoreAbove
Protocol = MkMachine Step

opaque
  unfolding _⊗₀_
  hintOf : ∀ {s i o s′} → Step s i o s′ → Hint
  hintOf (execute {h = h} _) = h

  check : ∀ h i s → String ⊎ Σ[ st ∈ MT.Step Protocol s i ] hintOf (MT.derivation st) ≡ h
  check h i s with run h s i in eq
  ... | inj₁ e = inj₁ e
  ... | inj₂ (o , s′) = inj₂ (MT.step o s′ (execute eq) , refl)

checker : MT.Checker Protocol
checker = record { Hint = Hint ; hintOf = hintOf ∘ MT.derivation
                 ; Err = λ _ _ _ → String ; checkStep = check }

errorMessage : ∀ h i s → MT.Checkable.Err checker h i s → String
errorMessage _ _ _ e = e
