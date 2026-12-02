{-# OPTIONS --safe #-}

module Leios.Linear.WithValidation.Test where

open import Leios.Prelude hiding (id; _⊗_)
open import Leios.Config
open import Leios.SpecStructure
open import Leios.Validation.Functionality
open import CategoricalCrypto hiding (id; _∘_; eval; Trace)

params : Params
params = record
  { networkParams = record
      { numberOfParties = 2
      ; stakeDistribution =
          let open FunTot (completeFin 2) (maximalFin 2)
          in Fun⇒TotalMap (const 100000000) }
  ; Lhdr = 1 ; Lvote = 2 ; Ldiff = 2 }

testParams : TestParams params
testParams = record { sutId = fzero ; winning-slots = ∅ }

open import Test.Defaults params testParams using (d-SpecStructure; hpe; hrb)
open SpecStructure d-SpecStructure hiding (Hashable-EndorserBlock)
instance
  Show-Hash : Show Hash
  Show-Hash = Show-List

import Leios.Linear.Trace.Verifier d-SpecStructure params as V
import Leios.Linear.WithValidation d-SpecStructure params ⦃ Show-Hash ⦄ as P
open V using (LeiosState; initLeiosState)
open V.Types params

eb : EndorserBlock
eb = mkEB 1 (fsuc fzero) tt (EB , tt) (1 ∷ [])

rb : RankingBlock
rb = record { announcedEB = just (hash eb) ; txsOrEbCert = inj₁ [] }

n : LeiosState
n = record (initLeiosState tt (Params.stakeDistribution params)
              ((fzero , tt) ∷ (fsuc fzero , tt) ∷ []))
      { slot = 4 ; RBs = rb ∷ [] ; EBs' = (1 , eb) ∷ [] }

k : P.Key
k = P.key n eb

-- A body is available and has been submitted; no validation result has
-- been received yet. The voting query itself must not emit a vote.
s : P.State
s = P.state n (eb ∷ []) (k ∷ []) nothing

opaque
  unfolding _⊗₀_ P.run P.requestVote P.receive P.finishCore P.coreStep P.decode
    P.finishResponse P.afterCore List-Model V.isValid?

  slotInput : Channel.inType (P.Below ⊗ᵀ P.CoreAbove)
  slotInput = inj₁ (inj₁ (inj₁ (inj₁ (inj₁ FFDT.SLOT))))

  response : P.Key → ValidationResult → Channel.inType (P.Below ⊗ᵀ P.CoreAbove)
  response k r = inj₁ (inj₂ (P.RESULT k r))

  accepted : P.Result → Bool
  accepted (inj₁ _) = false
  accepted (inj₂ _) = true

  voting : V.Action
  voting = V.VT-Role-Action 4 eb 1

  queried : P.State
  queried = P.state n (eb ∷ []) (k ∷ []) (just (P.pending k (just voting) false))

  afterQuery : P.Result → Maybe P.Pending
  afterQuery (inj₁ _) = nothing
  afterQuery (inj₂ (_ , s′)) = P.waiting s′

  query-before-vote : afterQuery (P.run (P.core voting) s slotInput)
    ≡ P.waiting queried
  query-before-vote = refl

  rejects-unsolicited : accepted (P.run (P.answer nothing) s (response k Valid)) ≡ false
  rejects-unsolicited = refl

  rejects-wrong-key : accepted
    (P.run (P.answer nothing) queried (response (99 ∷ [] , proj₂ k) Valid)) ≡ false
  rejects-wrong-key = refl

  rejects-stale-context : accepted
    (P.run (P.answer nothing)
      (record queried { node = record n { RBs = [] } }) (response k Valid)) ≡ false
  rejects-stale-context = refl

  invalid-does-not-authorise-vote : accepted
    (P.run (P.answer nothing) queried (response k Invalid)) ≡ false
  invalid-does-not-authorise-vote = refl

  in-progress-does-not-authorise-vote : accepted
    (P.run (P.answer nothing) queried (response k InProgress)) ≡ false
  in-progress-does-not-authorise-vote = refl

  valid-authorises-eligible-vote : accepted
    (P.run (P.answer nothing) queried (response k Valid)) ≡ true
  valid-authorises-eligible-vote = refl

  late-valid-response-does-not-authorise-vote : accepted
    (P.run (P.answer nothing)
      (record queried { node = record n { slot = 7 } }) (response k Valid)) ≡ false
  late-valid-response-does-not-authorise-vote = refl

module Rejecting = Functionality (ℕ × ℕ) (ℕ × ℕ) (λ x → x)
  (record { verdict = λ _ → reject }) 7

-- Completion cannot turn a ledger rejection into Valid; context is part
-- of identity, so a second context is a fresh, unknown validation.
rejecting-completion : Rejecting.status
  (Rejecting.finish (Rejecting.submit (Rejecting.initValState 0) (1 , 10)) (1 , 10))
  (1 , 10) ≡ Invalid
rejecting-completion = refl

context-isolation : Rejecting.status
  (Rejecting.finish (Rejecting.submit (Rejecting.initValState 0) (1 , 10)) (1 , 10))
  (1 , 11) ≡ Unknown
context-isolation = refl
