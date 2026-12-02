{-# OPTIONS --safe #-}

-- The validation port is internal to this composite node. Only complete
-- acquisitions, clock/completion observations and the original core ports
-- remain external. A backend can depend on both the EB and its context.
open import Leios.Prelude hiding (id; _⊗_)
open import Leios.Config
open import Leios.SpecStructure
open import Leios.Validation.Functionality
open import CategoricalCrypto hiding (id; _∘_; eval; Trace)
import CategoricalCrypto as CC
open import CategoricalCrypto.Machine.Trace using (Checker)
open import CategoricalCrypto.Machine.Trace.Compose

module Leios.Linear.WithValidation.Connected
  (⋯ : SpecStructure) (let open SpecStructure ⋯)
  (params : Params) ⦃ _ : Show Hash ⦄
  (backend : Backend (EndorserBlock × List Hash)) (Δ : ℕ) where

import Leios.Linear.WithValidation ⋯ params as P
open import Leios.Linear ⋯ params using (LeiosState)

module Validation = Functionality P.Submission P.Key
  (λ (eb , ctx) → getEBRef eb , ctx) backend Δ

External = (P.CoreBelow ⊗₀ P.Ready) ⊗₀ Validation.ValObs

Services : Machine External P.Below
Services = (CC.id ⊗₁ CC.id) ⊗₁ Validation.ValM

servicesᶜ : Checker Services
servicesᶜ = (idᶜ ⊗ᶜ idᶜ) ⊗ᶜ Validation.valᶜ

Node : Machine External P.CoreAbove
Node = P.Protocol CC.∘ Services

nodeᶜ : Checker Node
nodeᶜ = P.checker ∘ᶜ servicesᶜ

initial : LeiosState → ℕ → Machine.State Node
initial s n = ((tt , tt) , Validation.initValState n) , P.initial s
