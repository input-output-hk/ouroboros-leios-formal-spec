{-# OPTIONS --safe #-}

-- The ledger-independent validation port. A protocol submits an EB and
-- queries its status by reference; the service answers both requests with
-- RESULT. Acquiring an EB's reference body alone need not make it ready
-- for submission: EB may package resolved transactions and ledger context.
--
-- Completion and clock observations come from the environment, not from
-- the protocol. This interface specifies messages only, not a ledger
-- backend, a completion bound, or a connection to Linear Leios.
module Leios.Validation.Interface where

open import Leios.Prelude
open import CategoricalCrypto using (Mode; In; Out; Channel; simpleChannel)
open import Tactic.Defaults
open import Tactic.Derive.DecEq

data ValidationResult : Type where
  Valid Invalid InProgress Unknown : ValidationResult

unquoteDecl DecEq-ValidationResult =
  derive-DecEq ((quote ValidationResult , DecEq-ValidationResult) ∷ [])

module Interface (EB Ref : Type) where

  -- Out from the protocol to the service, In in the other direction.
  data ValIOF : Mode → Type where
    SUBMIT : EB → ValIOF Out
    QUERY  : Ref → ValIOF Out
    RESULT : Ref → ValidationResult → ValIOF In

  ValIO : Channel
  ValIO = simpleChannel ValIOF

  -- Observations supplied to the service by its environment.
  data ValObsF : Mode → Type where
    TICK : ValObsF In
    DONE : Ref → ValObsF In

  ValObs : Channel
  ValObs = simpleChannel ValObsF
