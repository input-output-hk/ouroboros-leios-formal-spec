## Leios.SpecStructure
<!--
```agda
{-# OPTIONS --safe #-}

open import Leios.Abstract
open import Leios.FFD
open import Leios.Prelude hiding (id)
open import Leios.VRF

import Leios.Base
import Leios.Blocks
import Leios.KeyRegistration
```
-->
```agda
module Leios.SpecStructure where
```
```agda
record SpecStructure : Type₂ where
```
```agda
  field a : LeiosAbstract

  open LeiosAbstract a public
  open Leios.Blocks a public
```
```agda
  field ⦃ IsBlock-Vote ⦄ : IsBlock (List Vote)
        ⦃ Hashable-PreEndorserBlock ⦄ : Hashable PreEndorserBlock Hash
        id : PoolID
        FFD' : FFDAbstract.Functionality ffdAbstract
        vrf' : LeiosVRF a

  open LeiosVRF vrf' public
```
```agda
  field sk-EB sk-VT : PrivKey
        pk-EB pk-VT : PubKey

  open Leios.Base a vrf' public
```
```agda
  field B' : BaseAbstract
        BM : BaseAbstract.BaseMachine B'
        ⦃ Hashable-RankingBlock ⦄ : Hashable RankingBlock Hash

  open Leios.KeyRegistration a vrf' public
```
```agda
  field K' : KeyRegistrationAbstract
        KF : KeyRegistrationAbstract.Functionality K'

  module B   = BaseAbstract.BaseMachine BM
  module K   = KeyRegistrationAbstract.Functionality KF
  module FFD = FFDAbstract.Functionality FFD'

```
Voting-committee membership is the ledger's: the Dijkstra-era ledger
specification (formal-ledger-specifications, `Ledger.Dijkstra.Specification.Leios`)
selects the committee for an epoch from the stake distribution and the
registered pools, and is authoritative for it.  The Leios specification only
assumes that membership of a pool, given the stake distribution in force, is
decidable.  `inCommittee sd p` holds when pool `p` holds a seat of the
committee the ledger selects for `sd` that can sign, i.e. one with an
honoured voting key.
```agda
  field inCommittee  : StakeDistr → PoolID → Type
        inCommittee? : ∀ sd p → Dec (inCommittee sd p)
```
