This module serves as the main entry point for the Leios formal specification.
It imports all the core modules that together define the complete Leios protocol.
<!--
```agda
{-# OPTIONS --safe #-}
```
-->
```agda
module formal-spec where
```
### Prelude
TODO: move into iog-agda-prelude
```agda
open import Prelude.Result
open import Prelude.Errors
```
### Core Protocol Components
Abstract interface, specifying core types and functions
```agda
open import Leios.Abstract
```
Fundamental types and structures
```agda
open import Leios.Base
```
Block structure and validation
```agda
open import Leios.Blocks
```
Protocol parameters and configuration
```agda
open import Leios.Config
```
Freshest first delivery abstraction
```agda
open import Leios.FFD
```
Key registration abstraction
```agda
open import Leios.KeyRegistration
```
Ledger-independent validation interface
```agda
import Leios.Validation.Interface
import Leios.Validation.Functionality
```
Project specific prelude
```agda
open import Leios.Prelude
```
Main protocol definition
```agda
open import Leios.Protocol
```
Abstractions bundled
```agda
open import Leios.SpecStructure
```
Voting mechanism specification
```agda
import Leios.Voting.Channel
import Leios.Voting.Ideal
import Leios.Voting.Certifier
import Leios.Voting.Real
import Leios.Voting.Voter
```
Verifiable Random Function implementation
```agda
open import Leios.VRF
```
Linear Leios specification
```agda
open import Leios.Linear
import Leios.Linear.WithValidation
import Leios.Linear.WithValidation.Connected
import Leios.Linear.WithValidation.Test
```
Progress of the Linear Leios node: enough traces exist for the invariants to
say something
```agda
import Leios.Linear.Progress
```
### Cryptographic Foundations
Category-theoretic approach to cryptography
```agda
open import CategoricalCrypto
import CategoricalCrypto.Ext
```
### Blockchain abstractions
```agda
import Blockchain.Liveness.Transfer
```
### Network Layer
Basic broadcast networking primitives
```agda
open import Network.BasicBroadcast
```
The Leios deployment over the diffusion network, and the transfer of safety
and liveness from the base chain
```agda
open import Network.Leios
```
### Verification and Testing
Trace verification for protocol properties
```agda
open import Leios.Linear.Trace.Verifier
open import Leios.Linear.Trace.Verifier.Test
open import Test.Defaults
```
