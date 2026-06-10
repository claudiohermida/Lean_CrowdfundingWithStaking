# Crowdfunding with Staking: A Formal Verification Exercise

## Overview
This project is an exercise in formal verification of a 'smart contract' using Lean 4. It focuses on modeling and proving the correctness of a unified decentralized finance (DeFi) mechanism that combines crowdfunding logic with staking rewards. 

The contract logic and state transitions are modeled entirely within Lean, serving as a rigorous foundation for verifying complex financial invariants without the overhead of external smart contract languages.

## The Unified Model
The challenge of this project lies in managing a global state that tracks both the campaign's success (the Crowdfunding logic) and the individual growth of assets over time (the Staking logic).

### Key Logic
- **Staked Contributions:** In this model, every contribution is treated as a "stake."
- **Interest Maturation:** A contribution only begins to "mature" for interest (accrue rewards) if the campaign successfully meets its goal.
- **Vesting on Failure:** If the campaign fails to meet its goal, funds are not immediately available. They are locked for a **3-year vesting period** before they can be reclaimed as a refund.

## Verification Objectives
We use Lean 4 to formally verify the following properties:

1.  **State Integrity (ReqTP):** Proving that the sum of all individual principals in the ledger equals the total amount raised by the campaign at any given time.
2.  **Address Uniqueness:** Ensuring that the ledger maintains a unique mapping of addresses to contributors to prevent state corruption.
3.  **Refund Safety:** Proving that a refund is logically impossible if the campaign goal has been met.
4.  **Vesting Enforcement:** Proving that the 3-year lock is mathematically enforced, preventing premature refunds even in failed campaigns.


## Project Structure
- `CWS_Contract.lean`: Defines the global state, contribution model, and transition functions (the "contract" logic).
- `CWS_VerificationExcercises.lean`: Imports the contract model to define and prove formal properties and invariants using Lean 4.

---
*This project is part of the Cardano Lean Formal Verification course, focusing on bridging the gap between DeFi concepts and rigorous mathematical proofs entirely within the Lean environment.*