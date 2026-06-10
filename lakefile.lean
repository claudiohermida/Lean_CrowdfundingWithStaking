import Lake
open Lake DSL

package «CrowdfundingWithStakingExample» where
  -- Settings applied to both it and its dependencies
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «CrowdfundingWithStakingExample» where
  -- This is where your theorems and proofs will be located

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.25.2"

require zkLean from git
  "https://github.com/GaloisInc/zkLean.git" @ "014fa397fa30e60964310dc2ff5d70aeed3c8022" / "zkLean"
