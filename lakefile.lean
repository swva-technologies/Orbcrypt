/-
  Orbcrypt  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

import Lake
open Lake DSL

package "orbcrypt" where
  version := v!"0.5.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,           -- Enforce explicit universe/variable declarations
    ⟨`linter.unusedVariables, true⟩,
    ⟨`linter.docPrime, true⟩
  ]

-- Pinned to Mathlib4 commit fa6418a8 (matches lake-manifest.json),
-- compatible with lean4:v4.30.0-rc1 (see lean-toolchain). The roadmap moves
-- to VCVio's pin (Lean v4.36.0, Mathlib fc4f59e); see
-- docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md § 8.
require "leanprover-community" / "mathlib" @ git "fa6418a815fa14843b7f0a19fe5983831c5f870e"

-- The explicit `andSubmodules` glob bounds the default target to the root
-- module `Orbcrypt` and every `Orbcrypt.*` submodule, so stray files outside
-- `Orbcrypt/` are never built.
@[default_target]
lean_lib Orbcrypt where
  srcDir := "."
  globs := #[
    .andSubmodules `Orbcrypt
  ]
