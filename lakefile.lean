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
  -- Mathlib is built for the module system; these files do not use it yet,
  -- which Lake reports once per import. Adopting `module` headers is
  -- tracked in docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md § 8.
  allowNonModules := true

-- Pinned to Mathlib4 commit fc4f59e (tag v4.36.0, matches lake-manifest.json)
-- with lean4:v4.36.0, the pin VCVio uses. Follow VCVio's pin, never ahead of
-- it; see docs/planning/PLAN_2026-12_REDUCTIONS_AND_GA_SIGNATURES.md § 8.
-- The `from git <url>` form avoids a Reservoir lookup during `lake update`.
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

-- The explicit `andSubmodules` glob bounds the default target to the root
-- module `Orbcrypt` and every `Orbcrypt.*` submodule, so stray files outside
-- `Orbcrypt/` are never built.
@[default_target]
lean_lib Orbcrypt where
  srcDir := "."
  globs := #[
    .andSubmodules `Orbcrypt
  ]
