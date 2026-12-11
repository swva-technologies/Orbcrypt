/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import LESS.Monomial
public import LESS.RREF
public import LESS.Gauss
public import LESS.Instance

/-!
# LESS

The linear-code instance of the `TorsorSig` signatures, developed here as a
separate library and later extracted to its own repository. `TorsorLib` and
`TorsorSig` never import it.

* `LESS.Monomial` — the monomial group, its action on generator matrices,
  the commuting change-of-basis action, and row spaces.
* `LESS.Instance` — the one-key LESS signatures (canonical-form commitments)
  and their EUF-CMA bounds; key recovery is monomial code equivalence.
-/
