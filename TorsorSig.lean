/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import TorsorSig.Sigma.Basic
public import TorsorSig.Sigma.Parallel
public import TorsorSig.Signature

/-!
# TorsorSig

Group-action identification and signature schemes on VCVio. Kept apart from
`TorsorLib`, so that the isomorphism reductions build without VCVio.

* `TorsorSig.Sigma.Basic` — the group-action Σ-protocol and its properties.
* `TorsorSig.Sigma.Parallel` — generic product, renaming and `t`-fold parallel
  repetition of Σ-protocols, preserving all four properties.
* `TorsorSig.Signature` — the `t`-round Fiat–Shamir signature and its EUF-CMA
  bound.
-/
