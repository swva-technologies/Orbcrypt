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
public import TorsorSig.Sigma.SpecialHVZK
public import TorsorSig.Sigma.FixedWeight
public import TorsorSig.Sigma.MultiKey
public import TorsorSig.Sigma.Canonical
public import TorsorSig.Sigma.CanonicalMultiKey
public import TorsorSig.Signature
public import TorsorSig.MultiTarget

/-!
# TorsorSig

Group-action identification and signature schemes on VCVio. Kept apart from
`TorsorLib`, so that the isomorphism reductions build without VCVio.

* `TorsorSig.Sigma.Basic` — the group-action Σ-protocol and its properties.
* `TorsorSig.Sigma.Parallel` — generic product, renaming and `t`-fold parallel
  repetition of Σ-protocols, preserving all four properties.
* `TorsorSig.Sigma.SpecialHVZK` — special HVZK (simulator given the
  challenge), its preservation, and HVZK of restricted challenge sets.
* `TorsorSig.Sigma.FixedWeight` — LESS-style fixed-weight challenge sets,
  for one key and for several keys.
* `TorsorSig.Sigma.MultiKey` — the multi-key protocol (challenge in
  `Fin s`), its honest and multi-target relations, and relabelling.
* `TorsorSig.Sigma.Canonical` — the protocol modulo a second, commuting
  action `H`: commitments are canonical forms under `H`.
* `TorsorSig.Signature` — the `t`-round Fiat–Shamir signatures (one key,
  `s` keys, and modulo `H`), their fixed-weight variants, and their EUF-CMA
  bounds.
* `TorsorSig.MultiTarget` — the random self-reduction from the two-key
  problem to the multi-target problem, and the multi-key bounds restated on
  the two-key problem.
-/
