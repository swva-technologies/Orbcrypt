/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.FinEnum

/-!
# Fixed-weight challenge sets

LESS draws the challenge of its `t`-round repetition from strings of a fixed
weight `w`: exactly `w` rounds are opened against the public key and the
other `t - w` against the base point. The opened rounds cost a full group
element each, the others only a seed, so fixing `w` bounds the signature size
while the challenge space keeps `C(t, w)` elements.

`FixedWeight t w` is the set of `w`-element subsets of `Fin t`, and
`FixedWeight.toBits` encodes such a subset as the bit string of the rounds it
opens. Restricting `sigmaParallel` along `toBits`
(`SigmaProtocol.restrictChallenges`) gives the fixed-weight protocol.

## Main results

* `FixedWeight.toBits_injective` — the encoding is injective, so special
  soundness survives the restriction.
* `FixedWeight.card` — there are `t.choose w` challenges.
-/

@[expose] public section

namespace TorsorSig

/-- The fixed-weight challenge set: `w`-element subsets of the `t` rounds. -/
abbrev FixedWeight (t w : ℕ) := {s : Finset (Fin t) // s.card = w}

namespace FixedWeight

variable {t w : ℕ}

/-- The bit string of a fixed-weight challenge: round `i` gets challenge
`true` exactly when it is in the subset. -/
def toBits (s : FixedWeight t w) : Fin t → Bool := fun i => decide (i ∈ s.1)

/-- Distinct subsets give distinct bit strings. -/
theorem toBits_injective : Function.Injective (toBits (t := t) (w := w)) := by
  intro s s' h
  apply Subtype.ext
  ext i
  simpa [toBits] using congrFun h i

/-- There are `t.choose w` fixed-weight challenges. -/
theorem card : Fintype.card (FixedWeight t w) = t.choose w := by
  rw [Fintype.card_finset_len, Fintype.card_fin]

/-- A fixed-weight challenge set is nonempty when `w ≤ t`. -/
instance [h : Fact (w ≤ t)] : Nonempty (FixedWeight t w) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin t))) (by simpa using h.out)
  exact ⟨⟨s, hs⟩⟩

end FixedWeight

end TorsorSig
