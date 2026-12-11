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
public import TorsorSig.Sigma.FixedWeight
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Security

/-!
# The group-action Fiat–Shamir signature

Key generation draws a base point `x₀` from a sampler `base`, a secret
`g ← G`, and publishes `(x₀, g • x₀)`. Signing and verification are VCVio's
Fiat–Shamir transform (`FiatShamir.inROM`) of `t` parallel copies of
`TorsorSig.gaSigma` (`TorsorSig.sigmaParallel`), with the `t` challenge bits
read from a random oracle.

## Main results

* `gaSignature_perfectlyComplete` — honest signatures verify.
* `gaSignature_euf_cma_bound` — VCVio's Pointcheval–Stern bound
  `FiatShamir.euf_cma_bound`, instantiated with perfect HVZK (`ζ_zk = 0`),
  `β = (k / |G|) ^ t` where `k` bounds the size of every stabiliser, and
  challenge term `2⁻ᵗ`. The right-hand side is the success probability of an
  explicit algorithm that, given `(x₀, x₁)` from key generation, finds `g`
  with `g • x₀ = x₁`.
* `gaSignatureFixedWeight_euf_cma_bound` — the same for the LESS-style
  scheme whose challenge is a weight-`w` subset of the `t` rounds
  (`FixedWeight t w`), with challenge term `1 / C(t, w)`. Its HVZK comes from
  special HVZK (`restrictChallenges_perfectHVZK`).

**Status.** The bound is proved. Reading it as *security* of the scheme needs
the assumption that key recovery is hard for the key distribution
`gaGenerable base`; nothing here says that any concrete group action is hard,
and the worst-case reductions in `TorsorLib` are not evidence for it. LESS
also uses `s` public keys (challenges in `Fin s`); that multi-key variant,
which changes the relation, is a later module.
-/

@[expose] public section

open OracleSpec OracleComp
open scoped ENNReal

namespace TorsorSig

variable (G : Type) [Group G] [SampleableType G]
variable (X : Type) [MulAction G X] [DecidableEq X]

/-- Key generation for the group-action relation: draw `x₀` from `base` and
a secret `g ← G`; the public key is `(x₀, g • x₀)`. -/
def gaGenerable (base : ProbComp X) : GenerableRelation (X × X) G (gaRel G X) where
  gen := do
    let x₀ ← base
    let g ← $ᵗ G
    return ((x₀, g • x₀), g)
  gen_sound := by
    intro stmt g h
    simp only [mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
    obtain ⟨x₀, -, g', -, rfl, rfl⟩ := h
    simp [gaRel]

/-- The group-action signature scheme with `t` rounds: Fiat–Shamir applied to
`t` parallel copies of `gaSigma`, with key generation `gaGenerable base`,
signing messages in `M`. -/
abbrev gaSignature (base : ProbComp X) (M : Type) (t : ℕ) :=
  FiatShamir.inROM (sigmaParallel (gaSigma G X) t) (gaGenerable G X base) M

/-- Honest signatures verify, from `gaSigma_perfectlyComplete` and VCVio's
Fiat–Shamir completeness theorem. -/
theorem gaSignature_perfectlyComplete (base : ProbComp X) (M : Type) (t : ℕ) :
    SignatureAlg.PerfectlyComplete (gaSignature G X base M t)
      (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) :=
  FiatShamir.perfectlyCorrect _ _ M
    (sigmaParallel_perfectlyComplete (gaSigma_perfectlyComplete G X) t)

/-- The challenge term for `t` independent bits is `2⁻ᵗ`. -/
theorem challengeSpaceInv_fin_bool (t : ℕ) :
    FiatShamir.challengeSpaceInv (Fin t → Bool) = ((2 : ℝ≥0∞) ^ t)⁻¹ := by
  simp [FiatShamir.challengeSpaceInv]

/-- **EUF-CMA bound for the `t`-round group-action signature.** For an
adversary with at most `qS` signing and `qH` hash queries and advantage `ε`,
set `ε' := ε - qS · (qS + qH) · (k / |G|) ^ t`. Then

  `ε' · (ε' / (qH + 1) - 2⁻ᵗ) ≤ Pr[the reduction finds g with g • x₀ = x₁]`,

where `k` bounds every stabiliser and the reduction is VCVio's
`FiatShamir.cmaReduction` run with `parallelSimTranscript`. Proof: special
soundness, perfect HVZK and predictability of `gaSigma`, carried through
`sigmaParallel`, fed into `FiatShamir.euf_cma_bound`. -/
theorem gaSignature_euf_cma_bound [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t : ℕ)
    (adv : SignatureAlg.UnforgeableAdversary (gaSignature G X base M t))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := Fin t → Bool) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := Fin t → Bool) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞) ^ t)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (gaGenerable G X base)
          (FiatShamir.cmaReduction (sigmaParallel (gaSigma G X) t) (gaGenerable G X base) M
            (parallelSimTranscript (gaSimTranscript G X) t) adv qH)}[b = true] := by
  have hred := FiatShamir.euf_cma_bound
    (sigmaParallel (gaSigma G X) t) (gaGenerable G X base) M
    (sigmaParallel_speciallySound (gaSigma_speciallySound G X) t)
    (parallelSimTranscript (gaSimTranscript G X) t)
    (ζ_zk := 0)
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp
      (sigmaParallel_perfectHVZK (gaSigma_perfectHVZK G X) t))
    (β := ((k : ℝ≥0∞) / Fintype.card G) ^ t)
    (sigmaParallel_simCommitPredictability (gaSigma_simCommitPredictability G X k hk) t)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, challengeSpaceInv_fin_bool] using hred

/-- The LESS-style group-action signature: `t` parallel rounds of `gaSigma`,
with the challenge restricted to weight-`w` subsets of the rounds
(`FixedWeight t w`). -/
abbrev gaSignatureFixedWeight (base : ProbComp X) (M : Type) (t w : ℕ) [Fact (w ≤ t)] :=
  FiatShamir.inROM
    ((sigmaParallel (gaSigma G X) t).restrictChallenges
      (FixedWeight.toBits (t := t) (w := w)))
    (gaGenerable G X base) M

/-- Honest fixed-weight signatures verify. -/
theorem gaSignatureFixedWeight_perfectlyComplete (base : ProbComp X) (M : Type) (t w : ℕ)
    [Fact (w ≤ t)] :
    SignatureAlg.PerfectlyComplete (gaSignatureFixedWeight G X base M t w)
      (FiatShamir.runtime (Commit := Fin t → X) (Chal := FixedWeight t w) M) :=
  FiatShamir.perfectlyCorrect _ _ M
    ((sigmaParallel_perfectlyComplete (gaSigma_perfectlyComplete G X) t).restrictChallenges _)

/-- The challenge term for weight-`w` subsets of `t` rounds is `1 / C(t, w)`. -/
theorem challengeSpaceInv_fixedWeight (t w : ℕ) :
    FiatShamir.challengeSpaceInv (FixedWeight t w) = ((t.choose w : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [FiatShamir.challengeSpaceInv, FixedWeight.card]

/-- **EUF-CMA bound for the fixed-weight group-action signature.** As
`gaSignature_euf_cma_bound`, with the challenge drawn from the weight-`w`
subsets of the `t` rounds: the challenge term is `1 / C(t, w)` and the
collision term is still `qS · (qS + qH) · (k / |G|) ^ t`. The simulator is
`restrictSimTranscript` applied to `t` parallel runs of the special simulator
`gaSpecialSim`; perfect HVZK comes from special HVZK
(`restrictChallenges_perfectHVZK`), and special soundness survives the
restriction because `FixedWeight.toBits` is injective. -/
theorem gaSignatureFixedWeight_euf_cma_bound [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M] (t w : ℕ) [Fact (w ≤ t)]
    (adv : SignatureAlg.UnforgeableAdversary (gaSignatureFixedWeight G X base M t w))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Fin t → X)
      (Chal := FixedWeight t w) (S' := (Fin t → X) × (Fin t → G)) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
          (FiatShamir.runtime (Commit := Fin t → X) (Chal := FixedWeight t w) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G) ^ t
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((t.choose w : ℕ) : ℝ≥0∞)⁻¹) ≤
      Pr{let b ← hardRelationExperiment (gaGenerable G X base)
          (FiatShamir.cmaReduction
            ((sigmaParallel (gaSigma G X) t).restrictChallenges
              (FixedWeight.toBits (t := t) (w := w)))
            (gaGenerable G X base) M
            (restrictSimTranscript (parallelSpecialSim (gaSpecialSim G X) t)
              (FixedWeight.toBits (t := t) (w := w)))
            adv qH)}[b = true] := by
  have : Inhabited (FixedWeight t w) := Classical.inhabited_of_nonempty inferInstance
  have hred := FiatShamir.euf_cma_bound
    ((sigmaParallel (gaSigma G X) t).restrictChallenges
      (FixedWeight.toBits (t := t) (w := w)))
    (gaGenerable G X base) M
    ((sigmaParallel_speciallySound (gaSigma_speciallySound G X) t).restrictChallenges
      _ (FixedWeight.toBits_injective (t := t) (w := w)))
    (restrictSimTranscript (parallelSpecialSim (gaSpecialSim G X) t)
              (FixedWeight.toBits (t := t) (w := w)))
    (ζ_zk := 0)
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp
      (restrictChallenges_perfectHVZK
        (sigmaParallel_specialHVZK (gaSigma_specialHVZK G X) t) _))
    (β := ((k : ℝ≥0∞) / Fintype.card G) ^ t)
    (restrictChallenges_simCommitPredictability
      (parallelSpecialSim_specialPredictability (gaSpecialSim_specialPredictability G X k hk) t)
      _)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, challengeSpaceInv_fixedWeight] using hred

end TorsorSig
