/-
  Torsor  - mechanised isomorphism reductions
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/hatter6822/Orbcrypt/blob/main/LICENSE
-/

module
public import TorsorSig.Sigma.Basic
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Security

/-!
# The group-action Fiat–Shamir signature

Key generation draws a base point `x₀` from a sampler `base`, a secret
`g ← G`, and publishes `(x₀, g • x₀)`. Signing and verification are VCVio's
Fiat–Shamir transform (`FiatShamir.inROM`) of `TorsorSig.gaSigma`, with the
challenge bit read from a random oracle.

## Main results

* `gaSignature_perfectlyComplete` — honest signatures verify.
* `gaSignature_euf_cma_bound` — VCVio's Pointcheval–Stern bound
  `FiatShamir.euf_cma_bound`, instantiated with perfect HVZK (`ζ_zk = 0`) and
  `β = k / |G|`, where `k` bounds the size of every stabiliser. The right-hand
  side is the success probability of an explicit algorithm that, given
  `(x₀, x₁)` from key generation, finds `g` with `g • x₀ = x₁`.

**Status.** This is the one-round protocol, with challenge space `Bool`, so the
challenge term `challengeSpaceInv Bool = 1/2` makes the bound useless as a
security statement on its own. It becomes meaningful after parallel
repetition (`t` rounds give `2⁻ᵗ`) or with the larger fixed-weight challenge
sets of LESS, which are the next modules. Nothing here says that any concrete
group action is hard; the bound is relative to the key-recovery experiment
`hardRelationExperiment` for the key distribution `gaGenerable`.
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

/-- The group-action signature scheme: Fiat–Shamir applied to `gaSigma` with
key generation `gaGenerable base`, signing messages in `M`. -/
abbrev gaSignature (base : ProbComp X) (M : Type) :=
  FiatShamir.inROM (gaSigma G X) (gaGenerable G X base) M

/-- Honest signatures verify, from `gaSigma_perfectlyComplete` and VCVio's
Fiat–Shamir completeness theorem. -/
theorem gaSignature_perfectlyComplete (base : ProbComp X) (M : Type) :
    SignatureAlg.PerfectlyComplete (gaSignature G X base M)
      (FiatShamir.runtime (Commit := X) (Chal := Bool) M) :=
  FiatShamir.perfectlyCorrect _ _ M (gaSigma_perfectlyComplete G X)

/-- **EUF-CMA bound for the group-action signature.** For an adversary with
at most `qS` signing and `qH` hash queries and advantage `ε`, set
`ε' := ε - qS · (qS + qH) · k / |G|`. Then

  `ε' · (ε' / (qH + 1) - 1/2) ≤ Pr[the reduction finds g with g • x₀ = x₁]`,

where `k` bounds every stabiliser and the reduction is VCVio's
`FiatShamir.cmaReduction` run with `gaSimTranscript`. Proof: special
soundness, perfect HVZK and the predictability bound of `TorsorSig.gaSigma`
fed into `FiatShamir.euf_cma_bound`. With one-bit challenges this is not yet a
meaningful security bound; see the module docstring. -/
theorem gaSignature_euf_cma_bound [Fintype G] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) ≤ k)
    (base : ProbComp X) (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (gaSignature G X base M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := X) (Chal := Bool)
      (S' := X × G) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage (FiatShamir.runtime (Commit := X) (Chal := Bool) M) adv -
        (qS : ℝ≥0∞) * (qS + qH) * ((k : ℝ≥0∞) / Fintype.card G)
    eps * (eps / (qH + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv Bool) ≤
      Pr{let b ← hardRelationExperiment (gaGenerable G X base)
          (FiatShamir.cmaReduction (gaSigma G X) (gaGenerable G X base) M
            (gaSimTranscript G X) adv qH)}[b = true] := by
  have hred := FiatShamir.euf_cma_bound
    (gaSigma G X) (gaGenerable G X base) M
    (gaSigma_speciallySound G X)
    (gaSimTranscript G X)
    (ζ_zk := 0)
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp (gaSigma_perfectHVZK G X))
    (β := (k : ℝ≥0∞) / Fintype.card G)
    (gaSigma_simCommitPredictability G X k hk)
    adv qS qH hQ
  simpa only [mul_zero, zero_add] using hred

end TorsorSig
