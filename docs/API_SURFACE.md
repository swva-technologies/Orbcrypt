# API surface

Headline declarations and their status. A pull request that adds, removes,
or changes the statement of a headline declaration updates this table,
`docs/VERIFICATION_REPORT.md` and `scripts/HeadlineStatements.lean` in the
same diff.

**Status vocabulary.**

- **Proved**: no hypotheses beyond the theorem's explicit arguments and
  type-class context.
- **Proved under assumption**: carries a named hypothesis `Prop` (for
  example `GrochowQiaoRigidity`, or a hardness assumption). Every citation
  names the hypothesis.
- **Statement only**: a `def … : Prop` with no inhabitant. Never cited as a
  result.

## Reductions

| Declaration | Module | Status |
|-------------|--------|--------|
| `PetrankRoth.prEncode_forward` | `Hardness/PetrankRoth.lean` | Proved |
| `PetrankRoth.prEncode_card` | `Hardness/PetrankRoth.lean` | Proved |
| `PetrankRoth.colWeight_prEncode_at_vertex` (and `_incid`, `_marker`, `_sentinel`) | `Hardness/PetrankRoth/MarkerForcing.lean` | Proved |
| `PetrankRoth.prEncode_reverse` (simple adjacency: `IsSimpleAdj`) | `Hardness/PetrankRoth/Reverse.lean` | Proved |
| `PetrankRoth.prEncodeGraph_iff` (`SimpleGraph`, `≃g`) | `Hardness/PetrankRoth/Reverse.lean` | Proved |
| `GIReducesToCodewordSetEquiv` | `Hardness/CodeEquivalence.lean` | Proved by `PetrankRoth.petrankRoth_reducesToCodewordSetEquiv` |
| `PetrankRoth.prEncode_not_faithful_on_loops` | `Hardness/PetrankRoth/Reverse.lean` | Proved (the encoder has no reverse direction on graphs with loops) |
| `GrochowQiao.grochowQiao_forwardObligation` | `Hardness/GrochowQiao.lean` | Proved |
| `GrochowQiao.grochowQiaoEncode_nonzero_of_pos_dim` | `Hardness/GrochowQiao/StructureTensor.lean` | Proved |
| `GrochowQiao.pathOnlySubalgebraGraphIsoObligation_discharge` | `Hardness/GrochowQiao/PathOnlyAlgEquivSigma.lean` | Proved |
| `nonempty_algEquiv_of_isotopy` (Albert) | `Hardness/Isotopy.lean` | Proved |
| `exists_isotopy_of_areTensorIsomorphic`, `nonempty_algEquiv_of_areTensorIsomorphic` | `Hardness/TensorIsotopy.lean` | Proved |
| `SquareZeroSplitting.exists_equiv_linked_iff` (algebra isomorphisms of radical-square-zero algebras preserve the quiver) | `Hardness/SquareZeroSplitting.lean` | Proved |
| `GrochowQiao.structureTensor_encoderBasis` (the encoder is the structure tensor of `ℚ[Q]/J² × ℚ^p`) | `Hardness/GrochowQiao/EncoderAlgebra.lean` | Proved |
| `GrochowQiao.grochowQiaoEncode_reverse` | `Hardness/GrochowQiao/EncoderAlgebra.lean` | Proved |
| `GrochowQiao.GrochowQiaoRigidity` | `Hardness/GrochowQiao/Reverse.lean` | Proved by `GrochowQiao.grochowQiaoRigidity_holds` |
| `GrochowQiao.grochowQiaoEncode_iff_areTensorIsomorphic` | `Hardness/GrochowQiao.lean` | Proved |
| `GIReducesToTI` (over `ℚ`, digraphs with self-loops allowed) | `Hardness/TensorAction.lean` | Proved by `GrochowQiao.grochowQiao_reducesToTI` |

## Supporting structure

| Declaration | Module | Status |
|-------------|--------|--------|
| `ArePermEquivalent`, `arePermEquivalent_{refl,symm,trans}` | `Hardness/CodeEquivalence.lean` | Proved |
| `PAut`, `PAutSubgroup`, `paut_equivalence_set_eq_coset` | `Hardness/CodeEquivalence.lean` | Proved |
| `tensorAction`, `AreTensorIsomorphic`, `areTensorIsomorphic_{refl,symm}` | `Hardness/TensorAction.lean` | Proved |
| `CanonicalForm`, `CanonicalForm.ofLexMin` | `GroupAction/Canonical.lean`, `GroupAction/CanonicalLexMin.lean` | Proved |

The research-scope `Prop`s in the GrochowQiao subtree
(`GL3InducesArrowPreservingPerm`, `GL3InducesAlgEquivOnPathSubspace`,
`RestrictedGL3OnPathOnlyTensor`, `PathOnlyAlgEquivObligation`) are
Statement only. `GrochowQiaoRigidity` is now proved, so they and the
conditional chains built on them are scheduled for deletion (plan § 6.3).
