# Lean formalization

The local proof modules have the same bytes as the successfully
elaborated campaign files. The namespace `CampaignII` is preserved
to make the declaration names and verification records comparable.

Lean **4.19.0**, Mathlib commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
Install the pinned toolchain with Elan; preserve `lake-manifest.json`.

## Build and audit

From `lean/`:

```sh
lake exe cache get Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake clean campaign_ii
lake build
lake env lean -j 1 Audit.lean
```

From the repository root, after dependency installation:

```sh
python3 verification/verify_formal.py --output verification/lean-replay
python3 verification/verify_integrity.py
```

The replay output directory must be new. The archived original
checks used the pinned compiled dependency objects. The focused
audit reports 23 declarations with only `propext`,
`Classical.choice` and `Quot.sound`. See
[the correspondence](CORRESPONDENCE.md) and
[the verification records](../verification/lean-2026-11-30/).
No standalone clean build is claimed.

The packaged root and audit were also checked successfully against the
byte-matched pinned objects (23 standard-axiom reports).
