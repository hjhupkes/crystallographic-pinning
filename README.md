# Crystallographic pinning for the cubic Nagumo equation on the square lattice

[Read the paper (PDF)](paper/crystallographic_pinning.pdf)

This Lean project verifies that for every positive diffusion coefficient, the upper endpoint of the pinning interval jumps up and the lower endpoint jumps down at every rational direction. The limits are taken over the punctured unit circle. In particular, the pinning interval has positive width around the balanced parameter in every rational direction.

## Results

The [definitions index](Definitions/README.md) lists the six numbered definitions and groups the remaining notation by topic. The [result index](Results/README.md) covers all 63 numbered theorems, propositions and lemmas in Sections 1–7 and Appendix A.

Each result file quotes the manuscript statement and checks the corresponding Lean declarations and their transitive axioms. Some files check several steps of an argument or a version specialized to its use in the proof. The correspondence between the quoted text and the formal statements is a mathematical judgment. The Fredholm observation in the footnote to Lemma 3.5 and the interpretation in Remark 7.15 are outside the formal claims.

## Build

Install Git and Lean's `elan` toolchain manager. From the repository root, run

```sh
lake exe cache get
lake build
```

The first command fetches Mathlib's build cache. The default build checks the definitions and all 63 result files, allowing only `propext`, `Classical.choice` and `Quot.sound` as axioms. Run `lake build Definitions` for the definition checks alone. To check Theorem 1.3, run

```sh
lake build Results.Theorem_1_3_CrystallographicPinning
```

PowerShell users can also select a result by its manuscript label, for example `./scripts/verify.ps1 -Result 'th:jump'`. The toolchain file pins Lean 4.36.0-rc2, and the Lake manifest locks Mathlib and its dependencies.

## Proof sources

- [Statement.lean](Crystal/Statement.lean) states `Crystal.square_grid_nagumo` with the cubic, the four lattice shifts, the profile conditions and both endpoint inequalities written out explicitly.
- [Paper.lean](Crystal/Paper.lean) gives Definition 1.1, Proposition 1.2 and Theorem 1.3 in the notation of the paper. [Isolation.lean](Crystal/Isolation.lean) assembles the three steps of Section 2 in `Crystal.endpoint_gap`.
- All proofs live in [Crystal](Crystal/). The cubic and the compactness argument for normalized crossings in [NagumoEquation.lean](Crystal/NagumoEquation.lean) and [Crossing.lean](Crystal/Crossing.lean) adapt parts of the one-dimensional proof in *Universal pinning for the cubic lattice Nagumo equation*. [Audit.lean](Crystal/Audit.lean) checks the axioms.
- [Results/statements.json](Results/statements.json) records the manuscript labels, statement hashes, Lean declarations and result files.
