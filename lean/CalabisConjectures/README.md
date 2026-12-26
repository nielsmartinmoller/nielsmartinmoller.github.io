[Back to: Niels Martin Møller - Lean formalizations](https://nielsmartinmoller.github.io/lean.html)

# Lean verification of "Calabi's Conjectures for Hypersurfaces"

Paper by Niels Martin Møller. Theorem 1, Corollary 2 and the case n = 2 (Theorem 15, Nadirashvili's theorem)
are proved in full, with Lean 4.37.1 and Mathlib v4.37.1. There is no `sorry`, and only the standard axioms
`propext`, `Classical.choice`, `Quot.sound` are used.

Numbers of statements and equations, and the names of the constants, are those of the version of the paper
with this title. Its results run from Theorem 1 to Proposition 16.

## What to read

To see what is claimed, read the definitions at the top of `Definitions.lean`, the abbreviations `Disk`
(in `Completeness.lean`) and `Sph` (in `Proposition9.lean`), and the statements in `Theorem1.lean` and
`Theorem15.lean`. `DefinitionChecks.lean` tests the definitions; no other file depends on it.

| File | Contents | Main statements |
|---|---|---|
| `Definitions.lean` | immersion, minimal, complete (Section 2) | `Immersed.IsCompleteMinimalImmersion` |
| `Lemma7.lean` | Lemma 7, definitions (2.2)-(2.5) | `Spinor.lemma7` |
| `Lemma8.lean` | Lemma 8 (Appendix) | `Regularity.lemma8` |
| `Proposition9.lean` | Proposition 9, geometry of `X_u` and `Phi_u` | `Rotation.proposition9` |
| `Lemma10.lean` | Lemma 10, Cauchy-Pompeiu (2.14) | `TwoScale.lemma10` |
| `Lemma11.lean` | Lemma 11, zero removal | `ZeroRemoval.lemma11` |
| `Lemma12.lean` | Lemma 12, direction field | `Spinor.lemma12` |
| `Lemma13.lean` | Lemma 13, polynomial waves | `BoundaryWave.lemma13` |
| `Proposition14.lean` | Proposition 14, inductive step | `Step.proposition14`, `Step.proposition14_explicit` |
| `Profile.lean` | Section 5: induction and limit | `Profile.exists_profile` |
| `Completeness.lean` | Section 5: completeness | `Rotation.isComplete_rotMap` |
| `SphereSimplyConnected.lean` | `S^n` is simply connected, `n >= 2` | `SphereSimplyConnected.simplyConnected_sphere` |
| `Theorem1.lean` | Theorem 1, Corollary 2 | `Main.theorem1`, `Main.theorem1_explicit`, `Main.corollary2` |
| `HolomorphicProfile.lean` | Section 6: `X_u` for holomorphic `u` | `Holomorphic.holomorphic_surface`, `Holomorphic.isComplete_surf` |
| `Proposition16.lean` | Proposition 16, inductive step for n = 2 | `Planar.proposition16` |
| `Theorem15.lean` | Theorem 15, all dimensions n >= 2 | `Planar.theorem15`, `Main.all_dimensions` |
| `DefinitionChecks.lean` | tests of the definitions | `isMinimal_iff_chart` and two counterexamples |

`Main.theorem1` is Theorem 1 as stated. `Main.theorem1_explicit` adds the form of the immersion and the
bounds given below it (`X(0) = 0`, `|X| <= 1/4`, `|Phi| <= 5/8`). `Main.corollary2` names the manifolds
`D_1 x S^{n-2}` and `D_1 x R`, and includes that `D_1 x R` is diffeomorphic to `R^3`.

`Planar.theorem15` is Theorem 15: a smooth complete conformal minimal immersion of the disk into the unit
ball of `R^3`, with `X(0) = 0` and `|X| <= 1/4`. `Main.all_dimensions` is not in the paper. It combines
Theorem 15 with Corollary 2: for every n >= 2 some simply connected n-manifold has a complete minimal
immersion into the unit ball of `R^{n+1}`.

## Order of the files

The files follow the numbering of the paper, with these exceptions:

- Lemma 10 is proved before Lemma 8, because the Cauchy-Pompeiu formula (2.14) is in `Lemma10.lean`.
  Lemma 10 does not use Lemma 8.
- n = 2 and n >= 3 share parts of the proof. The size estimate of Step 2 in Proposition 14
  (`Step.size_estimate`), the infinite induction and its limit (`Profile.exists_limit`), and the length
  estimate for the annuli (`Rotation.length_ge`) are each proved once and used in both cases.
- `Spinor.lemma7`, `Regularity.lemma8`, `Rotation.proposition9` and `TwoScale.lemma10` state the results as in
  the paper. The later files use the parts from which these are put together.

## Where the Lean proof differs from the text

The proofs follow the paper, with the same constants `C_1, ..., C_5`, `delta_*`, `C_*` in Proposition 14.
The steps below are done differently, so the wording of the paper is not itself checked there.

- **Lemma 8, (A.2).** The Hoelder constant `2^{21/4}` is left as an integral. The bound `|Cg| <= 4M` is not
  needed.
- **Lemma 8, (A.3).** Both sides are tested against test functions, instead of mollifying `U`.
- **Lemma 8, Step 1.** The limit of the difference quotients is identified by a theorem on limits of
  derivatives, instead of integrating the quotients.
- **Lemma 8, Step 4.** `Q_k(u)` is treated as a smooth function of `u(z)`, a radial integral and `z`, instead
  of by sums, products and quotients.
- **Proposition 9, minimality.** The trace of the second fundamental form is computed for an arbitrary
  orthonormal frame of curves, not only for the frame in the paper. The formula for `Delta X_u` is proved, but
  the minimality proof uses the equation for `u` directly. The statement is for open subsets of the disk on
  which `u` has no zeros.
- **Proposition 9, boundary curve.** It is `C^1` by uniform convergence of the derivatives as `r -> 1`,
  instead of passing to the limit in the integral formula.
- **Cauchy-Pompeiu (2.14).** The radial integral starts at 0, without the limit `rho -> 0`.
- **Lemma 10(a).** Continuity comes from dominated convergence, instead of truncating the singularity.
- **Lemma 11 and Proposition 14, fixed points.** The contraction is iterated in the weighted sup norm, instead
  of quoting Banach's fixed-point theorem.
- **Lemma 11, choice of `p_j`.** Only the dimension count `8/3 < 4` is used, not the direct covering argument
  given in parentheses.
- **Lemma 12.** Mathlib's theorem that a differentiable curve in the plane has dense complement replaces the
  measure-zero argument.
- **Lemma 13.** The two components of `sigma` are approximated separately, `C_sigma` contains a Lipschitz
  constant of `q` instead of `sup |q'|`, and the maximum principle is applied to `|q|` directly.
- **Proposition 14, Step 2.** `r^n (1 - r) <= 1/n` is proved with Bernoulli's inequality, instead of a
  geometric sum.
- **Section 5, limit.** The factor 1/2 in (5.2) comes from an induction, instead of a product.
  `X_{u_j} -> X_u` and `Q_k(u_j) -> Q_k(u)` are proved pointwise, with dominated convergence for the integrals,
  instead of locally uniformly. Indices start at 0.
- **Section 5, completeness.** Distances are infima over `C^1` curves (Mathlib's Riemannian distance), not
  piecewise `C^1` curves. The length estimate starts at any point, sums over the times that the curve spends
  in the annuli instead of the intervals `[tau_j^-, tau_j^+]`, and convergence in the induced distance is
  checked in a chart.
- **Corollary 2.** That `S^{n-2}` is simply connected for n >= 4 is proved here, because it is not in Mathlib.
- **Section 6.** The gradient identity for holomorphic `u` comes from a holomorphic primitive of `F(u)`, not
  from the calculation for Proposition 9. As there, minimality is proved for arbitrary orthonormal frames.

Some statements are phrased slightly differently. For example, `sup |u^+ - u| < eta` is stated as
`|u^+ - u| <= eta'` for some `eta' < eta`.

## Not formalized

- Remarks 3 to 6. In particular, the statements in Remark 3 about Conjecture 1(b) and about the second
  fundamental form are not formalized.
- That `D_1 x R` is the universal cover of `D_1 x S^1`. What is proved is that `D_1 x R` is simply connected
  and diffeomorphic to `R^3`, and that the explicit map on it is a complete minimal immersion.
- The comparison with known proofs at the end of Section 6.

## Build

    lake exe cache get
    lake build

The versions are fixed by `lean-toolchain` and `lake-manifest.json`. Every file except `Definitions.lean`
prints the axioms of its main statements. To replay the proofs of this project in Lean's kernel,
one file at a time (checking all files in one call needs more than 8 GB of memory):

    for f in *.lean; do lake env leanchecker ${f%.lean} || echo "failed: $f"; done
