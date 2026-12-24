/-
The case `n = 2` of "Calabi's Conjectures for Hypersurfaces": **Theorem 15** (Nadirashvili's
theorem), and one statement for all dimensions `n ≥ 2`.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last lines print the axioms used.

  `Planar.exists_profile`   the induction of Section 5 for holomorphic maps, with `δ₀ = 1/32`
  `Planar.theorem15`        Theorem 15
  `Main.all_dimensions`     for every `n ≥ 2`: a simply connected `n`-manifold with a complete minimal
                            immersion into the unit ball of `ℝ^{n+1}`

The proof is the one in the paper. The induction and the limit are `Profile.exists_limit`, the same as for
Theorem 1, applied to maps that are holomorphic on `D₁` and continuous on `D̄₁`.

To see what is claimed, read `Definitions.lean`, the abbreviation `Disk` in `Completeness.lean`, and the
statements in this file. `ConformalAt` is Mathlib's: the derivative is a positive multiple of an isometry.
-/
import Proposition16
import Profile
import Theorem1
import Mathlib.Analysis.Complex.LocallyUniformLimit

open MeasureTheory Set Metric Filter Topology Complex
open Immersed Rotation TopologicalSpace
open scoped Real ContDiff Manifold

noncomputable section

namespace Planar

/-- **The analytic half of Theorem 15**: a holomorphic map `u : D₁ → ℂ²` without zeros, with
`|X_u| ≤ 1/4`, that is large on infinitely many annuli. -/
theorem exists_profile : ∃ u : ℂ → Spinor.C2, DifferentiableOn ℂ u (ball 0 1) ∧
    Profile.LongProfile u := by
  -- `1/64 + 10 Σ δ_j² ≤ 1/64 + 20 δ₀² = 9/256` for `δ₀ = 1/32`
  obtain ⟨v, u, hv, -, hunif, -, -, hlong⟩ := Profile.exists_limit
    (Sol := fun u => DiffContOnCl ℂ u (ball 0 1)) (δs := 1 / 16) (Cs := 10) (δ₀ := 1 / 32)
    (fun _ h => h.continuousOn_ball) diffContOnCl_const (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) proposition16
  exact ⟨u, hunif.differentiableOn (Eventually.of_forall fun n => (hv n).differentiableOn) isOpen_ball,
    hlong⟩

/-- **Theorem 15** (Nadirashvili). There is a smooth complete conformal minimal immersion
`X : D₁ → B_1(0) ⊂ ℝ³` with `X(0) = 0` and `|X(z)| ≤ 1/4` on `D₁`.

The immersion is the restriction to `D₁` of a map `X` defined on `ℂ`; its values outside `D₁` play no
role. -/
theorem theorem15 : ∃ X : ℂ → EuclideanSpace ℝ (Fin 3),
    IsCompleteMinimalImmersion 𝓘(ℝ, ℂ) (fun z : Disk => X z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ConformalAt X z) ∧ X 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖X z‖ ≤ 1 / 4) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ ball 0 1 := by
  obtain ⟨u, hu, hne, hX, a, b, c, hab, hb, hlow, hdiv⟩ := exists_profile
  have hl : IsLong u a b c := ⟨fun j => (hab j).2.1, fun j => (hab j).2.2.1,
    fun j => (hab j).2.2.2.1, fun j => (hab j).2.2.2.2, hb, hlow, hdiv⟩
  have hB := isBase_disk
  refine ⟨Spinor.X u, ⟨Holomorphic.contMDiff_surf hu hB, ?_, ?_, ?_⟩,
    fun z hz => Holomorphic.conformalAt_X hu hz (hne z hz), Main.X_zero u, hX, fun z hz => ?_⟩
  · exact Holomorphic.isImmersive_surf hu (fun z => hne z z.2) hB
  · exact Holomorphic.isMinimal_surf Complex.finrank_real_complex hu hB
  · exact Holomorphic.isComplete_surf hu hl hB disk_compact
  · rw [mem_ball_zero_iff]
    exact (hX z hz).trans_lt (by norm_num)

end Planar

namespace Main

/-- **All dimensions.** For every `n ≥ 2` there are a simply connected smooth `n`-manifold `M` (Hausdorff,
second countable, without boundary) and a smooth complete minimal immersion `M → B_1(0) ⊂ ℝ^{n+1}`. This
is Theorem 15 for `n = 2` and Corollary 2 for `n ≥ 3`. -/
theorem all_dimensions (n : ℕ) (hn : 2 ≤ n) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (H : Type)
      (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace H M), Module.finrank ℝ E = n ∧ I.Boundaryless ∧ IsManifold I ∞ M ∧
        T2Space M ∧ SecondCountableTopology M ∧ SimplyConnectedSpace M ∧
        ∃ Φ : M → EuclideanSpace ℝ (Fin (n + 1)),
          IsCompleteMinimalImmersion I Φ ∧ ∀ p, Φ p ∈ ball 0 1 := by
  rcases hn.eq_or_lt with rfl | hn3
  · obtain ⟨X, hX, -, -, -, hb⟩ := Planar.theorem15
    exact ⟨ℂ, inferInstance, inferInstance, ℂ, inferInstance, 𝓘(ℝ, ℂ), Disk, inferInstance,
      inferInstance, Complex.finrank_real_complex, inferInstance, inferInstance, inferInstance,
      inferInstance, simplyConnected_disk, fun z => X z, hX, fun z => hb z z.2⟩
  · exact corollary2_manifold n hn3

end Main

#print axioms Planar.theorem15
#print axioms Main.all_dimensions
