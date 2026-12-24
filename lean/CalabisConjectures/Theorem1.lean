/-
**Theorem 1** and **Corollary 2** of "Calabi's Conjectures for Hypersurfaces".

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`. The last lines print the axioms used.

  `Main.theorem1`                 Theorem 1
  `Main.theorem1_explicit`        Theorem 1 with the form of `Φ` and the bounds stated below it
  `Main.corollary2`               Corollary 2, with the manifolds named there
  `Main.corollary2_manifold`      Corollary 2 as one existence statement about `n`-manifolds
  `Main.simplyConnected_product`  `D₁ × S^{n-2}` is simply connected for `n ≥ 4`
  `Main.universal_cover`          the case `n = 3`, with the explicit map on `D₁ × ℝ`
  `Main.cover_diffeomorph`        `D₁ × ℝ` is diffeomorphic to `ℝ³`

Here `D₁ = {z ∈ ℂ : |z| < 1}` is the open unit disk.

The paper uses that `S^{n-2}` is simply connected for `n ≥ 4`. Mathlib does not have this, so it is proved in
`SphereSimplyConnected.lean`. That `D₁ × ℝ` is the universal cover of `D₁ × S¹` is only used as a name here:
what is proved is that it is simply connected and that the explicit map on it has the stated properties.

To see what is claimed it is enough to read `Definitions.lean`, the abbreviations `Disk` (in
`Completeness.lean`) and `Sph` (in `Proposition9.lean`), and the statements in this file.
-/
import Profile
import Completeness
import SphereSimplyConnected

open MeasureTheory Set Metric Filter Topology Complex
open Immersed Rotation TopologicalSpace
open scoped Real ContDiff Manifold

noncomputable section

namespace Main

/-! ## The profile and the rotational map -/

/-- The profile curve data of Theorem 1, from the induction. -/
lemma exists_data (k : ℕ) (hk : 1 ≤ k) : ∃ (u : ℂ → Spinor.C2) (a b c : ℕ → ℝ),
    Regularity.IsSolutionOpen k u ∧ (∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0) ∧
    (∀ z ∈ ball (0 : ℂ) 1, ‖Spinor.X u z‖ ≤ 1 / 4) ∧ IsLong u a b c := by
  obtain ⟨u, hs, hne, hX, a, b, c, hab, hb, hlow, hdiv⟩ := Profile.exists_profile k hk
  exact ⟨u, a, b, c, hs, hne, hX, ⟨fun j => (hab j).2.1, fun j => (hab j).2.2.1,
    fun j => (hab j).2.2.2.1, fun j => (hab j).2.2.2.2, hb, hlow, hdiv⟩⟩

lemma abs_third_le {P : Spinor.R3} (h : ‖P‖ ≤ 1 / 4) : 3 / 4 ≤ 1 + P 2 ∧ 1 + P 2 ≤ 5 / 4 := by
  have h1 : |P 2| ≤ ‖P‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le P 2
  have h2 := abs_le.mp (h1.trans h)
  constructor <;> linarith [h2.1, h2.2]

/-- `|½ (P₁, P₂, (1 + P₃) w)| ≤ 5/8` if `|P| ≤ 1/4` and `|w| = 1`. -/
lemma norm_rot_le {m : ℕ} {u : ℂ → Spinor.C2} {z : ℂ} (h : ‖Spinor.X u z‖ ≤ 1 / 4)
    {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ = 1) : ‖rot u (z, w)‖ ≤ 5 / 8 := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp ?_
  have h1 := Spinor.normSq_R3 (Spinor.X u z)
  have h2 : ‖Spinor.X u z‖ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 := (abs_third_le h).2
  rw [rot, norm_smul, mul_pow, normSq_emb, norm_smul, hw, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [Spinor.t]
  nlinarith

lemma X_zero (u : ℂ → Spinor.C2) : Spinor.X u 0 = 0 := by
  ext l; simp [Spinor.X, Spinor.reVec]

/-! ## Theorem 1 -/

/-- **Theorem 1 with the explicit form of the immersion.** For every `n ≥ 3` there is a smooth
complete minimal immersion `Φ : D₁ × S^{n-2} → B_1(0) ⊂ ℝ^{n+1}`,
`Φ(z, w) = ½ (X₁(z), X₂(z), (1 + X₃(z)) w)`, where `X : D₁ → ℝ³` satisfies `X(0) = 0` and `|X| ≤ 1/4`;
hence `3/4 ≤ 1 + X₃ ≤ 5/4` and `|Φ| ≤ 5/8`. -/
theorem theorem1_explicit (n : ℕ) (hn : 3 ≤ n) :
    ∃ (X : Disk → EuclideanSpace ℝ (Fin 3)) (Φ : Disk × Sph (n - 2) → EuclideanSpace ℝ (Fin (n + 1))),
      IsCompleteMinimalImmersion (𝓘(ℝ, ℂ).prod (𝓡 (n - 2))) Φ ∧
      (∀ (z : Disk) (w : Sph (n - 2)),
        Φ (z, w) ⟨0, by omega⟩ = 1 / 2 * X z 0 ∧ Φ (z, w) ⟨1, by omega⟩ = 1 / 2 * X z 1 ∧
        ∀ i : Fin (n - 2 + 1),
          Φ (z, w) ⟨i + 2, by omega⟩ = 1 / 2 * ((1 + X z 2) * (w : EuclideanSpace ℝ _) i)) ∧
      X ⟨0, by simp⟩ = 0 ∧ (∀ z, ‖X z‖ ≤ 1 / 4) ∧ (∀ z, 3 / 4 ≤ 1 + X z 2 ∧ 1 + X z 2 ≤ 5 / 4) ∧
      (∀ p, ‖Φ p‖ ≤ 5 / 8) ∧ ∀ p, Φ p ∈ ball 0 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨u, a, b, c, hu, hne, hX, hl⟩ := exists_data k (by omega)
  have hb := isBase_disk
  have hf := isFibre_sphere k
  have hnorm : ∀ p : Disk × Sph k, ‖rotMap u Subtype.val Subtype.val p‖ ≤ 5 / 8 := fun p =>
    norm_rot_le (hX _ p.1.2) (hf.norm p.2)
  refine ⟨fun z => Spinor.X u z, rotMap u Subtype.val Subtype.val, ⟨?_, ?_, ?_, ?_⟩,
    fun z w => ⟨rfl, rfl, fun i => rfl⟩, X_zero u, fun z => hX z z.2,
    fun z => abs_third_le (hX z z.2), hnorm, fun p => ?_⟩
  · exact contMDiff_rotMap hu hb hf
  · exact isImmersive_rotMap hu (fun z => hne z z.2) hb hf
  · exact isMinimal_rotMap Complex.finrank_real_complex finrank_euclideanSpace_fin hu
      (fun z => hne z z.2) hb hf
  · exact isComplete_rotMap hu (fun z hz => (abs_third_le (hX z hz)).1) hl hb hf disk_compact
      fun p R _ => ⟨univ, isCompact_univ, fun _ _ _ _ => mem_univ _⟩
  · rw [mem_ball_zero_iff]
    exact (hnorm p).trans_lt (by norm_num)

/-- **Theorem 1.** In all dimensions `n ≥ 3`, there exist complete smooth minimal immersions
`Φ : D₁ × S^{n-2} → B_1(0) ⊂ ℝ^{n+1}`.

Here `Disk` is the open unit disk `D₁ = {|z| < 1}` in `ℂ = ℝ²`, `Sph k` is the unit sphere in `ℝ^{k+1}`,
and the manifold structures are those of Mathlib. -/
theorem theorem1 (n : ℕ) (hn : 3 ≤ n) :
    ∃ Φ : Disk × Sph (n - 2) → EuclideanSpace ℝ (Fin (n + 1)),
      IsCompleteMinimalImmersion (𝓘(ℝ, ℂ).prod (𝓡 (n - 2))) Φ ∧ ∀ p, Φ p ∈ ball 0 1 := by
  obtain ⟨-, Φ, hΦ, -, -, -, -, -, hb⟩ := theorem1_explicit n hn
  exact ⟨Φ, hΦ, hb⟩

/-! ## Corollary 2 -/

instance simplyConnected_disk : SimplyConnectedSpace Disk := by
  have h1 : Convex ℝ (Disk : Set ℂ) := convex_ball 0 1
  have h2 : ContractibleSpace Disk := h1.contractibleSpace ⟨0, by simp⟩
  infer_instance

/-- For `n ≥ 4` the manifold `D₁ × S^{n-2}` of Theorem 1 is simply connected. -/
theorem simplyConnected_product (n : ℕ) (hn : 4 ≤ n) : SimplyConnectedSpace (Disk × Sph (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : SimplyConnectedSpace (Sph k) :=
    SphereSimplyConnected.simplyConnected_sphere (n := k) (by omega) finrank_euclideanSpace_fin
  exact SphereSimplyConnected.simplyConnected_prod

/-- For `n = 3`, the lift `Φ_ℝ(z, θ) = ½ (X₁, X₂, (1 + X₃) cos θ, (1 + X₃) sin θ)` to the universal
cover `D₁ × ℝ` is a smooth complete minimal immersion into `B_1(0) ⊂ ℝ⁴`. -/
theorem universal_cover : ∃ (X : Disk → EuclideanSpace ℝ (Fin 3))
    (Φ : Disk × ℝ → EuclideanSpace ℝ (Fin 4)),
    IsCompleteMinimalImmersion (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ (z : Disk) (θ : ℝ), Φ (z, θ) = !₂[1 / 2 * X z 0, 1 / 2 * X z 1,
        1 / 2 * ((1 + X z 2) * Real.cos θ), 1 / 2 * ((1 + X z 2) * Real.sin θ)]) ∧
      X ⟨0, by simp⟩ = 0 ∧ (∀ z, ‖X z‖ ≤ 1 / 4) ∧ (∀ p, ‖Φ p‖ ≤ 5 / 8) ∧ ∀ p, Φ p ∈ ball 0 1 := by
  obtain ⟨u, a, b, c, hu, hne, hX, hl⟩ := exists_data 1 le_rfl
  have hb := isBase_disk
  have hf := isFibre_line
  have hnorm : ∀ p : Disk × ℝ, ‖rotMap u Subtype.val circ p‖ ≤ 5 / 8 := fun p =>
    norm_rot_le (hX _ p.1.2) (hf.norm p.2)
  refine ⟨fun z => Spinor.X u z, rotMap u Subtype.val circ, ⟨?_, ?_, ?_, ?_⟩, fun z θ => ?_,
    X_zero u, fun z => hX z z.2, hnorm, fun p => ?_⟩
  · exact contMDiff_rotMap hu hb hf
  · exact isImmersive_rotMap hu (fun z => hne z z.2) hb hf
  · exact isMinimal_rotMap Complex.finrank_real_complex (Module.finrank_self ℝ) hu
      (fun z => hne z z.2) hb hf
  · exact isComplete_rotMap hu (fun z hz => (abs_third_le (hX z hz)).1) hl hb hf disk_compact
      line_compact
  · ext i
    fin_cases i <;> rfl
  · rw [mem_ball_zero_iff]
    exact (hnorm p).trans_lt (by norm_num)

instance simplyConnected_cover : SimplyConnectedSpace (Disk × ℝ) :=
  SphereSimplyConnected.simplyConnected_prod

/-- `D₁ × ℝ` is diffeomorphic to `ℝ³`. -/
theorem cover_diffeomorph : Nonempty (Diffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Disk × ℝ) (EuclideanSpace ℝ (Fin 3)) ∞) := by
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
      finrank_euclideanSpace_fin])
  let h : ℂ ≃ₜ Disk := Homeomorph.unitBall
  have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact (Homeomorph.contDiff_unitBall (E := ℂ)).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h.symm :=
    (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (E := ℂ)).contMDiffOn.comp_contMDiff
      contMDiff_diskVal fun x => x.2
  refine ⟨{ toFun := fun x => L (h.symm x.1, x.2)
            invFun := fun y => (h (L.symm y).1, (L.symm y).2)
            left_inv := fun x => by simp
            right_inv := fun y => by simp
            contMDiff_toFun := ?_
            contMDiff_invFun := ?_ }⟩
  · exact L.contDiff.contMDiff.comp ((h2.comp contMDiff_fst).prodMk_space contMDiff_snd)
  · exact (h1.comp (contDiff_fst.comp L.symm.contDiff).contMDiff).prodMk
      (contDiff_snd.comp L.symm.contDiff).contMDiff

/-- **Corollary 2.** For every integer `n ≥ 3` there is a smooth complete minimal immersion of a simply
connected `n`-manifold `Mⁿ` into `B_1(0) ⊂ ℝ^{n+1}`, namely `Mⁿ = D₁ × S^{n-2}` for `n ≥ 4`, and
`Mⁿ = D₁ × ℝ`, which is diffeomorphic to `ℝ³`, for `n = 3`. -/
theorem corollary2 (n : ℕ) (hn : 3 ≤ n) :
    (4 ≤ n → SimplyConnectedSpace (Disk × Sph (n - 2)) ∧
      ∃ Φ : Disk × Sph (n - 2) → EuclideanSpace ℝ (Fin (n + 1)),
        IsCompleteMinimalImmersion (𝓘(ℝ, ℂ).prod (𝓡 (n - 2))) Φ ∧ ∀ p, Φ p ∈ ball 0 1) ∧
    (n = 3 → SimplyConnectedSpace (Disk × ℝ) ∧
      Nonempty (Diffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Disk × ℝ)
        (EuclideanSpace ℝ (Fin 3)) ∞) ∧
      ∃ Φ : Disk × ℝ → EuclideanSpace ℝ (Fin (n + 1)),
        IsCompleteMinimalImmersion (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) Φ ∧ ∀ p, Φ p ∈ ball 0 1) := by
  refine ⟨fun h4 => ⟨simplyConnected_product n h4, theorem1 n hn⟩, ?_⟩
  rintro rfl
  obtain ⟨-, Φ, hΦ, -, -, -, -, hb⟩ := universal_cover
  exact ⟨simplyConnected_cover, cover_diffeomorph, Φ, hΦ, hb⟩

/-- **Corollary 2 as one existence statement.** For every `n ≥ 3` there are a simply connected smooth
`n`-manifold `M` (Hausdorff, second countable, without boundary) and a smooth complete minimal
immersion `M → B_1(0) ⊂ ℝ^{n+1}`. -/
theorem corollary2_manifold (n : ℕ) (hn : 3 ≤ n) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (H : Type)
      (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace H M), Module.finrank ℝ E = n ∧ I.Boundaryless ∧ IsManifold I ∞ M ∧
        T2Space M ∧ SecondCountableTopology M ∧ SimplyConnectedSpace M ∧
        ∃ Φ : M → EuclideanSpace ℝ (Fin (n + 1)),
          IsCompleteMinimalImmersion I Φ ∧ ∀ p, Φ p ∈ ball 0 1 := by
  obtain ⟨h4, h3⟩ := corollary2 n hn
  rcases hn.eq_or_lt with rfl | hn4
  · obtain ⟨hsc, -, Φ, hΦ, hb⟩ := h3 rfl
    refine ⟨ℂ × ℝ, inferInstance, inferInstance, ModelProd ℂ ℝ, inferInstance,
      𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ), Disk × ℝ, inferInstance, inferInstance, ?_, inferInstance,
      inferInstance, inferInstance, inferInstance, hsc, Φ, hΦ, hb⟩
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
  · obtain ⟨hsc, Φ, hΦ, hb⟩ := h4 hn4
    refine ⟨ℂ × EuclideanSpace ℝ (Fin (n - 2)), inferInstance, inferInstance,
      ModelProd ℂ (EuclideanSpace ℝ (Fin (n - 2))), inferInstance, 𝓘(ℝ, ℂ).prod (𝓡 (n - 2)),
      Disk × Sph (n - 2), inferInstance, inferInstance, ?_, inferInstance, inferInstance,
      inferInstance, inferInstance, hsc, Φ, hΦ, hb⟩
    rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    omega

end Main

#print axioms Main.theorem1
#print axioms Main.theorem1_explicit
#print axioms Main.corollary2
#print axioms Main.corollary2_manifold
#print axioms Main.universal_cover
#print axioms Main.cover_diffeomorph
