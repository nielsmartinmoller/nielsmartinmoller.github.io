/-
The unit sphere `S^n` is simply connected for `n ≥ 2`, and products of simply connected spaces are
simply connected. (Neither statement is in Mathlib v4.37.1.)

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`.

Proof for spheres: a path is homotopic to one that is a normalized `C¹` path, whose
image has Hausdorff dimension at most 1. Two such paths miss a common point of the sphere, and the
complement of a point is contractible by stereographic projection.
-/
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.MetricSpace.HausdorffDimension

open Set Metric Filter Topology Module
open scoped ContDiff unitInterval NNReal ENNReal

noncomputable section

namespace SphereSimplyConnected

/-! ## Products of simply connected spaces -/

instance simplyConnected_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, fun x y => ⟨fun p q => ?_⟩⟩
  rw [← Path.Homotopic.prod_projLeft_projRight p, ← Path.Homotopic.prod_projLeft_projRight q]
  congr 1 <;> exact Subsingleton.elim _ _

/-! ## Homotopies on the sphere -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

/-- Paths that are pointwise at distance `< 2` (never antipodal) are homotopic, by the normalized
straight-line homotopy. -/
lemma homotopic_of_near {x y : S} (p q : Path x y) (h : ∀ t, ‖(p t : E) - q t‖ < 2) :
    Path.Homotopic p q := by
  let L : I × I → E := fun z => (1 - (z.1 : ℝ)) • (p z.2 : E) + (z.1 : ℝ) • (q z.2 : E)
  have hLc : Continuous L := by
    have h1 : Continuous fun z : I × I => (p z.2 : E) := by fun_prop
    have h2 : Continuous fun z : I × I => (q z.2 : E) := by fun_prop
    have h3 : Continuous fun z : I × I => (z.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
  have hL0 : ∀ z, L z ≠ 0 := by
    intro z hz
    have hs := z.1.2
    have h1 : (1 - (z.1 : ℝ)) • (p z.2 : E) = -((z.1 : ℝ) • (q z.2 : E)) := eq_neg_of_add_eq_zero_left hz
    have h2 := congrArg norm h1
    rw [norm_neg, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
      mul_one, Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1] at h2
    have h3 : (z.1 : ℝ) = 1 / 2 := by linarith
    rw [h3] at h1
    have h4 : (p z.2 : E) = -(q z.2 : E) := by
      have := congrArg (fun v : E => (2 : ℝ) • v) h1
      simp only [smul_neg, smul_smul] at this
      norm_num at this
      exact this
    have h5 := h z.2
    rw [h4, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, norm_eq_of_mem_sphere] at h5
    norm_num at h5
  have hmem : ∀ z, ‖L z‖⁻¹ • L z ∈ S := by
    intro z
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hL0 z))]
  have hval : ∀ (z : I × I) (a : S), L z = a → (⟨_, hmem z⟩ : S) = a := by
    intro z a ha
    ext
    simp only [ha, norm_eq_of_mem_sphere, inv_one, one_smul]
  refine ⟨{ toFun := fun z => ⟨_, hmem z⟩
            continuous_toFun := ?_
            map_zero_left := fun t => hval _ _ (by simp [L])
            map_one_left := fun t => hval _ _ (by simp [L])
            prop' := fun s t ht => ?_ }⟩
  · exact ((hLc.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hL0 z)).smul hLc).subtype_mk _
  · rcases ht with rfl | ht
    · refine hval _ _ ?_
      simp [L, ← add_smul]
    · rw [mem_singleton_iff] at ht
      subst ht
      refine hval _ _ ?_
      simp [L, ← add_smul]

/-- Paths that avoid a common point `v` are homotopic, through stereographic projection. -/
lemma homotopic_of_avoid {v : E} (hv : ‖v‖ = 1) {x y : S} (p q : Path x y)
    (hp : ∀ t, (p t : E) ≠ v) (hq : ∀ t, (q t : E) ≠ v) : Path.Homotopic p q := by
  set φ := stereographic hv with hφ
  have hsrc : ∀ w : S, (w : E) ≠ v → w ∈ φ.source := by
    intro w hw
    rw [hφ, stereographic_source, mem_compl_singleton_iff]
    exact fun h => hw (congrArg Subtype.val h)
  have hcont : ∀ r : Path x y, (∀ t, (r t : E) ≠ v) → Continuous fun t => φ (r t) := fun r hr =>
    φ.continuousOn.comp_continuous r.continuous fun t => hsrc _ (hr t)
  have hsymm : Continuous φ.symm := by
    rw [← continuousOn_univ, ← stereographic_target hv]
    exact φ.continuousOn_symm
  have hinv : ∀ r : Path x y, (∀ t, (r t : E) ≠ v) → ∀ t, φ.symm (φ (r t)) = r t := fun r hr t =>
    φ.left_inv (hsrc _ (hr t))
  refine ⟨{ toFun := fun z => φ.symm ((1 - (z.1 : ℝ)) • φ (p z.2) + (z.1 : ℝ) • φ (q z.2))
            continuous_toFun := ?_
            map_zero_left := fun t => by simp [hinv p hp t]
            map_one_left := fun t => by simp [hinv q hq t]
            prop' := fun s t ht => ?_ }⟩
  · refine hsymm.comp ?_
    have h3 : Continuous fun z : I × I => (z.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub h3).smul ((hcont p hp).comp continuous_snd)).add
      (h3.smul ((hcont q hq).comp continuous_snd))
  · have key : p t = q t → φ.symm ((1 - (s : ℝ)) • φ (p t) + (s : ℝ) • φ (q t)) = p t := by
      intro h
      rw [← h, ← add_smul, sub_add_cancel, one_smul, hinv p hp t]
    rcases ht with rfl | ht
    · exact key (by simp)
    · rw [mem_singleton_iff] at ht
      subst ht
      exact key (by simp)

/-- Every path on the sphere is homotopic to one whose image has Hausdorff dimension at most `1`. -/
lemma exists_small_path {x y : S} (p : Path x y) : ∃ q : Path x y, Path.Homotopic p q ∧
    dimH (range fun t => (q t : E)) ≤ 1 := by
  -- a smooth approximation of the extended path
  let f : ℝ → E := fun t => (p.extend t : E)
  have hf : Continuous f := continuous_subtypeVal.comp p.continuous_extend
  obtain ⟨g, hg, hgf, -⟩ := hf.exists_contDiff_approx 1 (continuous_const (y := (1 / 8 : ℝ)))
    fun _ => by norm_num
  -- correct the endpoints
  let g₁ : ℝ → E := fun t => g t + (1 - t) • ((x : E) - g 0) + t • ((y : E) - g 1)
  have hg₁ : ContDiff ℝ 1 g₁ := by
    have hg' : ContDiff ℝ 1 g := hg
    exact (hg'.add ((contDiff_const.sub contDiff_id).smul contDiff_const)).add
      (contDiff_id.smul contDiff_const)
  have hf0 : f 0 = x := by simp [f]
  have hf1 : f 1 = y := by simp [f]
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, ‖g₁ t - f t‖ ≤ 3 / 8 := by
    intro t ht
    have h1 := (hgf t).le
    have h2 := (hgf 0).le
    have h3 := (hgf 1).le
    rw [dist_eq_norm] at h1 h2 h3
    rw [hf0, norm_sub_rev] at h2
    rw [hf1, norm_sub_rev] at h3
    have e : g₁ t - f t = (g t - f t) + (1 - t) • ((x : E) - g 0) + t • ((y : E) - g 1) := by
      simp only [g₁]; abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2, norm_nonneg ((x : E) - g 0), norm_nonneg ((y : E) - g 1)]
  have hfn : ∀ t, ‖f t‖ = 1 := fun t => norm_eq_of_mem_sphere _
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, 5 / 8 ≤ ‖g₁ t‖ := by
    intro t ht
    have h1 := hnear t ht
    have h2 := norm_sub_norm_le (f t) (g₁ t)
    rw [norm_sub_rev, hfn] at h2
    linarith
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, g₁ t ≠ 0 := fun t ht h0 => by
    have := hlow t ht
    rw [h0, norm_zero] at this
    norm_num at this
  -- normalize
  let g₂ : ℝ → E := fun t => ‖g₁ t‖⁻¹ • g₁ t
  have hg₂n : ∀ t ∈ Icc (0 : ℝ) 1, g₂ t ∈ S := by
    intro t ht
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne t ht))]
  have hg₂c : ContDiffOn ℝ 1 g₂ (Icc 0 1) := fun t ht =>
    ((hg₁.contDiffAt.norm ℝ (hne t ht)).inv (norm_ne_zero_iff.mpr (hne t ht))).smul
      hg₁.contDiffAt |>.contDiffWithinAt
  have hg₂0 : g₂ 0 = x := by simp [g₂, g₁]
  have hg₂1 : g₂ 1 = y := by simp [g₂, g₁]
  let q : Path x y :=
    { toFun := fun t => ⟨g₂ t, hg₂n t t.2⟩
      continuous_toFun :=
        (hg₂c.continuousOn.comp_continuous continuous_subtypeVal fun t => t.2).subtype_mk _
      source' := Subtype.ext hg₂0
      target' := Subtype.ext hg₂1 }
  refine ⟨q, homotopic_of_near p q fun t => ?_, ?_⟩
  · have h1 : (q t : E) = g₂ t := rfl
    have h2 : (p t : E) = f t := by simp [f]
    rw [h1, h2]
    have h3 := hnear t t.2
    have h4 : ‖g₁ t - g₂ t‖ ≤ 3 / 8 := by
      have h5 := hlow t t.2
      have e : g₁ t - g₂ t = (1 - ‖g₁ t‖⁻¹) • g₁ t := by simp only [g₂]; rw [sub_smul, one_smul]
      have h0 : 0 < ‖g₁ t‖ := by linarith
      rw [e, norm_smul, Real.norm_eq_abs]
      have h6 : |1 - ‖g₁ t‖⁻¹| * ‖g₁ t‖ = |‖g₁ t‖ - 1| := by
        rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0]
        congr 1
        field_simp
      rw [h6, ← hfn t]
      exact (abs_norm_sub_norm_le _ _).trans h3
    have h5 : ‖f t - g₂ t‖ ≤ ‖g₁ t - f t‖ + ‖g₁ t - g₂ t‖ := by
      have e : f t - g₂ t = -(g₁ t - f t) + (g₁ t - g₂ t) := by abel
      rw [e, ← norm_neg (g₁ t - f t)]
      exact norm_add_le _ _
    linarith
  · have h1 : (range fun t => (q t : E)) ⊆ g₂ '' Icc 0 1 := by
      rintro _ ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    calc dimH (range fun t => (q t : E)) ≤ dimH (g₂ '' Icc 0 1) := dimH_mono h1
      _ ≤ dimH (Icc (0 : ℝ) 1) := (hg₂c.differentiableOn one_ne_zero).dimH_image_le
      _ ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
      _ = 1 := Real.dimH_univ

/-- A subset of `E` of dimension at most `1` does not contain the unit sphere, if `dim E ≥ 3`. -/
lemma exists_avoid [FiniteDimensional ℝ E] {n : ℕ} (hn : 2 ≤ n) (hE : finrank ℝ E = n + 1) {A : Set E} (hA : dimH A ≤ 1) :
    ∃ v : E, ‖v‖ = 1 ∧ v ∉ A := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  by_cases hvA : v ∈ A
  swap
  · exact ⟨v, hv, hvA⟩
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hsm : DifferentiableOn ℝ (stereoToFun v) {x : E | innerSL ℝ v x ≠ 1} :=
    (contDiffOn_stereoToFun (n := 1)).differentiableOn one_ne_zero
  have h1 : dimH (stereoToFun v '' (A ∩ {x : E | innerSL ℝ v x ≠ 1})) < finrank ℝ (ℝ ∙ v)ᗮ := by
    refine (hsm.mono inter_subset_right).dimH_image_le.trans_lt ?_
    refine ((dimH_mono inter_subset_left).trans hA).trans_lt ?_
    have : Fact (finrank ℝ E = n + 1) := ⟨hE⟩
    rw [Submodule.finrank_orthogonal_span_singleton (n := n) hv0]
    exact_mod_cast hn
  obtain ⟨w, hw⟩ := (dense_compl_of_dimH_lt_finrank h1).nonempty
  refine ⟨stereoInvFun hv w, norm_eq_of_mem_sphere _, fun hmem => hw ?_⟩
  refine ⟨stereoInvFun hv w, ⟨hmem, ?_⟩, stereo_right_inv hv w⟩
  have h2 : (stereoInvFun hv w : E) ≠ v := stereoInvFun_ne_north_pole hv w |> fun h h' =>
    h (Subtype.ext h')
  exact fun h3 => h2 ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hv (norm_eq_of_mem_sphere _)).mp h3).symm

/-- **The unit sphere of a Euclidean space of dimension `n + 1 ≥ 3` is simply connected.** -/
theorem simplyConnected_sphere [FiniteDimensional ℝ E] {n : ℕ} (hn : 2 ≤ n) (hE : finrank ℝ E = n + 1) :
    SimplyConnectedSpace S := by
  rw [simply_connected_iff_paths_homotopic']
  constructor
  · rw [← isPathConnected_iff_pathConnectedSpace]
    refine isPathConnected_sphere ?_ _ zero_le_one
    rw [← finrank_eq_rank, hE]
    exact_mod_cast (by omega : 1 < n + 1)
  · intro x y p q
    obtain ⟨p', hp, hp'⟩ := exists_small_path p
    obtain ⟨q', hq, hq'⟩ := exists_small_path q
    obtain ⟨v, hv, hvA⟩ := exists_avoid hn hE
      (A := (range fun t => (p' t : E)) ∪ range fun t => (q' t : E)) (by
        rw [dimH_union]; exact max_le hp' hq')
    have h := homotopic_of_avoid hv p' q' (fun t h => hvA (Or.inl ⟨t, h⟩))
      fun t h => hvA (Or.inr ⟨t, h⟩)
    exact (hp.trans h).trans hq.symm

end SphereSimplyConnected

#print axioms SphereSimplyConnected.simplyConnected_sphere
