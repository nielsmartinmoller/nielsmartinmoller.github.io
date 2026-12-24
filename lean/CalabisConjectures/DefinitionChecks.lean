/-
Checks that the definitions in `Definitions.lean` have their usual meaning. Nothing in the proof of
Theorem 1 depends on this file.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`.

  `isMinimal_iff_chart`     `IsMinimal` is the classical condition `tr_g II = 0` in charts
  `sphere_not_minimal`      the round sphere `S² ⊂ ℝ³` is not minimal
  `flat_disk_not_complete`  the open unit disk with the flat metric is not complete
-/
import Theorem1

open MeasureTheory Set Metric Filter Topology Immersed Rotation
open scoped Real ContDiff Manifold ENNReal

noncomputable section

namespace DefinitionChecks

/-! ## 1. `IsMinimal` is the textbook condition `tr_g II = 0` -/

section chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- First and second derivative of `g ∘ γ`. -/
lemma second_deriv_comp {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {g : E₁ → F}
    {γ : ℝ → E₁} (hg : ContDiffAt ℝ 2 g (γ 0)) (hγ : ContDiffAt ℝ 2 γ 0) :
    deriv (fun s => g (γ s)) 0 = fderiv ℝ g (γ 0) (deriv γ 0) ∧
      deriv (deriv fun s => g (γ s)) 0 =
        fderiv ℝ (fderiv ℝ g) (γ 0) (deriv γ 0) (deriv γ 0) +
          fderiv ℝ g (γ 0) (deriv (deriv γ) 0) := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => g (γ s)) (fderiv ℝ g (γ s) (deriv γ s)) s := by
    filter_upwards [hγ.eventually (by simp), hγ.continuousAt.eventually (hg.eventually (by simp))]
      with s h2 h3
    exact (h3.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (h2.differentiableAt (by simp)).hasDerivAt
  refine ⟨h1.self_of_nhds.deriv, ?_⟩
  have h2 : deriv (fun s => g (γ s)) =ᶠ[𝓝 0] fun s => fderiv ℝ g (γ s) (deriv γ s) :=
    h1.mono fun s hs => hs.deriv
  have h3 : DifferentiableAt ℝ (fderiv ℝ g) (γ 0) :=
    ContDiffAt.differentiableAt (n := 1) (hg.fderiv_right (by norm_num)) one_ne_zero
  have h4 := (h3.hasFDerivAt.comp_hasDerivAt 0 (hγ.differentiableAt (by simp)).hasDerivAt).clm_apply
    (differentiableAt_deriv hγ).hasDerivAt
  rw [h2.deriv_eq]
  exact h4.deriv

/-- **The definition agrees with the classical one.** Let `f = Φ ∘ φ⁻¹` be `Φ` in the chart `φ`
at `p`. Then `Φ` is minimal iff at every `p`, for every normal vector `ν` and every basis `e_i` of
the coordinate space that is orthonormal for the first fundamental form
`g(v, w) = ⟨Df v, Df w⟩`, the trace `Σ_i II_ν(e_i, e_i)` of the second fundamental form
`II_ν(v, w) = ⟨D²f(v, w), ν⟩` is zero. -/
theorem isMinimal_iff_chart [IsManifold I ∞ M] [I.Boundaryless] {Φ : M → F}
    (hΦ : ContMDiff I 𝓘(ℝ, F) ∞ Φ) : IsMinimal I Φ ↔
      ∀ (p : M) (ν : F), (∀ v : E, inner ℝ (fderiv ℝ (Φ ∘ (extChartAt I p).symm) (extChartAt I p p) v)
          ν = 0) →
        ∀ e : Fin (Module.finrank ℝ E) → E,
          Orthonormal ℝ (fun i => fderiv ℝ (Φ ∘ (extChartAt I p).symm) (extChartAt I p p) (e i)) →
          ∑ i, inner ℝ (fderiv ℝ (fderiv ℝ (Φ ∘ (extChartAt I p).symm)) (extChartAt I p p)
            (e i) (e i)) ν = 0 := by
  refine forall_congr' fun p => forall_congr' fun ν => ?_
  set φ := extChartAt I p with hφ
  set f : E → F := Φ ∘ φ.symm with hf
  have htn : φ.target ∈ 𝓝 (φ p) := extChartAt_target_mem_nhds p
  have hsn : φ.source ∈ 𝓝 p := extChartAt_source_mem_nhds p
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt htn
  have hφs : ContMDiffAt I 𝓘(ℝ, E) ∞ φ p := contMDiffAt_extChartAt
  have hfC : ContDiffAt ℝ ∞ f (φ p) := contMDiffAt_iff_contDiffAt.mp
    (hΦ.contMDiffAt.comp (φ p) hsymm)
  have hf2 : ContDiffAt ℝ 2 f (φ p) := hfC.of_le (by norm_cast)
  have hpp : φ.symm (φ p) = p := φ.left_inv (mem_extChartAt_source p)
  -- normal vectors are the same
  have hnormal : (∀ v : TangentSpace I p, inner ℝ (mvfderiv I Φ p v) ν = 0) ↔
      ∀ v : E, inner ℝ (fderiv ℝ f (φ p) v) ν = 0 := by
    constructor
    · intro h v
      let D : E →L[ℝ] F := (mvfderiv I Φ (φ.symm (φ p))).comp (mfderiv 𝓘(ℝ, E) I φ.symm (φ p))
      have e1 : HasFDerivAt f D (φ p) :=
        ((hΦ.mdifferentiable (by simp) _).hasMFDerivAt.comp _
          (hsymm.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
      have e2 := e1.fderiv
      have e3 : ∀ q, q = p → ∀ w : TangentSpace I q, inner ℝ (mvfderiv I Φ q w) ν = 0 := by
        rintro q rfl; exact h
      rw [e2]
      exact e3 _ hpp _
    · intro h v
      have e0 : Φ =ᶠ[𝓝 p] f ∘ φ := by
        filter_upwards [hsn] with q hq
        simp [hf, φ.left_inv hq]
      have e1 : HasMFDerivAt I 𝓘(ℝ, F) (f ∘ φ) p
          ((fderiv ℝ f (φ p)).comp (mfderiv I 𝓘(ℝ, E) φ p)) :=
        (hfC.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp p
          (hφs.mdifferentiableAt (by simp)).hasMFDerivAt
      have e2 : mfderiv I 𝓘(ℝ, F) Φ p = (fderiv ℝ f (φ p)).comp (mfderiv I 𝓘(ℝ, E) φ p) :=
        (e1.congr_of_eventuallyEq e0).mfderiv
      have e3 : mvfderiv I Φ p v = fderiv ℝ f (φ p) (mfderiv I 𝓘(ℝ, E) φ p v) :=
        congrArg (fun L : TangentSpace I p →L[ℝ] F => L v) e2
      rw [e3]
      exact h _
  rw [← hnormal]
  refine forall_congr' fun hν => ?_
  have hν' := hnormal.mp hν
  constructor
  · -- coordinate lines as curves
    intro h e he
    have hl : ∀ i, ContDiff ℝ ∞ fun s : ℝ => φ p + s • e i := fun i => by fun_prop
    have h0 : ∀ i, (fun s : ℝ => φ p + s • e i) 0 = φ p := fun i => by simp
    have hd1 : ∀ i, deriv (fun s : ℝ => φ p + s • e i) = fun _ => e i := fun i => by
      funext s
      simpa using (((hasDerivAt_id s).smul_const (e i)).const_add (φ p)).deriv
    have key := fun i => second_deriv_comp (g := f) (γ := fun s : ℝ => φ p + s • e i)
      (by simpa using hf2) ((hl i).contDiffAt.of_le (by norm_cast))
    simp only [zero_smul, add_zero, hd1, deriv_const, map_zero] at key
    have h1 := h (fun i (s : ℝ) => φ.symm (φ p + s • e i)) (fun i => by simp [hpp]) (fun i => by
      have h2 : ContMDiffAt 𝓘(ℝ, E) I 2 φ.symm ((fun s : ℝ => φ p + s • e i) 0) := by
        rw [h0]; exact hsymm.of_le (by norm_cast)
      exact h2.comp 0 ((hl i).contMDiff.contMDiffAt.of_le (by norm_cast))) (by
      have e1 : (fun i => deriv (fun s : ℝ => Φ (φ.symm (φ p + s • e i))) 0) =
          fun i => fderiv ℝ f (φ p) (e i) := funext fun i => (key i).1
      rw [e1]; exact he)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
    exact congrArg (fun x => (inner ℝ x ν : ℝ)) (key i).2.symm
  · -- arbitrary curves, read in the chart
    intro h c hc0 hc2 hon
    have hγ : ∀ i, ContDiffAt ℝ 2 (fun s => φ (c i s)) 0 := fun i => by
      have h1 : ContMDiffAt I 𝓘(ℝ, E) 2 φ (c i 0) := by rw [hc0]; exact hφs.of_le (by norm_cast)
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp 0 (hc2 i))
    have hev : ∀ i, (fun s => Φ (c i s)) =ᶠ[𝓝 0] fun s => f (φ (c i s)) := fun i => by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), c i s ∈ φ.source :=
        (hc2 i).continuousAt.eventually_mem (by rw [hc0]; exact hsn)
      filter_upwards [h1] with s hs
      simp [hf, φ.left_inv hs]
    have key := fun i => second_deriv_comp (g := f) (γ := fun s => φ (c i s))
      (by simp only [hc0]; exact hf2) (hγ i)
    simp only [hc0] at key
    have h1 := h (fun i => deriv (fun s => φ (c i s)) 0) (by
      have e1 : (fun i => fderiv ℝ f (φ p) (deriv (fun s => φ (c i s)) 0)) =
          fun i => deriv (fun s => Φ (c i s)) 0 := funext fun i => by
        rw [(hev i).deriv_eq, (key i).1]
      rw [e1]; exact hon)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
    rw [(hev i).deriv.deriv_eq, (key i).2, inner_add_left, hν', add_zero]

end chart

/-! ## 2. Planes are minimal, round spheres are not -/

/-- A linear map is minimal. -/
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (A : E →L[ℝ] F) : IsMinimal 𝓘(ℝ, E) A := by
  intro p ν hν c _ hc _
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := contMDiffAt_iff_contDiffAt.mp (hc i)
  have h2 := (second_deriv_comp (g := A) (γ := c i) A.contDiff.contDiffAt h1).2
  have h3 : fderiv ℝ (A : E → F) = fun _ => A := funext fun x => A.fderiv
  have h4 : mvfderiv 𝓘(ℝ, E) A p = A := mfderiv_eq_fderiv.trans A.fderiv
  have h5 : inner ℝ (A (deriv (deriv (c i)) 0)) ν = 0 := by
    have := hν (deriv (deriv (c i)) 0)
    rwa [h4] at this
  have h6 : fderiv ℝ (fderiv ℝ (A : E → F)) (c i 0) = 0 := by rw [h3]; simp
  have h7 : fderiv ℝ (A : E → F) (c i 0) = A := A.fderiv
  rw [h2, h6, h7]
  refine Eq.trans (congrArg (fun x => (inner ℝ x ν : ℝ)) ?_) h5
  simp

/-- The round sphere `S² ⊂ ℝ³` is not minimal. -/
theorem sphere_not_minimal :
    ¬ IsMinimal (𝓡 2) (Subtype.val : Sph 2 → EuclideanSpace ℝ (Fin 3)) := by
  intro h
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  have he : Orthonormal ℝ e := EuclideanSpace.orthonormal_single
  have hee := orthonormal_iff_ite.mp he
  -- great circles through the north pole
  let g : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s =>
    Real.cos s • e 2 + Real.sin s • e i.castSucc
  have hne : ∀ i : Fin 2, (inner ℝ (e 2) (e i.castSucc) : ℝ) = 0 := fun i => by
    rw [hee]; fin_cases i <;> simp
  have hg1 : ∀ i s, g i s ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro i s
    have h1 : ‖g i s‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [g, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hne,
        real_inner_comm (e 2), real_inner_self_eq_norm_sq, he.1]
      simp
      nlinarith [Real.sin_sq_add_cos_sq s]
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (g i s)]
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hd : ∀ i s, HasDerivAt (g i) (-Real.sin s • e 2 + Real.cos s • e i.castSucc) s := fun i s =>
    ((Real.hasDerivAt_cos s).smul_const _).add ((Real.hasDerivAt_sin s).smul_const _)
  have hd1 : ∀ i, deriv (g i) = fun s => -Real.sin s • e 2 + Real.cos s • e i.castSucc := fun i =>
    funext fun s => (hd i s).deriv
  have hd2 : ∀ i, deriv (deriv (g i)) 0 = -e 2 := fun i => by
    rw [hd1]
    have h1 : HasDerivAt (fun s => -Real.sin s • e 2 + Real.cos s • e i.castSucc)
        (-Real.cos 0 • e 2 + -Real.sin 0 • e i.castSucc) 0 :=
      ((Real.hasDerivAt_sin 0).neg.smul_const _).add ((Real.hasDerivAt_cos 0).smul_const _)
    rw [h1.deriv]; simp
  let p : Sph 2 := ⟨e 2, by simpa using he.1 2⟩
  let c : Fin 2 → ℝ → Sph 2 := fun i s => ⟨g i s, hg1 i s⟩
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have key := h p (e 2) (fun v => (isFibre_sphere 2).perp p v)
    (fun i => c (Fin.cast hfr i)) (fun i => Subtype.ext (by simp [c, g, p])) (fun i =>
      (((hgs _).of_le (by norm_cast)).contMDiff.codRestrict_sphere (hg1 _)).contMDiffAt) (by
      have e1 : (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) =>
          deriv (fun s => (c (Fin.cast hfr i) s : EuclideanSpace ℝ (Fin 3))) 0) =
          fun i => e (Fin.cast hfr i).castSucc := funext fun i => by
        change deriv (g (Fin.cast hfr i)) 0 = _
        rw [hd1]; simp
      rw [e1]
      exact he.comp _ ((Fin.castSucc_injective 2).comp (Fin.cast_injective hfr)))
  have h1 : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
      (inner ℝ (deriv (deriv fun s => (c (Fin.cast hfr i) s : EuclideanSpace ℝ (Fin 3))) 0)
        (e 2) : ℝ) = -1 := fun i => by
    change (inner ℝ (deriv (deriv (g (Fin.cast hfr i))) 0) (e 2) : ℝ) = -1
    rw [hd2, inner_neg_left, real_inner_self_eq_norm_sq, he.1]; norm_num
  rw [Finset.sum_congr rfl fun i _ => h1 i] at key
  simp at key

/-! ## 3. The flat open disk is an immersed submanifold that is not complete -/

/-- The induced distance is at least the distance of the images. -/
lemma edist_le_inducedEDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Φ : M → F} (hΦ : ContMDiff I 𝓘(ℝ, F) 1 Φ) (x y : M) :
    ‖Φ y - Φ x‖ₑ ≤ inducedEDist I Φ x y := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_path hr
  have hc : ContDiffOn ℝ 1 (fun s => Φ (γ s)) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (hΦ.comp_contMDiffOn hγ)
  have h2 := enorm_sub_le_length (f := fun s => Φ (γ s)) zero_le_one hc.continuousOn
    (fun s hs => hasDerivAt_curve (hΦ.mdifferentiable one_ne_zero _)
      (((hγ s (Ioo_subset_Icc_self hs)).contMDiffAt
        (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt one_ne_zero)) hc
  rw [h0, h1] at h2
  exact (h2.trans (lintegral_mono_set Ioo_subset_Icc_self)).trans_lt hl

theorem flat_disk_not_complete : ¬ IsComplete 𝓘(ℝ, ℂ) (Subtype.val : Disk → ℂ) := by
  intro h
  have hΦ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Subtype.val : Disk → ℂ) :=
    contMDiff_diskVal.of_le (by norm_cast)
  -- the induced distance between two points is at most the Euclidean distance
  have hle : ∀ x y : Disk, inducedEDist 𝓘(ℝ, ℂ) (Subtype.val : Disk → ℂ) x y ≤
      ‖(y : ℂ) - x‖ₑ := by
    intro x y
    let ℓ : ℝ → ℂ := fun s => (x : ℂ) + s • ((y : ℂ) - x)
    have hℓ : ContDiff ℝ ∞ ℓ := by fun_prop
    have hm : ∀ s ∈ Icc (0 : ℝ) 1, ℓ s ∈ Disk := fun s hs =>
      (convex_ball (0 : ℂ) 1).add_smul_sub_mem x.2 y.2 hs
    classical
    let γ : ℝ → Disk := fun s => if hs : ℓ s ∈ Disk then ⟨ℓ s, hs⟩ else x
    have hγv : ∀ s ∈ Icc (0 : ℝ) 1, (γ s : ℂ) = ℓ s := fun s hs => by
      simp only [γ, dite_eq_left (hm s hs)]
    have hγ' : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ (Icc 0 1) := fun s hs =>
      (ContMDiffWithinAt.subtypeVal_comp_iff Disk γ _ s).mp
        ((hℓ.contMDiff s).contMDiffWithinAt.congr (fun s hs => hγv s hs) (hγv s hs))
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ (Icc 0 1) := hγ'.of_le (by norm_cast)
    have h0 : γ 0 = x := Subtype.ext (by rw [hγv 0 ⟨le_rfl, zero_le_one⟩]; simp [ℓ])
    have h1 : γ 1 = y := Subtype.ext (by rw [hγv 1 ⟨zero_le_one, le_rfl⟩]; simp [ℓ])
    have h2 := inducedEDist_le (Φ := (Subtype.val : Disk → ℂ)) hγ
    rw [h0, h1] at h2
    refine h2.trans ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine (setLIntegral_mono' (g := fun _ => ‖(y : ℂ) - x‖ₑ) measurableSet_Ioo
      fun s hs => ?_).trans_eq (by simp)
    have h3 := hasDerivAt_curve (hΦ.mdifferentiable one_ne_zero (γ s))
      (((hγ s (Ioo_subset_Icc_self hs)).contMDiffAt
        (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt one_ne_zero)
    have h4 : HasDerivAt ℓ ((y : ℂ) - x) s := by
      have h := ((hasDerivAt_id s).smul_const ((y : ℂ) - x)).const_add (x : ℂ)
      rw [one_smul] at h
      exact h
    have h5 : (fun s => (γ s : ℂ)) =ᶠ[𝓝 s] ℓ := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using hγv r (Ioo_subset_Icc_self hr)
    rw [h3.unique (h4.congr_of_eventuallyEq h5)]
  -- the sequence `1 - 1/(n+1)`
  have hn : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  let x : ℕ → Disk := fun n => ⟨((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ), by
    change _ ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hn n).2])]
    linarith [(hn n).1]⟩
  have hxlim : Tendsto (fun n => (x n : ℂ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
      rwa [sub_zero] at this
    have h2 := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
    rw [Complex.ofReal_one] at h2
    exact h2
  obtain ⟨p, hp⟩ := h x fun ε hε => by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hxlim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => (hle _ _).trans_lt ?_⟩
    have := hN n hn m hm
    rwa [eDist_eq_eNorm_sub] at this
  have h1 : Tendsto (fun n => ‖(p : ℂ) - x n‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp (fun _ => bot_le)
      fun n => edist_le_inducedEDist hΦ _ _
  have h2 : Tendsto (fun n => ‖(p : ℂ) - x n‖ₑ) atTop (𝓝 ‖(p : ℂ) - 1‖ₑ) :=
    (tendsto_const_nhds.sub hxlim).eNorm
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : (p : ℂ) = 1 := sub_eq_zero.mp (eNorm_eq_zero.mp h3.symm)
  have h5 := p.2
  change (p : ℂ) ∈ ball (0 : ℂ) 1 at h5
  rw [h4, mem_ball_zero_iff, norm_one] at h5
  exact lt_irrefl _ h5

end DefinitionChecks

#print axioms DefinitionChecks.isMinimal_iff_chart
#print axioms DefinitionChecks.sphere_not_minimal
#print axioms DefinitionChecks.flat_disk_not_complete
