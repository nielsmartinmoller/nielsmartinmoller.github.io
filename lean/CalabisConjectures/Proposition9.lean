/-
Proposition 9 of "Calabi's Conjectures for Hypersurfaces": the profile surface `X_u`
and the rotational hypersurface `Φ_u(z, ω) = (X₁, X₂, t_u ω)` of a solution `u` of (2.6).

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last line prints the axioms used.

Dictionary (paper ↔ this file)
  ∂ₓX_u - i ∂_yX_u = F(u)              ↔ `hasFDerivAt_X`: `D X_u(z) v = Re (v F(u(z)))`
  ΔX_u = (k/t_u) (|b|² - |a|²) M(u)     ↔ `laplacian_X`
  boundary curve in C¹, (2.17)          ↔ `contDiff_boundary`, `radial_speed`
  Φ = ½ Φ_u                             ↔ `rotMap u pr j`, on a product `B × N`
  the metric (2.16)                     ↔ `induced_metric`
  Φ is an immersion, Φ is minimal       ↔ `isImmersive_rotMap`, `isMinimal_rotMap`
  constant scaling                      ↔ `IsImmersive.const_smul`, `IsMinimal.const_smul`

The map `½ Φ_u` of Theorem 1 is studied on a product `B × N`, where `B` is a manifold over the disk
(`IsBase`) and `N` a manifold over the unit sphere (`IsFibre`). Theorem 1 uses `B = D₁` and
`N = S^{n-2}`, Corollary 2 for `n = 3` uses `N = ℝ`, the universal cover of the circle, and
Proposition 9 uses `B = {z ∈ D₁ : u(z) ≠ 0}` and `N = S^k`.

The main statement is `Rotation.proposition9` at the end of the file. The proof is the one in the paper,
except for two steps:
- The trace of the second fundamental form is computed in an arbitrary orthonormal frame of curves
  (`trace_eq_zero`), because this is how `IsMinimal` is defined. The paper computes it in the frame
  `|u|⁻² ∂ₓΦ_u, |u|⁻² ∂_yΦ_u, t_u⁻¹ dΦ_u(0, e_j)`, from the formula for `ΔX_u`. That formula is proved here
  (`laplacian_X`), but the minimality proof uses the equation for `u` directly (`inner_second`).
- The boundary curve is `C¹` because the derivatives of `θ ↦ X_u(r e^{iθ})` converge uniformly as `r ↗ 1`
  (Mathlib's theorem on limits of derivatives). The paper passes to the limit in the integral formula.
-/
import Lemma8
import Definitions
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

namespace ProfileSurface

open MeasureTheory Set Metric Filter Topology Complex TwoScale Spinor Regularity
open scoped Real ComplexConjugate ContDiff Interval

/-! ## The equation holds pointwise -/

/-- If `∂u/∂z̄ = f` weakly and `u` is `C¹`, the equation holds at every point. -/
lemma dbar_classical {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {u f : ℂ → V} (hu : ContDiffOn ℝ 1 u (ball 0 1)) (hf : ContinuousOn f (ball 0 1))
    (h : DbarOn 1 u f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    fderiv ℝ u z 1 + I • fderiv ℝ u z I = (2 : ℂ) • f z := by
  have hD : ∀ e : ℂ, ContinuousOn (fun z => fderiv ℝ u z e) (ball 0 1) := fun e =>
    (hu.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  set g : ℂ → V := fun z => fderiv ℝ u z 1 + I • fderiv ℝ u z I - (2 : ℂ) • f z with hg
  have hgc : ContinuousOn g (ball 0 1) :=
    ((hD 1).add ((hD I).const_smul I)).sub (hf.const_smul (2 : ℂ))
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball (0 : ℂ) 1 → g z = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hgc.locallyIntegrableOn measurableSet_ball) fun η hη hηc hηs => ?_
    set φ : ℂ → ℂ := fun z => (η z : ℂ) with hφdef
    have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hη
    have hsupp : tsupport φ ⊆ tsupport η := by
      refine closure_mono fun z hz => ?_
      rw [Function.mem_support] at hz ⊢
      exact fun h0 => hz (by simp [hφdef, h0])
    have hφc : HasCompactSupport φ := hηc.of_isClosed_subset (isClosed_tsupport _) hsupp
    have hφs : tsupport φ ⊆ ball 0 1 := hsupp.trans hηs
    have h1 := dbarOn_iff.mp h φ hφ hφc hφs
    have k1 := integral_by_parts hφ hφc hφs hu 1
    have k2 := integral_by_parts hφ hφc hφs hu I
    have i1 := (integrable_smul_test hφ.continuous hφc hφs (hD 1)).2.2
    have i2 : Integrable fun z => I • (φ z • fderiv ℝ u z I) :=
      (integrable_smul_test hφ.continuous hφc hφs (hD I)).2.2.smul I
    have i3 : Integrable fun z => (2 : ℂ) • (φ z • f z) :=
      (integrable_smul_test hφ.continuous hφc hφs hf).2.2.smul (2 : ℂ)
    have j : ∀ e : ℂ, Integrable fun z => fderiv ℝ φ z e • u z := fun e =>
      (integrable_smul_test (contDiff_fderiv_apply hφ e).continuous
        (hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply φ e))
        ((tsupport_fderiv_apply φ e).trans hφs) hu.continuousOn).2.2
    have j2 : Integrable fun z => I • (fderiv ℝ φ z I • u z) := (j I).smul I
    have e1 : ∀ z, η z • g z = (φ z • fderiv ℝ u z 1 + I • (φ z • fderiv ℝ u z I)) -
        (2 : ℂ) • (φ z • f z) := by
      intro z
      have : η z • g z = φ z • g z := (Complex.coe_smul (η z) (g z)).symm
      rw [this, hg]
      module
    have e2 : ∀ z, dbar φ z • u z = (1 / 2 : ℂ) • (fderiv ℝ φ z 1 • u z +
        I • (fderiv ℝ φ z I • u z)) := by
      intro z; simp only [dbar]; module
    simp only [e2] at h1
    rw [integral_smul, integral_add (j 1) j2, integral_smul] at h1
    simp only [e1]
    have i12 : Integrable fun z => φ z • fderiv ℝ u z 1 + I • (φ z • fderiv ℝ u z I) := i1.add i2
    rw [integral_sub i12 i3, integral_add i1 i2, integral_smul, integral_smul, k1, k2, ← h1]
    module
  have h0 : EqOn g (fun _ => 0) (ball 0 1) :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_ball).mpr hae) isOpen_ball hgc
      continuousOn_const
  exact sub_eq_zero.mp (h0 hz)

/-! ## `∂ₓ X_u - i ∂_y X_u = F(u)` -/

/-- `reVec` as a continuous real-linear map. -/
def reVecL : C3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := reVec
      map_add' := fun v w => by ext l; simp [reVec]
      map_smul' := fun c v => by ext l; simp [reVec] }

@[simp] lemma reVecL_apply (v : C3) : reVecL v = reVec v := rfl

/-- The real-linear map `v ↦ Re (v w)`, i.e. `(v₁, v₂) ↦ v₁ Re w - v₂ Im w`. -/
def gradMap (w : C3) : ℂ →L[ℝ] R3 :=
  reVecL.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ)

@[simp] lemma gradMap_apply (w : C3) (v : ℂ) : gradMap w v = reVec (v • w) := rfl

lemma hasFDerivAt_F (a : C2) :
    HasFDerivAt F (fderiv ℝ F a) a ∧ ∀ v : C2, fderiv ℝ F a v = (2 : ℂ) • F₂ a v := by
  have hd : DifferentiableAt ℝ F a := contDiff_F.differentiable (by simp) a
  refine ⟨hd.hasFDerivAt, fun v => ?_⟩
  -- directional derivative from the polynomial identity
  have h1 : HasDerivAt (fun s : ℝ => F (a + s • v)) (fderiv ℝ F a v) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => a + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    have h3 : HasFDerivAt F (fderiv ℝ F a) (a + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
    exact h3.comp_hasDerivAt 0 h2
  have h4 : ∀ s : ℝ, F (a + s • v) = F a + (s : ℂ) • ((2 : ℂ) • F₂ a v) + ((s : ℂ) ^ 2) • F v := by
    intro s
    ext l
    fin_cases l <;> simp [F, F₂] <;> ring
  have h5 : HasDerivAt (fun s : ℝ => F (a + s • v)) ((2 : ℂ) • F₂ a v) 0 := by
    have e1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have e2 := ((e1.smul_const ((2 : ℂ) • F₂ a v)).const_add (F a)).add
      ((e1.pow 2).smul_const (F v))
    refine (e2.congr_of_eventuallyEq (Eventually.of_forall h4)).congr_deriv ?_
    simp
  exact h1.unique h5

/-- The symmetry behind `∂_y U = ∂_x V`: if `∂̄a = c J(a)` with `c` real, then
`Re (z D_v F) = Re (v D_z F)`. -/
lemma symm_deriv {a : C2} {c : ℝ} {D : ℂ →L[ℝ] C2}
    (hD : D 1 + I • D I = (2 : ℂ) • ((c : ℂ) • J a)) (z v : ℂ) :
    reVec (z • ((2 : ℂ) • F₂ a (D v))) = reVec (v • ((2 : ℂ) • F₂ a (D z))) := by
  have hDI : D I = I • (D 1 - (2 : ℂ) • ((c : ℂ) • J a)) := by
    rw [← hD, sub_add_cancel_left, smul_neg, smul_smul, Complex.I_mul_I]
    simp
  have hDv : ∀ v : ℂ, D v = v • D 1 - (2 * I * (v.im : ℂ)) • ((c : ℂ) • J a) := by
    intro v
    have h1 : v = v.re • (1 : ℂ) + v.im • I := by
      simp [Complex.re_add_im]
    have h2 : D v = v.re • D 1 + v.im • D I := by
      conv_lhs => rw [h1]
      rw [map_add, map_smul, map_smul]
    have h3 : ∀ (c : ℝ) (x : C2), c • x = (c : ℂ) • x := fun c x => (Complex.coe_smul c x).symm
    have h4 : v • D 1 = ((v.re : ℂ) + v.im * I) • D 1 := by rw [Complex.re_add_im]
    rw [h2, h3, h3, hDI, h4]
    module
  rw [hDv v, hDv z]
  ext l
  fin_cases l <;>
  · simp only [reVec_apply, F₂, J]
    simp [Complex.mul_re, Complex.mul_im]
    ring

lemma reVec_add (v w : C3) : reVec (v + w) = reVec v + reVec w := reVecL.map_add v w

lemma X_eq_rad (u : ℂ → C2) (z : ℂ) : X u z = reVec (z • rad 0 (fun z => F (u z)) z) := by
  simp only [X, rad, pow_zero, one_smul, intervalIntegral.integral_smul]

/-- **Gradient identity**: `D X_u(z) v = Re (v F(u(z)))`. -/
theorem hasFDerivAt_X {k : ℕ} {u : ℂ → C2} (hu : IsSolutionOpen k u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : HasFDerivAt (X u) (gradMap (F (u z))) z := by
  have hus : ContDiffOn ℝ ∞ u (ball 0 1) := hu.smooth
  have h : DbarOn 1 u (Q k u) := (dbarOn_one _ _).mpr hu.eq
  have hu1 : ContDiffOn ℝ 1 u (ball 0 1) := hus.of_le (by simp)
  set f : ℂ → C3 := fun z => F (u z) with hf
  have hf1 : ContDiffOn ℝ 1 f (ball 0 1) := (contDiff_F.of_le (by simp)).comp_contDiffOn hu1
  have hfd : ∀ w ∈ ball (0 : ℂ) 1, HasFDerivAt f (fderiv ℝ f w) w := fun w hw =>
    ((hf1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hw)).hasFDerivAt
  have hDf : ContinuousOn (fderiv ℝ f) (ball 0 1) :=
    hf1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  -- the chain rule and the symmetry
  have hsymm : ∀ w ∈ ball (0 : ℂ) 1, ∀ a b : ℂ,
      reVec (a • fderiv ℝ f w b) = reVec (b • fderiv ℝ f w a) := by
    intro w hw a b
    have hud := ((hu1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hw)).hasFDerivAt
    have hc : fderiv ℝ f w = (fderiv ℝ F (u w)).comp (fderiv ℝ u w) :=
      ((hasFDerivAt_F (u w)).1.comp w hud).fderiv
    have hcl := dbar_classical hu1 (contDiffOn_Q (m := 0) (by simpa using hu.cont) hu.pos).continuousOn h hw
    rw [hc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      (hasFDerivAt_F (u w)).2, (hasFDerivAt_F (u w)).2]
    refine symm_deriv (c := (t u w)⁻¹ * (k / 4 * M₃ (u w))) ?_ a b
    rw [hcl, Q, G_eq]
    push_cast
    module
  -- integrands along the radius
  have hray : ∀ {W : Type} [NormedAddCommGroup W] {g : ℂ → W}, ContinuousOn g (ball 0 1) →
      ContinuousOn (fun s : ℝ => g (s * z)) (uIcc 0 1) := fun hg =>
    hg.comp (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * z).continuousOn
      fun s hs => mem_ball_mul hz hs
  have hid : ContinuousOn (fun s : ℝ => s) (uIcc 0 1) := continuousOn_id
  have iD : IntervalIntegrable (fun s : ℝ => (s ^ 1 : ℝ) • fderiv ℝ f (s * z)) volume 0 1 := by
    simp only [pow_one]
    exact (hid.smul (hray hDf)).intervalIntegrable
  have happ : ∀ v : ℂ, rad 1 (fderiv ℝ f) z v = ∫ s in (0 : ℝ)..1, s • fderiv ℝ f (s * z) v := by
    intro v
    rw [rad, ContinuousLinearMap.intervalIntegral_apply iD]
    simp
  have iDv : ∀ v : ℂ, IntervalIntegrable (fun s : ℝ => s • fderiv ℝ f (s * z) v) volume 0 1 :=
    fun v => (hid.smul ((hray hDf).clm_apply continuousOn_const)).intervalIntegrable
  have if' : IntervalIntegrable (fun s : ℝ => f (s * z)) volume 0 1 :=
    (hray hf1.continuousOn).intervalIntegrable
  -- `f(z) = ∫₀¹ d/ds (s f(sz)) ds`
  have hFTC : f z = rad 0 f z + rad 1 (fderiv ℝ f) z z := by
    have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s • f (s * z))
        (f (s * z) + s • fderiv ℝ f (s * z) z) s := by
      intro s hs
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
      have h3 := (hfd _ (mem_ball_mul hz hs)).comp_hasDerivAt s h2
      have h4 := (hasDerivAt_id s).smul h3
      refine h4.congr_deriv ?_
      simp [add_comm]
    have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (if'.add (iDv z))
    rw [intervalIntegral.integral_add if' (iDv z), ← happ] at h5
    simp only [rad, pow_zero, one_smul] at h5 ⊢
    rw [h5]; simp
  have hrd : HasFDerivAt (rad 0 f) (rad 1 (fderiv ℝ f) z) z := by
    have h1 : ContDiffOn ℝ (1 : ℕ) (rad 0 f) (ball 0 1) := rad_contDiffOn (by simpa using hf1) 0
    have h2 := ((h1.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt
    rwa [fderiv_rad hf1 0 hz] at h2
  have hY := reVecL.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).smul hrd)
  have hXe : X u = reVecL ∘ (fun w : ℂ => id w • rad 0 f w) := by
    funext w
    exact X_eq_rad u w
  rw [hXe]
  refine hY.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  -- comparison of the two derivatives
  have iav : ∀ a v : ℂ, IntervalIntegrable (fun s : ℝ => a • s • fderiv ℝ f (s * z) v) volume 0 1 :=
    fun a v => (iDv v).smul a
  have hcomm : ∀ a v : ℂ, reVec (a • rad 1 (fderiv ℝ f) z v) =
      ∫ s in (0 : ℝ)..1, s • reVec (a • fderiv ℝ f (s * z) v) := by
    intro a v
    rw [happ, ← intervalIntegral.integral_smul, ← reVecL_apply,
      ← ContinuousLinearMap.intervalIntegral_comp_comm reVecL (iav a v)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    change reVecL (a • s • fderiv ℝ f (s * z) v) = _
    rw [smul_comm a s, map_smul, reVecL_apply]
  have h6 : reVec (z • rad 1 (fderiv ℝ f) z v) = reVec (v • rad 1 (fderiv ℝ f) z z) := by
    rw [hcomm, hcomm]
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [hsymm _ (mem_ball_mul hz hs) z v]
  have h7 : reVec (v • f z) = reVec (v • rad 0 f z) + reVec (v • rad 1 (fderiv ℝ f) z z) := by
    rw [← reVec_add, ← smul_add, ← hFTC]
  change reVec (z • rad 1 (fderiv ℝ f) z v + v • rad 0 f z) = _
  rw [gradMap_apply, h7, ← h6, reVec_add, add_comm]

/-! ## Radial integrals in polar form -/

lemma norm_cexp (θ : ℝ) : ‖cexp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma polar_mem {s θ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s : ℂ) * cexp (θ * I) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_mul, norm_cexp, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hs.1]
  exact hs.2

lemma continuousOn_ray {W : Type*} [TopologicalSpace W] {g : ℂ → W}
    (hg : ContinuousOn g (closedBall 0 1)) (θ : ℝ) :
    ContinuousOn (fun s : ℝ => g (s * cexp (θ * I))) (Icc 0 1) :=
  hg.comp (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * cexp (θ * I)).continuousOn
    fun _ hs => polar_mem hs

/-- `X_v(r e^{iθ}) = ∫₀^r Re (e^{iθ} F(v(s e^{iθ}))) ds`. -/
lemma X_polar {v : ℂ → C2} (hv : ContinuousOn v (closedBall 0 1)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (θ : ℝ) : X v (r * cexp (θ * I)) =
      ∫ s in (0 : ℝ)..r, reVec (cexp (θ * I) • F (v (s * cexp (θ * I)))) := by
  set e := cexp (θ * I) with he
  set g : ℝ → C3 := fun s => e • F (v (s * e)) with hg
  have hgc : ContinuousOn g (Icc 0 1) :=
    (continuous_F.comp_continuousOn (continuousOn_ray hv θ)).const_smul e
  have hgi : IntervalIntegrable g volume 0 r :=
    (hgc.mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable
  have h1 : ∫ s in (0 : ℝ)..1, ((r : ℂ) * e) • F (v (s * (r * e))) = ∫ s in (0 : ℝ)..r, g s := by
    have h2 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g r
    rw [mul_zero, mul_one, ← intervalIntegral.integral_smul] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have e1 : (s : ℂ) * (r * e) = ((r * s : ℝ) : ℂ) * e := by push_cast; ring
    simp only [hg, e1, mul_smul]
    exact Complex.coe_smul r _
  rw [X, h1, ← reVecL_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm reVecL hgi]
  rfl

/-- Estimate (2.17): `|X_u(r e^{iθ}) - X_u(e^{iθ})| ≤ ‖u‖²_∞ (1 - r)`. -/
lemma radial_speed {u : ℂ → C2} (hu : ContinuousOn u (closedBall 0 1)) {M : ℝ}
    (hM : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ M) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    ‖X u (r * cexp (θ * I)) - X u (cexp (θ * I))‖ ≤ M ^ 2 * (1 - r) := by
  set e := cexp (θ * I) with he
  set g : ℝ → R3 := fun s => reVec (e • F (u (s * e))) with hg
  have hgc : ContinuousOn g (Icc 0 1) :=
    reVecL.continuous.comp_continuousOn
      ((continuous_F.comp_continuousOn (continuousOn_ray hu θ)).const_smul e)
  have hgi : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, IntervalIntegrable g volume a b :=
    fun a ha b hb => (hgc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 := X_polar hu hr θ
  have e2 := X_polar hu h1 θ
  rw [Complex.ofReal_one, one_mul] at e2
  rw [e1, e2, norm_sub_rev,
    intervalIntegral.integral_interval_sub_left (hgi 0 h0 1 h1) (hgi 0 h0 r hr)]
  have h2 : ‖∫ s in r..1, g s‖ ≤ M ^ 2 * |1 - r| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le hr.2] at hs
    have hm := hM _ (polar_mem (θ := θ) ⟨hr.1.trans hs.1.le, hs.2⟩)
    simp only [hg]
    rw [norm_reVec_smul_F, he, norm_cexp, one_mul, L_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hm 2
  rwa [abs_of_nonneg (by linarith [hr.2])] at h2

/-! ## The boundary curve is `C¹` -/

lemma hasDerivAt_circle (r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => (r : ℂ) * cexp (θ * I)) (I * (r * cexp (θ * I))) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
  refine (h1.cexp.const_mul (r : ℂ)).congr_deriv ?_
  ring

/-- If `u` is continuous on the closed disk and `D X_u(z) v = Re (v F(u(z)))` in the open disk, then
`θ ↦ X_u(e^{iθ})` is of class `C¹`. -/
theorem contDiff_boundary_of_gradient {u : ℂ → C2} (hc : ContinuousOn u (closedBall 0 1))
    (hD : ∀ z ∈ ball (0 : ℂ) 1, HasFDerivAt (X u) (gradMap (F (u z))) z) :
    ContDiff ℝ 1 fun θ : ℝ => X u (cexp (θ * I)) := by
  set K := closedBall (0 : ℂ) 1 with hK
  have hsub : ball (0 : ℂ) 1 ⊆ K := ball_subset_closedBall
  let g : ℂ → R3 := fun z => reVec ((I * z) • F (u z))
  have hgc : ContinuousOn g K :=
    reVecL.continuous.comp_continuousOn
      ((continuous_const.mul continuous_id).continuousOn.smul (continuous_F.comp_continuousOn hc))
  have hgu : UniformContinuousOn g K := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hgc
  -- radii `r_n ↑ 1`
  let ρ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hρ1 : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hρ2 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hρI : ∀ n, ρ n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨by simp only [ρ]; linarith [hρ2 n], by simp only [ρ]; linarith [hρ1 n]⟩
  have hρlim : Tendsto ρ atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1 : ℝ)
    rwa [sub_zero] at this
  have hcirc : ∀ θ : ℝ, cexp (θ * I) ∈ K := fun θ => by
    rw [hK, mem_closedBall_zero_iff, norm_cexp]
  have hdist : ∀ n (θ : ℝ), ‖(ρ n : ℂ) * cexp (θ * I) - cexp (θ * I)‖ = 1 - ρ n := by
    intro n θ
    have : (ρ n : ℂ) * cexp (θ * I) - cexp (θ * I) = ((ρ n - 1 : ℝ) : ℂ) * cexp (θ * I) := by
      push_cast; ring
    rw [this, norm_mul, norm_cexp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith [(hρI n).2])]
  have hunif : TendstoUniformly (fun n (θ : ℝ) => g (ρ n * cexp (θ * I)))
      (fun θ : ℝ => g (cexp (θ * I))) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.mp hgu ε hε
    filter_upwards [hρlim.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))] with n hn θ
    refine H _ (hcirc θ) _ (polar_mem (hρI n)) ?_
    rw [dist_comm, dist_eq_norm, hdist]
    linarith
  have hder : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => X u (cexp (θ * I))) (g (cexp (θ * I))) θ := by
    intro θ
    refine hasDerivAt_of_tendstoUniformly (f := fun n (θ : ℝ) => X u (ρ n * cexp (θ * I))) hunif
      (Eventually.of_forall fun n θ => ?_) (fun θ => ?_) θ
    · have hz : (ρ n : ℂ) * cexp (θ * I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_cexp, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hρI n).1]
        simp only [ρ]; linarith [hρ1 n]
      have h1 := hD _ hz
      exact h1.comp_hasDerivAt θ (hasDerivAt_circle (ρ n) θ)
    · have h1 := (continuousOn_X hc).continuousWithinAt (hcirc θ)
      have h2 : Tendsto (fun n => (ρ n : ℂ) * cexp (θ * I)) atTop (𝓝[K] cexp (θ * I)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => polar_mem (hρI n)⟩
        have : Tendsto (fun n => (ρ n : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 1).comp hρlim
        simpa using this.mul_const (cexp (θ * I))
      exact h1.tendsto.comp h2
  rw [contDiff_one_iff_deriv]
  refine ⟨fun θ => (hder θ).differentiableAt, ?_⟩
  rw [funext fun θ => (hder θ).deriv]
  exact hgc.comp_continuous (by fun_prop) hcirc

/-- For a solution on the closed disk, `θ ↦ X_u(e^{iθ})` is of class `C¹`. -/
theorem contDiff_boundary {k : ℕ} {u : ℂ → C2} (hu : IsSolution k u) :
    ContDiff ℝ 1 fun θ : ℝ => X u (cexp (θ * I)) :=
  contDiff_boundary_of_gradient hu.cont fun _ hz => hasFDerivAt_X hu.isSolutionOpen hz

lemma periodic_boundary (u : ℂ → C2) :
    Function.Periodic (fun θ : ℝ => X u (cexp (θ * I))) (2 * π) := by
  intro θ
  simp only
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

end ProfileSurface

namespace Rotation

section

open MeasureTheory Set Metric Filter Topology Complex TwoScale Spinor Regularity ProfileSurface
open scoped Real ComplexConjugate ContDiff

/-! ## `ℝ^{m+2} = ℝ × ℝ × ℝ^m` -/

variable {m : ℕ}

/-- `(a, b, v) ∈ ℝ^{m+2}`. -/
def emb (a b : ℝ) (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 2)) :=
  WithLp.toLp 2 (Fin.cons a (Fin.cons b v))

/-- The last `m` coordinates. -/
def tail (ν : EuclideanSpace ℝ (Fin (m + 2))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => ν i.succ.succ

@[simp] lemma emb_zero (a b : ℝ) (v : EuclideanSpace ℝ (Fin m)) : emb a b v 0 = a := rfl
@[simp] lemma emb_one (a b : ℝ) (v : EuclideanSpace ℝ (Fin m)) : emb a b v 1 = b := rfl
@[simp] lemma emb_succ (a b : ℝ) (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    emb a b v i.succ.succ = v i := rfl

lemma inner_emb_left (a b : ℝ) (v : EuclideanSpace ℝ (Fin m))
    (ν : EuclideanSpace ℝ (Fin (m + 2))) :
    inner ℝ (emb a b v) ν = a * ν 0 + b * ν 1 + inner ℝ v (tail ν) := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, PiLp.inner_apply]
  change inner ℝ a (ν 0) + (inner ℝ b (ν 1) + ∑ i : Fin m, inner ℝ (v i) (ν i.succ.succ)) =
    a * ν 0 + b * ν 1 + ∑ i : Fin m, inner ℝ (v i) (ν i.succ.succ)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma inner_emb (a b a' b' : ℝ) (v v' : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (emb a b v) (emb a' b' v') = a * a' + b * b' + inner ℝ v v' := by
  rw [inner_emb_left]; rfl

lemma normSq_emb (a b : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖emb a b v‖ ^ 2 = a ^ 2 + b ^ 2 + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_emb, real_inner_self_eq_norm_sq]; ring

/-- `emb` as a linear map. -/
def embL : ℝ × ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => emb p.1 p.2.1 p.2.2
      map_add' := fun p q => by
        ext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i
      map_smul' := fun c p => by
        ext i; refine Fin.cases rfl (fun i => Fin.cases rfl (fun i => rfl) i) i }

@[simp] lemma embL_apply (p : ℝ × ℝ × EuclideanSpace ℝ (Fin m)) :
    embL p = emb p.1 p.2.1 p.2.2 := rfl

/-! ## Identities in `ℝ³` for `F`, `i F` and `M` -/

lemma reVec_smul_F (ξ : ℂ) (a : C2) :
    reVec (ξ • F a) = ξ.re • reVec (F a) + ξ.im • reVec (I • F a) := by
  ext l
  simp only [reVec_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.mul_re,
    Complex.I_re, Complex.I_im]
  ring

lemma inner_F_F (a : C2) : inner ℝ (reVec (F a)) (reVec (F a)) = L a ^ 2 := by
  have h := norm_reVec_smul_F 1 a
  rw [one_smul, norm_one, one_mul] at h
  rw [real_inner_self_eq_norm_sq, h]

lemma inner_IF_IF (a : C2) : inner ℝ (reVec (I • F a)) (reVec (I • F a)) = L a ^ 2 := by
  rw [real_inner_self_eq_norm_sq, norm_reVec_smul_F, Complex.norm_I, one_mul]

lemma inner_F_IF (a : C2) : inner ℝ (reVec (F a)) (reVec (I • F a)) = 0 := by
  rw [inner_R3]
  simp only [reVec_apply, PiLp.smul_apply, smul_eq_mul, F_zero, F_one, F_two]
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

lemma inner_M_M (a : C2) : inner ℝ (M a) (M a) = L a ^ 2 := by
  rw [real_inner_self_eq_norm_sq, norm_M]

/-- `Re F`, `Re (iF)` and `M` are orthogonal of length `L`, hence span `ℝ³`. -/
lemma frame_R3 (a : C2) (N : R3) : (L a ^ 2) • N = (inner ℝ N (reVec (F a)) : ℝ) • reVec (F a) +
    (inner ℝ N (reVec (I • F a)) : ℝ) • reVec (I • F a) + (inner ℝ N (M a) : ℝ) • M a := by
  have n : ∀ i, ‖a i‖ ^ 2 = (a i).re * (a i).re + (a i).im * (a i).im := fun i => by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have p : ∀ i, (a i) ^ 2 = a i * a i := fun i => pow_two _
  rw [inner_R3, inner_R3, inner_R3, L]
  ext l
  fin_cases l <;>
  · simp [n, p, Complex.mul_re, Complex.mul_im]
    ring

/-- `F₂(a, J a) = M(a)`. -/
lemma F₂_J (a : C2) : F₂ a (J a) = toC3 (M a) := by
  ext l
  fin_cases l
  · simp only [F₂, J, toC3]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  · simp only [F₂, J, toC3]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  · have n : ∀ i, ‖a i‖ ^ 2 = (a i).re * (a i).re + (a i).im * (a i).im := fun i => by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have e : toC3 (M a) 2 = ((‖a 1‖ ^ 2 - ‖a 0‖ ^ 2 : ℝ) : ℂ) := by simp [toC3]
    change F₂ a (J a) 2 = toC3 (M a) 2
    rw [e, n, n]
    simp only [F₂, J]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- `D ζ = ζ D(1) - 2i (Im ζ) ∂̄a`, when `∂̄a = c J(a)`. -/
lemma D_eq {a : C2} {c : ℝ} {D : ℂ →L[ℝ] C2}
    (hD : D 1 + I • D I = (2 : ℂ) • ((c : ℂ) • J a)) (v : ℂ) :
    D v = v • D 1 - (2 * I * (v.im : ℂ)) • ((c : ℂ) • J a) := by
  have hDI : D I = I • (D 1 - (2 : ℂ) • ((c : ℂ) • J a)) := by
    rw [← hD, sub_add_cancel_left, smul_neg, smul_smul, Complex.I_mul_I]
    simp
  have h1 : v = v.re • (1 : ℂ) + v.im • I := by
    simp [Complex.re_add_im]
  have h2 : D v = v.re • D 1 + v.im • D I := by
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul]
  have h3 : ∀ (c : ℝ) (x : C2), c • x = (c : ℂ) • x := fun c x => (Complex.coe_smul c x).symm
  have h4 : v • D 1 = ((v.re : ℂ) + v.im * I) • D 1 := by rw [Complex.re_add_im]
  rw [h2, h3, h3, hDI, h4]
  module

end

section

open MeasureTheory Set Metric Filter Topology Complex TwoScale Spinor Regularity ProfileSurface
open scoped Real ComplexConjugate ContDiff

variable {m : ℕ}

/-! ## The trace of the second fundamental form -/

/-- Parseval's identity for an orthonormal family. -/
lemma parseval {ι T : Type*} [Fintype ι] [NormedAddCommGroup T] [InnerProductSpace ℝ T] {W : ι → T}
    (hW : Orthonormal ℝ W) {x : T} (hx : x ∈ Submodule.span ℝ (range W)) (y : T) :
    ∑ i, (inner ℝ x (W i) : ℝ) * inner ℝ (W i) y = inner ℝ x y := by
  classical
  set x' := ∑ i, (inner ℝ x (W i) : ℝ) • W i with hx'
  have h1 : x - x' ∈ Submodule.span ℝ (range W) := by
    refine Submodule.sub_mem _ hx (Submodule.sum_mem _ fun i _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  have h2 : ∀ z ∈ Submodule.span ℝ (range W), (inner ℝ (x - x') z : ℝ) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [inner_sub_left, hx', sum_inner]
      simp [inner_smul_left, orthonormal_iff_ite.mp hW]
    | zero => exact inner_zero_right _
    | add _ _ _ _ h h' => rw [inner_add_right, h, h', add_zero]
    | smul c _ _ h => rw [inner_smul_right, h, mul_zero]
  have h3 : x = x' := sub_eq_zero.mp (inner_self_eq_zero.mp (h2 _ h1))
  conv_rhs => rw [h3, hx', sum_inner]
  simp [inner_smul_left]

/-- The curvature term: `⟨Re (ξ D_ξ F), M⟩ = Re (ξ² h) + 4 c L² (Im ξ)²`. -/
lemma inner_second {a : C2} {c : ℝ} {D : ℂ →L[ℝ] C2}
    (hD : D 1 + I • D I = (2 : ℂ) • ((c : ℂ) • J a)) : ∃ h : ℂ, ∀ ξ : ℂ,
    inner ℝ (reVec (ξ • ((2 : ℂ) • F₂ a (D ξ)))) (M a) = (ξ ^ 2 * h).re + 4 * c * L a ^ 2 * ξ.im ^ 2 := by
  refine ⟨2 * herm (F₂ a (D 1)) (toC3 (M a)), fun ξ => ?_⟩
  have hDv : D ξ = ξ • D 1 - (2 * I * (ξ.im : ℂ)) • ((c : ℂ) • J a) := D_eq hD ξ
  have hF₂ : F₂ a (D ξ) = ξ • F₂ a (D 1) - (2 * I * (ξ.im : ℂ) * c) • F₂ a (J a) := by
    rw [hDv]
    ext l
    fin_cases l <;> simp [F₂] <;> ring
  have hre : ∀ v : C3, (inner ℝ (reVec v) (M a) : ℝ) = (herm v (toC3 (M a))).re := by
    intro v
    rw [inner_R3]
    simp only [herm, toC3, Fin.sum_univ_three, reVec_apply, Complex.conj_ofReal, Complex.add_re,
      Complex.re_mul_ofReal]
  have hMM : herm (toC3 (M a)) (toC3 (M a)) = ((L a ^ 2 : ℝ) : ℂ) := by
    have h1 := inner_M_M a
    rw [inner_R3] at h1
    rw [← h1]
    simp only [herm, toC3, Fin.sum_univ_three, Complex.conj_ofReal]
    push_cast
    ring
  have hlin : herm (ξ • ((2 : ℂ) • F₂ a (D ξ))) (toC3 (M a)) =
      ξ ^ 2 * (2 * herm (F₂ a (D 1)) (toC3 (M a))) -
        4 * I * ξ * (ξ.im : ℂ) * c * herm (toC3 (M a)) (toC3 (M a)) := by
    rw [hF₂, F₂_J]
    simp only [herm, Fin.sum_univ_three, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have e : (4 * I * ξ * (ξ.im : ℂ) * c * ((L a ^ 2 : ℝ) : ℂ)).re =
      (4 * I * ξ * (ξ.im : ℂ) * c).re * L a ^ 2 := Complex.re_mul_ofReal _ _
  rw [hre, hlin, hMM, Complex.sub_re, e, sub_eq_add_neg]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- The tangent vector of `½ (X₁, X₂, (1 + X₃) w)` in the direction `(ξ, q)`. -/
def tangent (a : C2) (t : ℝ) (w : EuclideanSpace ℝ (Fin m)) (ξ : ℂ) (q : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 2)) :=
  (1 / 2 : ℝ) • emb (reVec (ξ • F a) 0) (reVec (ξ • F a) 1) (t • q + reVec (ξ • F a) 2 • w)

lemma inner_tangent {a : C2} {t : ℝ} {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ = 1) {ξ ξ' : ℂ}
    {q q' : EuclideanSpace ℝ (Fin m)} (hq : inner ℝ q w = 0) (hq' : inner ℝ q' w = 0) :
    inner ℝ (tangent a t w ξ q) (tangent a t w ξ' q') =
      1 / 4 * (L a ^ 2 * (ξ.re * ξ'.re + ξ.im * ξ'.im) + t ^ 2 * inner ℝ q q') := by
  have hww : inner ℝ w w = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hwq : inner ℝ w q' = (0 : ℝ) := by rw [real_inner_comm, hq']
  have h1 : inner ℝ (reVec (ξ • F a)) (reVec (ξ' • F a)) =
      L a ^ 2 * (ξ.re * ξ'.re + ξ.im * ξ'.im) := by
    rw [reVec_smul_F ξ, reVec_smul_F ξ']
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_F_F,
      inner_IF_IF, inner_F_IF, conj_trivial]
    rw [real_inner_comm, inner_F_IF]
    ring
  rw [← h1, tangent, tangent, inner_smul_left, inner_smul_right, inner_emb, inner_R3]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hq, hwq, hww,
    conj_trivial]
  ring

/-- **The mean curvature computation of Proposition 9**, for an arbitrary orthonormal frame
`W_i = (ξ_i, q_i)` of the tangent space: the accelerations have no normal component in total. -/
theorem trace_eq_zero {ι : Type*} [Fintype ι] {k : ℕ} (hcard : Fintype.card ι = k + 2) {a : C2}
    (ha : a ≠ 0) {t : ℝ} (ht : 0 < t) {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ = 1)
    {D : ℂ →L[ℝ] C2}
    (hD : D 1 + I • D I = (2 : ℂ) • (((t⁻¹ * (k / 4 * M₃ a) : ℝ) : ℂ) • J a))
    {ξ η : ι → ℂ} {q y : ι → EuclideanSpace ℝ (Fin m)} (hq : ∀ i, inner ℝ (q i) w = 0)
    (hy : ∀ i, inner ℝ (y i) w = -‖q i‖ ^ 2)
    (hW : Orthonormal ℝ fun i => tangent a t w (ξ i) (q i))
    (h₁ : tangent a t w 1 0 ∈ Submodule.span ℝ (range fun i => tangent a t w (ξ i) (q i)))
    (h₂ : tangent a t w I 0 ∈ Submodule.span ℝ (range fun i => tangent a t w (ξ i) (q i)))
    {ν : EuclideanSpace ℝ (Fin (m + 2))}
    (hν : ∀ (ξ : ℂ) (q : EuclideanSpace ℝ (Fin m)), inner ℝ q w = 0 →
      inner ℝ (tangent a t w ξ q) ν = 0) :
    ∑ i, inner ℝ ((1 / 2 : ℝ) • emb
      (reVec (η i • F a + ξ i • ((2 : ℂ) • F₂ a (D (ξ i)))) 0)
      (reVec (η i • F a + ξ i • ((2 : ℂ) • F₂ a (D (ξ i)))) 1)
      (t • y i + (2 * reVec (ξ i • F a) 2) • q i +
        reVec (η i • F a + ξ i • ((2 : ℂ) • F₂ a (D (ξ i)))) 2 • w)) ν = 0 := by
  have hL : 0 < L a := by rw [L_eq]; have := norm_pos_iff.mpr ha; positivity
  have hww : inner ℝ w w = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  -- the normal vector is `(N₁, N₂, N₃ w)` with `N` parallel to `M`
  set μ : ℝ := inner ℝ w (tail ν) with hμ
  set N : R3 := !₂[ν 0, ν 1, μ] with hN
  have hν3 : ∀ q : EuclideanSpace ℝ (Fin m), inner ℝ q w = 0 → inner ℝ q (tail ν) = 0 := by
    intro q hqw
    have h := hν 0 q hqw
    rw [tangent, inner_smul_left, inner_emb_left] at h
    simp [reVec, inner_smul_left, ht.ne'] at h
    exact h
  have htail : ∀ v : EuclideanSpace ℝ (Fin m), inner ℝ v (tail ν) = inner ℝ v w * μ := by
    intro v
    have h := hν3 (v - (inner ℝ v w : ℝ) • w) (by
      rw [inner_sub_left, inner_smul_left, hww]; simp)
    rw [inner_sub_left, inner_smul_left, sub_eq_zero] at h
    simpa using h
  have hform : ∀ (P : R3) (v : EuclideanSpace ℝ (Fin m)),
      inner ℝ (emb (P 0) (P 1) (v + P 2 • w)) ν = inner ℝ P N + inner ℝ v w * μ := by
    intro P v
    rw [inner_emb_left, htail, inner_add_left, inner_smul_left, hww, inner_R3]
    simp [hN]
    ring
  have hNF : ∀ ξ : ℂ, inner ℝ (reVec (ξ • F a)) N = 0 := by
    intro ξ
    have h := hν ξ 0 (inner_zero_left _)
    rw [tangent, inner_smul_left, hform] at h
    simpa using h
  have hNM : N = ((inner ℝ N (M a) : ℝ) / L a ^ 2) • M a := by
    have h := frame_R3 a N
    have e1 : (inner ℝ N (reVec (F a)) : ℝ) = 0 := by
      have := hNF 1; rwa [one_smul, real_inner_comm] at this
    have e2 : (inner ℝ N (reVec (I • F a)) : ℝ) = 0 := by
      have := hNF I; rwa [real_inner_comm] at this
    rw [e1, e2, zero_smul, zero_smul, zero_add, zero_add] at h
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  set κ := (inner ℝ N (M a) : ℝ) / L a ^ 2 with hκ
  have hμκ : μ = κ * M₃ a := by
    have : N 2 = (κ • M a) 2 := by rw [← hNM]
    simpa [hN, M₃] using this
  -- the sums over the frame, from Parseval's identity
  have i1 : ∀ i, inner ℝ (tangent a t w 1 0) (tangent a t w (ξ i) (q i)) =
      1 / 4 * (L a ^ 2 * (ξ i).re) := fun i => by
    rw [inner_tangent hw (inner_zero_left _) (hq i)]; simp
  have i2 : ∀ i, inner ℝ (tangent a t w I 0) (tangent a t w (ξ i) (q i)) =
      1 / 4 * (L a ^ 2 * (ξ i).im) := fun i => by
    rw [inner_tangent hw (inner_zero_left _) (hq i)]; simp
  have p11 : ∑ i, 1 / 4 * (L a ^ 2 * (ξ i).re) * (1 / 4 * (L a ^ 2 * (ξ i).re)) =
      1 / 4 * L a ^ 2 := by
    have h := parseval hW h₁ (tangent a t w 1 0)
    rw [inner_tangent hw (inner_zero_left _) (inner_zero_left _)] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (h.trans (by simp))
    rw [i1, real_inner_comm (tangent a t w 1 0) (tangent a t w (ξ i) (q i)), i1]
  have p22 : ∑ i, 1 / 4 * (L a ^ 2 * (ξ i).im) * (1 / 4 * (L a ^ 2 * (ξ i).im)) =
      1 / 4 * L a ^ 2 := by
    have h := parseval hW h₂ (tangent a t w I 0)
    rw [inner_tangent hw (inner_zero_left _) (inner_zero_left _)] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (h.trans (by simp))
    rw [i2, real_inner_comm (tangent a t w I 0) (tangent a t w (ξ i) (q i)), i2]
  have p12 : ∑ i, 1 / 4 * (L a ^ 2 * (ξ i).re) * (1 / 4 * (L a ^ 2 * (ξ i).im)) = 0 := by
    have h := parseval hW h₁ (tangent a t w I 0)
    rw [inner_tangent hw (inner_zero_left _) (inner_zero_left _)] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (h.trans (by simp))
    rw [i1, real_inner_comm (tangent a t w I 0) (tangent a t w (ξ i) (q i)), i2]
  have s1 : ∑ i, (ξ i).re ^ 2 = 4 / L a ^ 2 := by
    have e : ∑ i, 1 / 4 * (L a ^ 2 * (ξ i).re) * (1 / 4 * (L a ^ 2 * (ξ i).re)) =
        L a ^ 4 / 16 * ∑ i, (ξ i).re ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at p11
    rw [eq_div_iff (by positivity)]
    refine mul_left_cancel₀ (by positivity : L a ^ 2 ≠ 0) ?_
    linear_combination 16 * p11
  have s2 : ∑ i, (ξ i).im ^ 2 = 4 / L a ^ 2 := by
    have e : ∑ i, 1 / 4 * (L a ^ 2 * (ξ i).im) * (1 / 4 * (L a ^ 2 * (ξ i).im)) =
        L a ^ 4 / 16 * ∑ i, (ξ i).im ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at p22
    rw [eq_div_iff (by positivity)]
    refine mul_left_cancel₀ (by positivity : L a ^ 2 ≠ 0) ?_
    linear_combination 16 * p22
  have s3 : ∑ i, (ξ i).re * (ξ i).im = 0 := by
    have e : ∑ i, 1 / 4 * (L a ^ 2 * (ξ i).re) * (1 / 4 * (L a ^ 2 * (ξ i).im)) =
        L a ^ 4 / 16 * ∑ i, (ξ i).re * (ξ i).im := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at p12
    exact (mul_eq_zero.mp p12).resolve_left (by positivity)
  have s4 : t ^ 2 * ∑ i, ‖q i‖ ^ 2 = 4 * k := by
    have e : ∀ i, 1 / 4 * (L a ^ 2 * ((ξ i).re ^ 2 + (ξ i).im ^ 2) + t ^ 2 * ‖q i‖ ^ 2) = 1 := by
      intro i
      have h1 := inner_tangent (a := a) (t := t) hw (ξ := ξ i) (ξ' := ξ i) (hq i) (hq i)
      rw [real_inner_self_eq_norm_sq, hW.1 i, real_inner_self_eq_norm_sq] at h1
      linarith [h1, (by ring : (ξ i).re ^ 2 + (ξ i).im ^ 2 =
        (ξ i).re * (ξ i).re + (ξ i).im * (ξ i).im)]
    have h2 : ∑ i, 1 / 4 * (L a ^ 2 * ((ξ i).re ^ 2 + (ξ i).im ^ 2) + t ^ 2 * ‖q i‖ ^ 2) = (k : ℝ) + 2 := by
      rw [Finset.sum_congr rfl fun i _ => e i]; simp [hcard]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, s1, s2] at h2
    have h3 : L a ^ 2 * (4 / L a ^ 2 + 4 / L a ^ 2) = 8 := by field_simp; norm_num
    rw [h3] at h2
    linarith
  -- each term
  obtain ⟨h, hh⟩ := inner_second hD
  have hterm : ∀ i, inner ℝ ((1 / 2 : ℝ) • emb
      (reVec (η i • F a + ξ i • ((2 : ℂ) • F₂ a (D (ξ i)))) 0)
      (reVec (η i • F a + ξ i • ((2 : ℂ) • F₂ a (D (ξ i)))) 1)
      (t • y i + (2 * reVec (ξ i • F a) 2) • q i +
        reVec (η i • F a + ξ i • ((2 : ℂ) • F₂ a (D (ξ i)))) 2 • w)) ν =
      κ / 2 * ((((ξ i).re ^ 2 - (ξ i).im ^ 2) * h.re - 2 * ((ξ i).re * (ξ i).im) * h.im) +
        4 * (t⁻¹ * (k / 4 * M₃ a)) * L a ^ 2 * (ξ i).im ^ 2 - t * ‖q i‖ ^ 2 * M₃ a) := by
    intro i
    rw [inner_smul_left, hform, inner_add_left, inner_smul_left, inner_smul_left, hq, hy, reVec_add,
      inner_add_left, hNF, hNM, inner_smul_right, hh, hμκ]
    have e : (ξ i ^ 2 * h).re = ((ξ i).re ^ 2 - (ξ i).im ^ 2) * h.re -
        2 * ((ξ i).re * (ξ i).im) * h.im := by
      rw [pow_two, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
    rw [e]
    simp
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
  have hsum : ∑ i, ((((ξ i).re ^ 2 - (ξ i).im ^ 2) * h.re - 2 * ((ξ i).re * (ξ i).im) * h.im) +
        4 * (t⁻¹ * (k / 4 * M₃ a)) * L a ^ 2 * (ξ i).im ^ 2 - t * ‖q i‖ ^ 2 * M₃ a) =
      (∑ i, (ξ i).re ^ 2 - ∑ i, (ξ i).im ^ 2) * h.re - 2 * (∑ i, (ξ i).re * (ξ i).im) * h.im +
        4 * (t⁻¹ * (k / 4 * M₃ a)) * L a ^ 2 * ∑ i, (ξ i).im ^ 2 -
          t⁻¹ * (t ^ 2 * ∑ i, ‖q i‖ ^ 2) * M₃ a := by
    have e : ∀ i, (((ξ i).re ^ 2 - (ξ i).im ^ 2) * h.re - 2 * ((ξ i).re * (ξ i).im) * h.im) +
        4 * (t⁻¹ * (k / 4 * M₃ a)) * L a ^ 2 * (ξ i).im ^ 2 - t * ‖q i‖ ^ 2 * M₃ a =
        (ξ i).re ^ 2 * h.re - (ξ i).im ^ 2 * h.re - (ξ i).re * (ξ i).im * (2 * h.im) +
          (ξ i).im ^ 2 * (4 * (t⁻¹ * (k / 4 * M₃ a)) * L a ^ 2) - ‖q i‖ ^ 2 * (t * M₃ a) :=
      fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => e i]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    have e2 : t⁻¹ * (t ^ 2 * ∑ i, ‖q i‖ ^ 2) = t * ∑ i, ‖q i‖ ^ 2 := by field_simp
    rw [e2]
    ring
  have e : 4 * (t⁻¹ * (k / 4 * M₃ a)) * L a ^ 2 * (4 / L a ^ 2) = 4 * k * t⁻¹ * M₃ a := by
    field_simp
  rw [hsum, s1, s2, s3, s4, e]
  ring

end

/-! ## The Laplacian of `X_u` -/

section

open MeasureTheory Set Metric Filter Topology Complex TwoScale Spinor Regularity ProfileSurface
open scoped Real ComplexConjugate ContDiff

/-- `toC3` of the real part minus `i` times the real part of `i v` gives `v` back. -/
lemma toC3_reVec (v : C3) : toC3 (reVec v) - I • toC3 (reVec (I • v)) = v := by
  ext l
  simp only [toC3, reVec_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp

/-- **The Laplacian**: `ΔX_u = ∂ₓ∂ₓX_u + ∂_y∂_yX_u = (k/t_u) (|b|² - |a|²) M(u)`. -/
theorem laplacian_X {k : ℕ} {u : ℂ → C2} (hu : IsSolutionOpen k u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    fderiv ℝ (fun w => fderiv ℝ (X u) w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ (X u) w I) z I =
      (k / t u z * (‖u z 1‖ ^ 2 - ‖u z 0‖ ^ 2)) • M (u z) := by
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
  have hud : HasFDerivAt u (fderiv ℝ u z) z :=
    ((hu.smooth.differentiableOn (by simp)).differentiableAt hb).hasFDerivAt
  have hF : HasFDerivAt (fun w => F (u w)) ((fderiv ℝ F (u z)).comp (fderiv ℝ u z)) z :=
    (hasFDerivAt_F (u z)).1.comp z hud
  -- `∂_e (D X_u · e) = Re (e ∂_e F(u))`
  have key : ∀ e : ℂ, fderiv ℝ (fun w => fderiv ℝ (X u) w e) z e =
      reVec (e • ((2 : ℂ) • F₂ (u z) (fderiv ℝ u z e))) := by
    intro e
    have h1 : (fun w => fderiv ℝ (X u) w e) =ᶠ[𝓝 z] fun w => reVecL (e • F (u w)) := by
      filter_upwards [hb] with w hw
      rw [(hasFDerivAt_X hu hw).fderiv, gradMap_apply, reVecL_apply]
    have h2 := reVecL.hasFDerivAt.comp z (hF.const_smul e)
    rw [h1.fderiv_eq]
    refine (congrArg (fun T : ℂ →L[ℝ] R3 => T e) h2.fderiv).trans ?_
    change reVecL (e • fderiv ℝ F (u z) (fderiv ℝ u z e)) = _
    rw [(hasFDerivAt_F (u z)).2, reVecL_apply]
  -- the equation at the point `z`
  have hQc : ContinuousOn (Q k u) (ball 0 1) :=
    (contDiffOn_Q (m := 0) (by simpa using hu.cont) hu.pos).continuousOn
  have hcl := dbar_classical (hu.smooth.of_le (by simp)) hQc ((dbarOn_one _ _).mpr hu.eq) hz
  have hlin : (1 : ℂ) • ((2 : ℂ) • F₂ (u z) (fderiv ℝ u z 1)) +
      I • ((2 : ℂ) • F₂ (u z) (fderiv ℝ u z I)) =
        (2 : ℂ) • F₂ (u z) (fderiv ℝ u z 1 + I • fderiv ℝ u z I) := by
    ext l
    fin_cases l <;> simp [F₂] <;> ring
  have hF₂ : F₂ (u z) ((2 : ℂ) • Q k u z) =
      ((2 * ((t u z)⁻¹ * (k / 4 * M₃ (u z))) : ℝ) : ℂ) • F₂ (u z) (J (u z)) := by
    rw [Q, G_eq]
    ext l
    fin_cases l <;> simp [F₂] <;> ring
  rw [key 1, key I, ← reVec_add, hlin, hcl, hF₂, F₂_J]
  ext l
  simp only [reVec_apply, PiLp.smul_apply, toC3, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  rw [M₃]
  ring

end

section

open MeasureTheory Set Metric Filter Topology Complex TwoScale Spinor Regularity ProfileSurface
open Immersed
open scoped Real ComplexConjugate ContDiff Manifold

variable {m : ℕ}

/-! ## The rotational map `½ (X₁, X₂, (1 + X₃) w)` -/

/-- `G(z, w) = ½ (X₁(z), X₂(z), (1 + X₃(z)) w)`. -/
def rot (u : ℂ → C2) (p : ℂ × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 2)) :=
  (1 / 2 : ℝ) • emb (X u p.1 0) (X u p.1 1) (t u p.1 • p.2)

/-- `½ emb(P₁, P₂, v)` as a linear map of `(P, v)`. -/
def halfEmb : R3 × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
  (1 / 2 : ℝ) • embL.comp (((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)))

@[simp] lemma halfEmb_apply (P : R3) (v : EuclideanSpace ℝ (Fin m)) :
    halfEmb (P, v) = (1 / 2 : ℝ) • emb (P 0) (P 1) v := rfl

lemma rot_eq (u : ℂ → C2) (p : ℂ × EuclideanSpace ℝ (Fin m)) :
    rot u p = halfEmb (X u p.1, t u p.1 • p.2) := rfl

/-- The third coordinate on `ℝ³`. -/
def coord2 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 2

@[simp] lemma coord2_apply (P : R3) : coord2 P = P 2 := rfl

variable {k : ℕ} {u : ℂ → C2}

lemma contDiffOn_X (h : IsSolutionOpen k u) : ContDiffOn ℝ ∞ (X u) (ball 0 1) := by
  have h1 : ContDiffOn ℝ ∞ (fun z => F (u z)) (ball 0 1) := contDiff_F.comp_contDiffOn h.smooth
  have h2 : ContDiffOn ℝ ∞ (rad 0 fun z => F (u z)) (ball 0 1) :=
    contDiffOn_infty.mpr fun n => rad_contDiffOn (h1.of_le (by exact_mod_cast le_top)) 0
  have h3 : ContDiffOn ℝ ∞ (fun z => reVecL (z • rad 0 (fun z => F (u z)) z)) (ball 0 1) :=
    reVecL.contDiff.comp_contDiffOn (contDiffOn_id.smul h2)
  exact h3.congr fun z _ => X_eq_rad u z

lemma contDiffOn_rot (h : IsSolutionOpen k u) :
    ContDiffOn ℝ ∞ (rot (m := m) u) (ball 0 1 ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℂ × EuclideanSpace ℝ (Fin m) => X u p.1) (ball 0 1 ×ˢ univ) :=
    (contDiffOn_X h).comp contDiff_fst.contDiffOn fun p hp => hp.1
  have h2 : ContDiffOn ℝ ∞ (fun p : ℂ × EuclideanSpace ℝ (Fin m) => t u p.1) (ball 0 1 ×ˢ univ) :=
    contDiffOn_const.add (coord2.contDiff.comp_contDiffOn h1)
  exact halfEmb.contDiff.comp_contDiffOn (h1.prodMk (h2.smul contDiff_snd.contDiffOn))

/-- The derivative of `rot` in the direction `(ξ, q)` is `tangent`. -/
lemma hasFDerivAt_rot (h : IsSolutionOpen k u) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (w : EuclideanSpace ℝ (Fin m)) : ∃ D : ℂ × EuclideanSpace ℝ (Fin m) →L[ℝ] _,
    HasFDerivAt (rot u) D (z, w) ∧ ∀ ξ q, D (ξ, q) = tangent (u z) (t u z) w ξ q := by
  have h1 : HasFDerivAt (fun p : ℂ × EuclideanSpace ℝ (Fin m) => X u p.1)
      ((gradMap (F (u z))).comp (ContinuousLinearMap.fst ℝ _ _)) (z, w) :=
    HasFDerivAt.comp (z, w) (f := Prod.fst) (hasFDerivAt_X h hz) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × EuclideanSpace ℝ (Fin m) => t u p.1)
      (coord2.comp ((gradMap (F (u z))).comp (ContinuousLinearMap.fst ℝ _ _))) (z, w) :=
    (coord2.hasFDerivAt.comp (z, w) h1).const_add 1
  have h3 := halfEmb.hasFDerivAt.comp (z, w) (h1.prodMk (h2.smul (hasFDerivAt_snd (p := (z, w)))))
  refine ⟨_, h3, fun ξ q => ?_⟩
  simp [tangent]

/-! ## Derivatives of vector-valued maps on manifolds, as plain linear maps -/

section dmap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂]

/-- `mvfderiv`, with the tangent space `T_x M` written as the model space `E`. -/
def dmap (f : M → E₁) (x : M) : E →L[ℝ] E₁ := mvfderiv I f x

variable {I}

lemma dmap_prodMk {f : M → E₁} {g : M → E₂} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, E₁) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, E₂) g x) :
    MDifferentiableAt I 𝓘(ℝ, E₁ × E₂) (fun x => (f x, g x)) x ∧
      dmap I (fun x => (f x, g x)) x = (dmap I f x).prod (dmap I g x) := by
  have h : HasMFDerivAt I 𝓘(ℝ, E₁ × E₂) (fun x => (f x, g x)) x
      ((mvfderiv I f x).prod (mvfderiv I g x)) :=
    ⟨hf.hasMFDerivAt.1.prodMk hg.hasMFDerivAt.1, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  exact ⟨h.mdifferentiableAt, h.mfderiv⟩

lemma dmap_comp {f : M → E₁} {g : E₁ → E₂} {D : E₁ →L[ℝ] E₂} {x : M}
    (hg : HasFDerivAt g D (f x)) (hf : MDifferentiableAt I 𝓘(ℝ, E₁) f x) :
    dmap I (fun x => g (f x)) x = D.comp (dmap I f x) :=
  (hg.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv

/-- Chain rule along a curve. -/
lemma hasDerivAt_dmap {f : M → E₁} {γ : ℝ → M} {s : ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, E₁) f (γ s))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s) : ∃ v : E,
      (v = (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) : TangentSpace I (γ s))) ∧
      HasDerivAt (fun s => f (γ s)) (dmap I f (γ s) v) s := by
  refine ⟨_, rfl, ?_⟩
  let D : ℝ →L[ℝ] E₁ := (mvfderiv I f (γ s)).comp (mfderiv 𝓘(ℝ, ℝ) I γ s)
  have h1 : HasFDerivAt (fun s => f (γ s)) D s :=
    (hf.hasMFDerivAt.comp s hγ.hasMFDerivAt).hasFDerivAt
  exact h1.hasDerivAt

end dmap

/-! ## Manifolds over the disk and over the unit sphere -/

variable {EB HB B EN HN N : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]

/-- A base manifold over the disk: `pr : B → D₁` is smooth with bijective derivative. -/
structure IsBase (IB : ModelWithCorners ℝ EB HB) (pr : B → ℂ) : Prop where
  smooth : ContMDiff IB 𝓘(ℝ, ℂ) ∞ pr
  mem : ∀ b, pr b ∈ ball (0 : ℂ) 1
  bij : ∀ b, Function.Bijective (dmap IB pr b)

/-- A fibre over the unit sphere: `j : N → S^{m-1} ⊂ ℝ^m` is smooth, and its derivative maps `T_p N`
bijectively onto the orthogonal complement of `j(p)`. -/
structure IsFibre (IN : ModelWithCorners ℝ EN HN) (j : N → EuclideanSpace ℝ (Fin m)) : Prop where
  smooth : ContMDiff IN 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ j
  norm : ∀ p, ‖j p‖ = 1
  inj : ∀ p, Function.Injective (dmap IN j p)
  perp : ∀ p v, inner ℝ (dmap IN j p v) (j p) = 0
  surj : ∀ p (q : EuclideanSpace ℝ (Fin m)), inner ℝ q (j p) = 0 → ∃ v, dmap IN j p v = q

/-- `Φ(b, p) = ½ (X₁(pr b), X₂(pr b), (1 + X₃(pr b)) j(p))`. -/
def rotMap (u : ℂ → C2) (pr : B → ℂ) (j : N → EuclideanSpace ℝ (Fin m)) (x : B × N) :
    EuclideanSpace ℝ (Fin (m + 2)) := rot u (pr x.1, j x.2)

variable {pr : B → ℂ} {j : N → EuclideanSpace ℝ (Fin m)}

lemma contMDiff_pair (hpr : IsBase IB pr) (hj : IsFibre IN j) : ContMDiff (IB.prod IN)
    𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin m)) ∞ fun x : B × N => (pr x.1, j x.2) :=
  (hpr.smooth.comp contMDiff_fst).prodMk_space (hj.smooth.comp contMDiff_snd)

lemma contMDiff_rotMap (hu : IsSolutionOpen k u) (hpr : IsBase IB pr) (hj : IsFibre IN j) :
    ContMDiff (IB.prod IN) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 2))) ∞ (rotMap u pr j) :=
  (contDiffOn_rot hu).contMDiffOn.comp_contMDiff (contMDiff_pair hpr hj)
    fun x => ⟨hpr.mem x.1, mem_univ _⟩

/-- The derivative of `Φ`. -/
lemma dmap_rotMap (hu : IsSolutionOpen k u) (hpr : IsBase IB pr) (hj : IsFibre IN j) (x : B × N)
    (v : EB × EN) : dmap (IB.prod IN) (rotMap u pr j) x v =
      tangent (u (pr x.1)) (t u (pr x.1)) (j x.2) (dmap IB pr x.1 v.1) (dmap IN j x.2 v.2) := by
  obtain ⟨D, hD, hDt⟩ := hasFDerivAt_rot hu (hpr.mem x.1) (j x.2)
  have h1 : HasMFDerivAt (IB.prod IN) 𝓘(ℝ, ℂ) (fun x : B × N => pr x.1) x
      ((mvfderiv IB pr x.1).comp (ContinuousLinearMap.fst ℝ EB EN)) :=
    HasMFDerivAt.comp x (f := Prod.fst)
      (hpr.smooth.mdifferentiable (by simp) x.1).hasMFDerivAt (hasMFDerivAt_fst x)
  have h2 : HasMFDerivAt (IB.prod IN) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (fun x : B × N => j x.2) x
      ((mvfderiv IN j x.2).comp (ContinuousLinearMap.snd ℝ EB EN)) :=
    HasMFDerivAt.comp x (f := Prod.snd)
      (hj.smooth.mdifferentiable (by simp) x.2).hasMFDerivAt (hasMFDerivAt_snd x)
  obtain ⟨h3, h4⟩ := dmap_prodMk h1.mdifferentiableAt h2.mdifferentiableAt
  have e1 : dmap (IB.prod IN) (fun x : B × N => pr x.1) x =
      (dmap IB pr x.1).comp (ContinuousLinearMap.fst ℝ EB EN) := h1.mfderiv
  have e2 : dmap (IB.prod IN) (fun x : B × N => j x.2) x =
      (dmap IN j x.2).comp (ContinuousLinearMap.snd ℝ EB EN) := h2.mfderiv
  have h5 : dmap (IB.prod IN) (rotMap u pr j) x =
      D.comp (dmap (IB.prod IN) (fun x : B × N => (pr x.1, j x.2)) x) :=
    dmap_comp (f := fun x : B × N => (pr x.1, j x.2)) (g := rot u) hD h3
  rw [h5, h4, e1, e2, ← hDt]
  rfl

lemma norm_tangent_sq {a : C2} {t : ℝ} {w : EuclideanSpace ℝ (Fin m)} (hw : ‖w‖ = 1) {ξ : ℂ}
    {q : EuclideanSpace ℝ (Fin m)} (hq : inner ℝ q w = 0) :
    ‖tangent a t w ξ q‖ ^ 2 = 1 / 4 * (L a ^ 2 * ‖ξ‖ ^ 2 + t ^ 2 * ‖q‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_tangent hw hq hq, real_inner_self_eq_norm_sq,
    Complex.sq_norm, Complex.normSq_apply]

/-- **The induced metric** (2.16), scaled by `1/4`: `g = ¼ (|u|⁴ |dz|² + t_u² g_S)`. -/
theorem induced_metric (hu : IsSolutionOpen k u) (hpr : IsBase IB pr) (hj : IsFibre IN j) (x : B × N)
    (v : EB × EN) : ‖dmap (IB.prod IN) (rotMap u pr j) x v‖ ^ 2 =
      1 / 4 * (‖u (pr x.1)‖ ^ 4 * ‖dmap IB pr x.1 v.1‖ ^ 2 +
        t u (pr x.1) ^ 2 * ‖dmap IN j x.2 v.2‖ ^ 2) := by
  rw [dmap_rotMap hu hpr hj, norm_tangent_sq (hj.norm _) (hj.perp _ _), L_eq]
  ring

theorem isImmersive_rotMap (hu : IsSolutionOpen k u) (hne : ∀ b, u (pr b) ≠ 0) (hpr : IsBase IB pr) (hj : IsFibre IN j) :
    IsImmersive (IB.prod IN) (rotMap u pr j) := by
  intro x
  change Function.Injective (dmap (IB.prod IN) (rotMap u pr j) x)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := induced_metric hu hpr hj x v
  rw [hv, norm_zero] at h1
  have hun : 0 < ‖u (pr x.1)‖ := norm_pos_iff.mpr (hne x.1)
  have htp := hu.pos _ (hpr.mem x.1)
  have h2 : 0 ≤ ‖u (pr x.1)‖ ^ 4 * ‖dmap IB pr x.1 v.1‖ ^ 2 := by positivity
  have h3 : 0 ≤ t u (pr x.1) ^ 2 * ‖dmap IN j x.2 v.2‖ ^ 2 := by positivity
  have h4 : ‖u (pr x.1)‖ ^ 4 * ‖dmap IB pr x.1 v.1‖ ^ 2 = 0 := by linarith
  have h5 : t u (pr x.1) ^ 2 * ‖dmap IN j x.2 v.2‖ ^ 2 = 0 := by linarith
  have h6 : dmap IB pr x.1 v.1 = 0 := by
    have := (mul_eq_zero.mp h4).resolve_left (by positivity)
    simpa using this
  have h7 : dmap IN j x.2 v.2 = 0 := by
    have := (mul_eq_zero.mp h5).resolve_left (by positivity)
    simpa using this
  exact Prod.ext ((hpr.bij x.1).1 (by rw [h6]; simp)) (hj.inj x.2 (by rw [h7]; simp))

/-! ## Minimality -/

lemma differentiableAt_deriv {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {f : ℝ → E₁}
    {s : ℝ} (h : ContDiffAt ℝ 2 f s) : DifferentiableAt ℝ (deriv f) s := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) s := h.fderiv_right (by norm_num)
  have h2 : deriv f = fun x => fderiv ℝ f x 1 := by funext x; exact (fderiv_apply_one_eq_deriv).symm
  rw [h2]
  exact (h1.clm_apply contDiffAt_const).differentiableAt one_ne_zero

/-- First and second derivative of `Φ` along a curve `(ζ(s), w(s))` in `D₁ × S^{m-1}`. -/
lemma second_deriv (hu : IsSolutionOpen k u) {ζ : ℝ → ℂ} {w : ℝ → EuclideanSpace ℝ (Fin m)}
    (hζ : ContDiffAt ℝ 2 ζ 0) (hw : ContDiffAt ℝ 2 w 0) (hz : ζ 0 ∈ ball (0 : ℂ) 1) :
    deriv (fun s => rot u (ζ s, w s)) 0 =
        tangent (u (ζ 0)) (t u (ζ 0)) (w 0) (deriv ζ 0) (deriv w 0) ∧
      deriv (deriv fun s => rot u (ζ s, w s)) 0 = (1 / 2 : ℝ) • emb
        (reVec (deriv (deriv ζ) 0 • F (u (ζ 0)) + deriv ζ 0 •
          ((2 : ℂ) • F₂ (u (ζ 0)) (fderiv ℝ u (ζ 0) (deriv ζ 0)))) 0)
        (reVec (deriv (deriv ζ) 0 • F (u (ζ 0)) + deriv ζ 0 •
          ((2 : ℂ) • F₂ (u (ζ 0)) (fderiv ℝ u (ζ 0) (deriv ζ 0)))) 1)
        (t u (ζ 0) • deriv (deriv w) 0 + (2 * reVec (deriv ζ 0 • F (u (ζ 0))) 2) • deriv w 0 +
          reVec (deriv (deriv ζ) 0 • F (u (ζ 0)) + deriv ζ 0 •
            ((2 : ℂ) • F₂ (u (ζ 0)) (fderiv ℝ u (ζ 0) (deriv ζ 0)))) 2 • w 0) := by
  -- differentiability near `0`
  have d1 : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ ζ s := by
    filter_upwards [hζ.eventually (by simp)] with s hs using hs.differentiableAt (by simp)
  have d2 : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ w s := by
    filter_upwards [hw.eventually (by simp)] with s hs using hs.differentiableAt (by simp)
  have d3 : DifferentiableAt ℝ (deriv ζ) 0 := differentiableAt_deriv hζ
  have d4 : DifferentiableAt ℝ (deriv w) 0 := differentiableAt_deriv hw
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), ζ s ∈ ball (0 : ℂ) 1 :=
    hζ.continuousAt.eventually_mem (isOpen_ball.mem_nhds hz)
  -- the first derivative near `0`
  have hfirst : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => rot u (ζ s, w s))
      (tangent (u (ζ s)) (t u (ζ s)) (w s) (deriv ζ s) (deriv w s)) s := by
    filter_upwards [d1, d2, hb] with s h1 h2 h3
    obtain ⟨D, hD, hDt⟩ := hasFDerivAt_rot hu h3 (w s)
    rw [← hDt]
    exact hD.comp_hasDerivAt s (h1.hasDerivAt.prodMk h2.hasDerivAt)
  refine ⟨hfirst.self_of_nhds.deriv, ?_⟩
  have hev : deriv (fun s => rot u (ζ s, w s)) =ᶠ[𝓝 0]
      fun s => halfEmb (reVecL (deriv ζ s • F (u (ζ s))),
        t u (ζ s) • deriv w s + coord2 (reVecL (deriv ζ s • F (u (ζ s)))) • w s) := by
    filter_upwards [hfirst] with s hs
    rw [hs.deriv]; rfl
  rw [hev.deriv_eq]
  -- the derivative of `F ∘ u ∘ ζ`
  have hud : HasFDerivAt u (fderiv ℝ u (ζ 0)) (ζ 0) :=
    ((hu.smooth.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have e1 : HasDerivAt ζ (deriv ζ 0) 0 := d1.self_of_nhds.hasDerivAt
  have e2 : HasDerivAt w (deriv w 0) 0 := d2.self_of_nhds.hasDerivAt
  have e3 : HasDerivAt (fun s => F (u (ζ s)))
      ((2 : ℂ) • F₂ (u (ζ 0)) (fderiv ℝ u (ζ 0) (deriv ζ 0))) 0 := by
    have := (hasFDerivAt_F (u (ζ 0))).1.comp_hasDerivAt 0 (hud.comp_hasDerivAt 0 e1)
    rwa [(hasFDerivAt_F (u (ζ 0))).2] at this
  have e4 := (d3.hasDerivAt.smul e3)
  have e5 := reVecL.hasFDerivAt.comp_hasDerivAt 0 e4
  have e6 : HasDerivAt (fun s => t u (ζ s)) (coord2 (reVecL (deriv ζ 0 • F (u (ζ 0))))) 0 := by
    have h1 := (hasFDerivAt_X hu hz).comp_hasDerivAt 0 e1
    exact (coord2.hasFDerivAt.comp_hasDerivAt 0 h1).const_add 1
  have e7 := (e6.smul d4.hasDerivAt).add ((coord2.hasFDerivAt.comp_hasDerivAt 0 e5).smul e2)
  have e8 := halfEmb.hasFDerivAt.comp_hasDerivAt 0 (e5.prodMk e7)
  refine e8.deriv.trans ?_
  rw [halfEmb_apply]
  congr 2
  · simp [add_comm]
  · simp [add_comm]
  · simp only [reVecL_apply, coord2_apply, Function.comp_apply]
    rw [add_comm (deriv ζ 0 • _)]
    module

/-- Differentiating `|w|² = 1` twice. -/
lemma sphere_curve {w : ℝ → EuclideanSpace ℝ (Fin m)} (hw : ContDiffAt ℝ 2 w 0)
    (h1 : ∀ s, ‖w s‖ = 1) : inner ℝ (deriv w 0) (w 0) = 0 ∧
      inner ℝ (deriv (deriv w) 0) (w 0) = -‖deriv w 0‖ ^ 2 := by
  have d : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ w s := by
    filter_upwards [hw.eventually (by simp)] with s hs using hs.differentiableAt (by simp)
  have hfirst : ∀ᶠ s in 𝓝 (0 : ℝ), inner ℝ (deriv w s) (w s) = 0 := by
    filter_upwards [d] with s hs
    have e1 := hs.hasDerivAt.inner ℝ hs.hasDerivAt
    have e2 : (fun s => (inner ℝ (w s) (w s) : ℝ)) = fun _ => 1 := by
      funext s; rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [e2] at e1
    have e3 := e1.unique (hasDerivAt_const s (1 : ℝ))
    rw [real_inner_comm (w s)] at e3
    rw [real_inner_comm (deriv w s)] at e3
    linarith [real_inner_comm (w s) (deriv w s)]
  refine ⟨hfirst.self_of_nhds, ?_⟩
  have e1 := (differentiableAt_deriv hw).hasDerivAt.inner ℝ d.self_of_nhds.hasDerivAt
  have e2 := e1.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ))
    (hfirst.mono fun s hs => hs.symm)
  have e3 := e2.unique (hasDerivAt_const 0 (0 : ℝ))
  rw [real_inner_self_eq_norm_sq] at e3
  linarith

/-- **Minimality** (Proposition 9): the mean curvature of `Φ` vanishes. -/
theorem isMinimal_rotMap [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EN]
    (hB : Module.finrank ℝ EB = 2) (hN : Module.finrank ℝ EN = k) (hu : IsSolutionOpen k u)
    (hne : ∀ b, u (pr b) ≠ 0) (hpr : IsBase IB pr) (hj : IsFibre IN j) : IsMinimal (IB.prod IN) (rotMap u pr j) := by
  intro x ν hν c hc0 hc2 hon
  have hz := hpr.mem x.1
  have hw1 := hj.norm x.2
  have hfr : Module.finrank ℝ (EB × EN) = k + 2 := by
    rw [Module.finrank_prod, hB, hN, add_comm]
  -- the two components of the curves
  let ζ : Fin (Module.finrank ℝ (EB × EN)) → ℝ → ℂ := fun i s => pr (c i s).1
  let w : Fin (Module.finrank ℝ (EB × EN)) → ℝ → EuclideanSpace ℝ (Fin m) := fun i s => j (c i s).2
  have hcomp : ∀ i, (fun s => rotMap u pr j (c i s)) = fun s => rot u (ζ i s, w i s) :=
    fun i => rfl
  have hζ0 : ∀ i, ζ i 0 = pr x.1 := fun i => by simp only [ζ, hc0]
  have hw0 : ∀ i, w i 0 = j x.2 := fun i => by simp only [w, hc0]
  have hζ : ∀ i, ContDiffAt ℝ 2 (ζ i) 0 := fun i => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 2 (ζ i) 0 :=
      ((hpr.smooth.of_le (by norm_cast)).comp contMDiff_fst).contMDiffAt.comp 0 (hc2 i)
    exact contMDiffAt_iff_contDiffAt.mp h1
  have hw : ∀ i, ContDiffAt ℝ 2 (w i) 0 := fun i => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 2 (w i) 0 :=
      ((hj.smooth.of_le (by norm_cast)).comp contMDiff_snd).contMDiffAt.comp 0 (hc2 i)
    exact contMDiffAt_iff_contDiffAt.mp h1
  have hsd := fun i => second_deriv hu (hζ i) (hw i) (by rw [hζ0]; exact hz)
  have hsp := fun i => sphere_curve (hw i) fun s => hj.norm _
  simp only [hζ0, hw0] at hsd hsp
  simp only [hcomp, (hsd _).1] at hon
  -- the tangent space
  set D := dmap (IB.prod IN) (rotMap u pr j) x with hD
  have hDi : Function.Injective D := isImmersive_rotMap hu hne hpr hj x
  have hDt : ∀ (ξ : ℂ) (q : EuclideanSpace ℝ (Fin m)), inner ℝ q (j x.2) = 0 →
      ∃ v, D v = tangent (u (pr x.1)) (t u (pr x.1)) (j x.2) ξ q := by
    intro ξ q hq
    obtain ⟨v₁, hv₁⟩ := (hpr.bij x.1).2 ξ
    obtain ⟨v₂, hv₂⟩ := hj.surj x.2 q hq
    exact ⟨(v₁, v₂), by rw [hD, dmap_rotMap hu hpr hj, hv₁, hv₂]⟩
  -- the frame spans it
  have hspan : Submodule.span ℝ (range fun i => tangent (u (pr x.1)) (t u (pr x.1)) (j x.2)
      (deriv (ζ i) 0) (deriv (w i) 0)) = LinearMap.range (D : EB × EN →ₗ[ℝ] _) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨v, hv⟩ := hDt (deriv (ζ i) 0) (deriv (w i) 0) (hsp i).1
      exact ⟨v, hv⟩
    · rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin,
        LinearMap.finrank_range_of_inj hDi]
  have hmem : ∀ ξ : ℂ, tangent (u (pr x.1)) (t u (pr x.1)) (j x.2) ξ 0 ∈ Submodule.span ℝ
      (range fun i => tangent (u (pr x.1)) (t u (pr x.1)) (j x.2)
        (deriv (ζ i) 0) (deriv (w i) 0)) := by
    intro ξ
    rw [hspan]
    obtain ⟨v, hv⟩ := hDt ξ 0 (inner_zero_left _)
    exact ⟨v, hv⟩
  -- the equation for `u` at the point
  have hcl : fderiv ℝ u (pr x.1) 1 + I • fderiv ℝ u (pr x.1) I =
      (2 : ℂ) • ((((t u (pr x.1))⁻¹ * (k / 4 * M₃ (u (pr x.1))) : ℝ) : ℂ) • J (u (pr x.1))) := by
    have hQc : ContinuousOn (Q k u) (ball 0 1) :=
      (contDiffOn_Q (m := 0) (by simpa using hu.smooth.continuousOn) hu.pos).continuousOn
    rw [dbar_classical (hu.smooth.of_le (by simp)) hQc ((dbarOn_one _ _).mpr hu.eq) hz, Q, G_eq]
    push_cast
    module
  have key := trace_eq_zero (m := m) (ι := Fin (Module.finrank ℝ (EB × EN))) (k := k)
    (by rw [Fintype.card_fin, hfr]) (hne x.1) (hu.pos _ hz) hw1 hcl
    (ξ := fun i => deriv (ζ i) 0) (η := fun i => deriv (deriv (ζ i)) 0)
    (q := fun i => deriv (w i) 0) (y := fun i => deriv (deriv (w i)) 0)
    (fun i => (hsp i).1) (fun i => (hsp i).2) hon (hmem 1) (hmem I) (ν := ν)
    (fun ξ q hq => by
      obtain ⟨v, hv⟩ := hDt ξ q hq
      rw [← hv]
      exact hν v)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) key
  rw [hcomp, (hsd i).2]

end

section

open Set Metric Filter Topology MeasureTheory Immersed
open scoped Manifold ContDiff

/-! ## Constant scaling -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma dmap_const_smul (c : ℝ) {Φ : M → F} {p : M} (hΦ : MDifferentiableAt I 𝓘(ℝ, F) Φ p) (v : E) :
    dmap I (fun x => c • Φ x) p v = c • dmap I Φ p v := by
  have h := dmap_comp (I := I) (f := Φ) (g := fun y : F => c • y)
    (D := c • ContinuousLinearMap.id ℝ F) ((hasFDerivAt_id (Φ p)).const_smul c) hΦ
  rw [h]; rfl

/-- A constant multiple of an immersion is an immersion. -/
lemma _root_.Immersed.IsImmersive.const_smul {Φ : M → F} (h : IsImmersive I Φ)
    (hΦ : MDifferentiable I 𝓘(ℝ, F) Φ) {c : ℝ} (hc : c ≠ 0) : IsImmersive I fun x => c • Φ x := by
  intro p v w hvw
  have h1 : c • dmap I Φ p v = c • dmap I Φ p w :=
    (dmap_const_smul c (hΦ p) v).symm.trans (hvw.trans (dmap_const_smul c (hΦ p) w))
  exact h p (smul_right_injective F hc h1)

/-- Constant scaling preserves minimality. -/
lemma _root_.Immersed.IsMinimal.const_smul {Φ : M → F} (h : IsMinimal I Φ)
    (hΦ : MDifferentiable I 𝓘(ℝ, F) Φ) {c : ℝ} (hc : c ≠ 0) : IsMinimal I fun x => c • Φ x := by
  intro p ν hν γ hγ0 hγ2 hon
  -- the same curves, traversed with speed `c`
  have hd1 : ∀ i, deriv (fun s => c • Φ (γ i s)) = fun s => c • deriv (fun s => Φ (γ i s)) s :=
    fun i => by funext s; exact deriv_const_smul_field c (fun s => Φ (γ i s))
  have hd2 : ∀ i, deriv (fun s => Φ (γ i (c * s))) = fun s =>
      c • deriv (fun s => Φ (γ i s)) (c * s) := fun i => by
    funext s; exact deriv_comp_mul_left c (fun s => Φ (γ i s)) s
  have key := h p ν (fun v => by
      have h1 : (inner ℝ (c • dmap I Φ p v) ν : ℝ) = 0 :=
        (congrArg (fun x => (inner ℝ x ν : ℝ)) (dmap_const_smul c (hΦ p) v)).symm.trans (hν v)
      rw [inner_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by simpa using hc))
    (fun i s => γ i (c * s)) (fun i => by simp [hγ0]) (fun i => by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (fun s : ℝ => c * s) 0 :=
        (contDiff_const.mul contDiff_id).contMDiff.contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (γ i) ((fun s : ℝ => c * s) 0) := by
        simpa using hγ2 i
      exact h2.comp 0 h1) (by
      have e : (fun i => deriv (fun s => Φ (γ i (c * s))) 0) =
          fun i => deriv (fun s => c • Φ (γ i s)) 0 := by
        funext i; rw [hd2, hd1]; simp
      rw [e]; exact hon)
  have e : ∀ i, deriv (deriv fun s => Φ (γ i (c * s))) 0 =
      c • deriv (deriv fun s => c • Φ (γ i s)) 0 := by
    intro i
    have e1 : deriv (fun s => c • deriv (fun s => Φ (γ i s)) (c * s)) 0 =
        c • (c • deriv (deriv fun s => Φ (γ i s)) 0) := by
      have h1 := deriv_const_smul_field (x := (0 : ℝ)) c
        (fun s => deriv (fun s => Φ (γ i s)) (c * s))
      have h2 := deriv_comp_mul_left c (deriv fun s => Φ (γ i s)) 0
      refine h1.trans ?_
      change c • deriv (fun s => deriv (fun s => Φ (γ i s)) (c * s)) 0 = _
      rw [h2, mul_zero]
    have e2 : deriv (fun s => c • deriv (fun s => Φ (γ i s)) s) 0 =
        c • deriv (deriv fun s => Φ (γ i s)) 0 :=
      deriv_const_smul_field c (deriv fun s => Φ (γ i s))
    rw [hd2, hd1, e1, e2]
  simp only [e, inner_smul_left, ← Finset.mul_sum] at key
  exact (mul_eq_zero.mp key).resolve_left (by simpa using hc)

end

section

open MeasureTheory Set Metric Filter Topology Complex Regularity
open Immersed TopologicalSpace
open scoped Real ComplexConjugate ContDiff Manifold ENNReal

/-! ## Open subsets of the disk as a base -/

lemma contMDiff_opensVal (O : Opens ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : O → ℂ) :=
  contMDiff_subtypeVal

lemma dmap_opensVal_bijective (O : Opens ℂ) (z : O) :
    Function.Bijective (dmap 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) z) := by
  classical
  -- a left and right inverse near `z`
  let ρ : ℂ → O := fun w => if h : w ∈ O then ⟨w, h⟩ else z
  have hρ : ∀ w (h : w ∈ O), ρ w = ⟨w, h⟩ := fun w h => dite_eq_left h
  have hρz : ρ z = z := hρ z z.2
  have hev : (Subtype.val ∘ ρ : ℂ → ℂ) =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [O.isOpen.mem_nhds z.2] with w hw
    simp [hρ w hw]
  have hρd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ (z : ℂ) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ ρ : ℂ → ℂ) (z : ℂ) :=
      contMDiffAt_id.congr_of_eventuallyEq hev
    exact ((ContMDiffAt.subtypeVal_comp_iff O ρ (z : ℂ)).mp h1).mdifferentiableAt (by simp)
  have hvd : ∀ w : O, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) w :=
    (contMDiff_opensVal O).mdifferentiable (by simp)
  let R : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ (z : ℂ)
  -- `val ∘ ρ = id` near `z`
  have h1 : ∀ v, dmap 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) z (R v) = v := by
    intro v
    have e1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val ∘ ρ : ℂ → ℂ) (z : ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) (ρ z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ (z : ℂ)) := mfderiv_comp _ (hvd _) hρd
    have e2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val ∘ ρ : ℂ → ℂ) (z : ℂ) =
        ContinuousLinearMap.id ℝ ℂ := hev.mfderiv_eq.trans mfderiv_id
    have e3 : dmap 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) (ρ z) (R v) = v := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (e1.symm.trans e2)
      exact this
    rwa [hρz] at e3
  -- surjective, hence bijective, because the dimensions agree
  have hsurj : Function.Surjective (dmap 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) z) := fun v => ⟨R v, h1 v⟩
  exact ⟨(LinearMap.injective_iff_surjective (f := (dmap 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) z :
    ℂ →ₗ[ℝ] ℂ))).mpr hsurj, hsurj⟩


lemma isBase_opens {O : Opens ℂ} (hO : (O : Set ℂ) ⊆ ball 0 1) :
    IsBase 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) where
  smooth := contMDiff_opensVal O
  mem z := hO z.2
  bij := dmap_opensVal_bijective O

/-! ## The sphere as a fibre -/

/-- The unit sphere `S^k ⊂ ℝ^{k+1}`. -/
abbrev Sph (k : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

instance finrank_fact (k : ℕ) : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

lemma isFibre_sphere (k : ℕ) :
    IsFibre (𝓡 k) (Subtype.val : Sph k → EuclideanSpace ℝ (Fin (k + 1))) where
  smooth := contMDiff_coe_sphere
  norm p := by simp
  inj p := injective_mvfderiv_subtypeVal_sphere p
  perp p v := by
    have h := range_mvfderiv_subtypeVal (n := k) p
    have h1 : dmap (𝓡 k) (Subtype.val : Sph k → EuclideanSpace ℝ (Fin (k + 1))) p v ∈
        (Submodule.span ℝ {(p : EuclideanSpace ℝ (Fin (k + 1)))})ᗮ := by
      rw [← h]; exact ⟨v, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at h1
    exact h1
  surj p q hq := by
    have h := range_mvfderiv_subtypeVal (n := k) p
    have h1 : q ∈ (Submodule.span ℝ {(p : EuclideanSpace ℝ (Fin (k + 1)))})ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; exact hq
    rw [← h] at h1
    exact h1


/-! ## The proposition -/

open Spinor in
/-- The rotational map `Φ_u(z, w) = (X₁(z), X₂(z), t_u(z) w) ∈ ℝ² × ℝ^{k+1} = ℝ^{k+3}`. -/
def bigPhi (k : ℕ) (u : ℂ → C2) (z : ℂ) (w : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1 + 2)) := emb (X u z 0) (X u z 1) (t u z • w)

open Spinor ProfileSurface in
/-- **Proposition 9.** Let `u` be a solution of (2.6) on `D₁`.

(a) `∂ₓX_u - i ∂_yX_u = F(u)` and `ΔX_u = (k/t_u) (|b|² - |a|²) M(u)` on `D₁`.

(b) On `O × S^k`, for any open `O ⊆ D₁` on which `u ≠ 0` (for example `O = {z ∈ D₁ : u(z) ≠ 0}`),
the map `Φ_u` is a smooth minimal immersion, and `|dΦ_u(v₁, v₂)|² = |u|⁴ |v₁|² + t_u² |v₂|²`, which is
the metric (2.16). Here `dmap … v₁ ∈ ℂ` and `dmap … v₂ ∈ T_ω S^k ⊂ ℝ^{k+1}` are the tangent vectors
`v₁ ∈ T_z O` and `v₂ ∈ T_ω S^k`, seen in `ℂ` and in `ℝ^{k+1}`.

(c) If `u` is a solution on `D̄₁`, then the boundary curve is `C¹`, and (2.17) holds with any bound `B`
for `|u|`, in particular with `B = ‖u‖_∞`. -/
theorem proposition9 {k : ℕ} {u : ℂ → C2} (hu : IsSolutionOpen k u) :
    -- (a)
    (∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (X u) z ∧
      toC3 (fderiv ℝ (X u) z 1) - Complex.I • toC3 (fderiv ℝ (X u) z Complex.I) = F (u z) ∧
      fderiv ℝ (fun w => fderiv ℝ (X u) w 1) z 1 +
          fderiv ℝ (fun w => fderiv ℝ (X u) w Complex.I) z Complex.I =
        (k / t u z * (‖u z 1‖ ^ 2 - ‖u z 0‖ ^ 2)) • M (u z)) ∧
    -- (b)
    (∀ O : Opens ℂ, (O : Set ℂ) ⊆ ball 0 1 → (∀ z ∈ O, u z ≠ 0) →
      ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 + 2))) ∞
        (fun x : O × Sph k => bigPhi k u x.1 x.2) ∧
      IsImmersive (𝓘(ℝ, ℂ).prod (𝓡 k)) (fun x : O × Sph k => bigPhi k u x.1 x.2) ∧
      IsMinimal (𝓘(ℝ, ℂ).prod (𝓡 k)) (fun x : O × Sph k => bigPhi k u x.1 x.2) ∧
      ∀ (x : O × Sph k) (v : ℂ × EuclideanSpace ℝ (Fin k)),
        ‖dmap (𝓘(ℝ, ℂ).prod (𝓡 k)) (fun x : O × Sph k => bigPhi k u x.1 x.2) x v‖ ^ 2 =
          ‖u x.1‖ ^ 4 * ‖dmap 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) x.1 v.1‖ ^ 2 +
            t u x.1 ^ 2 * ‖dmap (𝓡 k) (Subtype.val : Sph k → _) x.2 v.2‖ ^ 2) ∧
    -- (c)
    (IsSolution k u → ContDiff ℝ 1 (fun θ : ℝ => X u (cexp (θ * Complex.I))) ∧
      ∀ B : ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B) → ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
        ‖X u (r * cexp (θ * Complex.I)) - X u (cexp (θ * Complex.I))‖ ≤ B ^ 2 * (1 - r)) := by
  refine ⟨fun z hz => ?_, fun O hO hne => ?_, fun hcl => ⟨contDiff_boundary hcl,
    fun B hB r hr θ => radial_speed hcl.cont hB hr θ⟩⟩
  · have h1 := hasFDerivAt_X hu hz
    refine ⟨h1.differentiableAt, ?_, laplacian_X hu hz⟩
    rw [h1.fderiv, gradMap_apply, gradMap_apply, one_smul, toC3_reVec]
  · have hb := isBase_opens hO
    have hf := isFibre_sphere k
    have hne' : ∀ b : O, u ((Subtype.val : O → ℂ) b) ≠ 0 := fun b => hne b b.2
    have hs := contMDiff_rotMap hu hb hf
    have hd := hs.mdifferentiable (by simp)
    -- `Φ_u = 2 (½ Φ_u)`
    have e : (fun x : O × Sph k => bigPhi k u x.1 x.2) =
        fun x => (2 : ℝ) • rotMap u (Subtype.val : O → ℂ) (Subtype.val : Sph k → _) x := by
      funext x
      simp only [bigPhi, rotMap, rot, smul_smul]
      norm_num
    rw [e]
    refine ⟨(contDiff_const_smul (2 : ℝ)).contMDiff.comp hs, (isImmersive_rotMap hu hne' hb hf).const_smul hd two_ne_zero,
      (isMinimal_rotMap Complex.finrank_real_complex finrank_euclideanSpace_fin hu hne' hb
        hf).const_smul hd two_ne_zero, fun x v => ?_⟩
    rw [dmap_const_smul 2 (hd x), norm_smul, mul_pow, induced_metric hu hb hf]
    norm_num
    ring

end

end Rotation

#print axioms Rotation.proposition9
