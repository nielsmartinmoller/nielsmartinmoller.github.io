/-
The case `n = 2` of "Calabi's Conjectures for Hypersurfaces", first part of Section 6:
the surface `X_u : D₁ → ℝ³` of a holomorphic map `u : D₁ → ℂ²`.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last lines print the axioms used.

Dictionary (paper ↔ this file)
  ∂ₓX_u - i ∂_yX_u = F(u)          ↔ `hasFDerivAt_X`: `D X_u(z) v = Re (v F(u(z)))`
  ΔX_u = 0                         ↔ `laplacian_X`
  ⟨∂ₓX, ∂_yX⟩ = 0, |∂ₓX| = |∂_yX|  ↔ `inner_reVec_smul_F`, `conformalAt_X`
  the metric g = |u|⁴ |dz|²        ↔ `induced_metric`
  X_u is an immersion, minimal     ↔ `isImmersive_surf`, `isMinimal_surf`
  completeness in Theorem 15       ↔ `isComplete_surf`
  the boundary curve is C¹         ↔ `contDiff_boundary`

No condition on `t_u` is needed here. As in `Proposition9.lean`, the surface is studied on a manifold `B`
over the disk (`IsBase`): `B = D₁` in Theorem 15, and `B = O` for an open set `O ⊆ D₁` without zeros of `u`
in `holomorphic_surface`, which collects the statements of the second paragraph of Section 6.

The gradient identity is proved with a holomorphic primitive `G` of `F(u)`: `X_u = Re (G - G(0))`. The
paper refers to the calculation for Proposition 9 instead. As there, minimality is proved for an arbitrary
orthonormal frame of curves, not from `ΔX_u = 0`.
-/
import Completeness
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.Conformal.NormedSpace
import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap

noncomputable section

namespace Holomorphic

section

open MeasureTheory Set Metric Filter Topology Complex Spinor ProfileSurface
open scoped Real ComplexConjugate ContDiff

variable {u : ℂ → C2}

/-! ## The gradient identity -/

/-- `F ∘ u` is holomorphic. -/
lemma differentiableOn_F (hu : DifferentiableOn ℂ u (ball 0 1)) :
    DifferentiableOn ℂ (fun z => F (u z)) (ball 0 1) := by
  have h : ∀ i, DifferentiableOn ℂ (fun z => u z i) (ball 0 1) := differentiableOn_euclidean.mp hu
  refine differentiableOn_euclidean.mpr fun l => ?_
  fin_cases l
  · exact (((h 0).pow 2).sub ((h 1).pow 2)).congr fun z _ => F_zero (u z)
  · exact ((((h 0).pow 2).add ((h 1).pow 2)).const_mul I).congr fun z _ => F_one (u z)
  · exact (((h 0).const_mul 2).mul (h 1)).congr fun z _ => F_two (u z)

/-- `X_u` is the real part of a holomorphic primitive of `F(u)`. -/
lemma exists_primitive_F (hu : DifferentiableOn ℂ u (ball 0 1)) : ∃ G : ℂ → C3,
    (∀ z ∈ ball (0 : ℂ) 1, HasDerivAt G (F (u z)) z) ∧ ∀ z ∈ ball (0 : ℂ) 1, X u z = reVec (G z) := by
  have hF := differentiableOn_F hu
  obtain ⟨G, hG⟩ := hF.isExactOn_ball
  refine ⟨fun z => G z - G 0, fun z hz => (hG z hz).sub_const _, fun z hz => ?_⟩
  have hmem : ∀ s ∈ uIcc (0 : ℝ) 1, (s : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    nlinarith [hs.1, hs.2, norm_nonneg z]
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => G (s * z)) (z • F (u (s * z))) s := by
    intro s hs
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
    exact (hG _ (hmem s hs)).scomp s h2
  have h3 : ContinuousOn (fun s : ℝ => z • F (u (s * z))) (uIcc 0 1) :=
    (hF.continuousOn.comp
      (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * z).continuousOn hmem).const_smul z
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h3.intervalIntegrable
  rw [X, h4]
  simp

/-- **Gradient identity**: `D X_u(z) v = Re (v F(u(z)))`, that is, `∂ₓX_u - i ∂_yX_u = F(u)`. -/
theorem hasFDerivAt_X (hu : DifferentiableOn ℂ u (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasFDerivAt (X u) (gradMap (F (u z))) z := by
  obtain ⟨G, hG, hX⟩ := exists_primitive_F hu
  have h1 : HasFDerivAt (fun z => reVecL (G z)) (gradMap (F (u z))) z :=
    reVecL.hasFDerivAt.comp z ((hG z hz).hasFDerivAt.restrictScalars ℝ)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hX w hw

lemma contDiffOn_X (hu : DifferentiableOn ℂ u (ball 0 1)) : ContDiffOn ℝ ∞ (X u) (ball 0 1) := by
  obtain ⟨G, hG, hX⟩ := exists_primitive_F hu
  have h1 : DifferentiableOn ℂ G (ball 0 1) := fun z hz =>
    (hG z hz).differentiableAt.differentiableWithinAt
  have h2 : ContDiffOn ℝ ∞ G (ball 0 1) := (h1.contDiffOn isOpen_ball).restrict_scalars ℝ
  exact (reVecL.contDiff.comp_contDiffOn h2).congr hX

/-- `X_u` is harmonic. -/
theorem laplacian_X (hu : DifferentiableOn ℂ u (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    fderiv ℝ (fun w => fderiv ℝ (X u) w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ (X u) w I) z I = 0 := by
  have hF := ((differentiableOn_F hu).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  set f' := deriv (fun z => F (u z)) z
  have key : ∀ v : ℂ, fderiv ℝ (fun w => fderiv ℝ (X u) w v) z v = reVec (v • v • f') := by
    intro v
    have h1 : HasFDerivAt (fun w => reVecL (v • F (u w)))
        (reVecL.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight (v • f')).restrictScalars ℝ)) z :=
      reVecL.hasFDerivAt.comp z ((hF.const_smul v).hasFDerivAt.restrictScalars ℝ)
    have h2 : (fun w => fderiv ℝ (X u) w v) =ᶠ[𝓝 z] fun w => reVecL (v • F (u w)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [(hasFDerivAt_X hu hw).fderiv]; rfl
    rw [(h1.congr_of_eventuallyEq h2).fderiv]
    rfl
  rw [key, key, one_smul, one_smul, smul_smul, Complex.I_mul_I, ← reVec_add, neg_smul, one_smul,
    add_neg_cancel]
  ext l; simp [reVec]

/-- For a map that is holomorphic on `D₁` and continuous on `D̄₁`, the boundary curve is `C¹`. -/
theorem contDiff_boundary (hu : DifferentiableOn ℂ u (ball 0 1))
    (hc : ContinuousOn u (closedBall 0 1)) : ContDiff ℝ 1 fun θ : ℝ => X u (cexp (θ * I)) :=
  contDiff_boundary_of_gradient hc fun _ hz => hasFDerivAt_X hu hz

/-! ## Conformality -/

/-- `⟨Re (v F(ξ)), Re (w F(ξ))⟩ = |ξ|⁴ ⟨v, w⟩`. -/
lemma inner_reVec_smul_F (a : C2) (v w : ℂ) :
    (inner ℝ (reVec (v • F a)) (reVec (w • F a)) : ℝ) = ‖a‖ ^ 4 * (v.re * w.re + v.im * w.im) := by
  rw [Rotation.reVec_smul_F v, Rotation.reVec_smul_F w]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Rotation.inner_F_F,
    Rotation.inner_IF_IF, Rotation.inner_F_IF, conj_trivial]
  rw [real_inner_comm, Rotation.inner_F_IF, L_eq]
  ring

/-- `X_u` is conformal where `u ≠ 0`. -/
theorem conformalAt_X (hu : DifferentiableOn ℂ u (ball 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (h0 : u z ≠ 0) : ConformalAt (X u) z := by
  refine ⟨_, hasFDerivAt_X hu hz, (isConformalMap_iff _).mpr ⟨‖u z‖ ^ 4, ?_, fun v w => ?_⟩⟩
  · have := norm_pos_iff.mpr h0
    positivity
  · rw [gradMap_apply, gradMap_apply, inner_reVec_smul_F, Complex.inner]
    congr 1
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

/-! ## The trace of the second fundamental form -/

/-- If `ξ₁, ξ₂ ∈ ℂ = ℝ²` are orthogonal and have the same length, then `ξ₁² + ξ₂² = 0`. -/
lemma sum_sq_eq_zero {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 2) {ξ : ι → ℂ} {c : ℝ}
    (hn : ∀ i, c * ((ξ i).re ^ 2 + (ξ i).im ^ 2) = 1)
    (ho : ∀ i j, i ≠ j → c * ((ξ i).re * (ξ j).re + (ξ i).im * (ξ j).im) = 0) :
    ∑ i, ξ i ^ 2 = 0 := by
  let e := Fintype.equivFinOfCardEq hcard
  rw [← e.symm.sum_comp, Fin.sum_univ_two]
  have h0 := hn (e.symm 0)
  have h1 := hn (e.symm 1)
  have h2 := ho (e.symm 0) (e.symm 1) (e.symm.injective.ne (by decide))
  set x := ξ (e.symm 0)
  set y := ξ (e.symm 1)
  have hc : c ≠ 0 := by rintro rfl; simp at h0
  have h3 : x.re * y.re + x.im * y.im = 0 := (mul_eq_zero.mp h2).resolve_left hc
  have h4 : x.re ^ 2 + x.im ^ 2 = y.re ^ 2 + y.im ^ 2 := mul_left_cancel₀ hc (h0.trans h1.symm)
  have hx : x.re ^ 2 + x.im ^ 2 ≠ 0 := by intro h; rw [h, mul_zero] at h0; exact zero_ne_one h0
  -- `|x|² (x² + y²) = 0`, in coordinates
  apply Complex.ext
  · simp only [Complex.add_re, pow_two, Complex.mul_re, Complex.zero_re]
    refine (mul_eq_zero.mp (?_ : (x.re ^ 2 + x.im ^ 2) *
      (x.re * x.re - x.im * x.im + (y.re * y.re - y.im * y.im)) = 0)).resolve_left hx
    linear_combination (x.re ^ 2 - x.im ^ 2) * h4 + 2 * (x.re * y.re - x.im * y.im) * h3
  · simp only [Complex.add_im, pow_two, Complex.mul_im, Complex.zero_im]
    refine (mul_eq_zero.mp (?_ : (x.re ^ 2 + x.im ^ 2) *
      (x.re * x.im + x.im * x.re + (y.re * y.im + y.im * y.re)) = 0)).resolve_left hx
    linear_combination 2 * (x.re * x.im) * h4 + 2 * (x.re * y.im + x.im * y.re) * h3

/-- First and second derivative of `X_u` along a curve `ζ(s)` in `D₁`:
`Re (ζ' F(u))` and `Re (ζ'' F(u) + (ζ')² F(u)')`. -/
lemma second_deriv (hu : DifferentiableOn ℂ u (ball 0 1)) {ζ : ℝ → ℂ} (hζ : ContDiffAt ℝ 2 ζ 0)
    (hz : ζ 0 ∈ ball (0 : ℂ) 1) :
    deriv (fun s => X u (ζ s)) 0 = reVec (deriv ζ 0 • F (u (ζ 0))) ∧
      deriv (deriv fun s => X u (ζ s)) 0 = reVec (deriv (deriv ζ) 0 • F (u (ζ 0)) +
        deriv ζ 0 ^ 2 • deriv (fun z => F (u z)) (ζ 0)) := by
  have d1 : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ ζ s := by
    filter_upwards [hζ.eventually (by simp)] with s hs using hs.differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ (deriv ζ) 0 := Rotation.differentiableAt_deriv hζ
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), ζ s ∈ ball (0 : ℂ) 1 :=
    hζ.continuousAt.eventually_mem (isOpen_ball.mem_nhds hz)
  have hfirst : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => X u (ζ s))
      (reVec (deriv ζ s • F (u (ζ s)))) s := by
    filter_upwards [d1, hb] with s h1 h2
    exact (hasFDerivAt_X hu h2).comp_hasDerivAt s h1.hasDerivAt
  refine ⟨hfirst.self_of_nhds.deriv, ?_⟩
  have hev : deriv (fun s => X u (ζ s)) =ᶠ[𝓝 0] fun s => reVecL (deriv ζ s • F (u (ζ s))) :=
    hfirst.mono fun s hs => hs.deriv
  have hF := ((differentiableOn_F hu).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have h1 := hF.scomp (0 : ℝ) d1.self_of_nhds.hasDerivAt
  have h2 := reVecL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (d2.hasDerivAt.smul h1)
  rw [hev.deriv_eq]
  refine h2.deriv.trans ?_
  rw [reVecL_apply]
  congr 1
  rw [pow_two, mul_smul, add_comm]
  rfl

end

section

open MeasureTheory Set Metric Filter Topology Complex Spinor ProfileSurface Rotation
open Immersed TopologicalSpace
open scoped Real ComplexConjugate ContDiff Manifold ENNReal

variable {u : ℂ → C2}
variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] {pr : B → ℂ}

/-! ## The surface on a manifold over the disk -/

/-- The surface `X_u` on a manifold `B` over the disk. -/
def surf (u : ℂ → C2) (pr : B → ℂ) (x : B) : R3 := X u (pr x)

lemma contMDiff_surf (hu : DifferentiableOn ℂ u (ball 0 1)) (hpr : IsBase IB pr) :
    ContMDiff IB 𝓘(ℝ, R3) ∞ (surf u pr) :=
  (contDiffOn_X hu).contMDiffOn.comp_contMDiff hpr.smooth hpr.mem

lemma dmap_surf (hu : DifferentiableOn ℂ u (ball 0 1)) (hpr : IsBase IB pr) (x : B) (v : EB) :
    dmap IB (surf u pr) x v = reVec (dmap IB pr x v • F (u (pr x))) := by
  have h : dmap IB (surf u pr) x = (gradMap (F (u (pr x)))).comp (dmap IB pr x) :=
    dmap_comp (f := pr) (g := X u) (Holomorphic.hasFDerivAt_X hu (hpr.mem x))
      (hpr.smooth.mdifferentiable (by simp) x)
  rw [h]; rfl

/-- **The induced metric** `g = |u|⁴ |dz|²`. -/
theorem induced_metric (hu : DifferentiableOn ℂ u (ball 0 1)) (hpr : IsBase IB pr) (x : B) (v : EB) :
    ‖dmap IB (surf u pr) x v‖ = ‖u (pr x)‖ ^ 2 * ‖dmap IB pr x v‖ := by
  rw [dmap_surf hu hpr, norm_reVec_smul_F, L_eq, mul_comm]

theorem isImmersive_surf (hu : DifferentiableOn ℂ u (ball 0 1)) (hne : ∀ b, u (pr b) ≠ 0)
    (hpr : IsBase IB pr) : IsImmersive IB (surf u pr) := by
  intro x
  change Function.Injective (dmap IB (surf u pr) x)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := induced_metric hu hpr x v
  rw [hv, norm_zero] at h1
  have h2 : 0 < ‖u (pr x)‖ := norm_pos_iff.mpr (hne x)
  have h3 := norm_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left (by positivity))
  exact (hpr.bij x).1 (by rw [h3, map_zero])

/-- **Minimality**: the mean curvature of `X_u` vanishes. -/
theorem isMinimal_surf (hB : Module.finrank ℝ EB = 2) (hu : DifferentiableOn ℂ u (ball 0 1))
    (hpr : IsBase IB pr) : IsMinimal IB (surf u pr) := by
  intro x ν hν c hc0 hc2 hon
  let ζ : Fin (Module.finrank ℝ EB) → ℝ → ℂ := fun i s => pr (c i s)
  have hcomp : ∀ i, (fun s => surf u pr (c i s)) = fun s => X u (ζ i s) := fun i => rfl
  have hζ0 : ∀ i, ζ i 0 = pr x := fun i => by simp only [ζ, hc0]
  have hζ : ∀ i, ContDiffAt ℝ 2 (ζ i) 0 := fun i =>
    contMDiffAt_iff_contDiffAt.mp ((hpr.smooth.of_le (by norm_cast)).contMDiffAt.comp 0 (hc2 i))
  have hsd := fun i => Holomorphic.second_deriv hu (hζ i) (by rw [hζ0]; exact hpr.mem x)
  simp only [hζ0] at hsd
  simp only [hcomp, (hsd _).1] at hon
  set a := u (pr x)
  set f' := deriv (fun z => F (u z)) (pr x)
  -- `ν` is normal
  have hνF : ∀ ξ : ℂ, (inner ℝ (reVec (ξ • F a)) ν : ℝ) = 0 := by
    intro ξ
    obtain ⟨v, rfl⟩ := (hpr.bij x).2 ξ
    rw [← dmap_surf hu hpr]
    exact hν v
  -- `Σ ξ_i² = 0` for the velocities `ξ_i` of the curves in `D₁`
  have hsum : ∑ i, deriv (ζ i) 0 ^ 2 = 0 := by
    have hon' := orthonormal_iff_ite.mp hon
    refine sum_sq_eq_zero (c := ‖a‖ ^ 4) (by rw [Fintype.card_fin, hB]) (fun i => ?_)
      fun i j hij => ?_
    · have h := hon' i i
      rw [inner_reVec_smul_F, ite_eq_left rfl] at h
      rw [← h]; ring
    · have h := hon' i j
      rwa [inner_reVec_smul_F, ite_eq_right hij] at h
  calc ∑ i, (inner ℝ (deriv (deriv fun s => surf u pr (c i s)) 0) ν : ℝ)
      = ∑ i, (inner ℝ (reVec (deriv (ζ i) 0 ^ 2 • f')) ν : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcomp, (hsd i).2, reVec_add, inner_add_left, hνF, zero_add]
    _ = inner ℝ (reVec ((∑ i, deriv (ζ i) 0 ^ 2) • f')) ν := by
        rw [← sum_inner, Finset.sum_smul, ← reVecL_apply, map_sum]
        rfl
    _ = 0 := by
        rw [hsum, zero_smul, ← reVecL_apply, map_zero, inner_zero_left]

/-! ## Completeness -/

/-- **Completeness.** The proof is the one for Theorem 1, without the spherical factor: a curve of
bounded length crosses only finitely many of the annuli. -/
theorem isComplete_surf [IsManifold IB 1 B] [IB.Boundaryless] [FirstCountableTopology B]
    (hu : DifferentiableOn ℂ u (ball 0 1)) {a b c : ℕ → ℝ} (hl : IsLong u a b c) (hpr : IsBase IB pr)
    (hBc : ∀ ρ < 1, ∃ K : Set B, IsCompact K ∧ ∀ x, ‖pr x‖ ≤ ρ → x ∈ K) :
    IsComplete IB (surf u pr) := by
  refine isComplete_of_compact ((contMDiff_surf hu hpr).of_le (by norm_cast)) fun x R hR => ?_
  -- shift the annuli so that `x` lies inside the first one
  obtain ⟨n, hn⟩ : ∃ n, ‖pr x‖ ≤ a n := by
    have h1 := mem_ball_zero_iff.mp (hpr.mem x)
    obtain ⟨n, hn⟩ := (hl.blim.eventually (lt_mem_nhds h1)).exists
    exact ⟨n + 1, (hn.trans (hl.ba n)).le⟩
  have hs := hl.shift n
  obtain ⟨M, hM⟩ := (hs.div.eventually (eventually_ge_atTop R.toReal)).exists
  have hbm : StrictMono fun j => b (j + n) :=
    strictMono_nat_of_lt_succ fun j => (hs.ba j).trans (hs.ab (j + 1))
  obtain ⟨K, hK, hK'⟩ := hBc (b (M + n)) (hl.b1 _)
  refine ⟨K, hK, fun y hy => hK' _ ?_⟩
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_path hy
  have hγd : ∀ s ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) IB γ s := fun s hs =>
    ((hγ s (Ioo_subset_Icc_self hs)).contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt
      one_ne_zero
  let v : ℝ → EB := fun s => (mfderiv 𝓘(ℝ, ℝ) IB γ s (1 : ℝ) : TangentSpace IB (γ s))
  have hζd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => pr (γ s)) (dmap IB pr (γ s) (v s)) s := by
    intro s hs
    obtain ⟨_, rfl, h⟩ := hasDerivAt_dmap (hpr.smooth.mdifferentiable (by simp) (γ s)) (hγd s hs)
    exact h
  have hζc : ContDiffOn ℝ 1 (fun s => pr (γ s)) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp ((hpr.smooth.of_le (by norm_cast)).comp_contMDiffOn hγ)
  let f : ℝ → ℝ≥0∞ := fun s => ‖dmap IB (surf u pr) (γ s) (v s)‖ₑ
  have hlen' : ∫⁻ s in Icc (0 : ℝ) 1, f s < R := hlen
  by_contra hgt
  have hgt' : b (M + n) < ‖pr (γ 1)‖ := by rw [h1]; exact not_le.mp hgt
  have key := length_ge (κ := 1) zero_le_one hs.ab hs.ba hs.c0 hs.low hζc hζd
    (by rw [h0]; simpa using hn) (M := M) (fun i hi => (hbm hi).le.trans hgt'.le) (f := f)
    (fun s _ => by
      simp only [f]
      rw [← ofReal_norm, induced_metric hu hpr, one_mul])
  have h2 : R ≤ ENNReal.ofReal (1 * ∑ j ∈ Finset.range M,
      c (j + n) * (b (j + n) - a (j + n))) := by
    rw [← ENNReal.ofReal_toReal hR]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact absurd ((h2.trans key).trans_lt hlen') (lt_irrefl _)

/-! ## Summary: the second paragraph of Section 6 -/

/-- Let `u : D₁ → ℂ²` be holomorphic.

(a) `X_u(0) = 0`, and on `D₁`: `∂ₓX_u - i ∂_yX_u = F(u)`, `ΔX_u = 0`, `⟨∂ₓX_u, ∂_yX_u⟩ = 0` and
`|∂ₓX_u| = |∂_yX_u| = |u|²`.

(b) On any open `O ⊆ D₁` on which `u ≠ 0` (for example `O = {z ∈ D₁ : u(z) ≠ 0}`), `X_u` is a smooth
minimal immersion with induced metric `|u|⁴ |dz|²`. It is conformal at every point of `O`.

(c) If `u` is also continuous on `D̄₁`, then the boundary curve is `C¹`, and (2.17) holds with any bound
`B` for `|u|`. -/
theorem holomorphic_surface (hu : DifferentiableOn ℂ u (ball 0 1)) :
    -- (a)
    (X u 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (X u) z ∧
      toC3 (fderiv ℝ (X u) z 1) - Complex.I • toC3 (fderiv ℝ (X u) z Complex.I) = F (u z) ∧
      fderiv ℝ (fun w => fderiv ℝ (X u) w 1) z 1 +
          fderiv ℝ (fun w => fderiv ℝ (X u) w Complex.I) z Complex.I = 0 ∧
      inner ℝ (fderiv ℝ (X u) z 1) (fderiv ℝ (X u) z Complex.I) = (0 : ℝ) ∧
      ‖fderiv ℝ (X u) z 1‖ = ‖u z‖ ^ 2 ∧ ‖fderiv ℝ (X u) z Complex.I‖ = ‖u z‖ ^ 2) ∧
    -- (b)
    (∀ O : Opens ℂ, (O : Set ℂ) ⊆ ball 0 1 → (∀ z ∈ O, u z ≠ 0) →
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, R3) ∞ (fun z : O => X u z) ∧
      IsImmersive 𝓘(ℝ, ℂ) (fun z : O => X u z) ∧ IsMinimal 𝓘(ℝ, ℂ) (fun z : O => X u z) ∧
      (∀ z ∈ O, ConformalAt (X u) z) ∧
      ∀ (z : O) (v : ℂ), ‖dmap 𝓘(ℝ, ℂ) (fun z : O => X u z) z v‖ =
        ‖u z‖ ^ 2 * ‖dmap 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) z v‖) ∧
    -- (c)
    (ContinuousOn u (closedBall 0 1) → ContDiff ℝ 1 (fun θ : ℝ => X u (cexp (θ * Complex.I))) ∧
      ∀ B : ℝ, (∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B) → ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
        ‖X u (r * cexp (θ * Complex.I)) - X u (cexp (θ * Complex.I))‖ ≤ B ^ 2 * (1 - r)) := by
  refine ⟨⟨by ext l; simp [X, reVec], fun z hz => ?_⟩, fun O hO hne => ?_, fun hc =>
    ⟨contDiff_boundary hu hc, fun B hB r hr θ => radial_speed hc hB hr θ⟩⟩
  · have h1 := Holomorphic.hasFDerivAt_X hu hz
    refine ⟨h1.differentiableAt, ?_, Holomorphic.laplacian_X hu hz, ?_, ?_, ?_⟩
    · rw [h1.fderiv, gradMap_apply, gradMap_apply, one_smul, toC3_reVec]
    · rw [h1.fderiv, gradMap_apply, gradMap_apply, inner_reVec_smul_F]; simp
    · rw [h1.fderiv, gradMap_apply, norm_reVec_smul_F, norm_one, one_mul, L_eq]
    · rw [h1.fderiv, gradMap_apply, norm_reVec_smul_F, Complex.norm_I, one_mul, L_eq]
  · have hb := isBase_opens hO
    exact ⟨contMDiff_surf hu hb, isImmersive_surf hu (fun b => hne b b.2) hb,
      isMinimal_surf Complex.finrank_real_complex hu hb,
      fun z hz => conformalAt_X hu (hO hz) (hne z hz), fun z v => induced_metric hu hb z v⟩

end

end Holomorphic

#print axioms Holomorphic.holomorphic_surface
#print axioms Holomorphic.isComplete_surf
