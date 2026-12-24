/-
Lemma 8 of "Calabi's Conjectures for Hypersurfaces" (proved in the Appendix of the
paper): interior Hölder estimates for `∂v/∂z̄ = f`, and smoothness of solutions of `∂u/∂z̄ = Q_k(u)`.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last line prints the axioms used.
Imports `Lemma7.lean` (the definitions of `F`, `G_k`, `t_u`, `Q_k`) and `Lemma10.lean` (the operator
`op` and the Cauchy–Pompeiu formula; Lemma 10 does not use Lemma 8).

Dictionary (paper ↔ this file)
  D_r, D̄_R                      ↔ `ball 0 r`, `closedBall 0 R`
  ∂̄v = f in 𝒟'(D_r)            ↔ `DbarOn r v f` (for `r = 1` this is `TwoScale.DbarEq`)
  𝒞g for g supported in D₁      ↔ `cauchy g`
  C^{m, 3/4}_loc(D₁)            ↔ `HolClass m f`
  solution of (2.6) on D₁       ↔ `IsSolutionOpen k u`
  solution of (2.6) on D̄₁       ↔ `IsSolution k u`

  (A.1) `kernel_ineq`   (A.2) `cauchy_holder`   (A.3) `representation`   (A.4) `second_difference`
  Step 1 `DbarOn.contDiffOn_one`   Step 2 `DbarOn.deriv_eq`
  Step 3 `DbarOn.holClass`, `DbarOn.contDiffOn_succ`   Step 4 `solution_smooth`

The main statement is `Regularity.lemma8` at the end of the file. The proof has the steps of the Appendix.
These details differ:
- (A.2): the constant is `4κ/π` with the integral `κ = ∫_{|ζ| < 2} |ζ|^{-7/4} dA(ζ)` (`kap`). This is the
  constant `2^{21/4}` of the paper, but the integral is not evaluated here. The second estimate in (A.2) is
  not needed, because nothing is mollified.
- (A.3): the paper mollifies `U`. Here both sides are tested against `φ = ∂ψ/∂z̄`, where `ψ` is the Cauchy
  transform of the test function `φ`.
- Step 1: the limit of the difference quotients is identified by Mathlib's theorem on limits of
  derivatives, applied to averages of `v` over short segments (`exists_directional`).
- Step 4: `Q_k(u)(z)` is written as a smooth function of `u(z)`, `∫₀¹ F(u(sz)) ds` and `z` (`nonlin`), and
  composition with smooth maps preserves the classes. The paper uses sums, products and quotients.
-/
import Lemma7
import Lemma10
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.WithLp

open MeasureTheory Set Metric Filter Topology Complex TwoScale
open scoped Real ComplexConjugate ContDiff Convolution Interval

noncomputable section

namespace Regularity

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- `∂u/∂z̄ = f` in `𝒟'(D_r)`. -/
def DbarOn (r : ℝ) (u f : ℂ → V) : Prop :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
    -∫ z in ball (0 : ℂ) r, dbar φ z • u z = ∫ z in ball (0 : ℂ) r, φ z • f z

lemma dbarOn_one (u f : ℂ → V) : DbarOn 1 u f ↔ DbarEq u f := Iff.rfl

/-! ## Hölder continuity of the Cauchy transform -/

lemma integrable_kernel :
    Integrable ((ball (0 : ℂ) 2).indicator fun ζ => ‖ζ‖ ^ (-(7 / 4) : ℝ)) := by
  have h : IntegrableOn ((Iio (2 : ℝ)).indicator fun s => s ^ (-(3 / 4) : ℝ)) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, ← IntegrableOn, Iio_inter_Ioi]
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2)
      (r := (-(3 / 4) : ℝ)) (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h1
    exact h1.mono_set Ioo_subset_Ioc_self
  refine (integrable_radial h).congr (Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ‖ζ‖ < 2
  · have h1 : ζ ∈ ball (0 : ℂ) 2 := by simpa using hζ
    simp only [indicator_of_mem h1, indicator_of_mem (show ‖ζ‖ ∈ Iio 2 from hζ)]
    rcases eq_or_ne ζ 0 with rfl | h0
    · norm_num [Real.zero_rpow]
    · have : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
      rw [div_eq_mul_inv, ← Real.rpow_neg_one ‖ζ‖, ← Real.rpow_add this]
      norm_num
  · have h1 : ζ ∉ ball (0 : ℂ) 2 := by simpa using hζ
    simp only [indicator_of_notMem h1, indicator_of_notMem (show ‖ζ‖ ∉ Iio 2 from hζ), zero_div]

/-- `κ = ∫_{|ζ| < 2} |ζ|^{-7/4} dA(ζ)`. -/
def kap : ℝ := ∫ ζ : ℂ, (ball (0 : ℂ) 2).indicator (fun ζ => ‖ζ‖ ^ (-(7 / 4) : ℝ)) ζ

lemma kap_nonneg : 0 ≤ kap :=
  integral_nonneg fun ζ => indicator_nonneg (fun _ _ => by positivity) _

/-- The kernel inequality (A.1). -/
lemma kernel_ineq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (h : c ≤ a + b) :
    c / (a * b) ≤ 2 * c ^ (3 / 4 : ℝ) * (a ^ (-(7 / 4) : ℝ) + b ^ (-(7 / 4) : ℝ)) := by
  wlog hab : a ≤ b generalizing a b
  · have := this hb ha (by linarith) (le_of_not_ge hab)
    rwa [mul_comm b a, add_comm (b ^ (-(7 / 4) : ℝ))] at this
  have key : ∀ x : ℝ, 0 ≤ x → ∃ y : ℝ, 0 ≤ y ∧ x = y ^ 4 ∧ (0 < x → 0 < y) := fun x hx =>
    ⟨x ^ (1 / 4 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num, fun h => by positivity⟩
  obtain ⟨α, hα, rfl, hα'⟩ := key a ha.le
  obtain ⟨β, hβ, rfl, hβ'⟩ := key b hb.le
  obtain ⟨d, hd, rfl, -⟩ := key c hc
  replace hα' := hα' ha
  replace hβ' := hβ' hb
  have e1 : (d ^ 4) ^ (3 / 4 : ℝ) = d ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hd]; norm_num
  have e2 : (α ^ 4) ^ (-(7 / 4) : ℝ) = (α ^ 7)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hα]
    norm_num
  have hαβ : α ≤ β := (pow_le_pow_iff_left₀ hα hβ (by norm_num)).mp hab
  have hdβ : d ≤ 2 * β := by
    refine (pow_le_pow_iff_left₀ hd (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    nlinarith [pow_pos hβ' 4]
  have hb0 : 0 ≤ (β ^ 4) ^ (-(7 / 4) : ℝ) := by positivity
  rw [e1, e2]
  have h1 : d ^ 4 / (α ^ 4 * β ^ 4) ≤ 2 * d ^ 3 * (α ^ 7)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : d * α ^ 3 ≤ 2 * β * β ^ 3 := by gcongr
    calc d ^ 4 * α ^ 7 = d ^ 3 * α ^ 4 * (d * α ^ 3) := by ring
      _ ≤ d ^ 3 * α ^ 4 * (2 * β * β ^ 3) := by gcongr
      _ = _ := by ring
  have h2 : 0 ≤ 2 * d ^ 3 * (β ^ 4) ^ (-(7 / 4) : ℝ) := by positivity
  linarith [mul_add (2 * d ^ 3) (α ^ 7)⁻¹ ((β ^ 4) ^ (-(7 / 4) : ℝ))]

/-- The Cauchy transform on the unit disk, `(1/π) ∫_{D₁} f(ζ) / (z - ζ) dA(ζ)`. -/
def cauchy (f : ℂ → V) : ℂ → V := op (fun _ _ => 1) f

lemma goodKernel_one : GoodKernel fun _ _ => 1 where
  cont := continuousOn_const
  holo _ _ _ _ := contDiffAt_const
  diag _ _ := rfl

lemma integrable_cauchy {g : ℂ → V} (hg : ContinuousOn g (closedBall 0 1)) {M : ℝ}
    (hM : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    IntegrableOn (fun w => ((1 : ℂ) / (z - w)) • g w) (ball 0 1) := by
  refine Integrable.mono' ((integrable_inv_norm M).comp_sub_left z).integrableOn
    (aesm_integrand goodKernel_one hg hz) ?_
  refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun w hw => ?_)
  have h1 : z - w ∈ closedBall (0 : ℂ) 2 := by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [mem_ball_zero_iff] at hw
    linarith [norm_sub_le z w]
  rw [indicator_of_mem h1, norm_smul, norm_div, norm_one, one_div, div_eq_inv_mul]
  gcongr
  exact hM w hw

/-- The first estimate in (A.2). -/
theorem cauchy_holder {g : ℂ → V} (hg : ContinuousOn g (closedBall 0 1)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ M) {z z' : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hz' : z' ∈ closedBall (0 : ℂ) 1) :
    ‖cauchy g z - cauchy g z'‖ ≤ 4 * kap / π * M * ‖z - z'‖ ^ (3 / 4 : ℝ) := by
  set k : ℂ → ℝ := (ball (0 : ℂ) 2).indicator fun ζ => ‖ζ‖ ^ (-(7 / 4) : ℝ) with hk
  have hk0 : ∀ ζ, 0 ≤ k ζ := fun ζ => indicator_nonneg (fun _ _ => by positivity) _
  have hki : ∀ z, Integrable fun w => k (z - w) := fun z => integrable_kernel.comp_sub_left z
  have hkv : ∀ z, ∫ w, k (z - w) = kap := fun z => integral_sub_left_eq_self k volume z
  set c := 2 * ‖z - z'‖ ^ (3 / 4 : ℝ) * M with hc
  have hc0 : 0 ≤ c := by positivity
  have hmem : ∀ {z w : ℂ}, z ∈ closedBall (0 : ℂ) 1 → w ∈ ball (0 : ℂ) 1 → z - w ∈ ball (0 : ℂ) 2 := by
    intro z w hz hw
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff] at hw ⊢
    linarith [norm_sub_le z w]
  have h1 : ‖(∫ w in ball (0 : ℂ) 1, ((1 : ℂ) / (z - w)) • g w) -
      ∫ w in ball (0 : ℂ) 1, ((1 : ℂ) / (z' - w)) • g w‖ ≤
      ∫ w in ball (0 : ℂ) 1, c * (k (z - w) + k (z' - w)) := by
    rw [← integral_sub (integrable_cauchy hg hM hz) (integrable_cauchy hg hM hz')]
    refine norm_integral_le_of_norm_le (((hki z).add (hki z')).const_mul c).integrableOn ?_
    have hne : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) 1)), w ≠ z ∧ w ≠ z' := by
      refine ae_restrict_of_ae ?_
      filter_upwards [(measure_singleton z : volume {z} = 0) |> measure_eq_zero_iff_ae_notMem.mp,
        (measure_singleton z' : volume {z'} = 0) |> measure_eq_zero_iff_ae_notMem.mp] with w h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [hne, ae_restrict_mem measurableSet_ball] with w hw hwb
    have ha : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.1.symm)
    have hb : 0 < ‖z' - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2.symm)
    have hδ : ‖z - z'‖ ≤ ‖z - w‖ + ‖z' - w‖ := by
      calc ‖z - z'‖ = ‖(z - w) - (z' - w)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have hker := kernel_ineq ha hb (norm_nonneg _) hδ
    have e : (1 : ℂ) / (z - w) - 1 / (z' - w) = (z' - z) / ((z - w) * (z' - w)) := by
      have h1 := norm_pos_iff.mp ha
      have h2 := norm_pos_iff.mp hb
      field_simp
      ring
    rw [← sub_smul, e, norm_smul, norm_div, norm_mul, norm_sub_rev z' z]
    simp only [hk, indicator_of_mem (hmem hz hwb), indicator_of_mem (hmem hz' hwb)]
    calc ‖z - z'‖ / (‖z - w‖ * ‖z' - w‖) * ‖g w‖
        ≤ (2 * ‖z - z'‖ ^ (3 / 4 : ℝ) * (‖z - w‖ ^ (-(7 / 4) : ℝ) +
            ‖z' - w‖ ^ (-(7 / 4) : ℝ))) * M := by gcongr; exact hM w hwb
      _ = _ := by rw [hc]; ring
  have hsum : Integrable fun w => c * (k (z - w) + k (z' - w)) :=
    ((hki z).add (hki z')).const_mul c
  have h2 : ∫ w in ball (0 : ℂ) 1, c * (k (z - w) + k (z' - w)) ≤ c * (kap + kap) := by
    refine (setIntegral_le_integral hsum (Eventually.of_forall fun w => ?_)).trans_eq ?_
    · exact mul_nonneg hc0 (add_nonneg (hk0 _) (hk0 _))
    · rw [integral_const_mul, integral_add (hki z) (hki z'), hkv, hkv]
  simp only [cauchy, op]
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc 1 / π * _ ≤ 1 / π * (c * (kap + kap)) := by gcongr; exact h1.trans h2
    _ = _ := by rw [hc]; ring

/-! ## Test functions -/

lemma integrable_smul_test {φ : ℂ → ℂ} {f : ℂ → V} {r : ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 r) (hf : ContinuousOn f (ball 0 r)) :
    Continuous (fun z => φ z • f z) ∧ HasCompactSupport (fun z => φ z • f z) ∧
      Integrable fun z => φ z • f z := by
  have h1 : tsupport (fun z => φ z • f z) ⊆ tsupport φ := tsupport_smul_subset_left φ f
  have h2 : Continuous fun z => φ z • f z := by
    refine (hφ.continuousOn.smul hf).continuous_of_tsupport_subset isOpen_ball (h1.trans hs)
  exact ⟨h2, hc.smul_right, h2.integrable_of_hasCompactSupport hc.smul_right⟩

lemma setIntegral_test {φ : ℂ → ℂ} {r : ℝ} (hs : tsupport φ ⊆ ball 0 r) (f : ℂ → V) :
    ∫ z in ball (0 : ℂ) r, φ z • f z = ∫ z, φ z • f z := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h), zero_smul]

lemma tsupport_dbar_subset (φ : ℂ → ℂ) : tsupport (dbar φ) ⊆ tsupport φ := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport φ)
  by_contra h
  exact hz (dbar_eq_zero_of_notMem h)

lemma contDiff_dbar {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dbar φ) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  unfold dbar
  exact contDiff_const.mul ((h.clm_apply contDiff_const).add
    (contDiff_const.mul (h.clm_apply contDiff_const)))

lemma hasCompactSupport_dbar {φ : ℂ → ℂ} (hc : HasCompactSupport φ) :
    HasCompactSupport (dbar φ) :=
  hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_dbar_subset φ)

/-- Integrals over the whole plane in the definition of `∂u/∂z̄ = f`. -/
lemma dbarOn_iff {r : ℝ} {u f : ℂ → V} : DbarOn r u f ↔
    ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
      -∫ z, dbar φ z • u z = ∫ z, φ z • f z := by
  refine forall_congr' fun φ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hs => ?_
  rw [setIntegral_test hs, setIntegral_test ((tsupport_dbar_subset φ).trans hs)]

/-! ## The representation formula -/

lemma locallyIntegrable_inv : LocallyIntegrable (fun w : ℂ => ((1 / π : ℝ) : ℂ) * w⁻¹) := by
  rw [locallyIntegrable_iff]
  intro K hK
  refine Integrable.const_mul (f := fun w : ℂ => w⁻¹) ?_ _
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine IntegrableOn.mono_set (t := closedBall 0 R) ?_ hR
  have h : IntegrableOn ((Iic R).indicator fun _ => (1 : ℝ)) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, ← IntegrableOn, Iic_inter_Ioi]
    exact integrableOn_const (by simp)
  refine Integrable.mono' (integrable_radial h).integrableOn
    (by fun_prop : Measurable fun w : ℂ => w⁻¹).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall fun w hw => ?_)
  have h1 : ‖w‖ ∈ Iic R := by simpa using hw
  rw [indicator_of_mem h1, norm_inv, one_div]

/-- A smooth solution `ψ` of `∂ψ/∂z̄ = φ` for `φ ∈ C_c^∞(ℂ)`. -/
lemma exists_primitive {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (fun z => ∫ w, (((1 / π : ℝ) : ℂ) * (z - w)⁻¹) * φ w) ∧
      ∀ z, dbar (fun z => ∫ w, (((1 / π : ℝ) : ℂ) * (z - w)⁻¹) * φ w) z = φ z := by
  set K : ℂ → ℂ := fun w => ((1 / π : ℝ) : ℂ) * w⁻¹ with hK
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hconv : (fun z => ∫ w, (((1 / π : ℝ) : ℂ) * (z - w)⁻¹) * φ w) =
      (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) := by
    funext z
    rw [convolution_def, ← integral_sub_left_eq_self (fun w => K (z - w) * φ w) volume z]
    simp [hK]
  rw [hconv]
  refine ⟨hc.contDiff_convolution_right _ locallyIntegrable_inv hφ, fun z => ?_⟩
  have hd := (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_inv hφ1 z).fderiv
  have hint : Integrable fun t => ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ) (K t)
      (fderiv ℝ φ (z - t)) :=
    (hc.fderiv ℝ).convolutionExists_right ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ)
      locallyIntegrable_inv (hφ1.continuous_fderiv one_ne_zero) z
  have happ : ∀ v : ℂ, fderiv ℝ (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) z v =
      ∫ t, K t * fderiv ℝ φ (z - t) v := by
    intro v
    rw [hd, convolution_def, ContinuousLinearMap.integral_apply hint]
    rfl
  have hint' : ∀ v : ℂ, Integrable fun t => K t * fderiv ℝ φ (z - t) v := fun v =>
    ((ContinuousLinearMap.apply ℝ ℂ v).integrable_comp hint)
  have hcp := cauchy_pompeiu hφ1 hc z
  have e1 : dbar (K ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) z =
      ∫ t, K t * dbar φ (z - t) := by
    simp only [dbar, happ]
    rw [← integral_const_mul, ← integral_add (hint' 1) ((hint' I).const_mul I),
      ← integral_const_mul]
    congr 1
    funext t
    ring
  rw [e1, ← integral_sub_left_eq_self (fun t => K t * dbar φ (z - t)) volume z]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e2 : ∀ s, K (z - s) * dbar φ (z - (z - s)) =
      (-((1 / π : ℝ) : ℂ)) * (dbar φ s / (s - z)) := by
    intro s
    rw [sub_sub_cancel, ← neg_sub s z]
    simp only [hK, inv_neg, div_eq_mul_inv]
    ring
  simp only [e2]
  rw [integral_const_mul, hcp]
  push_cast
  field_simp

/-- If `∂U/∂z̄ = g` on the whole plane, with `U` and `g` continuous and supported in the unit disk,
then `U` is the Cauchy transform of `g`. This is (A.3). -/
theorem representation [CompleteSpace V] {U g : ℂ → V} (hU : Continuous U) (hg : Continuous g)
    (hg0 : ∀ z ∉ ball (0 : ℂ) 1, g z = 0)
    (h : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → -∫ z, dbar ψ z • U z = ∫ z, ψ z • g z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : U z = cauchy g z := by
  have hcg : ContinuousOn (cauchy g) (closedBall 0 1) :=
    op_continuousOn goodKernel_one hg.continuousOn
  have hcont : ContinuousOn (fun z => U z - cauchy g z) (ball 0 1) :=
    hU.continuousOn.sub (hcg.mono ball_subset_closedBall)
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball (0 : ℂ) 1 → U z - cauchy g z = 0 := by
    refine isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn measurableSet_ball) fun η hη hηc hηs => ?_
    set φ : ℂ → ℂ := fun z => (η z : ℂ) with hφdef
    have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hη
    have hsupp : tsupport φ ⊆ tsupport η := by
      refine closure_mono fun z hz => ?_
      rw [Function.mem_support] at hz ⊢
      exact fun h0 => hz (by simp [hφdef, h0])
    have hφc : HasCompactSupport φ := hηc.of_isClosed_subset (isClosed_tsupport _) hsupp
    have hφs : tsupport φ ⊆ ball 0 1 := hsupp.trans hηs
    obtain ⟨hψ, hψd⟩ := exists_primitive hφ hφc
    set ψ : ℂ → ℂ := fun z => ∫ w, (((1 / π : ℝ) : ℂ) * (z - w)⁻¹) * φ w with hψdef
    have h1 := h ψ hψ
    simp only [hψd] at h1
    have hG := integrable_pair goodKernel_one hg.continuousOn hφ.continuous
    have e1 : ∫ z, ψ z • g z = -∫ w, φ w • cauchy g w := by
      have s1 : ∫ z, ψ z • g z = ∫ z in ball (0 : ℂ) 1, ψ z • g z := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
        rw [hg0 z hz, smul_zero]
      have s2 : ∀ z, ψ z • g z = -(((1 / π : ℝ) : ℂ) •
          ∫ w in ball (0 : ℂ) 1, (φ w * ((1 : ℂ) / (w - z))) • g z) := by
        intro z
        rw [integral_smul_const, ← smul_assoc, ← neg_smul]
        congr 1
        rw [smul_eq_mul, ← integral_const_mul, ← integral_neg,
          setIntegral_eq_integral_of_forall_compl_eq_zero]
        · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          simp only
          rw [← neg_sub w z, inv_neg]
          ring
        · intro w hw
          rw [image_eq_zero_of_notMem_tsupport fun h => hw (hφs h)]
          simp
      have s3 : ∀ w, φ w • cauchy g w = ((1 / π : ℝ) : ℂ) •
          ∫ z in ball (0 : ℂ) 1, (φ w * ((1 : ℂ) / (w - z))) • g z := by
        intro w
        simp only [cauchy, op, mul_smul]
        rw [integral_smul, smul_comm]
      have s4 : ∫ w, φ w • cauchy g w = ∫ w in ball (0 : ℂ) 1, φ w • cauchy g w :=
        (setIntegral_test hφs _).symm
      rw [s1, s4]
      simp only [s2, s3]
      rw [integral_neg, integral_smul, integral_smul, integral_integral_swap hG]
    rw [e1] at h1
    have h2 : ∫ z, φ z • U z = ∫ z, φ z • cauchy g z := neg_injective h1
    have i1 := (integrable_smul_test hφ.continuous hφc hφs hU.continuousOn).2.2
    have i2 := (integrable_smul_test hφ.continuous hφc hφs
      (hcg.mono ball_subset_closedBall)).2.2
    have e3 : ∀ z, η z • (U z - cauchy g z) = φ z • U z - φ z • cauchy g z := by
      intro z
      rw [smul_sub, hφdef]
      simp only [Complex.coe_smul]
    simp only [e3]
    rw [integral_sub i1 i2, h2, sub_self]
  have h0 : EqOn (fun z => U z - cauchy g z) (fun _ => 0) (ball 0 1) := by
    refine Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_ball).mpr hae)
      isOpen_ball hcont continuousOn_const
  exact sub_eq_zero.mp (h0 hz)

/-! ## Lemma 8(a) -/

lemma dbar_mul {ψ χ : ℂ → ℂ} {z : ℂ} (hψ : DifferentiableAt ℝ ψ z)
    (hχ : DifferentiableAt ℝ χ z) :
    dbar (fun z => ψ z * χ z) z = ψ z * dbar χ z + χ z * dbar ψ z := by
  have h := (hψ.hasFDerivAt.mul hχ.hasFDerivAt).fderiv
  have ha : ∀ v : ℂ, fderiv ℝ (fun z => ψ z * χ z) z v =
      ψ z * fderiv ℝ χ z v + χ z * fderiv ℝ ψ z v := by
    intro v
    have h' : fderiv ℝ (fun z => ψ z * χ z) z = ψ z • fderiv ℝ χ z + χ z • fderiv ℝ ψ z := h
    rw [h']; rfl
  simp only [dbar, ha]
  ring

/-- **Lemma 8(a)**, for maps into any complex Banach space. -/
theorem holder_estimate [CompleteSpace V] {R r : ℝ} (hR : 0 < R) (hRr : R < r) (hr : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v f : ℂ → V, ContinuousOn v (ball 0 r) → ContinuousOn f (ball 0 r) →
      DbarOn r v f → ∀ A B : ℝ, (∀ z ∈ ball (0 : ℂ) r, ‖v z‖ ≤ A) →
      (∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) →
      ∀ z ∈ closedBall (0 : ℂ) R, ∀ z' ∈ closedBall (0 : ℂ) R,
        ‖v z - v z'‖ ≤ C * (A + B) * ‖z - z'‖ ^ (3 / 4 : ℝ) := by
  -- a smooth cutoff
  let b : ContDiffBump (0 : ℂ) := ⟨R, (R + r) / 2, hR, by linarith⟩
  set χ : ℂ → ℂ := fun z => (b z : ℂ) with hχdef
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hsupp : tsupport χ ⊆ tsupport b := by
    refine closure_mono fun z hz => ?_
    rw [Function.mem_support] at hz ⊢
    exact fun h0 => hz (by simp [hχdef, h0])
  have hχc : HasCompactSupport χ := b.hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport _) hsupp
  have hχs : tsupport χ ⊆ ball 0 r := by
    refine hsupp.trans ?_
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by change (R + r) / 2 < r; linarith)
  have hχ1 : ∀ z ∈ closedBall (0 : ℂ) R, χ z = 1 := by
    intro z hz
    simp only [hχdef, b.one_of_mem_closedBall hz, Complex.ofReal_one]
  have hχle : ∀ z, ‖χ z‖ ≤ 1 := by
    intro z
    simp only [hχdef, Complex.norm_real, Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  have hdc : Continuous (dbar χ) := (contDiff_dbar hχ).continuous
  obtain ⟨D, hD⟩ := hdc.bounded_above_of_compact_support (hasCompactSupport_dbar hχc)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hds : tsupport (dbar χ) ⊆ ball 0 r := (tsupport_dbar_subset χ).trans hχs
  refine ⟨4 * kap / π * (1 + D) + 1, by have := kap_nonneg; positivity, ?_⟩
  intro v f hv hf heq A B hA hB z hz z' hz'
  have h0r : (0 : ℂ) ∈ ball (0 : ℂ) r := by simpa using hR.trans hRr
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 h0r)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0r)
  -- the localized functions
  set U : ℂ → V := fun z => χ z • v z with hU
  set g : ℂ → V := fun z => χ z • f z + dbar χ z • v z with hg
  have iU := integrable_smul_test hχ.continuous hχc hχs hv
  have i1 := integrable_smul_test hχ.continuous hχc hχs hf
  have i2 := integrable_smul_test hdc (hasCompactSupport_dbar hχc) hds hv
  have hgc : Continuous g := i1.1.add i2.1
  have hr1 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr.le
  have hg0 : ∀ z ∉ ball (0 : ℂ) 1, g z = 0 := by
    intro z hz
    have h1 : z ∉ tsupport χ := fun h => hz (hr1 (hχs h))
    simp only [hg, image_eq_zero_of_notMem_tsupport h1, dbar_eq_zero_of_notMem h1, zero_smul,
      add_zero]
  have hweak : ∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → -∫ z, dbar ψ z • U z = ∫ z, ψ z • g z := by
    intro ψ hψ
    have hs : tsupport (fun z => ψ z * χ z) ⊆ tsupport χ := tsupport_mul_subset_right
    have h1 := dbarOn_iff.mp heq (fun z => ψ z * χ z) (hψ.mul hχ) (hχc.mul_left) (hs.trans hχs)
    have e1 : ∀ z, dbar (fun z => ψ z * χ z) z • v z =
        ψ z • (dbar χ z • v z) + dbar ψ z • U z := by
      intro z
      rw [dbar_mul (hψ.differentiable (by simp) z) (hχ.differentiable (by simp) z), add_smul,
        mul_smul, hU, smul_smul (dbar ψ z), mul_comm (dbar ψ z)]
    have e2 : ∀ z, ψ z • g z = (ψ z * χ z) • f z + ψ z • (dbar χ z • v z) := by
      intro z
      rw [hg, smul_add, smul_smul]
    have j1 : Integrable fun z => ψ z • (dbar χ z • v z) :=
      (hψ.continuous.smul i2.1).integrable_of_hasCompactSupport i2.2.1.smul_left
    have j2 : Integrable fun z => dbar ψ z • U z :=
      ((contDiff_dbar hψ).continuous.smul iU.1).integrable_of_hasCompactSupport iU.2.1.smul_left
    have j3 : Integrable fun z => (ψ z * χ z) • f z :=
      (integrable_smul_test (hψ.mul hχ).continuous hχc.mul_left (hs.trans hχs) hf).2.2
    simp only [e1] at h1
    simp only [e2]
    rw [integral_add j1 j2] at h1
    rw [integral_add j3 j1, ← h1]
    abel
  have hrep : ∀ z ∈ closedBall (0 : ℂ) R, v z = cauchy g z := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (hRr.trans hr) hz
    rw [← representation iU.1 hgc hg0 hweak hz1, hχ1 z hz, one_smul]
  have hgM : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ B + D * A := by
    intro w _
    by_cases hw : w ∈ ball (0 : ℂ) r
    · calc ‖g w‖ ≤ ‖χ w‖ * ‖f w‖ + ‖dbar χ w‖ * ‖v w‖ := by
            rw [← norm_smul, ← norm_smul]; exact norm_add_le _ _
        _ ≤ 1 * B + D * A := by
            gcongr
            exacts [hχle w, hB w hw, hD w, hA w hw]
        _ = _ := by ring
    · have h1 : w ∉ tsupport χ := fun h => hw (hχs h)
      simp only [hg, image_eq_zero_of_notMem_tsupport h1, dbar_eq_zero_of_notMem h1, zero_smul,
        add_zero, norm_zero]
      positivity
  have hsub : closedBall (0 : ℂ) R ⊆ closedBall 0 1 := closedBall_subset_closedBall (by linarith)
  have key := cauchy_holder hgc.continuousOn (by positivity) hgM (hsub hz) (hsub hz')
  rw [hrep z hz, hrep z' hz']
  refine key.trans ?_
  have hk := kap_nonneg
  have hk' : 0 ≤ 4 * kap / π := by positivity
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc 4 * kap / π * (B + D * A) ≤ 4 * kap / π * ((1 + D) * (A + B)) := by
        gcongr
        nlinarith [mul_nonneg hD0 hB0]
    _ ≤ (4 * kap / π * (1 + D) + 1) * (A + B) := by nlinarith

/-! ## Local Hölder classes and linearity -/

/-- `f` is Hölder continuous with exponent `3/4` on every closed disk `D̄_R`, `R < 1`. -/
def LocHol {W : Type*} [NormedAddCommGroup W] (f : ℂ → W) : Prop :=
  ∀ R : ℝ, 0 < R → R < 1 → ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall (0 : ℂ) R,
    ∀ z' ∈ closedBall (0 : ℂ) R, ‖f z - f z'‖ ≤ C * ‖z - z'‖ ^ (3 / 4 : ℝ)

lemma DbarOn.mono {r r' : ℝ} {u f : ℂ → V} (h : DbarOn r u f) (hr : r' ≤ r) : DbarOn r' u f :=
  dbarOn_iff.mpr fun φ h1 h2 h3 => dbarOn_iff.mp h φ h1 h2 (h3.trans (ball_subset_ball hr))

lemma DbarOn.sub {r : ℝ} {u₁ f₁ u₂ f₂ : ℂ → V} (h₁ : DbarOn r u₁ f₁) (h₂ : DbarOn r u₂ f₂)
    (c₁ : ContinuousOn u₁ (ball 0 r)) (c₂ : ContinuousOn u₂ (ball 0 r))
    (d₁ : ContinuousOn f₁ (ball 0 r)) (d₂ : ContinuousOn f₂ (ball 0 r)) :
    DbarOn r (fun z => u₁ z - u₂ z) (fun z => f₁ z - f₂ z) := by
  refine dbarOn_iff.mpr fun φ hφ hc hs => ?_
  have e₁ := dbarOn_iff.mp h₁ φ hφ hc hs
  have e₂ := dbarOn_iff.mp h₂ φ hφ hc hs
  have hD := (contDiff_dbar hφ).continuous
  have hDc := hasCompactSupport_dbar hc
  have hDs := (tsupport_dbar_subset φ).trans hs
  simp only [smul_sub]
  rw [integral_sub (integrable_smul_test hD hDc hDs c₁).2.2 (integrable_smul_test hD hDc hDs c₂).2.2,
    integral_sub (integrable_smul_test hφ.continuous hc hs d₁).2.2
      (integrable_smul_test hφ.continuous hc hs d₂).2.2, ← e₁, ← e₂]
  abel

lemma DbarOn.add {r : ℝ} {u₁ f₁ u₂ f₂ : ℂ → V} (h₁ : DbarOn r u₁ f₁) (h₂ : DbarOn r u₂ f₂)
    (c₁ : ContinuousOn u₁ (ball 0 r)) (c₂ : ContinuousOn u₂ (ball 0 r))
    (d₁ : ContinuousOn f₁ (ball 0 r)) (d₂ : ContinuousOn f₂ (ball 0 r)) :
    DbarOn r (fun z => u₁ z + u₂ z) (fun z => f₁ z + f₂ z) := by
  refine dbarOn_iff.mpr fun φ hφ hc hs => ?_
  have e₁ := dbarOn_iff.mp h₁ φ hφ hc hs
  have e₂ := dbarOn_iff.mp h₂ φ hφ hc hs
  have hD := (contDiff_dbar hφ).continuous
  have hDc := hasCompactSupport_dbar hc
  have hDs := (tsupport_dbar_subset φ).trans hs
  simp only [smul_add]
  rw [integral_add (integrable_smul_test hD hDc hDs c₁).2.2 (integrable_smul_test hD hDc hDs c₂).2.2,
    integral_add (integrable_smul_test hφ.continuous hc hs d₁).2.2
      (integrable_smul_test hφ.continuous hc hs d₂).2.2, ← e₁, ← e₂]
  abel

lemma DbarOn.translate {r r' : ℝ} {u f : ℂ → V} (h : DbarOn r u f) {a : ℂ} (ha : r' + ‖a‖ ≤ r) :
    DbarOn r' (fun z => u (z + a)) (fun z => f (z + a)) := by
  refine dbarOn_iff.mpr fun φ hφ hc hs => ?_
  have hd : ∀ z, dbar (fun z => φ (z + -a)) z = dbar φ (z + -a) := by
    intro z; simp only [dbar, fderiv_comp_add_right]
  have h1 := dbarOn_iff.mp h (fun z => φ (z + -a)) (hφ.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight (-a))) ?_
  · simp only [hd] at h1
    rw [← integral_add_right_eq_self (fun z => dbar φ (z + -a) • u z) a,
      ← integral_add_right_eq_self (fun z => φ (z + -a) • f z) a] at h1
    simpa only [add_neg_cancel_right] using h1
  · intro z hz
    have hz' : z + -a ∈ tsupport φ := by
      have := tsupport_comp_subset_preimage φ (f := fun z : ℂ => z + -a) (by fun_prop) hz
      exact this
    have h2 := hs hz'
    rw [mem_ball_zero_iff] at h2 ⊢
    calc ‖z‖ = ‖(z + -a) + a‖ := by congr 1; ring
      _ ≤ ‖z + -a‖ + ‖a‖ := norm_add_le _ _
      _ < r := by linarith

lemma exists_bound_ball {W : Type*} [NormedAddCommGroup W] {v : ℂ → W}
    (hv : ContinuousOn v (ball 0 1)) {r : ℝ} (hr : r < 1) :
    ∃ A, 0 ≤ A ∧ ∀ z ∈ closedBall (0 : ℂ) r, ‖v z‖ ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hv.mono (closedBall_subset_ball hr))
  exact ⟨max A 0, le_max_right _ _, fun z hz => (hA z hz).trans (le_max_left _ _)⟩

/-- Continuous solutions of `∂v/∂z̄ = f` are locally Hölder. -/
theorem DbarOn.locHol [CompleteSpace V] {v f : ℂ → V} (h : DbarOn 1 v f)
    (hv : ContinuousOn v (ball 0 1)) (hf : ContinuousOn f (ball 0 1)) : LocHol v := by
  intro R hR hR1
  have hr : R < (1 + R) / 2 := by linarith
  have hr1 : (1 + R) / 2 < 1 := by linarith
  obtain ⟨C, hC, H⟩ := holder_estimate (V := V) hR hr hr1
  obtain ⟨A, hA0, hA⟩ := exists_bound_ball hv hr1
  obtain ⟨B, hB0, hB⟩ := exists_bound_ball hf hr1
  exact ⟨C * (A + B), by positivity, H v f (hv.mono (ball_subset_ball hr1.le))
    (hf.mono (ball_subset_ball hr1.le)) (h.mono hr1.le) A B
    (fun z hz => hA z (ball_subset_closedBall hz)) (fun z hz => hB z (ball_subset_closedBall hz))⟩

/-- Second differences of a solution with Hölder right-hand side, (A.4). -/
lemma second_difference [CompleteSpace V] {v f : ℂ → V} (h : DbarOn 1 v f)
    (hv : ContinuousOn v (ball 0 1)) (hf : ContinuousOn f (ball 0 1)) (hfH : LocHol f) {R d : ℝ}
    (hR : 0 < R) (hd : 0 < d) (hRd : R + 3 * d < 1) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ closedBall (0 : ℂ) R, ∀ a : ℂ, ‖a‖ ≤ d →
      ‖(v (z + a + a) - v (z + a)) - (v (z + a) - v z)‖ ≤
        C * (‖a‖ ^ (3 / 4 : ℝ) * ‖a‖ ^ (3 / 4 : ℝ)) := by
  obtain ⟨C₀, hC₀, H⟩ := holder_estimate (V := V) (R := R + d) (r := R + 2 * d) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨C₁, hC₁, H₁⟩ := h.locHol hv hf (R + 3 * d) (by linarith) hRd
  obtain ⟨C₂, hC₂, H₂⟩ := hfH (R + 3 * d) (by linarith) hRd
  refine ⟨C₀ * (C₁ + C₂), by positivity, fun z hz a ha => ?_⟩
  have hsub : ball (0 : ℂ) (R + 2 * d) ⊆ ball 0 1 := ball_subset_ball (by linarith)
  have hmaps : MapsTo (fun z : ℂ => z + a) (ball 0 (R + 2 * d)) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [norm_add_le z a]
  have hv' : ContinuousOn (fun z => v (z + a)) (ball 0 (R + 2 * d)) :=
    hv.comp (by fun_prop) hmaps
  have hf' : ContinuousOn (fun z => f (z + a)) (ball 0 (R + 2 * d)) :=
    hf.comp (by fun_prop) hmaps
  have hmem : ∀ z ∈ ball (0 : ℂ) (R + 2 * d), z + a ∈ closedBall (0 : ℂ) (R + 3 * d) ∧
      z ∈ closedBall (0 : ℂ) (R + 3 * d) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    exact ⟨by linarith [norm_add_le z a], by linarith⟩
  have key := H (fun z => v (z + a) - v z) (fun z => f (z + a) - f z)
    (hv'.sub (hv.mono hsub)) (hf'.sub (hf.mono hsub))
    ((h.translate (by linarith)).sub (h.mono (by linarith)) hv' (hv.mono hsub) hf' (hf.mono hsub))
    (C₁ * ‖a‖ ^ (3 / 4 : ℝ)) (C₂ * ‖a‖ ^ (3 / 4 : ℝ))
    (fun z hz => by simpa using H₁ _ (hmem z hz).1 _ (hmem z hz).2)
    (fun z hz => by simpa using H₂ _ (hmem z hz).1 _ (hmem z hz).2)
    (z + a) (by
      rw [mem_closedBall_zero_iff] at hz ⊢
      linarith [norm_add_le z a]) z (closedBall_subset_closedBall (by linarith) hz)
  refine key.trans_eq ?_
  rw [add_sub_cancel_left]
  ring

/-! ## From second differences to `C¹` -/

/-- A continuous map whose second differences are `O(|a|^{3/2})`, uniformly on an open set, has a
continuous derivative there in every direction `e`. -/
lemma exists_directional [CompleteSpace V] {w : ℂ → V} (hw : Continuous w) {Ω : Set ℂ}
    (hΩ : IsOpen Ω) {C d : ℝ} (hC : 0 ≤ C) (hd : 0 < d)
    (H : ∀ z ∈ Ω, ∀ a : ℂ, ‖a‖ ≤ d → ‖(w (z + a + a) - w (z + a)) - (w (z + a) - w z)‖ ≤
      C * (‖a‖ ^ (3 / 4 : ℝ) * ‖a‖ ^ (3 / 4 : ℝ))) {e : ℂ} (he : ‖e‖ = 1) :
    ∃ g : ℂ → V, ContinuousOn g Ω ∧ ∀ (z₀ : ℂ) (s : ℝ), z₀ + s * e ∈ Ω →
      HasDerivAt (fun s : ℝ => w (z₀ + s * e)) (g (z₀ + s * e)) s := by
  set q : ℝ := √(1 / 2) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by norm_num)
  have hq2 : q ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hq1 : q < 1 := by nlinarith
  set h : ℕ → ℝ := fun n => d * (q ^ n) ^ 2 with hh
  have hh0 : ∀ n, 0 < h n := fun n => by positivity
  have hhd : ∀ n, h n ≤ d := fun n => by
    have : (q ^ n) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hq0.le hq1.le)
    calc h n ≤ d * 1 := by simp only [hh]; gcongr
      _ = d := mul_one d
  have hhs : ∀ n, h n = h (n + 1) + h (n + 1) := fun n => by
    have e : (q ^ (n + 1)) ^ 2 = (q ^ n) ^ 2 * (1 / 2) := by rw [pow_succ q n, mul_pow, hq2]
    simp only [hh, e]
    ring
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => q ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    simpa using (h1.pow 2).const_mul d
  set g : ℕ → ℂ → V := fun n z => (h n)⁻¹ • (w (z + (h n : ℝ) * e) - w z) with hg
  -- the dyadic difference quotients form a geometric sequence
  have hstep : ∀ z ∈ Ω, ∀ n, dist (g n z) (g (n + 1) z) ≤ C * √d * q ^ n := by
    intro z hz n
    set k := h (n + 1) with hk
    have hk0 : 0 < k := hh0 _
    have ha : ‖(k : ℂ) * e‖ = k := by
      rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    have h1 := H z hz (k * e) (by rw [ha]; exact hhd _)
    rw [ha, ← Real.rpow_add hk0] at h1
    have hsqrt : √k = √d * q ^ (n + 1) := by
      rw [hk, hh]
      simp only
      rw [Real.sqrt_mul hd.le, Real.sqrt_sq (by positivity)]
    have hpow : k ^ (3 / 4 + 3 / 4 : ℝ) = k * √k := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk0.le (by norm_num)]
      norm_num
    have hdiff : g n z - g (n + 1) z = (2 * k)⁻¹ • ((w (z + k * e + k * e) - w (z + k * e)) -
        (w (z + k * e) - w z)) := by
      have e1 : z + ((h n : ℝ) : ℂ) * e = z + k * e + k * e := by rw [hhs n]; push_cast; ring
      have e2 : (h n)⁻¹ = (2 * k)⁻¹ := by rw [hhs n, two_mul]
      have e3 : k⁻¹ = 2 * (2 * k)⁻¹ := by field_simp
      simp only [hg]
      rw [← hk, e1, e2, e3]
      module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 * k)⁻¹ * _ ≤ (2 * k)⁻¹ * (C * (k * √k)) := by rw [hpow] at h1; gcongr
      _ = C * √d * q ^ n * (q / 2) := by rw [hsqrt, pow_succ]; field_simp
      _ ≤ C * √d * q ^ n * 1 := by gcongr; linarith
      _ = _ := mul_one _
  have hlim : ∀ z ∈ Ω, ∃ y, Tendsto (fun n => g n z) atTop (𝓝 y) := fun z hz =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q (C * √d) hq1 (hstep z hz))
  classical
  let G : ℂ → V := fun z => if hz : z ∈ Ω then (hlim z hz).choose else 0
  have hG : ∀ z ∈ Ω, Tendsto (fun n => g n z) atTop (𝓝 (G z)) := by
    intro z hz
    simp only [G, dite_eq_left hz]
    exact (hlim z hz).choose_spec
  have hunif : TendstoUniformlyOn g G atTop Ω := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun n => C * √d * q ^ n / (1 - q)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul
        (C * √d)).div_const (1 - q)
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto q (C * √d) hq1 (hstep z hz) (hG z hz) n).trans_lt hn
  have hgc : ∀ n, Continuous (g n) := fun n => by simp only [hg]; fun_prop
  refine ⟨G, hunif.continuousOn (Eventually.of_forall fun n => (hgc n).continuousOn).frequently,
    fun z₀ s₀ hs₀ => ?_⟩
  -- averages over short segments have derivative `g n`
  set φ : ℝ → V := fun s => w (z₀ + s * e) with hφ
  have hφc : Continuous φ := hw.comp (by fun_prop)
  set S : Set ℝ := {s | z₀ + s * e ∈ Ω} with hS
  have hSo : IsOpen S := hΩ.preimage (by fun_prop : Continuous fun s : ℝ => z₀ + s * e)
  have hii : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => hφc.intervalIntegrable a b
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (s := S) hSo
    (f := fun n s => (h n)⁻¹ • ∫ τ in s..(s + h n), φ τ)
    (f' := fun n s => g n (z₀ + s * e)) (g' := fun s => G (z₀ + s * e)) (g := φ)
    (hunif.comp fun s : ℝ => z₀ + s * e) (Eventually.of_forall fun n s _ => ?_) (fun s _ => ?_) hs₀
  · have h1 : ∀ x, HasDerivAt (fun x => ∫ τ in (0 : ℝ)..x, φ τ) (φ x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hii 0 x)
        (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt
    have h2 : (fun s => ∫ τ in s..(s + h n), φ τ) =
        fun s => (∫ τ in (0 : ℝ)..(s + h n), φ τ) - ∫ τ in (0 : ℝ)..s, φ τ := by
      funext s
      rw [intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _)]
    have h3 : HasDerivAt (fun s => ∫ τ in s..(s + h n), φ τ) (φ (s + h n) - φ s) s := by
      rw [h2]
      exact (HasDerivAt.comp_add_const s (h n) (h1 (s + h n))).sub (h1 s)
    have h4 := h3.const_smul (h n)⁻¹
    have h5 : g n (z₀ + s * e) = (h n)⁻¹ • (φ (s + h n) - φ s) := by
      simp only [hg, hφ]
      congr 3
      push_cast; ring_nf
    rw [h5]
    exact h4
  · have h1 : HasDerivAt (fun x => ∫ τ in s..x, φ τ) (φ s) s :=
      intervalIntegral.integral_hasDerivAt_right (hii s s)
        (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt
    have h2 : Tendsto h atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨hh_lim, Eventually.of_forall fun n => (hh0 n).ne'⟩
    have h3 := h1.tendsto_slope_zero.comp h2
    simpa [Function.comp_def] using h3

/-- Continuous partial derivatives in the directions `1` and `i` give `C¹`. -/
lemma contDiffOn_one_of_directional {w g₁ g₂ : ℂ → V} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (h₁ : ContinuousOn g₁ Ω) (h₂ : ContinuousOn g₂ Ω)
    (H₁ : ∀ (z₀ : ℂ) (s : ℝ), z₀ + s * 1 ∈ Ω →
      HasDerivAt (fun s : ℝ => w (z₀ + s * 1)) (g₁ (z₀ + s * 1)) s)
    (H₂ : ∀ (z₀ : ℂ) (s : ℝ), z₀ + s * I ∈ Ω →
      HasDerivAt (fun s : ℝ => w (z₀ + s * I)) (g₂ (z₀ + s * I)) s) :
    ContDiffOn ℝ 1 w Ω := by
  let D : ℂ → ℂ →L[ℝ] V := fun z => Complex.reCLM.smulRight (g₁ z) + Complex.imCLM.smulRight (g₂ z)
  have hD : ContinuousOn D Ω :=
    (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ V) Complex.reCLM).continuous.comp_continuousOn h₁).add
      (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ V) Complex.imCLM).continuous.comp_continuousOn h₂)
  have hder : ∀ z ∈ Ω, HasFDerivAt w (D z) z := by
    intro z hz
    let f : ℝ → ℝ → V := fun x y => w (x + y * I)
    let f₁ : ℝ → ℝ → ℝ →L[ℝ] V := fun x y => (1 : ℝ →L[ℝ] ℝ).smulRight (g₁ (x + y * I))
    let f₂ : ℝ → ℝ → ℝ →L[ℝ] V := fun x y => (1 : ℝ →L[ℝ] ℝ).smulRight (g₂ (x + y * I))
    have hc : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I := by fun_prop
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (z.re, z.im), (p.1 : ℂ) + p.2 * I ∈ Ω :=
      hc.continuousAt.eventually_mem (hΩ.mem_nhds (by simpa using hz))
    have hcc : ∀ {g : ℂ → V}, ContinuousOn g Ω →
        ContinuousAt (fun p : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight (g (p.1 + p.2 * I)))
          (z.re, z.im) := by
      intro g hg
      refine ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ V) 1).continuous.continuousAt.comp ?_
      refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) ?_ hc.continuousAt
      exact hg.continuousAt (hΩ.mem_nhds (by simpa using hz))
    have key := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (z.re, z.im)) (f := f) (f₁ := f₁)
      (f₂ := f₂) ?_ ?_ (hcc h₁) (hcc h₂)
    · have hk : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2)
          ((f₁ z.re z.im).coprod (f₂ z.re z.im)) (z.re, z.im) := key.hasFDerivAt
      have e1 : HasFDerivAt (fun z : ℂ => ((z.re, z.im) : ℝ × ℝ))
          (Complex.reCLM.prod Complex.imCLM) z :=
        Complex.reCLM.hasFDerivAt.prodMk Complex.imCLM.hasFDerivAt
      have e2 := HasFDerivAt.comp z hk e1
      have e3 : ((fun p : ℝ × ℝ => f p.1 p.2) ∘ fun z : ℂ => ((z.re, z.im) : ℝ × ℝ)) = w := by
        funext z
        simp [f]
      rw [e3] at e2
      refine e2.congr_fderiv ?_
      ext v
      simp [D, f₁, f₂]
    · filter_upwards [hev] with p hp
      have e : ∀ x : ℝ, (p.2 : ℂ) * I + x * 1 = x + p.2 * I := fun x => by ring
      have h := H₁ (p.2 * I) p.1 (by rw [e]; exact hp)
      simp only [e] at h
      exact h.hasFDerivAt
    · filter_upwards [hev] with p hp
      exact (H₂ p.1 p.2 hp).hasFDerivAt
  have h0 : ContDiffOn ℝ (0 + 1) w Ω := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun z hz => (hder z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hD.congr fun z hz => (hder z hz).fderiv
  simpa using h0

/-- **Step 1, gain of one derivative**: if `∂v/∂z̄ = f` with `f` locally Hölder, then `v` is `C¹`. -/
theorem DbarOn.contDiffOn_one [CompleteSpace V] {v f : ℂ → V} (h : DbarOn 1 v f)
    (hv : ContinuousOn v (ball 0 1)) (hf : ContinuousOn f (ball 0 1)) (hfH : LocHol f) :
    ContDiffOn ℝ 1 v (ball 0 1) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  rw [mem_ball_zero_iff] at hz
  -- work on `D_R` with `|z| < R < 1`
  set d := (1 - ‖z‖) / 8 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set R := ‖z‖ + d with hR
  have hR0 : 0 < R := by positivity
  have hRd : R + 3 * d < 1 := by rw [hR, hd]; linarith
  obtain ⟨C, hC, H⟩ := second_difference h hv hf hfH hR0 hd0 hRd
  -- extend `v` from `D̄_{R+2d}` to a globally continuous map
  let b : ContDiffBump (0 : ℂ) := ⟨R + 2 * d, R + 3 * d, by positivity, by linarith⟩
  set w : ℂ → V := fun z => (b z : ℂ) • v z with hw
  have hbs : tsupport b ⊆ ball 0 1 := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball hRd
  have hwc : Continuous w := by
    have hsub : tsupport w ⊆ tsupport b := by
      refine closure_mono fun z hz => ?_
      rw [Function.mem_support] at hz ⊢
      exact fun h0 => hz (by simp [hw, h0])
    refine ContinuousOn.continuous_of_tsupport_subset ?_ isOpen_ball (hsub.trans hbs)
    exact (Complex.continuous_ofReal.comp b.continuous).continuousOn.smul hv
  have hwv : ∀ z ∈ closedBall (0 : ℂ) (R + 2 * d), w z = v z := by
    intro z hz
    simp only [hw, b.one_of_mem_closedBall hz, Complex.ofReal_one, one_smul]
  have H' : ∀ z ∈ ball (0 : ℂ) R, ∀ a : ℂ, ‖a‖ ≤ d →
      ‖(w (z + a + a) - w (z + a)) - (w (z + a) - w z)‖ ≤
        C * (‖a‖ ^ (3 / 4 : ℝ) * ‖a‖ ^ (3 / 4 : ℝ)) := by
    intro z hz a ha
    have hz' := mem_ball_zero_iff.mp hz
    have n1 := norm_add_le z a
    have n2 := norm_add_le (z + a) a
    rw [hwv (z + a + a) (mem_closedBall_zero_iff.mpr (by linarith)),
      hwv (z + a) (mem_closedBall_zero_iff.mpr (by linarith)),
      hwv z (mem_closedBall_zero_iff.mpr (by linarith))]
    exact H z (ball_subset_closedBall hz) a ha
  obtain ⟨g₁, hg₁, G₁⟩ := exists_directional hwc isOpen_ball hC hd0 H' (e := 1) norm_one
  obtain ⟨g₂, hg₂, G₂⟩ := exists_directional hwc isOpen_ball hC hd0 H' (e := I) Complex.norm_I
  have key := contDiffOn_one_of_directional isOpen_ball hg₁ hg₂ G₁ G₂
  have hzR : ball (0 : ℂ) R ∈ 𝓝 z := isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff]; linarith)
  refine (key.contDiffAt hzR).congr_of_eventuallyEq ?_
  filter_upwards [hzR] with y hy
  exact (hwv y (ball_subset_closedBall (ball_subset_ball (by linarith) hy))).symm

end

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ## Differentiating the equation -/

lemma tsupport_fderiv_apply (φ : ℂ → ℂ) (e : ℂ) :
    tsupport (fun z => fderiv ℝ φ z e) ⊆ tsupport φ := by
  refine closure_minimal (fun z hz => ?_) (isClosed_tsupport φ)
  by_contra h
  exact hz (by simp [fderiv_eq_zero_of_notMem h])

lemma contDiff_fderiv_apply {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (e : ℂ) :
    ContDiff ℝ ∞ fun z => fderiv ℝ φ z e :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

/-- Second derivatives commute: `∂ₑ ∂̄φ = ∂̄ ∂ₑφ`. -/
lemma fderiv_dbar {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (e z : ℂ) :
    fderiv ℝ (dbar φ) z e = dbar (fun z => fderiv ℝ φ z e) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have h1 : ∀ a b : ℂ, fderiv ℝ (fun z => fderiv ℝ φ z a) z b = fderiv ℝ (fderiv ℝ φ) z b a := by
    intro a b
    have := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const a z)).fderiv
    rw [this]; simp
  have hsymm : ∀ a b : ℂ, fderiv ℝ (fderiv ℝ φ) z a b = fderiv ℝ (fderiv ℝ φ) z b a := by
    intro a b
    exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
  have d1 : ∀ a : ℂ, DifferentiableAt ℝ (fun z => fderiv ℝ φ z a) z := fun a =>
    hD.clm_apply (differentiableAt_const a)
  have h2 : fderiv ℝ (dbar φ) z e = (1 / 2) * (fderiv ℝ (fun z => fderiv ℝ φ z 1) z e +
      I * fderiv ℝ (fun z => fderiv ℝ φ z I) z e) := by
    have := (((d1 1).hasFDerivAt.add ((d1 I).hasFDerivAt.const_mul I)).const_mul (1 / 2 : ℂ)).fderiv
    have h3 : fderiv ℝ (dbar φ) z = (1 / 2 : ℂ) • (fderiv ℝ (fun z => fderiv ℝ φ z 1) z +
      I • fderiv ℝ (fun z => fderiv ℝ φ z I) z) := this
    rw [h3]; rfl
  rw [h2]
  simp only [dbar, h1]
  rw [hsymm e 1, hsymm e I]

lemma integral_by_parts {θ : ℂ → ℂ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ ball 0 1) {w : ℂ → V} (hw : ContDiffOn ℝ 1 w (ball 0 1)) (e : ℂ) :
    ∫ z, θ z • fderiv ℝ w z e = -∫ z, fderiv ℝ θ z e • w z := by
  have hDw : ContinuousOn (fun z => fderiv ℝ w z e) (ball 0 1) :=
    (hw.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
  have hDθ := (contDiff_fderiv_apply hθ e).continuous
  have hDs := (tsupport_fderiv_apply θ e).trans hs
  have hDc : HasCompactSupport fun z => fderiv ℝ θ z e :=
    hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply θ e)
  refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (integrable_smul_test hDθ hDc hDs hw.continuousOn).2.2
    (integrable_smul_test hθ.continuous hc hs hDw).2.2
    (integrable_smul_test hθ.continuous hc hs hw.continuousOn).2.2
    (fun z _ => hθ.differentiable (by simp) z) (fun z hz => ?_)
  exact (hw.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hs hz))

/-- **Step 2**: if `∂v/∂z̄ = f` with `v`, `f` of class `C¹`, then `∂(Dv)/∂z̄ = Df`. -/
theorem DbarOn.deriv_eq [CompleteSpace V] {v f : ℂ → V} (h : DbarOn 1 v f)
    (hv : ContDiffOn ℝ 1 v (ball 0 1)) (hf : ContDiffOn ℝ 1 f (ball 0 1)) :
    DbarOn 1 (fderiv ℝ v) (fderiv ℝ f) := by
  refine dbarOn_iff.mpr fun φ hφ hc hs => ?_
  have hd := contDiff_dbar hφ
  have hdc := hasCompactSupport_dbar hc
  have hds := (tsupport_dbar_subset φ).trans hs
  have i1 : Integrable fun z => dbar φ z • fderiv ℝ v z :=
    (integrable_smul_test hd.continuous hdc hds
      (hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).2.2
  have i2 : Integrable fun z => φ z • fderiv ℝ f z :=
    (integrable_smul_test hφ.continuous hc hs
      (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)).2.2
  refine ContinuousLinearMap.ext fun e => ?_
  rw [_root_.neg_apply, ContinuousLinearMap.integral_apply i1,
    ContinuousLinearMap.integral_apply i2]
  have e1 : ∫ z, (dbar φ z • fderiv ℝ v z) e = ∫ z, dbar φ z • fderiv ℝ v z e := rfl
  have e2 : ∫ z, (φ z • fderiv ℝ f z) e = ∫ z, φ z • fderiv ℝ f z e := rfl
  rw [e1, e2, integral_by_parts hd hdc hds hv, integral_by_parts hφ hc hs hf]
  simp only [fderiv_dbar hφ]
  have h1 := dbarOn_iff.mp h (fun z => fderiv ℝ φ z e) (contDiff_fderiv_apply hφ e)
    (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply φ e))
    ((tsupport_fderiv_apply φ e).trans hs)
  rw [← h1]

/-! ## The classes `C^{m, 3/4}_loc` -/

/-- `f ∈ C^{m, 3/4}_loc(D₁)`, defined recursively through the derivative. -/
def HolClass : ℕ → ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W], (ℂ → W) → Prop
  | 0, _, _, _, f => LocHol f
  | m + 1, _, _, _, f => DifferentiableOn ℝ f (ball 0 1) ∧ HolClass m (fderiv ℝ f)

variable {W W₁ W₂ : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]

/-- Every `z ∈ D₁` lies in the interior of some `D̄_R`, `0 < R < 1`. -/
lemma exists_radius_lt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ z ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff] at hz
  exact ⟨(1 + ‖z‖) / 2, by positivity, by linarith, by rw [mem_ball_zero_iff]; linarith⟩

omit [NormedSpace ℝ W] in
lemma LocHol.continuousOn {f : ℂ → W} (h : LocHol f) : ContinuousOn f (ball 0 1) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨R, hR0, hR1, hzR⟩ := exists_radius_lt hz
  obtain ⟨C, hC, H⟩ := h R hR0 hR1
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y => C * ‖y - z‖ ^ (3 / 4 : ℝ)) (𝓝 z) (𝓝 0) := by
    have : Continuous fun y : ℂ => C * ‖y - z‖ ^ (3 / 4 : ℝ) :=
      continuous_const.mul ((by fun_prop : Continuous fun y : ℂ => ‖y - z‖).rpow_const
        fun _ => Or.inr (by norm_num))
    simpa [Real.zero_rpow] using this.tendsto z
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [isOpen_ball.mem_nhds hzR] with y hy
  exact H y (ball_subset_closedBall hy) z (ball_subset_closedBall hzR)

lemma norm_le_rpow {z z' : ℂ} {R : ℝ} (hR : R < 1) (hz : z ∈ closedBall (0 : ℂ) R)
    (hz' : z' ∈ closedBall (0 : ℂ) R) : ‖z - z'‖ ≤ 2 * ‖z - z'‖ ^ (3 / 4 : ℝ) := by
  rw [mem_closedBall_zero_iff] at hz hz'
  have h2 : ‖z - z'‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  rcases (norm_nonneg (z - z')).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h1 : ‖z - z'‖ = ‖z - z'‖ ^ (1 / 4 : ℝ) * ‖z - z'‖ ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add h0]; norm_num
    have h3 : ‖z - z'‖ ^ (1 / 4 : ℝ) ≤ 2 := by
      calc ‖z - z'‖ ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by gcongr
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc ‖z - z'‖ = ‖z - z'‖ ^ (1 / 4 : ℝ) * ‖z - z'‖ ^ (3 / 4 : ℝ) := h1
      _ ≤ _ := by gcongr

lemma locHol_of_contDiffOn {f : ℂ → W} (h : ContDiffOn ℝ 1 f (ball 0 1)) : LocHol f := by
  intro R hR hR1
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR1
  obtain ⟨C, hC0, hC⟩ := exists_bound_ball
    (h.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl) hR1
  refine ⟨C * 2, by positivity, fun z hz z' hz' => ?_⟩
  have h1 := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x hx => (h.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (hsub hx))) hC hz' hz
  calc ‖f z - f z'‖ ≤ C * ‖z - z'‖ := h1
    _ ≤ C * (2 * ‖z - z'‖ ^ (3 / 4 : ℝ)) := by gcongr; exact norm_le_rpow hR1 hz hz'
    _ = _ := by ring

lemma contDiffOn_succ_iff {m : ℕ} {f : ℂ → W} : ContDiffOn ℝ (m + 1 : ℕ) f (ball 0 1) ↔
    DifferentiableOn ℝ f (ball 0 1) ∧ ContDiffOn ℝ m (fderiv ℝ f) (ball 0 1) := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  simp

lemma HolClass.contDiffOn {m : ℕ} {f : ℂ → W} (h : HolClass m f) :
    ContDiffOn ℝ m f (ball 0 1) := by
  induction m generalizing W with
  | zero => exact contDiffOn_zero.mpr (LocHol.continuousOn h)
  | succ m ih => exact contDiffOn_succ_iff.mpr ⟨h.1, ih h.2⟩

lemma HolClass.of_contDiffOn {m : ℕ} {f : ℂ → W} (h : ContDiffOn ℝ (m + 1 : ℕ) f (ball 0 1)) :
    HolClass m f := by
  induction m generalizing W with
  | zero => exact locHol_of_contDiffOn (by simpa using h)
  | succ m ih => exact ⟨(contDiffOn_succ_iff.mp h).1, ih (contDiffOn_succ_iff.mp h).2⟩

lemma HolClass.locHol {m : ℕ} {f : ℂ → W} (h : HolClass m f) : LocHol f := by
  cases m with
  | zero => exact h
  | succ m => exact locHol_of_contDiffOn (h.contDiffOn.of_le (by norm_cast; omega))

lemma HolClass.congr {m : ℕ} {f g : ℂ → W} (h : HolClass m f) (hfg : EqOn g f (ball 0 1)) :
    HolClass m g := by
  induction m generalizing W with
  | zero =>
    intro R hR hR1
    obtain ⟨C, hC, H⟩ := h R hR hR1
    have hsub : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR1
    refine ⟨C, hC, fun z hz z' hz' => ?_⟩
    rw [hfg (hsub hz), hfg (hsub hz')]
    exact H z hz z' hz'
  | succ m ih =>
    refine ⟨h.1.congr hfg, ih h.2 fun z hz => ?_⟩
    exact (hfg.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv_eq

lemma HolClass.clm_comp {m : ℕ} {f : ℂ → W} (h : HolClass m f) (T : W →L[ℝ] W₁) :
    HolClass m fun z => T (f z) := by
  induction m generalizing W W₁ with
  | zero =>
    intro R hR hR1
    obtain ⟨C, hC, H⟩ := h R hR hR1
    refine ⟨‖T‖ * C, by positivity, fun z hz z' hz' => ?_⟩
    rw [← map_sub, mul_assoc]
    exact (T.le_opNorm _).trans (by gcongr; exact H z hz z' hz')
  | succ m ih =>
    refine ⟨T.differentiable.comp_differentiableOn h.1, ?_⟩
    refine (ih h.2 (ContinuousLinearMap.compL ℝ ℂ W W₁ T)).congr fun z hz => ?_
    have hd := h.1.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (T.hasFDerivAt.comp z hd.hasFDerivAt).fderiv

lemma HolClass.prodMk {m : ℕ} {f : ℂ → W₁} {g : ℂ → W₂} (hf : HolClass m f)
    (hg : HolClass m g) : HolClass m fun z => (f z, g z) := by
  induction m generalizing W₁ W₂ with
  | zero =>
    intro R hR hR1
    obtain ⟨C₁, hC₁, H₁⟩ := hf R hR hR1
    obtain ⟨C₂, hC₂, H₂⟩ := hg R hR hR1
    refine ⟨C₁ + C₂, by positivity, fun z hz z' hz' => ?_⟩
    rw [Prod.mk_sub_mk, Prod.norm_mk]
    have p := Real.rpow_nonneg (norm_nonneg (z - z')) (3 / 4)
    have a1 := H₁ z hz z' hz'
    have a2 := H₂ z hz z' hz'
    refine max_le ?_ ?_ <;> nlinarith [mul_nonneg hC₁ p, mul_nonneg hC₂ p]
  | succ m ih =>
    refine ⟨hf.1.prodMk hg.1, ?_⟩
    let T : (ℂ →L[ℝ] W₁) × (ℂ →L[ℝ] W₂) →L[ℝ] (ℂ →L[ℝ] W₁ × W₂) :=
      (ContinuousLinearMap.compL ℝ ℂ W₁ (W₁ × W₂) (ContinuousLinearMap.inl ℝ W₁ W₂)).comp
          (ContinuousLinearMap.fst ℝ _ _) +
        (ContinuousLinearMap.compL ℝ ℂ W₂ (W₁ × W₂) (ContinuousLinearMap.inr ℝ W₁ W₂)).comp
          (ContinuousLinearMap.snd ℝ _ _)
    refine ((ih hf.2 hg.2).clm_comp T).congr fun z hz => ?_
    have h1 := hf.1.differentiableAt (isOpen_ball.mem_nhds hz)
    have h2 := hg.1.differentiableAt (isOpen_ball.mem_nhds hz)
    refine (h1.hasFDerivAt.prodMk h2.hasFDerivAt).fderiv.trans ?_
    ext v <;> simp [T]

/-- Composition with a smooth map preserves `C^{m, 3/4}_loc`. -/
lemma HolClass.comp {m : ℕ} {f : ℂ → W} {Φ : W → W₁} {O : Set W} (hO : IsOpen O)
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hf : HolClass m f) (hm : MapsTo f (ball 0 1) O) :
    HolClass m fun z => Φ (f z) := by
  induction m generalizing W W₁ with
  | zero =>
    intro R hR hR1
    have hsub : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR1
    obtain ⟨C, hC, H⟩ := hf R hR hR1
    have hK : IsCompact (f '' closedBall (0 : ℂ) R) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((LocHol.continuousOn hf).mono hsub)
    have hKO : f '' closedBall (0 : ℂ) R ⊆ O := by
      rintro _ ⟨z, hz, rfl⟩
      exact hm (hsub hz)
    have hLip : LocallyLipschitzOn (f '' closedBall (0 : ℂ) R) Φ := by
      intro x hx
      obtain ⟨K, t, ht, hL⟩ := ((hΦ.contDiffAt (hO.mem_nhds (hKO hx))).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
    obtain ⟨K, hL⟩ := hLip.exists_lipschitzOnWith_of_compact hK
    refine ⟨K * C, by positivity, fun z hz z' hz' => ?_⟩
    have h1 := hL.dist_le_mul _ (mem_image_of_mem f hz) _ (mem_image_of_mem f hz')
    rw [dist_eq_norm, dist_eq_norm] at h1
    calc ‖Φ (f z) - Φ (f z')‖ ≤ K * ‖f z - f z'‖ := h1
      _ ≤ K * (C * ‖z - z'‖ ^ (3 / 4 : ℝ)) := by gcongr; exact H z hz z' hz'
      _ = _ := by ring
  | succ m ih =>
    have hf1 := hf.1
    have hfm : HolClass m f :=
      HolClass.of_contDiffOn (hf.contDiffOn)
    have hdΦ : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ Φ (f z) := fun z hz =>
      (hΦ.contDiffAt (hO.mem_nhds (hm hz))).differentiableAt (by simp)
    have hDΦ : ContDiffOn ℝ ∞ (fderiv ℝ Φ) O := hΦ.fderiv_of_isOpen hO (by simp)
    refine ⟨fun z hz => ((hdΦ z hz).comp z
      (hf1.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt, ?_⟩
    have h1 := (ih hO hDΦ hfm hm).prodMk hf.2
    have h2 := ih (Φ := fun p : (W →L[ℝ] W₁) × (ℂ →L[ℝ] W) => p.1.comp p.2) isOpen_univ
      (isBoundedBilinearMap_comp.contDiff.contDiffOn) h1 (mapsTo_univ _ _)
    refine h2.congr fun z hz => ?_
    exact ((hdΦ z hz).hasFDerivAt.comp z
      (hf1.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt).fderiv

/-! ## The radial integral -/

/-- `f ↦ ∫₀¹ sʲ f(sz) ds`. -/
def rad (j : ℕ) (f : ℂ → W) (z : ℂ) : W := ∫ s in (0 : ℝ)..1, (s ^ j : ℝ) • f (s * z)

lemma mem_ball_mul {z : ℂ} {R : ℝ} (hz : z ∈ ball (0 : ℂ) R) {s : ℝ} (hs : s ∈ uIcc (0 : ℝ) 1) :
    (s : ℂ) * z ∈ ball (0 : ℂ) R := by
  rw [uIcc_of_le zero_le_one] at hs
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  nlinarith [hs.1, hs.2, norm_nonneg z]

lemma contDiffOn_integrand {m : ℕ∞} {f : ℂ → W} (hf : ContDiffOn ℝ m f (ball 0 1)) (j : ℕ) :
    ContDiffOn ℝ m (Function.uncurry fun (z : ℂ) (s : ℝ) => (s ^ j : ℝ) • f (s * z))
      (ball 0 1 ×ˢ uIcc 0 1) := by
  have h1 : ContDiff ℝ m fun p : ℂ × ℝ => (p.2 ^ j : ℝ) := contDiff_snd.pow j
  have h2 : ContDiff ℝ m fun p : ℂ × ℝ => (p.2 : ℂ) * p.1 :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_fst
  exact h1.contDiffOn.smul (hf.comp h2.contDiffOn fun p hp => mem_ball_mul hp.1 hp.2)

lemma rad_contDiffOn {m : ℕ} {f : ℂ → W} (hf : ContDiffOn ℝ m f (ball 0 1)) (j : ℕ) :
    ContDiffOn ℝ m (rad j f) (ball 0 1) :=
  ContDiffOn.parametric_intervalIntegral (n := (m : ℕ∞)) isOpen_ball
    (contDiffOn_integrand (m := (m : ℕ∞)) hf j)

lemma fderiv_rad {f : ℂ → W} (hf : ContDiffOn ℝ 1 f (ball 0 1)) (j : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : fderiv ℝ (rad j f) z = rad (j + 1) (fderiv ℝ f) z := by
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_ball.mem_nhds hz) (contDiffOn_integrand (m := 1) hf j)).fderiv
  refine h.trans ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hsz := mem_ball_mul hz hs
  have h1 : HasFDerivAt f (fderiv ℝ f (s * z)) (s * z) :=
    ((hf.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hsz)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℂ => (s : ℂ) * x) (s • ContinuousLinearMap.id ℝ ℂ) z := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul s).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (Complex.real_smul (x := s) (z := x)).symm)
  have h3 := ((h1.comp z h2).const_smul (s ^ j)).fderiv
  refine h3.trans ?_
  ext v
  simp [pow_succ, mul_smul]

lemma HolClass.rad {m : ℕ} {f : ℂ → W} (hf : HolClass m f) (j : ℕ) :
    HolClass m (Regularity.rad j f) := by
  induction m generalizing W j with
  | zero =>
    intro R hR hR1
    obtain ⟨C, hC, H⟩ := hf R hR hR1
    have hsub : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR1
    have hfc := LocHol.continuousOn hf
    have hint : ∀ z ∈ closedBall (0 : ℂ) R,
        IntervalIntegrable (fun s : ℝ => (s ^ j : ℝ) • f (s * z)) volume 0 1 := by
      intro z hz
      refine ContinuousOn.intervalIntegrable ?_
      refine (by fun_prop : Continuous fun s : ℝ => s ^ j).continuousOn.smul ?_
      exact hfc.comp (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * z).continuousOn
        fun s hs => mem_ball_mul (hsub hz) hs
    refine ⟨C, hC, fun z hz z' hz' => ?_⟩
    simp only [Regularity.rad]
    rw [← intervalIntegral.integral_sub (hint z hz) (hint z' hz')]
    have key : ∀ s ∈ Ι (0 : ℝ) 1, ‖(s ^ j : ℝ) • f (s * z) - (s ^ j : ℝ) • f (s * z')‖ ≤
        C * ‖z - z'‖ ^ (3 / 4 : ℝ) := by
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hmem : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) R → (s : ℂ) * z ∈ closedBall (0 : ℂ) R := by
        intro z hz
        rw [mem_closedBall_zero_iff] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
        nlinarith [hs.2, norm_nonneg z]
      have h1 := H _ (hmem hz) _ (hmem hz')
      have h2 : ‖(s : ℂ) * z - s * z'‖ ≤ ‖z - z'‖ := by
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
        nlinarith [hs.2, norm_nonneg (z - z')]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc s ^ j * ‖f (s * z) - f (s * z')‖
          ≤ 1 * (C * ‖(s : ℂ) * z - s * z'‖ ^ (3 / 4 : ℝ)) := by
            gcongr
            exact pow_le_one₀ hs0 hs.2
        _ ≤ _ := by rw [one_mul]; gcongr
    have := intervalIntegral.norm_integral_le_of_norm_le_const key
    simpa using this
  | succ m ih =>
    have h1 : ContDiffOn ℝ 1 f (ball 0 1) := hf.contDiffOn.of_le (by norm_cast; omega)
    have h2 : ContDiffOn ℝ (1 : ℕ) (Regularity.rad j f) (ball 0 1) :=
      rad_contDiffOn (by simpa using h1) j
    refine ⟨h2.differentiableOn (by simp), ?_⟩
    exact (ih hf.2 (j + 1)).congr fun z hz => fderiv_rad h1 j hz

/-! ## The two regularity statements for `∂v/∂z̄ = f` -/

/-- **Step 3**: `f ∈ C^m` implies `v ∈ C^{m, 3/4}_loc`. -/
theorem DbarOn.holClass [CompleteSpace V] {m : ℕ} {v f : ℂ → V} (h : DbarOn 1 v f)
    (hv : ContinuousOn v (ball 0 1)) (hf : ContDiffOn ℝ m f (ball 0 1)) : HolClass m v := by
  induction m generalizing V with
  | zero => exact h.locHol hv hf.continuousOn
  | succ m ih =>
    have h1 : ContDiffOn ℝ 1 f (ball 0 1) := hf.of_le (by norm_cast; omega)
    have h2 := h.contDiffOn_one hv hf.continuousOn (locHol_of_contDiffOn h1)
    exact ⟨h2.differentiableOn one_ne_zero, ih (h.deriv_eq h2 h1)
      (h2.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl) (contDiffOn_succ_iff.mp hf).2⟩

/-- **Step 3**: `f ∈ C^{m, 3/4}_loc` implies `v ∈ C^{m+1}`. -/
theorem DbarOn.contDiffOn_succ [CompleteSpace V] {m : ℕ} {v f : ℂ → V} (h : DbarOn 1 v f)
    (hv : ContinuousOn v (ball 0 1)) (hf : HolClass m f) :
    ContDiffOn ℝ (m + 1 : ℕ) v (ball 0 1) := by
  induction m generalizing V with
  | zero => simpa using h.contDiffOn_one hv (LocHol.continuousOn hf) hf
  | succ m ih =>
    have h1 : ContDiffOn ℝ 1 f (ball 0 1) := hf.contDiffOn.of_le (by norm_cast; omega)
    have h2 := h.contDiffOn_one hv h1.continuousOn (locHol_of_contDiffOn h1)
    exact contDiffOn_succ_iff.mpr ⟨h2.differentiableOn one_ne_zero, ih (h.deriv_eq h2 h1)
      (h2.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl) hf.2⟩

/-! ## The nonlinearity `Q_k` -/

open Spinor

lemma contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ fun u : EuclideanSpace ℂ (Fin n) => u i :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff

lemma contDiff_toC2 {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {f₀ f₁ : H → ℂ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ fun x => (!₂[f₀ x, f₁ x] : C2) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  fin_cases i
  · simpa using h₀
  · simpa using h₁

lemma contDiff_F : ContDiff ℝ ∞ F := by
  have h := fun i : Fin 2 => contDiff_coord i
  refine (contDiff_piLp 2).mpr fun i => ?_
  fin_cases i
  · simpa [F] using ((h 0).pow 2).sub ((h 1).pow 2)
  · simpa [F] using (contDiff_const (c := I)).mul (((h 0).pow 2).add ((h 1).pow 2))
  · simpa [F] using ((contDiff_const (c := (2 : ℂ))).mul (h 0)).mul (h 1)

lemma contDiff_G (k : ℕ) : ContDiff ℝ ∞ (G k) := by
  have h := fun i : Fin 2 => contDiff_coord i
  have hc : ContDiff ℝ ∞ (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
  have h1 : ContDiff ℝ ∞ fun u : C2 => k / 4 * (‖u 1‖ ^ 2 - ‖u 0‖ ^ 2) :=
    contDiff_const.mul (((h 1).norm_sq ℝ).sub ((h 0).norm_sq ℝ))
  exact (Complex.ofRealCLM.contDiff.comp h1).smul
    (contDiff_toC2 (hc.comp (h 1)) (hc.comp (h 0)).neg)

/-- `Q_k(u)(z)` as a smooth function of `u(z)`, of `∫₀¹ F(u(sz)) ds`, and of `z`. -/
def nonlin (k : ℕ) (p : C2 × C3 × ℂ) : C2 :=
  (((1 + (p.2.2 * p.2.1 2).re)⁻¹ : ℝ) : ℂ) • G k p.1

lemma contDiffOn_nonlin (k : ℕ) :
    ContDiffOn ℝ ∞ (nonlin k) {p | 1 + (p.2.2 * p.2.1 2).re ≠ 0} := by
  have h1 : ContDiff ℝ ∞ fun p : C2 × C3 × ℂ => 1 + (p.2.2 * p.2.1 2).re := by
    have h0 : ContDiff ℝ ∞ fun p : C2 × C3 × ℂ => p.2.2 * p.2.1 2 :=
      contDiff_snd.snd.mul ((contDiff_coord 2).comp contDiff_snd.fst)
    have h0' : ContDiff ℝ ∞ fun p : C2 × C3 × ℂ => (p.2.2 * p.2.1 2).re :=
      Complex.reCLM.contDiff.comp h0
    exact contDiff_const.add h0'
  have h2 : ContDiffOn ℝ ∞ (fun p : C2 × C3 × ℂ => (1 + (p.2.2 * p.2.1 2).re)⁻¹)
      {p | 1 + (p.2.2 * p.2.1 2).re ≠ 0} := h1.contDiffOn.inv fun p hp => hp
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h2).smul
    ((contDiff_G k).comp contDiff_fst).contDiffOn

lemma isOpen_nonlin : IsOpen {p : C2 × C3 × ℂ | 1 + (p.2.2 * p.2.1 2).re ≠ 0} := by
  refine isOpen_ne_fun ?_ continuous_const
  have h1 : Continuous fun p : C2 × C3 × ℂ => p.2.1 2 :=
    (contDiff_coord 2).continuous.comp (by fun_prop)
  fun_prop

lemma t_eq (u : ℂ → C2) (z : ℂ) :
    t u z = 1 + (z * rad 0 (fun z => F (u z)) z 2).re := by
  simp only [t, X, rad, pow_zero, one_smul, intervalIntegral.integral_smul]
  simp [reVec]

lemma Q_eq (k : ℕ) (u : ℂ → C2) :
    Q k u = fun z => nonlin k (u z, rad 0 (fun z => F (u z)) z, z) := by
  funext z
  rw [Q, t_eq, nonlin]

lemma contDiffOn_Q {m : ℕ} {k : ℕ} {u : ℂ → C2} (hu : ContDiffOn ℝ m u (ball 0 1))
    (ht : ∀ z ∈ ball (0 : ℂ) 1, 0 < t u z) : ContDiffOn ℝ m (Q k u) (ball 0 1) := by
  have hm : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [Q_eq]
  have h1 : ContDiffOn ℝ m (fun z => F (u z)) (ball 0 1) :=
    (contDiff_F.of_le hm).comp_contDiffOn hu
  refine ((contDiffOn_nonlin k).of_le hm).comp
    (hu.prodMk ((rad_contDiffOn h1 0).prodMk contDiffOn_id)) fun z hz => ?_
  have := ht z hz
  rw [t_eq] at this
  exact this.ne'

lemma HolClass.Q {m : ℕ} {k : ℕ} {u : ℂ → C2} (hu : HolClass m u)
    (ht : ∀ z ∈ ball (0 : ℂ) 1, 0 < t u z) : HolClass m (Spinor.Q k u) := by
  rw [Q_eq]
  have h1 : HolClass m fun z => F (u z) :=
    hu.comp isOpen_univ contDiff_F.contDiffOn (mapsTo_univ _ _)
  have h2 : HolClass m fun z : ℂ => z := HolClass.of_contDiffOn contDiffOn_id
  refine (hu.prodMk ((h1.rad 0).prodMk h2)).comp isOpen_nonlin (contDiffOn_nonlin k)
    fun z hz => ?_
  have := ht z hz
  rw [t_eq] at this
  exact this.ne'

/-- **Lemma 8(b)**: solutions are smooth. -/
theorem solution_smooth {k : ℕ} {u : ℂ → C2} (hu : ContinuousOn u (ball 0 1))
    (ht : ∀ z ∈ ball (0 : ℂ) 1, 0 < t u z) (h : DbarOn 1 u (Q k u)) :
    ContDiffOn ℝ ∞ u (ball 0 1) := by
  have key : ∀ m : ℕ, ContDiffOn ℝ m u (ball 0 1) := by
    intro m
    induction m with
    | zero => exact contDiffOn_zero.mpr hu
    | succ m ih => exact h.contDiffOn_succ hu ((h.holClass hu (contDiffOn_Q ih ht)).Q ht)
  exact contDiffOn_infty.mpr key

/-! ## Continuity of `X_v`, `t_v` and `Q_k(v)` on the closed disk -/

/-- The radial retraction of `ℂ` onto the closed unit disk. -/
def retr (z : ℂ) : ℂ := ((max 1 ‖z‖)⁻¹ : ℝ) * z

lemma one_max_pos (z : ℂ) : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos

lemma continuous_retr : Continuous retr := by
  have h : Continuous fun z : ℂ => (max 1 ‖z‖)⁻¹ :=
    (continuous_const.max continuous_norm).inv₀ fun z => (one_max_pos z).ne'
  exact (Complex.continuous_ofReal.comp h).mul continuous_id

lemma retr_mem (z : ℂ) : retr z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, retr, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (one_max_pos z).le), inv_mul_le_iff₀ (one_max_pos z), mul_one]
  exact le_max_right _ _

lemma retr_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : retr z = z := by
  rw [mem_closedBall_zero_iff] at hz
  simp [retr, max_eq_left hz]

lemma mul_mem_disk {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {s : ℝ} (hs : s ∈ uIcc (0 : ℝ) 1) :
    (s : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
  rw [uIcc_of_le zero_le_one] at hs
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  nlinarith [hs.1, hs.2, norm_nonneg z]

lemma X_congr {v w : ℂ → C2} (h : EqOn v w (closedBall 0 1)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : X v z = X w z := by
  simp only [X]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  simp only [h (mul_mem_disk hz hs)]

lemma continuous_X {v : ℂ → C2} (hv : Continuous v) : Continuous (X v) := by
  have h1 : Continuous fun z : ℂ => ∫ s in (0 : ℝ)..1, z • F (v (s * z)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    refine continuous_fst.smul (continuous_F.comp (hv.comp ?_))
    exact (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
  have h2 : Continuous reVec := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
    fun_prop
  exact h2.comp h1

lemma continuousOn_X {v : ℂ → C2} (hv : ContinuousOn v (closedBall 0 1)) :
    ContinuousOn (X v) (closedBall 0 1) := by
  have h1 : Continuous fun z => v (retr z) := hv.comp_continuous continuous_retr retr_mem
  exact (continuous_X h1).continuousOn.congr fun z hz =>
    X_congr (w := fun z => v (retr z)) (fun y hy => by simp only [retr_eq hy]) hz

lemma continuousOn_t {v : ℂ → C2} (hv : ContinuousOn v (closedBall 0 1)) :
    ContinuousOn (t v) (closedBall 0 1) := by
  have h1 : Continuous fun z => v (retr z) :=
    hv.comp_continuous continuous_retr retr_mem
  have h2 : Continuous fun z => X (fun z => v (retr z)) z 2 := by
    have := continuous_X h1
    fun_prop
  refine (Continuous.add (continuous_const (y := (1 : ℝ))) h2).continuousOn.congr fun z hz => ?_
  simp only [t]
  rw [X_congr (w := fun z => v (retr z)) (fun y hy => by simp only [retr_eq hy]) hz]
  rfl

lemma continuousOn_Q {k : ℕ} {v : ℂ → C2} (hv : ContinuousOn v (closedBall 0 1))
    (ht : ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ t v z) :
    ContinuousOn (Q k v) (closedBall 0 1) := by
  have h1 : ContinuousOn (fun z => (t v z)⁻¹) (closedBall 0 1) :=
    (continuousOn_t hv).inv₀ fun z hz => by have := ht z hz; positivity
  exact (Complex.continuous_ofReal.comp_continuousOn h1).smul
    ((contDiff_G k).continuous.comp_continuousOn hv)

/-! ## Solutions of (2.6) -/

/-- A solution of (2.6) on `D₁`: a continuous map with `t_u > 0` on the open disk that satisfies
`∂u/∂z̄ = Q_k(u)` in `𝒟'(D₁)`. -/
structure IsSolutionOpen (k : ℕ) (u : ℂ → C2) : Prop where
  cont : ContinuousOn u (ball 0 1)
  pos : ∀ z ∈ ball (0 : ℂ) 1, 0 < t u z
  eq : DbarEq u (Q k u)

/-- A solution of (2.6) on `D̄₁`: a continuous map with `t_u > 0` on the closed disk that satisfies
`∂u/∂z̄ = Q_k(u)` in `𝒟'(D₁)`. -/
structure IsSolution (k : ℕ) (u : ℂ → C2) : Prop where
  cont : ContinuousOn u (closedBall 0 1)
  pos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < t u z
  eq : DbarEq u (Q k u)

lemma IsSolution.isSolutionOpen {k : ℕ} {u : ℂ → C2} (h : IsSolution k u) : IsSolutionOpen k u :=
  ⟨h.cont.mono ball_subset_closedBall, fun z hz => h.pos z (ball_subset_closedBall hz), h.eq⟩

/-! ## The lemma -/

lemma IsSolutionOpen.smooth {k : ℕ} {u : ℂ → C2} (h : IsSolutionOpen k u) :
    ContDiffOn ℝ ∞ u (ball 0 1) :=
  solution_smooth h.cont h.pos ((dbarOn_one _ _).mpr h.eq)

/-- **Lemma 8.** In (a), `A` and `B` are any bounds for `|v|` and `|f|` on `D_r`, in particular the
suprema; `DbarOn r v f` is the equation `∂v/∂z̄ = f` in `𝒟'(D_r)`. -/
theorem lemma8 :
    -- (a)
    (∀ R r : ℝ, 0 < R → R < r → r < 1 → ∃ C : ℝ, 0 < C ∧ ∀ v f : ℂ → C2,
      ContinuousOn v (ball 0 r) → ContinuousOn f (ball 0 r) → DbarOn r v f →
      ∀ A B : ℝ, (∀ z ∈ ball (0 : ℂ) r, ‖v z‖ ≤ A) → (∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) →
      ∀ z ∈ closedBall (0 : ℂ) R, ∀ z' ∈ closedBall (0 : ℂ) R,
        ‖v z - v z'‖ ≤ C * (A + B) * ‖z - z'‖ ^ (3 / 4 : ℝ)) ∧
    -- (b)
    (∀ (k : ℕ) (u : ℂ → C2), IsSolutionOpen k u → ContDiffOn ℝ ∞ u (ball 0 1)) :=
  ⟨fun _ _ h1 h2 h3 => holder_estimate h1 h2 h3, fun _ _ hu => hu.smooth⟩

end

end Regularity

#print axioms Regularity.lemma8
