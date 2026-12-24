/-
Lemma 11 of "Calabi's Conjectures for Hypersurfaces":
removing the zeros of a solution of `∂u/∂z̄ = Q_k(u)` on a compact disk.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last line prints the axioms used.
Imports `Lemma8.lean`, and through it `Lemma7.lean` and `Lemma10.lean`.

Dictionary (paper ↔ this file)
  E(z), 𝒯⁰, ‖·‖_E              ↔ `TwoScale.E lam z`, `TwoScale.op (kernel₀ lam)`, `wnorm (E lam)`
  B, ε₀, λ                       ↔ the fields `B`, `ε₀`, `lam` of `Setup`
  the fixed point v = v(h)       ↔ `Perturbed k u ε₀ lam h v`; it exists by `Setup.exists_perturbed`
  f_j(z), centre ζ_j             ↔ `bump lam ζ z`
  (4.1), (4.2)                   ↔ `Setup.stability`, `Setup.separation`
  the choice of p_j              ↔ `Setup.step`
  h_J = f_1 p_1 + … + f_J p_J    ↔ `Setup.remove`

The main statement is `ZeroRemoval.lemma11` at the end of the file. The proof is the one in the paper,
with the same constants. Two details differ. The fixed points are obtained by iterating the contraction in
the weighted sup norm (`fixed_point`, also used for Proposition 14), instead of quoting Banach's theorem.
That `Θ(S)` is a small set is proved by the dimension count `2 / (3/4) = 8/3 < 4`
(`dense_compl_holder_image`); the direct covering argument in parentheses is not used.
-/
import Lemma8
import Mathlib.Topology.MetricSpace.HausdorffDimension

open MeasureTheory Set Metric Filter Topology Complex TwoScale Spinor Regularity
open scoped Real ComplexConjugate ContDiff Interval NNReal ENNReal

noncomputable section

namespace ZeroRemoval

/-! ## A weighted contraction principle -/

/-- Contraction mapping principle for the weighted sup norm `sup_{D̄₁} |v| / wt`, on the closed ball
of radius `r` about `v₀`. -/
theorem fixed_point {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] {wt : ℂ → ℝ}
    (hwt : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ wt z ∧ wt z ≤ 1) {S : (ℂ → V) → ℂ → V} {v₀ : ℂ → V}
    (hv₀ : ContinuousOn v₀ (closedBall 0 1)) {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r)
    (hS : ∀ v, ContinuousOn v (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - v₀ z‖ ≤ r * wt z) →
      ContinuousOn (S v) (closedBall 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ‖S v z - v₀ z‖ ≤ r * wt z)
    (hc : ∀ v w, ContinuousOn v (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - v₀ z‖ ≤ r * wt z) → ContinuousOn w (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - v₀ z‖ ≤ r * wt z) → ∀ J, 0 ≤ J →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - w z‖ ≤ J * wt z) →
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖S v z - S w z‖ ≤ q * J * wt z) :
    ∃ v, ContinuousOn v (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - v₀ z‖ ≤ r * wt z) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, S v z = v z := by
  set K := closedBall (0 : ℂ) 1 with hK
  let s : ℕ → ℂ → V := fun n => S^[n] v₀
  have hs : ∀ n, s (n + 1) = S (s n) := fun n => Function.iterate_succ_apply' S n v₀
  have hP : ∀ n, ContinuousOn (s n) K ∧ ∀ z ∈ K, ‖s n z - v₀ z‖ ≤ r * wt z := by
    intro n
    induction n with
    | zero =>
      refine ⟨hv₀, fun z hz => ?_⟩
      have : s 0 z - v₀ z = 0 := sub_self _
      rw [this, norm_zero]
      exact mul_nonneg hr (hwt z hz).1
    | succ n ih => rw [hs]; exact hS _ ih.1 ih.2
  have hstep : ∀ n, ∀ z ∈ K, ‖s n z - s (n + 1) z‖ ≤ r * q ^ n * wt z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [norm_sub_rev, pow_zero, mul_one]
      exact (hP 1).2 z hz
    | succ n ih =>
      intro z hz
      rw [hs n, hs (n + 1)]
      have := hc _ _ (hP n).1 (hP n).2 (hP (n + 1)).1 (hP (n + 1)).2 (r * q ^ n) (by positivity)
        ih z hz
      refine this.trans_eq ?_
      rw [pow_succ]; ring
  have hdist : ∀ z ∈ K, ∀ n, dist (s n z) (s (n + 1) z) ≤ r * wt z * q ^ n := by
    intro z hz n
    rw [dist_eq_norm]
    exact (hstep n z hz).trans_eq (by ring)
  have hlim : ∀ z ∈ K, ∃ y, Tendsto (fun n => s n z) atTop (𝓝 y) := fun z hz =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q _ hq1 (hdist z hz))
  classical
  let v : ℂ → V := fun z => if hz : z ∈ K then (hlim z hz).choose else 0
  have hv : ∀ z ∈ K, Tendsto (fun n => s n z) atTop (𝓝 (v z)) := by
    intro z hz
    simp only [v, dite_eq_left hz]
    exact (hlim z hz).choose_spec
  have hrate : ∀ z ∈ K, ∀ n, ‖s n z - v z‖ ≤ r * q ^ n / (1 - q) * wt z := by
    intro z hz n
    rw [← dist_eq_norm]
    exact (dist_le_of_le_geometric_of_tendsto q _ hq1 (hdist z hz) (hv z hz) n).trans_eq (by ring)
  have hq1' : 0 < 1 - q := by linarith
  have h0 : Tendsto (fun n => r * q ^ n / (1 - q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul r).div_const (1 - q)
  have hunif : TendstoUniformlyOn s v atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    calc ‖s n z - v z‖ ≤ r * q ^ n / (1 - q) * wt z := hrate z hz n
      _ ≤ r * q ^ n / (1 - q) * 1 := by gcongr; exact (hwt z hz).2
      _ < ε := by rwa [mul_one]
  have hvc : ContinuousOn v K :=
    hunif.continuousOn (Eventually.of_forall fun n => (hP n).1).frequently
  have hvb : ∀ z ∈ K, ‖v z - v₀ z‖ ≤ r * wt z := fun z hz =>
    le_of_tendsto ((hv z hz).sub_const _).norm (Eventually.of_forall fun n => (hP n).2 z hz)
  refine ⟨v, hvc, hvb, fun z hz => ?_⟩
  have h1 : Tendsto (fun n => s (n + 1) z) atTop (𝓝 (S v z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun n => q * (r * q ^ n / (1 - q)) * wt z) atTop (𝓝 0) := by
      simpa using (h0.const_mul q).mul_const (wt z)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2
    rw [hs]
    exact hc _ _ (hP n).1 (hP n).2 hvc hvb _ (by positivity) (fun z hz => hrate z hz n) z hz
  exact tendsto_nhds_unique h1 ((tendsto_add_atTop_iff_nat 1).mpr (hv z hz))

/-! ## The weighted estimates -/

lemma E_le_one {lam : ℝ} (hl : 0 ≤ lam) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    E lam z ≤ 1 := by
  rw [E, Real.exp_le_one_iff]
  nlinarith [d_nonneg hz]

lemma exp_le_E {lam : ℝ} (hl : 0 ≤ lam) (z : ℂ) : Real.exp (-lam) ≤ E lam z := by
  rw [E, Real.exp_le_exp, d]
  nlinarith [sq_nonneg ‖z‖]

/-- If `|v|, |w| ≤ B` and `|v - w| ≤ J E` then `|t_v - t_w| ≤ 2√2 B J E`. -/
lemma t_diff {v w : ℂ → C2} (hv : ContinuousOn v (closedBall 0 1))
    (hw : ContinuousOn w (closedBall 0 1)) {lam B J : ℝ} (hl : 0 ≤ lam) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hvB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ B) (hwB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ B)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - w z‖ ≤ J * E lam z) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : |t v z - t w z| ≤ 2 * √2 * B * J * E lam z := by
  have hz1 := mem_closedBall_zero_iff.mp hz
  have hr : ‖z‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg z, hz1⟩
  have hpol : z = ((‖z‖ : ℝ) : ℂ) * cexp (Complex.arg z * I) := (Complex.norm_mul_exp_arg_mul_I z).symm
  have h1 := (abs_t_sub_le v w z).trans_eq (by rw [hpol])
  rw [← hpol] at h1
  have h2 := norm_X_sub_le hv hw (θ := Complex.arg z) hr
  rw [← hpol] at h2
  have hE := E_pos lam z
  refine h1.trans (h2.trans ?_)
  have hb : ‖∫ s in (0 : ℝ)..‖z‖, (‖v (s * cexp (Complex.arg z * I))‖ +
      ‖w (s * cexp (Complex.arg z * I))‖) *
        ‖v (s * cexp (Complex.arg z * I)) - w (s * cexp (Complex.arg z * I))‖‖ ≤
      (2 * B * J * E lam z) * |‖z‖ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le (norm_nonneg z)] at hs
    have hn : ‖(s : ℂ) * cexp (Complex.arg z * I)‖ = s := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.1.le]
    have hm : (s : ℂ) * cexp (Complex.arg z * I) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hn]; linarith [hs.2]
    have hEs : E lam ((s : ℂ) * cexp (Complex.arg z * I)) ≤ E lam z := by
      rw [E, E, Real.exp_le_exp, d, d, hn]
      have : s ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hs.1.le hs.2 2
      nlinarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (B + B) * (J * E lam z) := by
          gcongr
          exacts [hvB _ hm, hwB _ hm, (h _ hm).trans (by gcongr)]
      _ = _ := by ring
  have hb' := (le_abs_self _).trans hb
  calc √2 * _ ≤ √2 * ((2 * B * J * E lam z) * |‖z‖ - 0|) := by gcongr
    _ ≤ √2 * ((2 * B * J * E lam z) * 1) := by
        gcongr
        rw [sub_zero, abs_of_nonneg hr.1]; exact hr.2
    _ = _ := by ring

lemma sqrt_two_lt : √2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `|Q_k(v) - Q_k(w)| ≤ 5 k B⁴ J E`. -/
lemma Q_diff {k : ℕ} {v w : ℂ → C2} (hv : ContinuousOn v (closedBall 0 1))
    (hw : ContinuousOn w (closedBall 0 1)) {lam B J : ℝ} (hl : 0 ≤ lam) (hB : 1 ≤ B) (hJ : 0 ≤ J)
    (hvB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ B) (hwB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ B)
    (hvt : ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ t v z)
    (hwt : ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ t w z)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - w z‖ ≤ J * E lam z) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : ‖Q k v z - Q k w z‖ ≤ 5 * k * B ^ 4 * J * E lam z := by
  have hE := E_pos lam z
  have h1 := norm_Q_sub_le k v w (hvt z hz) (hwt z hz)
  have h2 := t_diff hv hw hl (by linarith) hJ hvB hwB h hz
  have hB0 : 0 ≤ B := by linarith
  have hB2 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  have hs := sqrt_two_lt
  refine h1.trans ?_
  calc k * ((‖v z‖ ^ 2 + ‖w z‖ ^ 2) * ‖v z - w z‖ + ‖w z‖ ^ 3 * |t v z - t w z|)
      ≤ k * ((B ^ 2 + B ^ 2) * (J * E lam z) + B ^ 3 * (2 * √2 * B * J * E lam z)) := by
        gcongr
        exacts [hvB z hz, hwB z hz, h z hz, hwB z hz]
    _ = k * (2 * B ^ 2 + 2 * √2 * B ^ 4) * (J * E lam z) := by ring
    _ ≤ k * (2 * B ^ 4 + 2 * (3 / 2) * B ^ 4) * (J * E lam z) := by gcongr
    _ = _ := by ring

lemma norm_Q_le {k : ℕ} {v : ℂ → C2} {B : ℝ} {z : ℂ} (hv : ‖v z‖ ≤ B)
    (ht : 1 / 2 ≤ t v z) : ‖Q k v z‖ ≤ k / 2 * B ^ 3 := by
  have h0 : 0 < t v z := by linarith
  have h1 : (t v z)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h0 (by norm_num)]; linarith
  rw [Q, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (t v z)⁻¹ * ‖G k (v z)‖ ≤ 2 * (k / 4 * B ^ 3) := by
        gcongr
        exact (norm_G_le k (v z)).trans (by gcongr)
    _ = _ := by ring

/-! ## Holomorphic maps -/

lemma _root_.Regularity.DbarOn.congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℝ}
    {u u' f f' : ℂ → V} (h : DbarOn r u f) (hu : EqOn u' u (ball 0 r))
    (hf : EqOn f' f (ball 0 r)) : DbarOn r u' f' := by
  intro φ h1 h2 h3
  have e1 : ∫ z in ball (0 : ℂ) r, dbar φ z • u' z = ∫ z in ball (0 : ℂ) r, dbar φ z • u z :=
    setIntegral_congr_fun measurableSet_ball fun z hz => by simp only [hu hz]
  have e2 : ∫ z in ball (0 : ℂ) r, φ z • f' z = ∫ z in ball (0 : ℂ) r, φ z • f z :=
    setIntegral_congr_fun measurableSet_ball fun z hz => by simp only [hf hz]
  rw [e1, e2]
  exact h φ h1 h2 h3

/-- Entire maps satisfy `∂h/∂z̄ = 0` in `𝒟'(D₁)`. -/
lemma dbarOn_holo {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {h : ℂ → V}
    (hh : ContDiff ℂ 1 h) : DbarOn 1 h fun _ => 0 := by
  refine dbarOn_iff.mpr fun φ hφ hc hs => ?_
  have hR : ContDiff ℝ 1 h := hh.restrict_scalars ℝ
  have hfd : ∀ z e, fderiv ℝ h z e = e • deriv h z := by
    intro z e
    have h1 := ((hh.differentiable one_ne_zero z).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [h1]
    change fderiv ℂ h z e = _
    rw [fderiv_eq_smul_deriv]
  have key := fun e => integral_by_parts hφ hc hs hR.contDiffOn e
  have hDc : ∀ e : ℂ, Integrable fun z => fderiv ℝ φ z e • h z := fun e =>
    (integrable_smul_test (contDiff_fderiv_apply hφ e).continuous
      (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply φ e))
      ((tsupport_fderiv_apply φ e).trans hs) hh.continuous.continuousOn).2.2
  have e1 : ∀ z, dbar φ z • h z = (1 / 2 : ℂ) • (fderiv ℝ φ z 1 • h z +
      I • (fderiv ℝ φ z I • h z)) := by
    intro z; simp only [dbar]; module
  have k1 : ∫ z, fderiv ℝ φ z 1 • h z = -∫ z, φ z • deriv h z := by
    have := key 1
    simp only [hfd, one_smul] at this
    rw [this, neg_neg]
  have k2 : ∫ z, fderiv ℝ φ z I • h z = -(I • ∫ z, φ z • deriv h z) := by
    have h1 := key I
    have h2 : ∫ z, φ z • fderiv ℝ h z I = I • ∫ z, φ z • deriv h z := by
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hfd, smul_comm I]
    rw [← h2, h1, neg_neg]
  have i2 : Integrable fun z => I • (fderiv ℝ φ z I • h z) := (hDc I).smul I
  simp only [e1, smul_zero, integral_zero]
  rw [integral_smul, integral_add (hDc 1) i2, integral_smul, k1, k2, smul_neg,
    smul_smul, Complex.I_mul_I]
  simp

/-- Difference of the operator at two continuous maps. -/
lemma op_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {K : ℂ → ℂ → ℂ}
    (hK : GoodKernel K) {f g : ℂ → V} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContinuousOn g (closedBall 0 1)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    op K f z - op K g z = op K (fun w => f w - g w) z := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hK.cont
  have hint : ∀ {f : ℂ → V}, ContinuousOn f (closedBall 0 1) →
      IntegrableOn (fun w => (K z w / (z - w)) • f w) (ball 0 1) := by
    intro f hf
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
    refine Integrable.mono' ((integrable_inv_norm (C * M)).comp_sub_left z).integrableOn
      (aesm_integrand hK hf hz) ?_
    refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun w hw => ?_)
    have hw' := ball_subset_closedBall hw
    have h1 : z - w ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff] at hz hw' ⊢
      linarith [norm_sub_le z w]
    have h2 : ‖K z w‖ ≤ C := hC (z, w) ⟨hz, hw'⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans h2
    rw [indicator_of_mem h1, norm_smul, norm_div]
    calc ‖K z w‖ / ‖z - w‖ * ‖f w‖ ≤ C / ‖z - w‖ * M := by gcongr; exact hM w hw'
      _ = _ := by ring
  simp only [op]
  rw [← smul_sub, ← integral_sub (hint hf) (hint hg)]
  simp only [smul_sub]

lemma op_sub_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {K : ℂ → ℂ → ℂ}
    (hK : GoodKernel K) {f g h : ℂ → V} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContinuousOn g (closedBall 0 1)) (hh : ContinuousOn h (closedBall 0 1)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    op K (fun w => f w - h w) z - op K (fun w => g w - h w) z =
      op K (fun w => f w - g w) z := by
  rw [op_sub hK (f := fun w => f w - h w) (g := fun w => g w - h w) (hf.sub hh) (hg.sub hh) hz]
  simp only [sub_sub_sub_cancel_right]

/-! ## The functions `f_ζ` -/

/-- The holomorphic function `f_ζ(z) = E(ζ) exp (2 λ ζ̄ (z - ζ))`. -/
def bump (lam : ℝ) (ζ z : ℂ) : ℂ := (E lam ζ : ℂ) * kernel₀ lam z ζ

/-- `|f_ζ(z)| = E(z) e^{-λ|z-ζ|²}`. -/
lemma norm_bump (lam : ℝ) (ζ z : ℂ) :
    ‖bump lam ζ z‖ = E lam z * Real.exp (-lam * ‖z - ζ‖ ^ 2) := by
  rw [bump, norm_mul, Complex.norm_real, Real.norm_of_nonneg (E_pos lam ζ).le, mul_comm,
    norm_kernel₀_mul_E, mul_comm]

lemma norm_bump_le {lam : ℝ} (hl : 0 ≤ lam) (ζ z : ℂ) : ‖bump lam ζ z‖ ≤ E lam z := by
  rw [norm_bump]
  have h1 : Real.exp (-lam * ‖z - ζ‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖z - ζ‖]
  exact mul_le_of_le_one_right (E_pos lam z).le h1

lemma contDiff_bump (lam : ℝ) (ζ : ℂ) : ContDiff ℂ 1 (bump lam ζ) := by
  unfold bump kernel₀
  fun_prop

/-! ## The solutions `v(h)` -/

/-- The base solution `u` with the constants chosen at the beginning of the proof. -/
structure Setup (k : ℕ) (u : ℂ → C2) (B ε₀ lam : ℝ) : Prop where
  sol : IsSolution k u
  ut : ∀ z ∈ closedBall (0 : ℂ) 1, 5 / 8 ≤ t u z
  uB : ∀ z ∈ closedBall (0 : ℂ) 1, 1 + ‖u z‖ ≤ B
  ε0 : 0 < ε₀
  ε1 : ε₀ ≤ 1 / 2
  εB : ε₀ ≤ 1 / (16 * √2 * B)
  lam1 : 1 ≤ lam
  lamB : 10 * k * B ^ 4 / √lam ≤ 1 / 5

/-- `v = v(h)`: the fixed point of `v ↦ u + h + 𝒯⁰(Q_k(v) - Q_k(u))` in the ball `‖v - u‖_E ≤ ε₀`.
It is a solution on `D̄₁`. -/
structure Perturbed (k : ℕ) (u : ℂ → C2) (ε₀ lam : ℝ) (h v : ℂ → C2) : Prop where
  sol : IsSolution k v
  near : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ ε₀ * E lam z
  eq : ∀ z ∈ closedBall (0 : ℂ) 1,
    v z = u z + h z + op (kernel₀ lam) (fun w => Q k v w - Q k u w) z

variable {k : ℕ} {u : ℂ → C2} {B ε₀ lam : ℝ}

namespace Setup

lemma lam0 (S : Setup k u B ε₀ lam) : 0 ≤ lam := by linarith [S.lam1]

lemma B1 (S : Setup k u B ε₀ lam) : 1 ≤ B := by
  have := S.uB 0 (by simp)
  linarith [norm_nonneg (u 0)]

/-- `E ≤ 1`, so the ball `‖v - u‖_E ≤ ε₀` lies in the ball `‖v - u‖_∞ ≤ ε₀`. -/
lemma near_sup (S : Setup k u B ε₀ lam) {v : ℂ → C2}
    (hv : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ ε₀ * E lam z) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ ε₀ := by
  intro z hz
  have hε := S.ε0
  calc ‖v z - u z‖ ≤ ε₀ * E lam z := hv z hz
    _ ≤ ε₀ * 1 := by gcongr; exact E_le_one S.lam0 hz
    _ = ε₀ := mul_one _

lemma bound (S : Setup k u B ε₀ lam) {v : ℂ → C2}
    (hv : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ ε₀ * E lam z) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ B := by
  intro z hz
  have h1 := S.uB z hz
  have h2 := S.near_sup hv z hz
  have h3 : ‖v z‖ ≤ ‖v z - u z‖ + ‖u z‖ := by simpa using norm_add_le (v z - u z) (u z)
  linarith [S.ε1]

/-- `t_v ≥ 1/2` for `‖v - u‖_E ≤ ε₀`. -/
lemma half_le_t (S : Setup k u B ε₀ lam) {v : ℂ → C2} (hc : ContinuousOn v (closedBall 0 1))
    (hv : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ ε₀ * E lam z) :
    ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ t v z := by
  intro z hz
  have hB : 0 < B := by linarith [S.B1]
  have hε := S.ε0
  have hE := (E_pos lam z).le
  have h1 := t_diff hc S.sol.cont S.lam0 hB.le S.ε0.le (S.bound hv)
    (fun z hz => by linarith [S.uB z hz]) hv hz
  have h2 : 2 * √2 * B * ε₀ * E lam z ≤ 1 / 8 := by
    calc 2 * √2 * B * ε₀ * E lam z ≤ 2 * √2 * B * (1 / (16 * √2 * B)) * 1 := by
          gcongr
          exacts [S.εB, E_le_one S.lam0 hz]
      _ = 1 / 8 := by field_simp; norm_num
  have h3 := (abs_le.mp (h1.trans h2)).1
  linarith [S.ut z hz]

lemma continuousOn_Q (S : Setup k u B ε₀ lam) {v : ℂ → C2} (hc : ContinuousOn v (closedBall 0 1))
    (hv : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ ε₀ * E lam z) :
    ContinuousOn (Q k v) (closedBall 0 1) :=
  Regularity.continuousOn_Q hc (S.half_le_t hc hv)

lemma near_self (S : Setup k u B ε₀ lam) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u z‖ ≤ ε₀ * E lam z := by
  intro z _
  rw [sub_self, norm_zero]
  exact mul_nonneg S.ε0.le (E_pos lam z).le

/-- `‖𝒯⁰(Q_k(v) - Q_k(w))‖_E ≤ (1/5) ‖v - w‖_E` on the ball. -/
lemma contraction (S : Setup k u B ε₀ lam) {v w : ℂ → C2} (hvc : ContinuousOn v (closedBall 0 1))
    (hv : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ ε₀ * E lam z)
    (hwc : ContinuousOn w (closedBall 0 1))
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ ε₀ * E lam z) {J : ℝ} (hJ : 0 ≤ J)
    (hvw : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - w z‖ ≤ J * E lam z) (z : ℂ) :
    ‖op (kernel₀ lam) (fun y => Q k v y - Q k w y) z‖ ≤ 1 / 5 * J * E lam z := by
  have hB1 := S.B1
  have h1 := one_scale_pointwise S.lam1 (f := fun y => Q k v y - Q k w y)
    (M := 5 * k * B ^ 4 * J) (by positivity)
    (fun y hy => Q_diff hvc hwc S.lam0 hB1 hJ (S.bound hv) (S.bound hw)
      (S.half_le_t hvc hv) (S.half_le_t hwc hw) hvw hy) z
  refine h1.trans ?_
  have hE := E_pos lam z
  calc 2 / √lam * (5 * k * B ^ 4 * J) * E lam z
      = 10 * k * B ^ 4 / √lam * J * E lam z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right S.lamB hJ) hE.le

/-- Existence of `v(h)`, for holomorphic `h` with `‖h‖_E ≤ ε₀/2`. -/
lemma exists_perturbed (S : Setup k u B ε₀ lam) {h : ℂ → C2} (hh : ContDiff ℂ 1 h)
    (hhE : ∀ z ∈ closedBall (0 : ℂ) 1, ‖h z‖ ≤ ε₀ / 2 * E lam z) :
    ∃ v, Perturbed k u ε₀ lam h v := by
  have hgk := goodKernel_kernel₀ lam
  have hu := S.sol.cont
  have hε := S.ε0
  have hQu := S.continuousOn_Q hu S.near_self
  let T : (ℂ → C2) → ℂ → C2 := fun v z =>
    u z + h z + op (kernel₀ lam) (fun w => Q k v w - Q k u w) z
  obtain ⟨v, hvc, hvb, hvT⟩ := fixed_point (wt := E lam) (S := T) (v₀ := u) (q := 1 / 5) (r := ε₀)
    (fun z hz => ⟨(E_pos lam z).le, E_le_one S.lam0 hz⟩) hu (by norm_num) (by norm_num) hε.le
    (by
      intro v hvc hv
      refine ⟨(hu.add hh.continuous.continuousOn).add
        (op_continuousOn hgk ((S.continuousOn_Q hvc hv).sub hQu)), fun z hz => ?_⟩
      have h1 := S.contraction hvc hv hu S.near_self hε.le hv z
      have hE := E_pos lam z
      have h3 : T v z - u z = h z + op (kernel₀ lam) (fun w => Q k v w - Q k u w) z := by
        simp only [T]; abel
      rw [h3]
      refine (norm_add_le _ _).trans ((add_le_add (hhE z hz) h1).trans ?_)
      nlinarith [mul_pos hε hE])
    (by
      intro v w hvc hv hwc hw J hJ hvw z hz
      have h1 : T v z - T w z = op (kernel₀ lam) (fun y => Q k v y - Q k w y) z := by
        have h2 := op_sub_sub hgk (S.continuousOn_Q hvc hv) (S.continuousOn_Q hwc hw) hQu hz
        simp only [T]
        rw [← h2]; abel
      rw [h1]
      exact S.contraction hvc hv hwc hw hJ hvw z)
  have ht := S.half_le_t hvc hvb
  have hQ := S.continuousOn_Q hvc hvb
  refine ⟨v, ⟨hvc, fun z hz => by linarith [ht z hz], ?_⟩, hvb, fun z hz => (hvT z hz).symm⟩
  -- the equation `∂̄v = ∂̄u + ∂̄h + Q_k(v) - Q_k(u) = Q_k(v)`
  have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hd := hQ.sub hQu
  have e1 : DbarOn 1 u (Q k u) := S.sol.eq
  have e2 : DbarOn 1 h fun _ => 0 := dbarOn_holo hh
  have e3 : DbarOn 1 (op (kernel₀ lam) fun w => Q k v w - Q k u w) fun w => Q k v w - Q k u w :=
    op_dbarEq hgk hd
  have e4 := (e1.add e2 (hu.mono hsub) hh.continuous.continuousOn (hQu.mono hsub)
    continuousOn_const).add e3 ((hu.mono hsub).add hh.continuous.continuousOn)
    ((op_continuousOn hgk hd).mono hsub) ((hQu.mono hsub).add continuousOn_const) (hd.mono hsub)
  refine (dbarOn_one _ _).mp (e4.congr (fun z hz => (hvT z (hsub hz)).symm) fun z _ => ?_)
  simp only [add_zero]; abel

/-- **The stability estimates (4.1).** -/
lemma stability (S : Setup k u B ε₀ lam) {h h' v v' : ℂ → C2} (hv : Perturbed k u ε₀ lam h v)
    (hv' : Perturbed k u ε₀ lam h' v') {J : ℝ}
    (hJ : ∀ z ∈ closedBall (0 : ℂ) 1, ‖h z - h' z‖ ≤ J * E lam z) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - v' z‖ ≤ 5 / 4 * J * E lam z ∧
      ‖v z - v' z - (h z - h' z)‖ ≤ 1 / 4 * J * E lam z := by
  have hE : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < E lam z := fun z _ => E_pos lam z
  have hQu := S.continuousOn_Q S.sol.cont S.near_self
  have hQv := S.continuousOn_Q hv.sol.cont hv.near
  have hQv' := S.continuousOn_Q hv'.sol.cont hv'.near
  set D := wnorm (E lam) fun z => v z - v' z with hD
  have hD0 : 0 ≤ D := wnorm_nonneg hE _
  have hDle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - v' z‖ ≤ D * E lam z := fun z hz =>
    le_wnorm (continuous_E lam).continuousOn hE (hv.sol.cont.sub hv'.sol.cont) hz
  have hid : ∀ z ∈ closedBall (0 : ℂ) 1, v z - v' z - (h z - h' z) =
      op (kernel₀ lam) (fun y => Q k v y - Q k v' y) z := by
    intro z hz
    have h2 := op_sub_sub (goodKernel_kernel₀ lam) hQv hQv' hQu hz
    rw [← h2]
    nth_rewrite 1 [hv.eq z hz, hv'.eq z hz]
    abel
  have hop : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - v' z - (h z - h' z)‖ ≤ 1 / 5 * D * E lam z := by
    intro z hz
    rw [hid z hz]
    exact S.contraction hv.sol.cont hv.near hv'.sol.cont hv'.near hD0 hDle z
  have hDJ : D ≤ J + 1 / 5 * D := by
    refine wnorm_le hE fun z hz => ?_
    have h1 : ‖v z - v' z‖ ≤ ‖h z - h' z‖ + ‖v z - v' z - (h z - h' z)‖ := by
      have := norm_add_le (h z - h' z) (v z - v' z - (h z - h' z))
      rwa [add_sub_cancel] at this
    rw [add_mul]
    exact h1.trans (add_le_add (hJ z hz) (hop z hz))
  intro z hz
  have hEz := hE z hz
  constructor
  · refine (hDle z hz).trans ?_
    gcongr; linarith
  · refine (hop z hz).trans ?_
    gcongr ?_ * _; linarith

/-- **The separation estimate (4.2)**: `|v_p(z) - v_{p'}(z)| ≥ ¼ e^{-λ} |p - p'|` where
`e^{-λ|z-ζ|²} ≥ ½`. -/
lemma separation (S : Setup k u B ε₀ lam) {h v w : ℂ → C2} {ζ : ℂ} {p p' : C2}
    (hv : Perturbed k u ε₀ lam (fun z => h z + bump lam ζ z • p) v)
    (hw : Perturbed k u ε₀ lam (fun z => h z + bump lam ζ z • p') w)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (hzζ : 1 / 2 ≤ Real.exp (-lam * ‖z - ζ‖ ^ 2)) :
    1 / 4 * Real.exp (-lam) * ‖p - p'‖ ≤ ‖v z - w z‖ := by
  have hdiff : ∀ z, h z + bump lam ζ z • p - (h z + bump lam ζ z • p') =
      bump lam ζ z • (p - p') := fun z => by rw [smul_sub]; abel
  have h1 := (S.stability hv hw (J := ‖p - p'‖) (fun z _ => by
    rw [hdiff, norm_smul, mul_comm]
    gcongr
    exact norm_bump_le S.lam0 ζ z) z hz).2
  rw [hdiff] at h1
  have hEz := E_pos lam z
  have h2 : 1 / 2 * E lam z * ‖p - p'‖ ≤ ‖bump lam ζ z • (p - p')‖ := by
    rw [norm_smul, norm_bump, mul_comm (1 / 2 : ℝ)]; gcongr
  have h3 : ‖bump lam ζ z • (p - p')‖ ≤ ‖v z - w z‖ + ‖v z - w z - bump lam ζ z • (p - p')‖ := by
    have := norm_sub_le (v z - w z) (v z - w z - bump lam ζ z • (p - p'))
    rwa [sub_sub_cancel] at this
  have h5 : 1 / 4 * Real.exp (-lam) * ‖p - p'‖ ≤ 1 / 4 * E lam z * ‖p - p'‖ := by
    gcongr; exact exp_le_E S.lam0 z
  nlinarith

end Setup

/-! ## Choosing the parameters `p_j` -/

/-- The image of a planar set under a `3/4`-Hölder map into `ℂ² = ℝ⁴` has dimension at most
`8/3 < 4`, so its complement is dense. -/
lemma dense_compl_holder_image {Z : Set ℂ} {Θ : ℂ → C2} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ Z, ∀ z' ∈ Z, ‖Θ z - Θ z'‖ ≤ C * ‖z - z'‖ ^ (3 / 4 : ℝ)) :
    Dense (Θ '' Z)ᶜ := by
  have hH : HolderOnWith ⟨C, hC⟩ (3 / 4) Θ Z := by
    intro z hz z' hz'
    have h1 := h z hz z' hz'
    rw [← dist_eq_norm, ← dist_eq_norm] at h1
    rw [edist_dist, edist_dist]
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
    rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
    congr 1
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hC]
    rfl
  have h1 : dimH (Θ '' Z) ≤ dimH Z / ((3 / 4 : ℝ≥0) : ℝ≥0∞) := hH.dimH_image_le (by norm_num)
  have h2 : dimH Z ≤ 2 := by
    refine (dimH_mono (subset_univ Z)).trans_eq ?_
    rw [Real.dimH_univ_eq_finrank ℂ, Complex.finrank_real_complex]
    norm_num
  have h3 : Module.finrank ℝ C2 = 4 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  refine dense_compl_of_dimH_lt_finrank ?_
  rw [h3]
  refine (h1.trans (ENNReal.div_le_div_right h2 _)).trans_lt ?_
  rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp))]
  norm_cast
  rw [← NNReal.coe_lt_coe]
  norm_num


namespace Setup

/-- **The choice of `p_j`.** Let `v₀ = v(h)` have no zeros on the compact set `Y`. Then there is an
arbitrarily small `p` such that `v(h + f_ζ p)` has no zeros on `Y` and none at the points of `D̄_R`
with `e^{-λ|z-ζ|²} ≥ ½`. -/
lemma step (S : Setup k u B ε₀ lam) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {h v₀ : ℂ → C2}
    (hh : ContDiff ℂ 1 h) {a s₀ : ℝ} (hs₀ : 0 < s₀) (has : a + s₀ ≤ ε₀ / 2)
    (hha : ∀ z ∈ closedBall (0 : ℂ) 1, ‖h z‖ ≤ a * E lam z) (hv₀ : Perturbed k u ε₀ lam h v₀)
    {Y : Set ℂ} (hY : IsCompact Y) (hYR : Y ⊆ closedBall 0 R) (hY0 : ∀ z ∈ Y, v₀ z ≠ 0) (ζ : ℂ) :
    ∃ (p : C2) (v : ℂ → C2), ‖p‖ ≤ s₀ ∧
      Perturbed k u ε₀ lam (fun z => h z + bump lam ζ z • p) v ∧ (∀ z ∈ Y, v z ≠ 0) ∧
        ∀ z ∈ closedBall (0 : ℂ) R, 1 / 2 ≤ Real.exp (-lam * ‖z - ζ‖ ^ 2) → v z ≠ 0 := by
  have hl := S.lam0
  have hB1 := S.B1
  have hsubR : closedBall (0 : ℂ) R ⊆ closedBall 0 1 := closedBall_subset_closedBall hR1.le
  -- `|v₀| ≥ μ > 0` on `Y`
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ Y, μ ≤ ‖v₀ z‖ := by
    rcases Y.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hY.exists_isMinOn hne
        ((hv₀.sol.cont.mono (hYR.trans hsubR)).norm)
      exact ⟨‖v₀ z₀‖, norm_pos_iff.mpr (hY0 z₀ hz₀), fun z hz => hmin hz⟩
  -- the radius `s` of the parameter ball `Π_s`
  set s := min s₀ (μ / 2) with hs
  have hs0 : 0 < s := lt_min hs₀ (by positivity)
  have hss₀ : s ≤ s₀ := min_le_left _ _
  have hsμ : s ≤ μ / 2 := min_le_right _ _
  have hbs : ∀ p : C2, ContDiff ℂ 1 fun z => h z + bump lam ζ z • p := fun p =>
    hh.add ((contDiff_bump lam ζ).smul contDiff_const)
  have H : ∀ p : C2, ‖p‖ ≤ s → ∃ v, Perturbed k u ε₀ lam (fun z => h z + bump lam ζ z • p) v := by
    intro p hp
    refine S.exists_perturbed (hbs p) fun z hz => ?_
    have hE := E_pos lam z
    have h1 : ‖bump lam ζ z • p‖ ≤ E lam z * s := by
      rw [norm_smul]; gcongr; exact norm_bump_le hl ζ z
    calc ‖h z + bump lam ζ z • p‖ ≤ a * E lam z + E lam z * s :=
          (norm_add_le _ _).trans (add_le_add (hha z hz) h1)
      _ = (a + s) * E lam z := by ring
      _ ≤ ε₀ / 2 * E lam z := by gcongr; linarith
  choose! V hV using H
  -- `v_p` has no zeros on `Y`
  have hVY : ∀ p : C2, ‖p‖ ≤ s → ∀ z ∈ Y, V p z ≠ 0 := by
    intro p hp z hz h0
    have hz1 := hsubR (hYR hz)
    have h1 := (S.stability (hV p hp) hv₀ (J := ‖p‖) (fun z _ => by
      rw [add_sub_cancel_left, norm_smul, mul_comm]
      gcongr
      exact norm_bump_le hl ζ z) z hz1).1
    rw [h0, zero_sub, norm_neg] at h1
    have h2 : 5 / 4 * ‖p‖ * E lam z ≤ 5 / 4 * (μ / 2) * 1 := by
      have := E_pos lam z
      gcongr
      exacts [hp.trans hsμ, E_le_one hl hz1]
    linarith [hμ z hz]
  -- the Hölder estimate (4.3), uniform in `p`, from Lemma 8(a) with `r = (1 + R)/2`
  obtain ⟨C, hC, H7⟩ := holder_estimate (V := C2) (R := R) (r := (1 + R) / 2) hR0 (by linarith)
    (by linarith)
  set CR := C * (B + k / 2 * B ^ 3) with hCR
  have hCR0 : 0 ≤ CR := by positivity
  have hball : ball (0 : ℂ) ((1 + R) / 2) ⊆ closedBall 0 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hHol : ∀ p : C2, ‖p‖ ≤ s → ∀ z ∈ closedBall (0 : ℂ) R, ∀ z' ∈ closedBall (0 : ℂ) R,
      ‖V p z - V p z'‖ ≤ CR * ‖z - z'‖ ^ (3 / 4 : ℝ) := by
    intro p hp
    have hc := (hV p hp).sol.cont
    have ht := S.half_le_t hc (hV p hp).near
    have hb := S.bound (hV p hp).near
    refine H7 (V p) (Q k (V p)) (hc.mono hball)
      ((S.continuousOn_Q hc (hV p hp).near).mono hball)
      (DbarOn.mono ((dbarOn_one _ _).mpr (hV p hp).sol.eq) (by linarith)) _ _
      (fun z hz => hb z (hball hz)) fun z hz => norm_Q_le (hb z (hball hz)) (ht z (hball hz))
  -- the set `S` of zeros on `K_j`, and the parameter `Θ(z)`
  let Z : Set ℂ := {z | z ∈ closedBall (0 : ℂ) R ∧ 1 / 2 ≤ Real.exp (-lam * ‖z - ζ‖ ^ 2) ∧
    ∃ p : C2, ‖p‖ ≤ s ∧ V p z = 0}
  have hZ : ∀ z ∈ Z, ∃ p : C2, ‖p‖ ≤ s ∧ V p z = 0 := fun z hz => hz.2.2
  choose! Θ hΘ1 hΘ2 using hZ
  have hsep : ∀ z ∈ Z, ∀ p p' : C2, ‖p‖ ≤ s → ‖p'‖ ≤ s →
      1 / 4 * Real.exp (-lam) * ‖p - p'‖ ≤ ‖V p z - V p' z‖ := fun z hz p p' hp hp' =>
    S.separation (hV p hp) (hV p' hp') (hsubR hz.1) hz.2.1
  have hexp : 0 < Real.exp (-lam) := Real.exp_pos _
  have hΘ : ∀ z ∈ Z, ∀ z' ∈ Z,
      ‖Θ z - Θ z'‖ ≤ 4 * (Real.exp (-lam))⁻¹ * CR * ‖z - z'‖ ^ (3 / 4 : ℝ) := by
    intro z hz z' hz'
    have h1 := hsep z hz (Θ z) (Θ z') (hΘ1 z hz) (hΘ1 z' hz')
    have h2 := hHol (Θ z') (hΘ1 z' hz') z hz.1 z' hz'.1
    rw [hΘ2 z hz, zero_sub, norm_neg] at h1
    rw [hΘ2 z' hz', sub_zero] at h2
    have h3 := h1.trans h2
    calc ‖Θ z - Θ z'‖
        = 4 * (Real.exp (-lam))⁻¹ * (1 / 4 * Real.exp (-lam) * ‖Θ z - Θ z'‖) := by field_simp
      _ ≤ 4 * (Real.exp (-lam))⁻¹ * (CR * ‖z - z'‖ ^ (3 / 4 : ℝ)) := by gcongr
      _ = _ := by ring
  -- a parameter outside `Θ(S)`
  obtain ⟨p, hpb, hpΘ⟩ := (dense_compl_holder_image (by positivity) hΘ).exists_mem_open
    isOpen_ball (nonempty_ball.mpr hs0 : (ball (0 : C2) s).Nonempty)
    |>.imp fun _ h => h.symm
  have hp : ‖p‖ ≤ s := (mem_ball_zero_iff.mp hpb).le
  refine ⟨p, V p, hp.trans hss₀, hV p hp, hVY p hp, fun z hz hzζ h0 => ?_⟩
  have hzZ : z ∈ Z := ⟨hz, hzζ, p, hp, h0⟩
  refine hpΘ ⟨z, hzZ, ?_⟩
  have h1 := hsep z hzZ (Θ z) p (hΘ1 z hzZ) hp
  rw [hΘ2 z hzZ, h0, sub_self, norm_zero] at h1
  have h2 : ‖Θ z - p‖ = 0 := by
    have : 0 < 1 / 4 * Real.exp (-lam) := by positivity
    nlinarith [norm_nonneg (Θ z - p)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

/-- Removing the zeros on `K_1, …, K_J` one set at a time. The centres `ζ_j` are the elements of `T`,
and `s₀` is the bound `ε₀ / (2J)` for the `|p_j|`. -/
lemma remove (S : Setup k u B ε₀ lam) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (T : Finset ℂ) (hT : T.card * s₀ ≤ ε₀ / 2) :
    ∃ h v : ℂ → C2, ContDiff ℂ 1 h ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖h z‖ ≤ T.card * s₀ * E lam z) ∧ Perturbed k u ε₀ lam h v ∧
      ∀ z ∈ closedBall (0 : ℂ) R, (∃ ζ ∈ T, 1 / 2 ≤ Real.exp (-lam * ‖z - ζ‖ ^ 2)) → v z ≠ 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, u, contDiff_const, by simp, ⟨S.sol, S.near_self, fun z _ => ?_⟩, by simp⟩
    simp [op]
  | insert ζ T hζ ih =>
    rw [Finset.card_insert_of_notMem hζ] at hT
    push_cast at hT
    obtain ⟨h, v₀, hh, hha, hv₀, hv0⟩ := ih (by nlinarith)
    set Y : Set ℂ := closedBall (0 : ℂ) R ∩
      ⋃ ζ ∈ T, {z | 1 / 2 ≤ Real.exp (-lam * ‖z - ζ‖ ^ 2)} with hY
    have hYc : IsCompact Y := by
      refine (isCompact_closedBall _ _).inter_right (T.finite_toSet.isClosed_biUnion fun ζ _ => ?_)
      exact isClosed_le continuous_const (by fun_prop)
    obtain ⟨p, v, hp, hv, hvY, hvζ⟩ := S.step hR0 hR1 hh hs₀ (a := T.card * s₀) (by linarith) hha hv₀
      hYc inter_subset_left (fun z hz => hv0 z hz.1 (by simpa using hz.2)) ζ
    refine ⟨fun z => h z + bump lam ζ z • p, v, hh.add ((contDiff_bump lam ζ).smul contDiff_const),
      fun z hz => ?_, hv, fun z hz hzT => ?_⟩
    · rw [Finset.card_insert_of_notMem hζ]
      have hE := E_pos lam z
      have h1 : ‖bump lam ζ z • p‖ ≤ E lam z * s₀ := by
        rw [norm_smul]; gcongr; exact norm_bump_le S.lam0 ζ z
      push_cast
      calc _ ≤ T.card * s₀ * E lam z + E lam z * s₀ :=
            (norm_add_le _ _).trans (add_le_add (hha z hz) h1)
        _ = _ := by ring
    · obtain ⟨ξ, hξ, hzξ⟩ := hzT
      rcases Finset.mem_insert.mp hξ with rfl | hξT
      · exact hvζ z hz hzξ
      · exact hvY z ⟨hz, mem_iUnion₂.mpr ⟨ξ, hξT, hzξ⟩⟩

end Setup

/-- The constants `B`, `ε₀`, `λ` exist for every solution with `t_u ≥ 5/8`. -/
lemma exists_setup (hu : IsSolution k u) (ht : ∀ z ∈ closedBall (0 : ℂ) 1, 5 / 8 ≤ t u z) {η : ℝ}
    (hη : 0 < η) : ∃ B ε₀ lam, Setup k u B ε₀ lam ∧ ε₀ ≤ η / 2 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hu.cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  set B := 1 + M with hB
  have hB0 : 0 < B := by positivity
  set lam := max 1 ((50 * k * B ^ 4) ^ 2) with hlam
  have hl1 : 1 ≤ lam := le_max_left _ _
  have hs : 50 * k * B ^ 4 ≤ √lam := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    exact le_max_right _ _
  have hs0 : 0 < √lam := Real.sqrt_pos.mpr (by linarith)
  refine ⟨B, min (min (1 / 2) (η / 2)) (1 / (16 * √2 * B)), lam, ⟨hu, ht, fun z hz => by
    linarith [hM z hz], lt_min (lt_min (by norm_num) (by positivity)) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), min_le_right _ _, hl1, ?_⟩,
    (min_le_left _ _).trans (min_le_right _ _)⟩
  rw [div_le_iff₀ hs0]
  linarith

/-- **Lemma 11** (zero removal). The bound `‖v - u‖_∞ < η` is stated as `|v - u| ≤ η'` on `D̄₁` for
some `η' < η`. -/
theorem lemma11 (k : ℕ) (u : ℂ → C2) (hu : IsSolution k u)
    (ht : ∀ z ∈ closedBall (0 : ℂ) 1, 5 / 8 ≤ t u z) (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ v, IsSolution k v ∧ (∃ η' < η, ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ η') ∧
      ∀ z ∈ closedBall (0 : ℂ) R, v z ≠ 0 := by
  obtain ⟨B, ε₀, lam, S, hεη⟩ := exists_setup hu ht hη
  have hl0 : 0 < lam := by linarith [S.lam1]
  have hε := S.ε0
  -- finitely many sets `K_j = {z ∈ D̄_R : e^{-λ|z-ζ_j|²} ≥ ½}` cover `D̄_R`
  set δ := √(1 / (2 * lam)) with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨T, -, hTf, hT⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) R) hδ0
  have hcov : ∀ z ∈ closedBall (0 : ℂ) R,
      ∃ ζ ∈ hTf.toFinset, 1 / 2 ≤ Real.exp (-lam * ‖z - ζ‖ ^ 2) := by
    intro z hz
    obtain ⟨ζ, hζ, hzζ⟩ := mem_iUnion₂.mp (hT hz)
    refine ⟨ζ, hTf.mem_toFinset.mpr hζ, ?_⟩
    rw [mem_ball, dist_eq_norm] at hzζ
    have h1 : ‖z - ζ‖ ^ 2 ≤ 1 / (2 * lam) := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 1 / (2 * lam))]
      exact pow_le_pow_left₀ (norm_nonneg _) hzζ.le 2
    have h2 : lam * ‖z - ζ‖ ^ 2 ≤ 1 / 2 := by
      calc lam * ‖z - ζ‖ ^ 2 ≤ lam * (1 / (2 * lam)) := by gcongr
        _ = 1 / 2 := by field_simp
    have h3 := Real.add_one_le_exp (-lam * ‖z - ζ‖ ^ 2)
    linarith
  -- the number `J` of the sets
  obtain ⟨ζ₀, hζ₀, -⟩ := hcov 0 (by simpa using hR0.le)
  have hJ : (0 : ℝ) < hTf.toFinset.card := by exact_mod_cast Finset.card_pos.mpr ⟨ζ₀, hζ₀⟩
  obtain ⟨h, v, -, -, hv, hv0⟩ := S.remove hR0 hR1 (s₀ := ε₀ / (2 * hTf.toFinset.card))
    (by positivity) hTf.toFinset (by field_simp; exact le_rfl)
  exact ⟨v, hv.sol, ⟨ε₀, by linarith, S.near_sup hv.near⟩, fun z hz => hv0 z hz (hcov z hz)⟩

end ZeroRemoval

#print axioms ZeroRemoval.lemma11
