/-
Lemma 13 of "Calabi's Conjectures for Hypersurfaces":
the polynomial boundary wave `P_N`.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last line prints the axioms used.

Dictionary (paper ↔ this file)
  F, X_u                        ↔ `Spinor.F`, `Spinor.X u` (from `Lemma7.lean`)
  σ ∈ C(𝕊¹, ℂ²), |σ| ≡ 1        ↔ `σ : ℝ → ℂ²`, continuous, `2π`-periodic, `‖σ θ‖ = 1`
  P_N (a ℂ²-valued polynomial)  ↔ `polyMap P` with `P : Fin 2 → ℂ[X]`
  z = r e^{iθ} ∈ D̄₁             ↔ `r * cexp (θ * I)` with `r ∈ Icc 0 1`
  r^{2N+1}/(2N+1) Re (e^{i(2N+1)θ} F(σ(θ)))  ↔ `Y N σ r θ`

The main statement is `BoundaryWave.lemma13` at the end of the file. The proof follows the paper.
Three details differ: the two components of `σ` are approximated separately, each up to `δ/12`; `C_σ`
contains a Lipschitz constant of `q` on `D̄₁` in place of `sup |q'|`; and the maximum principle is applied to
the norm of `q` directly (Mathlib), not to `⟨q, e⟩_ℂ` for unit vectors `e`.
-/
import Lemma7
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open Set Metric Filter Topology Complex MeasureTheory
open Polynomial hiding X C
open Spinor hiding X
open scoped Real

noncomputable section

namespace BoundaryWave

/-! ## Definitions -/

/-- The map `ℂ → ℂ²` given by a pair of polynomials. -/
def polyMap (P : Fin 2 → ℂ[X]) (z : ℂ) : C2 := WithLp.toLp 2 fun i => (P i).eval z

/-- `Y_N(r e^{iθ}) = r^{2N+1}/(2N+1) Re (e^{i(2N+1)θ} F(σ(θ)))`. -/
def Y (N : ℕ) (σ : ℝ → C2) (r θ : ℝ) : R3 :=
  (r ^ (2 * N + 1) / (2 * N + 1)) • reVec (cexp ((2 * N + 1) * θ * I) • F (σ θ))

/-! ## Homogeneity -/

lemma F_smul (c : ℂ) (v : C2) : F (c • v) = c ^ 2 • F v := by
  ext j
  fin_cases j <;> simp [F] <;> ring

lemma reVec_real_smul (c : ℝ) (v : C3) : reVec ((c : ℂ) • v) = c • reVec v := by
  ext j; simp [reVec]

/-! ## Density of trigonometric polynomials -/

/-- A continuous `2π`-periodic function is approximated, after multiplication by `e^{imθ}`, by a
polynomial in `e^{iθ}`, for every large `m`. -/
lemma trig_approx {g : ℝ → ℂ} (hg : Continuous g) (hp : Function.Periodic g (2 * π)) {ε : ℝ}
    (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ q : ℂ[X], ∀ θ : ℝ,
      ‖q.eval (cexp (θ * I)) - cexp (m * θ * I) * g θ‖ ≤ ε := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  -- exact statement on the span of the characters
  have key : ∀ h ∈ Submodule.span ℂ (range (@AddCircle.fourier (2 * π))),
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ q : ℂ[X], ∀ θ : ℝ,
        q.eval (cexp (θ * I)) = cexp (m * θ * I) * h (θ : AddCircle (2 * π)) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      refine ⟨n.natAbs, fun m hm => ⟨Polynomial.X ^ (n + m).toNat, fun θ => ?_⟩⟩
      have hnn : 0 ≤ n + m := by omega
      have hcast : (((n + m).toNat : ℕ) : ℂ) = (n : ℂ) + m := by
        have : (((n + m).toNat : ℤ) : ℂ) = ((n + m : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg hnn]
        push_cast at this
        exact_mod_cast this
      rw [AddCircle.fourier_coe_apply, eval_pow, eval_X, ← Complex.exp_natCast_mul, ← Complex.exp_add, hcast]
      congr 1
      push_cast
      field_simp
      ring
    | zero => exact ⟨0, fun m _ => ⟨0, fun θ => by simp⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨m₁, h₁⟩ := hx
      obtain ⟨m₂, h₂⟩ := hy
      refine ⟨max m₁ m₂, fun m hm => ?_⟩
      obtain ⟨q₁, hq₁⟩ := h₁ m (le_of_max_le_left hm)
      obtain ⟨q₂, hq₂⟩ := h₂ m (le_of_max_le_right hm)
      refine ⟨q₁ + q₂, fun θ => ?_⟩
      rw [eval_add, hq₁, hq₂, add_apply]; ring
    | smul c x _ hx =>
      obtain ⟨m₁, h₁⟩ := hx
      refine ⟨m₁, fun m hm => ?_⟩
      obtain ⟨q₁, hq₁⟩ := h₁ m hm
      refine ⟨Polynomial.C c * q₁, fun θ => ?_⟩
      rw [eval_mul, eval_C, hq₁, smul_apply, smul_eq_mul]; ring
  -- `g` as a continuous function on the circle
  let G : C(AddCircle (2 * π), ℂ) := ⟨hp.lift, hg.quotient_liftOn' _⟩
  have hG : ∀ θ : ℝ, G (θ : AddCircle (2 * π)) = g θ := fun θ => rfl
  have hmem : G ∈ closure (Submodule.span ℂ (range (@AddCircle.fourier (2 * π))) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, AddCircle.span_fourier_closure_eq_top]; trivial
  obtain ⟨h, hh, hd⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨m₀, hm₀⟩ := key h hh
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨q, hq⟩ := hm₀ m hm
  refine ⟨q, fun θ => ?_⟩
  have hn : ‖cexp (m * θ * I)‖ = 1 := by
    have : (m * θ * I : ℂ) = ((m * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hq, ← mul_sub, norm_mul, hn, one_mul, ← hG, ← dist_eq_norm, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist _).trans hd.le

/-! ## Polynomial maps -/

lemma continuous_polyMap (P : Fin 2 → ℂ[X]) : Continuous (polyMap P) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (P i).continuous)

lemma differentiable_polyMap (P : Fin 2 → ℂ[X]) : Differentiable ℂ (polyMap P) := by
  rw [differentiable_euclidean]
  exact fun i => (P i).differentiable

lemma lipschitz_of_deriv {f f' : ℂ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
      ‖f z - f w‖ ≤ K * ‖z - w‖ := by
  obtain ⟨K, hK⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf'.continuousOn
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  refine ⟨K, (norm_nonneg _).trans (hK 0 h0), fun z hz w hw => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hf x).hasDerivWithinAt) hK (convex_closedBall (0 : ℂ) 1) hw hz

lemma poly_lipschitz (q : ℂ[X]) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    ∀ w ∈ closedBall (0 : ℂ) 1, ‖q.eval z - q.eval w‖ ≤ K * ‖z - w‖ :=
  lipschitz_of_deriv (fun x => q.hasDerivAt x) q.derivative.continuous

lemma norm_C2_le (u : C2) : ‖u‖ ≤ ‖u 0‖ + ‖u 1‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [normSq_C2]
  nlinarith [mul_nonneg (norm_nonneg (u 0)) (norm_nonneg (u 1))]

lemma polyMap_lipschitz (P : Fin 2 → ℂ[X]) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
    ∀ w ∈ closedBall (0 : ℂ) 1, ‖polyMap P z - polyMap P w‖ ≤ K * ‖z - w‖ := by
  obtain ⟨K₀, h₀, hK₀⟩ := poly_lipschitz (P 0)
  obtain ⟨K₁, h₁, hK₁⟩ := poly_lipschitz (P 1)
  refine ⟨K₀ + K₁, by positivity, fun z hz w hw => ?_⟩
  refine (norm_C2_le _).trans ?_
  have e₀ := hK₀ z hz w hw
  have e₁ := hK₁ z hz w hw
  simp only [polyMap, PiLp.sub_apply]
  linarith

/-- Maximum principle for a polynomial map on the unit disk. -/
lemma polyMap_le_of_circle (P : Fin 2 → ℂ[X]) {M : ℝ}
    (h : ∀ θ : ℝ, ‖polyMap P (cexp (θ * I))‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖polyMap P z‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    (differentiable_polyMap P).diffContOnCl (fun w hw => ?_) (by
      rwa [closure_ball _ one_ne_zero])
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
  have := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul] at this
  rw [← this]
  exact h _

/-! ## An elementary integral -/

/-- The majorant `3 tᴺ (δ/6 + C (1 - t))` from the proof of (c). -/
def maj (N : ℕ) (δ C t : ℝ) : ℝ := 3 * t ^ N * (δ / 6 + C * (1 - t))

lemma continuous_maj (N : ℕ) (δ C : ℝ) : Continuous (maj N δ C) := by unfold maj; fun_prop

lemma integral_maj_le {N : ℕ} (hN : 0 < N) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hNC : 6 * C ≤ δ * N) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ t in (0 : ℝ)..r, maj N δ C t ≤ δ / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmono : ∫ t in (0 : ℝ)..r, maj N δ C t ≤ ∫ t in (0 : ℝ)..1, maj N δ C t := by
    refine intervalIntegral.integral_mono_interval le_rfl hr0 hr1 ?_
      ((continuous_maj N δ C).intervalIntegrable _ _)
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have h1 : 0 ≤ 1 - t := by linarith [ht.2]
    have h2 := ht.1
    simp only [Pi.zero_apply, maj]
    positivity
  have hval : ∫ t in (0 : ℝ)..1, maj N δ C t =
      (δ / 2 + 3 * C) * (1 / (N + 1)) - 3 * C * (1 / (N + 2)) := by
    have e : ∀ t, maj N δ C t = (δ / 2 + 3 * C) * t ^ N - 3 * C * t ^ (N + 1) := by
      intro t; unfold maj; ring
    simp only [e]
    have i1 : Continuous fun t : ℝ => (δ / 2 + 3 * C) * t ^ N := by fun_prop
    have i2 : Continuous fun t : ℝ => 3 * C * t ^ (N + 1) := by fun_prop
    rw [intervalIntegral.integral_sub (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
      integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  refine hmono.trans (hval.trans_le ?_)
  have h1 : (δ / 2 + 3 * C) * (1 / (N + 1)) - 3 * C * (1 / ((N : ℝ) + 2)) =
      δ / 2 * (1 / (N + 1)) + 3 * C * (1 / ((N + 1) * (N + 2))) := by field_simp; ring
  have h2 : (1 : ℝ) / (N + 1) ≤ 1 / N := by gcongr; linarith
  have h3 : (1 : ℝ) / ((N + 1) * (N + 2)) ≤ 1 / (N * N) := by gcongr <;> linarith
  have h4 : 3 * C * (1 / ((N : ℝ) * N)) ≤ δ / 2 * (1 / N) := by
    rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hN0]
    nlinarith [mul_le_mul_of_nonneg_right hNC hN0.le]
  rw [h1]
  calc δ / 2 * (1 / (N + 1)) + 3 * C * (1 / (((N : ℝ) + 1) * (N + 2)))
      ≤ δ / 2 * (1 / N) + 3 * C * (1 / ((N : ℝ) * N)) := by gcongr
    _ ≤ δ / 2 * (1 / N) + δ / 2 * (1 / N) := by gcongr
    _ = δ / N := by ring

/-- `Y_N` as a radial integral: `∫₀¹ z (sz)^{2N} v ds = r^{2N+1}/(2N+1) e^{i(2N+1)θ} v`. -/
lemma integral_wave (N : ℕ) (z : ℂ) (v : C3) {r θ : ℝ} (hz : z = r * cexp (θ * I)) :
    ∫ s in (0 : ℝ)..1, z • ((s : ℂ) * z) ^ (2 * N) • v =
      ((r ^ (2 * N + 1) / (2 * N + 1) : ℝ) : ℂ) • cexp ((2 * N + 1) * θ * I) • v := by
  have e1 : ∀ s : ℝ, z • ((s : ℂ) * z) ^ (2 * N) • v =
      ((s ^ (2 * N) : ℝ) : ℂ) • (z ^ (2 * N + 1) • v) := by
    intro s; simp only [smul_smul]; congr 1; push_cast; ring
  have e2 : z ^ (2 * N + 1) = ((r ^ (2 * N + 1) : ℝ) : ℂ) * cexp ((2 * N + 1) * θ * I) := by
    rw [hz, mul_pow, ← Complex.exp_natCast_mul]; push_cast; congr 2; ring
  simp only [e1]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal, integral_pow, e2,
    smul_smul, smul_smul]
  congr 1
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  ring

/-- From the pointwise comparison along the radius to the bound (c). -/
lemma norm_X_sub_Y_le {u : ℂ → C2} (hu : Continuous u) {N : ℕ} (hN : 0 < N) {σ : ℝ → C2}
    {δ C r θ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hNC : 6 * C ≤ δ * N) (hr : r ∈ Icc (0 : ℝ) 1)
    (hpt : ∀ t ∈ Icc (0 : ℝ) 1, ‖F (u (t * cexp (θ * I))) -
      ((t : ℂ) * cexp (θ * I)) ^ (2 * N) • F (σ θ)‖ ≤ maj N δ C t) :
    ‖Spinor.X u (r * cexp (θ * I)) - Y N σ r θ‖ ≤ δ / N := by
  set z : ℂ := r * cexp (θ * I) with hz
  have hzn : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1]
  have hsz : ∀ s : ℝ, (s : ℂ) * z = ((r * s : ℝ) : ℂ) * cexp (θ * I) := fun s => by
    rw [hz]; push_cast; ring
  have h1 : Continuous fun s : ℝ => (s : ℂ) * z := Complex.continuous_ofReal.mul continuous_const
  have h2 : Continuous fun s : ℝ => F (u (s * z)) := continuous_F.comp (hu.comp h1)
  have hA : Continuous fun s : ℝ => z • F (u (s * z)) := h2.const_smul z
  have h3 : Continuous fun s : ℝ => ((s : ℂ) * z) ^ (2 * N) := h1.pow (2 * N)
  have h4 : Continuous fun s : ℝ => ((s : ℂ) * z) ^ (2 * N) • F (σ θ) := h3.smul continuous_const
  have hB : Continuous fun s : ℝ => z • ((s : ℂ) * z) ^ (2 * N) • F (σ θ) := h4.const_smul z
  have hdiff : Spinor.X u z - Y N σ r θ = reVec (∫ s in (0 : ℝ)..1,
      (z • F (u (s * z)) - z • ((s : ℂ) * z) ^ (2 * N) • F (σ θ))) := by
    rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
      reVec_sub, integral_wave N z (F (σ θ)) hz, reVec_real_smul, Spinor.X, Y]
  have hbd : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖z • F (u (s * z)) - z • ((s : ℂ) * z) ^ (2 * N) • F (σ θ)‖ ≤ r * maj N δ C (r * s) := by
    intro s hs
    have hrs : r * s ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1 hs.1.le, by nlinarith [hr.1, hr.2, hs.1, hs.2]⟩
    rw [← smul_sub, norm_smul, hzn, hsz s]
    exact mul_le_mul_of_nonneg_left (hpt _ hrs) hr.1
  have hmc : Continuous fun s : ℝ => r * maj N δ C (r * s) :=
    continuous_const.mul ((continuous_maj N δ C).comp (continuous_const.mul continuous_id))
  rw [hdiff]
  calc _ ≤ ‖∫ s in (0 : ℝ)..1,
          (z • F (u (s * z)) - z • ((s : ℂ) * z) ^ (2 * N) • F (σ θ))‖ := norm_reVec_le _
    _ ≤ ∫ s in (0 : ℝ)..1, r * maj N δ C (r * s) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hbd)
          (hmc.intervalIntegrable _ _)
    _ = ∫ t in (0 : ℝ)..r, maj N δ C t := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left,
          mul_zero, mul_one]
    _ ≤ δ / N := integral_maj_le hN hδ hC hNC hr.1 hr.2

/-! ## The lemma -/

/-- **Lemma 13** (polynomial boundary waves). -/
theorem lemma13 (σ : ℝ → C2) (hσ : Continuous σ) (hper : Function.Periodic σ (2 * π))
    (hunit : ∀ θ, ‖σ θ‖ = 1) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 16) :
    -- `m` and `C_σ` depend only on `σ` and `δ`
    ∃ (m : ℕ) (Cσ : ℝ), 1 + (m : ℝ) ≤ Cσ ∧ ∀ N : ℕ, 6 * Cσ / δ ≤ N →
      -- (so the exponent `N - m` below is an honest subtraction)
      2 * m < N ∧ ∃ P : Fin 2 → ℂ[X], ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
        -- (a)
        ‖polyMap P (r * cexp (θ * I))‖ ≤ (1 + δ / 6) * r ^ (N - m) ∧
        -- (b)
        (1 - 1 / N ≤ r → (1 - δ / 3) * r ^ N ≤ ‖polyMap P (r * cexp (θ * I))‖) ∧
        -- (c)
        ‖Spinor.X (polyMap P) (r * cexp (θ * I)) - Y N σ r θ‖ ≤ δ / N := by
  -- approximation of the two components of `σ`
  have hc : ∀ i, Continuous fun θ => σ θ i := fun i => by fun_prop
  have hp : ∀ i, Function.Periodic (fun θ => σ θ i) (2 * π) := fun i θ => by
    simp only [hper θ]
  obtain ⟨m₀, h₀⟩ := trig_approx (hc 0) (hp 0) (by positivity : 0 < δ / 12)
  obtain ⟨m₁, h₁⟩ := trig_approx (hc 1) (hp 1) (by positivity : 0 < δ / 12)
  set m := max m₀ m₁ with hm
  obtain ⟨q₀, hq₀⟩ := h₀ m (le_max_left _ _)
  obtain ⟨q₁, hq₁⟩ := h₁ m (le_max_right _ _)
  set Q : Fin 2 → ℂ[X] := ![q₀, q₁] with hQ
  have hen : ∀ θ : ℝ, ‖cexp (θ * I)‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  have hemn : ∀ θ : ℝ, ‖cexp (m * θ * I)‖ = 1 := fun θ => by
    have : (m * θ * I : ℂ) = ((m * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hemp : ∀ θ : ℝ, cexp (m * θ * I) = cexp (θ * I) ^ m := fun θ => by
    rw [← Complex.exp_natCast_mul]; congr 1; ring
  have happ : ∀ θ : ℝ, ‖polyMap Q (cexp (θ * I)) - cexp (m * θ * I) • σ θ‖ ≤ δ / 6 := by
    intro θ
    refine (norm_C2_le _).trans ?_
    have e₀ := hq₀ θ
    have e₁ := hq₁ θ
    simp only [polyMap, hQ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hσn : ∀ θ : ℝ, ‖cexp (m * θ * I) • σ θ‖ = 1 := fun θ => by
    rw [norm_smul, hemn, hunit, one_mul]
  have hup : ∀ θ : ℝ, ‖polyMap Q (cexp (θ * I))‖ ≤ 1 + δ / 6 := fun θ => by
    have h1 := norm_sub_norm_le (polyMap Q (cexp (θ * I))) (cexp (m * θ * I) • σ θ)
    rw [hσn] at h1
    linarith [happ θ]
  have hlo : ∀ θ : ℝ, 1 - δ / 6 ≤ ‖polyMap Q (cexp (θ * I))‖ := fun θ => by
    have h1 := norm_sub_norm_le (cexp (m * θ * I) • σ θ) (polyMap Q (cexp (θ * I)))
    rw [hσn, norm_sub_rev] at h1
    linarith [happ θ]
  obtain ⟨K, hK0, hK⟩ := polyMap_lipschitz Q
  refine ⟨m, 1 + m + K, by linarith, fun N hN => ?_⟩
  set C : ℝ := 1 + m + K with hCdef
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hC0 : 0 < C := by positivity
  -- consequences of `N ≥ 6 C / δ`
  have hNC : 6 * C ≤ δ * N := by rwa [div_le_iff₀' hδ] at hN
  have hNm : 2 * (m : ℝ) < N := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hNm' : 2 * m < N := by exact_mod_cast hNm
  have hNpos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hCN : C / N ≤ δ / 6 := by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  refine ⟨hNm', fun i => Polynomial.X ^ (N - m) * Q i, fun r hr θ => ?_⟩
  set P : Fin 2 → ℂ[X] := fun i => Polynomial.X ^ (N - m) * Q i with hP
  set e := cexp (θ * I) with he
  have hPz : ∀ z : ℂ, polyMap P z = z ^ (N - m) • polyMap Q z := by
    intro z; ext i; simp [polyMap, hP]
  -- the point `t e` for `t ∈ [0, 1]`
  have hte : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * e‖ = t := fun t ht => by
    rw [norm_mul, he, hen, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * e ∈ closedBall (0 : ℂ) 1 := fun t ht => by
    rw [mem_closedBall_zero_iff, hte t ht]; exact ht.2
  have he1 : e ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, he, hen]
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, ‖polyMap Q (t * e) - polyMap Q e‖ ≤ K * (1 - t) := by
    intro t ht
    refine (hK _ (hball t ht) _ he1).trans_eq ?_
    have : (t : ℂ) * e - e = ((t - 1 : ℝ) : ℂ) * e := by push_cast; ring
    rw [this, norm_mul, he, hen, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith [ht.2])]
  have hqle : ∀ t ∈ Icc (0 : ℝ) 1, ‖polyMap Q (t * e)‖ ≤ 1 + δ / 6 := fun t ht =>
    polyMap_le_of_circle Q hup (hball t ht)
  refine ⟨?_, fun hr' => ?_, ?_⟩
  · -- (a)
    rw [hPz, norm_smul, norm_pow, hte r hr, mul_comm]
    gcongr
    · exact pow_nonneg hr.1 _
    · exact hqle r hr
  · -- (b)
    rw [hPz, norm_smul, norm_pow, hte r hr, mul_comm]
    have h1 : 1 - δ / 3 ≤ ‖polyMap Q (r * e)‖ := by
      have h2 := norm_sub_norm_le (polyMap Q e) (polyMap Q (r * e))
      rw [norm_sub_rev] at h2
      have h3 := hdist r hr
      have h4 : K * (1 - r) ≤ C * (1 / N) := by
        have : 1 - r ≤ 1 / N := by linarith
        have hKC : K ≤ C := by linarith
        have : 0 ≤ 1 - r := by linarith [hr.2]
        gcongr
      have h5 : C * (1 / N) = C / N := by ring
      linarith [hlo θ]
    have h6 : r ^ N ≤ r ^ (N - m) := pow_le_pow_of_le_one hr.1 hr.2 (Nat.sub_le _ _)
    have h7 : 0 ≤ 1 - δ / 3 := by linarith
    exact mul_le_mul h6 h1 h7 (pow_nonneg hr.1 _)
  · -- (c)
    set z : ℂ := r * e with hz
    -- `|q(te) - t^m e^{imθ} σ(θ)| ≤ δ/6 + C (1 - t)`
    have hmain : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖polyMap Q (t * e) - ((t : ℂ) * e) ^ m • σ θ‖ ≤ δ / 6 + C * (1 - t) := by
      intro t ht
      have h1 := hdist t ht
      have h2 := happ θ
      have h3 : ‖cexp (m * θ * I) • σ θ - ((t : ℂ) * e) ^ m • σ θ‖ ≤ m * (1 - t) := by
        rw [← sub_smul, norm_smul, hunit, mul_one, hemp, ← he, mul_pow]
        have : e ^ m - (t : ℂ) ^ m * e ^ m = ((1 - t ^ m : ℝ) : ℂ) * e ^ m := by push_cast; ring
        rw [this, norm_mul, norm_pow, he, hen, one_pow, mul_one, Complex.norm_real]
        have hb := one_add_mul_le_pow (a := t - 1) (by linarith [ht.1]) m
        have hp1 : t ^ m ≤ 1 := pow_le_one₀ ht.1 ht.2
        rw [Real.norm_of_nonneg (by linarith)]
        have : 1 + (t - 1) = t := by ring
        rw [this] at hb
        linarith
      have h4 : polyMap Q (t * e) - ((t : ℂ) * e) ^ m • σ θ =
          (polyMap Q (t * e) - polyMap Q e) + (polyMap Q e - cexp (m * θ * I) • σ θ) +
            (cexp (m * θ * I) • σ θ - ((t : ℂ) * e) ^ m • σ θ) := by abel
      have h5 : 0 ≤ 1 - t := by linarith [ht.2]
      calc _ ≤ K * (1 - t) + δ / 6 + m * (1 - t) := by
            rw [h4]; exact (norm_add₃_le).trans (by gcongr)
        _ ≤ δ / 6 + C * (1 - t) := by rw [hCdef]; nlinarith
    -- pointwise comparison of the two integrands
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖F (polyMap P (t * e)) - ((t : ℂ) * e) ^ (2 * N) • F (σ θ)‖ ≤ maj N δ C t := by
      intro t ht
      have hNsplit : ((t : ℂ) * e) ^ (2 * N) • F (σ θ) =
          (((t : ℂ) * e) ^ (N - m)) ^ 2 • F (((t : ℂ) * e) ^ m • σ θ) := by
        rw [F_smul, smul_smul]; congr 1
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      rw [hPz, F_smul, hNsplit, ← smul_sub, norm_smul, norm_pow, norm_pow, hte t ht]
      have h1 := norm_F_sub_le (polyMap Q (t * e)) (((t : ℂ) * e) ^ m • σ θ)
      have h2 : ‖((t : ℂ) * e) ^ m • σ θ‖ ≤ 1 := by
        rw [norm_smul, norm_pow, hte t ht, hunit, mul_one]; exact pow_le_one₀ ht.1 ht.2
      have h3 := hqle t ht
      have h4 := hmain t ht
      have h5 : (t ^ (N - m)) ^ 2 ≤ t ^ N := by
        rw [← pow_mul]; exact pow_le_pow_of_le_one ht.1 ht.2 (by omega)
      have h6 : √2 * ((1 + δ / 6) + 1) ≤ 3 := by
        have : √2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have h7 : 0 ≤ δ / 6 + C * (1 - t) := (norm_nonneg _).trans h4
      have ht0 : 0 ≤ t := ht.1
      calc (t ^ (N - m)) ^ 2 * ‖F (polyMap Q (t * e)) - F (((t : ℂ) * e) ^ m • σ θ)‖
          ≤ t ^ N * (√2 * ((1 + δ / 6) + 1) * (δ / 6 + C * (1 - t))) := by
            gcongr
            refine h1.trans ?_
            gcongr
        _ ≤ t ^ N * (3 * (δ / 6 + C * (1 - t))) := by gcongr
        _ = maj N δ C t := by unfold maj; ring
    exact norm_X_sub_Y_le (continuous_polyMap P) hNpos hδ hC0.le hNC hr hpt

end BoundaryWave

#print axioms BoundaryWave.lemma13
