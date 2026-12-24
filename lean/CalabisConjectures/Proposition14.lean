/-
Proposition 14 of "Calabi's Conjectures for Hypersurfaces" (the inductive step).

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last line prints the axioms used.
Imports `Proposition9`, `Lemma11`, `Lemma12`, `Lemma13`, and through them `Lemma7`, `Lemma8`, `Lemma10`.

Dictionary (paper ↔ this file)
  C₁, …, C₅                             ↔ `C₁`, …, `C₅`
  δ_*, C_*                              ↔ `deltaStar k`, `Cstar k`
  the three smallness conditions        ↔ `small`
  B, A, λ, N, Ψ and (4.5)               ↔ the structure `StepData`; they exist by `exists_data`
  Step 1: |t_{v₁} - t_{v₂}|             ↔ `StepData.t_diff`, `StepData.ball_bounds`
          |Q_k(v₁) - Q_k(v₂)|, (4.6)    ↔ `StepData.Q_diff`, `StepData.op_diff`
          the fixed point w, (4.7)      ↔ `StepData.exists_solution`
  Step 2: ‖X_v - X_u - X_Ψ‖, |X_v|²     ↔ `StepData.X_cross`, `StepData.X_size`, from the general
                                          estimates `norm_X_cross_le`, `size_estimate`
  Step 3: |v| ≥ A/8 on 𝒜_N              ↔ `StepData.lower_bound`
          zero removal                  ↔ `remove_zeros`

The main statements are `Step.proposition14_explicit` (with the constants of the paper) and
`Step.proposition14` (with `δ_*` and `C_*` depending only on `k`) at the end of the file. The proof is
the one in the paper, with the same constants. `B` is any number `≥ 1` with `|u| ≤ B` on `D̄₁`. Two details
differ: the fixed point comes from `ZeroRemoval.fixed_point` instead of Banach's theorem, and
`r^n (1 - r) ≤ 1/n` is proved with Bernoulli's inequality instead of a geometric sum.
-/
import Proposition9
import Lemma11
import Lemma12
import Lemma13
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

open MeasureTheory Set Metric Filter Topology Complex TwoScale Spinor Regularity ZeroRemoval
open ProfileSurface
open scoped Real ComplexConjugate ContDiff Interval

noncomputable section

namespace Step

/-! ## The constants -/

/-- `C₁ = 32`. -/
def C₁ : ℝ := 32
/-- `C₂ = 2√2 (1 + 2 C₁)`. -/
def C₂ : ℝ := 2 * √2 * (1 + 2 * C₁)
/-- `C₃ = 16 C₁² + 32 C₁³ C₂`. -/
def C₃ : ℝ := 16 * C₁ ^ 2 + 32 * C₁ ^ 3 * C₂
/-- `C₄ = 32 C₁ C₃`. -/
def C₄ : ℝ := 32 * C₁ * C₃
/-- `C₅ = 1 + 4√2 C₁ (1 + C₄)`. -/
def C₅ : ℝ := 1 + 4 * √2 * C₁ * (1 + C₄)
/-- `δ_* = min {1/16, 1/(16 C₁ C₂), 1/(16 C₄ k), 1/(4 C₅ k)}`. -/
def deltaStar (k : ℕ) : ℝ :=
  min (min (1 / 16) (1 / (16 * C₁ * C₂))) (min (1 / (16 * C₄ * k)) (1 / (4 * C₅ * k)))
/-- `C_* = 3 + C₅ k`. -/
def Cstar (k : ℕ) : ℝ := 3 + C₅ * k

lemma one_le_C₁ : 1 ≤ C₁ := by norm_num [C₁]
lemma C₁_pos : 0 < C₁ := by norm_num [C₁]
lemma C₂_pos : 0 < C₂ := by have := C₁_pos; unfold C₂; positivity
lemma C₃_pos : 0 < C₃ := by have := C₁_pos; have := C₂_pos; unfold C₃; positivity
lemma C₄_pos : 0 < C₄ := by have := C₁_pos; have := C₃_pos; unfold C₄; positivity
lemma C₅_pos : 0 < C₅ := by have := C₁_pos; have := C₄_pos; unfold C₅; positivity

lemma deltaStar_pos {k : ℕ} (hk : 1 ≤ k) : 0 < deltaStar k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have := C₁_pos; have := C₂_pos; have := C₄_pos; have := C₅_pos
  exact lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))

/-- `δ ≤ 1/16` and the three smallness conditions on `δ`. -/
lemma small {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : δ ≤ deltaStar k) :
    δ ≤ 1 / 16 ∧ 2 * C₁ * C₂ * δ ≤ 1 / 8 ∧ C₄ * k * δ ≤ 1 / 16 ∧ C₅ * k * δ ≤ 1 / 4 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have := C₁_pos; have := C₂_pos; have := C₄_pos; have := C₅_pos
  have h1 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at h2 h3 h4
  exact ⟨h1, by linarith, by linarith, by linarith⟩

lemma sqrt_two_le : √2 ≤ 10 / 7 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-! ## The weight `W` -/

lemma W_norm (lam : ℝ) (N : ℕ) (z : ℂ) : W lam N ((‖z‖ : ℝ) : ℂ) = W lam N z := by
  simp [W, E, d]

lemma W_le_one {lam : ℝ} (hl : 0 ≤ lam) (N : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    W lam N z ≤ 1 := by
  have h1 : 1 ≤ 1 + N * d z := by
    have h2 : 0 ≤ (N : ℝ) * d z := mul_nonneg (Nat.cast_nonneg N) (d_nonneg hz)
    linarith
  rw [W, div_le_one (by positivity)]
  exact (E_le_one hl hz).trans (one_le_pow₀ h1)

lemma W_polar (lam : ℝ) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    W lam N (s * cexp (θ * I)) = W lam N (s : ℂ) := by
  rw [← W_norm, norm_mul, norm_cexp, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]

lemma polar_form (z : ℂ) : ((‖z‖ : ℝ) : ℂ) * cexp (Complex.arg z * I) = z :=
  Complex.norm_mul_exp_arg_mul_I z

lemma intervalIntegrable_W_sq (lam : ℝ) (N : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s : ℝ => W lam N (s : ℂ) ^ 2) volume 0 r :=
  (((continuousOn_W_real lam N).pow 2).mono (by
    rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable

/-- `∫₀^r (a W + b W²) ds`, bounded both by `a W(r) + b W(r)/N` and by `(a + b)/N`. -/
lemma integral_profile {lam : ℝ} (hl : 0 ≤ lam) {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..r, (a * W lam N (s : ℂ) + b * W lam N (s : ℂ) ^ 2) ≤
        (a + b / N) * W lam N (r : ℂ) ∧
      ∫ s in (0 : ℝ)..r, (a * W lam N (s : ℂ) + b * W lam N (s : ℂ) ^ 2) ≤ (a + b) / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := integral_W_le hl hN hr.1 hr.2
  have h2 := integral_W_sq_le hl hN hr.1 hr.2
  have hW := W_le_one hl N (mem_disk hr.1 hr.2)
  rw [intervalIntegral.integral_add ((intervalIntegrable_W lam N hr.1 hr.2).const_mul a)
    ((intervalIntegrable_W_sq lam N hr).const_mul b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  constructor
  · calc _ ≤ a * W lam N (r : ℂ) + b * (W lam N (r : ℂ) / N) := by
          gcongr; exact h1.trans (min_le_left _ _)
      _ = _ := by ring
  · calc _ ≤ a * (1 / N) + b * (1 / N) := by
          gcongr
          · exact h1.trans (min_le_right _ _)
          · exact h2.trans (by gcongr)
      _ = _ := by ring

/-- `r^n (1 - r) ≤ 1/n` on `[0, 1]`. -/
lemma pow_mul_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r ^ n * (1 - r) ≤ 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 + (n : ℝ) * (1 - r) ≤ (1 + (1 - r)) ^ n :=
    one_add_mul_le_pow (by linarith [hr.2]) n
  have h2 : 0 ≤ r ^ n := pow_nonneg hr.1 n
  have h3 : r ^ n * (1 + (1 - r)) ^ n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hr.1 (by linarith [hr.2])) (by nlinarith [sq_nonneg (1 - r)])
  rw [le_div_iff₀ hn0]
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-! ## Step 2 for a general perturbation

These two estimates do not use the equation (2.6), only that `X_v` is a radial integral. They are also
used for `n = 2`, in Proposition 16. -/

/-- `|X_v - X_u - X_Ψ|(r e^{iθ}) ≤ ∫₀^r g` if `|F(v) - F(u) - F(Ψ)| ≤ g(s)` at `s e^{iθ}`. -/
lemma norm_X_cross_le {u v Ψ : ℂ → C2} (hu : ContinuousOn u (closedBall 0 1))
    (hv : ContinuousOn v (closedBall 0 1)) (hΨ : ContinuousOn Ψ (closedBall 0 1)) {g : ℝ → ℝ} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hg : IntervalIntegrable g volume 0 r) (θ : ℝ)
    (hpt : ∀ s ∈ Icc (0 : ℝ) 1, ‖F (v (s * cexp (θ * I))) - F (u (s * cexp (θ * I))) -
      F (Ψ (s * cexp (θ * I)))‖ ≤ g s) :
    ‖X v (r * cexp (θ * I)) - X u (r * cexp (θ * I)) - X Ψ (r * cexp (θ * I))‖ ≤
      ∫ s in (0 : ℝ)..r, g s := by
  set e := cexp (θ * I) with he
  have hen : ‖e‖ = 1 := norm_cexp θ
  have hgi : ∀ {w : ℂ → C2}, ContinuousOn w (closedBall 0 1) →
      IntervalIntegrable (fun s : ℝ => reVec (e • F (w (s * e)))) volume 0 r := by
    intro w hw
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr.1]
    exact (reVecL.continuous.comp_continuousOn ((continuous_F.comp_continuousOn
      (continuousOn_ray hw θ)).const_smul e)).mono (Icc_subset_Icc_right hr.2)
  have hid : X v (r * e) - X u (r * e) - X Ψ (r * e) =
      ∫ s in (0 : ℝ)..r, reVec (e • (F (v (s * e)) - F (u (s * e)) - F (Ψ (s * e)))) := by
    rw [he, X_polar hv hr, X_polar hu hr, X_polar hΨ hr, ← he,
      ← intervalIntegral.integral_sub (hgi hv) (hgi hu),
      ← intervalIntegral.integral_sub ((hgi hv).sub (hgi hu)) (hgi hΨ)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [smul_sub, reVec_sub]
  rw [hid]
  refine intervalIntegral.norm_integral_le_of_norm_le hr.1
    (f := fun s : ℝ => reVec (e • (F (v (s * e)) - F (u (s * e)) - F (Ψ (s * e)))))
    (Eventually.of_forall fun s hs => ?_) hg
  refine (norm_reVec_le _).trans ?_
  rw [norm_smul, hen, one_mul]
  exact hpt s ⟨hs.1.le, hs.2.trans hr.2⟩

/-- **The size of `X_v`.** Let `Y = A² Y_N` be the leading part of `X_Ψ`, almost orthogonal to `X_u` on
the boundary. If `|X_v - X_u - X_Ψ| ≤ K δ²`, then `|X_v|² ≤ |X_u|² + (7/4 + K + 1) δ²`. -/
lemma size_estimate {u v Ψ : ℂ → C2} {δ B A K : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hN0 : (0 : ℝ) < N) (A2 : A ^ 2 = δ * N) (e5 : B ^ 2 / N ≤ δ)
    (hu : ContinuousOn u (closedBall 0 1)) (hB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B)
    (hXu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖X u z‖ ≤ 1 / 4) {σ : ℝ → C2}
    (hdir : ∀ θ ψ : ℝ, ‖reVec (cexp (ψ * I) • F (σ θ))‖ = 1 ∧
      |(inner ℝ (X u (cexp (θ * I))) (reVec (cexp (ψ * I) • F (σ θ))) : ℝ)| < δ)
    (hY : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      ‖X Ψ (r * cexp (θ * I)) - (A ^ 2) • BoundaryWave.Y N σ r θ‖ ≤ δ ^ 2)
    (hcross : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, ‖X v (r * cexp (θ * I)) - X u (r * cexp (θ * I)) -
      X Ψ (r * cexp (θ * I))‖ ≤ K * δ ^ 2)
    (hK : (K + 1) * δ ^ 2 ≤ 1 / 2 - δ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖X v z‖ ^ 2 ≤ ‖X u z‖ ^ 2 + (7 / 4 + (K + 1)) * δ ^ 2 ∧
      ‖X v z‖ ≤ 1 / 4 + δ / 2 + (K + 1) * δ ^ 2 := by
  have hr : ‖z‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg z, mem_closedBall_zero_iff.mp hz⟩
  set r := ‖z‖ with hrd
  set θ := Complex.arg z with hθ
  have hpol : (r : ℂ) * cexp (θ * I) = z := polar_form z
  set ψ : ℝ := (2 * N + 1) * θ with hψ
  set e₀ : R3 := reVec (cexp (ψ * I) • F (σ θ)) with he₀
  obtain ⟨hn0, hin0⟩ := hdir θ ψ
  rw [← he₀] at hn0 hin0
  -- `Y = c e₀` with `0 ≤ c ≤ (δ/2) r^{2N+1}`
  set c : ℝ := A ^ 2 * (r ^ (2 * N + 1) / (2 * N + 1)) with hc
  have hYe : (A ^ 2) • BoundaryWave.Y N σ r θ = c • e₀ := by
    rw [BoundaryWave.Y, smul_smul, he₀, hψ]
    push_cast
    rfl
  have hp := pow_nonneg hr.1 (2 * N + 1)
  have hc0 : 0 ≤ c := by positivity
  have hcle : c ≤ δ / 2 * r ^ (2 * N + 1) := by
    rw [hc, A2, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hδ.le hp]
  have hrp1 : r ^ (2 * N + 1) ≤ 1 := pow_le_one₀ hr.1 hr.2
  have hcδ : c ≤ δ / 2 := hcle.trans (by nlinarith)
  -- the inner product `|⟨X_u, Y⟩| ≤ (3/4) δ²`
  have hrs := radial_speed hu hB hr θ
  rw [hpol] at hrs
  have hin : |(inner ℝ (X u z) (c • e₀) : ℝ)| ≤ 3 / 4 * δ ^ 2 := by
    have e1 : (inner ℝ (X u z) (c • e₀) : ℝ) = c * (inner ℝ (X u (cexp (θ * I))) e₀ +
        inner ℝ (X u z - X u (cexp (θ * I))) e₀) := by
      rw [inner_smul_right, ← inner_add_left]; congr 2; abel
    have e2 : |(inner ℝ (X u z - X u (cexp (θ * I))) e₀ : ℝ)| ≤ B ^ 2 * (1 - r) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hn0, mul_one]; exact hrs
    have e3 : 0 ≤ 1 - r := by linarith [hr.2]
    -- `r^{2N+1} (1 - r) ≤ 1/(2N)`
    have e4 : r ^ (2 * N + 1) * (1 - r) ≤ 1 / (2 * N) := by
      refine (pow_mul_le (n := 2 * N + 1) (by omega) hr).trans ?_
      gcongr; push_cast; linarith
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    rw [e1, abs_mul, abs_of_nonneg hc0]
    calc c * |(inner ℝ (X u (cexp (θ * I))) e₀ : ℝ) + inner ℝ (X u z - X u (cexp (θ * I))) e₀|
        ≤ δ / 2 * r ^ (2 * N + 1) * (δ + B ^ 2 * (1 - r)) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add hin0.le e2)
      _ = δ / 2 * (r ^ (2 * N + 1) * δ + B ^ 2 * (r ^ (2 * N + 1) * (1 - r))) := by ring
      _ ≤ δ / 2 * (1 * δ + B ^ 2 * (1 / (2 * N))) := by gcongr
      _ = δ / 2 * (δ + B ^ 2 / N / 2) := by field_simp
      _ ≤ δ / 2 * (δ + δ / 2) := by gcongr
      _ = _ := by ring
  -- the remainder `Z = X_v - X_u - Y`
  set Z : R3 := X v z - X u z - c • e₀ with hZ
  have hZn : ‖Z‖ ≤ (K + 1) * δ ^ 2 := by
    have h1 := hcross r hr θ
    have h2 := hY r hr θ
    rw [hpol] at h1 h2
    rw [hYe] at h2
    have h3 : Z = (X v z - X u z - X Ψ z) + (X Ψ z - c • e₀) := by rw [hZ]; abel
    rw [h3]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hZδ : ‖Z‖ ≤ 1 / 2 - δ := hZn.trans hK
  have hv' : X v z = X u z + c • e₀ + Z := by rw [hZ]; abel
  have hce : ‖c • e₀‖ = c := by rw [norm_smul, hn0, mul_one, Real.norm_of_nonneg hc0]
  have hXuz := hXu z hz
  have hsum : ‖X u z + c • e₀‖ ≤ 1 / 4 + δ / 2 :=
    (norm_add_le _ _).trans (by rw [hce]; linarith)
  constructor
  · -- `|X_v|² - |X_u|² = 2⟨X_u, Y⟩ + |Y|² + ⟨2X_u + 2Y + Z, Z⟩`
    have e1 := norm_add_sq_real (X u z + c • e₀) Z
    have e2 := norm_add_sq_real (X u z) (c • e₀)
    have e3 : |(inner ℝ (X u z + c • e₀) Z : ℝ)| ≤ (1 / 4 + δ / 2) * ‖Z‖ :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    rw [hv', e1, e2, hce]
    have f1 := (abs_le.mp hin).2
    have f2 := (abs_le.mp e3).2
    have f3 : c ^ 2 ≤ δ ^ 2 / 4 := by nlinarith
    have f4 := norm_nonneg Z
    have f5 : 2 * ((1 / 4 + δ / 2) * ‖Z‖) + ‖Z‖ ^ 2 ≤ ‖Z‖ := by nlinarith
    linarith [sq_nonneg δ]
  · rw [hv']
    refine (norm_add_le _ _).trans ?_
    linarith

/-- `|Q|² ≤ |P|² + ε` if `|Q - P| ≤ ε` and `|Q| + |P| ≤ 1`. -/
lemma norm_sq_perturb {P Q : R3} {ε : ℝ} (hε : 0 ≤ ε) (h : ‖Q - P‖ ≤ ε) (hs : ‖Q‖ + ‖P‖ ≤ 1) :
    ‖Q‖ ^ 2 ≤ ‖P‖ ^ 2 + ε := by
  have h1 : ‖Q‖ - ‖P‖ ≤ ε := (norm_sub_norm_le Q P).trans h
  have h2 := norm_nonneg P
  have h3 := norm_nonneg Q
  nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg h3 h2)]

/-! ## The setting of the fixed-point argument -/

/-- The data chosen in the proof of Proposition 14, with the inequalities used: `|u| ≤ B`,
`A = √(δN)`, `λ` with `B⁴/√λ ≤ δ`, `N` as in (4.5), and `Ψ = A P_N`. -/
structure StepData (k : ℕ) (u : ℂ → C2) (δ B A lam : ℝ) (N : ℕ) (Ψ : ℂ → C2) : Prop where
  hk : 1 ≤ k
  hu : IsSolution k u
  ut : ∀ z ∈ closedBall (0 : ℂ) 1, 3 / 4 ≤ t u z
  uB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B
  B1 : 1 ≤ B
  δ0 : 0 < δ
  δs : δ ≤ deltaStar k
  lam1 : 1 ≤ lam
  lamB : B ^ 4 / √lam ≤ δ
  N1 : 1 ≤ N
  A0 : 0 < A
  A2 : A ^ 2 = δ * N
  BA : 32 * B ≤ A
  BAN : B * A / N ≤ δ ^ 2
  Ψh : ContDiff ℂ 1 Ψ
  ΨW : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Ψ z‖ ≤ 3 / 2 * C₁ * A * W lam N z

variable {k : ℕ} {u : ℂ → C2} {δ B A lam : ℝ} {N : ℕ} {Ψ : ℂ → C2}

namespace StepData

lemma lam0 (h : StepData k u δ B A lam N Ψ) : 0 ≤ lam := by linarith [h.lam1]

lemma N0 (h : StepData k u δ B A lam N Ψ) : (0 : ℝ) < N := by exact_mod_cast h.N1

lemma δ1 (h : StepData k u δ B A lam N Ψ) : δ ≤ 1 / 16 := (small h.hk h.δs).1

/-- `A/N ≤ BA/N ≤ δ² < 1`. -/
lemma AN (h : StepData k u δ B A lam N Ψ) : A / N ≤ 1 := by
  have h1 := h.BAN
  have h3 : A / N ≤ B * A / N := by
    have := h.N0; have := h.A0; have := h.B1
    gcongr; nlinarith
  have h4 : δ ^ 2 ≤ 1 := by nlinarith [h.δ0, h.δ1]
  linarith

/-- `B²/N ≤ BA/(32N) < δ`. -/
lemma B2N (h : StepData k u δ B A lam N Ψ) : B ^ 2 / N ≤ δ := by
  have hN0 := h.N0
  have hB := h.B1
  have hA := h.A0
  have h1 : B ^ 2 / N ≤ B * A / N := by gcongr; nlinarith [h.BA]
  have h2 : δ ^ 2 ≤ δ := by nlinarith [h.δ0, h.δ1]
  linarith [h.BAN]

lemma A2N (h : StepData k u δ B A lam N Ψ) : A ^ 2 / N = δ := by
  have := h.N0
  rw [h.A2]; field_simp

/-! ### Step 1: solving for the nonlinear correction -/

/-- `|t_{v₁} - t_{v₂}| ≤ C₂ ‖v₁ - v₂‖_W min {B W, A/N}` if `‖v_i - u‖_W ≤ 2 C₁ A`. -/
lemma t_diff (h : StepData k u δ B A lam N Ψ) {v w : ℂ → C2}
    (hv : ContinuousOn v (closedBall 0 1)) (hw : ContinuousOn w (closedBall 0 1))
    (hvb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ B + 2 * C₁ * A * W lam N z)
    (hwb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ B + 2 * C₁ * A * W lam N z) {J : ℝ} (hJ : 0 ≤ J)
    (hvw : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - w z‖ ≤ J * W lam N z) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    |t v z - t w z| ≤ C₂ * J * (B * W lam N z) ∧ |t v z - t w z| ≤ C₂ * J * (A / N) := by
  have hl := h.lam0
  have hA := h.A0
  have hB := h.B1
  have hN0 := h.N0
  have hC := C₁_pos
  have hr : ‖z‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg z, mem_closedBall_zero_iff.mp hz⟩
  set θ := Complex.arg z with hθ
  have hpol : ((‖z‖ : ℝ) : ℂ) * cexp (θ * I) = z := polar_form z
  have h1 := abs_t_sub_le v w z
  have h2 := norm_X_sub_le hv hw (θ := θ) hr
  rw [hpol] at h2
  have hWz := W_pos lam N hz
  -- the integrand along the radius
  have h3 : ∫ s in (0 : ℝ)..‖z‖, (‖v (s * cexp (θ * I))‖ + ‖w (s * cexp (θ * I))‖) *
        ‖v (s * cexp (θ * I)) - w (s * cexp (θ * I))‖ ≤
      ∫ s in (0 : ℝ)..‖z‖, 2 * J * (B * W lam N (s : ℂ) + 2 * C₁ * A * W lam N (s : ℂ) ^ 2) := by
    have hsub : Icc (0 : ℝ) ‖z‖ ⊆ Icc 0 1 := Icc_subset_Icc_right hr.2
    have cv := (continuousOn_ray hv θ).mono hsub
    have cw := (continuousOn_ray hw θ).mono hsub
    refine intervalIntegral.integral_mono_on hr.1 ?_ ?_ fun s hs => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr.1]
      exact (cv.norm.add cw.norm).mul (cv.sub cw).norm
    · exact (((intervalIntegrable_W lam N hr.1 hr.2).const_mul B).add
        ((intervalIntegrable_W_sq lam N hr).const_mul (2 * C₁ * A))).const_mul (2 * J)
    · have hm := polar_mem (θ := θ) (hsub hs)
      have b1 := hvb _ hm
      have b2 := hwb _ hm
      have b3 := hvw _ hm
      rw [W_polar lam N hs.1] at b1 b2 b3
      have hWs := W_pos lam N (mem_disk hs.1 (hs.2.trans hr.2))
      calc _ ≤ ((B + 2 * C₁ * A * W lam N (s : ℂ)) + (B + 2 * C₁ * A * W lam N (s : ℂ))) *
            (J * W lam N (s : ℂ)) := by gcongr
        _ = _ := by ring
  rw [intervalIntegral.integral_const_mul] at h3
  have key : ∀ Y : ℝ, ∫ s in (0 : ℝ)..‖z‖,
      (B * W lam N (s : ℂ) + 2 * C₁ * A * W lam N (s : ℂ) ^ 2) ≤ (1 + 2 * C₁) * Y →
      |t v z - t w z| ≤ C₂ * J * Y := by
    intro Y hI
    calc |t v z - t w z| ≤ √2 * (2 * J * ((1 + 2 * C₁) * Y)) :=
          h1.trans (h2.trans (by gcongr; exact h3.trans (by gcongr)))
      _ = C₂ * J * Y := by unfold C₂; ring
  obtain ⟨p1, p2⟩ := integral_profile hl h.N1 (a := B) (b := 2 * C₁ * A) (by linarith)
    (by positivity) hr
  rw [W_norm] at p1
  constructor
  · refine key _ (p1.trans ?_)
    have h4 : 2 * C₁ * A / N ≤ 2 * C₁ * B := by
      calc 2 * C₁ * A / N = 2 * C₁ * (A / N) := by ring
        _ ≤ 2 * C₁ * 1 := by gcongr; exact h.AN
        _ ≤ _ := by gcongr
    calc (B + 2 * C₁ * A / N) * W lam N z ≤ (B + 2 * C₁ * B) * W lam N z := by gcongr
      _ = _ := by ring
  · refine key _ (p2.trans ?_)
    have h4 : B ≤ A := by linarith [h.BA]
    calc (B + 2 * C₁ * A) / N ≤ (A + 2 * C₁ * A) / N := by gcongr
      _ = _ := by ring

/-- `|v| ≤ B + 2 C₁ A W` and `t_v ≥ 5/8` if `‖v - u‖_W ≤ 2 C₁ A`. -/
lemma ball_bounds (h : StepData k u δ B A lam N Ψ) {v : ℂ → C2}
    (hv : ContinuousOn v (closedBall 0 1))
    (hvu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ 2 * C₁ * A * W lam N z) :
    (∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ B + 2 * C₁ * A * W lam N z) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, 5 / 8 ≤ t v z := by
  have hA := h.A0
  have hC := C₁_pos
  have hvb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ B + 2 * C₁ * A * W lam N z := by
    intro z hz
    have h3 : ‖v z‖ ≤ ‖v z - u z‖ + ‖u z‖ := by simpa using norm_add_le (v z - u z) (u z)
    linarith [hvu z hz, h.uB z hz]
  refine ⟨hvb, fun z hz => ?_⟩
  have hub : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B + 2 * C₁ * A * W lam N z := fun z hz => by
    have := W_pos lam N hz
    have : 0 ≤ 2 * C₁ * A * W lam N z := by positivity
    linarith [h.uB z hz]
  have h1 := (h.t_diff hv h.hu.cont hvb hub (by positivity) hvu hz).2
  have h2 : C₂ * (2 * C₁ * A) * (A / N) = 2 * C₁ * C₂ * δ := by rw [← h.A2N]; ring
  rw [h2] at h1
  have h4 := (abs_le.mp (h1.trans (small h.hk h.δs).2.1)).1
  linarith [h.ut z hz]

/-- `|Q_k(v₁) - Q_k(v₂)| ≤ C₃ k ‖v₁ - v₂‖_W (B⁴ W + A² W³)`. -/
lemma Q_diff (h : StepData k u δ B A lam N Ψ) {v w : ℂ → C2}
    (hv : ContinuousOn v (closedBall 0 1)) (hw : ContinuousOn w (closedBall 0 1))
    (hvu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ 2 * C₁ * A * W lam N z)
    (hwu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ 2 * C₁ * A * W lam N z) {J : ℝ} (hJ : 0 ≤ J)
    (hvw : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - w z‖ ≤ J * W lam N z) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖Q k v z - Q k w z‖ ≤
      C₃ * k * J * B ^ 4 * W lam N z + C₃ * k * J * A ^ 2 * W lam N z ^ 3 := by
  obtain ⟨hvb, hvt⟩ := h.ball_bounds hv hvu
  obtain ⟨hwb, hwt⟩ := h.ball_bounds hw hwu
  obtain ⟨t1, t2⟩ := h.t_diff hv hw hvb hwb hJ hvw hz
  have hA := h.A0
  have hB := h.B1
  have hN0 := h.N0
  have hC := C₁_pos
  have hC1 := one_le_C₁
  have pC₂ := C₂_pos
  set om := W lam N z with hom'
  have hom : 0 < om := W_pos lam N hz
  set τ := |t v z - t w z| with hτ
  have hτ0 : 0 ≤ τ := abs_nonneg _
  have h1 := norm_Q_sub_le k v w (z := z) (by linarith [hvt z hz]) (by linarith [hwt z hz])
  have b1 := hvb z hz
  have b2 := hwb z hz
  have b3 := hvw z hz
  -- `(x + y)² ≤ 2 (x² + y²)` and `(x + y)³ ≤ 4 (x³ + y³)`
  have hC2 : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC1
  have hC3 : 1 ≤ C₁ ^ 3 := one_le_pow₀ hC1
  have s2 : ∀ x : ℝ, 0 ≤ x → x ≤ B + 2 * C₁ * A * om →
      x ^ 2 ≤ 8 * C₁ ^ 2 * (B ^ 2 + A ^ 2 * om ^ 2) := by
    intro x hx hxb
    calc x ^ 2 ≤ (B + 2 * C₁ * A * om) ^ 2 := pow_le_pow_left₀ hx hxb 2
      _ ≤ 2 * (B ^ 2 + (2 * C₁ * A * om) ^ 2) := by nlinarith [sq_nonneg (B - 2 * C₁ * A * om)]
      _ = 2 * 1 * B ^ 2 + 8 * C₁ ^ 2 * (A ^ 2 * om ^ 2) := by ring
      _ ≤ 8 * C₁ ^ 2 * B ^ 2 + 8 * C₁ ^ 2 * (A ^ 2 * om ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  have s3 : ‖w z‖ ^ 3 ≤ 32 * C₁ ^ 3 * (B ^ 3 + A ^ 3 * om ^ 3) := by
    have hy : 0 ≤ 2 * C₁ * A * om := by positivity
    calc ‖w z‖ ^ 3 ≤ (B + 2 * C₁ * A * om) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) b2 3
      _ ≤ 4 * (B ^ 3 + (2 * C₁ * A * om) ^ 3) := by
          nlinarith [mul_nonneg (add_nonneg (by linarith : (0 : ℝ) ≤ B) hy)
            (sq_nonneg (B - 2 * C₁ * A * om))]
      _ = 4 * 1 * B ^ 3 + 32 * C₁ ^ 3 * (A ^ 3 * om ^ 3) := by ring
      _ ≤ 32 * C₁ ^ 3 * B ^ 3 + 32 * C₁ ^ 3 * (A ^ 3 * om ^ 3) := by gcongr; norm_num
      _ = _ := by ring
  have hB2 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  -- `A⁴/N = δ A² ≤ A²`
  have hA4 : A ^ 3 * (A / N) ≤ A ^ 2 := by
    have e : A ^ 3 * (A / N) = A ^ 2 * (A ^ 2 / N) := by ring
    rw [e, h.A2N]
    exact mul_le_of_le_one_right (by positivity) (by linarith [h.δ1])
  -- pairing `B W` with `B³` and `A/N` with `A³ W³`
  have e1 : ‖w z‖ ^ 3 * τ ≤ 32 * C₁ ^ 3 * C₂ * J * (B ^ 4 * om + A ^ 2 * om ^ 3) := by
    calc ‖w z‖ ^ 3 * τ ≤ 32 * C₁ ^ 3 * (B ^ 3 + A ^ 3 * om ^ 3) * τ := by gcongr
      _ = 32 * C₁ ^ 3 * (B ^ 3 * τ + A ^ 3 * om ^ 3 * τ) := by ring
      _ ≤ 32 * C₁ ^ 3 * (B ^ 3 * (C₂ * J * (B * om)) + A ^ 3 * om ^ 3 * (C₂ * J * (A / N))) := by
          gcongr
      _ = 32 * C₁ ^ 3 * C₂ * J * (B ^ 4 * om + A ^ 3 * (A / N) * om ^ 3) := by ring
      _ ≤ _ := by gcongr
  have e4 : (‖v z‖ ^ 2 + ‖w z‖ ^ 2) * ‖v z - w z‖ ≤
      16 * C₁ ^ 2 * J * (B ^ 4 * om + A ^ 2 * om ^ 3) := by
    calc (‖v z‖ ^ 2 + ‖w z‖ ^ 2) * ‖v z - w z‖
        ≤ (16 * C₁ ^ 2 * (B ^ 2 + A ^ 2 * om ^ 2)) * (J * om) := by
          refine mul_le_mul ?_ b3 (norm_nonneg _) (by positivity)
          linarith [s2 _ (norm_nonneg _) b1, s2 _ (norm_nonneg _) b2]
      _ = 16 * C₁ ^ 2 * J * (B ^ 2 * om + A ^ 2 * om ^ 3) := by ring
      _ ≤ _ := by gcongr
  refine h1.trans ?_
  calc k * ((‖v z‖ ^ 2 + ‖w z‖ ^ 2) * ‖v z - w z‖ + ‖w z‖ ^ 3 * τ)
      ≤ k * (16 * C₁ ^ 2 * J * (B ^ 4 * om + A ^ 2 * om ^ 3) +
          32 * C₁ ^ 3 * C₂ * J * (B ^ 4 * om + A ^ 2 * om ^ 3)) := by gcongr
    _ = _ := by unfold C₃; ring

/-- **Estimate (4.6)**: `‖𝒯(Q_k(v₁) - Q_k(v₂))‖_W ≤ 16 C₃ k δ ‖v₁ - v₂‖_W`. -/
lemma op_diff (h : StepData k u δ B A lam N Ψ) {v w : ℂ → C2}
    (hv : ContinuousOn v (closedBall 0 1)) (hw : ContinuousOn w (closedBall 0 1))
    (hvu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ 2 * C₁ * A * W lam N z)
    (hwu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ 2 * C₁ * A * W lam N z) {J : ℝ} (hJ : 0 ≤ J)
    (hvw : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - w z‖ ≤ J * W lam N z) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖op (kernel lam N) (fun y => Q k v y - Q k w y) z‖ ≤ 16 * C₃ * k * δ * J * W lam N z := by
  have hA := h.A0
  have hB := h.B1
  have hδ := h.δ0
  have pC₃ := C₃_pos
  have hω := W_pos lam N hz
  have h1 := two_scale_pointwise h.lam1 h.N1 (f := fun y => Q k v y - Q k w y)
    (M₁ := C₃ * k * J * B ^ 4) (M₂ := C₃ * k * J * A ^ 2) (by positivity) (by positivity)
    (fun y hy => h.Q_diff hv hw hvu hwu hJ hvw hy) hz
  refine h1.trans ?_
  gcongr
  calc 2 * (C₃ * k * J * B ^ 4) / √lam + 8 * (C₃ * k * J * A ^ 2) / N
      = C₃ * k * J * (2 * (B ^ 4 / √lam) + 8 * (A ^ 2 / N)) := by ring
    _ ≤ C₃ * k * J * (2 * δ + 8 * δ) := by rw [h.A2N]; gcongr; exact h.lamB
    _ ≤ C₃ * k * J * (16 * δ) := by gcongr; linarith
    _ = _ := by ring

/-- For `w` in the ball `𝓑_W`, i.e. `‖w‖_W ≤ A/16`, the map `u + Ψ + w` satisfies
`‖(u + Ψ + w) - u‖_W ≤ 2 C₁ A`. -/
lemma near (h : StepData k u δ B A lam N Ψ) {w : ℂ → C2}
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ A / 16 * W lam N z) :
    ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z + Ψ z + w z - u z‖ ≤ 2 * C₁ * A * W lam N z := by
  intro z hz
  have hAW : 0 < A * W lam N z := mul_pos h.A0 (W_pos lam N hz)
  have e : u z + Ψ z + w z - u z = Ψ z + w z := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  nlinarith [h.ΨW z hz, hw z hz, one_le_C₁]

/-- **Step 1.** The fixed point `w ∈ 𝓑_W` of `w ↦ 𝒯(Q_k(u + Ψ + w) - Q_k(u))` gives a solution
`v = u + Ψ + w` on `D̄₁` with `t_v ≥ 5/8`, and `w` satisfies (4.7): `‖w‖_W ≤ C₄ k δ A`. -/
theorem exists_solution (h : StepData k u δ B A lam N Ψ) :
    ∃ w : ℂ → C2, ContinuousOn w (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ A / 16 * W lam N z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ C₄ * k * δ * A * W lam N z) ∧
      IsSolution k (fun z => u z + Ψ z + w z) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, 5 / 8 ≤ t (fun z => u z + Ψ z + w z) z := by
  have hA := h.A0
  have hl := h.lam0
  have hC := C₁_pos
  have pC₃ := C₃_pos
  have hδ := h.δ0
  have hgk := goodKernel_kernel lam N
  have hu := h.hu
  obtain ⟨-, -, hs6, -⟩ := small h.hk h.δs
  have hΨc : ContinuousOn Ψ (closedBall 0 1) := h.Ψh.continuous.continuousOn
  -- `16 C₃ k δ = C₄ k δ / (2 C₁) ≤ 1/2`
  have h165 : 16 * C₃ * k * δ * (2 * C₁) = C₄ * k * δ := by unfold C₄; ring
  have hhalf : 16 * C₃ * k * δ ≤ 1 / 2 := by
    have h0 : 0 ≤ 16 * C₃ * k * δ := by positivity
    nlinarith [one_le_C₁]
  have hu0 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z - u z‖ ≤ 2 * C₁ * A * W lam N z := by
    intro z hz
    rw [sub_self, norm_zero]; have := W_pos lam N hz; positivity
  have hQc : ∀ {v : ℂ → C2}, ContinuousOn v (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖v z - u z‖ ≤ 2 * C₁ * A * W lam N z) →
      ContinuousOn (Q k v) (closedBall 0 1) := fun hv hvu =>
    continuousOn_Q hv fun z hz => by linarith [(h.ball_bounds hv hvu).2 z hz]
  have hQu := hQc hu.cont hu0
  have hvc : ∀ {w : ℂ → C2}, ContinuousOn w (closedBall 0 1) →
      ContinuousOn (fun z => u z + Ψ z + w z) (closedBall 0 1) := fun hw =>
    (hu.cont.add hΨc).add hw
  let S : (ℂ → C2) → ℂ → C2 := fun w =>
    op (kernel lam N) fun y => Q k (fun z => u z + Ψ z + w z) y - Q k u y
  -- `‖S(w)‖_W ≤ C₄ k δ A`
  have hSb : ∀ w : ℂ → C2, ContinuousOn w (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ A / 16 * W lam N z) →
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖S w z‖ ≤ C₄ * k * δ * A * W lam N z := by
    intro w hwc hw z hz
    refine (h.op_diff (hvc hwc) hu.cont (h.near hw) hu0 (by positivity) (h.near hw) hz).trans_eq ?_
    rw [← h165]; ring
  obtain ⟨w, hwc, hwb, hwS⟩ := fixed_point (wt := W lam N) (S := S) (v₀ := fun _ => 0) (q := 1 / 2)
    (r := A / 16) (fun z hz => ⟨(W_pos lam N hz).le, W_le_one hl N hz⟩) continuousOn_const
    (by norm_num) (by norm_num) (by positivity)
    (by
      intro w hwc hw
      simp only [sub_zero] at hw ⊢
      refine ⟨op_continuousOn hgk ((hQc (hvc hwc) (h.near hw)).sub hQu), fun z hz => ?_⟩
      have hω := W_pos lam N hz
      refine (hSb w hwc hw z hz).trans ?_
      gcongr
      nlinarith)
    (by
      intro w w' hwc hw hwc' hw' J hJ hww z hz
      simp only [sub_zero] at hw hw'
      have hω := W_pos lam N hz
      have h1 : S w z - S w' z = op (kernel lam N) (fun y => Q k (fun z => u z + Ψ z + w z) y -
          Q k (fun z => u z + Ψ z + w' z) y) z :=
        op_sub_sub hgk (hQc (hvc hwc) (h.near hw)) (hQc (hvc hwc') (h.near hw')) hQu hz
      rw [h1]
      refine (h.op_diff (hvc hwc) (hvc hwc') (h.near hw) (h.near hw') hJ (fun z hz => ?_)
        hz).trans ?_
      · rw [add_sub_add_left_eq_sub]; exact hww z hz
      · gcongr)
  simp only [sub_zero] at hwb
  have hvu := h.near hwb
  obtain ⟨-, ht⟩ := h.ball_bounds (hvc hwc) hvu
  have hQv := hQc (hvc hwc) hvu
  refine ⟨w, hwc, hwb, fun z hz => ?_, ⟨hvc hwc, fun z hz => by linarith [ht z hz], ?_⟩, ht⟩
  · rw [← hwS z hz]; exact hSb w hwc hwb z hz
  · -- the equation `∂̄v = ∂̄u + ∂̄Ψ + ∂̄w = Q_k(v)`
    have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
    have hd := hQv.sub hQu
    have e1 : DbarOn 1 u (Q k u) := hu.eq
    have e2 : DbarOn 1 Ψ fun _ => 0 := dbarOn_holo h.Ψh
    have e3 : DbarOn 1 (S w) fun y => Q k (fun z => u z + Ψ z + w z) y - Q k u y :=
      op_dbarEq hgk hd
    have e4 := (e1.add e2 (hu.cont.mono hsub) (hΨc.mono hsub) (hQu.mono hsub)
      continuousOn_const).add e3 ((hu.cont.mono hsub).add (hΨc.mono hsub))
      ((op_continuousOn hgk hd).mono hsub) ((hQu.mono hsub).add continuousOn_const) (hd.mono hsub)
    refine (dbarOn_one _ _).mp (e4.congr (fun z hz => ?_) fun z _ => ?_)
    · simp only [hwS z (hsub hz)]
    · simp only [add_zero]; abel

/-! ### Step 2: controlling `|X_v|²` -/

/-- `‖X_v - X_u - X_Ψ‖_∞ ≤ 4√2 C₁ (BA/N + C₄ k δ A²/N) ≤ 4√2 C₁ (1 + C₄ k) δ²`. -/
lemma X_cross (h : StepData k u δ B A lam N Ψ) {w : ℂ → C2} (hw : ContinuousOn w (closedBall 0 1))
    (hw1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ A / 16 * W lam N z)
    (hw2 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ C₄ * k * δ * A * W lam N z) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    ‖X (fun z => u z + Ψ z + w z) (r * cexp (θ * I)) - X u (r * cexp (θ * I)) -
        X Ψ (r * cexp (θ * I))‖ ≤ 4 * √2 * C₁ * (1 + C₄ * k) * δ ^ 2 := by
  have hA := h.A0
  have hB := h.B1
  have hδ := h.δ0
  have hN0 := h.N0
  have hl := h.lam0
  have hC := C₁_pos
  have hC1 := one_le_C₁
  have pC₄ := C₄_pos
  have hΨc : ContinuousOn Ψ (closedBall 0 1) := h.Ψh.continuous.continuousOn
  have hv : ContinuousOn (fun z => u z + Ψ z + w z) (closedBall 0 1) := (h.hu.cont.add hΨc).add hw
  set v : ℂ → C2 := fun z => u z + Ψ z + w z with hvdef
  have hpt : ∀ z ∈ closedBall (0 : ℂ) 1, ‖F (v z) - F (u z) - F (Ψ z)‖ ≤
      4 * √2 * C₁ * (B * A) * W lam N z +
        4 * √2 * C₁ * (C₄ * k * δ * A ^ 2) * W lam N z ^ 2 := by
    intro z hz
    have hW := W_pos lam N hz
    set om := W lam N z
    have hAW : 0 < A * om := mul_pos hA hW
    have hvz : v z = u z + (Ψ z + w z) := by simp only [hvdef]; abel
    have b1 := h.uB z hz
    have b2 := h.ΨW z hz
    have b3 := hw1 z hz
    have b4 := hw2 z hz
    -- `|Ψ| + |w| ≤ 2 C₁ A W` and `2|Ψ| + |w| ≤ 4 C₁ A W`
    have b5 : ‖Ψ z + w z‖ ≤ 2 * C₁ * A * om := (norm_add_le _ _).trans (by nlinarith)
    have b6 : ‖Ψ z + w z‖ + ‖Ψ z‖ ≤ 4 * C₁ * A * om := by
      have := norm_add_le (Ψ z) (w z)
      nlinarith
    have c1 := norm_F_add_le (u z) (Ψ z + w z)
    have c2 := norm_F_sub_le (Ψ z + w z) (Ψ z)
    rw [add_sub_cancel_left] at c2
    have d1 : ‖F (u z + (Ψ z + w z)) - F (u z) - F (Ψ z + w z)‖ ≤
        4 * √2 * C₁ * (B * A) * om := by
      refine c1.trans ?_
      calc 2 * √2 * ‖u z‖ * ‖Ψ z + w z‖ ≤ 2 * √2 * B * (2 * C₁ * A * om) := by gcongr
        _ = _ := by ring
    have d2 : ‖F (Ψ z + w z) - F (Ψ z)‖ ≤ 4 * √2 * C₁ * (C₄ * k * δ * A ^ 2) * om ^ 2 := by
      refine c2.trans ?_
      calc √2 * (‖Ψ z + w z‖ + ‖Ψ z‖) * ‖w z‖
          ≤ √2 * (4 * C₁ * A * om) * (C₄ * k * δ * A * om) := by gcongr
        _ = _ := by ring
    have hsplit : F (v z) - F (u z) - F (Ψ z) = (F (u z + (Ψ z + w z)) - F (u z) - F (Ψ z + w z)) +
        (F (Ψ z + w z) - F (Ψ z)) := by rw [hvz]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add d1 d2)
  have hmaj : IntervalIntegrable (fun s : ℝ => 4 * √2 * C₁ * (B * A) * W lam N (s : ℂ) +
      4 * √2 * C₁ * (C₄ * k * δ * A ^ 2) * W lam N (s : ℂ) ^ 2) volume 0 r :=
    ((intervalIntegrable_W lam N hr.1 hr.2).const_mul _).add
      ((intervalIntegrable_W_sq lam N hr).const_mul _)
  have h1 := norm_X_cross_le h.hu.cont hv hΨc hr hmaj θ fun s hs => by
    have := hpt _ (polar_mem (θ := θ) hs)
    rwa [W_polar lam N hs.1] at this
  have h2 := (integral_profile hl h.N1 (a := 4 * √2 * C₁ * (B * A))
    (b := 4 * √2 * C₁ * (C₄ * k * δ * A ^ 2)) (by positivity) (by positivity) hr).2
  refine h1.trans (h2.trans ?_)
  calc (4 * √2 * C₁ * (B * A) + 4 * √2 * C₁ * (C₄ * k * δ * A ^ 2)) / N
      = 4 * √2 * C₁ * (B * A / N + C₄ * k * δ * (A ^ 2 / N)) := by ring
    _ ≤ 4 * √2 * C₁ * (δ ^ 2 + C₄ * k * δ * δ) := by rw [h.A2N]; gcongr; exact h.BAN
    _ = _ := by ring

/-- **Step 2**: `|X_v|² ≤ |X_u|² + (2 + C₅ k) δ²` and `|X_v| ≤ 1/4 + 3δ/4` for `v = u + Ψ + w`. -/
lemma X_size (h : StepData k u δ B A lam N Ψ) {w : ℂ → C2} (hw : ContinuousOn w (closedBall 0 1))
    (hw1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ A / 16 * W lam N z)
    (hw2 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ C₄ * k * δ * A * W lam N z)
    (hXu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖X u z‖ ≤ 1 / 4) {σ : ℝ → C2}
    (hdir : ∀ θ ψ : ℝ, ‖reVec (cexp (ψ * I) • F (σ θ))‖ = 1 ∧
      |(inner ℝ (X u (cexp (θ * I))) (reVec (cexp (ψ * I) • F (σ θ))) : ℝ)| < δ)
    (hY : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      ‖X Ψ (r * cexp (θ * I)) - (A ^ 2) • BoundaryWave.Y N σ r θ‖ ≤ δ ^ 2) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖X (fun z => u z + Ψ z + w z) z‖ ^ 2 ≤ ‖X u z‖ ^ 2 + (2 + C₅ * k) * δ ^ 2 ∧
      ‖X (fun z => u z + Ψ z + w z) z‖ ≤ 1 / 4 + 3 / 4 * δ := by
  have hδ := h.δ0
  have hδ1 := h.δ1
  have hC := C₁_pos
  have pC₄ := C₄_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h.hk
  obtain ⟨-, -, -, hs7⟩ := small h.hk h.δs
  -- `K + 1 ≤ C₅ k` for the constant `K = 4√2 C₁ (1 + C₄ k)` of `X_cross`
  have h4 : 0 ≤ 4 * √2 * C₁ := by positivity
  have h5 : 4 * √2 * C₁ * (1 + C₄ * k) + 1 ≤ C₅ * k := by
    unfold C₅
    nlinarith
  have h6 : (4 * √2 * C₁ * (1 + C₄ * k) + 1) * δ ^ 2 ≤ C₅ * k * δ ^ 2 := by gcongr
  have h7 : C₅ * k * δ ^ 2 ≤ δ / 4 := by
    calc C₅ * k * δ ^ 2 = C₅ * k * δ * δ := by ring
      _ ≤ 1 / 4 * δ := by gcongr
      _ = _ := by ring
  obtain ⟨g1, g2⟩ := size_estimate hδ hδ1 h.N0 h.A2 h.B2N h.hu.cont h.uB hXu hdir hY
    (fun r hr θ => h.X_cross hw hw1 hw2 hr θ) (by linarith) hz
  exact ⟨by linarith [sq_nonneg δ], by linarith⟩

/-! ### Step 3: the lower bound on the annulus and interior stability -/

/-- `|v| ≥ A/8` where `|Ψ| ≥ (7/32) A`. -/
lemma lower_bound (h : StepData k u δ B A lam N Ψ) {w : ℂ → C2}
    (hw1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ ≤ A / 16 * W lam N z) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hΨ : 7 / 32 * A ≤ ‖Ψ z‖) : A / 8 ≤ ‖u z + Ψ z + w z‖ := by
  have hA := h.A0
  have h1 : ‖w z‖ ≤ A / 16 := by
    calc ‖w z‖ ≤ A / 16 * W lam N z := hw1 z hz
      _ ≤ A / 16 * 1 := by gcongr; exact W_le_one h.lam0 N hz
      _ = A / 16 := mul_one _
  have h2 := h.uB z hz
  have h3 := h.BA
  have h4 : ‖Ψ z‖ ≤ ‖u z + Ψ z + w z‖ + ‖u z‖ + ‖w z‖ := by
    have e1 : Ψ z = u z + Ψ z + w z - u z - w z := by abel
    calc ‖Ψ z‖ = ‖u z + Ψ z + w z - u z - w z‖ := by rw [← e1]
      _ ≤ ‖u z + Ψ z + w z - u z‖ + ‖w z‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  linarith

end StepData

/-! ## Elementary inequalities -/

/-- `(1 + s)² e^{-s/4} ≤ C₁`, in the form `(1 + s)² ≤ C₁ e^{s/4}`. -/
lemma sq_le_exp {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ 2 ≤ C₁ * Real.exp (s / 4) := by
  have h := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ s / 4)
  unfold C₁
  nlinarith

/-- `|z|^{N-m} ≤ C₁ W(z)` for `N ≥ 4 λ + 2 m`. -/
lemma pow_le_W {lam : ℝ} (hl : 0 ≤ lam) {N m : ℕ} (hN : 4 * lam + 2 * m ≤ N) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : ‖z‖ ^ (N - m) ≤ C₁ * W lam N z := by
  have hC := C₁_pos
  have hd := d_nonneg hz
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmN : m ≤ N := by
    have : (m : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNd : 0 ≤ N * d z := mul_nonneg (Nat.cast_nonneg N) hd
  have h1 : ‖z‖ ≤ Real.exp (-d z / 2) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp ?_
    rw [← Real.exp_natCast_mul]
    have h2 := Real.add_one_le_exp (-d z)
    have h3 : ((2 : ℕ) : ℝ) * (-d z / 2) = -d z := by push_cast; ring
    rw [h3]
    have h4 : ‖z‖ ^ 2 = 1 - d z := by simp only [d]; ring
    linarith
  have h2 : ‖z‖ ^ (N - m) ≤ Real.exp (-(N * d z) / 4) * E lam z := by
    calc ‖z‖ ^ (N - m) ≤ Real.exp (-d z / 2) ^ (N - m) := pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = Real.exp (((N : ℝ) - m) * (-d z / 2)) := by rw [← Real.exp_natCast_mul, Nat.cast_sub hmN]
      _ ≤ Real.exp (-(N * d z) / 4 + -lam * d z) := by
          rw [Real.exp_le_exp]
          nlinarith [mul_nonneg (by linarith : 0 ≤ (N : ℝ) - 4 * lam - 2 * m) hd]
      _ = _ := by rw [Real.exp_add, E]
  have h3 : Real.exp (-(N * d z) / 4) ≤ C₁ / (1 + N * d z) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(N * d z) / 4) * (1 + N * d z) ^ 2
        ≤ Real.exp (-(N * d z) / 4) * (C₁ * Real.exp (N * d z / 4)) := by
          gcongr; exact sq_le_exp hNd
      _ = C₁ * (Real.exp (-(N * d z) / 4) * Real.exp (N * d z / 4)) := by ring
      _ = C₁ := by rw [← Real.exp_add]; ring_nf; simp
  have hE := E_pos lam z
  calc ‖z‖ ^ (N - m) ≤ C₁ / (1 + N * d z) ^ 2 * E lam z := h2.trans (by gcongr)
    _ = C₁ * W lam N z := by rw [W]; ring

/-- `r^N ≥ 1/4` for `r ≥ 1 - 1/N`, `N ≥ 2`. -/
lemma quarter_le_pow {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 1 - 1 / N ≤ r) : 1 / 4 ≤ r ^ N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : (1 : ℝ) / N ≤ 1 / 2 := by gcongr
  have h0 : 0 ≤ 1 + -(1 / (N : ℝ)) := by linarith
  have h2 := one_add_mul_self_le_rpow_one_add (s := -(1 / (N : ℝ))) (by linarith)
    (p := N / 2) (by linarith)
  have h3 : 1 + (N : ℝ) / 2 * -(1 / N) = 1 / 2 := by field_simp; norm_num
  rw [h3] at h2
  have h4 : ((1 + -(1 / (N : ℝ))) ^ ((N : ℝ) / 2)) ^ 2 = (1 + -(1 / (N : ℝ))) ^ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    congr 1; push_cast; ring
  calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
    _ ≤ ((1 + -(1 / (N : ℝ))) ^ ((N : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    _ = (1 + -(1 / (N : ℝ))) ^ N := h4
    _ ≤ r ^ N := pow_le_pow_left₀ h0 (by linarith) N

/-! ## Assembling the proof -/

lemma contDiff_polyMap (P : Fin 2 → Polynomial ℂ) : ContDiff ℂ 1 (BoundaryWave.polyMap P) := by
  refine contDiff_euclidean.mpr fun i => ?_
  have h : ContDiff ℂ 1 fun x : ℂ => Polynomial.aeval x (P i) :=
    Polynomial.contDiff_aeval (𝕜 := ℂ) (P i) 1
  have e : (fun x => BoundaryWave.polyMap P x i) = fun x : ℂ => Polynomial.aeval x (P i) := by
    funext x
    simp [BoundaryWave.polyMap, Polynomial.coe_aeval_eq_eval]
  rw [e]
  exact h

/-- `X_{A v} = A² X_v` for real `A`. -/
lemma X_real_smul (A : ℝ) (v : ℂ → C2) (z : ℂ) :
    X (fun z => (A : ℂ) • v z) z = (A ^ 2) • X v z := by
  have h1 : ∀ s : ℝ, z • F ((A : ℂ) • v (s * z)) = ((A ^ 2 : ℝ) : ℂ) • (z • F (v (s * z))) := by
    intro s
    have : F ((A : ℂ) • v (s * z)) = (A : ℂ) ^ 2 • F (v (s * z)) := BoundaryWave.F_smul _ _
    rw [this, smul_comm]; push_cast; rfl
  simp only [X, h1]
  rw [intervalIntegral.integral_smul]
  exact BoundaryWave.reVec_real_smul _ _

/-- `|X_{w} - X_{v}| ≤ √2 S ε` on `D̄₁` if `|w| + |v| ≤ S` and `|w - v| ≤ ε`, from (2.12). -/
lemma X_lipschitz {v w : ℂ → C2} (hv : ContinuousOn v (closedBall 0 1))
    (hw : ContinuousOn w (closedBall 0 1)) {S ε : ℝ} (hS : 0 ≤ S) (hε : 0 ≤ ε)
    (hsum : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z‖ + ‖v z‖ ≤ S)
    (hwv : ∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - v z‖ ≤ ε) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : ‖X w z - X v z‖ ≤ √2 * (S * ε) := by
  have hr : ‖z‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg z, mem_closedBall_zero_iff.mp hz⟩
  have h1 := norm_X_sub_le hw hv (θ := Complex.arg z) hr
  rw [polar_form] at h1
  have h2 : ‖∫ s in (0 : ℝ)..‖z‖, (‖w (s * cexp (Complex.arg z * I))‖ +
      ‖v (s * cexp (Complex.arg z * I))‖) * ‖w (s * cexp (Complex.arg z * I)) -
        v (s * cexp (Complex.arg z * I))‖‖ ≤ (S * ε) * |‖z‖ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le hr.1] at hs
    have hm := polar_mem (θ := Complex.arg z) (⟨hs.1.le, hs.2.trans hr.2⟩ : s ∈ Icc (0 : ℝ) 1)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (hsum _ hm) (hwv _ hm) (norm_nonneg _) hS
  refine h1.trans ?_
  calc √2 * _ ≤ √2 * ((S * ε) * |‖z‖ - 0|) := by
        gcongr; exact (le_abs_self _).trans h2
    _ ≤ √2 * ((S * ε) * 1) := by
        gcongr; rw [sub_zero, abs_of_nonneg hr.1]; exact hr.2
    _ = _ := by rw [mul_one]

/-- `W ≤ (1 + N (1 - r_*²))⁻²` on `D̄_{r_*}`. -/
lemma W_le_inner {lam : ℝ} (hl : 0 ≤ lam) (N : ℕ) {rs : ℝ} (h0 : 0 < rs) (h1 : rs < 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) rs) : W lam N z ≤ 1 / (1 + N * (1 - rs ^ 2)) ^ 2 := by
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := closedBall_subset_closedBall h1.le hz
  have hzr := mem_closedBall_zero_iff.mp hz
  have hc : 0 < 1 - rs ^ 2 := by nlinarith
  have hd : 1 - rs ^ 2 ≤ d z := by
    simp only [d]
    have := pow_le_pow_left₀ (norm_nonneg z) hzr 2
    linarith
  have hE := E_le_one hl hz1
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [W]
  gcongr

/-- The threshold for `N`: all conditions of (4.5) hold from some `N₀` on, with `A = √(δN)`. -/
lemma exists_threshold {δ B lam a η rs : ℝ} (m : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 1 ≤ B)
    (hl : 0 ≤ lam) (ha : 0 ≤ a) (hη : 0 < η) (hrs0 : 0 < rs) (hrs1 : rs < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N ∧ a ≤ N ∧ 4 * lam + 2 * m ≤ N ∧ 32 * B ≤ √(δ * N) ∧
      B * √(δ * N) / N ≤ δ ^ 2 ∧ rs < 1 - 1 / N ∧
      2 * C₁ * √(δ * N) / (1 + N * (1 - rs ^ 2)) ^ 2 < η / 2 := by
  have hC := C₁_pos
  set c := 1 - rs ^ 2 with hc
  have hc0 : 0 < c := by rw [hc]; nlinarith
  have hrs' : 0 < 1 - rs := by linarith
  have p2 : 0 ≤ 4 * lam + 2 * (m : ℝ) := by positivity
  have p3 : 0 ≤ (32 * B) ^ 2 / δ := by positivity
  have p4 : 0 ≤ B ^ 2 / δ ^ 3 := by positivity
  have p5 : 0 ≤ 2 / (1 - rs) := by positivity
  have p6 : 0 ≤ 5 * C₁ / (c ^ 2 * η) := by positivity
  refine ⟨⌈a + (4 * lam + 2 * m) + (32 * B) ^ 2 / δ + B ^ 2 / δ ^ 3 + 2 / (1 - rs) +
    5 * C₁ / (c ^ 2 * η) + 2⌉₊, fun N hN => ?_⟩
  have hTN := Nat.ceil_le.mp hN
  have n3 : (32 * B) ^ 2 / δ ≤ N := by linarith
  have n4 : B ^ 2 / δ ^ 3 ≤ N := by linarith
  have n5 : 2 / (1 - rs) ≤ N := by linarith
  have n6 : 5 * C₁ / (c ^ 2 * η) ≤ N := by linarith
  have n7 : (2 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hA2 : √(δ * N) ^ 2 = δ * N := Real.sq_sqrt (by positivity)
  refine ⟨by exact_mod_cast n7, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [div_le_iff₀ hδ] at n3; linarith
  · refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    rw [div_le_iff₀ (by positivity)] at n4
    rw [div_pow, mul_pow, hA2, div_le_iff₀ (by positivity)]
    calc B ^ 2 * (δ * N) ≤ N * δ ^ 3 * (δ * N) := by gcongr
      _ = _ := by ring
  · rw [div_le_iff₀ hrs'] at n5
    have : 1 / (N : ℝ) < 1 - rs := by rw [div_lt_iff₀ hN0]; linarith
    linarith
  · have hAN : √(δ * N) ≤ N := by
      rw [Real.sqrt_le_left hN0.le]
      nlinarith
    have hNc : 0 < N * c := by positivity
    rw [div_le_iff₀ (by positivity)] at n6
    calc 2 * C₁ * √(δ * N) / (1 + N * c) ^ 2 ≤ 2 * C₁ * N / (N * c) ^ 2 := by
          gcongr; linarith
      _ = 2 * C₁ / (N * c ^ 2) := by field_simp
      _ < η / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith

/-- `λ ≥ 1` with `B⁴ / √λ ≤ δ`. -/
lemma exists_lam (B : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ lam : ℝ, 1 ≤ lam ∧ B ^ 4 / √lam ≤ δ := by
  refine ⟨max 1 ((B ^ 4 / δ) ^ 2), le_max_left _ _, ?_⟩
  set lam := max 1 ((B ^ 4 / δ) ^ 2)
  have hl1 : 1 ≤ lam := le_max_left _ _
  have hsl : 0 < √lam := Real.sqrt_pos.mpr (by linarith)
  have h1 : B ^ 4 / δ ≤ √lam := by
    rw [Real.le_sqrt (by positivity) (by linarith)]; exact le_max_right _ _
  rw [div_le_iff₀ hδ] at h1
  rw [div_le_iff₀ hsl]; linarith

/-- The choices made in the proof: `σ` from Lemma 12, the wave `P_N` from Lemma 13, then `λ`, and
finally every large `N`. -/
lemma exists_data {k : ℕ} (hk : 1 ≤ k) {u : ℂ → C2} (hu : IsSolution k u)
    (hXu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖X u z‖ ≤ 1 / 4) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ deltaStar k) {rs : ℝ} (hrs0 : 0 < rs) (hrs1 : rs < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N ∧ rs < 1 - 1 / N ∧
      2 * C₁ * √(δ * N) / (1 + N * (1 - rs ^ 2)) ^ 2 < η / 2 ∧
      ∃ (B lam : ℝ) (Ψ : ℂ → C2) (σ : ℝ → C2), StepData k u δ B √(δ * N) lam N Ψ ∧
        (∀ θ ψ : ℝ, ‖reVec (cexp (ψ * I) • F (σ θ))‖ = 1 ∧
          |(inner ℝ (X u (cexp (θ * I))) (reVec (cexp (ψ * I) • F (σ θ))) : ℝ)| < δ) ∧
        (∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
          ‖X Ψ (r * cexp (θ * I)) - (√(δ * N) ^ 2) • BoundaryWave.Y N σ r θ‖ ≤ δ ^ 2) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, 1 - 1 / N ≤ ‖z‖ → 7 / 32 * √(δ * N) ≤ ‖Ψ z‖ := by
  have hC := C₁_pos
  have hδ16 : δ ≤ 1 / 16 := (small hk hδ).1
  obtain ⟨σ, hσc, hσp, hσ1, hdir⟩ := lemma12 _ (contDiff_boundary hu) (periodic_boundary u) δ hδ0
  obtain ⟨m, Cσ, hCσ, Hw⟩ := BoundaryWave.lemma13 σ hσc.continuous hσp hσ1 δ hδ0 hδ16
  have hCσ0 : 0 < Cσ := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hu.cont
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hB1 : 1 ≤ 1 + M := by linarith
  obtain ⟨lam, hl1, hlamB⟩ := exists_lam (1 + M) hδ0
  have hl0 : 0 ≤ lam := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_threshold (a := 6 * Cσ / δ) m hδ0 (by linarith) hB1 hl0
    (by positivity) hη hrs0 hrs1
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN2, n1, n2, hBA, hBAN, hrsN, hηN⟩ := hN₀ N hN
  have hN0 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  obtain ⟨-, P, hP⟩ := Hw N n1
  set A := √(δ * N) with hA
  have hA2 : A ^ 2 = δ * N := Real.sq_sqrt (by positivity)
  have hA0 : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hΨn : ∀ z, ‖(A : ℂ) • BoundaryWave.polyMap P z‖ = A * ‖BoundaryWave.polyMap P z‖ :=
    fun z => by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
  have hPz : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖BoundaryWave.polyMap P z‖ ≤ (1 + δ / 6) * ‖z‖ ^ (N - m) ∧
      (1 - 1 / N ≤ ‖z‖ → (1 - δ / 3) * ‖z‖ ^ N ≤ ‖BoundaryWave.polyMap P z‖) := by
    intro z hz
    have h1 := hP ‖z‖ ⟨norm_nonneg z, mem_closedBall_zero_iff.mp hz⟩ (Complex.arg z)
    rw [polar_form] at h1
    exact ⟨h1.1, h1.2.1⟩
  have ut : ∀ z ∈ closedBall (0 : ℂ) 1, 3 / 4 ≤ t u z := by
    intro z hz
    have h1 : |X u z 2| ≤ ‖X u z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X u z) 2
    have h2 := (abs_le.mp (h1.trans (hXu z hz))).1
    simp only [t]; linarith
  -- `|Ψ| ≤ (1 + δ/6) C₁ A W ≤ (3/2) C₁ A W`
  have hΨW : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖(A : ℂ) • BoundaryWave.polyMap P z‖ ≤ 3 / 2 * C₁ * A * W lam N z := by
    intro z hz
    have hW := W_pos lam N hz
    have h2 := pow_le_W hl0 n2 hz
    rw [hΨn]
    calc A * ‖BoundaryWave.polyMap P z‖ ≤ A * ((1 + δ / 6) * (C₁ * W lam N z)) := by
          gcongr; exact (hPz z hz).1.trans (by gcongr)
      _ ≤ A * (3 / 2 * (C₁ * W lam N z)) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨hN2, hrsN, hηN, 1 + M, lam, fun z => (A : ℂ) • BoundaryWave.polyMap P z, σ,
    ⟨hk, hu, ut, fun z hz => by linarith [hM z hz], hB1, hδ0, hδ, hl1, hlamB, by omega, hA0, hA2,
      hBA, hBAN, (contDiff_const (c := (A : ℂ))).smul (contDiff_polyMap P), hΨW⟩, hdir, ?_, ?_⟩
  · -- estimate (4.8)
    intro r hr θ
    rw [X_real_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), hA2]
    calc δ * N * ‖X (BoundaryWave.polyMap P) (r * cexp (θ * I)) - BoundaryWave.Y N σ r θ‖
        ≤ δ * N * (δ / N) := by gcongr; exact (hP r hr θ).2.2
      _ = δ ^ 2 := by field_simp
  · intro z hz hzr
    rw [hΨn]
    have h1 := (hPz z hz).2 hzr
    have h2 := quarter_le_pow hN2 hzr
    calc 7 / 32 * A = A * (7 / 8 * (1 / 4)) := by ring
      _ ≤ A * ((1 - δ / 3) * ‖z‖ ^ N) := by gcongr <;> linarith
      _ ≤ _ := by gcongr

/-- The solution `v` before the zeros are removed. -/
lemma exists_solution_v {k : ℕ} {u : ℂ → C2}
    (hXu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖X u z‖ ≤ 1 / 4) {δ B lam : ℝ} {N : ℕ} {Ψ : ℂ → C2}
    (hdata : StepData k u δ B √(δ * N) lam N Ψ) {σ : ℝ → C2}
    (hdir : ∀ θ ψ : ℝ, ‖reVec (cexp (ψ * I) • F (σ θ))‖ = 1 ∧
      |(inner ℝ (X u (cexp (θ * I))) (reVec (cexp (ψ * I) • F (σ θ))) : ℝ)| < δ)
    (hY : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      ‖X Ψ (r * cexp (θ * I)) - (√(δ * N) ^ 2) • BoundaryWave.Y N σ r θ‖ ≤ δ ^ 2)
    (hΨl : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - 1 / N ≤ ‖z‖ → 7 / 32 * √(δ * N) ≤ ‖Ψ z‖)
    {rs η : ℝ} (hrs0 : 0 < rs) (hrs1 : rs < 1)
    (hηN : 2 * C₁ * √(δ * N) / (1 + N * (1 - rs ^ 2)) ^ 2 < η / 2) :
    ∃ v, IsSolution k v ∧ (∀ z ∈ closedBall (0 : ℂ) 1, 5 / 8 ≤ t v z) ∧
      (∃ κ < η / 2, ∀ z ∈ closedBall (0 : ℂ) rs, ‖v z - u z‖ ≤ κ) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖X v z‖ ^ 2 ≤ ‖X u z‖ ^ 2 + (2 + C₅ * k) * δ ^ 2) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖X v z‖ ≤ 1 / 4 + 3 / 4 * δ) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ 3 * C₁ * √(δ * N)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, 1 - 1 / N ≤ ‖z‖ → √(δ * N) / 8 ≤ ‖v z‖ := by
  obtain ⟨w, hwc, hw1, hw2, hv, hvt⟩ := hdata.exists_solution
  have hA0 := hdata.A0
  have hC := C₁_pos
  have hX := fun z (hz : z ∈ closedBall (0 : ℂ) 1) => hdata.X_size hwc hw1 hw2 hXu hdir hY hz
  have hnear := hdata.near hw1
  refine ⟨fun z => u z + Ψ z + w z, hv, hvt, ⟨_, hηN, fun z hz => ?_⟩, fun z hz => (hX z hz).1,
    fun z hz => (hX z hz).2, fun z hz => ?_, fun z hz hzr => hdata.lower_bound hw1 hz (hΨl z hz hzr)⟩
  · have h1 := W_le_inner hdata.lam0 N hrs0 hrs1 hz
    calc ‖u z + Ψ z + w z - u z‖ ≤ 2 * C₁ * √(δ * N) * W lam N z :=
          hnear z (closedBall_subset_closedBall hrs1.le hz)
      _ ≤ 2 * C₁ * √(δ * N) * (1 / (1 + N * (1 - rs ^ 2)) ^ 2) := by gcongr
      _ = _ := by ring
  · -- `|v| ≤ B + 2 C₁ A ≤ 3 C₁ A`
    have h1 := (hdata.ball_bounds hv.cont hnear).1 z hz
    have h2 : 2 * C₁ * √(δ * N) * W lam N z ≤ 2 * C₁ * √(δ * N) * 1 := by
      gcongr; exact W_le_one hdata.lam0 N hz
    have h3 : B ≤ C₁ * √(δ * N) := by nlinarith [hdata.BA, one_le_C₁, hdata.B1]
    linarith

/-- The last step: Lemma 11 applied to `v` with the tolerance
`η₀ = min {η/2, A/16, δ²/(10 C₁ A)}`. -/
lemma remove_zeros {k : ℕ} {v : ℂ → C2} (hv : IsSolution k v)
    (hvt : ∀ z ∈ closedBall (0 : ℂ) 1, 5 / 8 ≤ t v z) {δ η A : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hη : 0 < η) (hA : 0 < A) (hXv : ∀ z ∈ closedBall (0 : ℂ) 1, ‖X v z‖ ≤ 1 / 4 + 3 / 4 * δ)
    (hvA : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ 3 * C₁ * A) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ u', IsSolution k u' ∧ (∃ ε' < η / 2, ∀ z ∈ closedBall (0 : ℂ) 1, ‖u' z - v z‖ ≤ ε') ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖u' z - v z‖ ≤ A / 16) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖X u' z‖ ^ 2 ≤ ‖X v z‖ ^ 2 + δ ^ 2) ∧
      ∀ z ∈ closedBall (0 : ℂ) R, u' z ≠ 0 := by
  have hC := C₁_pos
  have hC1 := one_le_C₁
  set η₀ := min (min (η / 2) (A / 16)) (δ ^ 2 / (10 * C₁ * A)) with hη₀
  have hη0 : 0 < η₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hη1 : η₀ ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η₀ ≤ A / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η₀ ≤ δ ^ 2 / (10 * C₁ * A) := min_le_right _ _
  obtain ⟨u', hu', ⟨ε', hε', huv⟩, hu0⟩ := lemma11 k v hv hvt R hR0 hR1 η₀ hη0
  have huv' : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u' z - v z‖ ≤ η₀ := fun z hz => (huv z hz).trans hε'.le
  refine ⟨u', hu', ⟨ε', hε'.trans_le hη1, huv⟩, fun z hz => (huv' z hz).trans hη2, fun z hz => ?_,
    hu0⟩
  -- `‖X_{u⁺} - X_v‖_∞ ≤ 7√2 C₁ A η₀ ≤ δ²`
  have hsum : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u' z‖ + ‖v z‖ ≤ 7 * C₁ * A := by
    intro z hz
    have h1 : ‖u' z‖ ≤ ‖u' z - v z‖ + ‖v z‖ := by simpa using norm_add_le (u' z - v z) (v z)
    have h2 := (huv' z hz).trans hη2
    nlinarith [hvA z hz]
  have h1 := X_lipschitz hv.cont hu'.cont (by positivity) hη0.le hsum huv' hz
  have h2 : ‖X u' z - X v z‖ ≤ δ ^ 2 := by
    refine h1.trans ?_
    calc √2 * (7 * C₁ * A * η₀) ≤ 10 / 7 * (7 * C₁ * A * (δ ^ 2 / (10 * C₁ * A))) := by
          gcongr; exact sqrt_two_le
      _ = δ ^ 2 := by field_simp
  -- `|X_{u⁺}|² - |X_v|² = ⟨X_{u⁺} + X_v, X_{u⁺} - X_v⟩ ≤ δ²`
  have h3 := hXv z hz
  have h4 : ‖X u' z‖ ≤ ‖X v z‖ + ‖X u' z - X v z‖ := by
    have := norm_add_le (X v z) (X u' z - X v z)
    rwa [add_sub_cancel] at this
  have h5 : ‖X u' z‖ + ‖X v z‖ ≤ 1 := by nlinarith
  exact norm_sq_perturb (sq_nonneg δ) h2 h5

/-- **Proposition 14** with the constants of the paper:
`δ_* = min {1/16, 1/(16 C₁ C₂), 1/(16 C₄ k), 1/(4 C₅ k)}` and `C_* = 3 + C₅ k`. -/
theorem proposition14_explicit {k : ℕ} (hk : 1 ≤ k) {u : ℂ → C2} (hu : IsSolution k u)
    (hXu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖X u z‖ ≤ 1 / 4) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ deltaStar k) {rs : ℝ} (hrs0 : 0 < rs) (hrs1 : rs < 1) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ u' : ℂ → C2, IsSolution k u' ∧
      -- (i)
      rs < 1 - 1 / N ∧ (∃ η' < η, ∀ z ∈ closedBall (0 : ℂ) rs, ‖u' z - u z‖ ≤ η') ∧
      -- (ii)
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖X u' z‖ ^ 2 ≤ ‖X u z‖ ^ 2 + Cstar k * δ ^ 2) ∧
      -- (iii)
      (∀ z : ℂ, 1 - 1 / N ≤ ‖z‖ → ‖z‖ ≤ 1 - 1 / (2 * N) → √(δ * N) / 16 ≤ ‖u' z‖) ∧
      ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / (2 * N)), u' z ≠ 0 := by
  obtain ⟨N₀, H⟩ := exists_data hk hu hXu hδ0 hδ hrs0 hrs1 hη
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN2, hrsN, hηN, B, lam, Ψ, σ, hdata, hdir, hY, hΨl⟩ := H N hN
  obtain ⟨v, hv, hvt, ⟨κ, hκ, hnear⟩, hXv, hXv1, hvA, hlow⟩ :=
    exists_solution_v hXu hdata hdir hY hΨl hrs0 hrs1 hηN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hinv : (0 : ℝ) < 1 / (2 * N) ∧ (1 : ℝ) / (2 * N) ≤ 1 / 4 :=
    ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  obtain ⟨u', hu', ⟨ε', hε', huv⟩, huvA, hXu', hu0⟩ := remove_zeros hv hvt hδ0 (small hk hδ).1 hη
    hdata.A0 hXv1 hvA (R := 1 - 1 / (2 * N)) (by linarith [hinv.2]) (by linarith [hinv.1])
  refine ⟨u', hu', hrsN, ⟨ε' + κ, by linarith, fun z hz => ?_⟩, fun z hz => ?_, fun z h1 h2 => ?_,
    hu0⟩
  · have h1 : ‖u' z - u z‖ ≤ ‖u' z - v z‖ + ‖v z - u z‖ := by
      simpa using norm_add_le (u' z - v z) (v z - u z)
    linarith [huv z (closedBall_subset_closedBall hrs1.le hz), hnear z hz]
  · have h1 := hXu' z hz
    have h2 := hXv z hz
    unfold Cstar
    linarith
  · have hz : z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]; linarith [hinv.1]
    have h3 := hlow z hz h1
    have h4 := huvA z hz
    have h5 : ‖v z‖ ≤ ‖u' z‖ + ‖u' z - v z‖ := by
      have := norm_sub_le (u' z) (u' z - v z)
      rwa [sub_sub_cancel] at this
    linarith

/-- **Proposition 14** (the inductive step). `IsSolution k u` says that `u` is a solution of (2.6) on
`D̄₁`. In (i), `sup_{D̄_{r_*}} |u⁺ - u| < η` is stated as a bound by some `η' < η`; the set
`1 - 1/N ≤ |z| ≤ 1 - 1/(2N)` in (iii) is the annulus `𝒜_N`. -/
theorem proposition14 (k : ℕ) (hk : 1 ≤ k) : ∃ δs Cs : ℝ, 0 < δs ∧ δs < 1 ∧ 0 < Cs ∧
    ∀ u : ℂ → C2, IsSolution k u → (∀ z ∈ closedBall (0 : ℂ) 1, ‖X u z‖ ≤ 1 / 4) →
    ∀ δ : ℝ, 0 < δ → δ ≤ δs → ∀ rs : ℝ, 0 < rs → rs < 1 → ∀ η : ℝ, 0 < η →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ u' : ℂ → C2, IsSolution k u' ∧
      -- (i)
      rs < 1 - 1 / N ∧ (∃ η' < η, ∀ z ∈ closedBall (0 : ℂ) rs, ‖u' z - u z‖ ≤ η') ∧
      -- (ii)
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖X u' z‖ ^ 2 ≤ ‖X u z‖ ^ 2 + Cs * δ ^ 2) ∧
      -- (iii)
      (∀ z : ℂ, 1 - 1 / N ≤ ‖z‖ → ‖z‖ ≤ 1 - 1 / (2 * N) → √(δ * N) / 16 ≤ ‖u' z‖) ∧
      ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / (2 * N)), u' z ≠ 0 := by
  have pC₅ := C₅_pos
  refine ⟨deltaStar k, Cstar k, deltaStar_pos hk, ?_, by unfold Cstar; positivity, ?_⟩
  · linarith [(small hk (le_refl (deltaStar k))).1]
  · intro u hu hXu δ hδ0 hδ rs hrs0 hrs1 η hη
    exact proposition14_explicit hk hu hXu hδ0 hδ hrs0 hrs1 hη

end Step

#print axioms Step.proposition14
