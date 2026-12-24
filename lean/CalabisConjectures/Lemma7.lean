/-
Lemma 7 of "Calabi's Conjectures for Hypersurfaces", and the definitions of Section 2:
the algebra and the Lipschitz estimates for `F`, `M`, `G_k`, `X_u`, `t_u` and `Q_k(u)`.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last line prints the axioms used.

Dictionary (paper ↔ this file)
  F, M, G_k in (2.2)-(2.4)     ↔ `F`, `M`, `G k`
  X_u, t_u, Q_k(u) in (2.5)    ↔ `X u`, `t u`, `Q k u`
  ⟨v, w⟩_ℂ = Σ v_ℓ conj(w_ℓ)   ↔ `herm v w`
  ⟨v, w⟩_ℝ                     ↔ `inner ℝ v w`
  componentwise conjugate, Re  ↔ `conjVec`, `reVec`
  ℝ³ ⊂ ℂ³                      ↔ `toC3`
  v ∈ C(D̄₁, ℂ²)                ↔ `v : ℂ → ℂ²` with `ContinuousOn v (closedBall 0 1)`

`L ξ = |ξ|²` and `M₃ ξ = |b|² - |a|²` are abbreviations used only in proofs. The main statement is
`Spinor.lemma7` at the end of the file. The proof follows the paper.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Set Metric Filter Topology Complex MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

namespace Spinor

/-! ## Definitions (Section 2 of the paper) -/

/-- `ℂ²` with its Hermitian norm. -/
abbrev C2 := EuclideanSpace ℂ (Fin 2)
/-- `ℂ³` with its Hermitian norm. -/
abbrev C3 := EuclideanSpace ℂ (Fin 3)
/-- `ℝ³` with its Euclidean norm. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- `L(a, b) = |a|² + |b|²`, i.e. `L ξ = |ξ|²` (`L_eq`). -/
def L (u : C2) : ℝ := ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2

/-- `F(a, b) = (a² - b², i (a² + b²), 2ab)`, equation (2.2). -/
def F (u : C2) : C3 := !₂[u 0 ^ 2 - u 1 ^ 2, I * (u 0 ^ 2 + u 1 ^ 2), 2 * u 0 * u 1]

/-- `M(a, b) = (2 Re (ā b), 2 Im (ā b), |b|² - |a|²)`, equation (2.3). -/
def M (u : C2) : R3 :=
  !₂[2 * (conj (u 0) * u 1).re, 2 * (conj (u 0) * u 1).im, ‖u 1‖ ^ 2 - ‖u 0‖ ^ 2]

/-- `G_k(a, b) = (k/4) (|b|² - |a|²) (b̄, -ā)`, equation (2.4). -/
def G (k : ℕ) (u : C2) : C2 :=
  ((k / 4 * (‖u 1‖ ^ 2 - ‖u 0‖ ^ 2) : ℝ) : ℂ) • !₂[conj (u 1), -conj (u 0)]

/-- The Hermitian product `⟨v, w⟩_ℂ = Σ v_ℓ conj(w_ℓ)` on `ℂ³`. -/
def herm (v w : C3) : ℂ := ∑ l, v l * conj (w l)

/-- Componentwise complex conjugation on `ℂ³`. -/
def conjVec (v : C3) : C3 := WithLp.toLp 2 fun l => conj (v l)

/-- The inclusion `ℝ³ ⊂ ℂ³`. -/
def toC3 (v : R3) : C3 := WithLp.toLp 2 fun l => (v l : ℂ)

/-- Componentwise real part `ℂ³ → ℝ³`. -/
def reVec (v : C3) : R3 := WithLp.toLp 2 fun l => (v l).re

/-- The radial integral `X_u(z) = Re ∫₀¹ z F(u(sz)) ds`, equation (2.5). -/
def X (u : ℂ → C2) (z : ℂ) : R3 := reVec (∫ s in (0 : ℝ)..1, z • F (u (s * z)))

/-- `t_u = 1 + (X_u)₃`. -/
def t (u : ℂ → C2) (z : ℂ) : ℝ := 1 + X u z 2

/-- `Q_k(u)(z) = G_k(u(z)) / t_u(z)`. -/
def Q (k : ℕ) (u : ℂ → C2) (z : ℂ) : C2 := (((t u z)⁻¹ : ℝ) : ℂ) • G k (u z)

/-! ## Coordinates -/

lemma normSq_C2 (u : C2) : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

lemma normSq_C3 (u : C3) : ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

lemma normSq_R3 (u : R3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma inner_R3 (u v : R3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma L_eq (u : C2) : L u = ‖u‖ ^ 2 := (normSq_C2 u).symm

@[simp] lemma F_zero (u : C2) : F u 0 = u 0 ^ 2 - u 1 ^ 2 := by simp [F]
@[simp] lemma F_one (u : C2) : F u 1 = I * (u 0 ^ 2 + u 1 ^ 2) := by simp [F]
@[simp] lemma F_two (u : C2) : F u 2 = 2 * u 0 * u 1 := by simp [F]
@[simp] lemma M_zero (u : C2) : M u 0 = 2 * (conj (u 0) * u 1).re := by simp [M]
@[simp] lemma M_one (u : C2) : M u 1 = 2 * (conj (u 0) * u 1).im := by simp [M]
@[simp] lemma M_two (u : C2) : M u 2 = ‖u 1‖ ^ 2 - ‖u 0‖ ^ 2 := by simp [M]
@[simp] lemma reVec_apply (v : C3) (l : Fin 3) : reVec v l = (v l).re := rfl

lemma eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y :=
  (pow_left_inj₀ hx hy two_ne_zero).mp h

lemma le_of_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy two_ne_zero).mp h

/-! ## Lemma 7(a) -/

lemma herm_F_conj (u : C2) : herm (F u) (conjVec (F u)) = 0 := by
  simp only [herm, conjVec, Fin.sum_univ_three, Complex.conj_conj, F_zero, F_one, F_two]
  linear_combination (u 0 ^ 2 + u 1 ^ 2) ^ 2 * Complex.I_sq

lemma normSq_F (u : C2) : ‖F u‖ ^ 2 = 2 * L u ^ 2 := by
  have h := parallelogram_law_with_norm ℝ (u 0 ^ 2) (u 1 ^ 2)
  simp only [norm_pow] at h
  rw [normSq_C3, F_zero, F_one, F_two, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul,
    Complex.norm_two, L]
  nlinarith

lemma norm_M (u : C2) : ‖M u‖ = L u := by
  refine eq_of_sq_eq (norm_nonneg _) (by unfold L; positivity) ?_
  rw [normSq_R3, M_zero, M_one, M_two, L]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The two real identities behind `⟨F(u), M(u)⟩_ℂ = 0`. -/
lemma herm_F_M (u : C2) : herm (F u) (toC3 (M u)) = 0 := by
  have h : herm (F u) (toC3 (M u)) = F u 0 * (M u 0 : ℂ) + F u 1 * (M u 1 : ℂ) +
      F u 2 * (M u 2 : ℂ) := by
    simp only [herm, toC3, Fin.sum_univ_three, Complex.conj_ofReal]
  rw [h, F_zero, F_one, F_two, M_zero, M_one, M_two, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  apply Complex.ext <;>
  · simp only [Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat, pow_two]
    ring

/-- A null vector `w` satisfies `|Re w|² = |w|² / 2`. -/
lemma normSq_reVec_of_null (w : C3) (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0) :
    2 * ‖reVec w‖ ^ 2 = ‖w‖ ^ 2 := by
  have hre := congrArg Complex.re hw
  simp only [Complex.add_re, Complex.mul_re, pow_two, Complex.zero_re] at hre
  rw [normSq_R3, normSq_C3]
  simp only [reVec_apply, Complex.sq_norm, Complex.normSq_apply]
  linarith

lemma norm_reVec_smul_F (ζ : ℂ) (u : C2) : ‖reVec (ζ • F u)‖ = ‖ζ‖ * L u := by
  have hL : 0 ≤ L u := by unfold L; positivity
  refine eq_of_sq_eq (norm_nonneg _) (by positivity) ?_
  have hnull : (ζ • F u) 0 ^ 2 + (ζ • F u) 1 ^ 2 + (ζ • F u) 2 ^ 2 = 0 := by
    simp only [PiLp.smul_apply, smul_eq_mul, F_zero, F_one, F_two]
    linear_combination (ζ ^ 2 * (u 0 ^ 2 + u 1 ^ 2) ^ 2) * Complex.I_sq
  have h1 := normSq_reVec_of_null _ hnull
  rw [norm_smul, mul_pow, normSq_F] at h1
  rw [mul_pow]
  linarith

lemma inner_reVec_M (ζ : ℂ) (u : C2) : inner ℝ (reVec (ζ • F u)) (M u) = 0 := by
  have h : ((inner ℝ (reVec (ζ • F u)) (M u) : ℝ)) = (ζ * herm (F u) (toC3 (M u))).re := by
    rw [inner_R3]
    simp only [herm, toC3, Fin.sum_univ_three, Complex.conj_ofReal, reVec_apply, PiLp.smul_apply,
      smul_eq_mul, mul_add, Complex.add_re, ← mul_assoc, Complex.re_mul_ofReal]
  rw [h, herm_F_M, mul_zero, Complex.zero_re]

/-! ## Lemma 7(b) -/

/-- The symmetric bilinear form `F₂` with `F₂(v, v) = F(v)`. -/
def F₂ (v w : C2) : C3 :=
  !₂[v 0 * w 0 - v 1 * w 1, I * (v 0 * w 0 + v 1 * w 1), v 0 * w 1 + v 1 * w 0]

lemma norm_F₂_le (v w : C2) : ‖F₂ v w‖ ≤ √2 * ‖v‖ * ‖w‖ := by
  refine le_of_sq_le (norm_nonneg _) (by positivity) ?_
  have hpar := parallelogram_law_with_norm ℝ (v 0 * w 0) (v 1 * w 1)
  have hpar2 := parallelogram_law_with_norm ℝ (v 0 * w 1) (v 1 * w 0)
  have h0 : F₂ v w 0 = v 0 * w 0 - v 1 * w 1 := by simp [F₂]
  have h1 : F₂ v w 1 = I * (v 0 * w 0 + v 1 * w 1) := by simp [F₂]
  have h2 : F₂ v w 2 = v 0 * w 1 + v 1 * w 0 := by simp [F₂]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), normSq_C3, h0, h1, h2, norm_mul, Complex.norm_I,
    one_mul, normSq_C2 v, normSq_C2 w]
  simp only [norm_mul] at hpar hpar2
  nlinarith [mul_self_nonneg ‖v 0 * w 1 - v 1 * w 0‖]

lemma F_sub (v w : C2) : F v - F w = F₂ (v + w) (v - w) := by
  ext l
  fin_cases l <;> simp [F, F₂] <;> ring

lemma F_add (v w : C2) : F (v + w) - F v - F w = (2 : ℂ) • F₂ v w := by
  ext l
  fin_cases l <;> simp [F, F₂] <;> ring

lemma norm_F_sub_le (v w : C2) : ‖F v - F w‖ ≤ √2 * (‖v‖ + ‖w‖) * ‖v - w‖ := by
  rw [F_sub]
  refine (norm_F₂_le _ _).trans ?_
  gcongr
  exact norm_add_le v w

lemma norm_F_add_le (v w : C2) : ‖F (v + w) - F v - F w‖ ≤ 2 * √2 * ‖v‖ * ‖w‖ := by
  rw [F_add, norm_smul, Complex.norm_two]
  calc 2 * ‖F₂ v w‖ ≤ 2 * (√2 * ‖v‖ * ‖w‖) := by gcongr; exact norm_F₂_le v w
    _ = _ := by ring

/-- `M₃(v) = |v₂|² - |v₁|²`. -/
def M₃ (v : C2) : ℝ := ‖v 1‖ ^ 2 - ‖v 0‖ ^ 2

/-- `𝒥(v) = (v̄₂, -v̄₁)`. -/
def J (v : C2) : C2 := !₂[conj (v 1), -conj (v 0)]

lemma J_sub (v w : C2) : J v - J w = J (v - w) := by
  ext l
  fin_cases l
  · simp [J]
  · simp [J]; ring

lemma norm_J (v : C2) : ‖J v‖ = ‖v‖ := by
  refine eq_of_sq_eq (norm_nonneg _) (norm_nonneg _) ?_
  rw [normSq_C2, normSq_C2]
  simp [J, add_comm]

lemma abs_M₃_le (v : C2) : |M₃ v| ≤ ‖v‖ ^ 2 := by
  rw [normSq_C2, M₃, abs_le]
  constructor <;> nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]

lemma abs_M₃_sub_le (v w : C2) : |M₃ v - M₃ w| ≤ (‖v‖ + ‖w‖) * ‖v - w‖ := by
  -- `| |x|² - |y|² | ≤ (|x| + |y|) |x - y|`
  have hc : ∀ x y : ℂ, |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
    intro x y
    have : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
    rw [this, abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    exact abs_norm_sub_norm_le x y
  have h0 := hc (v 0) (w 0)
  have h1 := hc (v 1) (w 1)
  have hd : ‖v - w‖ ^ 2 = ‖v 0 - w 0‖ ^ 2 + ‖v 1 - w 1‖ ^ 2 := by
    rw [normSq_C2]; simp only [PiLp.sub_apply]
  have hv := normSq_C2 v
  have hw := normSq_C2 w
  set a := ‖v 0‖ + ‖w 0‖
  set b := ‖v 1‖ + ‖w 1‖
  set p := ‖v 0 - w 0‖
  set q := ‖v 1 - w 1‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  -- triangle inequality in `ℝ²` for `(|v₁|, |v₂|)` and `(|w₁|, |w₂|)`
  have hcs : ‖v 0‖ * ‖w 0‖ + ‖v 1‖ * ‖w 1‖ ≤ ‖v‖ * ‖w‖ := by
    refine le_of_sq_le (by positivity) (by positivity) ?_
    rw [mul_pow, hv, hw]
    nlinarith [sq_nonneg (‖v 0‖ * ‖w 1‖ - ‖v 1‖ * ‖w 0‖)]
  have htri : a ^ 2 + b ^ 2 ≤ (‖v‖ + ‖w‖) ^ 2 := by
    simp only [a, b]; nlinarith
  -- Cauchy–Schwarz in `ℝ²`
  have hfin : a * p + b * q ≤ (‖v‖ + ‖w‖) * ‖v - w‖ := by
    refine le_of_sq_le (by positivity) (by positivity) ?_
    rw [mul_pow, hd]
    calc (a * p + b * q) ^ 2 ≤ (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2) := by
          nlinarith [sq_nonneg (a * q - b * p)]
      _ ≤ (‖v‖ + ‖w‖) ^ 2 * (p ^ 2 + q ^ 2) := by gcongr
  have hsplit : M₃ v - M₃ w = (‖v 1‖ ^ 2 - ‖w 1‖ ^ 2) - (‖v 0‖ ^ 2 - ‖w 0‖ ^ 2) := by
    unfold M₃; ring
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  linarith

lemma G_eq (k : ℕ) (u : C2) : G k u = ((k / 4 * M₃ u : ℝ) : ℂ) • J u := rfl

lemma norm_G_le (k : ℕ) (w : C2) : ‖G k w‖ ≤ k / 4 * ‖w‖ ^ 3 := by
  rw [G_eq, norm_smul, norm_J, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ k / 4)]
  have := abs_M₃_le w
  calc k / 4 * |M₃ w| * ‖w‖ ≤ k / 4 * ‖w‖ ^ 2 * ‖w‖ := by gcongr
    _ = _ := by ring

lemma norm_G_sub_le (k : ℕ) (v w : C2) :
    ‖G k v - G k w‖ ≤ 3 * k / 8 * (‖v‖ ^ 2 + ‖w‖ ^ 2) * ‖v - w‖ := by
  have hsplit : G k v - G k w =
      ((k / 4 : ℝ) : ℂ) • ((M₃ v : ℂ) • (J v - J w) + ((M₃ v - M₃ w : ℝ) : ℂ) • J w) := by
    rw [G_eq, G_eq]
    push_cast
    module
  have h1 : ‖(M₃ v : ℂ) • (J v - J w) + ((M₃ v - M₃ w : ℝ) : ℂ) • J w‖ ≤
      ‖v‖ ^ 2 * ‖v - w‖ + (‖v‖ + ‖w‖) * ‖v - w‖ * ‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, J_sub, norm_J, norm_J, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    · exact abs_M₃_le v
    · exact abs_M₃_sub_le v w
  rw [hsplit, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hd := norm_nonneg (v - w)
  have hv := norm_nonneg v
  have hw := norm_nonneg w
  calc (k / 4 : ℝ) * _ ≤ k / 4 * (‖v‖ ^ 2 * ‖v - w‖ + (‖v‖ + ‖w‖) * ‖v - w‖ * ‖w‖) := by gcongr
    _ ≤ k / 4 * (3 / 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) * ‖v - w‖) := by
        gcongr
        nlinarith [mul_nonneg hd (sq_nonneg (‖v‖ - ‖w‖))]
    _ = _ := by ring

/-! ## Lemma 7(c) -/

lemma continuous_F : Continuous F := by
  unfold F
  fun_prop

lemma reVec_sub (v w : C3) : reVec (v - w) = reVec v - reVec w := by
  ext l; simp [reVec]

lemma norm_reVec_le (v : C3) : ‖reVec v‖ ≤ ‖v‖ := by
  refine le_of_sq_le (norm_nonneg _) (norm_nonneg _) ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun l _ => ?_
  have : ‖(reVec v) l‖ ≤ ‖v l‖ := Complex.abs_re_le_norm (v l)
  gcongr

lemma abs_t_sub_le (v w : ℂ → C2) (z : ℂ) : |t v z - t w z| ≤ ‖X v z - X w z‖ := by
  have h1 : t v z - t w z = (X v z - X w z) 2 := by simp [t]
  rw [h1]
  refine le_of_sq_le (abs_nonneg _) (norm_nonneg _) ?_
  rw [normSq_R3, sq_abs]
  nlinarith [sq_nonneg ((X v z - X w z) 0), sq_nonneg ((X v z - X w z) 1)]

/-- Along a radius, `u(s z)` is continuous in `s ∈ [0, 1]`. -/
lemma continuousOn_radius {u : ℂ → C2} (hu : ContinuousOn u (closedBall 0 1)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ContinuousOn (fun s : ℝ => u (s * z)) (Icc 0 1) := by
  have h1 : Continuous fun s : ℝ => (s : ℂ) * z := Complex.continuous_ofReal.mul continuous_const
  refine hu.comp h1.continuousOn fun s hs => ?_
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  nlinarith [hs.1, hs.2, norm_nonneg z]

lemma norm_X_sub_le {v w : ℂ → C2} (hv : ContinuousOn v (closedBall 0 1))
    (hw : ContinuousOn w (closedBall 0 1)) {r θ : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖X v (r * cexp (θ * I)) - X w (r * cexp (θ * I))‖ ≤
      √2 * ∫ s in (0 : ℝ)..r, (‖v (s * cexp (θ * I))‖ + ‖w (s * cexp (θ * I))‖) *
        ‖v (s * cexp (θ * I)) - w (s * cexp (θ * I))‖ := by
  set e := cexp (θ * I) with he
  set z : ℂ := r * e with hz
  have hen : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hzn : ‖z‖ = r := by
    rw [hz, norm_mul, hen, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1]
  have hzb : z ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, hzn]; exact hr.2
  have hsz : ∀ s : ℝ, (s : ℂ) * z = ((r * s : ℝ) : ℂ) * e := fun s => by
    rw [hz]; push_cast; ring
  have cv := continuousOn_radius hv hzb
  have cw := continuousOn_radius hw hzb
  have cFv : ContinuousOn (fun s : ℝ => z • F (v (s * z))) (Icc 0 1) :=
    (continuous_F.comp_continuousOn cv).const_smul z
  have cFw : ContinuousOn (fun s : ℝ => z • F (w (s * z))) (Icc 0 1) :=
    (continuous_F.comp_continuousOn cw).const_smul z
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  let g : ℝ → ℝ := fun s => (‖v (s * e)‖ + ‖w (s * e)‖) * ‖v (s * e) - w (s * e)‖
  have cg : ContinuousOn (fun s : ℝ => r * (√2 * g (r * s))) (Icc 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ =>
        r * (√2 * ((‖v (s * z)‖ + ‖w (s * z)‖) * ‖v (s * z) - w (s * z)‖))) (Icc 0 1) :=
      continuousOn_const.mul (continuousOn_const.mul ((cv.norm.add cw.norm).mul (cv.sub cw).norm))
    refine h1.congr fun s _ => ?_
    simp only [g, hsz]
  have hdiff : X v z - X w z =
      reVec (∫ s in (0 : ℝ)..1, (z • F (v (s * z)) - z • F (w (s * z)))) := by
    rw [intervalIntegral.integral_sub (h01 ▸ cFv).intervalIntegrable
      (h01 ▸ cFw).intervalIntegrable, reVec_sub, X, X]
  have hbd : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖z • F (v (s * z)) - z • F (w (s * z))‖ ≤ r * (√2 * g (r * s)) := by
    intro s _
    rw [← smul_sub, norm_smul, hzn, hsz s]
    refine mul_le_mul_of_nonneg_left ?_ hr.1
    refine (norm_F_sub_le _ _).trans_eq ?_
    simp only [g]; ring
  rw [hdiff]
  calc _ ≤ ‖∫ s in (0 : ℝ)..1, (z • F (v (s * z)) - z • F (w (s * z)))‖ := norm_reVec_le _
    _ ≤ ∫ s in (0 : ℝ)..1, r * (√2 * g (r * s)) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall hbd)
          (h01 ▸ cg).intervalIntegrable
    _ = √2 * ∫ s in (0 : ℝ)..r, g s := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          mul_left_comm, intervalIntegral.mul_integral_comp_mul_left, mul_zero, mul_one]

lemma norm_Q_sub_le (k : ℕ) (v w : ℂ → C2) {z : ℂ} (hv : 1 / 2 ≤ t v z) (hw : 1 / 2 ≤ t w z) :
    ‖Q k v z - Q k w z‖ ≤ k * ((‖v z‖ ^ 2 + ‖w z‖ ^ 2) * ‖v z - w z‖ +
      ‖w z‖ ^ 3 * |t v z - t w z|) := by
  have hv0 : 0 < t v z := by linarith
  have hw0 : 0 < t w z := by linarith
  have hsplit : Q k v z - Q k w z = (((t v z)⁻¹ : ℝ) : ℂ) • (G k (v z) - G k (w z)) +
      (((t v z)⁻¹ - (t w z)⁻¹ : ℝ) : ℂ) • G k (w z) := by
    simp only [Q]; push_cast; module
  have i1 : (t v z)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hv0 (by norm_num)]; linarith
  have i2 : (t w z)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hw0 (by norm_num)]; linarith
  have i3 : |(t v z)⁻¹ - (t w z)⁻¹| ≤ 4 * |t v z - t w z| := by
    have : (t v z)⁻¹ - (t w z)⁻¹ = -((t v z)⁻¹ * (t w z)⁻¹ * (t v z - t w z)) := by
      field_simp; ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by positivity)]
    have h4 : (t v z)⁻¹ * (t w z)⁻¹ ≤ 2 * 2 := by gcongr
    gcongr
    linarith
  have g1 := norm_G_sub_le k (v z) (w z)
  have g2 := norm_G_le k (w z)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0)]
  calc (t v z)⁻¹ * ‖G k (v z) - G k (w z)‖ + |(t v z)⁻¹ - (t w z)⁻¹| * ‖G k (w z)‖
      ≤ 2 * (3 * k / 8 * (‖v z‖ ^ 2 + ‖w z‖ ^ 2) * ‖v z - w z‖) +
          4 * |t v z - t w z| * (k / 4 * ‖w z‖ ^ 3) := by gcongr
    _ = 3 / 4 * (k * ((‖v z‖ ^ 2 + ‖w z‖ ^ 2) * ‖v z - w z‖)) +
          k * (‖w z‖ ^ 3 * |t v z - t w z|) := by ring
    _ ≤ 1 * (k * ((‖v z‖ ^ 2 + ‖w z‖ ^ 2) * ‖v z - w z‖)) +
          k * (‖w z‖ ^ 3 * |t v z - t w z|) := by gcongr; norm_num
    _ = _ := by ring

/-- **Lemma 7.** -/
theorem lemma7 :
    -- (a)
    (∀ (ξ : C2) (ζ : ℂ),
      herm (F ξ) (conjVec (F ξ)) = 0 ∧ ‖F ξ‖ ^ 2 = 2 * ‖ξ‖ ^ 4 ∧ ‖M ξ‖ = ‖ξ‖ ^ 2 ∧
      herm (F ξ) (toC3 (M ξ)) = 0 ∧
      ‖reVec (ζ • F ξ)‖ = ‖ζ‖ * ‖ξ‖ ^ 2 ∧ inner ℝ (reVec (ζ • F ξ)) (M ξ) = 0) ∧
    -- (b)
    (∀ (k : ℕ) (ξ ξ' : C2),
      ‖F ξ - F ξ'‖ ≤ √2 * (‖ξ‖ + ‖ξ'‖) * ‖ξ - ξ'‖ ∧
      ‖F (ξ + ξ') - F ξ - F ξ'‖ ≤ 2 * √2 * ‖ξ‖ * ‖ξ'‖ ∧
      ‖G k ξ'‖ ≤ k / 4 * ‖ξ'‖ ^ 3 ∧
      ‖G k ξ - G k ξ'‖ ≤ 3 * k / 8 * (‖ξ‖ ^ 2 + ‖ξ'‖ ^ 2) * ‖ξ - ξ'‖) ∧
    -- (c)
    (∀ v w : ℂ → C2, ContinuousOn v (closedBall 0 1) → ContinuousOn w (closedBall 0 1) →
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
        |t v (r * cexp (θ * I)) - t w (r * cexp (θ * I))| ≤
          ‖X v (r * cexp (θ * I)) - X w (r * cexp (θ * I))‖ ∧
        ‖X v (r * cexp (θ * I)) - X w (r * cexp (θ * I))‖ ≤
          √2 * ∫ s in (0 : ℝ)..r, (‖v (s * cexp (θ * I))‖ + ‖w (s * cexp (θ * I))‖) *
            ‖v (s * cexp (θ * I)) - w (s * cexp (θ * I))‖) ∧
      (∀ (k : ℕ), ∀ z ∈ closedBall (0 : ℂ) 1, 1 / 2 ≤ t v z → 1 / 2 ≤ t w z →
        ‖Q k v z - Q k w z‖ ≤ k * ((‖v z‖ ^ 2 + ‖w z‖ ^ 2) * ‖v z - w z‖ +
          ‖w z‖ ^ 3 * |t v z - t w z|))) :=
  ⟨fun ξ ζ => ⟨herm_F_conj ξ, by rw [normSq_F, L_eq]; ring, by rw [norm_M, L_eq], herm_F_M ξ,
      by rw [norm_reVec_smul_F, L_eq], inner_reVec_M ζ ξ⟩,
    fun k v w => ⟨norm_F_sub_le v w, norm_F_add_le v w, norm_G_le k w, norm_G_sub_le k v w⟩,
    fun v w hv hw => ⟨fun _ hr _ => ⟨abs_t_sub_le v w _, norm_X_sub_le hv hw hr⟩,
      fun k _ _ h₁ h₂ => norm_Q_sub_le k v w h₁ h₂⟩⟩

end Spinor

#print axioms Spinor.lemma7
