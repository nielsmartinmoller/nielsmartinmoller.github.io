/-
Lemma 10 of "Calabi's Conjectures for Hypersurfaces" (Section 3):
right inverses for `∂̄` on the unit disk in weighted spaces.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last line prints the axioms used.

Dictionary (paper ↔ this file)
  1 - |z|²                       ↔ `d z`
  E, W                           ↔ `E lam`, `W lam N`
  e^{2λ ζ̄ (z - ζ)}, 𝒦(z, ζ)      ↔ `kernel₀ lam z ζ`, `kernel lam N z ζ`, equation (3.2)
  𝒯 f, 𝒯⁰ f                      ↔ `op (kernel lam N) f`, `op (kernel₀ lam) f`
  ‖f‖_W, ‖f‖_E                   ↔ `wnorm (W lam N) f`, `wnorm (E lam) f`
  ∂̄u = f in 𝒟'(D₁)              ↔ `DbarEq u f`
  C(D̄₁, ℂ²)                      ↔ `f : ℂ → EuclideanSpace ℂ (Fin 2)` with
                                    `ContinuousOn f (closedBall 0 1)`
  Cauchy–Pompeiu (2.14)          ↔ `cauchy_pompeiu`

The main statement is `TwoScale.lemma10` at the end of the file. Parts (b) and (c) follow the paper.
The Cauchy–Pompeiu formula is proved in polar coordinates as in the paper, but the radial integral is taken
from `0` directly, without the limit `ρ ↘ 0`. In (a), continuity is proved by moving the singularity to the
origin and using dominated convergence, instead of truncating the singularity.
`two_scale_pointwise` and `one_scale_pointwise` are the pointwise forms of (b).
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open MeasureTheory Set Metric Filter Topology Complex
open scoped Real ComplexConjugate ContDiff

noncomputable section

namespace TwoScale

/-! ## Definitions (Section 3) -/

/-- `d(z) = 1 - |z|²`. -/
def d (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2

/-- `E(z) = exp (-λ (1 - |z|²))`. -/
def E (lam : ℝ) (z : ℂ) : ℝ := Real.exp (-lam * d z)

/-- `W(z) = exp (-λ (1 - |z|²)) / (1 + N (1 - |z|²))²`. -/
def W (lam : ℝ) (N : ℕ) (z : ℂ) : ℝ := E lam z / (1 + N * d z) ^ 2

/-- The kernel `exp (2 λ ζ̄ (z - ζ))` of `𝒯⁰`. -/
def kernel₀ (lam : ℝ) (z ζ : ℂ) : ℂ := cexp (2 * lam * conj ζ * (z - ζ))

/-- The kernel (3.2) of `𝒯`:
`𝒦(z, ζ) = exp (2 λ ζ̄ (z - ζ)) ((1 + N (1 - |ζ|²)) / (1 + N (1 - z ζ̄)))⁴`. -/
def kernel (lam : ℝ) (N : ℕ) (z ζ : ℂ) : ℂ :=
  kernel₀ lam z ζ * (((1 + N * (1 - ‖ζ‖ ^ 2) : ℝ) : ℂ) / (1 + N * (1 - z * conj ζ))) ^ 4

/-- The integral operator `f ↦ (1/π) ∫_{D₁} K(z, ζ) / (z - ζ) f(ζ) dA(ζ)`. -/
def op {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (K : ℂ → ℂ → ℂ) (f : ℂ → V) (z : ℂ) : V :=
  ((1 / π : ℝ) : ℂ) • ∫ w in ball (0 : ℂ) 1, (K z w / (z - w)) • f w

/-- `∂f/∂z̄ = ½ (∂ₓ f + i ∂_y f)`. -/
def dbar (φ : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2) * (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I)

/-- `∂u/∂z̄ = f` in `𝒟'(D₁)`. -/
def DbarEq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (u f : ℂ → V) : Prop :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 1 →
    -∫ z in ball (0 : ℂ) 1, dbar φ z • u z = ∫ z in ball (0 : ℂ) 1, φ z • f z

/-- The weighted norm `‖f‖_w = sup_{z ∈ D̄₁} |f(z)| / w(z)`. -/
def wnorm {V : Type*} [NormedAddCommGroup V] (w : ℂ → ℝ) (f : ℂ → V) : ℝ :=
  ⨆ z : closedBall (0 : ℂ) 1, ‖f z‖ / w z

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-! ## Elementary facts about the weights -/

lemma sq_le_one {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖z‖ ^ 2 ≤ 1 := by
  have h : ‖z‖ ≤ 1 := by simpa using hz
  nlinarith [norm_nonneg z]

lemma d_nonneg {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ d z := by
  have := sq_le_one hz; unfold d; linarith

lemma E_pos (lam : ℝ) (z : ℂ) : 0 < E lam z := Real.exp_pos _

lemma one_add_pos (N : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : 0 < 1 + N * d z := by
  have := d_nonneg hz; positivity

lemma W_pos (lam : ℝ) (N : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : 0 < W lam N z := by
  have := one_add_pos N hz; have := E_pos lam z; unfold W; positivity

lemma continuous_d : Continuous d := by unfold d; fun_prop

lemma continuous_E (lam : ℝ) : Continuous (E lam) := by
  unfold E; have := continuous_d; fun_prop

/-- `1 + N (1 - |z|²) ≥ 1` on the closed disk. -/
lemma one_le_one_add (N : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : 1 ≤ 1 + N * d z := by
  have h1 : 0 ≤ (N : ℝ) * d z := mul_nonneg (Nat.cast_nonneg N) (d_nonneg hz)
  linarith

/-! ## The three algebraic identities -/

/-- `2 Re (ζ̄ (z - ζ)) = (1 - |ζ|²) - (1 - |z|²) - |z - ζ|²`. -/
lemma two_re_identity (z w : ℂ) : 2 * (conj w * (z - w)).re = d w - d z - ‖z - w‖ ^ 2 := by
  simp only [d, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- `|1 + N (1 - z ζ̄)|² = (1 + N (1 - |z|²)) (1 + N (1 - |ζ|²)) + N (N + 1) |z - ζ|²`. -/
lemma norm_sq_theta (N : ℕ) (z w : ℂ) :
    ‖(1 : ℂ) + N * (1 - z * conj w)‖ ^ 2 =
      (1 + N * d z) * (1 + N * d w) + N * (N + 1) * ‖z - w‖ ^ 2 := by
  simp only [d, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im]
  ring

/-- `2 Re (1 + N (1 - z ζ̄)) = (1 + N (1 - |z|²)) + (1 + N (1 - |ζ|²)) + N |z - ζ|²`. -/
lemma two_re_theta (N : ℕ) (z w : ℂ) :
    2 * ((1 : ℂ) + N * (1 - z * conj w)).re =
      (1 + N * d z) + (1 + N * d w) + N * ‖z - w‖ ^ 2 := by
  simp only [d, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im]
  ring

/-! ## Pointwise kernel bounds -/

/-- `|exp (2 λ ζ̄ (z - ζ))| E(ζ) = e^{-λ|z-ζ|²} E(z)`. -/
lemma norm_kernel₀_mul_E (lam : ℝ) (z w : ℂ) :
    ‖kernel₀ lam z w‖ * E lam w = Real.exp (-lam * ‖z - w‖ ^ 2) * E lam z := by
  have h : (2 * lam * conj w * (z - w) : ℂ).re = lam * (2 * (conj w * (z - w)).re) := by
    have : (2 * lam * conj w * (z - w) : ℂ) = ((2 * lam : ℝ) : ℂ) * (conj w * (z - w)) := by
      push_cast; ring
    rw [this, Complex.re_ofReal_mul]; ring
  rw [kernel₀, Complex.norm_exp, h, two_re_identity, E, E, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

lemma theta_pos (N : ℕ) {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) : 0 < ‖(1 : ℂ) + N * (1 - z * conj w)‖ := by
  have h1 := one_add_pos N hz
  have h2 := one_add_pos N hw
  have h5 : 0 < ‖(1 : ℂ) + N * (1 - z * conj w)‖ ^ 2 := by rw [norm_sq_theta]; positivity
  exact (norm_nonneg _).lt_of_ne fun h => by rw [← h] at h5; norm_num at h5

/-- `|𝒦(z, ζ)| W(ζ) = e^{-λ|z-ζ|²} (…)² W(z)`, with the quotient
`(1 + N (1 - |z|²)) (1 + N (1 - |ζ|²)) / |1 + N (1 - z ζ̄)|²`. -/
lemma norm_kernel_mul_W (lam : ℝ) (N : ℕ) {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖kernel lam N z w‖ * W lam N w = Real.exp (-lam * ‖z - w‖ ^ 2) *
      ((1 + N * d z) * (1 + N * d w) / ‖(1 : ℂ) + N * (1 - z * conj w)‖ ^ 2) ^ 2 * W lam N z := by
  have haz := one_add_pos N hz
  have haw := one_add_pos N hw
  have hth := theta_pos N hz hw
  have key := norm_kernel₀_mul_E lam z w
  have e : (1 + N * (1 - ‖w‖ ^ 2) : ℝ) = 1 + N * d w := rfl
  rw [kernel, norm_mul, norm_pow, norm_div, Complex.norm_real, e, Real.norm_of_nonneg haw.le, W, W]
  set t := ‖(1 : ℂ) + N * (1 - z * conj w)‖
  set az := 1 + N * d z
  set aw := 1 + N * d w
  have : ‖kernel₀ lam z w‖ * (aw / t) ^ 4 * (E lam w / aw ^ 2) =
      (‖kernel₀ lam z w‖ * E lam w) * ((aw / t) ^ 4 / aw ^ 2) := by ring
  rw [this, key]
  field_simp

lemma ratio_le_one (N : ℕ) {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    (1 + N * d z) * (1 + N * d w) / ‖(1 : ℂ) + N * (1 - z * conj w)‖ ^ 2 ≤ 1 := by
  have hth := theta_pos N hz hw
  rw [div_le_one (by positivity), norm_sq_theta]
  have : 0 ≤ (N : ℝ) * (N + 1) * ‖z - w‖ ^ 2 := by positivity
  linarith

/-- First scale: `|𝒦(z, ζ)| W(ζ) ≤ e^{-λ|z-ζ|²} W(z)`. -/
lemma kernel_bound_one (lam : ℝ) (N : ℕ) {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    ‖kernel lam N z w‖ * W lam N w ≤ Real.exp (-lam * ‖z - w‖ ^ 2) * W lam N z := by
  rw [norm_kernel_mul_W lam N hz hw]
  have h1 := ratio_le_one N hz hw
  have haz := one_add_pos N hz
  have haw := one_add_pos N hw
  have h0 : 0 ≤ (1 + N * d z) * (1 + N * d w) / ‖(1 : ℂ) + N * (1 - z * conj w)‖ ^ 2 := by
    positivity
  have h2 := pow_le_one₀ (n := 2) h0 h1
  have hW := W_pos lam N hz
  have he := Real.exp_pos (-lam * ‖z - w‖ ^ 2)
  calc _ ≤ Real.exp (-lam * ‖z - w‖ ^ 2) * 1 * W lam N z := by gcongr
    _ = _ := by ring

/-- The profile `min {1, 4 / (N² s²)}` of the second scale. -/
def cap (N : ℕ) (s : ℝ) : ℝ := min 1 (4 / (N ^ 2 * s ^ 2))

lemma W_sq_le (N : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    W lam N w ^ 2 ≤ 1 / (1 + N * d w) ^ 4 := by
  have haw := one_add_pos N hw
  have hE : E lam w ≤ 1 := by
    unfold E; rw [Real.exp_le_one_iff]; have := d_nonneg hw; nlinarith
  have hE0 := (E_pos lam w).le
  rw [W, div_pow, ← pow_mul]
  gcongr
  exact pow_le_one₀ hE0 hE

/-- Second scale: `|𝒦(z, ζ)| W(ζ)³ ≤ min {1, 4/(N²|z-ζ|²)} W(z)`. -/
lemma kernel_bound_two {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) {z w : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1) (hzw : z ≠ w) :
    ‖kernel lam N z w‖ * W lam N w ^ 3 ≤ cap N ‖z - w‖ * W lam N z := by
  have haz := one_add_pos N hz
  have haw := one_add_pos N hw
  have haw1 := one_le_one_add N hw
  have hth := theta_pos N hz hw
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
  have hWz := W_pos lam N hz
  have hWsq := W_sq_le N hlam hw
  have hratio := ratio_le_one N hz hw
  have hid := norm_sq_theta N z w
  have hre := two_re_theta N z w
  have hreN : ((1 : ℂ) + N * (1 - z * conj w)).re ≤ ‖(1 : ℂ) + N * (1 - z * conj w)‖ :=
    Complex.re_le_norm _
  have hexp : Real.exp (-lam * ‖z - w‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖z - w‖]
  have hker := norm_kernel_mul_W lam N hz hw
  set t := ‖(1 : ℂ) + N * (1 - z * conj w)‖
  set az := 1 + N * d z
  set aw := 1 + N * d w
  set s := ‖z - w‖
  have hNs : 0 ≤ (N : ℝ) * s ^ 2 := by positivity
  -- `1 + N (1 - |z|²) ≤ 2 |1 + N (1 - z ζ̄)|` and `N |z - ζ| ≤ |1 + N (1 - z ζ̄)|`
  have hazt : az ≤ 2 * t := by linarith
  have hst : N ^ 2 * s ^ 2 ≤ t ^ 2 := by rw [hid]; nlinarith [mul_pos haz haw]
  have hr0 : 0 ≤ az * aw / t ^ 2 := by positivity
  have hmain : (az * aw / t ^ 2) ^ 2 * (1 / aw ^ 4) ≤ cap N s := by
    refine le_min ?_ ?_
    · have h1 := pow_le_one₀ (n := 2) hr0 hratio
      have h2 : 1 / aw ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ haw1
      have h3 : 0 ≤ 1 / aw ^ 4 := by positivity
      calc (az * aw / t ^ 2) ^ 2 * (1 / aw ^ 4) ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    · have h1 : (az * aw / t ^ 2) ^ 2 * (1 / aw ^ 4) =
          (az ^ 2 / t ^ 2) * (1 / t ^ 2) * (1 / aw ^ 2) := by
        field_simp
      have h2 : az ^ 2 / t ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        calc az ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ haz.le hazt 2
          _ = 4 * t ^ 2 := by ring
      have h3 : 1 / t ^ 2 ≤ 1 / (N ^ 2 * s ^ 2) := by gcongr
      have h4 : 1 / aw ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ haw1
      rw [h1]
      calc (az ^ 2 / t ^ 2) * (1 / t ^ 2) * (1 / aw ^ 2)
          ≤ 4 * (1 / (N ^ 2 * s ^ 2)) * 1 := by gcongr
        _ = 4 / (N ^ 2 * s ^ 2) := by ring
  calc ‖kernel lam N z w‖ * W lam N w ^ 3
      = (‖kernel lam N z w‖ * W lam N w) * W lam N w ^ 2 := by ring
    _ = Real.exp (-lam * s ^ 2) * ((az * aw / t ^ 2) ^ 2 * W lam N w ^ 2) * W lam N z := by
        rw [hker]; ring
    _ ≤ 1 * ((az * aw / t ^ 2) ^ 2 * (1 / aw ^ 4)) * W lam N z := by gcongr
    _ ≤ cap N s * W lam N z := by rw [one_mul]; gcongr

/-! ## Radial integrals in the plane -/

lemma integral_radial (g : ℝ → ℝ) :
    ∫ ζ : ℂ, g ‖ζ‖ / ‖ζ‖ = 2 * π * ∫ s in Ioi (0 : ℝ), g s := by
  rw [← Complex.integral_comp_polarCoord_symm]
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have h : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        p.1 • (g ‖Complex.polarCoord.symm p‖ / ‖Complex.polarCoord.symm p‖) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, g p.1 * (fun _ : ℝ => (1 : ℝ)) p.2 := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr : 0 < r := hr
    simp only [Complex.norm_polarCoord_symm, abs_of_pos hr, smul_eq_mul, mul_one]
    field_simp
  rw [ht, h, Measure.volume_eq_prod, setIntegral_prod_mul g (fun _ : ℝ => (1 : ℝ))]
  have hπ : (0 : ℝ) ≤ π + π := by positivity
  simp [hπ]
  ring

lemma integrable_radial {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Integrable (fun ζ : ℂ => g ‖ζ‖ / ‖ζ‖) := by
  have := (integrable_fun_norm_addHaar (E := ℂ) volume (f := fun s => g s / s)).mpr ?_
  · exact this
  · refine hg.congr_fun ?_ measurableSet_Ioi
    intro s hs
    have hs : 0 < s := hs
    have h2 : Module.finrank ℝ ℂ - 1 = 1 := by rw [Complex.finrank_real_complex]
    simp only [h2, smul_eq_mul, pow_one]
    field_simp

lemma cap_integral {N : ℕ} (hN : 1 ≤ N) :
    IntegrableOn (cap N) (Ioi 0) ∧ ∫ s in Ioi (0 : ℝ), cap N s = 4 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (0 : ℝ) < 2 / N := by positivity
  have h1 : EqOn (fun _ => (1 : ℝ)) (cap N) (Ioc 0 (2 / N)) := by
    rintro s ⟨hs, hs'⟩
    have h2 : N * s ≤ 2 := by rwa [le_div_iff₀' hN0] at hs'
    have : 1 ≤ 4 / (N ^ 2 * s ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [mul_pos hN0 hs]
    exact (min_eq_left this).symm
  have h2 : EqOn (fun s : ℝ => 4 / (N : ℝ) ^ 2 * s ^ (-2 : ℝ)) (cap N) (Ioi (2 / N)) := by
    intro s hs
    have hs : 2 / N < s := hs
    have hs0 : 0 < s := ha.trans hs
    have h3 : 2 < N * s := by rwa [div_lt_iff₀' hN0] at hs
    have h4 : 4 / (N ^ 2 * s ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    simp only [cap, min_eq_right h4, Real.rpow_neg hs0.le, Real.rpow_two]
    field_simp
  have i1 : IntegrableOn (cap N) (Ioc 0 (2 / N)) :=
    (integrableOn_const (by simp)).congr_fun h1 measurableSet_Ioc
  have i2 : IntegrableOn (cap N) (Ioi (2 / N)) :=
    IntegrableOn.congr_fun (f := fun s : ℝ => 4 / (N : ℝ) ^ 2 * s ^ (-2 : ℝ))
      ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ha).const_mul _) h2 measurableSet_Ioi
  have hu : Ioc 0 (2 / (N : ℝ)) ∪ Ioi (2 / N) = Ioi 0 := Ioc_union_Ioi_eq_Ioi ha.le
  refine ⟨hu ▸ i1.union i2, ?_⟩
  rw [← hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    ← setIntegral_congr_fun measurableSet_Ioc h1, ← setIntegral_congr_fun measurableSet_Ioi h2,
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha]
  have : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [this, Real.rpow_neg_one]
  simp [ha.le]
  field_simp
  norm_num

/-- Schur-type bound for the operator `op`. -/
lemma op_bound {K : ℂ → ℂ → ℂ} {f : ℂ → V} {z : ℂ} {g : ℝ → ℝ} (hg0 : ∀ s, 0 ≤ g s)
    (hg : IntegrableOn g (Ioi 0))
    (h : ∀ w ∈ ball (0 : ℂ) 1, z ≠ w → ‖K z w‖ * ‖f w‖ ≤ g ‖z - w‖) :
    ‖op K f z‖ ≤ 2 * ∫ s in Ioi (0 : ℝ), g s := by
  have hi : Integrable (fun w : ℂ => g ‖z - w‖ / ‖z - w‖) :=
    (integrable_radial hg).comp_sub_left z
  have h1 : ‖∫ w in ball (0 : ℂ) 1, (K z w / (z - w)) • f w‖ ≤
      ∫ w in ball (0 : ℂ) 1, g ‖z - w‖ / ‖z - w‖ := by
    refine norm_integral_le_of_norm_le hi.integrableOn ?_
    refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun w hw => ?_)
    by_cases hzw : z = w
    · simp [hzw]
    · rw [norm_smul, norm_div, div_mul_eq_mul_div]
      gcongr
      exact h w hw hzw
  have h2 : ∫ w in ball (0 : ℂ) 1, g ‖z - w‖ / ‖z - w‖ ≤ ∫ w : ℂ, g ‖z - w‖ / ‖z - w‖ :=
    setIntegral_le_integral hi (Eventually.of_forall fun w => div_nonneg (hg0 _) (norm_nonneg _))
  have h3 : ∫ w : ℂ, g ‖z - w‖ / ‖z - w‖ = 2 * π * ∫ s in Ioi (0 : ℝ), g s := by
    rw [integral_sub_left_eq_self (fun ζ : ℂ => g ‖ζ‖ / ‖ζ‖) volume z, integral_radial]
  rw [op, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc 1 / π * ‖∫ w in ball (0 : ℂ) 1, (K z w / (z - w)) • f w‖
      ≤ 1 / π * (2 * π * ∫ s in Ioi (0 : ℝ), g s) := by
        gcongr; exact h1.trans (h2.trans_eq h3)
    _ = 2 * ∫ s in Ioi (0 : ℝ), g s := by field_simp

lemma integrableOn_gauss {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun s : ℝ => Real.exp (-lam * s ^ 2)) (Ioi 0) :=
  (integrable_exp_neg_mul_sq hlam).integrableOn

lemma sqrt_pi_div_le {lam : ℝ} (hlam : 0 < lam) : √(π / lam) ≤ 2 / √lam := by
  rw [Real.sqrt_div Real.pi_pos.le]
  gcongr
  rw [Real.sqrt_le_left (by norm_num)]
  linarith [Real.pi_le_four]

/-! ## Part (b) -/

/-- Pointwise form of the two-scale estimate. -/
theorem two_scale_pointwise {lam : ℝ} (hlam : 1 ≤ lam) {N : ℕ} (hN : 1 ≤ N) {f : ℂ → V}
    {M₁ M₂ : ℝ} (h₁ : 0 ≤ M₁) (h₂ : 0 ≤ M₂)
    (hf : ∀ w ∈ closedBall (0 : ℂ) 1, ‖f w‖ ≤ M₁ * W lam N w + M₂ * W lam N w ^ 3)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖op (kernel lam N) f z‖ ≤ (2 * M₁ / √lam + 8 * M₂ / N) * W lam N z := by
  have hl : 0 < lam := by linarith
  have hW := W_pos lam N hz
  obtain ⟨hci, hcv⟩ := cap_integral hN
  have hcap : ∀ s, 0 ≤ cap N s := fun s => le_min zero_le_one (by positivity)
  have i1 : IntegrableOn (fun s : ℝ => W lam N z * M₁ * Real.exp (-lam * s ^ 2)) (Ioi 0) :=
    (integrableOn_gauss hl).const_mul _
  have i2 : IntegrableOn (fun s : ℝ => W lam N z * M₂ * cap N s) (Ioi 0) := hci.const_mul _
  have hker : ∀ w ∈ ball (0 : ℂ) 1, z ≠ w → ‖kernel lam N z w‖ * ‖f w‖ ≤
      W lam N z * M₁ * Real.exp (-lam * ‖z - w‖ ^ 2) + W lam N z * M₂ * cap N ‖z - w‖ := by
    intro w hw hzw
    have hw' := ball_subset_closedBall hw
    have b0 := mul_le_mul_of_nonneg_left (hf w hw') (norm_nonneg (kernel lam N z w))
    have b1 := mul_le_mul_of_nonneg_left (kernel_bound_one lam N hz hw') h₁
    have b2 := mul_le_mul_of_nonneg_left (kernel_bound_two hN hl.le hz hw' hzw) h₂
    linarith
  have key := op_bound (K := kernel lam N) (f := f) (z := z)
    (g := fun s => W lam N z * M₁ * Real.exp (-lam * s ^ 2) + W lam N z * M₂ * cap N s)
    (fun s => by have := hcap s; positivity) (i1.add i2) hker
  refine key.trans ?_
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, hcv, integral_gaussian_Ioi]
  have h3 := sqrt_pi_div_le hl
  calc 2 * (W lam N z * M₁ * (√(π / lam) / 2) + W lam N z * M₂ * (4 / N))
      = W lam N z * M₁ * √(π / lam) + W lam N z * M₂ * (8 / N) := by ring
    _ ≤ W lam N z * M₁ * (2 / √lam) + W lam N z * M₂ * (8 / N) := by gcongr
    _ = _ := by ring

theorem one_scale_pointwise {lam : ℝ} (hlam : 1 ≤ lam) {f : ℂ → V} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ w ∈ closedBall (0 : ℂ) 1, ‖f w‖ ≤ M * E lam w) (z : ℂ) :
    ‖op (kernel₀ lam) f z‖ ≤ 2 / √lam * M * E lam z := by
  have hl : 0 < lam := by linarith
  have hE := E_pos lam z
  have key := op_bound (K := kernel₀ lam) (f := f) (z := z)
    (g := fun s => M * E lam z * Real.exp (-lam * s ^ 2)) (fun s => by positivity)
    ((integrableOn_gauss hl).const_mul _) (by
      intro w hw _
      calc ‖kernel₀ lam z w‖ * ‖f w‖ ≤ ‖kernel₀ lam z w‖ * (M * E lam w) := by
            gcongr; exact hf w (ball_subset_closedBall hw)
        _ = M * (‖kernel₀ lam z w‖ * E lam w) := by ring
        _ = _ := by rw [norm_kernel₀_mul_E]; ring)
  refine key.trans ?_
  rw [integral_const_mul, integral_gaussian_Ioi]
  have h3 := sqrt_pi_div_le hl
  calc 2 * (M * E lam z * (√(π / lam) / 2)) = M * E lam z * √(π / lam) := by ring
    _ ≤ M * E lam z * (2 / √lam) := by gcongr
    _ = _ := by ring

omit [NormedSpace ℂ V] in
lemma wnorm_le {w : ℂ → ℝ} {f : ℂ → V} {C : ℝ} (hw : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < w z)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ C * w z) : wnorm w f ≤ C := by
  have : Nonempty (closedBall (0 : ℂ) 1) := ⟨⟨0, by simp⟩⟩
  exact ciSup_le fun z => (div_le_iff₀ (hw z z.2)).mpr (h z z.2)

omit [NormedSpace ℂ V] in
lemma le_wnorm {w : ℂ → ℝ} {f : ℂ → V} (hwc : ContinuousOn w (closedBall 0 1))
    (hw : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < w z) (hf : ContinuousOn f (closedBall 0 1))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖f z‖ ≤ wnorm w f * w z := by
  have hc : ContinuousOn (fun z => ‖f z‖ / w z) (closedBall (0 : ℂ) 1) :=
    hf.norm.div hwc fun z hz => (hw z hz).ne'
  have hb : BddAbove (range fun z : closedBall (0 : ℂ) 1 => ‖f z‖ / w z) := by
    have := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hc
    rwa [image_eq_range] at this
  rw [← div_le_iff₀ (hw z hz)]
  exact le_ciSup hb ⟨z, hz⟩

omit [NormedSpace ℂ V] in
lemma wnorm_nonneg {w : ℂ → ℝ} (hw : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < w z) (f : ℂ → V) :
    0 ≤ wnorm w f :=
  Real.iSup_nonneg fun z => div_nonneg (norm_nonneg _) (hw z z.2).le

/-! ## Part (c) -/

lemma mem_disk {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (s : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  simp [abs_of_nonneg h0, h1]

lemma d_real (s : ℝ) : d (s : ℂ) = 1 - s ^ 2 := by simp [d]

lemma W_mono {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : r ≤ 1) : W lam N (s : ℂ) ≤ W lam N (r : ℂ) := by
  have h1 := one_add_pos N (mem_disk (hs.trans hsr) hr)
  have hE := E_pos lam (r : ℂ)
  have hd : d (r : ℂ) ≤ d (s : ℂ) := by rw [d_real, d_real]; nlinarith
  have hEE : E lam (s : ℂ) ≤ E lam (r : ℂ) := by
    unfold E; rw [Real.exp_le_exp]; nlinarith
  unfold W
  gcongr

lemma W_le_profile {lam : ℝ} (hlam : 0 ≤ lam) (N : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    W lam N (s : ℂ) ≤ 1 / (1 + N * (1 - s)) ^ 2 := by
  have hd : 1 - s ≤ d (s : ℂ) := by rw [d_real]; nlinarith
  have hE : E lam (s : ℂ) ≤ 1 := by
    unfold E; rw [Real.exp_le_one_iff]; have := d_nonneg (mem_disk h0 h1); nlinarith
  have h2 : 0 ≤ 1 - s := by linarith
  unfold W
  gcongr

lemma continuousOn_W_real (lam : ℝ) (N : ℕ) :
    ContinuousOn (fun s : ℝ => W lam N (s : ℂ)) (Icc 0 1) := by
  have hE := continuous_E lam
  have hd := continuous_d
  have h1 : ContinuousOn (fun s : ℝ => E lam (s : ℂ)) (Icc 0 1) :=
    (hE.comp Complex.continuous_ofReal).continuousOn
  have h2 : ContinuousOn (fun s : ℝ => (1 + N * d (s : ℂ)) ^ 2) (Icc 0 1) :=
    ((continuous_const.add (continuous_const.mul
      (hd.comp Complex.continuous_ofReal))).pow 2).continuousOn
  exact h1.div h2 fun s hs => (pow_pos (one_add_pos N (mem_disk hs.1 hs.2)) 2).ne'

lemma intervalIntegrable_W (lam : ℝ) (N : ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    IntervalIntegrable (fun s : ℝ => W lam N (s : ℂ)) volume 0 r :=
  ((continuousOn_W_real lam N).mono (by
    rw [uIcc_of_le h0]; exact Icc_subset_Icc_right h1)).intervalIntegrable

lemma integral_W_le_inv {lam : ℝ} (hlam : 0 ≤ lam) {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) : ∫ s in (0 : ℝ)..r, W lam N (s : ℂ) ≤ 1 / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ s ∈ Icc 0 r, 0 < 1 + N * (1 - s) := fun s hs => by
    have : 0 ≤ 1 - s := by linarith [hs.2]
    positivity
  have hder : ∀ s ∈ uIcc 0 r, HasDerivAt (fun s : ℝ => 1 / (N * (1 + N * (1 - s))))
      (1 / (1 + N * (1 - s)) ^ 2) s := by
    intro s hs
    rw [uIcc_of_le h0] at hs
    have hp := hpos s hs
    have hd : HasDerivAt (fun s : ℝ => N * (1 + N * (1 - s))) (N * (N * (-1))) s := by
      simpa using ((((hasDerivAt_id s).const_sub 1).const_mul (N : ℝ)).const_add 1).const_mul (N : ℝ)
    have := hd.inv (by positivity)
    simp only [one_div]
    convert this using 1
    field_simp
  have hcont : ContinuousOn (fun s : ℝ => 1 / (1 + N * (1 - s)) ^ 2) (uIcc 0 r) := by
    rw [uIcc_of_le h0]
    have h2 : ContinuousOn (fun s : ℝ => (1 + N * (1 - s)) ^ 2) (Icc 0 r) :=
      (by fun_prop : Continuous fun s : ℝ => (1 + (N : ℝ) * (1 - s)) ^ 2).continuousOn
    exact continuousOn_const.div h2 fun s hs => (pow_pos (hpos s hs) 2).ne'
  calc ∫ s in (0 : ℝ)..r, W lam N (s : ℂ)
      ≤ ∫ s in (0 : ℝ)..r, 1 / (1 + N * (1 - s)) ^ 2 := by
        refine intervalIntegral.integral_mono_on h0 (intervalIntegrable_W lam N h0 h1)
          hcont.intervalIntegrable fun s hs => ?_
        exact W_le_profile hlam N hs.1 (hs.2.trans h1)
    _ = 1 / (N * (1 + N * (1 - r))) - 1 / (N * (1 + N * (1 - 0))) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    _ ≤ 1 / (N * 1) - 0 := by
        have h3 : (1 : ℝ) ≤ 1 + N * (1 - r) := by
          have : 0 ≤ 1 - r := by linarith
          nlinarith [mul_nonneg hN0.le this]
        gcongr
        positivity
    _ = 1 / N := by simp

theorem integral_W_le {lam : ℝ} (hlam : 0 ≤ lam) {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) : ∫ s in (0 : ℝ)..r, W lam N (s : ℂ) ≤ min (W lam N (r : ℂ)) (1 / N) := by
  refine le_min ?_ (integral_W_le_inv hlam hN h0 h1)
  have hW := W_pos lam N (mem_disk h0 h1)
  calc ∫ s in (0 : ℝ)..r, W lam N (s : ℂ) ≤ ∫ _s in (0 : ℝ)..r, W lam N (r : ℂ) :=
        intervalIntegral.integral_mono_on h0 (intervalIntegrable_W lam N h0 h1)
          intervalIntegrable_const fun s hs => W_mono hlam N hs.1 hs.2 h1
    _ = r * W lam N (r : ℂ) := by simp
    _ ≤ W lam N (r : ℂ) := by nlinarith

theorem integral_W_sq_le {lam : ℝ} (hlam : 0 ≤ lam) {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) : ∫ s in (0 : ℝ)..r, W lam N (s : ℂ) ^ 2 ≤ W lam N (r : ℂ) / N := by
  have hW := W_pos lam N (mem_disk h0 h1)
  have hi := intervalIntegrable_W lam N h0 h1
  have hi2 : IntervalIntegrable (fun s : ℝ => W lam N (s : ℂ) ^ 2) volume 0 r :=
    (((continuousOn_W_real lam N).pow 2).mono (by
      rw [uIcc_of_le h0]; exact Icc_subset_Icc_right h1)).intervalIntegrable
  calc ∫ s in (0 : ℝ)..r, W lam N (s : ℂ) ^ 2
      ≤ ∫ s in (0 : ℝ)..r, W lam N (r : ℂ) * W lam N (s : ℂ) := by
        refine intervalIntegral.integral_mono_on h0 hi2 (hi.const_mul _) fun s hs => ?_
        have := W_mono hlam N hs.1 hs.2 h1
        have := W_pos lam N (mem_disk hs.1 (hs.2.trans h1))
        nlinarith
    _ = W lam N (r : ℂ) * ∫ s in (0 : ℝ)..r, W lam N (s : ℂ) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ W lam N (r : ℂ) * (1 / N) := by
        gcongr; exact integral_W_le_inv hlam hN h0 h1
    _ = _ := by ring

/-! ## The Cauchy–Pompeiu formula for compactly supported functions -/

/-- `e^{iθ}` in the form used by Mathlib's polar coordinates. -/
def cis (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + Real.sin θ * I

lemma continuous_cis : Continuous cis := by unfold cis; fun_prop

lemma norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := by
  have h : ‖cis θ‖ ^ 2 = 1 := by
    simp only [cis, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    have := Real.sin_sq_add_cos_sq θ
    nlinarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

lemma hasDerivAt_cis (θ : ℝ) : HasDerivAt cis (I * cis θ) θ := by
  have h1 := (Real.hasDerivAt_cos θ).ofReal_comp
  have h2 := ((Real.hasDerivAt_sin θ).ofReal_comp).mul_const I
  have h := h1.add h2
  refine (h.congr_deriv ?_)
  simp only [cis, Complex.ofReal_neg]
  linear_combination (-(Real.sin θ : ℂ)) * Complex.I_sq

lemma cis_pi : cis π = -1 := by simp [cis]
lemma cis_neg_pi : cis (-π) = -1 := by simp [cis]

/-- The real-linear identity behind `∂̄ = ½ e^{iθ} (∂_r + (i/r) ∂_θ)`. -/
lemma dbar_polar (D : ℂ →L[ℝ] ℂ) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * ((1 / 2) * (D 1 + I * D I) / (r * cis θ)) =
      (1 / 2) * (D (cis θ) + I * D (I * cis θ)) := by
  have hc : cis θ ≠ 0 := by
    intro h; have := norm_cis θ; simp [h] at this
  have h1 : cis θ = (Real.cos θ) • (1 : ℂ) + (Real.sin θ) • I := by
    simp [cis, Complex.real_smul]
  have h2 : I * cis θ = (Real.cos θ) • I + (-(Real.sin θ)) • (1 : ℂ) := by
    simp only [cis, Complex.real_smul, Complex.ofReal_neg]
    linear_combination (Real.sin θ : ℂ) * Complex.I_sq
  have h3 : D (cis θ) = (Real.cos θ : ℂ) * D 1 + (Real.sin θ : ℂ) * D I := by
    rw [h1, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have h4 : D (I * cis θ) = (Real.cos θ : ℂ) * D I - (Real.sin θ : ℂ) * D 1 := by
    rw [h2, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq θ] : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1)
  have hinv : cis θ * ((Real.cos θ : ℂ) - I * Real.sin θ) = 1 := by
    simp only [cis]
    linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  rw [h3, h4]
  field_simp
  linear_combination (-(D 1 + I * D I)) * hinv +
    (-(D I * cis θ * (Real.sin θ : ℂ))) * Complex.I_sq

lemma exists_radius {ψ : ℂ → ℂ} (hc : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → z ∉ tsupport ψ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max R 1, by positivity, fun z hz hmem => ?_⟩
  have := hR hmem
  rw [mem_closedBall_zero_iff] at this
  exact absurd ((le_max_left R 1).trans_lt hz) (not_lt.mpr this)

lemma fderiv_eq_zero_of_notMem {ψ : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport ψ) :
    fderiv ℝ ψ z = 0 := by
  by_contra h
  exact hz (support_fderiv_subset ℝ (Function.mem_support.mpr h))

lemma cauchy_pompeiu_zero {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ z, dbar ψ z / z = -π * ψ 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hc
  have hD : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hcis := continuous_cis
  -- the two components of the integrand in polar coordinates
  let G : ℝ × ℝ → ℂ := fun p => fderiv ℝ ψ (p.1 * cis p.2) (cis p.2)
  let L : ℝ × ℝ → ℂ := fun p => fderiv ℝ ψ (p.1 * cis p.2) (I * cis p.2)
  have hGc : Continuous G := by
    exact (hD.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * cis p.2)).clm_apply
      (by fun_prop)
  have hLc : Continuous L := by
    exact (hD.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * cis p.2)).clm_apply
      (by fun_prop)
  have hout : ∀ p : ℝ × ℝ, R < p.1 → fderiv ℝ ψ (p.1 * cis p.2) = 0 := by
    intro p hp
    refine fderiv_eq_zero_of_notMem (hR _ ?_)
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real]
    exact hp.trans_le (le_abs_self _)
  set S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-π) π with hS
  have hSm : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  have hint : ∀ F : ℝ × ℝ → ℂ, Continuous F → (∀ p : ℝ × ℝ, R < p.1 → F p = 0) →
      IntegrableOn F S := by
    intro F hF h0
    have h1 : IntegrableOn F (Icc 0 R ×ˢ Icc (-π) π) :=
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine h1.of_forall_sdiff_eq_zero hSm ?_
    rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
    refine h0 _ ?_
    by_contra hle
    exact hn ⟨⟨(mem_Ioi.mp hr).le, not_lt.mp hle⟩, Ioo_subset_Icc_self hθ⟩
  have hGi : IntegrableOn G S := hint G hGc fun p hp => by simp [G, hout p hp]
  have hLi : IntegrableOn L S := hint L hLc fun p hp => by simp [L, hout p hp]
  -- radial integral
  have hrad : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), G (r, θ) = -ψ 0 := by
    intro θ
    have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ψ (r * cis θ)) (G (r, θ)) r := by
      intro r
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * cis θ) (cis θ) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (cis θ)
      exact (hdiff _).hasFDerivAt.comp_hasDerivAt r h1
    have hcd : ContDiff ℝ 1 (fun r : ℝ => ψ (r * cis θ)) := by
      refine hψ.comp ?_
      exact (Complex.ofRealCLM.contDiff).mul contDiff_const
    have hcs : HasCompactSupport (fun r : ℝ => ψ (r * cis θ)) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun r hr => ?_
      refine image_eq_zero_of_notMem_tsupport (hR _ ?_)
      rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs]
      by_contra hle
      exact hr (abs_le.mp (not_lt.mp hle))
    have h2 := hcs.integral_Ioi_deriv_eq hcd 0
    have h3 : deriv (fun r : ℝ => ψ (r * cis θ)) = fun r => G (r, θ) :=
      funext fun r => (hline r).deriv
    rw [h3] at h2
    simpa using h2
  -- angular integral
  have hang : ∀ r ∈ Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, L (r, θ) = 0 := by
    intro r hr
    have hr : 0 < r := hr
    have hline : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => ψ (r * cis θ)) ((r : ℂ) * L (r, θ)) θ := by
      intro θ
      have h1 : HasDerivAt (fun θ : ℝ => (r : ℂ) * cis θ) (r * (I * cis θ)) θ :=
        (hasDerivAt_cis θ).const_mul _
      refine ((hdiff _).hasFDerivAt.comp_hasDerivAt θ h1).congr_deriv ?_
      change fderiv ℝ ψ _ ((r : ℂ) * (I * cis θ)) = (r : ℂ) * fderiv ℝ ψ _ (I * cis θ)
      rw [show (r : ℂ) * (I * cis θ) = r • (I * cis θ) from Complex.real_smul.symm, map_smul,
        Complex.real_smul]
    have hLθ : Continuous fun θ : ℝ => L (r, θ) := hLc.comp (by fun_prop)
    have h2 : ∫ θ in (-π)..π, (r : ℂ) * L (r, θ) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hline θ)
        ((continuous_const.mul hLθ).intervalIntegrable _ _), cis_pi, cis_neg_pi, sub_self]
    rw [intervalIntegral.integral_const_mul] at h2
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact (mul_eq_zero.mp h2).resolve_left hr'
  have hGS : ∫ p in S, G p = -(2 * π) * ψ 0 := by
    rw [Measure.volume_eq_prod, hS, ← Measure.prod_restrict, integral_prod_symm]
    · simp only [hrad]
      rw [setIntegral_const]
      have hπ : (0 : ℝ) ≤ π + π := by positivity
      simp only [Real.volume_real_Ioo, sub_neg_eq_add, max_eq_left hπ, Complex.real_smul]
      push_cast
      ring
    · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hGi
  have hLS : ∫ p in S, L p = 0 := by
    rw [Measure.volume_eq_prod, hS, setIntegral_prod _ (by
      rw [← Measure.volume_eq_prod]; exact hLi), setIntegral_congr_fun measurableSet_Ioi hang]
    simp
  rw [← Complex.integral_comp_polarCoord_symm]
  have ht : polarCoord.target = S := rfl
  have hcongr : EqOn (fun p : ℝ × ℝ => p.1 •
      (dbar ψ (Complex.polarCoord.symm p) / Complex.polarCoord.symm p))
      (fun p => (1 / 2 : ℂ) * (G p + I * L p)) S := by
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr : 0 < r := hr
    have hsymm : Complex.polarCoord.symm (r, θ) = r * cis θ := by
      rw [Complex.polarCoord_symm_apply]; rfl
    simp only [hsymm, Complex.real_smul]
    exact dbar_polar (fderiv ℝ ψ (r * cis θ)) θ hr
  rw [ht, setIntegral_congr_fun hSm hcongr, integral_const_mul,
    integral_add hGi (hLi.const_mul I), integral_const_mul, hGS, hLS]
  ring

/-- Cauchy–Pompeiu: `∫ ∂̄ψ(z) / (z - w) dA(z) = -π ψ(w)` for `ψ ∈ C¹_c(ℂ)`. -/
theorem cauchy_pompeiu {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (w : ℂ) :
    ∫ z, dbar ψ z / (z - w) = -π * ψ w := by
  have h := cauchy_pompeiu_zero (ψ := fun z => ψ (z + w))
    (hψ.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight w))
  have hd : ∀ z, dbar (fun z => ψ (z + w)) z = dbar ψ (z + w) := by
    intro z; simp only [dbar, fderiv_comp_add_right]
  simp only [hd, zero_add] at h
  rw [← h, ← integral_add_right_eq_self (fun z => dbar ψ z / (z - w)) w]
  simp

/-! ## Part (a): continuity and `∂̄ (op K f) = f` -/

/-- What is used of the kernels: joint continuity on the closed bidisk, holomorphy in `z`, and
`K(w, w) = 1`. -/
structure GoodKernel (K : ℂ → ℂ → ℂ) : Prop where
  cont : ContinuousOn (Function.uncurry K) (closedBall 0 1 ×ˢ closedBall 0 1)
  holo : ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℂ 1 (fun z => K z w) z
  diag : ∀ w ∈ ball (0 : ℂ) 1, K w w = 1

lemma goodKernel_kernel₀ (lam : ℝ) : GoodKernel (kernel₀ lam) where
  cont := by
    refine Continuous.continuousOn ?_
    unfold kernel₀ Function.uncurry
    fun_prop
  holo w _ z _ := by
    refine ContDiff.contDiffAt ?_
    unfold kernel₀
    fun_prop
  diag w _ := by simp [kernel₀]

lemma goodKernel_kernel (lam : ℝ) (N : ℕ) : GoodKernel (kernel lam N) where
  cont := by
    have h0 : Continuous fun p : ℂ × ℂ => kernel₀ lam p.1 p.2 := by unfold kernel₀; fun_prop
    have h1 : Continuous fun p : ℂ × ℂ => ((1 + N * (1 - ‖p.2‖ ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    have h2 : Continuous fun p : ℂ × ℂ => (1 : ℂ) + N * (1 - p.1 * conj p.2) := by fun_prop
    have h3 : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        (1 : ℂ) + N * (1 - p.1 * conj p.2) ≠ 0 :=
      fun p hp => norm_pos_iff.mp (theta_pos N hp.1 hp.2)
    exact h0.continuousOn.mul ((h1.continuousOn.div h2.continuousOn h3).pow 4)
  holo w hw z hz := by
    have h0 : ContDiff ℂ 1 fun z : ℂ => kernel₀ lam z w := by unfold kernel₀; fun_prop
    have h1 : ContDiff ℂ 1 fun _ : ℂ => ((1 + N * (1 - ‖w‖ ^ 2) : ℝ) : ℂ) := contDiff_const
    have h2 : ContDiff ℂ 1 fun z : ℂ => (1 : ℂ) + N * (1 - z * conj w) := by fun_prop
    have h3 : (1 : ℂ) + N * (1 - z * conj w) ≠ 0 := norm_pos_iff.mp
      (theta_pos N (ball_subset_closedBall hz) (ball_subset_closedBall hw))
    exact h0.contDiffAt.mul ((h1.contDiffAt.div h2.contDiffAt h3).pow 4)
  diag w hw := by
    have h : 0 < 1 + (N : ℝ) * (1 - ‖w‖ ^ 2) := one_add_pos N (ball_subset_closedBall hw)
    have h1 : (1 : ℂ) + N * (1 - w * conj w) = ((1 + N * (1 - ‖w‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have h2 : ((1 + N * (1 - ‖w‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    simp only [kernel, h1, div_self h2, kernel₀, sub_self, mul_zero, Complex.exp_zero, one_pow,
      mul_one]

/-- `1/|ζ|` is integrable near the origin of the plane. -/
lemma integrable_inv_norm (A : ℝ) :
    Integrable ((closedBall (0 : ℂ) 2).indicator fun ζ => A / ‖ζ‖) := by
  have h : IntegrableOn ((Iic (2 : ℝ)).indicator fun _ => A) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, ← IntegrableOn, Iic_inter_Ioi]
    exact integrableOn_const (by simp)
  refine (integrable_radial h).congr (Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ‖ζ‖ ≤ 2
  · simp [hζ]
  · simp [hζ]

lemma aesm_integrand {K : ℂ → ℂ → ℂ} (hK : GoodKernel K) {f : ℂ → V}
    (hf : ContinuousOn f (closedBall 0 1)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    AEStronglyMeasurable (fun w => (K z w / (z - w)) • f w) (volume.restrict (ball 0 1)) := by
  have h1 : ContinuousOn (fun w => K z w) (ball (0 : ℂ) 1) :=
    hK.cont.comp (f := fun w => (z, w)) (by fun_prop)
      fun w hw => ⟨hz, ball_subset_closedBall hw⟩
  have h2 : AEStronglyMeasurable (fun w : ℂ => (z - w)⁻¹) (volume.restrict (ball 0 1)) :=
    (by fun_prop : Measurable fun w : ℂ => (z - w)⁻¹).aestronglyMeasurable
  simp only [div_eq_mul_inv]
  exact ((h1.aestronglyMeasurable measurableSet_ball).mul h2).smul
    ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)

theorem op_continuousOn {K : ℂ → ℂ → ℂ} (hK : GoodKernel K) {f : ℂ → V}
    (hf : ContinuousOn f (closedBall 0 1)) : ContinuousOn (op K f) (closedBall 0 1) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hK.cont
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) (by simp))
  -- translate the singularity to the origin
  let F : ℂ → ℂ → V := fun z ζ =>
    (ball (0 : ℂ) 1).indicator (fun w => (K z w / (z - w)) • f w) (z - ζ)
  have hF : ∀ z, op K f z = ((1 / π : ℝ) : ℂ) • ∫ ζ, F z ζ := by
    intro z
    rw [op, ← integral_indicator measurableSet_ball, ← integral_sub_left_eq_self _ volume z]
  intro z₀ hz₀
  have key : ContinuousWithinAt (fun z => ∫ ζ, F z ζ) (closedBall 0 1) z₀ := by
    refine continuousWithinAt_of_dominated
      (bound := (closedBall (0 : ℂ) 2).indicator fun ζ => C * M / ‖ζ‖) ?_ ?_
      (integrable_inv_norm _) ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h1 := (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr
        (aesm_integrand hK hf hz)
      exact h1.comp_measurePreserving (Measure.measurePreserving_sub_left volume z)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine Eventually.of_forall fun ζ => ?_
      by_cases hζ : z - ζ ∈ ball (0 : ℂ) 1
      · have hw := ball_subset_closedBall hζ
        have h2 : ζ ∈ closedBall (0 : ℂ) 2 := by
          rw [mem_closedBall_zero_iff] at hz hw ⊢
          calc ‖ζ‖ = ‖z - (z - ζ)‖ := by congr 1; ring
            _ ≤ ‖z‖ + ‖z - ζ‖ := norm_sub_le _ _
            _ ≤ 2 := by linarith
        simp only [F, indicator_of_mem hζ, indicator_of_mem h2]
        rw [norm_smul, norm_div, sub_sub_cancel, div_mul_eq_mul_div]
        have h3 := hC (z, z - ζ) ⟨hz, hw⟩
        have h4 := hM _ hw
        gcongr
        exact h3
      · simp only [F, indicator_of_notMem hζ, norm_zero]
        refine indicator_nonneg (fun ζ _ => ?_) ζ
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
        positivity
    · have hnull : ∀ᵐ ζ : ℂ, ζ ∉ sphere z₀ 1 :=
        measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume z₀ 1)
      filter_upwards [hnull] with ζ hζ
      have hne : ‖z₀ - ζ‖ ≠ 1 := by
        intro h; exact hζ (by rw [mem_sphere_iff_norm, norm_sub_rev]; exact h)
      have hsub : Continuous fun z : ℂ => z - ζ := by fun_prop
      rcases lt_or_gt_of_ne hne with h | h
      · -- `z₀ - ζ` is an interior point: the integrand is continuous there
        have hopen : ∀ᶠ z in 𝓝[closedBall 0 1] z₀, z - ζ ∈ ball (0 : ℂ) 1 :=
          nhdsWithin_le_nhds (hsub.continuousAt.preimage_mem_nhds
            (isOpen_ball.mem_nhds (by simpa using h)))
        have hmem : z₀ - ζ ∈ ball (0 : ℂ) 1 := by simpa using h
        have hcont : ContinuousWithinAt (fun z => (K z (z - ζ) / ζ) • f (z - ζ))
            (closedBall 0 1 ∩ {z | z - ζ ∈ closedBall (0 : ℂ) 1}) z₀ := by
          have hmaps : MapsTo (fun z : ℂ => (z, z - ζ))
              (closedBall 0 1 ∩ {z | z - ζ ∈ closedBall (0 : ℂ) 1})
              (closedBall 0 1 ×ˢ closedBall 0 1) := fun z hz => ⟨hz.1, hz.2⟩
          have h1 := hK.cont.comp (f := fun z : ℂ => (z, z - ζ)) (by fun_prop) hmaps
          have h2 := hf.comp (f := fun z : ℂ => z - ζ)
            (s := closedBall 0 1 ∩ {z | z - ζ ∈ closedBall (0 : ℂ) 1}) (by fun_prop)
            fun z hz => hz.2
          exact ((h1.div_const ζ).smul h2) z₀ ⟨hz₀, ball_subset_closedBall hmem⟩
        have hcont' : ContinuousWithinAt (fun z => (K z (z - ζ) / ζ) • f (z - ζ))
            (closedBall 0 1) z₀ := by
          refine hcont.mono_of_mem_nhdsWithin ?_
          filter_upwards [self_mem_nhdsWithin, hopen] with z h1 h2
          exact ⟨h1, ball_subset_closedBall h2⟩
        refine hcont'.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [hopen] with z hz
          simp only [F, indicator_of_mem hz, sub_sub_cancel]
        · simp only [F, indicator_of_mem hmem, sub_sub_cancel]
      · -- `z₀ - ζ` is outside the closed disk: the integrand vanishes nearby
        have hout : ∀ᶠ z in 𝓝[closedBall 0 1] z₀, F z ζ = 0 := by
          have : ∀ᶠ z in 𝓝 z₀, 1 < ‖z - ζ‖ :=
            (hsub.norm.continuousAt).eventually (lt_mem_nhds h)
          filter_upwards [nhdsWithin_le_nhds this] with z hz
          exact indicator_of_notMem (by simpa using hz.le) _
        have h0 : F z₀ ζ = 0 := indicator_of_notMem (by simpa using h.le) _
        exact (continuousWithinAt_const (b := (0 : V))).congr_of_eventuallyEq hout h0
  exact (key.const_smul _).congr (fun z _ => hF z) (hF z₀)

lemma dbar_mul_holo {k φ : ℂ → ℂ} {z : ℂ} (hk : DifferentiableAt ℂ k z)
    (hφ : DifferentiableAt ℝ φ z) : dbar (fun z => k z * φ z) z = k z * dbar φ z := by
  have hk' : HasFDerivAt k ((fderiv ℂ k z).restrictScalars ℝ) z :=
    hk.hasFDerivAt.restrictScalars ℝ
  have h := (hk'.mul hφ.hasFDerivAt).fderiv
  have hI : fderiv ℂ k z I = I * fderiv ℂ k z 1 := by
    have := (fderiv ℂ k z).map_smul I 1
    simpa only [smul_eq_mul, mul_one] using this
  have h' : fderiv ℝ (fun z => k z * φ z) z =
      k z • fderiv ℝ φ z + φ z • (fderiv ℂ k z).restrictScalars ℝ := h
  have ha : ∀ v : ℂ, fderiv ℝ (fun z => k z * φ z) z v =
      k z * fderiv ℝ φ z v + φ z * fderiv ℂ k z v := by
    intro v; rw [h']; rfl
  simp only [dbar, ha, hI]
  linear_combination (1 / 2 * φ z * fderiv ℂ k z 1) * Complex.I_sq

lemma dbar_eq_zero_of_notMem {φ : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport φ) : dbar φ z = 0 := by
  simp [dbar, fderiv_eq_zero_of_notMem hz]

lemma integrable_pair {K : ℂ → ℂ → ℂ} (hK : GoodKernel K) {f : ℂ → V}
    (hf : ContinuousOn f (closedBall 0 1)) {g : ℂ → ℂ} (hg : Continuous g) :
    Integrable (Function.uncurry fun z w => (g z * (K z w / (z - w))) • f w)
      ((volume.restrict (ball (0 : ℂ) 1)).prod (volume.restrict (ball (0 : ℂ) 1))) := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hK.cont
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hm : MeasurableSet (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :=
    measurableSet_ball.prod measurableSet_ball
  have hsub : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ⊆ closedBall 0 1 ×ˢ closedBall 0 1 :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  rw [Measure.prod_restrict]
  -- the dominating function
  have h1 : Integrable ((ball (0 : ℂ) 1).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (measure_ball_lt_top (μ := volume)).ne)
  have hdom := (h1.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (integrable_inv_norm (B * C * M)) (μ := volume) (ν := volume)).integrableOn
      (s := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)
  refine Integrable.mono' hdom ?_ ?_
  · have m1 : AEStronglyMeasurable (Function.uncurry K)
        ((volume.prod volume).restrict (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)) :=
      (hK.cont.mono hsub).aestronglyMeasurable hm
    have m2 : AEStronglyMeasurable (fun p : ℂ × ℂ => f p.2)
        ((volume.prod volume).restrict (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)) :=
      (hf.comp (f := fun p : ℂ × ℂ => p.2) (by fun_prop)
        fun p hp => (hsub hp).2).aestronglyMeasurable hm
    have m3 : AEStronglyMeasurable (fun p : ℂ × ℂ => (p.1 - p.2)⁻¹)
        ((volume.prod volume).restrict (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)) :=
      (by fun_prop : Measurable fun p : ℂ × ℂ => (p.1 - p.2)⁻¹).aestronglyMeasurable
    have m4 : AEStronglyMeasurable (fun p : ℂ × ℂ => g p.1)
        ((volume.prod volume).restrict (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)) :=
      (hg.comp continuous_fst).aestronglyMeasurable
    refine ((m4.mul (m1.mul m3)).smul m2).congr (Eventually.of_forall ?_)
    rintro ⟨z, w⟩
    simp [Function.uncurry, div_eq_mul_inv]
  · refine (ae_restrict_iff' hm).mpr (Eventually.of_forall ?_)
    rintro ⟨z, w⟩ hp
    obtain ⟨hz, hw⟩ := hsub hp
    have hzw : z - w ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff] at hz hw ⊢
      calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    simp only [Function.uncurry, ContinuousLinearMap.mul_apply', indicator_of_mem hp.2,
      indicator_of_mem hzw, one_mul]
    rw [norm_smul, norm_mul, norm_div]
    have b1 := hC (z, w) ⟨hz, hw⟩
    have b2 := hM w hw
    have b3 := hB z hz
    calc ‖g z‖ * (‖K z w‖ / ‖z - w‖) * ‖f w‖ ≤ B * (C / ‖z - w‖) * M := by
          gcongr; exact b1
      _ = B * C * M / ‖z - w‖ := by ring

theorem op_dbarEq [CompleteSpace V] {K : ℂ → ℂ → ℂ} (hK : GoodKernel K) {f : ℂ → V}
    (hf : ContinuousOn f (closedBall 0 1)) : DbarEq (op K f) f := by
  intro φ hφ hφc hφs
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hg : Continuous (dbar φ) := by
    have hD : Continuous (fderiv ℝ φ) := hφ1.continuous_fderiv one_ne_zero
    unfold dbar
    fun_prop
  have hG := integrable_pair hK hf hg
  -- the inner integral, by Cauchy–Pompeiu
  have hinner : ∀ w ∈ ball (0 : ℂ) 1,
      ∫ z in ball (0 : ℂ) 1, (dbar φ z * (K z w / (z - w))) • f w = (-(π : ℂ) * φ w) • f w := by
    intro w hw
    rw [integral_smul_const]
    congr 1
    have hψ1 : ContDiff ℝ 1 fun z => K z w * φ z := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ tsupport φ
      · exact ((hK.holo w hw z (hφs hz)).restrict_scalars ℝ).mul hφ1.contDiffAt
      · have h0 : (fun z => K z w * φ z) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
          simp [hy]
        exact contDiffAt_const.congr_of_eventuallyEq h0
    have hψ2 : HasCompactSupport fun z => K z w * φ z := hφc.mul_left
    have hcp := cauchy_pompeiu hψ1 hψ2 w
    rw [hK.diag w hw, one_mul] at hcp
    rw [← hcp, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport φ
      · have := dbar_mul_holo ((hK.holo w hw z (hφs hz)).differentiableAt one_ne_zero)
          (hφ1.differentiable one_ne_zero z)
        simp only [this]; ring
      · have hz' : z ∉ tsupport fun z => K z w * φ z :=
          fun h => hz (tsupport_mul_subset_right h)
        simp [dbar_eq_zero_of_notMem hz, dbar_eq_zero_of_notMem hz']
    · intro z hz
      have : z ∉ tsupport φ := fun h => hz (hφs h)
      simp [dbar_eq_zero_of_notMem this]
  have h1 : ∫ z in ball (0 : ℂ) 1, dbar φ z • op K f z =
      ((1 / π : ℝ) : ℂ) • ∫ z in ball (0 : ℂ) 1, ∫ w in ball (0 : ℂ) 1,
        (dbar φ z * (K z w / (z - w))) • f w := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [op, mul_smul]
    rw [integral_smul, smul_comm]
  rw [h1, integral_integral_swap hG, setIntegral_congr_fun measurableSet_ball hinner,
    ← smul_neg, ← integral_neg, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [← neg_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-! ## The lemma -/

/-- **Lemma 10** (right inverses for `∂̄` in weighted spaces). Here `op (kernel lam N)` is the operator
`𝒯` and `op (kernel₀ lam)` is `𝒯⁰`; functions in `C(D̄₁, ℂ²)` are maps `ℂ → ℂ²` continuous on the
closed unit disk, and `ℂ²` carries its Hermitian norm. -/
theorem lemma10 (lam : ℝ) (hlam : 1 ≤ lam) (N : ℕ) (hN : 1 ≤ N) :
    -- (a) both operators preserve `C(D̄₁, ℂ²)` and invert `∂̄` in `𝒟'(D₁)`
    (∀ f : ℂ → EuclideanSpace ℂ (Fin 2), ContinuousOn f (closedBall 0 1) →
      ContinuousOn (op (kernel lam N) f) (closedBall 0 1) ∧
      ContinuousOn (op (kernel₀ lam) f) (closedBall 0 1) ∧
      DbarEq (op (kernel lam N) f) f ∧ DbarEq (op (kernel₀ lam) f) f) ∧
    -- (b) the two-scale estimate, and the estimate for `𝒯⁰`
    (∀ f : ℂ → EuclideanSpace ℂ (Fin 2), ContinuousOn f (closedBall 0 1) →
      (∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ M₁ * W lam N z + M₂ * W lam N z ^ 3) →
        wnorm (W lam N) (op (kernel lam N) f) ≤ 2 * M₁ / √lam + 8 * M₂ / N) ∧
      wnorm (E lam) (op (kernel₀ lam) f) ≤ 2 / √lam * wnorm (E lam) f) ∧
    -- (c) the radial integrals of `W`
    (∀ r ∈ Icc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..r, W lam N (s : ℂ) ≤ min (W lam N (r : ℂ)) (1 / N) ∧
      ∫ s in (0 : ℝ)..r, W lam N (s : ℂ) ^ 2 ≤ W lam N (r : ℂ) / N) := by
  have hl : 0 ≤ lam := by linarith
  refine ⟨fun f hf => ⟨op_continuousOn (goodKernel_kernel lam N) hf,
      op_continuousOn (goodKernel_kernel₀ lam) hf, op_dbarEq (goodKernel_kernel lam N) hf,
      op_dbarEq (goodKernel_kernel₀ lam) hf⟩,
    fun f hf => ⟨fun M₁ M₂ h₁ h₂ h => ?_, ?_⟩,
    fun r hr => ⟨integral_W_le hl hN hr.1 hr.2, integral_W_sq_le hl hN hr.1 hr.2⟩⟩
  · exact wnorm_le (fun z hz => W_pos lam N hz)
      fun z hz => two_scale_pointwise hlam hN h₁ h₂ h hz
  · have hE : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < E lam z := fun z _ => E_pos lam z
    exact wnorm_le hE fun z _ => one_scale_pointwise hlam (wnorm_nonneg hE f)
      (fun w hw => le_wnorm (continuous_E lam).continuousOn hE hf hw) z

end TwoScale

#print axioms TwoScale.lemma10
