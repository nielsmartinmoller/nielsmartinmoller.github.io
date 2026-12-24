/-
Lemma 12 of "Calabi's Conjectures for Hypersurfaces": the direction field `σ`.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last line prints the axioms used.

Dictionary (paper ↔ this file)
  β ∈ C¹(𝕊¹, ℝ³)        ↔ `β : ℝ → ℝ³`, `ContDiff ℝ 1 β`, `2π`-periodic
  σ ∈ C¹(𝕊¹, ℂ²)        ↔ `σ : ℝ → ℂ²`, `ContDiff ℝ 1 σ`, `2π`-periodic
  χ = (χ₁, χ₂, 0)        ↔ `exists_small_shift`
  σ₁, σ₂ from γ          ↔ `spinor γ`, with `M (spinor γ) = γ` (`M_spinor`)

The main statement is `Spinor.lemma12` at the end of the file. The proof is the one in the paper, except
that the small vector `χ` comes from Mathlib's theorem that the complement of the range of a differentiable
map `ℝ → ℝ²` is dense. The paper uses that the range has measure zero.
-/
import Lemma7
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDimension

open Set Metric Filter Topology Complex MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

namespace Spinor

/-- A differentiable curve in `ℝ³` can be moved off the third axis by an arbitrarily small
horizontal translation. -/
lemma exists_small_shift {β : ℝ → R3} (hβ : Differentiable ℝ β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ₁ χ₂ : ℝ, χ₁ ^ 2 + χ₂ ^ 2 < δ ^ 2 ∧ ∀ θ, ¬(β θ 0 + χ₁ = 0 ∧ β θ 1 + χ₂ = 0) := by
  have hc : ∀ i : Fin 3, Differentiable ℝ fun θ => β θ i := fun i =>
    (differentiable_euclidean.mp hβ) i
  let f : ℝ → ℂ := fun θ => -((β θ 0 : ℂ) + (β θ 1 : ℂ) * I)
  have hf : Differentiable ℝ f := by
    have h0 : Differentiable ℝ fun θ => ((β θ 0 : ℝ) : ℂ) :=
      Complex.ofRealCLM.differentiable.comp (hc 0)
    have h1 : Differentiable ℝ fun θ => ((β θ 1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.differentiable.comp (hc 1)
    exact (h0.add (h1.mul_const I)).neg
  have hdense : Dense (range f)ᶜ := hf.dense_compl_range_of_finrank_lt_finrank (by
    rw [Module.finrank_self, Complex.finrank_real_complex]; norm_num)
  obtain ⟨χ, hcr, hcb⟩ := hdense.exists_mem_open isOpen_ball ⟨0, mem_ball_self hδ⟩
  refine ⟨χ.re, χ.im, ?_, fun θ ⟨h0, h1⟩ => hcr ⟨θ, ?_⟩⟩
  · have h2 : ‖χ‖ < δ := by simpa using hcb
    have h3 : ‖χ‖ ^ 2 = χ.re ^ 2 + χ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← h3]
    exact pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
  · apply Complex.ext
    · simp [f]; linarith
    · simp [f]; linarith

/-- The spinor over a unit vector `γ` with `γ₃ < 1`: `σ₁ = √((1 - γ₃)/2)`,
`σ₂ = (γ₁ + i γ₂) / (2 σ₁)`. -/
def spinor (γ : R3) : C2 :=
  !₂[((√((1 - γ 2) / 2) : ℝ) : ℂ), ((γ 0 : ℂ) + (γ 1 : ℂ) * I) / ((2 * √((1 - γ 2) / 2) : ℝ) : ℂ)]

lemma M_spinor {γ : R3} (hγ : ‖γ‖ = 1) (h2 : γ 2 < 1) : M (spinor γ) = γ := by
  have hs : 0 < (1 - γ 2) / 2 := by linarith
  set σ₁ := √((1 - γ 2) / 2) with hσ₁
  have hpos : 0 < σ₁ := Real.sqrt_pos.mpr hs
  have hsq : σ₁ ^ 2 = (1 - γ 2) / 2 := Real.sq_sqrt hs.le
  have hn : γ 0 ^ 2 + γ 1 ^ 2 + γ 2 ^ 2 = 1 := by rw [← normSq_R3, hγ, one_pow]
  have e0 : spinor γ 0 = (σ₁ : ℂ) := by simp [spinor, hσ₁]
  have e1 : spinor γ 1 = ((γ 0 / (2 * σ₁) : ℝ) : ℂ) + ((γ 1 / (2 * σ₁) : ℝ) : ℂ) * I := by
    simp only [spinor, ← hσ₁]
    simp
    ring
  have hre : (spinor γ 1).re = γ 0 / (2 * σ₁) := by
    rw [e1]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have him : (spinor γ 1).im = γ 1 / (2 * σ₁) := by
    rw [e1]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hprod : conj (spinor γ 0) * spinor γ 1 = (σ₁ : ℂ) * spinor γ 1 := by
    rw [e0, Complex.conj_ofReal]
  ext l
  fin_cases l
  · change M (spinor γ) 0 = γ 0
    rw [M_zero, hprod, Complex.re_ofReal_mul, hre]
    field_simp
  · change M (spinor γ) 1 = γ 1
    rw [M_one, hprod, Complex.im_ofReal_mul, him]
    field_simp
  · change M (spinor γ) 2 = γ 2
    rw [M_two, Complex.sq_norm, Complex.normSq_apply, hre, him, e0, Complex.norm_real,
      Real.norm_of_nonneg hpos.le, hsq]
    have h3 : γ 0 / (2 * σ₁) * (γ 0 / (2 * σ₁)) + γ 1 / (2 * σ₁) * (γ 1 / (2 * σ₁)) =
        (γ 0 ^ 2 + γ 1 ^ 2) / (4 * σ₁ ^ 2) := by field_simp; ring
    rw [h3, hsq]
    have h4 : 1 - γ 2 ≠ 0 := by linarith
    have h5 : γ 0 ^ 2 + γ 1 ^ 2 = (1 - γ 2) * (1 + γ 2) := by linarith
    rw [h5]
    field_simp
    ring

/-- **Lemma 12.** For a `C¹` closed curve `β` in `ℝ³` and `δ > 0` there is a `C¹` closed curve `σ`
of unit spinors such that every `Re (e^{iψ} F(σ(θ)))` is a unit vector, orthogonal to `β(θ)` up to
an error less than `δ`. -/
theorem lemma12 (β : ℝ → R3) (hβ : ContDiff ℝ 1 β) (hper : Function.Periodic β (2 * π))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ σ : ℝ → C2, ContDiff ℝ 1 σ ∧ Function.Periodic σ (2 * π) ∧ (∀ θ, ‖σ θ‖ = 1) ∧
      ∀ θ ψ : ℝ, ‖reVec (cexp (ψ * I) • F (σ θ))‖ = 1 ∧
        |(inner ℝ (β θ) (reVec (cexp (ψ * I) • F (σ θ))) : ℝ)| < δ := by
  obtain ⟨χ₁, χ₂, hc, hne⟩ := exists_small_shift (hβ.differentiable one_ne_zero) hδ
  let χ : R3 := !₂[χ₁, χ₂, 0]
  have hcn : ‖χ‖ < δ := by
    refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
    rw [normSq_R3]
    simpa [χ] using hc
  let β' : ℝ → R3 := fun θ => β θ + χ
  have hβ'0 : ∀ θ, β' θ 0 = β θ 0 + χ₁ := fun θ => by simp [β', χ]
  have hβ'1 : ∀ θ, β' θ 1 = β θ 1 + χ₂ := fun θ => by simp [β', χ]
  have hhor : ∀ θ, 0 < β' θ 0 ^ 2 + β' θ 1 ^ 2 := by
    intro θ
    rw [hβ'0, hβ'1]
    rcases not_and_or.mp (hne θ) with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (β θ 1 + χ₂)]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (β θ 0 + χ₁)]
  have hβ'n : ∀ θ, β' θ ≠ 0 := by
    intro θ h
    have := hhor θ
    rw [h] at this
    simp at this
  have hβ'pos : ∀ θ, 0 < ‖β' θ‖ := fun θ => norm_pos_iff.mpr (hβ'n θ)
  let γ : ℝ → R3 := fun θ => (‖β' θ‖)⁻¹ • β' θ
  have hγn : ∀ θ, ‖γ θ‖ = 1 := fun θ => by
    simp only [γ, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hβ'pos θ).ne'
  have hβ'γ : ∀ θ, β' θ = ‖β' θ‖ • γ θ := fun θ => by
    simp only [γ, smul_smul]
    rw [mul_inv_cancel₀ (hβ'pos θ).ne', one_smul]
  have hγ2 : ∀ θ, γ θ 2 < 1 := by
    intro θ
    have h1 : γ θ 0 ^ 2 + γ θ 1 ^ 2 + γ θ 2 ^ 2 = 1 := by rw [← normSq_R3, hγn, one_pow]
    have h2 : 0 < γ θ 0 ^ 2 + γ θ 1 ^ 2 := by
      have h3 : γ θ 0 ^ 2 + γ θ 1 ^ 2 = (‖β' θ‖⁻¹) ^ 2 * (β' θ 0 ^ 2 + β' θ 1 ^ 2) := by
        simp only [γ, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h3]
      exact mul_pos (pow_pos (inv_pos.mpr (hβ'pos θ)) 2) (hhor θ)
    nlinarith
  -- regularity
  have hβ's : ContDiff ℝ 1 β' := hβ.add contDiff_const
  have hγs : ContDiff ℝ 1 γ := ((hβ's.norm ℝ hβ'n).inv fun θ => (hβ'pos θ).ne').smul hβ's
  have hγc : ∀ l : Fin 3, ContDiff ℝ 1 fun θ => γ θ l := fun l => (contDiff_euclidean.mp hγs) l
  have hs1 : ContDiff ℝ 1 fun θ => √((1 - γ θ 2) / 2) :=
    ((contDiff_const.sub (hγc 2)).div_const 2).sqrt fun θ => by
      have := hγ2 θ; exact (by linarith : 0 < (1 - γ θ 2) / 2).ne'
  have hs1ne : ∀ θ, ((2 * √((1 - γ θ 2) / 2) : ℝ) : ℂ) ≠ 0 := fun θ => by
    have h1 : 0 < (1 - γ θ 2) / 2 := by have := hγ2 θ; linarith
    have h2 := Real.sqrt_pos.mpr h1
    exact_mod_cast (by positivity : 0 < 2 * √((1 - γ θ 2) / 2)).ne'
  have hofR : ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → ContDiff ℝ 1 fun θ => (f θ : ℂ) :=
    fun hf => Complex.ofRealCLM.contDiff.comp hf
  have hσs : ContDiff ℝ 1 fun θ => spinor (γ θ) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact hofR hs1
    · have h1 : ContDiff ℝ 1 fun θ => ((γ θ 0 : ℂ) + (γ θ 1 : ℂ) * I) *
          (((2 * √((1 - γ θ 2) / 2) : ℝ) : ℂ))⁻¹ :=
        ((hofR (hγc 0)).add ((hofR (hγc 1)).mul contDiff_const)).mul
          ((hofR (contDiff_const.mul hs1)).inv hs1ne)
      exact h1
  have hM : ∀ θ, M (spinor (γ θ)) = γ θ := fun θ => M_spinor (hγn θ) (hγ2 θ)
  have hL : ∀ θ, L (spinor (γ θ)) = 1 := fun θ => by rw [← norm_M, hM, hγn]
  have hexp : ∀ ψ : ℝ, ‖cexp (ψ * I)‖ = 1 := fun ψ => Complex.norm_exp_ofReal_mul_I ψ
  refine ⟨fun θ => spinor (γ θ), hσs, fun θ => ?_, fun θ => ?_, fun θ ψ => ?_⟩
  · simp only [γ, β', hper θ]
  · refine eq_of_sq_eq (norm_nonneg _) zero_le_one ?_
    rw [← L_eq, hL, one_pow]
  · have hunit : ‖reVec (cexp (ψ * I) • F (spinor (γ θ)))‖ = 1 := by
      rw [norm_reVec_smul_F, hexp, hL, one_mul]
    refine ⟨hunit, ?_⟩
    have horth : inner ℝ (β' θ) (reVec (cexp (ψ * I) • F (spinor (γ θ)))) = 0 := by
      have h1 := inner_reVec_M (cexp (ψ * I)) (spinor (γ θ))
      rw [hM] at h1
      rw [hβ'γ θ, real_inner_smul_left, real_inner_comm, h1, mul_zero]
    have hββ' : β θ = β' θ - χ := by simp [β']
    rw [hββ', inner_sub_left, horth, zero_sub, abs_neg]
    calc _ ≤ ‖χ‖ * ‖reVec (cexp (ψ * I) • F (spinor (γ θ)))‖ := abs_real_inner_le_norm _ _
      _ = ‖χ‖ := by rw [hunit, mul_one]
      _ < δ := hcn

end Spinor

#print axioms Spinor.lemma12
