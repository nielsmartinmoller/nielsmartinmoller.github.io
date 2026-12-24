/-
Proposition 16 of "Calabi's Conjectures for Hypersurfaces": the inductive step for `n = 2`.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last line prints the axioms used.

Dictionary (paper ↔ this file)
  u ∈ C(D̄₁, ℂ²) holomorphic on D₁     ↔ `DiffContOnCl ℂ u (ball 0 1)` (Mathlib)
  the conditions (6.1) on N            ↔ `exists_threshold₂`
  ‖Z‖_∞ ≤ 6BA/N + δ² ≤ 7δ²            ↔ `X_cross₂`, and `Step.size_estimate` with `K = 6`
  u⁺ = (a, b + ζ₀) or (a + ζ₀, b)      ↔ `exists_shift`

The main statement is `Planar.proposition16` at the end of the file. The proof is the one in the paper. The
estimates taken "exactly as in Step 2 of Proposition 14" are `Step.norm_X_cross_le` and
`Step.size_estimate` in `Proposition14.lean`.
-/
import HolomorphicProfile
import Proposition14
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Topology.Algebra.Module.Cardinality

open MeasureTheory Set Metric Filter Topology Complex Spinor ProfileSurface Step
open scoped Real ComplexConjugate ContDiff

noncomputable section

namespace Planar

/-! ## Removing the zeros of a holomorphic map -/

/-- A holomorphic function on `D₁` that is not identically zero has finitely many zeros in `D̄_R`. -/
lemma finite_zeros {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {R : ℝ} (hR : R < 1)
    (h0 : ∃ z ∈ ball (0 : ℂ) 1, f z ≠ 0) : {z ∈ closedBall (0 : ℂ) R | f z = 0}.Finite := by
  by_contra hinf
  obtain ⟨z₀, hz₀, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall (0 : ℂ) R) (sep_subset _ _)
  have h1 : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 :=
    (accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz => hz.2
  obtain ⟨z, hz, hne⟩ := h0
  exact hne ((hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (closedBall_subset_ball hR hz₀) h1 hz)

/-- If the component `v_i` is not identically zero, an arbitrarily small constant added to the other
component removes the zeros of `v` in `D̄_R`. -/
lemma exists_shift {v : ℂ → C2} (hv : DifferentiableOn ℂ v (ball 0 1)) {R : ℝ} (hR : R < 1)
    (h0 : ∃ z ∈ ball (0 : ℂ) 1, v z ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : Fin 2) (ζ₀ : ℂ), ‖ζ₀‖ < ε ∧
      ∀ z ∈ closedBall (0 : ℂ) R, v z + EuclideanSpace.single l ζ₀ ≠ 0 := by
  obtain ⟨z₁, hz₁, hne⟩ := h0
  obtain ⟨i, hi⟩ : ∃ i, v z₁ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by ext i; simpa using h i)
  obtain ⟨l, hl⟩ : ∃ l : Fin 2, l ≠ i := exists_ne i
  have hfin := finite_zeros (differentiableOn_euclidean.mp hv i) hR ⟨z₁, hz₁, hi⟩
  -- avoid the finite set `-v_l(S₀)`
  obtain ⟨ζ₀, hζ, hζε⟩ := (Set.Countable.dense_compl ℝ (hfin.image fun z => -v z l).countable).exists_mem_open
    isOpen_ball ⟨0, mem_ball_self hε⟩
  refine ⟨l, ζ₀, by simpa using hζε, fun z hz h => hζ ⟨z, ⟨hz, ?_⟩, ?_⟩⟩
  · have := congrArg (fun x : C2 => x i) h
    simpa [hl.symm] using this
  · have := congrArg (fun x : C2 => x l) h
    have h2 : v z l + ζ₀ = 0 := by simpa using this
    exact neg_eq_of_add_eq_zero_right h2

/-! ## The estimates -/

/-- The conditions (6.1) hold for all large `N`, with `A = √(δN)`. -/
lemma exists_threshold₂ {δ B a η rs : ℝ} (m : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (hη : 0 < η) (hrs0 : 0 < rs) (hrs1 : rs < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N ∧ a ≤ N ∧ 2 * m ≤ N ∧ 32 * B ≤ √(δ * N) ∧
      B * √(δ * N) / N ≤ δ ^ 2 ∧ rs < 1 - 1 / N ∧ 2 * √(δ * N) * rs ^ (N - m) < η / 2 := by
  obtain ⟨N₁, h1⟩ := exists_threshold (lam := 0) m hδ hδ1 hB le_rfl ha hη hrs0 hrs1
  have hlim := tendsto_self_mul_const_pow_of_lt_one hrs0.le hrs1
  have hpos : 0 < η / 4 * rs ^ m := by positivity
  obtain ⟨N₂, h2⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hpos))
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := h1 N ((le_max_left _ _).trans hN)
  have hmN : 2 * m ≤ N := by
    have : (2 * m : ℝ) ≤ N := by linarith
    exact_mod_cast this
  refine ⟨g1, g2, hmN, g4, g5, g6, ?_⟩
  have h3 := h2 N ((le_max_right _ _).trans hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hAN : √(δ * N) ≤ N := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h4 : rs ^ N = rs ^ (N - m) * rs ^ m := by rw [← pow_add]; congr 1; omega
  rw [h4, ← mul_assoc] at h3
  have h5 : (N : ℝ) * rs ^ (N - m) < η / 4 := lt_of_mul_lt_mul_right h3 (by positivity)
  have h6 : √(δ * N) * rs ^ (N - m) ≤ N * rs ^ (N - m) := by gcongr
  linarith

/-- `‖X_v - X_u - X_Ψ‖_∞ ≤ 6BA/N ≤ 6δ²` for `v = u + Ψ`, from (2.10). -/
lemma X_cross₂ {u Ψ : ℂ → C2} {δ B A : ℝ} {N m : ℕ} (hu : ContinuousOn u (closedBall 0 1))
    (hΨ : ContinuousOn Ψ (closedBall 0 1)) (hB : 1 ≤ B) (hA : 0 < A) (hN : 2 ≤ N) (hmN : 2 * m ≤ N)
    (hδ1 : δ ≤ 1 / 16) (hBAN : B * A / N ≤ δ ^ 2) (huB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B)
    (hΨA : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Ψ z‖ ≤ A * ((1 + δ / 6) * ‖z‖ ^ (N - m)))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    ‖X (fun z => u z + Ψ z) (r * cexp (θ * I)) - X u (r * cexp (θ * I)) - X Ψ (r * cexp (θ * I))‖ ≤
      6 * δ ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hint : IntervalIntegrable (fun s : ℝ => 3 * (B * A) * s ^ (N - m)) volume 0 r :=
    (by fun_prop : Continuous fun s : ℝ => 3 * (B * A) * s ^ (N - m)).intervalIntegrable _ _
  refine (norm_X_cross_le hu (hu.add hΨ) hΨ hr hint θ fun s hs => ?_).trans ?_
  · have hm := polar_mem (θ := θ) hs
    have h1 := norm_F_add_le (u (s * cexp (θ * I))) (Ψ (s * cexp (θ * I)))
    have h2 := huB _ hm
    have h3 := hΨA _ hm
    rw [norm_mul, norm_cexp, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.1] at h3
    have hp : 0 ≤ s ^ (N - m) := pow_nonneg hs.1 _
    refine h1.trans ?_
    calc 2 * √2 * ‖u (s * cexp (θ * I))‖ * ‖Ψ (s * cexp (θ * I))‖
        ≤ 2 * (10 / 7) * B * (A * ((1 + 1 / 16 / 6) * s ^ (N - m))) := by
          gcongr
          · exact sqrt_two_le
          · exact h3.trans (by gcongr)
      _ = (2 * (10 / 7) * (1 + 1 / 16 / 6)) * (B * A * s ^ (N - m)) := by ring
      _ ≤ 3 * (B * A * s ^ (N - m)) := by gcongr; norm_num
      _ = _ := by ring
  · -- `∫₀^r s^{N-m} ds ≤ 1/(N - m + 1) ≤ 2/N`
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h1 : r ^ (N - m + 1) ≤ 1 := pow_le_one₀ hr.1 hr.2
    have h2 : (N : ℝ) / 2 ≤ ((N - m : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * m : ℝ) ≤ N := by exact_mod_cast hmN
      linarith
    calc 3 * (B * A) * ((r ^ (N - m + 1) - 0 ^ (N - m + 1)) / (((N - m : ℕ) : ℝ) + 1))
        ≤ 3 * (B * A) * (1 / (N / 2)) := by
          gcongr
          rw [zero_pow (Nat.succ_ne_zero _), sub_zero]; exact h1
      _ = 6 * (B * A / N) := by field_simp; norm_num
      _ ≤ _ := by gcongr

/-! ## The proposition -/

/-- **Proposition 16** (the inductive step for `n = 2`). `DiffContOnCl ℂ u (ball 0 1)` says that `u` is
holomorphic on `D₁` and continuous on `D̄₁`. In (i), `sup_{D̄_{r_*}} |u⁺ - u| < η` is stated as a bound by
some `η' < η`; the set `1 - 1/N ≤ |z| ≤ 1 - 1/(2N)` in (iii) is the annulus `𝒜_N`. -/
theorem proposition16 (u : ℂ → C2) (hu : DiffContOnCl ℂ u (ball 0 1))
    (hXu : ∀ z ∈ closedBall (0 : ℂ) 1, ‖X u z‖ ≤ 1 / 4) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16)
    (rs : ℝ) (hrs0 : 0 < rs) (hrs1 : rs < 1) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ u' : ℂ → C2, DiffContOnCl ℂ u' (ball 0 1) ∧
      -- (i)
      rs < 1 - 1 / N ∧ (∃ η' < η, ∀ z ∈ closedBall (0 : ℂ) rs, ‖u' z - u z‖ ≤ η') ∧
      -- (ii)
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖X u' z‖ ^ 2 ≤ ‖X u z‖ ^ 2 + 10 * δ ^ 2) ∧
      -- (iii)
      (∀ z : ℂ, 1 - 1 / N ≤ ‖z‖ → ‖z‖ ≤ 1 - 1 / (2 * N) → √(δ * N) / 16 ≤ ‖u' z‖) ∧
      ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / (2 * N)), u' z ≠ 0 := by
  have huc : ContinuousOn u (closedBall 0 1) := hu.continuousOn_ball
  obtain ⟨σ, hσc, hσp, hσ1, hdir⟩ := lemma12 _
    (Holomorphic.contDiff_boundary hu.differentiableOn huc) (periodic_boundary u) δ hδ0
  obtain ⟨m, Cσ, hCσ, Hw⟩ := BoundaryWave.lemma13 σ hσc.continuous hσp hσ1 δ hδ0 hδ
  have hCσ0 : 0 < Cσ := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn huc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  set B := 1 + M with hBdef
  have hB1 : 1 ≤ B := by linarith
  have huB : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u z‖ ≤ B := fun z hz => by linarith [hM z hz]
  obtain ⟨N₀, hN₀⟩ := exists_threshold₂ (a := 6 * Cσ / δ) m hδ0 (by linarith) hB1 (by positivity) hη
    hrs0 hrs1
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN2, n1, hmN, hBA, hBAN, hrsN, hηN⟩ := hN₀ N hN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨-, P, hP⟩ := Hw N n1
  set A := √(δ * N) with hA
  have hA2 : A ^ 2 = δ * N := Real.sq_sqrt (by positivity)
  have hA0 : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB2N : B ^ 2 / N ≤ δ := by
    have h1 : B ^ 2 / N ≤ B * A / N := by gcongr; nlinarith
    have h2 : δ ^ 2 ≤ δ := by nlinarith
    linarith
  -- `Ψ = A P_N` and `v = u + Ψ`
  set Ψ : ℂ → C2 := fun z => (A : ℂ) • BoundaryWave.polyMap P z with hΨdef
  have hΨh : ContDiff ℂ 1 Ψ := (contDiff_const (c := (A : ℂ))).smul (contDiff_polyMap P)
  have hΨc : ContinuousOn Ψ (closedBall 0 1) := hΨh.continuous.continuousOn
  have hΨn : ∀ z, ‖Ψ z‖ = A * ‖BoundaryWave.polyMap P z‖ := fun z => by
    rw [hΨdef, norm_smul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
  have hPz : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖BoundaryWave.polyMap P z‖ ≤ (1 + δ / 6) * ‖z‖ ^ (N - m) ∧
      (1 - 1 / N ≤ ‖z‖ → (1 - δ / 3) * ‖z‖ ^ N ≤ ‖BoundaryWave.polyMap P z‖) := by
    intro z hz
    have h1 := hP ‖z‖ ⟨norm_nonneg z, mem_closedBall_zero_iff.mp hz⟩ (Complex.arg z)
    rw [polar_form] at h1
    exact ⟨h1.1, h1.2.1⟩
  have hΨA : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Ψ z‖ ≤ A * ((1 + δ / 6) * ‖z‖ ^ (N - m)) := by
    intro z hz
    rw [hΨn]; gcongr; exact (hPz z hz).1
  have hY : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      ‖X Ψ (r * cexp (θ * I)) - (A ^ 2) • BoundaryWave.Y N σ r θ‖ ≤ δ ^ 2 := by
    intro r hr θ
    rw [hΨdef, X_real_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), hA2]
    calc δ * N * ‖X (BoundaryWave.polyMap P) (r * cexp (θ * I)) - BoundaryWave.Y N σ r θ‖
        ≤ δ * N * (δ / N) := by gcongr; exact (hP r hr θ).2.2
      _ = δ ^ 2 := by field_simp
  set v : ℂ → C2 := fun z => u z + Ψ z with hvdef
  have hvd : DifferentiableOn ℂ v (ball 0 1) :=
    hu.differentiableOn.add (hΨh.differentiable one_ne_zero).differentiableOn
  have hvc : ContinuousOn v (closedBall 0 1) := huc.add hΨc
  -- `|X_v|² ≤ |X_u|² + (7/4 + 7) δ²`
  have hsize := fun z (hz : z ∈ closedBall (0 : ℂ) 1) => size_estimate (K := 6) hδ0 hδ hN0 hA2 hB2N huc
    huB hXu hdir hY (v := v)
    (fun r hr θ => X_cross₂ huc hΨc hB1 hA0 hN2 hmN hδ hBAN huB hΨA hr θ) (by nlinarith) hz
  -- `|v| ≥ A/8` on the annulus
  have hlow : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - 1 / N ≤ ‖z‖ → A / 8 ≤ ‖v z‖ := by
    intro z hz hzr
    have h1 := (hPz z hz).2 hzr
    have h2 := quarter_le_pow hN2 hzr
    have h3 : 7 / 32 * A ≤ ‖Ψ z‖ := by
      rw [hΨn]
      calc 7 / 32 * A = A * (7 / 8 * (1 / 4)) := by ring
        _ ≤ A * ((1 - δ / 3) * ‖z‖ ^ N) := by gcongr <;> linarith
        _ ≤ _ := by gcongr
    have h4 : ‖Ψ z‖ ≤ ‖v z‖ + ‖u z‖ := by
      have := norm_sub_le (v z) (u z)
      rwa [hvdef, add_sub_cancel_left] at this
    linarith [huB z hz]
  have hinv : (0 : ℝ) < 1 / (2 * N) ∧ (1 : ℝ) / (2 * N) ≤ 1 / 4 :=
    ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  have hsub : ∀ z : ℂ, ‖z‖ ≤ 1 - 1 / (2 * N) → z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff]; linarith [hinv.1]
  -- zero removal, with the tolerance `η₀ = min {η/2, A/16, δ²/(10A)}`
  set η₀ := min (min (η / 2) (A / 16)) (δ ^ 2 / (10 * A)) with hη₀
  have hη0 : 0 < η₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hη1 : η₀ ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η₀ ≤ A / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η₀ ≤ δ ^ 2 / (10 * A) := min_le_right _ _
  have hv0 : ∃ z ∈ ball (0 : ℂ) 1, v z ≠ 0 := by
    have e : ‖((1 - 1 / (2 * N) : ℝ) : ℂ)‖ = 1 - 1 / (2 * N) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hinv.2])]
    refine ⟨((1 - 1 / (2 * N) : ℝ) : ℂ), by rw [mem_ball_zero_iff, e]; linarith [hinv.1], ?_⟩
    have h1 := hlow _ (hsub _ e.le) (by
      rw [e]
      have : 1 / (2 * N : ℝ) ≤ 1 / N := by gcongr; linarith
      linarith)
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h1)
  obtain ⟨l, ζ₀, hζ, hu0⟩ := exists_shift hvd (R := 1 - 1 / (2 * N)) (by linarith [hinv.1]) hv0 hη0
  set u' : ℂ → C2 := fun z => v z + EuclideanSpace.single l ζ₀ with hu'
  have hdiff : ∀ z, ‖u' z - v z‖ = ‖ζ₀‖ := fun z => by
    rw [hu', add_sub_cancel_left]; simp
  have hu'c : ContinuousOn u' (closedBall 0 1) := hvc.add continuousOn_const
  refine ⟨u', ⟨hvd.add_const _, by rwa [closure_ball _ one_ne_zero]⟩, hrsN,
    ⟨‖ζ₀‖ + 2 * A * rs ^ (N - m), by linarith, fun z hz => ?_⟩, fun z hz => ?_, fun z h1 h2 => ?_, hu0⟩
  · -- (i): `|Ψ| ≤ 2 A r_*^{N-m}` on `D̄_{r_*}`
    have h1 := hΨA z (closedBall_subset_closedBall hrs1.le hz)
    have h2 := mem_closedBall_zero_iff.mp hz
    have h3 : ‖Ψ z‖ ≤ 2 * A * rs ^ (N - m) := by
      calc ‖Ψ z‖ ≤ A * ((1 + δ / 6) * ‖z‖ ^ (N - m)) := h1
        _ ≤ A * (2 * rs ^ (N - m)) := by gcongr; linarith
        _ = _ := by ring
    calc ‖u' z - u z‖ = ‖(u' z - v z) + Ψ z‖ := by congr 1; simp only [hvdef]; abel
      _ ≤ ‖u' z - v z‖ + ‖Ψ z‖ := norm_add_le _ _
      _ ≤ _ := by rw [hdiff]; gcongr
  · -- (ii)
    obtain ⟨g1, g2⟩ := hsize z hz
    have hvA : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ 2 * A := by
      intro z hz
      have h1 : ‖z‖ ^ (N - m) ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz)
      have h2 : ‖Ψ z‖ ≤ A * ((1 + 1 / 16 / 6) * 1) := (hΨA z hz).trans (by gcongr)
      have h3 : ‖v z‖ ≤ ‖u z‖ + ‖Ψ z‖ := norm_add_le _ _
      linarith [huB z hz]
    have hsum : ∀ z ∈ closedBall (0 : ℂ) 1, ‖u' z‖ + ‖v z‖ ≤ 5 * A := by
      intro z hz
      have h1 : ‖u' z‖ ≤ ‖u' z - v z‖ + ‖v z‖ := by simpa using norm_add_le (u' z - v z) (v z)
      rw [hdiff] at h1
      linarith [hvA z hz]
    have h1 := X_lipschitz hvc hu'c (by positivity) hη0.le hsum
      (fun z _ => (hdiff z).le.trans hζ.le) hz
    have h2 : ‖X u' z - X v z‖ ≤ δ ^ 2 := by
      refine h1.trans ?_
      calc √2 * (5 * A * η₀) ≤ 2 * (5 * A * (δ ^ 2 / (10 * A))) := by
            gcongr; linarith [sqrt_two_le]
        _ = δ ^ 2 := by field_simp; norm_num
    have h4 : ‖X u' z‖ ≤ ‖X v z‖ + ‖X u' z - X v z‖ := by
      have := norm_add_le (X v z) (X u' z - X v z)
      rwa [add_sub_cancel] at this
    have h5 := norm_sq_perturb (sq_nonneg δ) h2 (by nlinarith)
    nlinarith [sq_nonneg δ]
  · -- (iii)
    have h3 := hlow z (hsub z h2) h1
    have h5 : ‖v z‖ ≤ ‖u' z‖ + ‖u' z - v z‖ := by
      have := norm_sub_le (u' z) (u' z - v z)
      rwa [sub_sub_cancel] at this
    rw [hdiff] at h5
    linarith

end Planar

#print axioms Planar.proposition16
