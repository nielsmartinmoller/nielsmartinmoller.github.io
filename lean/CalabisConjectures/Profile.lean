/-
The analytic half of the proof of Theorem 1 of "Calabi's Conjectures for Hypersurfaces"
(the first half of Section 5): the infinite induction and the passage to the limit.

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last line prints the axioms used.

The main statement is `Profile.exists_profile`: a solution `u` of (2.6) on `D₁` without zeros, with
`|X_u| ≤ 1/4`, and disjoint annuli `a_j ≤ |z| ≤ b_j` on which `|u|² ≥ c_j`, with
`Σ c_j (b_j - a_j) = ∞`. These are the annuli `𝒜_{N_j}`, and `c_j = δ_j N_j / 1024`.

The induction and the limit (`Profile.exists_limit`) are proved for any class of maps with the property of
Proposition 14, because Theorem 15 (`n = 2`) uses them for holomorphic maps.

Three details differ from the paper. The factor `½` in (5.2) comes from an induction with the factors
`½ + ½ · 2^{-n}` instead of the product `∏ (1 - 2^{-ℓ-2})`. The convergence `X_{u_j} → X_u` and
`Q_k(u_j) → Q_k(u)` is proved pointwise instead of locally uniformly. The passage to the limit in the
integrals, for `X_u` and for the equation (2.6), uses dominated convergence.

Indices start at `0` here and at `1` in the paper: the step from `u_j` to `u_{j+1}` uses
`δ_{j+1} = δ₀ / (j + 1)`, `η_{j+1} = 2^{-j-3} min {1, min |u_j|}` and `N_{j+1} ≥ 2^{j+1}`, and the integer
`N_{j+1}` of the paper is `N j`.
-/
import Proposition14
import Mathlib.Analysis.PSeries

open MeasureTheory Set Metric Filter Topology Complex TwoScale Spinor Regularity ZeroRemoval
open scoped Real ComplexConjugate ContDiff Interval

noncomputable section

namespace Profile

/-! ## The starting solution `u₀ = (1/4, 1/4)` -/

/-- The constant starting solution. -/
def u₀ : ℂ → C2 := fun _ => !₂[1 / 4, 1 / 4]

lemma normSq_u₀ (z : ℂ) : ‖u₀ z‖ ^ 2 = 1 / 8 := by
  rw [normSq_C2]; simp [u₀]; norm_num

lemma u₀_ne (z : ℂ) : u₀ z ≠ 0 := by
  intro h
  have := normSq_u₀ z
  rw [h, norm_zero] at this
  norm_num at this

lemma norm_X_u₀ {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖X u₀ z‖ ^ 2 ≤ 1 / 64 := by
  have h1 : X u₀ z = reVec (z • F (!₂[1 / 4, 1 / 4] : C2)) := by
    have h : ∀ s : ℝ, z • F (u₀ (s * z)) = z • F (!₂[1 / 4, 1 / 4] : C2) := fun _ => rfl
    simp only [X, h, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [h1, norm_reVec_smul_F, L_eq]
  have h2 := normSq_u₀ 0
  simp only [u₀] at h2
  rw [h2]
  have h3 := mem_closedBall_zero_iff.mp hz
  have h4 := norm_nonneg z
  nlinarith

lemma sol_u₀ (k : ℕ) : IsSolution k u₀ where
  cont := continuousOn_const
  pos z hz := by
    have h1 := norm_X_u₀ hz
    rw [normSq_R3] at h1
    simp only [t]
    nlinarith [sq_nonneg (X u₀ z 0), sq_nonneg (X u₀ z 1), sq_nonneg (X u₀ z 2 + 1 / 2)]
  eq := (dbarOn_one _ _).mp ((dbarOn_holo (contDiff_const (c := (!₂[1 / 4, 1 / 4] : C2)))).congr
    (fun _ _ => rfl) fun z _ => by simp [Q, G, u₀])

/-! ## The induction -/

/-- The budget: `Σ_{l < j} 1/(l+1)² ≤ 2`. -/
lemma sum_inv_sq_le (j : ℕ) : ∑ l ∈ Finset.range j, (1 / ((l : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) := by
  have h : ∀ j : ℕ, 1 ≤ j → ∑ l ∈ Finset.range j, (1 / ((l : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) - 1 / (j : ℝ) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [Finset.sum_range_succ]
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have h1 : (1 / ((j : ℝ) + 1)) ^ 2 ≤ 1 / j - 1 / (j + 1) := by
        rw [div_sub_div _ _ hj0.ne' (by positivity), div_pow, div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast
      linarith
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have := h j hj
    have h2 : (0 : ℝ) ≤ 1 / j := by positivity
    linarith

/-- The inductive step as a property of a class `Sol` of maps `u : D̄₁ → ℂ²`, with the constants `δ_*`
and `C_*`. For the solutions of (2.6) on `D̄₁` this is Proposition 14. For the maps that are holomorphic
on `D₁` and continuous on `D̄₁` it is Proposition 16 (`n = 2`). -/
def StepProperty (Sol : (ℂ → C2) → Prop) (δs Cs : ℝ) : Prop :=
  ∀ u : ℂ → C2, Sol u → (∀ z ∈ closedBall (0 : ℂ) 1, ‖X u z‖ ≤ 1 / 4) →
    ∀ δ : ℝ, 0 < δ → δ ≤ δs → ∀ rs : ℝ, 0 < rs → rs < 1 → ∀ η : ℝ, 0 < η →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ v : ℂ → C2, Sol v ∧
      rs < 1 - 1 / N ∧ (∃ η' < η, ∀ z ∈ closedBall (0 : ℂ) rs, ‖v z - u z‖ ≤ η') ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖X v z‖ ^ 2 ≤ ‖X u z‖ ^ 2 + Cs * δ ^ 2) ∧
      (∀ z : ℂ, 1 - 1 / N ≤ ‖z‖ → ‖z‖ ≤ 1 - 1 / (2 * N) → √(δ * N) / 16 ≤ ‖v z‖) ∧
      ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / (2 * N)), v z ≠ 0

/-- The state after `j` steps: a map in `Sol` without zeros on `D̄_r`, with
`|X|² ≤ 1/64 + C_* Σ_{l ≤ j} δ_l²`. -/
def Good (Sol : (ℂ → C2) → Prop) (Cs δ₀ : ℝ) (j : ℕ) (s : (ℂ → C2) × ℝ) : Prop :=
  Sol s.1 ∧ 0 < s.2 ∧ s.2 < 1 ∧ (∀ z ∈ closedBall (0 : ℂ) s.2, s.1 z ≠ 0) ∧
    ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖X s.1 z‖ ^ 2 ≤ 1 / 64 + Cs * ∑ l ∈ Finset.range j, (δ₀ / ((l : ℝ) + 1)) ^ 2

/-- The relation between consecutive states, with the integer `N` used in the step. -/
def Link (δ₀ : ℝ) (j : ℕ) (s s' : (ℂ → C2) × ℝ) (N : ℕ) : Prop :=
  2 ^ (j + 1) ≤ N ∧ s'.2 = 1 - 1 / (2 * N) ∧ s.2 < 1 - 1 / N ∧
    (∀ z ∈ closedBall (0 : ℂ) s.2, ‖s'.1 z - s.1 z‖ ≤ (1 / 2) ^ (j + 3)) ∧
    (∀ z ∈ closedBall (0 : ℂ) s.2, ‖s'.1 z - s.1 z‖ ≤ (1 / 2) ^ (j + 3) * ‖s.1 z‖) ∧
    ∀ z : ℂ, 1 - 1 / N ≤ ‖z‖ → ‖z‖ ≤ 1 - 1 / (2 * N) → √(δ₀ / ((j : ℝ) + 1) * N) / 16 ≤ ‖s'.1 z‖

variable {Sol : (ℂ → C2) → Prop}

/-- One step of the induction. -/
lemma exists_step (hSol : ∀ v, Sol v → ContinuousOn v (closedBall 0 1)) {δs Cs δ₀ : ℝ} (hCs : 0 < Cs)
    (hδ₀ : 0 < δ₀) (hδs : δ₀ ≤ δs) (hbud : Cs * δ₀ ^ 2 ≤ 1 / 64) (H : StepProperty Sol δs Cs)
    (j : ℕ) (s : (ℂ → C2) × ℝ) (hs : Good Sol Cs δ₀ j s) :
    ∃ s' : (ℂ → C2) × ℝ, Good Sol Cs δ₀ (j + 1) s' ∧ ∃ N, Link δ₀ j s s' N := by
  obtain ⟨hsol, hr0, hr1, hne, hX⟩ := hs
  have hbudj : ∀ j : ℕ, Cs * ∑ l ∈ Finset.range j, (δ₀ / ((l : ℝ) + 1)) ^ 2 ≤ 1 / 32 := by
    intro j
    have e : ∑ l ∈ Finset.range j, (δ₀ / ((l : ℝ) + 1)) ^ 2 =
        δ₀ ^ 2 * ∑ l ∈ Finset.range j, (1 / ((l : ℝ) + 1)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
    rw [e]
    calc Cs * (δ₀ ^ 2 * ∑ l ∈ Finset.range j, (1 / ((l : ℝ) + 1)) ^ 2)
        ≤ Cs * (δ₀ ^ 2 * 2) := by gcongr; exact sum_inv_sq_le j
      _ ≤ 1 / 32 := by linarith
  have hXs : ∀ z ∈ closedBall (0 : ℂ) 1, ‖X s.1 z‖ ≤ 1 / 4 := by
    intro z hz
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp ?_
    have := hX z hz
    have := hbudj j
    norm_num
    linarith
  -- `|u_j| ≥ μ > 0` on `D̄_{r_j}`
  have hsub : closedBall (0 : ℂ) s.2 ⊆ closedBall 0 1 := closedBall_subset_closedBall hr1.le
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) s.2).exists_isMinOn
    ⟨0, by simpa using hr0.le⟩ ((hSol _ hsol).mono hsub).norm
  have hμ : 0 < ‖s.1 z₀‖ := norm_pos_iff.mpr (hne z₀ hz₀)
  set δ := δ₀ / ((j : ℝ) + 1) with hδ
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hδ0 : 0 < δ := by positivity
  have hδle : δ ≤ δs := (div_le_self hδ₀.le hj1).trans hδs
  obtain ⟨N₀, hN₀⟩ := H s.1 hsol hXs δ hδ0 hδle s.2 hr0 hr1
    ((1 / 2) ^ (j + 3) * min 1 ‖s.1 z₀‖) (by positivity)
  set N := max N₀ (2 ^ (j + 1)) with hN
  obtain ⟨v, hv, hrN, ⟨η', hη', hvs⟩, hXv, hA, hv0⟩ := hN₀ N (le_max_left _ _)
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := (Nat.one_le_two_pow).trans (le_max_right _ _)
    exact_mod_cast this
  have hi : 0 < 1 / (2 * N : ℝ) ∧ 1 / (2 * N : ℝ) ≤ 1 / 2 :=
    ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  refine ⟨(v, 1 - 1 / (2 * N)), ⟨hv, by simp only; linarith [hi.2], by simp only; linarith [hi.1],
    hv0, fun z hz => ?_⟩, N, le_max_right _ _, rfl, hrN, fun z hz => ?_, fun z hz => ?_, hA⟩
  · rw [Finset.sum_range_succ, mul_add, ← add_assoc]
    exact (hXv z hz).trans (by linarith [hX z hz])
  · refine (hvs z hz).trans (hη'.le.trans ?_)
    exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  · refine (hvs z hz).trans (hη'.le.trans ?_)
    gcongr
    exact (min_le_right _ _).trans (hmin hz)

/-- The sequence produced by the induction, starting from `u₀`. -/
lemma exists_sequence (hSol : ∀ v, Sol v → ContinuousOn v (closedBall 0 1)) (h₀ : Sol u₀) {δs Cs δ₀ : ℝ}
    (hCs : 0 < Cs) (hδ₀ : 0 < δ₀) (hδs : δ₀ ≤ δs) (hbud : Cs * δ₀ ^ 2 ≤ 1 / 64)
    (H : StepProperty Sol δs Cs) : ∃ (s : ℕ → (ℂ → C2) × ℝ) (N : ℕ → ℕ),
    (s 0).2 = 1 / 2 ∧ (∀ j, Good Sol Cs δ₀ j (s j)) ∧ ∀ j, Link δ₀ j (s j) (s (j + 1)) (N j) := by
  have hstep := fun j s hs => exists_step hSol hCs hδ₀ hδs hbud H j s hs
  choose! f hf N hN using hstep
  have hstart : Good Sol Cs δ₀ 0 (u₀, 1 / 2) :=
    ⟨h₀, by norm_num, by norm_num, fun z _ => u₀_ne z, fun z hz => by
      simpa using norm_X_u₀ hz⟩
  let s : ℕ → (ℂ → C2) × ℝ := fun j => Nat.rec (u₀, 1 / 2) (fun j s => f j s) j
  have hgood : ∀ j, Good Sol Cs δ₀ j (s j) := by
    intro j
    induction j with
    | zero => exact hstart
    | succ j ih => exact hf j (s j) ih
  exact ⟨s, fun j => N j (s j), rfl, hgood, fun j => hN j (s j) (hgood j)⟩

/-! ## Passing to the limit -/

/-- What the profile `u` has to satisfy apart from the equation: no zeros, `|X_u| ≤ 1/4`, and disjoint
annuli `a_j ≤ |z| ≤ b_j`, increasing to the boundary, on which `|u|² ≥ c_j`, with
`Σ c_j (b_j - a_j) = ∞`. -/
def LongProfile (u : ℂ → C2) : Prop :=
  (∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0) ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖X u z‖ ≤ 1 / 4) ∧
    ∃ a b c : ℕ → ℝ, (∀ j, 1 / 2 ≤ a j ∧ a j < b j ∧ b j < a (j + 1) ∧ b j < 1 ∧ 0 ≤ c j) ∧
      Tendsto b atTop (𝓝 1) ∧
      (∀ j, ∀ z : ℂ, a j ≤ ‖z‖ → ‖z‖ ≤ b j → c j ≤ ‖u z‖ ^ 2) ∧
      Tendsto (fun m => ∑ j ∈ Finset.range m, c j * (b j - a j)) atTop atTop

/-- **The induction and its limit.** If the inductive step holds for the class `Sol`, there are maps
`v_j` in `Sol` with `|X_{v_j}| ≤ 1/4` that converge locally uniformly on `D₁`, together with `X_{v_j}`,
and the limit is a `LongProfile`. -/
theorem exists_limit (hSol : ∀ v, Sol v → ContinuousOn v (closedBall 0 1)) (h₀ : Sol u₀) {δs Cs δ₀ : ℝ}
    (hCs : 0 < Cs) (hδ₀ : 0 < δ₀) (hδs : δ₀ ≤ δs) (hbud : Cs * δ₀ ^ 2 ≤ 1 / 64)
    (H : StepProperty Sol δs Cs) : ∃ (v : ℕ → ℂ → C2) (u : ℂ → C2),
    (∀ j, Sol (v j)) ∧ (∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, ‖X (v j) z‖ ≤ 1 / 4) ∧
    TendstoLocallyUniformlyOn v u atTop (ball 0 1) ∧
    (∀ ρ < 1, ∃ (m : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ n, ∀ z ∈ closedBall (0 : ℂ) ρ, ‖v (m + n) z‖ ≤ M) ∧
    (∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun j => X (v j) z) atTop (𝓝 (X u z))) ∧ LongProfile u := by
  obtain ⟨s, N, hs0, hgood, hlink⟩ := exists_sequence hSol h₀ hCs hδ₀ hδs hbud H
  set v : ℕ → ℂ → C2 := fun j => (s j).1 with hv
  set r : ℕ → ℝ := fun j => (s j).2 with hr
  have hr0 : ∀ j, 0 < r j := fun j => (hgood j).2.1
  have hr1 : ∀ j, r j < 1 := fun j => (hgood j).2.2.1
  have hN1 : ∀ j, (1 : ℝ) ≤ N j := fun j => by
    have : 1 ≤ N j := (Nat.one_le_two_pow).trans (hlink j).1
    exact_mod_cast this
  have hrs : ∀ j, r (j + 1) = 1 - 1 / (2 * N j) := fun j => (hlink j).2.1
  have hrN : ∀ j, r j < 1 - 1 / N j := fun j => (hlink j).2.2.1
  have hNN : ∀ j, (1 : ℝ) - 1 / N j < 1 - 1 / (2 * N j) := fun j => by
    have h := hN1 j
    have : 1 / (2 * N j : ℝ) < 1 / N j := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hrlt : ∀ j, r j < r (j + 1) := fun j => by rw [hrs]; exact (hrN j).trans (hNN j)
  have hrm : Monotone r := monotone_nat_of_le_succ fun j => (hrlt j).le
  have hrlim : Tendsto (fun j => r (j + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j : ℕ => 1 - (1 / 2 : ℝ) ^ j) atTop (𝓝 1) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_sub 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun j => ?_)
      fun j => (hr1 _).le
    simp only
    rw [hrs]
    have h2 : ((2 : ℝ) ^ j) ≤ N j := by
      have h4 : 2 ^ j ≤ N j := (Nat.pow_le_pow_right two_pos (Nat.le_succ j)).trans (hlink j).1
      exact_mod_cast h4
    have h3 : 1 / (2 * N j : ℝ) ≤ (1 / 2) ^ j := by
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [hN1 j])
    linarith
  -- every point of `D₁` lies in some `D̄_{r_m}`
  have hex : ∀ z ∈ ball (0 : ℂ) 1, ∃ m, z ∈ ball (0 : ℂ) (r m) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    obtain ⟨m, hm⟩ := (hrlim.eventually (lt_mem_nhds hz)).exists
    exact ⟨m + 1, by rwa [mem_ball_zero_iff]⟩
  have hKm : ∀ {m j : ℕ}, m ≤ j → closedBall (0 : ℂ) (r m) ⊆ closedBall 0 (r j) := fun h =>
    closedBall_subset_closedBall (hrm h)
  -- the limit
  have hstep : ∀ m j, m ≤ j → ∀ z ∈ closedBall (0 : ℂ) (r m),
      ‖v (j + 1) z - v j z‖ ≤ (1 / 2) ^ (j + 3) := fun m j hmj z hz =>
    (hlink j).2.2.2.1 z (hKm hmj hz)
  have hdist : ∀ m, ∀ z ∈ closedBall (0 : ℂ) (r m), ∀ n,
      dist (v (m + n) z) (v (m + (n + 1)) z) ≤ (1 / 8) * (1 / 2) ^ n := by
    intro m z hz n
    rw [dist_comm, dist_eq_norm]
    refine (hstep m (m + n) (by omega) z hz).trans ?_
    calc (1 / 2 : ℝ) ^ (m + n + 3) ≤ (1 / 2) ^ (n + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by rw [pow_add]; ring
  have hlim : ∀ z ∈ ball (0 : ℂ) 1, ∃ y, Tendsto (fun j => v j z) atTop (𝓝 y) := by
    intro z hz
    obtain ⟨m, hm⟩ := hex z hz
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) (1 / 8)
      (by norm_num) (hdist m z (ball_subset_closedBall hm)))
    refine ⟨y, (tendsto_add_atTop_iff_nat m).mp ?_⟩
    simpa only [add_comm m] using hy
  classical
  let u : ℂ → C2 := fun z => if hz : z ∈ ball (0 : ℂ) 1 then (hlim z hz).choose else 0
  have hu : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun j => v j z) atTop (𝓝 (u z)) := by
    intro z hz
    simp only [u, dite_eq_left hz]
    exact (hlim z hz).choose_spec
  have hball : ∀ m, closedBall (0 : ℂ) (r m) ⊆ ball 0 1 := fun m => closedBall_subset_ball (hr1 m)
  have hrate : ∀ m, ∀ z ∈ closedBall (0 : ℂ) (r m), ∀ n,
      dist (v (m + n) z) (u z) ≤ (1 / 8) * (1 / 2) ^ n / (1 - 1 / 2) := by
    intro m z hz n
    refine dist_le_of_le_geometric_of_tendsto (1 / 2) (1 / 8) (by norm_num) (hdist m z hz) ?_ n
    have := (tendsto_add_atTop_iff_nat m).mpr (hu z (hball m hz))
    simpa only [add_comm m] using this
  have hunif : TendstoLocallyUniformlyOn v u atTop (ball 0 1) := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z hz => ?_
    obtain ⟨m, hm⟩ := hex z hz
    refine ⟨closedBall 0 (r m), mem_nhdsWithin_of_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds hm) ball_subset_closedBall), ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (1 / 2) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (1 / 8)).div_const (1 - 1 / 2)
      rwa [mul_zero, zero_div] at h
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (h1.eventually (gt_mem_nhds hε))
    filter_upwards [eventually_ge_atTop (m + n₀)] with n hn z hz
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right m n₀).trans hn)
    rw [dist_comm]
    exact (hrate m z hz l).trans_lt (hn₀ l (by omega))
  have hcont : ContinuousOn u (ball 0 1) := hunif.continuousOn
    (Eventually.of_forall fun n => (hSol _ (hgood n).1).mono ball_subset_closedBall).frequently
  -- uniform bounds on `D̄_{r_m}`
  have hbd : ∀ m, ∃ M, 0 ≤ M ∧ ∀ n, ∀ z ∈ closedBall (0 : ℂ) (r m), ‖v (m + n) z‖ ≤ M := by
    intro m
    obtain ⟨M, hM0, hM⟩ := exists_bound_ball hcont (hr1 m)
    refine ⟨M + 1, by positivity, fun n z hz => ?_⟩
    have h1 := hrate m z hz n
    rw [dist_eq_norm] at h1
    have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : ‖v (m + n) z‖ ≤ ‖v (m + n) z - u z‖ + ‖u z‖ := by
      simpa using norm_add_le (v (m + n) z - u z) (u z)
    have h4 := hM z hz
    have h5 : (1 / 8 : ℝ) * (1 / 2) ^ n / (1 - 1 / 2) ≤ 1 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  -- convergence of the radial integrals
  have hXlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun j => X (v j) z) atTop (𝓝 (X u z)) := by
    intro z hz
    obtain ⟨m, hm⟩ := hex z hz
    obtain ⟨M, hM0, hM⟩ := hbd m
    have hray : ∀ s ∈ uIcc (0 : ℝ) 1, (s : ℂ) * z ∈ ball (0 : ℂ) (r m) := fun s hs =>
      mem_ball_mul hm hs
    have h1 : Tendsto (fun n => ∫ s in (0 : ℝ)..1, z • F (v (m + n) (s * z))) atTop
        (𝓝 (∫ s in (0 : ℝ)..1, z • F (u (s * z)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => ‖z‖ * (√2 * M ^ 2 + 1)) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun n => ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
        refine ((continuous_F.comp_continuousOn ((hSol _ (hgood (m + n)).1).comp
          (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * z).continuousOn fun s hs => ?_))).const_smul z
        exact closedBall_subset_closedBall (hr1 m).le
          (ball_subset_closedBall (hray s (uIoc_subset_uIcc hs)))
      · refine Eventually.of_forall fun n => Eventually.of_forall fun s hs => ?_
        rw [norm_smul]
        gcongr
        have h2 := hM n _ (ball_subset_closedBall (hray s (uIoc_subset_uIcc hs)))
        have h3 := norm_F_sub_le (v (m + n) (s * z)) 0
        have h4 : F (0 : C2) = 0 := by ext l; fin_cases l <;> simp [F]
        rw [h4, sub_zero, sub_zero, norm_zero, add_zero] at h3
        refine h3.trans ?_
        have : √2 * ‖v (m + n) (s * z)‖ * ‖v (m + n) (s * z)‖ ≤ √2 * M * M := by gcongr
        linarith [this, (by ring : √2 * M * M = √2 * M ^ 2)]
      · refine Eventually.of_forall fun s hs => ?_
        have h2 := hu _ (hball m (ball_subset_closedBall (hray s (uIoc_subset_uIcc hs))))
        have h3 := (tendsto_add_atTop_iff_nat m).mpr h2
        simp only [add_comm _ m] at h3
        exact ((continuous_F.tendsto _).comp h3).const_smul z
    have h2 : Tendsto (fun n => X (v (m + n)) z) atTop (𝓝 (X u z)) :=
      (ProfileSurface.reVecL.continuous.tendsto _).comp h1
    refine (tendsto_add_atTop_iff_nat m).mp ?_
    simpa only [add_comm _ m] using h2
  have hXv : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, ‖X (v j) z‖ ≤ 1 / 4 := by
    intro j z hz
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp ?_
    have h1 := (hgood j).2.2.2.2 z hz
    have e : ∑ l ∈ Finset.range j, (δ₀ / ((l : ℝ) + 1)) ^ 2 =
        δ₀ ^ 2 * ∑ l ∈ Finset.range j, (1 / ((l : ℝ) + 1)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
    have h2 : Cs * ∑ l ∈ Finset.range j, (δ₀ / ((l : ℝ) + 1)) ^ 2 ≤ 1 / 32 := by
      rw [e]
      calc Cs * (δ₀ ^ 2 * ∑ l ∈ Finset.range j, (1 / ((l : ℝ) + 1)) ^ 2)
          ≤ Cs * (δ₀ ^ 2 * 2) := by gcongr; exact sum_inv_sq_le j
        _ ≤ 1 / 32 := by linarith
    norm_num
    linarith
  have hXu : ∀ z ∈ ball (0 : ℂ) 1, ‖X u z‖ ≤ 1 / 4 := fun z hz =>
    le_of_tendsto (hXlim z hz).norm
      (Eventually.of_forall fun j => hXv j z (ball_subset_closedBall hz))
  -- the lower bound (5.2)
  have hlow : ∀ m, ∀ z ∈ closedBall (0 : ℂ) (r m), 1 / 2 * ‖v m z‖ ≤ ‖u z‖ := by
    intro m z hz
    have h1 : ∀ n, (1 / 2 + 1 / 2 * (1 / 2) ^ n) * ‖v m z‖ ≤ ‖v (m + n) z‖ := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        have h2 := (hlink (m + n)).2.2.2.2.1 z (hKm (by omega) hz)
        have h3 : ‖v (m + n) z‖ ≤ ‖v (m + (n + 1)) z‖ + ‖v (m + (n + 1)) z - v (m + n) z‖ := by
          have := norm_sub_le (v (m + (n + 1)) z) (v (m + (n + 1)) z - v (m + n) z)
          rwa [sub_sub_cancel] at this
        have h4 : (1 / 2 : ℝ) ^ (m + n + 3) ≤ 1 / 4 * (1 / 2) ^ n := by
          calc (1 / 2 : ℝ) ^ (m + n + 3) ≤ (1 / 2) ^ (n + 2) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            _ = _ := by rw [pow_add]; ring
        have h5 : ‖v (m + (n + 1)) z - v (m + n) z‖ ≤ 1 / 4 * (1 / 2) ^ n * ‖v (m + n) z‖ :=
          h2.trans (by gcongr)
        have h6 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h7 : (0 : ℝ) < (1 / 2) ^ n := by positivity
        have h8 : (1 - 1 / 4 * (1 / 2 : ℝ) ^ n) * ‖v (m + n) z‖ ≤ ‖v (m + (n + 1)) z‖ := by
          linarith
        refine le_trans ?_ h8
        calc (1 / 2 + 1 / 2 * (1 / 2) ^ (n + 1)) * ‖v m z‖
            ≤ (1 - 1 / 4 * (1 / 2 : ℝ) ^ n) * ((1 / 2 + 1 / 2 * (1 / 2) ^ n) * ‖v m z‖) := by
              rw [← mul_assoc]
              gcongr
              rw [pow_succ]
              nlinarith
          _ ≤ _ := by
              have : 0 ≤ 1 - 1 / 4 * (1 / 2 : ℝ) ^ n := by linarith
              gcongr
    have h2 := (tendsto_add_atTop_iff_nat m).mpr (hu z (hball m hz))
    simp only [add_comm _ m] at h2
    refine ge_of_tendsto h2.norm (Eventually.of_forall fun n => le_trans ?_ (h1 n))
    gcongr
    linarith [(by positivity : (0 : ℝ) < 1 / 2 * (1 / 2) ^ n)]
  have hne : ∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0 := by
    intro z hz h0
    obtain ⟨m, hm⟩ := hex z hz
    have h1 := hlow m z (ball_subset_closedBall hm)
    rw [h0, norm_zero] at h1
    have h2 := (hgood m).2.2.2.1 z (ball_subset_closedBall hm)
    have h3 : 0 < ‖v m z‖ := norm_pos_iff.mpr h2
    linarith
  have hbd' : ∀ ρ < 1, ∃ (m : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ n, ∀ z ∈ closedBall (0 : ℂ) ρ, ‖v (m + n) z‖ ≤ M := by
    intro ρ hρ
    obtain ⟨m, hm⟩ := (hrlim.eventually (lt_mem_nhds hρ)).exists
    obtain ⟨M, hM0, hM⟩ := hbd (m + 1)
    exact ⟨m + 1, M, hM0, fun n z hz => hM n z (closedBall_subset_closedBall hm.le hz)⟩
  refine ⟨v, u, fun j => (hgood j).1, hXv, hunif, hbd', hXlim, hne, hXu,
    fun j => 1 - 1 / N j, fun j => 1 - 1 / (2 * N j), fun j => δ₀ / ((j : ℝ) + 1) * N j / 1024,
    fun j => ⟨?_, hNN j, ?_, ?_, ?_⟩, ?_, fun j z h1 h2 => ?_, ?_⟩
  · have h1 : r 0 ≤ r j := hrm (Nat.zero_le j)
    have h2 := hrN j
    have h3 : r 0 = 1 / 2 := hs0
    simp only
    linarith
  · have h1 := hrN (j + 1)
    rwa [hrs] at h1
  · have h1 := hr1 (j + 1)
    rwa [hrs] at h1
  · positivity
  · exact hrlim.congr hrs
  · have hz : z ∈ closedBall (0 : ℂ) (r (j + 1)) := by
      rw [mem_closedBall_zero_iff, hrs]; exact h2
    have h3 := hlow (j + 1) z hz
    have h4 := (hlink j).2.2.2.2.2 z h1 h2
    have h5 : √(δ₀ / ((j : ℝ) + 1) * N j) / 32 ≤ ‖u z‖ := by
      have : (s (j + 1)).1 z = v (j + 1) z := rfl
      rw [this] at h4
      linarith
    have h6 := pow_le_pow_left₀ (by positivity) h5 2
    rw [div_pow, Real.sq_sqrt (by positivity)] at h6
    norm_num at h6 ⊢
    linarith
  · have h1 : ∀ j : ℕ, δ₀ / ((j : ℝ) + 1) * N j / 1024 * (1 - 1 / (2 * N j) - (1 - 1 / N j)) =
        δ₀ / 2048 * (1 / ((j : ℝ) + 1)) := by
      intro j
      have := hN1 j
      field_simp
      ring
    simp only [h1, ← Finset.mul_sum]
    exact Tendsto.const_mul_atTop (by positivity) Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- **The analytic half of Theorem 1.** For `k ≥ 1` there is a solution `u` of (2.6) on `D₁` without
zeros, with `|X_u| ≤ 1/4`, and there are disjoint annuli `a_j ≤ |z| ≤ b_j`, increasing to the
boundary, on which `|u|² ≥ c_j`, with `Σ c_j (b_j - a_j) = ∞`. -/
theorem exists_profile (k : ℕ) (hk : 1 ≤ k) : ∃ u : ℂ → C2, IsSolutionOpen k u ∧ LongProfile u := by
  obtain ⟨δs, Cs, hδs0, hδs1, hCs, H⟩ := Step.proposition14 k hk
  -- `δ₀ = min {δ_*, (64 C_*)^{-1/2}}`
  set δ₀ := min δs (√(64 * Cs))⁻¹ with hδ₀
  have hsq : 0 < √(64 * Cs) := Real.sqrt_pos.mpr (by positivity)
  have h0 : 0 < δ₀ := lt_min hδs0 (by positivity)
  have hbud : Cs * δ₀ ^ 2 ≤ 1 / 64 := by
    have e2 : δ₀ ^ 2 ≤ (√(64 * Cs))⁻¹ ^ 2 := pow_le_pow_left₀ h0.le (min_le_right _ _) 2
    calc Cs * δ₀ ^ 2 ≤ Cs * (√(64 * Cs))⁻¹ ^ 2 := by gcongr
      _ = 1 / 64 := by rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  obtain ⟨v, u, hsol, hXv, hunif, hbd, hXlim, hlong⟩ := exists_limit (Sol := IsSolution k)
    (fun _ h => h.cont) (sol_u₀ k) hCs h0 (min_le_left _ _) hbud H
  have hcont : ContinuousOn u (ball 0 1) := hunif.continuousOn
    (Eventually.of_forall fun n => (hsol n).cont.mono ball_subset_closedBall).frequently
  have hu : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun j => v j z) atTop (𝓝 (u z)) := fun z hz =>
    hunif.tendsto_at hz
  have hXu := hlong.2.1
  have t_ge : ∀ {w : ℂ → C2} {z : ℂ}, ‖X w z‖ ≤ 1 / 4 → 3 / 4 ≤ t w z := by
    intro w z h
    have h1 : |X w z 2| ≤ ‖X w z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X w z) 2
    have h2 := (abs_le.mp (h1.trans h)).1
    simp only [t]; linarith
  -- convergence of the nonlinearity and the limit equation
  have hQlim : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun j => Q k (v j) z) atTop (𝓝 (Q k u z)) := by
    intro z hz
    have h1 : Tendsto (fun j => t (v j) z) atTop (𝓝 (t u z)) := by
      have h2 : Continuous fun x : R3 => x 2 := by fun_prop
      exact ((h2.tendsto _).comp (hXlim z hz)).const_add 1
    have h3 := h1.inv₀ (by linarith [t_ge (hXu z hz)] : t u z ≠ 0)
    exact ((Complex.continuous_ofReal.tendsto _).comp h3).smul
      (((contDiff_G k).continuous.tendsto _).comp (hu z hz))
  have heq : DbarEq u (Q k u) := by
    refine (dbarOn_one _ _).mp (dbarOn_iff.mpr fun φ hφ hc hs => ?_)
    -- the support lies in some `D̄_ρ`, `ρ < 1`
    obtain ⟨ρ, hρ, hsρ⟩ := exists_lt_subset_ball hc.isCompact.isClosed hs
    have hm : tsupport φ ⊆ closedBall 0 ρ := hsρ.trans ball_subset_closedBall
    obtain ⟨m, M, hM0, hM⟩ := hbd ρ hρ
    have hd := (contDiff_dbar hφ).continuous
    have hdc := hasCompactSupport_dbar hc
    have hds := tsupport_dbar_subset φ
    have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
    have hQc : ∀ j, ContinuousOn (Q k (v j)) (closedBall 0 1) := fun j =>
      continuousOn_Q (hsol j).cont fun z hz => by linarith [t_ge (hXv j z hz)]
    have eqn : ∀ n, -∫ z, dbar φ z • v (m + n) z = ∫ z, φ z • Q k (v (m + n)) z := fun n =>
      dbarOn_iff.mp ((dbarOn_one _ _).mpr (hsol (m + n)).eq) φ hφ hc hs
    have l1 : Tendsto (fun n => ∫ z, dbar φ z • v (m + n) z) atTop (𝓝 (∫ z, dbar φ z • u z)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => ‖dbar φ z‖ * M) (fun n => ?_)
        ((hd.norm.integrable_of_hasCompactSupport hdc.norm).mul_const M) (fun n => ?_) ?_
      · exact (integrable_smul_test hd hdc (hds.trans hs)
          ((hsol (m + n)).cont.mono hsub)).1.aestronglyMeasurable
      · refine Eventually.of_forall fun z => ?_
        rw [norm_smul]
        by_cases hz : z ∈ tsupport φ
        · gcongr; exact hM n z (hm hz)
        · rw [dbar_eq_zero_of_notMem hz]; simp
      · refine Eventually.of_forall fun z => ?_
        by_cases hz : z ∈ tsupport φ
        · have h2 := (tendsto_add_atTop_iff_nat m).mpr (hu z (hs hz))
          simp only [add_comm _ m] at h2
          exact h2.const_smul _
        · simp only [dbar_eq_zero_of_notMem hz, zero_smul]; exact tendsto_const_nhds
    have l2 : Tendsto (fun n => ∫ z, φ z • Q k (v (m + n)) z) atTop (𝓝 (∫ z, φ z • Q k u z)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => ‖φ z‖ * (k / 2 * M ^ 3))
        (fun n => ?_) ((hφ.continuous.norm.integrable_of_hasCompactSupport hc.norm).mul_const _)
        (fun n => ?_) ?_
      · exact (integrable_smul_test hφ.continuous hc hs
          ((hQc (m + n)).mono hsub)).1.aestronglyMeasurable
      · refine Eventually.of_forall fun z => ?_
        rw [norm_smul]
        by_cases hz : z ∈ tsupport φ
        · gcongr
          exact norm_Q_le (hM n z (hm hz))
            (by linarith [t_ge (hXv (m + n) z (hsub (hs hz)))])
        · rw [image_eq_zero_of_notMem_tsupport hz]; simp
      · refine Eventually.of_forall fun z => ?_
        by_cases hz : z ∈ tsupport φ
        · have h2 := (tendsto_add_atTop_iff_nat m).mpr (hQlim z (hs hz))
          simp only [add_comm _ m] at h2
          exact h2.const_smul _
        · simp only [image_eq_zero_of_notMem_tsupport hz, zero_smul]; exact tendsto_const_nhds
    have l3 := l1.neg
    simp only [eqn] at l3
    exact tendsto_nhds_unique l3 l2
  exact ⟨u, ⟨hcont, fun z hz => by linarith [t_ge (hXu z hz)], heq⟩, hlong⟩

end Profile

#print axioms Profile.exists_profile
