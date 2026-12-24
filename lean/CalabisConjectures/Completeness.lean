/-
Completeness of the hypersurfaces in Theorem 1 and Corollary 2 of "Calabi's Conjectures for Hypersurfaces"
(the second half of Section 5).

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`; the last lines print the axioms used.

  `crossing`            a curve that crosses an annulus is at least as long as the annulus is wide
  `length_ge`           crossing the first `M` annuli costs length at least `κ Σ_{j < M} c_j (b_j - a_j)`
  `isComplete_rotMap`   `Φ = ½ Φ_u` is complete, on `B × N` as in `Proposition9.lean`
  `isBase_disk`, `disk_compact`     the disk `D₁` as a base
  `isFibre_line`, `line_compact`    the line `ℝ`, the universal cover of the circle, as a fibre

The proof follows the paper: by the length estimate, a Cauchy sequence stays in a compact set, so a
subsequence converges, and then the whole sequence converges (`Immersed.isComplete_of_compact`). These
details differ:
- Curves are `C¹`, as in Mathlib's Riemannian distance, instead of piecewise `C¹`.
- The length estimate starts at an arbitrary point instead of `(0, ω₀)`, so annuli that do not surround the
  starting point are dropped.
- The length is summed over the sets of times that the curve spends in the open annuli, which contain the
  intervals `(τ_j⁻, τ_j⁺)` of the paper.
- The induced distance is compared with the topology in a chart (`Immersed.tendsto_inducedEDist`), not along
  a segment followed by a great circle.
-/
import Proposition9

noncomputable section

namespace Rotation

section

open MeasureTheory Set Metric Filter Topology Complex TwoScale Spinor Regularity ProfileSurface
open Immersed
open scoped Real ComplexConjugate ContDiff Manifold ENNReal

variable {m : ℕ}

/-! ## Lengths of plane curves -/

/-- The fundamental theorem of calculus as a length estimate. -/
lemma enorm_sub_le_length {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    {f f' : ℝ → T} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hc : ContDiffOn ℝ 1 f (Icc a b)) :
    ‖f b - f a‖ₑ ≤ ∫⁻ s in Ioo a b, ‖f' s‖ₑ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have h1 : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have h2 : ∀ s ∈ Ioo a b, derivWithin f (Icc a b) s = f' s := fun s hs => by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), (hd s hs).deriv]
  have h3 : ∫ s in a..b, derivWithin f (Icc a b) s = f b - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hf (fun s hs => ?_) ?_
    · rw [h2 s hs]; exact (hd s hs).hasDerivWithinAt
    · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  rw [← h3, intervalIntegral.integral_of_le hab]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact setLIntegral_congr_fun measurableSet_Ioo fun s hs => by rw [h2 s hs]

/-- A curve that goes from `|z| ≤ a` to `|z| ≥ b` contains a crossing of the annulus, of length at
least `b - a`. -/
lemma crossing {ζ ζ' : ℝ → ℂ} {a b : ℝ} (hc : ContDiffOn ℝ 1 ζ (Icc 0 1))
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ζ (ζ' s) s) (h0 : ‖ζ 0‖ ≤ a) (h1 : b ≤ ‖ζ 1‖) :
    ENNReal.ofReal (b - a) ≤ ∫⁻ s in {s | s ∈ Ioo (0 : ℝ) 1 ∧ a < ‖ζ s‖ ∧ ‖ζ s‖ < b}, ‖ζ' s‖ₑ := by
  have hn : ContinuousOn (fun s => ‖ζ s‖) (Icc 0 1) := hc.continuousOn.norm
  -- the first time `|ζ| ≥ b`
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ {s | b ≤ ‖ζ s‖}) := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact hn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨τ, ⟨hτ, hτb⟩, hτmin⟩ := hK.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  -- the last time before it with `|ζ| ≤ a`
  have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 1 := Icc_subset_Icc_right hτ.2
  have hK2 : IsCompact (Icc (0 : ℝ) τ ∩ {s | ‖ζ s‖ ≤ a}) := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    exact (hn.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨σ, ⟨hσ, hσa⟩, hσmax⟩ := hK2.exists_isGreatest ⟨0, ⟨le_rfl, hτ.1⟩, h0⟩
  have hsub2 : Icc σ τ ⊆ Icc 0 1 := Icc_subset_Icc hσ.1 hτ.2
  have hin : ∀ s ∈ Ioo σ τ, s ∈ Ioo (0 : ℝ) 1 ∧ a < ‖ζ s‖ ∧ ‖ζ s‖ < b := by
    intro s hs
    refine ⟨⟨hσ.1.trans_lt hs.1, hs.2.trans_le hτ.2⟩, ?_, ?_⟩
    · by_contra hle
      exact absurd (hσmax ⟨⟨hσ.1.trans hs.1.le, hs.2.le⟩, not_lt.mp hle⟩) (not_le.mpr hs.1)
    · by_contra hle
      exact absurd (hτmin ⟨⟨hσ.1.trans hs.1.le, hs.2.le.trans hτ.2⟩, not_lt.mp hle⟩)
        (not_le.mpr hs.2)
  have h2 := enorm_sub_le_length (f := ζ) (f' := ζ') hσ.2 (hc.continuousOn.mono hsub2)
    (fun s hs => hd s (hin s hs).1) (hc.mono hsub2)
  calc ENNReal.ofReal (b - a) ≤ ‖ζ τ - ζ σ‖ₑ := by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := norm_sub_norm_le (ζ τ) (ζ σ)
        have h4 : b ≤ ‖ζ τ‖ := hτb
        have h5 : ‖ζ σ‖ ≤ a := hσa
        linarith
    _ ≤ ∫⁻ s in Ioo σ τ, ‖ζ' s‖ₑ := h2
    _ ≤ _ := lintegral_mono_set fun s hs => hin s hs

/-- **The completeness estimate**: crossing the first `M` annuli costs length at least
`κ Σ_{j < M} c_j (b_j - a_j)`, for the metric `κ |u|² |dz|`. -/
lemma length_ge {κ : ℝ} (hκ : 0 ≤ κ) {u : ℂ → C2} {a b c : ℕ → ℝ} (hab : ∀ j, a j < b j) (hba : ∀ j, b j < a (j + 1))
    (hc0 : ∀ j, 0 ≤ c j) (hcu : ∀ j, ∀ z : ℂ, a j ≤ ‖z‖ → ‖z‖ ≤ b j → c j ≤ ‖u z‖ ^ 2)
    {ζ ζ' : ℝ → ℂ} (hc : ContDiffOn ℝ 1 ζ (Icc 0 1))
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt ζ (ζ' s) s) (h0 : ‖ζ 0‖ ≤ a 0) {M : ℕ}
    (h1 : ∀ j < M, b j ≤ ‖ζ 1‖) {f : ℝ → ℝ≥0∞}
    (hf : ∀ s ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (κ * ‖u (ζ s)‖ ^ 2 * ‖ζ' s‖) ≤ f s) :
    ENNReal.ofReal (κ * ∑ j ∈ Finset.range M, c j * (b j - a j)) ≤
      ∫⁻ s in Icc (0 : ℝ) 1, f s := by
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun j => (hab j).trans (hba j)
  let S : ℕ → Set ℝ := fun j => {s | s ∈ Ioo (0 : ℝ) 1 ∧ a j < ‖ζ s‖ ∧ ‖ζ s‖ < b j}
  have hcont : ContinuousOn (fun s => ‖ζ s‖) (Ioo 0 1) :=
    hc.continuousOn.norm.mono Ioo_subset_Icc_self
  have hSm : ∀ j, MeasurableSet (S j) := by
    intro j
    have : S j = Ioo (0 : ℝ) 1 ∩ (fun s => ‖ζ s‖) ⁻¹' Ioo (a j) (b j) := rfl
    rw [this]
    exact (hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo).measurableSet
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    have key : ∀ i j, i < j → Disjoint (S i) (S j) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun s hi hj => ?_
      have h2 : a (i + 1) ≤ a j := ha.monotone hij
      linarith [hi.2.2, hj.2.1, hba i]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hterm : ∀ j < M, ENNReal.ofReal (κ * (c j * (b j - a j))) ≤ ∫⁻ s in S j, f s := by
    intro j hj
    have h2 : ‖ζ 0‖ ≤ a j := h0.trans (ha.monotone (Nat.zero_le j))
    have h3 := crossing hc hd h2 (h1 j hj)
    calc ENNReal.ofReal (κ * (c j * (b j - a j)))
        = ENNReal.ofReal (κ * c j) * ENNReal.ofReal (b j - a j) := by
          rw [← ENNReal.ofReal_mul (by have := hc0 j; positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (κ * c j) * ∫⁻ s in S j, ‖ζ' s‖ₑ := by gcongr
      _ = ∫⁻ s in S j, ENNReal.ofReal (κ * c j) * ‖ζ' s‖ₑ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ s in S j, f s := by
          refine setLIntegral_mono' (hSm j) fun s hs => le_trans ?_ (hf s hs.1)
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (by have := hc0 j; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := hcu j (ζ s) hs.2.1.le hs.2.2.le
          gcongr
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => by
    have := hc0 j
    have := (sub_pos.mpr (hab j)).le
    positivity]
  calc ∑ j ∈ Finset.range M, ENNReal.ofReal (κ * (c j * (b j - a j)))
      ≤ ∑ j ∈ Finset.range M, ∫⁻ s in S j, f s :=
        Finset.sum_le_sum fun j hj => hterm j (Finset.mem_range.mp hj)
    _ = ∫⁻ s in ⋃ j ∈ Finset.range M, S j, f s :=
        (lintegral_biUnion_finset (fun i _ j _ hij => hSd hij) (fun j _ => hSm j) f).symm
    _ ≤ _ := lintegral_mono_set (iUnion₂_subset fun j _ s hs => Ioo_subset_Icc_self hs.1)

/-! ## Completeness of `Φ` -/

variable {k : ℕ} {u : ℂ → C2}
variable {EB HB B EN HN N : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  {pr : B → ℂ} {j : N → EuclideanSpace ℝ (Fin m)}

lemma dmap_fst (hpr : IsBase IB pr) (x : B × N) (v : EB × EN) :
    dmap (IB.prod IN) (fun x : B × N => pr x.1) x v = dmap IB pr x.1 v.1 := by
  have h1 : HasMFDerivAt (IB.prod IN) 𝓘(ℝ, ℂ) (fun x : B × N => pr x.1) x
      ((mvfderiv IB pr x.1).comp (ContinuousLinearMap.fst ℝ EB EN)) :=
    HasMFDerivAt.comp x (f := Prod.fst)
      (hpr.smooth.mdifferentiable (by simp) x.1).hasMFDerivAt (hasMFDerivAt_fst x)
  have e1 : dmap (IB.prod IN) (fun x : B × N => pr x.1) x =
      (dmap IB pr x.1).comp (ContinuousLinearMap.fst ℝ EB EN) := h1.mfderiv
  rw [e1]; rfl

lemma dmap_snd (hj : IsFibre IN j) (x : B × N) (v : EB × EN) :
    dmap (IB.prod IN) (fun x : B × N => j x.2) x v = dmap IN j x.2 v.2 := by
  have h2 : HasMFDerivAt (IB.prod IN) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (fun x : B × N => j x.2) x
      ((mvfderiv IN j x.2).comp (ContinuousLinearMap.snd ℝ EB EN)) :=
    HasMFDerivAt.comp x (f := Prod.snd)
      (hj.smooth.mdifferentiable (by simp) x.2).hasMFDerivAt (hasMFDerivAt_snd x)
  have e1 : dmap (IB.prod IN) (fun x : B × N => j x.2) x =
      (dmap IN j x.2).comp (ContinuousLinearMap.snd ℝ EB EN) := h2.mfderiv
  rw [e1]; rfl

/-- What is needed about the annuli: they are ordered, they exhaust the disk, and the weighted
widths have infinite sum. -/
structure IsLong (u : ℂ → C2) (a b c : ℕ → ℝ) : Prop where
  ab : ∀ j, a j < b j
  ba : ∀ j, b j < a (j + 1)
  b1 : ∀ j, b j < 1
  c0 : ∀ j, 0 ≤ c j
  blim : Tendsto b atTop (𝓝 1)
  low : ∀ j, ∀ z : ℂ, a j ≤ ‖z‖ → ‖z‖ ≤ b j → c j ≤ ‖u z‖ ^ 2
  div : Tendsto (fun m => ∑ j ∈ Finset.range m, c j * (b j - a j)) atTop atTop

lemma IsLong.shift {a b c : ℕ → ℝ} (h : IsLong u a b c) (n : ℕ) :
    IsLong u (fun j => a (j + n)) (fun j => b (j + n)) (fun j => c (j + n)) where
  ab j := h.ab _
  ba j := by have := h.ba (j + n); rwa [add_right_comm] at this
  b1 j := h.b1 _
  c0 j := h.c0 _
  blim := (tendsto_add_atTop_iff_nat n).mpr h.blim
  low j := h.low _
  div := by
    have h1 := (tendsto_add_atTop_iff_nat n).mpr h.div
    have h2 : ∀ m, ∑ j ∈ Finset.range m, c (j + n) * (b (j + n) - a (j + n)) =
        ∑ j ∈ Finset.range (m + n), c j * (b j - a j) +
          -∑ j ∈ Finset.range n, c j * (b j - a j) := by
      intro m
      rw [add_comm m n, Finset.sum_range_add]
      simp only [add_comm n]
      ring
    simp only [h2]
    exact tendsto_atTop_add_const_right _ _ h1

/-- **Completeness.** The fibre `N` enters through `hNc`: curves in `N` of bounded length, starting
at a given point, stay in a compact set. -/
theorem isComplete_rotMap [IsManifold IB 1 B] [IsManifold IN 1 N] [IB.Boundaryless]
    [IN.Boundaryless] [FirstCountableTopology B] [FirstCountableTopology N]
    (hu : IsSolutionOpen k u) (ht : ∀ z ∈ ball (0 : ℂ) 1, 3 / 4 ≤ t u z) {a b c : ℕ → ℝ}
    (hl : IsLong u a b c) (hpr : IsBase IB pr) (hj : IsFibre IN j)
    (hBc : ∀ ρ < 1, ∃ K : Set B, IsCompact K ∧ ∀ x, ‖pr x‖ ≤ ρ → x ∈ K)
    (hNc : ∀ (p : N) (R : ℝ≥0∞), R ≠ ⊤ → ∃ K : Set N, IsCompact K ∧ ∀ σ : ℝ → N,
      ContMDiffOn 𝓘(ℝ, ℝ) IN 1 σ (Icc 0 1) → σ 0 = p →
        ∫⁻ s in Ioo (0 : ℝ) 1, ‖deriv (fun s => j (σ s)) s‖ₑ ≤ R → σ 1 ∈ K) :
    IsComplete (IB.prod IN) (rotMap u pr j) := by
  have hΦ : ContMDiff (IB.prod IN) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 2))) 1 (rotMap u pr j) :=
    (contMDiff_rotMap hu hpr hj).of_le (by norm_cast)
  refine isComplete_of_compact hΦ fun x R hR => ?_
  -- shift the annuli so that `x` lies inside the first one
  obtain ⟨n, hn⟩ : ∃ n, ‖pr x.1‖ ≤ a n := by
    have h1 := mem_ball_zero_iff.mp (hpr.mem x.1)
    obtain ⟨n, hn⟩ := (hl.blim.eventually (lt_mem_nhds h1)).exists
    exact ⟨n + 1, (hn.trans (hl.ba n)).le⟩
  have hs := hl.shift n
  obtain ⟨M, hM⟩ := (hs.div.eventually (eventually_ge_atTop (2 * R.toReal))).exists
  have hbm : StrictMono fun j => b (j + n) :=
    strictMono_nat_of_lt_succ fun j => (hs.ba j).trans (hs.ab (j + 1))
  obtain ⟨KB, hKB, hKB'⟩ := hBc (b (M + n)) (hl.b1 _)
  obtain ⟨KN, hKN, hKN'⟩ := hNc x.2 (ENNReal.ofReal (8 / 3) * R)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR)
  refine ⟨KB ×ˢ KN, hKB.prod hKN, fun y hy => ?_⟩
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_path hy
  -- the velocity and the two components
  let v : ℝ → EB × EN := fun s => (mfderiv 𝓘(ℝ, ℝ) (IB.prod IN) γ s (1 : ℝ) :
    TangentSpace (IB.prod IN) (γ s))
  have hγd : ∀ s ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) (IB.prod IN) γ s := fun s hs =>
    ((hγ s (Ioo_subset_Icc_self hs)).contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt
      one_ne_zero
  have hpair := contMDiff_pair (N := N) hpr hj
  have hp1 : ContMDiff (IB.prod IN) 𝓘(ℝ, ℂ) ∞ fun x : B × N => pr x.1 :=
    hpr.smooth.comp contMDiff_fst
  have hp2 : ContMDiff (IB.prod IN) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ fun x : B × N => j x.2 :=
    hj.smooth.comp contMDiff_snd
  have hζd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => pr (γ s).1) (dmap IB pr (γ s).1 (v s).1) s := by
    intro s hs
    obtain ⟨_, rfl, h⟩ := hasDerivAt_dmap (hp1.mdifferentiable (by simp) (γ s)) (hγd s hs)
    have e := dmap_fst (IN := IN) (N := N) hpr (γ s) (v s)
    rw [← e]
    exact h
  have hwd : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => j (γ s).2) (dmap IN j (γ s).2 (v s).2) s := by
    intro s hs
    obtain ⟨_, rfl, h⟩ := hasDerivAt_dmap (hp2.mdifferentiable (by simp) (γ s)) (hγd s hs)
    have e := dmap_snd (IB := IB) (B := B) hj (γ s) (v s)
    rw [← e]
    exact h
  have hζc : ContDiffOn ℝ 1 (fun s => pr (γ s).1) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp ((hp1.of_le (by norm_cast)).comp_contMDiffOn hγ)
  let f : ℝ → ℝ≥0∞ := fun s => ‖dmap (IB.prod IN) (rotMap u pr j) (γ s) (v s)‖ₑ
  have hlen' : ∫⁻ s in Icc (0 : ℝ) 1, f s < R := hlen
  have hmet := fun s => induced_metric hu hpr hj (γ s) (v s)
  constructor
  · -- the base component
    refine hKB' _ ?_
    by_contra hgt
    have hgt' : b (M + n) < ‖pr (γ 1).1‖ := by rw [h1]; exact not_le.mp hgt
    have key := length_ge (κ := 1 / 2) (by norm_num) hs.ab hs.ba hs.c0 hs.low hζc hζd (by rw [h0]; simpa using hn) (M := M)
      (fun i hi => (hbm hi).le.trans hgt'.le) (f := f) (fun s _ => by
        simp only [f]
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
        rw [hmet s]
        have := mul_nonneg (sq_nonneg (t u (pr (γ s).1))) (sq_nonneg ‖dmap IN j (γ s).2 (v s).2‖)
        nlinarith)
    have h2 : R ≤ ENNReal.ofReal (1 / 2 * ∑ j ∈ Finset.range M,
        c (j + n) * (b (j + n) - a (j + n))) := by
      rw [← ENNReal.ofReal_toReal hR]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact absurd ((h2.trans key).trans_lt hlen') (lt_irrefl _)
  · -- the fibre component
    have h3 := hKN' (fun s => (γ s).2) (contMDiff_snd.comp_contMDiffOn hγ)
      (by simp only [h0]) ?_
    · simpa only [h1] using h3
    · calc ∫⁻ s in Ioo (0 : ℝ) 1, ‖deriv (fun s => j (γ s).2) s‖ₑ
          ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (8 / 3) * f s := by
            refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
            rw [(hwd s hs).deriv]
            simp only [f]
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
            rw [mul_pow, hmet s]
            have h4 := ht _ (hpr.mem (γ s).1)
            have h5 : (9 / 16 : ℝ) ≤ t u (pr (γ s).1) ^ 2 := by nlinarith
            have h6 := sq_nonneg ‖dmap IN j (γ s).2 (v s).2‖
            have h7 : 0 ≤ ‖u (pr (γ s).1)‖ ^ 4 * ‖dmap IB pr (γ s).1 (v s).1‖ ^ 2 := by positivity
            nlinarith [mul_le_mul_of_nonneg_right h5 h6]
        _ = ENNReal.ofReal (8 / 3) * ∫⁻ s in Ioo (0 : ℝ) 1, f s :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (8 / 3) * R := by
            gcongr
            exact (lintegral_mono_set Ioo_subset_Icc_self).trans hlen'.le

end

section

open MeasureTheory Set Metric Filter Topology Complex Regularity
open Immersed TopologicalSpace
open scoped Real ComplexConjugate ContDiff Manifold ENNReal

/-! ## The open unit disk as a base -/

/-- The open unit disk `D₁ ⊂ ℂ`, as an open submanifold of `ℂ = ℝ²`. -/
abbrev Disk : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩

lemma contMDiff_diskVal : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : Disk → ℂ) :=
  contMDiff_opensVal Disk

lemma isBase_disk : IsBase 𝓘(ℝ, ℂ) (Subtype.val : Disk → ℂ) := isBase_opens (O := Disk) subset_rfl

lemma disk_compact : ∀ ρ < 1, ∃ K : Set Disk, IsCompact K ∧ ∀ x : Disk, ‖(x : ℂ)‖ ≤ ρ → x ∈ K := by
  intro ρ hρ
  refine ⟨Subtype.val ⁻¹' closedBall (0 : ℂ) ρ, ?_, fun x hx => by simpa using hx⟩
  rw [Subtype.isCompact_iff]
  have : (Subtype.val '' ((Subtype.val : Disk → ℂ) ⁻¹' closedBall (0 : ℂ) ρ)) = closedBall 0 ρ := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hz; exact ⟨⟨z, closedBall_subset_ball hρ hz⟩, hz, rfl⟩
  rw [this]
  exact isCompact_closedBall _ _

/-! ## The line as a fibre (the universal cover of the circle) -/

/-- `θ ↦ (cos θ, sin θ)`. -/
def circ (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

lemma contDiff_circ : ContDiff ℝ ∞ circ := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  fin_cases i
  · simpa [circ] using Real.contDiff_cos
  · simpa [circ] using Real.contDiff_sin

lemma hasDerivAt_circ (θ : ℝ) : HasDerivAt circ !₂[-Real.sin θ, Real.cos θ] θ := by
  have h : HasDerivAt (fun θ : ℝ => (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ))
      ![-Real.sin θ, Real.cos θ] θ := by
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · simpa using Real.hasDerivAt_cos θ
    · simpa using Real.hasDerivAt_sin θ
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ h

lemma norm_circ (θ : ℝ) : ‖circ θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [circ]

lemma dmap_circ (θ v : ℝ) :
    dmap 𝓘(ℝ, ℝ) circ θ v = v • (!₂[-Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 2)) := by
  have h : dmap 𝓘(ℝ, ℝ) circ θ = fderiv ℝ circ θ := mfderiv_eq_fderiv
  rw [h, (hasDerivAt_circ θ).hasFDerivAt.fderiv]
  simp

lemma norm_dmap_circ (θ v : ℝ) : ‖dmap 𝓘(ℝ, ℝ) circ θ v‖ = |v| := by
  rw [dmap_circ, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

lemma isFibre_line : IsFibre 𝓘(ℝ, ℝ) circ where
  smooth := contDiff_circ.contMDiff
  norm := norm_circ
  inj θ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have := norm_dmap_circ θ v
    rw [hv, norm_zero] at this
    exact abs_eq_zero.mp this.symm
  perp θ v := by
    rw [dmap_circ, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [circ]
    right; ring
  surj θ q hq := by
    refine ⟨q 1 * Real.cos θ - q 0 * Real.sin θ, ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hq
    simp [circ] at hq
    rw [dmap_circ]
    have h1 := Real.sin_sq_add_cos_sq θ
    ext i
    fin_cases i
    · simp
      linear_combination q 0 * h1 - Real.cos θ * hq
    · simp
      linear_combination q 1 * h1 - Real.sin θ * hq

lemma line_compact (p : ℝ) (R : ℝ≥0∞) (hR : R ≠ ⊤) : ∃ K : Set ℝ, IsCompact K ∧ ∀ σ : ℝ → ℝ,
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 σ (Icc 0 1) → σ 0 = p →
      ∫⁻ s in Ioo (0 : ℝ) 1, ‖deriv (fun s => circ (σ s)) s‖ₑ ≤ R → σ 1 ∈ K := by
  refine ⟨closedBall p R.toReal, isCompact_closedBall _ _, fun σ hσ h0 hl => ?_⟩
  have hσ' : ContDiffOn ℝ 1 σ (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hσ
  have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt σ (deriv σ s) s := fun s hs =>
    ((hσ'.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
  have h1 := enorm_sub_le_length zero_le_one hσ'.continuousOn hd hσ'
  have h2 : ∫⁻ s in Ioo (0 : ℝ) 1, ‖deriv σ s‖ₑ =
      ∫⁻ s in Ioo (0 : ℝ) 1, ‖deriv (fun s => circ (σ s)) s‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have h3 := (hasDerivAt_circ (σ s)).scomp s (hd s hs)
    have h4 : deriv (fun s => circ (σ s)) s =
        deriv σ s • (!₂[-Real.sin (σ s), Real.cos (σ s)] : EuclideanSpace ℝ (Fin 2)) := h3.deriv
    rw [h4, ← dmap_circ, ← ofReal_norm, ← ofReal_norm, norm_dmap_circ, Real.norm_eq_abs]
  rw [h2] at h1
  have h3 := ENNReal.toReal_mono hR (h1.trans hl)
  rw [toReal_eNorm, h0] at h3
  rw [mem_closedBall, dist_eq_norm]
  exact h3

end

end Rotation

#print axioms Rotation.isComplete_rotMap
