/-
The definitions used in the statements of Theorem 1, Corollary 2 and Theorem 15 of "Calabi's Conjectures
for Hypersurfaces" (Section 2 of the paper).

Checked with Lean 4.37.1 and Mathlib v4.37.1. No `sorry`.

  `IsImmersive I Φ`   the derivative of `Φ` is injective at every point
  `IsMinimal I Φ`     the mean curvature (2.1) vanishes: `tr_g II_ν = 0` for every normal vector `ν`
  `IsComplete I Φ`    the Riemannian distance of the induced metric is a complete metric
  `IsCompleteMinimalImmersion I Φ`   `Φ` is `C^∞` and has these three properties

The paper defines `d_g` with piecewise `C¹` curves; Mathlib's distance uses `C¹` curves.
The manifold derivative `mvfderiv` and the Riemannian distance `riemannianEDist` are Mathlib's.
`DefinitionChecks.lean` proves that `IsMinimal` is the classical condition in charts, that round
spheres are not minimal, and that the flat open disk is not complete.

The last theorem, `isComplete_of_compact`, is the elementary direction of the Hopf–Rinow theorem.
-/
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set Metric Filter Topology MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Immersed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ## The definitions -/

/-- `Φ` is an immersion: its derivative is injective at every point. -/
def IsImmersive (Φ : M → F) : Prop :=
  ∀ p : M, Function.Injective (mvfderiv I Φ p)

/-- `Φ` is minimal: its mean curvature vector vanishes, i.e. `tr_g II = 0` for every normal `ν`.

If `c` is a curve in `M` through `p`, then `⟨(Φ ∘ c)''(0), ν⟩ = II_ν(c'(0), c'(0))`, so the trace is
`Σ_i ⟨(Φ ∘ c_i)''(0), ν⟩` for any curves `c_i` through `p`, `n = dim M` in number, whose velocities
`(Φ ∘ c_i)'(0)` are orthonormal. -/
def IsMinimal (Φ : M → F) : Prop :=
  ∀ (p : M) (ν : F), (∀ v : TangentSpace I p, inner ℝ (mvfderiv I Φ p v) ν = 0) →
    ∀ c : Fin (Module.finrank ℝ E) → ℝ → M, (∀ i, c i 0 = p) →
      (∀ i, ContMDiffAt 𝓘(ℝ, ℝ) I 2 (c i) 0) →
      Orthonormal ℝ (fun i => deriv (fun s => Φ (c i s)) 0) →
      ∑ i, inner ℝ (deriv (deriv fun s => Φ (c i s)) 0) ν = 0

/-- The norm on `T_p M` of the metric induced by `Φ`: `|v|_g = |dΦ_p(v)|`. -/
@[reducible] def inducedENorm (Φ : M → F) (p : M) : ENorm (TangentSpace I p) :=
  ⟨fun v => ‖mvfderiv I Φ p v‖ₑ⟩

/-- The distance of the induced metric: the infimum of the lengths of `C¹` paths. This is Mathlib's
`Manifold.riemannianEDist`. -/
def inducedEDist (Φ : M → F) (x y : M) : ℝ≥0∞ :=
  letI : ∀ p : M, ENorm (TangentSpace I p) := inducedENorm I Φ
  riemannianEDist I x y

/-- `Φ` is complete: `M` with the induced distance is a complete metric space, i.e. every Cauchy
sequence converges. -/
def IsComplete (Φ : M → F) : Prop :=
  ∀ x : ℕ → M, (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, inducedEDist I Φ (x m) (x n) < ε) →
    ∃ p, Tendsto (fun n => inducedEDist I Φ (x n) p) atTop (𝓝 0)

/-- `Φ` is a smooth complete minimal immersion. -/
structure IsCompleteMinimalImmersion (Φ : M → F) : Prop where
  smooth : ContMDiff I 𝓘(ℝ, F) ∞ Φ
  immersive : IsImmersive I Φ
  minimal : IsMinimal I Φ
  complete : IsComplete I Φ

/-! ## Basic properties of the induced distance -/

variable {I}

lemma enormSMulClass (Φ : M → F) (p : M) :
    letI := inducedENorm I Φ p
    ENormSMulClass ℝ (TangentSpace I p) := by
  let _ := inducedENorm I Φ p
  refine ⟨fun r v => ?_⟩
  change ‖mvfderiv I Φ p (r • v)‖ₑ = ‖r‖ₑ * ‖mvfderiv I Φ p v‖ₑ
  rw [map_smul, eNorm_smul]

lemma inducedEDist_comm (Φ : M → F) (x y : M) : inducedEDist I Φ x y = inducedEDist I Φ y x := by
  let _ : ∀ p : M, ENorm (TangentSpace I p) := inducedENorm I Φ
  have _ : ∀ p : M, ENormSMulClass ℝ (TangentSpace I p) := enormSMulClass Φ
  exact riemannianEDist_comm

lemma inducedEDist_triangle (Φ : M → F) (x y z : M) :
    inducedEDist I Φ x z ≤ inducedEDist I Φ x y + inducedEDist I Φ y z := by
  let _ : ∀ p : M, ENorm (TangentSpace I p) := inducedENorm I Φ
  have _ : ∀ p : M, ENormSMulClass ℝ (TangentSpace I p) := enormSMulClass Φ
  exact riemannianEDist_triangle

/-- Chain rule along a curve. -/
lemma hasDerivAt_curve {Φ : M → F} {γ : ℝ → M} {s : ℝ}
    (hΦ : MDifferentiableAt I 𝓘(ℝ, F) Φ (γ s)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s) :
    HasDerivAt (fun s => Φ (γ s)) (mvfderiv I Φ (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))) s := by
  let D : ℝ →L[ℝ] F := (mvfderiv I Φ (γ s)).comp (mfderiv 𝓘(ℝ, ℝ) I γ s)
  have h1 : HasFDerivAt (fun s => Φ (γ s)) D s :=
    (hΦ.hasMFDerivAt.comp s hγ.hasMFDerivAt).hasFDerivAt
  exact h1.hasDerivAt

/-- A path of length `< r`, as a curve on `[0, 1]`. -/
lemma exists_path {Φ : M → F} {x y : M} {r : ℝ≥0∞} (h : inducedEDist I Φ x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) ∧
      ∫⁻ s in Icc (0 : ℝ) 1, ‖mvfderiv I Φ (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))‖ₑ < r := by
  let _ : ∀ p : M, ENorm (TangentSpace I p) := inducedENorm I Φ
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt (I := I) h
  exact ⟨γ, h0, h1, hγ, hl⟩

/-- The induced distance is at most the length of any `C¹` path. -/
lemma inducedEDist_le {Φ : M → F} {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1)) :
    inducedEDist I Φ (γ 0) (γ 1) ≤
      ∫⁻ s in Icc (0 : ℝ) 1, ‖mvfderiv I Φ (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))‖ₑ := by
  let _ : ∀ p : M, ENorm (TangentSpace I p) := inducedENorm I Φ
  have _ : ∀ p : M, ENormSMulClass ℝ (TangentSpace I p) := enormSMulClass Φ
  exact riemannianEDist_le_pathELength hγ rfl rfl zero_le_one

/-- The induced distance from `p` tends to `0` at `p`, for the topology of `M`. -/
lemma tendsto_inducedEDist [IsManifold I 1 M] [I.Boundaryless] {Φ : M → F}
    (hΦ : ContMDiff I 𝓘(ℝ, F) 1 Φ) (p : M) :
    Tendsto (fun y => inducedEDist I Φ p y) (𝓝 p) (𝓝 0) := by
  set φ := extChartAt I p with hφ
  have htn : φ.target ∈ 𝓝 (φ p) := extChartAt_target_mem_nhds p
  -- `Φ` in the chart
  set f : E → F := Φ ∘ φ.symm with hf
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I 1 φ.symm φ.target := contMDiffOn_extChartAt_symm p
  have hfC : ContDiffAt ℝ 1 f (φ p) := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f φ.target := hΦ.comp_contMDiffOn hsymm
    exact (contMDiffOn_iff_contDiffOn.mp h1).contDiffAt htn
  obtain ⟨K, t, ht, hLip⟩ := hfC.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem htn ht)
  have key : ∀ y ∈ φ.source, φ y ∈ ball (φ p) ρ →
      inducedEDist I Φ p y ≤ K * edist (φ y) (φ p) := by
    intro y hy hyb
    -- the straight path in the chart
    let ℓ : ℝ → E := fun s => φ p + s • (φ y - φ p)
    have hℓ : ContDiff ℝ 1 ℓ := by fun_prop
    have hℓb : ∀ s ∈ Icc (0 : ℝ) 1, ℓ s ∈ ball (φ p) ρ := by
      intro s hs
      rw [mem_ball, dist_eq_norm] at hyb ⊢
      have e : ℓ s - φ p = s • (φ y - φ p) := by simp [ℓ]
      rw [e, norm_smul, Real.norm_of_nonneg hs.1]
      nlinarith [hs.2, norm_nonneg (φ y - φ p)]
    let γ : ℝ → M := fun s => φ.symm (ℓ s)
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
      hsymm.comp hℓ.contMDiff.contMDiffOn fun s hs => (hball (hℓb s hs)).1
    have h0 : γ 0 = p := by simp [γ, ℓ, hφ]
    have h1 : γ 1 = y := by simp [γ, ℓ, φ.left_inv hy]
    have h2 := inducedEDist_le (Φ := Φ) hγ
    rw [h0, h1] at h2
    refine h2.trans ?_
    have h3 : ∀ s ∈ Ioo (0 : ℝ) 1,
        ‖mvfderiv I Φ (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))‖ₑ ≤ K * edist (φ y) (φ p) := by
      intro s hs
      have hγs : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
        ((hγ s (Ioo_subset_Icc_self hs)).contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt
          one_ne_zero
      have h4 := hasDerivAt_curve (hΦ.mdifferentiable one_ne_zero (γ s)) hγs
      have h5 : LipschitzOnWith (K * ‖φ y - φ p‖₊) (fun s => Φ (γ s)) (Ioo 0 1) := by
        have hℓL : LipschitzWith ‖φ y - φ p‖₊ ℓ := by
          refine LipschitzWith.of_dist_le_mul fun a b => ?_
          have e : ℓ a - ℓ b = (a - b) • (φ y - φ p) := by simp only [ℓ]; module
          rw [dist_eq_norm, e, norm_smul, mul_comm, Real.dist_eq, Real.norm_eq_abs, coe_nnNorm]
        exact hLip.comp hℓL.lipschitzOnWith fun s hs =>
          (hball (hℓb s (Ioo_subset_Icc_self hs))).2
      have h6 := norm_deriv_le_of_lipschitzOn (Ioo_mem_nhds hs.1 hs.2) h5
      rw [h4.deriv] at h6
      have h7 : (K : ℝ≥0∞) * edist (φ y) (φ p) = ((K * ‖φ y - φ p‖₊ : NNReal) : ℝ≥0∞) := by
        rw [eDist_eq_eNorm_sub, eNorm_eq_nnNorm, ENNReal.coe_mul]
      rw [h7, eNorm_eq_nnNorm, ENNReal.coe_le_coe]
      exact_mod_cast h6
    calc ∫⁻ s in Icc (0 : ℝ) 1, ‖mvfderiv I Φ (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))‖ₑ
        = ∫⁻ s in Ioo (0 : ℝ) 1, ‖mvfderiv I Φ (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ))‖ₑ := by
          rw [restrict_Ioo_eq_restrict_Icc]
      _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, K * edist (φ y) (φ p) := setLIntegral_mono' measurableSet_Ioo h3
      _ = K * edist (φ y) (φ p) := by simp
  have hc : ContinuousAt φ p := continuousAt_extChartAt p
  have h1 : Tendsto (fun y => (K : ℝ≥0∞) * edist (φ y) (φ p)) (𝓝 p) (𝓝 0) := by
    have h2 : Tendsto (fun y => edist (φ y) (φ p)) (𝓝 p) (𝓝 0) := by
      have := (hc.tendsto).edist (tendsto_const_nhds (x := φ p))
      rwa [edist_self] at this
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.coe_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) p, hc (ball_mem_nhds _ hρ)] with y h3 h4
  exact key y h3 h4

/-- If balls of finite radius of the induced distance lie in compact sets, then the induced
distance is complete. (This is the elementary direction of the Hopf–Rinow theorem.) -/
theorem isComplete_of_compact [IsManifold I 1 M] [I.Boundaryless]
    [FirstCountableTopology M] {Φ : M → F} (hΦ : ContMDiff I 𝓘(ℝ, F) 1 Φ)
    (h : ∀ (x : M) (R : ℝ≥0∞), R ≠ ⊤ → ∃ K : Set M, IsCompact K ∧
      ∀ y, inducedEDist I Φ x y < R → y ∈ K) : IsComplete I Φ := by
  intro x hx
  obtain ⟨N, hN⟩ := hx 1 one_pos
  obtain ⟨K, hK, hKb⟩ := h (x N) 1 ENNReal.one_ne_top
  obtain ⟨p, -, ψ, hψ, hψp⟩ := hK.tendsto_subseq (x := fun n => x (N + n))
    fun n => hKb _ (hN N le_rfl _ (Nat.le_add_right N n))
  refine ⟨p, ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨N₁, hN₁⟩ := hx (ε / 2) hε2
  have h1 : ∀ᶠ n in atTop, inducedEDist I Φ p (x (N + ψ n)) < ε / 2 :=
    ((tendsto_inducedEDist (I := I) hΦ p).comp hψp).eventually (gt_mem_nhds hε2)
  obtain ⟨n, hn1, hn2⟩ := (h1.and (eventually_ge_atTop N₁)).exists
  have hbig : N₁ ≤ N + ψ n := hn2.trans ((hψ.id_le n).trans (Nat.le_add_left _ _))
  filter_upwards [eventually_ge_atTop N₁] with m hm
  calc inducedEDist I Φ (x m) p
      ≤ inducedEDist I Φ (x m) (x (N + ψ n)) + inducedEDist I Φ (x (N + ψ n)) p :=
        inducedEDist_triangle (I := I) Φ _ _ _
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add (hN₁ m hm _ hbig).le ?_
        rw [inducedEDist_comm]; exact hn1.le
    _ = ε := ENNReal.add_halves ε

end Immersed
