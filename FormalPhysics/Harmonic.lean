import FormalPhysics.Calculus

/-!
# Maximum principles for harmonic functions on `ℝⁿ`

Main results, stated only in Mathlib's vocabulary (`HarmonicAt`, `IsLocalMin`, filters):

* `HarmonicAt.eventuallyEq_of_isLocalMin` (**strong minimum principle**, local form):
  a harmonic function with a local minimum at `x` (strict or not) is constant near `x`.
* `HarmonicAt.eventuallyEq_of_isLocalMax`: the same for maxima.
* `HarmonicAt.not_strictLocalMin` / `HarmonicAt.not_strictLocalMax`: no strict local extrema.

## Method (no integration theory needed)

Mathlib has no mean-value property for harmonic functions on `ℝⁿ`, so this uses E. Hopf's barrier
argument. Suppose `φ ≥ φ x` near `x` but `φ y > φ x` at some nearby `y`. Grow a ball around `y`
until it first touches the level set `{φ = φ x}`, at a point `x₀`. On the annulus between radii
`d/2` and `d`, the tilted function `w = φ - ε (exp (-α ‖· - y‖²) - exp (-α d²))` has `Δ w < 0`.
So `w` has no interior minimum, which forces `w ≥ φ x₀` on the annulus. Hence `w` increases
going inward from `x₀`. But `x₀` is a local minimum of `φ`, so `∇φ(x₀) = 0`, while the barrier
term has a strictly positive inward derivative. Contradiction.
-/

open Filter Topology Metric Set InnerProductSpace
open scoped Laplacian

namespace FormalPhysics

/-! ## The Hopf barrier `s ↦ exp (-α s) - K` -/

theorem hasDerivAt_barrier (α K s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-α * s) - K) (Real.exp (-α * s) * (-α)) s := by
  have := (((hasDerivAt_id' s).const_mul (-α)).exp).sub_const K
  exact this.congr_deriv (by ring)

theorem deriv_barrier (α K : ℝ) :
    deriv (fun s : ℝ => Real.exp (-α * s) - K) = fun s => Real.exp (-α * s) * (-α) :=
  funext fun s => (hasDerivAt_barrier α K s).deriv

theorem deriv_deriv_barrier (α K s : ℝ) :
    deriv (deriv fun s : ℝ => Real.exp (-α * s) - K) s = Real.exp (-α * s) * (-α) * (-α) := by
  rw [deriv_barrier]
  have := (((hasDerivAt_id' s).const_mul (-α)).exp).mul_const (-α)
  exact (this.congr_deriv (by ring)).deriv

theorem contDiff_barrier (α K : ℝ) : ContDiff ℝ 2 fun s : ℝ => Real.exp (-α * s) - K := by
  fun_prop

section Barrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Δ [exp (-α ‖· - c‖²) - K] = 2 α e^{-α‖z-c‖²} (2 α ‖z - c‖² - n)`. -/
theorem laplacian_barrier (α K : ℝ) (c z : E) :
    Δ (fun w : E => Real.exp (-α * ‖w - c‖ ^ 2) - K) z =
      2 * α * Real.exp (-α * ‖z - c‖ ^ 2) * (2 * α * ‖z - c‖ ^ 2 - Module.finrank ℝ E) := by
  have h := laplacian_radial (F := fun s : ℝ => Real.exp (-α * s) - K) (c := c) (z := z)
    (contDiff_barrier α K).contDiffAt
  rw [deriv_deriv_barrier, deriv_barrier] at h
  beta_reduce at h
  rw [h]
  ring

end Barrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Hopf's lemma, in the form needed for the strong principle -/

/-- **Hopf's boundary-point argument.** If `φ` is harmonic on `closedBall y d`, satisfies
`φ ≥ φ x₀` there and `φ > φ x₀` in the open ball, where `x₀` is on the boundary sphere, then
`∇φ(x₀) ≠ 0`. -/
theorem hopf_aux [Nontrivial E] {φ : E → ℝ} {y x₀ : E} {d : ℝ} (hd : 0 < d)
    (hharm : ∀ z ∈ closedBall y d, HarmonicAt φ z)
    (hge : ∀ z ∈ closedBall y d, φ x₀ ≤ φ z)
    (hgt : ∀ z ∈ ball y d, φ x₀ < φ z)
    (hx₀ : dist x₀ y = d) (hcrit : fderiv ℝ φ x₀ = 0) : False := by
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have hd0 : d ≠ 0 := hd.ne'
  have hd2 : 0 < d / 2 := half_pos hd
  have hcontφ : ContinuousOn φ (closedBall y d) := fun z hz =>
    (hharm z hz).1.continuousAt.continuousWithinAt
  -- (a) `φ - φ x₀ ≥ c₀ > 0` on the inner sphere of radius `d / 2`.
  obtain ⟨y₁, hy₁S, hy₁min⟩ := (isCompact_sphere y (d / 2)).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hd2.le)
    (hcontφ.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
  have hy₁ball : y₁ ∈ ball y d := by
    rw [mem_ball, mem_sphere.mp hy₁S]; linarith
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀, c₀ = φ y₁ - φ x₀ := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [hc₀_def]; linarith [hgt y₁ hy₁ball]
  -- (b) The barrier `h` and the parameters `α`, `ε`.
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = 4 * Module.finrank ℝ E / d ^ 2 := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hα_def]; positivity
  have hαd : α * d ^ 2 = 4 * Module.finrank ℝ E := by rw [hα_def]; field_simp
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = c₀ / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; positivity
  obtain ⟨h, hh_def⟩ : ∃ h : E → ℝ,
      h = fun w => Real.exp (-α * ‖w - y‖ ^ 2) - Real.exp (-α * d ^ 2) := ⟨_, rfl⟩
  have hh_smooth : ContDiff ℝ 2 h := by
    rw [hh_def]; exact (contDiff_barrier α _).comp (contDiff_norm_sub_sq y)
  have hh_lt_one : ∀ z, h z < 1 := by
    intro z
    rw [hh_def]
    have h1 : Real.exp (-α * ‖z - y‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z - y‖])
    have h2 := Real.exp_pos (-α * d ^ 2)
    show Real.exp (-α * ‖z - y‖ ^ 2) - Real.exp (-α * d ^ 2) < 1
    linarith
  have hh_outer : ∀ z, dist z y = d → h z = 0 := by
    intro z hz
    rw [hh_def]
    simp [← dist_eq_norm, hz]
  have hΔh : ∀ z, d / 2 < dist z y → 0 < Δ h z := by
    intro z hz
    rw [hh_def, laplacian_barrier]
    have hz' : d / 2 < ‖z - y‖ := by rwa [← dist_eq_norm]
    have hsq : d ^ 2 / 4 < ‖z - y‖ ^ 2 := by nlinarith [mul_lt_mul'' hz' hz' hd2.le hd2.le]
    have hpos : 0 < 2 * α * ‖z - y‖ ^ 2 - Module.finrank ℝ E := by
      nlinarith [mul_lt_mul_of_pos_left hsq hα]
    exact mul_pos (mul_pos (mul_pos two_pos hα) (Real.exp_pos _)) hpos
  -- (c) Weak minimum principle for `w = φ - ε h` on the closed annulus `S`.
  set S : Set E := closedBall y d ∩ {z | d / 2 ≤ dist z y} with hS_def
  have hS_compact : IsCompact S :=
    (isCompact_closedBall y d).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hx₀B : x₀ ∈ closedBall y d := mem_closedBall.mpr hx₀.le
  have hx₀S : x₀ ∈ S := ⟨hx₀B, show d / 2 ≤ dist x₀ y by rw [hx₀]; linarith⟩
  have hcontw : ContinuousOn (φ - ε • h) S :=
    (hcontφ.mono inter_subset_left).sub (hh_smooth.continuous.continuousOn.const_smul ε)
  obtain ⟨p, hpS, hpmin⟩ := hS_compact.exists_isMinOn ⟨x₀, hx₀S⟩ hcontw
  have hp1 : d / 2 ≤ dist p y := hpS.2
  have hp2 : dist p y ≤ d := mem_closedBall.mp hpS.1
  have hwp : φ x₀ ≤ (φ - ε • h) p := by
    show φ x₀ ≤ φ p - ε * h p
    rcases hp2.lt_or_eq with hlt | heq
    · rcases hp1.lt_or_eq with hlt' | heq'
      · -- `p` is in the open annulus: impossible, since `Δ w p < 0`.
        exfalso
        have hopen : IsOpen {z : E | d / 2 < dist z y ∧ dist z y < d} :=
          (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
            (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
        have hnhds : S ∈ 𝓝 p := mem_of_superset (hopen.mem_nhds ⟨hlt', hlt⟩)
          (fun z hz => ⟨mem_closedBall.mpr hz.2.le, show d / 2 ≤ dist z y from hz.1.le⟩)
        have hφp : HarmonicAt φ p := hharm p (mem_closedBall.mpr hp2)
        have hqp : ContDiffAt ℝ 2 (ε • h) p := hh_smooth.contDiffAt.const_smul ε
        have hΔ : Δ (φ - ε • h) p < 0 := by
          rw [ContDiffAt.laplacian_sub hφp.1 hqp, laplacian_smul ε hh_smooth.contDiffAt,
            hφp.2.eq_of_nhds]
          simp only [Pi.zero_apply, smul_eq_mul, zero_sub, neg_lt_zero]
          exact mul_pos hε (hΔh p hlt')
        exact not_isLocalMin_of_laplacian_neg (hφp.1.sub hqp) hΔ (hpmin.isLocalMin hnhds)
      · -- `p` is on the inner sphere, where `φ` is well above `φ x₀`.
        have h1 : φ y₁ ≤ φ p := hy₁min (mem_sphere.mpr heq'.symm)
        nlinarith [mul_lt_mul_of_pos_left (hh_lt_one p) hε]
    · -- `p` is on the outer sphere, where the barrier vanishes.
      rw [hh_outer p heq, mul_zero, sub_zero]
      exact hge p hpS.1
  have hwx₀ : (φ - ε • h) x₀ = φ x₀ := by
    show φ x₀ - ε * h x₀ = φ x₀
    rw [hh_outer x₀ hx₀, mul_zero, sub_zero]
  have hminS : IsMinOn (φ - ε • h) S x₀ :=
    isMinOn_iff.mpr fun z hz => hwx₀ ▸ hwp.trans (isMinOn_iff.mp hpmin z hz)
  -- (d) The inward derivative of `w` at `x₀` is `≥ 0`, but it equals `-ε · (positive)`.
  obtain ⟨u, hu_def⟩ : ∃ u : E, u = (1 / 2 : ℝ) • (y - x₀) := ⟨_, rfl⟩
  have hseg : segment ℝ x₀ (x₀ + u) ⊆ S := by
    rw [segment_eq_image']
    rintro _ ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hpt : x₀ + θ • (x₀ + u - x₀) - y = (1 - θ / 2) • (x₀ - y) := by
      rw [hu_def, add_sub_cancel_left]; module
    have hdist : dist (x₀ + θ • (x₀ + u - x₀)) y = (1 - θ / 2) * d := by
      rw [dist_eq_norm, hpt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        ← dist_eq_norm, hx₀]
    exact ⟨mem_closedBall.mpr (by rw [hdist]; nlinarith),
      show d / 2 ≤ dist _ y by rw [hdist]; nlinarith⟩
  have hφd : DifferentiableAt ℝ φ x₀ := (hharm x₀ hx₀B).1.differentiableAt (by simp)
  have hhd : DifferentiableAt ℝ h x₀ := (hh_smooth.differentiable (by simp)) x₀
  have hwd := hφd.hasFDerivAt.sub (hhd.hasFDerivAt.const_smul ε)
  have hnonneg := hminS.localize.hasFDerivWithinAt_nonneg hwd.hasFDerivWithinAt
    (mem_posTangentConeAt_of_segment_subset hseg)
  have hderiv_h : fderiv ℝ h x₀ u = Real.exp (-α * d ^ 2) * α * d ^ 2 := by
    have h1 := fderiv_radial_apply
      (F := fun s : ℝ => Real.exp (-α * s) - Real.exp (-α * d ^ 2)) (c := y) (z := x₀)
      ((contDiff_barrier α _).differentiable (by simp) _) u
    rw [deriv_barrier] at h1
    beta_reduce at h1
    have hnorm : ‖x₀ - y‖ = d := by rw [← dist_eq_norm, hx₀]
    have hinner : inner ℝ (x₀ - y) u = -(1 / 2) * d ^ 2 := by
      rw [hu_def, inner_smul_right, show y - x₀ = -(x₀ - y) by abel, inner_neg_right,
        real_inner_self_eq_norm_sq, hnorm]
      ring
    rw [hh_def, h1, hinner, hnorm]
    ring
  have hval : (fderiv ℝ φ x₀ - ε • fderiv ℝ h x₀) u =
      -(ε * (Real.exp (-α * d ^ 2) * α * d ^ 2)) := by
    simp [hcrit, hderiv_h]
  rw [hval] at hnonneg
  have : 0 < ε * (Real.exp (-α * d ^ 2) * α * d ^ 2) := by positivity
  linarith

/-! ## The strong minimum principle -/

/-- **Strong minimum principle (local form).** If `φ` is harmonic near `x` and has a local
minimum at `x` (strict or not), then `φ` is constant on a neighbourhood of `x`. -/
theorem HarmonicAt.eventuallyEq_of_isLocalMin [Nontrivial E] {φ : E → ℝ} {x : E}
    (hφ : HarmonicAt φ x) (hmin : IsLocalMin φ x) : φ =ᶠ[𝓝 x] fun _ => φ x := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hφ.eventually.and hmin)
  filter_upwards [Metric.ball_mem_nhds x (half_pos hρ)] with y hy
  by_contra hne
  have hlt : φ x < φ y :=
    lt_of_le_of_ne (hball y (ball_subset_ball (by linarith) hy)).2 (Ne.symm hne)
  have hs : dist y x < ρ / 2 := mem_ball.mp hy
  -- Everything happens inside `closedBall y (dist y x) ⊆ ball x ρ`.
  have hsub : closedBall y (dist y x) ⊆ ball x ρ := by
    intro z hz
    rw [mem_ball]
    rw [mem_closedBall] at hz
    calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      _ < ρ := by linarith
  have hcont : ContinuousOn φ (closedBall y (dist y x)) := fun z hz =>
    (hball z (hsub hz)).1.1.continuousAt.continuousWithinAt
  -- `K` = the part of the level set `{φ = φ x}` in that ball; pick `x₀ ∈ K` closest to `y`.
  have hKc : IsClosed (closedBall y (dist y x) ∩ φ ⁻¹' {φ x}) :=
    hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hK : IsCompact (closedBall y (dist y x) ∩ φ ⁻¹' {φ x}) :=
    (isCompact_closedBall _ _).of_isClosed_subset hKc inter_subset_left
  have hxK : x ∈ closedBall y (dist y x) ∩ φ ⁻¹' {φ x} :=
    ⟨mem_closedBall.mpr (by rw [dist_comm]), rfl⟩
  obtain ⟨x₀, ⟨hx₀B, hx₀φ⟩, hx₀min⟩ :=
    hK.exists_isMinOn ⟨x, hxK⟩ (continuous_const.dist continuous_id).continuousOn
  have hx₀φ' : φ x₀ = φ x := hx₀φ
  have hd_le : dist y x₀ ≤ dist y x := isMinOn_iff.mp hx₀min x hxK
  have hd_pos : 0 < dist y x₀ := by
    rw [dist_pos]
    rintro rfl
    linarith
  have hball_sub : closedBall y (dist y x₀) ⊆ closedBall y (dist y x) :=
    closedBall_subset_closedBall hd_le
  refine hopf_aux (φ := φ) (y := y) (x₀ := x₀) hd_pos
    (fun z hz => (hball z (hsub (hball_sub hz))).1)
    (fun z hz => hx₀φ' ▸ (hball z (hsub (hball_sub hz))).2)
    (fun z hz => ?_) (dist_comm x₀ y) ?_
  · -- inside the touching ball, `φ > φ x₀`
    have hzB : z ∈ closedBall y (dist y x) := hball_sub (ball_subset_closedBall hz)
    have hge : φ x ≤ φ z := (hball z (hsub hzB)).2
    rcases hge.lt_or_eq with hlt' | heq
    · rwa [hx₀φ']
    · exfalso
      have hzK : z ∈ closedBall y (dist y x) ∩ φ ⁻¹' {φ x} := ⟨hzB, heq.symm⟩
      have : dist y x₀ ≤ dist y z := isMinOn_iff.mp hx₀min z hzK
      rw [mem_ball, dist_comm] at hz
      linarith
  · -- `x₀` is a local minimum of `φ`, so it is a critical point
    have hx₀ball : x₀ ∈ ball x ρ := hsub hx₀B
    have hmin₀ : IsLocalMin φ x₀ :=
      (isMinOn_iff.mpr fun z hz => hx₀φ' ▸ (hball z hz).2).isLocalMin
        (isOpen_ball.mem_nhds hx₀ball)
    exact hmin₀.fderiv_eq_zero

/-- **Strong maximum principle (local form).** -/
theorem HarmonicAt.eventuallyEq_of_isLocalMax [Nontrivial E] {φ : E → ℝ} {x : E}
    (hφ : HarmonicAt φ x) (hmax : IsLocalMax φ x) : φ =ᶠ[𝓝 x] fun _ => φ x := by
  have h := HarmonicAt.eventuallyEq_of_isLocalMin (HarmonicAt.neg hφ) hmax.neg
  filter_upwards [h] with y hy
  simpa using hy

/-- **No strict local minimum.** -/
theorem HarmonicAt.not_strictLocalMin [Nontrivial E] {φ : E → ℝ} {x : E}
    (hφ : HarmonicAt φ x) : ¬ ∀ᶠ y in 𝓝[≠] x, φ x < φ y := by
  intro hstrict
  have hmin : IsLocalMin φ x := by
    show ∀ᶠ y in 𝓝 x, φ x ≤ φ y
    filter_upwards [eventually_nhdsWithin_iff.mp hstrict] with y hy
    by_cases h : y = x
    · rw [h]
    · exact (hy h).le
  have hconst := HarmonicAt.eventuallyEq_of_isLocalMin hφ hmin
  have : NeBot (𝓝[≠] x) := Module.punctured_nhds_neBot ℝ E x
  obtain ⟨y, hy1, hy2⟩ := (hstrict.and (nhdsWithin_le_nhds hconst)).exists
  simp only at hy2
  linarith

/-- **No strict local maximum.** -/
theorem HarmonicAt.not_strictLocalMax [Nontrivial E] {φ : E → ℝ} {x : E}
    (hφ : HarmonicAt φ x) : ¬ ∀ᶠ y in 𝓝[≠] x, φ y < φ x := by
  intro hstrict
  refine HarmonicAt.not_strictLocalMin (HarmonicAt.neg hφ) ?_
  filter_upwards [hstrict] with y hy
  simpa using hy

end FormalPhysics
