import FormalPhysics.Earnshaw

/-!
# Point charges: a nonzero Coulomb field never vanishes on an open set

`earnshaw_point_charges_isLocalMin` shows that a (non-strict) minimum of a test charge's
potential energy forces the Coulomb potential to be constant near that point. This file shows
that can only happen for a configuration that is trivial everywhere.

* `netCharge_eq_zero_of_eventuallyEq_const`: if the Coulomb potential is constant on any open set
  away from the charges, then the **net charge at every location is zero**.
* `coulombPotential_eq_sum_netCharge`: the potential depends only on the net charges, so a
  configuration with all net charges zero has potential `0` everywhere.
* `earnshaw_point_charges_no_extremum`, `earnshaw_R3_no_extremum`: for any configuration with
  some nonzero net charge, the potential energy of a test charge `Q ≠ 0` has **no local minimum
  and no local maximum at all**, strict or not, anywhere away from the charges.

## Method

1. The Coulomb potential is real-analytic away from the charges. Mathlib has no real-analyticity
   for `log`, `sqrt` or `rpow`, so real `log` is obtained as the real part of the complex
   logarithm, and `‖v - c‖⁻¹ = exp (-½ log ‖v - c‖²)`.
2. Space minus finitely many points is connected (dimension `≥ 2`), so by the identity theorem
   a potential that is locally constant somewhere is constant on all of it.
3. Near a location `c`, `V(w) ‖w - c‖ → (net charge at c)`. For a constant `V` this product
   tends to `0`, so the net charge at `c` is `0`.
-/

open Filter Topology Metric Set InnerProductSpace
open Classical

namespace FormalPhysics

/-! ## Real-analyticity -/

/-- Real `log` is analytic on `(0, ∞)`: it is the real part of the complex logarithm. -/
theorem analyticAt_real_log {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ Real.log t := by
  have h1 : AnalyticAt ℝ Complex.log (t : ℂ) :=
    (analyticAt_clog (Complex.ofReal_mem_slitPlane.mpr ht)).restrictScalars
  have h2 : AnalyticAt ℝ (Complex.reCLM ∘ Complex.log ∘ Complex.ofRealCLM) t :=
    (Complex.reCLM.analyticAt _).comp (h1.comp_of_eq (Complex.ofRealCLM.analyticAt t) rfl)
  have h3 : (Complex.reCLM ∘ Complex.log ∘ Complex.ofRealCLM) = Real.log :=
    funext fun x => by simp [Complex.log_ofReal_re]
  rwa [h3] at h2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem analyticAt_norm_sub_sq (c w : E) : AnalyticAt ℝ (fun v : E => ‖v - c‖ ^ 2) w := by
  have hb := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticAt_bilinear (w - c, w - c)
  have hl : AnalyticAt ℝ (fun v : E => (v - c, v - c)) w :=
    (analyticAt_id.sub analyticAt_const).prod (analyticAt_id.sub analyticAt_const)
  have h := hb.comp_of_eq hl rfl
  have heq : ((fun x : E × E => innerSL ℝ x.1 x.2) ∘ fun v : E => (v - c, v - c)) =
      fun v : E => ‖v - c‖ ^ 2 := funext fun v => by simp
  rwa [heq] at h

/-- `v ↦ 1 / ‖v - c‖` is real-analytic away from `c`. -/
theorem analyticAt_inv_norm_sub {c w : E} (hw : w ≠ c) :
    AnalyticAt ℝ (fun v : E => ‖v - c‖⁻¹) w := by
  have hpos : 0 < ‖w - c‖ ^ 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    positivity
  have h1 : AnalyticAt ℝ (Real.log ∘ fun v : E => ‖v - c‖ ^ 2) w :=
    (analyticAt_real_log hpos).comp_of_eq (analyticAt_norm_sub_sq c w) rfl
  have h2 : AnalyticAt ℝ (fun v : E => Real.exp (-(1 / 2 : ℝ) * Real.log (‖v - c‖ ^ 2))) w :=
    (analyticAt_const.mul h1).rexp'
  refine h2.congr ?_
  filter_upwards [eventually_ne_nhds hw] with v hv
  have hn : 0 < ‖v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  rw [Real.log_pow, Nat.cast_ofNat,
    show -(1 / 2 : ℝ) * (2 * Real.log ‖v - c‖) = -Real.log ‖v - c‖ by ring,
    Real.exp_neg, Real.exp_log hn]

variable {ι : Type*}

/-- The Coulomb potential is real-analytic away from the charges. -/
theorem analyticAt_coulombPotential (s : Finset ι) (q : ι → ℝ) (p : ι → E) {w : E}
    (hw : ∀ j ∈ s, w ≠ p j) : AnalyticAt ℝ (coulombPotential s q p) w := by
  have h : coulombPotential s q p = ∑ j ∈ s, fun v : E => q j * ‖v - p j‖⁻¹ := by
    funext v
    simp [coulombPotential, Finset.sum_apply]
  rw [h]
  exact Finset.analyticAt_sum s fun j hj => analyticAt_const.mul (analyticAt_inv_norm_sub (hw j hj))

/-! ## Net charge -/

/-- The net charge located at the point `c`. -/
noncomputable def netCharge (s : Finset ι) (q : ι → ℝ) (p : ι → E) (c : E) : ℝ :=
  ∑ j ∈ s with p j = c, q j

omit [InnerProductSpace ℝ E] in
/-- The Coulomb potential only depends on the net charge at each location. -/
theorem coulombPotential_eq_sum_netCharge (s : Finset ι) (q : ι → ℝ) (p : ι → E) (w : E) :
    coulombPotential s q p w = ∑ c ∈ s.image p, netCharge s q p c * ‖w - c‖⁻¹ := by
  unfold coulombPotential netCharge
  rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := s.image p)
    (fun j hj => Finset.mem_image_of_mem p hj)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

omit [InnerProductSpace ℝ E] in
/-- A configuration whose net charges all vanish has zero potential everywhere. -/
theorem coulombPotential_eq_zero_of_netCharge (s : Finset ι) (q : ι → ℝ) (p : ι → E)
    (h : ∀ c, netCharge s q p c = 0) (w : E) : coulombPotential s q p w = 0 := by
  rw [coulombPotential_eq_sum_netCharge]
  simp [h]

/-! ## Unique continuation for Coulomb potentials -/

variable [FiniteDimensional ℝ E]

/-- **A Coulomb potential that is constant on an open set has zero net charge everywhere.**
If the potential is constant near some point `w` away from the charges (dimension `≥ 2`), then the
net charge at every location `c₀` is zero. -/
theorem netCharge_eq_zero_of_eventuallyEq_const (hE : 1 < Module.finrank ℝ E) (s : Finset ι)
    (q : ι → ℝ) (p : ι → E) {w : E} (hw : ∀ j ∈ s, w ≠ p j) {C : ℝ}
    (hconst : coulombPotential s q p =ᶠ[𝓝 w] fun _ => C) (c₀ : E) :
    netCharge s q p c₀ = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  -- Step 1: the potential equals `C` on the complement of the charge locations.
  set P : Set E := p '' (s : Set ι) with hP
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]; exact_mod_cast hE
  have hPc : IsPreconnected Pᶜ :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank hrank
      (s.finite_toSet.image p).countable).isConnected.isPreconnected
  have hmemP : ∀ v, (∀ j ∈ s, v ≠ p j) → v ∈ Pᶜ := fun v hv ⟨j, hj, hjv⟩ => hv j hj hjv.symm
  have hanal : AnalyticOnNhd ℝ (coulombPotential s q p) Pᶜ := fun v hv =>
    analyticAt_coulombPotential s q p fun j hj h => hv ⟨j, hj, h.symm⟩
  have heq : EqOn (coulombPotential s q p) (fun _ => C) Pᶜ :=
    hanal.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hPc (hmemP w hw) hconst
  -- Step 2: near `c₀`, `V(v) ‖v - c₀‖ = (net charge at c₀) + R(v) ‖v - c₀‖`, with `R` continuous.
  set R : E → ℝ := fun v => ∑ j ∈ s with ¬ p j = c₀, q j * ‖v - p j‖⁻¹ with hR
  have hsplit : ∀ v, v ≠ c₀ →
      coulombPotential s q p v * ‖v - c₀‖ = netCharge s q p c₀ + R v * ‖v - c₀‖ := by
    intro v hv
    have hn : ‖v - c₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
    simp only [coulombPotential, netCharge, hR]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun j => p j = c₀), add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
    field_simp
  have hRc : ContinuousAt R c₀ := by
    have : Tendsto R (𝓝 c₀) (𝓝 (∑ j ∈ s with ¬ p j = c₀, q j * ‖c₀ - p j‖⁻¹)) := by
      apply tendsto_finsetSum
      intro j hj
      have hne : ‖c₀ - p j‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hj).2))
      exact (continuousAt_const.mul
        ((continuous_id.sub continuous_const).norm.continuousAt.inv₀ hne)).tendsto
    exact this
  have hlim1 : Tendsto (fun v => coulombPotential s q p v * ‖v - c₀‖) (𝓝[≠] c₀)
      (𝓝 (netCharge s q p c₀)) := by
    have hnorm : ContinuousAt (fun v : E => ‖v - c₀‖) c₀ := by fun_prop
    have hG : ContinuousAt (fun v => netCharge s q p c₀ + R v * ‖v - c₀‖) c₀ :=
      continuousAt_const.add (hRc.mul hnorm)
    have h' : Tendsto (fun v => netCharge s q p c₀ + R v * ‖v - c₀‖) (𝓝 c₀)
        (𝓝 (netCharge s q p c₀)) := by simpa using hG.tendsto
    exact (h'.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun v hv => (hsplit v hv).symm)
  -- Step 3: but for constant `V` the same product tends to `0`.
  have hev : ∀ᶠ v in 𝓝[≠] c₀, ∀ j ∈ s, v ≠ p j := by
    rw [eventually_all_finset]
    intro j hj
    by_cases h : p j = c₀
    · rw [h]; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds (Ne.symm h))
  have hlim2 : Tendsto (fun v => coulombPotential s q p v * ‖v - c₀‖) (𝓝[≠] c₀) (𝓝 0) := by
    have h : Tendsto (fun v : E => C * ‖v - c₀‖) (𝓝 c₀) (𝓝 0) := by
      have hc : Continuous fun v : E => C * ‖v - c₀‖ := by fun_prop
      simpa using hc.tendsto c₀
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev] with v hv
    rw [heq (hmemP v hv)]
  have : NeBot (𝓝[≠] c₀) := Module.punctured_nhds_neBot ℝ E c₀
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Locally constant ⟺ trivial.** A Coulomb potential is constant near some point away from the
charges iff the net charge at every location is zero, in which case it is `0` everywhere. -/
theorem coulombPotential_eventuallyConst_iff (hE : 1 < Module.finrank ℝ E) (s : Finset ι)
    (q : ι → ℝ) (p : ι → E) {w : E} (hw : ∀ j ∈ s, w ≠ p j) :
    (∃ C, coulombPotential s q p =ᶠ[𝓝 w] fun _ => C) ↔ ∀ c, netCharge s q p c = 0 := by
  refine ⟨fun ⟨C, hC⟩ c => netCharge_eq_zero_of_eventuallyEq_const hE s q p hw hC c,
    fun h => ⟨0, Eventually.of_forall fun v => coulombPotential_eq_zero_of_netCharge s q p h v⟩⟩

/-! ## Earnshaw's theorem, final form -/

/-- **Earnshaw's theorem for point charges, final form.** For any finite configuration of fixed
point charges in 3-dimensional space with some nonzero net charge, the potential energy of a test
charge `Q ≠ 0` has no local minimum and no local maximum, strict or not, at any point away from
the charges. -/
theorem earnshaw_point_charges_no_extremum (hE : Module.finrank ℝ E = 3) (s : Finset ι)
    (q : ι → ℝ) (p : ι → E) {w : E} (hw : ∀ j ∈ s, w ≠ p j)
    (hcharged : ∃ c, netCharge s q p c ≠ 0) {Q : ℝ} (hQ : Q ≠ 0) :
    ¬ IsLocalMin (fun v => Q * coulombPotential s q p v) w ∧
      ¬ IsLocalMax (fun v => Q * coulombPotential s q p v) w := by
  obtain ⟨c, hc⟩ := hcharged
  have hmin : ∀ Q' : ℝ, Q' ≠ 0 → ¬ IsLocalMin (fun v => Q' * coulombPotential s q p v) w := by
    intro Q' hQ' h
    obtain ⟨hconst, -⟩ := earnshaw_point_charges_isLocalMin hE s q p hw hQ' h
    exact hc (netCharge_eq_zero_of_eventuallyEq_const (by omega) s q p hw hconst c)
  refine ⟨hmin Q hQ, fun hmax => hmin (-Q) (neg_ne_zero.mpr hQ) ?_⟩
  simpa [neg_mul] using hmax.neg

/-- The final form in ordinary space `ℝ³`. -/
theorem earnshaw_R3_no_extremum (s : Finset ι) (q : ι → ℝ) (p : ι → EuclideanSpace ℝ (Fin 3))
    {w : EuclideanSpace ℝ (Fin 3)} (hw : ∀ j ∈ s, w ≠ p j)
    (hcharged : ∃ c, netCharge s q p c ≠ 0) {Q : ℝ} (hQ : Q ≠ 0) :
    ¬ IsLocalMin (fun v => Q * coulombPotential s q p v) w ∧
      ¬ IsLocalMax (fun v => Q * coulombPotential s q p v) w :=
  earnshaw_point_charges_no_extremum finrank_euclideanSpace_fin s q p hw hcharged hQ

end FormalPhysics
