import FormalPhysics.Harmonic

/-!
# Earnshaw's theorem

**Earnshaw (1842).** A charged particle cannot be held in stable equilibrium by electrostatic
forces alone. In particular, no arrangement of fixed point charges can trap a test charge.
This is why plasma confinement for fusion needs magnetic or time-varying fields.

## What is proved here

Potential energy of a test charge `Q` in an electrostatic potential `φ` is `Q φ`.

1. `earnshaw`: in a charge-free region (`φ` harmonic, i.e. Gauss's law `∇·E = 0`), the potential
   energy has **no strict local minimum**, so there is no stable equilibrium.
2. `earnshaw_isLocalMin`: the only possible (non-strict, "neutral") local minima are trivial. If
   `Q φ` has a local minimum at `x`, then `φ` is constant on a whole neighbourhood of `x`, so the
   electric field `-∇φ` vanishes identically there and there is no restoring force at all.
3. `harmonicAt_coulombPotential`: in 3 dimensions the Coulomb potential `∑ⱼ qⱼ / ‖w - pⱼ‖` of
   finitely many point charges is harmonic away from the charges.
4. `earnshaw_point_charges`, `earnshaw_point_charges_isLocalMin`: hence (1) and (2) hold for every
   finite configuration of fixed point charges. `earnshaw_R3` states this in `ℝ³`.

Units: the Coulomb constant `1/(4π ε₀)` is set to `1`, since a positive constant factor does not
affect any of these statements.
-/

open Filter Topology Metric Set InnerProductSpace
open scoped Laplacian

namespace FormalPhysics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Earnshaw for any electrostatic potential in a charge-free region -/

/-- **Earnshaw's theorem.** If the electrostatic potential `φ` is harmonic near `x` (no charge
there), a test charge `Q` has no stable equilibrium at `x`: its potential energy `Q φ` does not
have a strict local minimum. -/
theorem earnshaw [Nontrivial E] {φ : E → ℝ} {x : E} (hφ : HarmonicAt φ x) (Q : ℝ) :
    ¬ ∀ᶠ y in 𝓝[≠] x, Q * φ x < Q * φ y := by
  simpa using HarmonicAt.not_strictLocalMin (HarmonicAt.const_smul (c := Q) hφ)

/-- **Neutral equilibria are trivial.** If the potential energy `Q φ` (`Q ≠ 0`) has a local minimum
at `x`, strict or not, then `φ` is constant near `x` and the electric field `-∇φ` vanishes on a
whole neighbourhood of `x`. -/
theorem earnshaw_isLocalMin [Nontrivial E] {φ : E → ℝ} {x : E} (hφ : HarmonicAt φ x) {Q : ℝ}
    (hQ : Q ≠ 0) (hmin : IsLocalMin (fun y => Q * φ y) x) :
    (φ =ᶠ[𝓝 x] fun _ => φ x) ∧ ∀ᶠ y in 𝓝 x, fderiv ℝ φ y = 0 := by
  have h1 : HarmonicAt (Q • φ) x := HarmonicAt.const_smul hφ
  have h2 := HarmonicAt.eventuallyEq_of_isLocalMin h1 hmin
  have hconst : φ =ᶠ[𝓝 x] fun _ => φ x := by
    filter_upwards [h2] with y hy
    simp only [Pi.smul_apply, smul_eq_mul] at hy
    exact mul_left_cancel₀ hQ hy
  refine ⟨hconst, ?_⟩
  filter_upwards [hconst.eventuallyEq_nhds] with y hy
  rw [hy.fderiv_eq]
  simp

/-! ## The Newton / Coulomb potential is harmonic -/

/-- `Δ (‖· - c‖²)^p = 2 p (2 p - 2 + n) (‖· - c‖²)^(p-1)` away from `c`. -/
theorem laplacian_rpow_norm_sub_sq {c z : E} (hz : z ≠ c) (p : ℝ) :
    Δ (fun w : E => (‖w - c‖ ^ 2) ^ p) z =
      2 * p * (2 * p - 2 + Module.finrank ℝ E) * (‖z - c‖ ^ 2) ^ (p - 1) := by
  have hpos : 0 < ‖z - c‖ ^ 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    positivity
  have hF : ContDiffAt ℝ 2 (fun t : ℝ => t ^ p) (‖z - c‖ ^ 2) :=
    Real.contDiffAt_rpow_const_of_ne hpos.ne'
  rw [laplacian_radial hF]
  generalize ‖z - c‖ ^ 2 = s at hpos ⊢
  have hd1 : deriv (fun t : ℝ => t ^ p) =ᶠ[𝓝 s] fun t => p * t ^ (p - 1) := by
    filter_upwards [eventually_ne_nhds hpos.ne'] with t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl ht)).deriv
  have hd2 : deriv (deriv fun t : ℝ => t ^ p) s = p * ((p - 1) * s ^ (p - 1 - 1)) := by
    rw [hd1.deriv_eq]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).const_mul p).deriv
  rw [hd2, hd1.eq_of_nhds]
  have hsplit : s ^ (p - 1) = s * s ^ (p - 1 - 1) := by
    conv_lhs => rw [show p - 1 = 1 + (p - 1 - 1) by ring]
    rw [Real.rpow_add hpos, Real.rpow_one]
  rw [hsplit]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem inv_norm_eq_rpow (v : E) : ‖v‖⁻¹ = (‖v‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- In three dimensions, `1 / ‖· - c‖` is harmonic away from `c`. -/
theorem harmonicAt_inv_norm_sub (hE : Module.finrank ℝ E = 3) {c w : E} (hw : w ≠ c) :
    HarmonicAt (fun v : E => ‖v - c‖⁻¹) w := by
  have hfun : (fun v : E => ‖v - c‖⁻¹) = fun v => (‖v - c‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
    funext fun v => inv_norm_eq_rpow (v - c)
  rw [hfun]
  refine ⟨?_, ?_⟩
  · have hne : ‖w - c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))
    exact (Real.contDiffAt_rpow_const_of_ne hne).comp w (contDiff_norm_sub_sq c).contDiffAt
  · filter_upwards [eventually_ne_nhds hw] with v hv
    rw [laplacian_rpow_norm_sub_sq hv, hE]
    norm_num

variable {ι : Type*}

/-- The Coulomb potential of point charges `q j` located at `p j`, for `j ∈ s`. -/
noncomputable def coulombPotential (s : Finset ι) (q : ι → ℝ) (p : ι → E) : E → ℝ :=
  fun w => ∑ j ∈ s, q j * ‖w - p j‖⁻¹

/-- **Gauss's law for point charges.** In three dimensions the Coulomb potential is harmonic
away from the charges. -/
theorem harmonicAt_coulombPotential (hE : Module.finrank ℝ E = 3) (s : Finset ι) (q : ι → ℝ)
    (p : ι → E) {w : E} (hw : ∀ j ∈ s, w ≠ p j) : HarmonicAt (coulombPotential s q p) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : coulombPotential (∅ : Finset ι) q p = fun _ => 0 :=
      funext fun v => by unfold coulombPotential; simp
    rw [h0]
    exact harmonicAt_const 0
  | @insert j s hj ih =>
    have h1 : HarmonicAt (q j • fun v : E => ‖v - p j‖⁻¹) w :=
      HarmonicAt.const_smul (harmonicAt_inv_norm_sub hE (hw j (Finset.mem_insert_self j s)))
    have h2 := ih fun k hk => hw k (Finset.mem_insert_of_mem hk)
    have heq : coulombPotential (insert j s) q p =
        (q j • fun v : E => ‖v - p j‖⁻¹) + coulombPotential s q p := by
      funext v
      simp [coulombPotential, Finset.sum_insert hj]
    rw [heq]
    exact HarmonicAt.add h1 h2

/-! ## Earnshaw for point charges -/

/-- **Earnshaw's theorem for point charges.** No finite configuration of fixed point charges in
3-dimensional space can hold a test charge `Q` in stable equilibrium at any point `w` away from
the charges. -/
theorem earnshaw_point_charges (hE : Module.finrank ℝ E = 3) (s : Finset ι) (q : ι → ℝ)
    (p : ι → E) {w : E} (hw : ∀ j ∈ s, w ≠ p j) (Q : ℝ) :
    ¬ ∀ᶠ v in 𝓝[≠] w, Q * coulombPotential s q p w < Q * coulombPotential s q p v := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; norm_num)
  exact earnshaw (harmonicAt_coulombPotential hE s q p hw) Q

/-- **Neutral equilibria for point charges are trivial.** If the potential energy of a test
charge `Q ≠ 0` has a local minimum (strict or not) at `w`, then the Coulomb field vanishes on a
whole neighbourhood of `w`. -/
theorem earnshaw_point_charges_isLocalMin (hE : Module.finrank ℝ E = 3) (s : Finset ι)
    (q : ι → ℝ) (p : ι → E) {w : E} (hw : ∀ j ∈ s, w ≠ p j) {Q : ℝ} (hQ : Q ≠ 0)
    (hmin : IsLocalMin (fun v => Q * coulombPotential s q p v) w) :
    (coulombPotential s q p =ᶠ[𝓝 w] fun _ => coulombPotential s q p w) ∧
      ∀ᶠ v in 𝓝 w, fderiv ℝ (coulombPotential s q p) v = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; norm_num)
  exact earnshaw_isLocalMin (harmonicAt_coulombPotential hE s q p hw) hQ hmin

/-- Earnshaw's theorem in ordinary space `ℝ³`. -/
theorem earnshaw_R3 (s : Finset ι) (q : ι → ℝ) (p : ι → EuclideanSpace ℝ (Fin 3))
    {w : EuclideanSpace ℝ (Fin 3)} (hw : ∀ j ∈ s, w ≠ p j) (Q : ℝ) :
    ¬ ∀ᶠ v in 𝓝[≠] w, Q * coulombPotential s q p w < Q * coulombPotential s q p v :=
  earnshaw_point_charges finrank_euclideanSpace_fin s q p hw Q

end FormalPhysics
