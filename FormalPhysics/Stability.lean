import FormalPhysics.PointCharges

/-!
# Stability: saddles, and free collections of charges

Two refinements of Earnshaw's theorem that answer standard objections.

1. `HarmonicAt.saddle_of_hessian_ne_zero`, `earnshaw_point_charges_saddle`: wherever the curvature
   (Hessian) of the potential energy is not identically zero, some direction curves strictly
   downward and another strictly upward. At an equilibrium, the downward direction is an
   exponentially growing mode of the linearised equations of motion. If the Hessian vanishes,
   the linearisation says nothing, but `earnshaw_point_charges_no_extremum` still rules out any
   minimum of the energy.
2. `earnshaw_collection` (**Earnshaw's original statement**): a collection of point charges, at
   least two of them nonzero, has no configuration of distinct positions that is a local minimum
   or local maximum of its total electrostatic interaction energy.

Not claimed: nonlinear (Lyapunov) instability of the equations of motion. That is a theorem about
trajectories, and needs ODE stability theory beyond what Mathlib currently provides.
-/

open Filter Topology Metric Set InnerProductSpace
open scoped Laplacian
open Classical

namespace FormalPhysics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Saddles -/

/-- If `U` is harmonic near `x` and curves strictly upward in some direction, then it curves
strictly downward in another. Proof: take an orthonormal basis whose first vector points along
the upward direction; the Laplacian is the sum of the curvatures along the basis, and it is `0`. -/
theorem HarmonicAt.exists_neg_curvature [Nontrivial E] {U : E → ℝ} {x : E} (hU : HarmonicAt U x)
    {v₀ : E} (hv₀ : 0 < iteratedFDeriv ℝ 2 U x ![v₀, v₀]) :
    ∃ v, iteratedFDeriv ℝ 2 U x ![v, v] < 0 := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have hv₀ne : v₀ ≠ 0 := by
    rintro rfl
    rw [iteratedFDeriv_two_apply] at hv₀
    simp at hv₀
  set e : E := ‖v₀‖⁻¹ • v₀ with he_def
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv₀ne
  have hQe : 0 < iteratedFDeriv ℝ 2 U x ![e, e] := by
    have hc : 0 < ‖v₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv₀ne)
    rw [iteratedFDeriv_two_apply] at hv₀ ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hv₀ ⊢
    rw [he_def, map_smul, map_smul]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hc (mul_pos hc hv₀)
  -- Rotate the standard basis so that its first vector is `e`.
  obtain ⟨i₀⟩ : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hnorm : ‖stdOrthonormalBasis ℝ E i₀‖ = ‖e‖ := by
    rw [he]; exact (stdOrthonormalBasis ℝ E).orthonormal.1 i₀
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, b i₀ = e :=
    ⟨(stdOrthonormalBasis ℝ E).map (Submodule.reflection (ℝ ∙ (stdOrthonormalBasis ℝ E i₀ - e))ᗮ), by
      rw [OrthonormalBasis.map_apply]; exact Submodule.reflection_sub hnorm⟩
  have htr := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis U b) x
  rw [hU.2.eq_of_nhds] at htr
  have hle : iteratedFDeriv ℝ 2 U x ![b i₀, b i₀] ≤ ∑ i, iteratedFDeriv ℝ 2 U x ![b i, b i] :=
    Finset.single_le_sum (f := fun i => iteratedFDeriv ℝ 2 U x ![b i, b i])
      (fun i _ => h _) (Finset.mem_univ i₀)
  rw [hb] at hle
  simp only [Pi.zero_apply] at htr
  linarith

/-- **Every critical point with nonzero curvature is a saddle.** If `U` is harmonic near `x` and
its Hessian there is not identically zero, then `U` curves strictly downward in some direction and
strictly upward in another. -/
theorem HarmonicAt.saddle_of_hessian_ne_zero [Nontrivial E] {U : E → ℝ} {x : E}
    (hU : HarmonicAt U x) (hne : ∃ v, iteratedFDeriv ℝ 2 U x ![v, v] ≠ 0) :
    (∃ v, iteratedFDeriv ℝ 2 U x ![v, v] < 0) ∧ ∃ v, 0 < iteratedFDeriv ℝ 2 U x ![v, v] := by
  obtain ⟨v, hv⟩ := hne
  have hneg : ∀ w, iteratedFDeriv ℝ 2 (-U) x ![w, w] = -iteratedFDeriv ℝ 2 U x ![w, w] :=
    fun w => by rw [iteratedFDeriv_neg_apply]; rfl
  rcases hv.lt_or_gt with hlt | hgt
  · refine ⟨⟨v, hlt⟩, ?_⟩
    obtain ⟨w, hw⟩ := HarmonicAt.exists_neg_curvature (HarmonicAt.neg hU)
      (v₀ := v) (by rw [hneg]; linarith)
    exact ⟨w, by rw [hneg] at hw; linarith⟩
  · exact ⟨HarmonicAt.exists_neg_curvature hU hgt, ⟨v, hgt⟩⟩

variable {ι : Type*}

/-- **Point charges: every equilibrium with nonzero curvature is a saddle.** Away from the charges,
if the Hessian of the potential energy `Q V` is not identically zero, there is a direction in which
it curves strictly downward (an unstable mode of the linearised motion) and one in which it curves
strictly upward. -/
theorem earnshaw_point_charges_saddle (hE : Module.finrank ℝ E = 3) (s : Finset ι) (q : ι → ℝ)
    (p : ι → E) {w : E} (hw : ∀ j ∈ s, w ≠ p j) (Q : ℝ)
    (hne : ∃ v, iteratedFDeriv ℝ 2 (fun y => Q * coulombPotential s q p y) w ![v, v] ≠ 0) :
    (∃ v, iteratedFDeriv ℝ 2 (fun y => Q * coulombPotential s q p y) w ![v, v] < 0) ∧
      ∃ v, 0 < iteratedFDeriv ℝ 2 (fun y => Q * coulombPotential s q p y) w ![v, v] := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have h1 := HarmonicAt.const_smul (c := Q) (harmonicAt_coulombPotential hE s q p hw)
  have h2 : HarmonicAt (fun y => Q * coulombPotential s q p y) w := h1
  exact HarmonicAt.saddle_of_hessian_ne_zero h2 hne

/-! ## A free collection of charges -/

variable [Fintype ι]

/-- Total electrostatic interaction energy of charges `q i` at positions `X i`:
`½ ∑_{i ≠ j} q i q j / ‖X i - X j‖`. -/
noncomputable def interactionEnergy (q : ι → ℝ) (X : ι → E) : ℝ :=
  (1 / 2) * ∑ i, ∑ j ∈ Finset.univ.erase i, q i * q j * ‖X i - X j‖⁻¹

/-- Interaction energy of all charges other than `k` among themselves. -/
noncomputable def restEnergy (q : ι → ℝ) (X : ι → E) (k : ι) : ℝ :=
  (1 / 2) * ∑ i ∈ Finset.univ.erase k, ∑ j ∈ (Finset.univ.erase i).erase k,
    q i * q j * ‖X i - X j‖⁻¹

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Moving only charge `k` to `y`: the energy is `q k` times the Coulomb potential of the others
at `y`, plus a term that does not depend on `y`. -/
theorem interactionEnergy_update (q : ι → ℝ) (X : ι → E) (k : ι) (y : E) :
    interactionEnergy q (Function.update X k y) =
      q k * coulombPotential (Finset.univ.erase k) q X y + restEnergy q X k := by
  unfold interactionEnergy restEnergy coulombPotential
  rw [← Finset.add_sum_erase Finset.univ
    (fun i => ∑ j ∈ Finset.univ.erase i,
      q i * q j * ‖Function.update X k y i - Function.update X k y j‖⁻¹) (Finset.mem_univ k)]
  have h1 : ∑ j ∈ Finset.univ.erase k,
      q k * q j * ‖Function.update X k y k - Function.update X k y j‖⁻¹ =
      q k * ∑ j ∈ Finset.univ.erase k, q j * ‖y - X j‖⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    ring
  have h2 : ∀ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase i,
      q i * q j * ‖Function.update X k y i - Function.update X k y j‖⁻¹ =
      q i * q k * ‖X i - y‖⁻¹ + ∑ j ∈ (Finset.univ.erase i).erase k,
        q i * q j * ‖X i - X j‖⁻¹ := by
    intro i hi
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i)
      (fun j => q i * q j * ‖Function.update X k y i - Function.update X k y j‖⁻¹) hk]
    rw [Function.update_self, Function.update_of_ne hik]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib]
  have h3 : ∑ i ∈ Finset.univ.erase k, q i * q k * ‖X i - y‖⁻¹ =
      q k * ∑ j ∈ Finset.univ.erase k, q j * ‖y - X j‖⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sub_rev]
    ring
  rw [h3]
  ring

/-- **Earnshaw's theorem, original form.** A collection of point charges in 3-dimensional space,
at least two of them nonzero, cannot rest at a local minimum (or maximum) of its electrostatic
interaction energy in any configuration of distinct positions. -/
theorem earnshaw_collection (hE : Module.finrank ℝ E = 3) (q : ι → ℝ) {X : ι → E}
    (hX : Function.Injective X) {k l : ι} (hkl : k ≠ l) (hk : q k ≠ 0) (hl : q l ≠ 0) :
    ¬ IsLocalMin (interactionEnergy q) X ∧ ¬ IsLocalMax (interactionEnergy q) X := by
  set V := coulombPotential (Finset.univ.erase k) q X with hV
  have hw : ∀ j ∈ Finset.univ.erase k, X k ≠ X j := fun j hj =>
    hX.ne (Ne.symm (Finset.ne_of_mem_erase hj))
  have hnet : netCharge (Finset.univ.erase k) q X (X l) = q l := by
    unfold netCharge
    rw [Finset.sum_filter, Finset.sum_eq_single l]
    · simp
    · intro j _ hjl
      simp [hX.ne hjl]
    · intro hl'
      exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩) hl'
  obtain ⟨hnmin, hnmax⟩ := earnshaw_point_charges_no_extremum hE (Finset.univ.erase k) q X hw
    ⟨X l, by rw [hnet]; exact hl⟩ hk
  have hcont : ContinuousAt (fun y : E => Function.update X k y) (X k) :=
    (continuous_const.update k continuous_id).continuousAt
  have hfun : (interactionEnergy q ∘ fun y : E => Function.update X k y) =
      fun y => q k * V y + restEnergy q X k :=
    funext fun y => interactionEnergy_update q X k y
  constructor
  · intro hmin
    have h0 : IsLocalMin (interactionEnergy q) (Function.update X k (X k)) := by
      rw [Function.update_eq_self]; exact hmin
    have h1 := IsLocalMin.comp_continuous (g := fun y : E => Function.update X k y) (b := X k)
      h0 hcont
    rw [hfun] at h1
    apply hnmin
    show ∀ᶠ y in 𝓝 (X k), q k * V (X k) ≤ q k * V y
    filter_upwards [h1] with y hy
    linarith
  · intro hmax
    have h0 : IsLocalMax (interactionEnergy q) (Function.update X k (X k)) := by
      rw [Function.update_eq_self]; exact hmax
    have h1 := IsLocalMax.comp_continuous (g := fun y : E => Function.update X k y) (b := X k)
      h0 hcont
    rw [hfun] at h1
    apply hnmax
    show ∀ᶠ y in 𝓝 (X k), q k * V y ≤ q k * V (X k)
    filter_upwards [h1] with y hy
    linarith

/-- Earnshaw's original statement in ordinary space `ℝ³`. -/
theorem earnshaw_collection_R3 (q : ι → ℝ) {X : ι → EuclideanSpace ℝ (Fin 3)}
    (hX : Function.Injective X) {k l : ι} (hkl : k ≠ l) (hk : q k ≠ 0) (hl : q l ≠ 0) :
    ¬ IsLocalMin (interactionEnergy q) X ∧ ¬ IsLocalMax (interactionEnergy q) X :=
  earnshaw_collection finrank_euclideanSpace_fin q hX hkl hk hl

end FormalPhysics
