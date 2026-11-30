import Mathlib

/-!
# Calculus toolkit for maximum principles

* second-order necessary condition for a local minimum (Mathlib has only the sufficient test);
* derivatives of `f` along a line `t ↦ z + t • v`;
* the **radial Laplacian formula**
  `Δ [F (‖· - c‖²)] (z) = 4 ‖z - c‖² F''(‖z - c‖²) + 2 n F'(‖z - c‖²)`, `n = dim E`.
  Every Laplacian needed later (the tilt `‖· - c‖²`, the Hopf barrier `exp (-α ‖· - c‖²)`, the
  Newton/Coulomb potential `‖· - c‖^(2 - n)`) is a special case.
-/

open Filter Topology Set InnerProductSpace
open scoped Laplacian

namespace FormalPhysics

/-! ## One variable -/

/-- At a local minimum of a continuous `f : ℝ → ℝ`, `f'' ≥ 0`. (Contrapositive of Mathlib's
second-derivative test: if `f'' < 0` the point is also a local max, so `f` is locally constant
and `f'' = 0`.) -/
theorem deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {a : ℝ} (hmin : IsLocalMin f a)
    (hc : ContinuousAt f a) : 0 ≤ deriv (deriv f) a := by
  by_contra hneg
  rw [not_le] at hneg
  have hmax : IsLocalMax f a := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 a] fun _ => f a := by
    filter_upwards [hmin, hmax] with y h1 h2
    exact le_antisymm h2 h1
  have h0 : deriv (deriv f) a = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith

/-- A `C²` function of one variable has a differentiable derivative. -/
theorem differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {a : ℝ} (hf : ContDiffAt ℝ 2 f a) :
    DifferentiableAt ℝ (deriv f) a := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) a := hf.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun s => fderiv ℝ f s 1) a := h1.clm_apply contDiffAt_const
  exact h2.differentiableAt (by simp)

/-- Second derivative of a composition: `(F ∘ P)'' = F''(P) P'² + F'(P) P''`. -/
theorem deriv_deriv_comp {F P : ℝ → ℝ} {t₀ : ℝ} (hF : ContDiffAt ℝ 2 F (P t₀))
    (hP : ContDiffAt ℝ 2 P t₀) :
    deriv (deriv (F ∘ P)) t₀ =
      deriv (deriv F) (P t₀) * deriv P t₀ ^ 2 + deriv F (P t₀) * deriv (deriv P) t₀ := by
  have hFev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ F (P t) :=
    hP.continuousAt.tendsto.eventually
      ((hF.eventually (by simp)).mono fun s hs => hs.differentiableAt (by simp))
  have hPev : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ P t :=
    (hP.eventually (by simp)).mono fun s hs => hs.differentiableAt (by simp)
  have h1 : deriv (F ∘ P) =ᶠ[𝓝 t₀] fun t => deriv F (P t) * deriv P t := by
    filter_upwards [hFev, hPev] with t h1 h2
    exact deriv_comp (x := t) h1 h2
  rw [h1.deriv_eq]
  have hP1 : DifferentiableAt ℝ P t₀ := hP.differentiableAt (by simp)
  have hcomp : HasDerivAt (fun t => deriv F (P t)) (deriv (deriv F) (P t₀) * deriv P t₀) t₀ :=
    (differentiableAt_deriv_of_contDiffAt hF).hasDerivAt.comp t₀ hP1.hasDerivAt
  exact (hcomp.mul (differentiableAt_deriv_of_contDiffAt hP).hasDerivAt).deriv.trans (by ring)

/-- Derivatives of the quadratic `t ↦ A + 2 t B + t² C`. -/
theorem hasDerivAt_quad (A B C t : ℝ) :
    HasDerivAt (fun t : ℝ => A + 2 * t * B + t ^ 2 * C) (2 * B + 2 * t * C) t := by
  have := (((hasDerivAt_id' t).const_mul 2).mul_const B).const_add A |>.fun_add
    ((hasDerivAt_pow 2 t).mul_const C)
  exact this.congr_deriv (by norm_num)

theorem deriv_quad (A B C : ℝ) :
    deriv (fun t : ℝ => A + 2 * t * B + t ^ 2 * C) = fun t => 2 * B + 2 * t * C :=
  funext fun t => (hasDerivAt_quad A B C t).deriv

theorem deriv_deriv_quad (A B C t : ℝ) :
    deriv (deriv fun t : ℝ => A + 2 * t * B + t ^ 2 * C) t = 2 * C := by
  rw [deriv_quad]
  have := (((hasDerivAt_id' t).const_mul 2).mul_const C).const_add (2 * B)
  exact (this.congr_deriv (by norm_num)).deriv

theorem contDiff_quad (A B C : ℝ) : ContDiff ℝ 2 fun t : ℝ => A + 2 * t * B + t ^ 2 * C := by
  fun_prop

/-! ## Along a line in an inner product space -/

section Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasDerivAt_line (z v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => z + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add z

theorem norm_add_smul_sub_sq (z c v : E) (t : ℝ) :
    ‖z + t • v - c‖ ^ 2 = ‖z - c‖ ^ 2 + 2 * t * inner ℝ (z - c) v + t ^ 2 * ‖v‖ ^ 2 := by
  rw [show z + t • v - c = (z - c) + t • v by abel, norm_add_sq_real, inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem contDiff_norm_sub_sq (c : E) : ContDiff ℝ 2 fun y : E => ‖y - c‖ ^ 2 :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

/-- The directional derivative is the derivative along the line. -/
theorem fderiv_apply_eq_deriv_line {f : E → ℝ} {z : E} (hf : DifferentiableAt ℝ f z) (v : E) :
    fderiv ℝ f z v = deriv (fun t : ℝ => f (z + t • v)) 0 :=
  ((hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_line z v 0) (by simp)).deriv).symm

/-- For `f` that is `C²` at `z`, the second derivative of `t ↦ f (z + t • v)` at `0` is the
Hessian `D²f(z)(v, v)`. -/
theorem deriv_deriv_line {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) (v : E) :
    deriv (deriv fun t : ℝ => f (z + t • v)) 0 = iteratedFDeriv ℝ 2 f z ![v, v] := by
  have hlim : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 z (by simp)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (z + t • v) :=
    hlim.eventually ((hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp))
  have hderiv : deriv (fun t : ℝ => f (z + t • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ f (z + t • v) v := by
    filter_upwards [hev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line z v t)).deriv
  rw [hderiv.deriv_eq, iteratedFDeriv_two_apply]
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + t • v)) (fderiv ℝ (fderiv ℝ f) z v) 0 :=
    h2.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_line z v 0) (by simp)
  simpa using (h3.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv

/-- **Second-order necessary condition.** At a local minimum of a `C²` function, the Hessian
quadratic form is positive semidefinite. -/
theorem hessian_nonneg_of_isLocalMin {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (hmin : IsLocalMin f z) (v : E) : 0 ≤ iteratedFDeriv ℝ 2 f z ![v, v] := by
  rw [← deriv_deriv_line hf v]
  have hcont : Continuous fun t : ℝ => z + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmin' : IsLocalMin (fun t : ℝ => f (z + t • v)) 0 := by
    have h : IsLocalMin f (z + (0 : ℝ) • v) := by simpa using hmin
    exact IsLocalMin.comp_continuous (g := fun t : ℝ => z + t • v) (b := 0) h hcont.continuousAt
  exact deriv_deriv_nonneg_of_isLocalMin hmin'
    (hf.continuousAt.comp_of_eq hcont.continuousAt (by simp))

/-- Derivative of a radial function `F (‖· - c‖²)` in direction `v`. -/
theorem fderiv_radial_apply {F : ℝ → ℝ} {c z : E} (hF : DifferentiableAt ℝ F (‖z - c‖ ^ 2))
    (v : E) :
    fderiv ℝ (fun w : E => F (‖w - c‖ ^ 2)) z v =
      deriv F (‖z - c‖ ^ 2) * (2 * inner ℝ (z - c) v) := by
  have hq : DifferentiableAt ℝ (fun w : E => ‖w - c‖ ^ 2) z :=
    ((contDiff_norm_sub_sq c).differentiable (by simp)) z
  rw [fderiv_apply_eq_deriv_line (f := fun w : E => F (‖w - c‖ ^ 2)) (hF.comp z hq) v]
  have hfun : (fun t : ℝ => F (‖z + t • v - c‖ ^ 2)) =
      F ∘ fun t => ‖z - c‖ ^ 2 + 2 * t * inner ℝ (z - c) v + t ^ 2 * ‖v‖ ^ 2 := by
    funext t; simp only [Function.comp, norm_add_smul_sub_sq]
  rw [hfun, deriv_comp (x := 0) (by simpa using hF) (hasDerivAt_quad _ _ _ 0).differentiableAt,
    (hasDerivAt_quad _ _ _ 0).deriv]
  simp

end Line

/-! ## Laplacian facts -/

section Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At a local minimum of a `C²` function, `Δ f ≥ 0`. -/
theorem laplacian_nonneg_of_isLocalMin {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z)
    (hmin : IsLocalMin f z) : 0 ≤ Δ f z := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) z]
  exact Finset.sum_nonneg fun i _ => hessian_nonneg_of_isLocalMin hf hmin _

/-- A `C²` function with negative Laplacian at `p` has no local minimum at `p`. -/
theorem not_isLocalMin_of_laplacian_neg {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p)
    (hΔ : Δ f p < 0) : ¬ IsLocalMin f p := fun h =>
  absurd (laplacian_nonneg_of_isLocalMin hf h) (not_le.mpr hΔ)

/-- Parseval for the standard orthonormal basis: `∑ ⟪w, bᵢ⟫² = ‖w‖²`. -/
theorem sum_inner_stdOrthonormalBasis_sq (w : E) :
    ∑ i, inner ℝ w (stdOrthonormalBasis ℝ E i) ^ 2 = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner w w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm w (stdOrthonormalBasis ℝ E i), sq]

/-- **Radial Laplacian formula.** For `F : ℝ → ℝ` that is `C²` at `s = ‖z - c‖²`,
`Δ [F (‖· - c‖²)] (z) = 4 s F''(s) + 2 n F'(s)` where `n = dim E`. -/
theorem laplacian_radial {F : ℝ → ℝ} {c z : E} (hF : ContDiffAt ℝ 2 F (‖z - c‖ ^ 2)) :
    Δ (fun w : E => F (‖w - c‖ ^ 2)) z =
      4 * ‖z - c‖ ^ 2 * deriv (deriv F) (‖z - c‖ ^ 2)
        + 2 * (Module.finrank ℝ E : ℝ) * deriv F (‖z - c‖ ^ 2) := by
  have hFq : ContDiffAt ℝ 2 (fun w : E => F (‖w - c‖ ^ 2)) z :=
    hF.comp z (contDiff_norm_sub_sq c).contDiffAt
  have key : ∀ v : E, iteratedFDeriv ℝ 2 (fun w : E => F (‖w - c‖ ^ 2)) z ![v, v] =
      4 * deriv (deriv F) (‖z - c‖ ^ 2) * inner ℝ (z - c) v ^ 2
        + 2 * deriv F (‖z - c‖ ^ 2) * ‖v‖ ^ 2 := by
    intro v
    rw [← deriv_deriv_line hFq v]
    have hfun : (fun t : ℝ => F (‖z + t • v - c‖ ^ 2)) =
        F ∘ fun t => ‖z - c‖ ^ 2 + 2 * t * inner ℝ (z - c) v + t ^ 2 * ‖v‖ ^ 2 := by
      funext t; simp only [Function.comp, norm_add_smul_sub_sq]
    rw [hfun, deriv_deriv_comp (by simpa using hF) (contDiff_quad _ _ _).contDiffAt,
      deriv_deriv_quad, (hasDerivAt_quad _ _ _ 0).deriv]
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    ring
  rw [congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis _) z]
  simp only [key, (stdOrthonormalBasis ℝ E).orthonormal.1, one_pow, mul_one,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_inner_stdOrthonormalBasis_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `Δ ‖· - c‖² = 2 n`. -/
theorem laplacian_norm_sub_sq (c z : E) :
    Δ (fun w : E => ‖w - c‖ ^ 2) z = 2 * (Module.finrank ℝ E : ℝ) := by
  simpa using laplacian_radial (F := fun s => s) (c := c) (z := z) contDiffAt_id

end Laplacian

end FormalPhysics
