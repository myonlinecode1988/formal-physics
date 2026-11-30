# Formal Physics in Lean 4: Earnshaw's Theorem

A complete, machine-checked proof of **Earnshaw's theorem** (1842) in Lean 4 + Mathlib. A
collection of point charges cannot rest in a stable equilibrium under electrostatic forces alone.
This is the reason plasma for fusion can't be confined by static electric fields alone.

- No `sorry`. Every result depends only on Lean's three standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- Lean `v4.33.1`, Mathlib `v4.33.1`. About 1,075 lines.

## Main results

| Lean name | Statement |
|---|---|
| `earnshaw_collection_R3` | **Earnshaw's original statement.** Charges in ℝ³ at distinct positions, at least two of them nonzero: the total interaction energy `½ ∑_{i≠j} qᵢqⱼ/‖xᵢ − xⱼ‖` has **no local minimum and no local maximum** as a function of all positions. |
| `earnshaw_R3_no_extremum` | A test charge `Q ≠ 0` in the field of fixed charges with some nonzero net charge has no local minimum or maximum of its potential energy, strict or not, anywhere away from the charges. |
| `earnshaw_point_charges_saddle` | Wherever the Hessian of the potential energy is not identically zero, the energy curves strictly downward in some direction and upward in another, so every such equilibrium is a saddle. |
| `earnshaw`, `earnshaw_isLocalMin` | For any potential harmonic near `x` (a charge-free region): no strict minimum, and any minimum forces the field to vanish on a neighbourhood. |
| `HarmonicAt.eventuallyEq_of_isLocalMin` | **Strong minimum principle** on ℝⁿ: a harmonic function with a local minimum is locally constant. Also the max version. |
| `harmonicAt_coulombPotential` | The Coulomb potential `∑ qⱼ / ‖x − pⱼ‖` is harmonic away from the charges in 3D. |
| `coulombPotential_eventuallyConst_iff` | A Coulomb potential is constant on an open set ⟺ every net charge is zero. This is unique continuation via real-analyticity. |
| `laplacian_radial` | `Δ[F(‖x − c‖²)] = 4‖x − c‖² F″ + 2n F′` in any dimension `n`. |

## How the proof works

1. **Second-order conditions** (`Calculus.lean`). At a local minimum, every second directional
   derivative is `≥ 0`, so `Δf ≥ 0`.
2. **Strong maximum principle** (`Harmonic.lean`). Mathlib has no mean-value property on ℝⁿ, so
   this uses **Hopf's barrier argument**. Grow a ball until it touches the level set, then tilt
   by `ε·(e^{−α‖x−y‖²} − e^{−αd²})` on an annulus so that `Δ < 0`. This forces a nonzero gradient
   at a point that is a minimum. Contradiction.
3. **Coulomb potential** (`Earnshaw.lean`). It is harmonic by the radial Laplacian formula with
   `F(s) = s^{−1/2}`, where `2p − 2 + n = 0` for `p = −1/2`, `n = 3`.
4. **Unique continuation** (`PointCharges.lean`). The potential is real-analytic off the charges,
   using Mathlib's `analyticAt_log` and `‖v − c‖⁻¹ = exp(−½ log ‖v − c‖²)`. ℝ³ minus finitely many
   points is connected, so by the identity theorem locally constant implies globally constant.
   Then `V(w)·‖w − c‖ → (net charge at c)` forces every net charge to be `0`.
5. **Collections and saddles** (`Stability.lean`). Moving one charge `k` changes the total energy
   by `q_k` times the Coulomb potential of the others, so step 4 applies to that charge. For
   saddles, an orthonormal basis rotated to contain an upward-curving direction shows that the
   trace (the Laplacian, `0`) forces a downward one.

## What is and isn't claimed

- **"Stable" means a minimum of potential energy.** This is the classical reading, and by
  Lagrange–Dirichlet a strict minimum is a stable resting point. The development shows there is
  no minimum of any kind. It also gives the linearised instability: every equilibrium with nonzero
  curvature is a saddle. It does **not** prove nonlinear (Lyapunov) instability of trajectories,
  which needs ODE stability theory not available in Mathlib.
- **Units.** The Coulomb constant is set to 1; a positive factor changes nothing.
- **Dimensions.** The strong principle holds in any dimension and unique continuation in dimension
  2 or more. `1/r` is harmonic only in 3D, so the point-charge theorems assume `finrank = 3`.
- **Definitions.** Only Mathlib's own: `HarmonicAt`, `IsLocalMin`, `IsLocalMax`, neighbourhood
  filters, and Mathlib's Laplacian `Δ`.

## Prior art (searched November 2026)

As far as I could find, Earnshaw's theorem has not been formalized in any proof assistant before.
- **The 1000+ theorems lists.** Mathlib's
  [`docs/1000.yaml`](https://github.com/leanprover-community/mathlib4/blob/master/docs/1000.yaml)
  lists it (Q1064471) with no formalization. The [1000+ theorems site](https://1000-plus.github.io/all)
  marks it as formalized in no system: Isabelle, HOL Light, Rocq, Lean, Metamath or Mizar.
- **Other Lean physics code.**
  [Foundation-0/point-charges](https://github.com/Foundation-0/point-charges) (2026) proves an
  algebraic fragment: an integer trace-zero Hessian is not definite.
  [Physlib](https://github.com/leanprover-community/physlib) formalizes Gauss's law for a single
  point charge (`Electromagnetism/PointParticle/ThreeDimension.lean`).
- **Harmonic functions in Mathlib.** The definitions hold in ℝⁿ. Mean-value and Liouville
  theorems exist only on ℂ. No maximum principle for `HarmonicAt` was found.
- **Related elliptic PDE work.** Armstrong–Kempe,
  [arXiv:2604.05984](https://arxiv.org/abs/2604.05984), formalize De Giorgi–Nash–Moser theory and
  Harnack inequalities for weak solutions of divergence-form equations. That is a different setting
  from the classical `C²` maximum principle here.
- **Overlap with open Mathlib pull requests.**
  [#43069](https://github.com/leanprover-community/mathlib4/pull/43069) proves second-derivative
  signs at one-variable extrema, which overlaps `deriv_deriv_nonneg_of_isLocalMin` here.

## Build

```sh
# install elan: https://github.com/leanprover/elan
lake exe cache get   # download prebuilt Mathlib
lake build
```

To audit the axioms:

```lean
import FormalPhysics
#print axioms FormalPhysics.earnshaw_collection_R3
```

## Files

```
FormalPhysics/Calculus.lean      second-order conditions, line derivatives, radial Laplacian
FormalPhysics/Harmonic.lean      Hopf barrier, strong max/min principle
FormalPhysics/Earnshaw.lean      Earnshaw for harmonic potentials, Coulomb potential is harmonic
FormalPhysics/PointCharges.lean  real-analyticity, unique continuation, test-charge theorem
FormalPhysics/Stability.lean     saddles, free collections of charges (original statement)
```

## AI assistance

The proofs were developed with the assistance of Claude Code (Anthropic), and the prior-art search
used Claude and Grok Build. Every result is checked by Lean's kernel.
