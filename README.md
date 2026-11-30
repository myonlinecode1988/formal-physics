# Formal Physics in Lean 4: Earnshaw's Theorem

A complete, machine-checked proof of **Earnshaw's theorem** (1842) in Lean 4 + Mathlib. No
arrangement of fixed point charges can hold a test charge in equilibrium at a minimum (or maximum)
of its potential energy. This is the reason plasma for fusion can't be confined by static electric
fields alone.

- No `sorry`. Every result depends only on Lean's three standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- Lean `v4.33.1`, Mathlib `v4.33.1`.

## Main results

| Lean name | Statement |
|---|---|
| `earnshaw_R3_no_extremum` | In ℝ³, for any finite set of point charges with some nonzero net charge, the potential energy `Q·V` of a test charge `Q ≠ 0` has **no local minimum and no local maximum**, strict or not, anywhere away from the charges. |
| `earnshaw` | For any electrostatic potential that is harmonic near `x` (a charge-free region), the potential energy has no strict local minimum at `x`. |
| `earnshaw_isLocalMin` | Any (non-strict) local minimum forces the electric field to vanish on a whole neighbourhood. |
| `HarmonicAt.eventuallyEq_of_isLocalMin` | **Strong minimum principle** on ℝⁿ: a harmonic function with a local minimum is locally constant. Also the max version. |
| `harmonicAt_coulombPotential` | The Coulomb potential `∑ qⱼ / ‖x − pⱼ‖` is harmonic away from the charges in 3D. |
| `coulombPotential_eventuallyConst_iff` | A Coulomb potential is constant on an open set ⟺ every net charge is zero. This is unique continuation via real-analyticity. |
| `laplacian_radial` | `Δ[F(‖x − c‖²)] = 4‖x − c‖² F″ + 2n F′` in any dimension `n`. |
| `analyticAt_real_log` | Real `log` is analytic on `(0, ∞)`. Mathlib currently has this only for the complex log. |

## How the proof works

1. **Second-order conditions** (`Calculus.lean`). At a local minimum, every second directional
   derivative is `≥ 0`, so `Δf ≥ 0`. Mathlib has the second-derivative test, but not this
   converse.
2. **Strong maximum principle** (`Harmonic.lean`). Mathlib has no mean-value property on ℝⁿ, so
   this uses **Hopf's barrier argument**. Grow a ball until it touches the level set, then tilt
   by `ε·(e^{−α‖x−y‖²} − e^{−αd²})` on an annulus so that `Δ < 0`. This forces a nonzero gradient
   at a point that is a minimum. Contradiction.
3. **Coulomb potential** (`Earnshaw.lean`). It is harmonic by the radial Laplacian formula with
   `F(s) = s^{−1/2}`, where `2p − 2 + n = 0` for `p = −1/2`, `n = 3`.
4. **Unique continuation** (`PointCharges.lean`). The potential is real-analytic off the charges,
   and ℝ³ minus finitely many points is connected. So by the identity theorem, locally constant
   implies globally constant. Then `V(w)·‖w − c‖ → (net charge at c)` forces every net charge to
   be `0`.

## Build

```sh
# install elan: https://github.com/leanprover/elan
lake exe cache get   # download prebuilt Mathlib
lake build
```

To audit the axioms:

```lean
import FormalPhysics
#print axioms FormalPhysics.earnshaw_R3_no_extremum
```

## Files

```
FormalPhysics/Calculus.lean      second-order conditions, line derivatives, radial Laplacian
FormalPhysics/Harmonic.lean      Hopf barrier, strong max/min principle
FormalPhysics/Earnshaw.lean      Earnshaw for harmonic potentials, Coulomb potential is harmonic
FormalPhysics/PointCharges.lean  real-analyticity, unique continuation, final theorem
```

## Notes

- Mathlib's [1000+ theorems list](https://github.com/leanprover-community/mathlib4/blob/master/docs/1000.yaml)
  lists Earnshaw's theorem with no formalization attached (as of November 2026).
- The proofs were developed with the assistance of Claude Code (Anthropic). Every result is
  checked by Lean's kernel.
