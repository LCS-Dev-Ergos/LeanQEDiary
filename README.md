# Lean 4 Learning Exercises

A personal collection of exercises and formal proofs written in [Lean 4](https://lean-lang.org), aimed at learning theorem proving and functional programming through hands-on practice.

## Contents

| File                                                                                                       | Description                                                                           |
| ---------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------- |
| [LeanQEDiary/Induction/GaussSum.lean](LeanQEDiary/Induction/GaussSum.lean)                                 | Gauss's theorem: `2 * sum n = n * (n + 1)`, proved by induction using Mathlib tactics |
| [LeanQEDiary/Induction/GaussSumBasic.lean](LeanQEDiary/Induction/GaussSumBasic.lean)                       | Same theorem, proved using only the Lean 4 standard library (no Mathlib)              |
| [LeanQEDiary/Induction/Structural.lean](LeanQEDiary/Induction/Structural.lean)                             | Structural induction on lists and binary trees, without Mathlib                       |
| [LeanQEDiary/Induction/WellOrdering.lean](LeanQEDiary/Induction/WellOrdering.lean)                         | Strong induction, the well-ordering principle, existence of prime divisors            |
| [LeanQEDiary/Algebra/Groups.lean](LeanQEDiary/Algebra/Groups.lean)                                         | Introduction to group theory: basic properties, ℤ, ZMod, abelian groups               |
| [LeanQEDiary/Algebra/Homomorphisms.lean](LeanQEDiary/Algebra/Homomorphisms.lean)                           | Kernels, injectivity, the first isomorphism theorem                                   |
| [LeanQEDiary/Algebra/Actions.lean](LeanQEDiary/Algebra/Actions.lean)                                       | Lagrange's theorem and the orbit-stabilizer theorem                                   |
| [LeanQEDiary/Algebra/EckmannHilton.lean](LeanQEDiary/Algebra/EckmannHilton.lean)                           | The Eckmann-Hilton argument                                                           |
| [LeanQEDiary/Topology/Continuity.lean](LeanQEDiary/Topology/Continuity.lean)                               | Continuous images of compact and connected sets, compact-to-Hausdorff bijections      |
| [LeanQEDiary/Topology/Connectedness.lean](LeanQEDiary/Topology/Connectedness.lean)                         | Path-connected spaces are connected; `ℝ` and `ℝ × ℝ` are not homeomorphic             |
| [LeanQEDiary/Topology/Homotopy.lean](LeanQEDiary/Topology/Homotopy.lean)                                   | Straight-line homotopies, contractible and simply connected spaces                    |
| [LeanQEDiary/AlgebraicTopology/FundamentalGroup.lean](LeanQEDiary/AlgebraicTopology/FundamentalGroup.lean) | Induced maps on `π₁`, invariance under homeomorphism, retracts                        |
| [LeanQEDiary/AlgebraicTopology/Product.lean](LeanQEDiary/AlgebraicTopology/Product.lean)                   | `π₁(X × Y) ≃* π₁(X) × π₁(Y)`                                                          |
| [LeanQEDiary/AlgebraicTopology/TopologicalGroup.lean](LeanQEDiary/AlgebraicTopology/TopologicalGroup.lean) | The fundamental group of a topological group is abelian                               |

## Topics Covered

- Recursive definitions with pattern matching
- Mathematical induction (`induction ... with`), structural and strong induction
- Step-by-step proofs with `calc` blocks
- Tactics: `rfl`, `ring`, `simp`, `rw`, `exact`, `cases`, `contradiction`, `norm_num`, `decide`, `group`
- Auxiliary lemmas and theorems
- Lean 4 without Mathlib vs. with Mathlib
- Group theory: `Group` typeclass, cancellation, modular arithmetic, homomorphisms, quotients, actions
- Topology: compactness, connectedness, homotopy
- Algebraic topology: fundamental group

## Setup

Requires [elan](https://github.com/leanprover/elan) (the Lean version manager). The correct toolchain is picked up automatically from `lean-toolchain`.

```bash
git clone <repo-url>
cd <repo>
lake exe cache get   # fetches the pinned dependencies and the prebuilt Mathlib cache
lake build           # checks every module
```

Open any `.lean` file in VS Code with the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) to start exploring interactively.
