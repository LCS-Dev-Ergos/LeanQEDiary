# Lean 4 Learning Exercises

A personal collection of exercises and formal proofs written in [Lean 4](https://lean-lang.org), aimed at learning theorem proving and functional programming through hands-on practice.

## Contents

| File                                                         | Description                                                                           |
| ------------------------------------------------------------ | ------------------------------------------------------------------------------------- |
| [Induction/GaussSum.lean](Induction/GaussSum.lean)           | Gauss's theorem: `2 * sum n = n * (n + 1)`, proved by induction using Mathlib tactics |
| [Induction/GaussSumBasic.lean](Induction/GaussSumBasic.lean) | Same theorem, proved using only the Lean 4 standard library (no Mathlib)              |
| [Algebra/Groups.lean](Algebra/Groups.lean)                   | Introduction to group theory: basic properties, ℤ, ZMod, abelian groups               |

## Topics Covered

- Recursive definitions with pattern matching
- Mathematical induction (`induction ... with`)
- Step-by-step proofs with `calc` blocks
- Tactics: `rfl`, `ring`, `simp`, `rw`, `exact`, `cases`, `contradiction`, `norm_num`
- Auxiliary lemmas and theorems
- Lean 4 without Mathlib vs. with Mathlib
- Group theory: `Group` typeclass, cancellation, modular arithmetic

## Setup

Requires [elan](https://github.com/leanprover/elan) (the Lean version manager). The correct toolchain is picked up automatically from `lean-toolchain`.

```bash
git clone <repo-url>
cd <repo>
lake exe cache get   # fetches the pinned dependencies and the prebuilt Mathlib cache
lake build           # checks every module
```

Open any `.lean` file in VS Code with the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) to start exploring interactively.
