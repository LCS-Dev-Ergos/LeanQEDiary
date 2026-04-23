# Mathematical Symbols in Lean 4

## How to type symbols in VSCode

With the Lean 4 extension, type a backslash `\` followed by the symbol name, then press Tab or Space.

## Common symbols

### Number sets

| Symbol | Input              | Lean type                    |
| ------ | ------------------ | ---------------------------- |
| ℕ      | `\nat` or `\N`     | `Nat` (natural numbers)      |
| ℤ      | `\int` or `\Z`     | `Int` (integers)             |
| ℚ      | `\rat` or `\Q`     | `Rat` (rationals)            |
| ℝ      | `\real` or `\R`    | `Real` (reals, Mathlib)      |
| ℂ      | `\complex` or `\C` | `Complex` (complex, Mathlib) |

### Logical operators

| Symbol | Input               | Meaning        |
| ------ | ------------------- | -------------- |
| ∀      | `\forall` or `\all` | for all        |
| ∃      | `\exists` or `\ex`  | there exists   |
| ¬      | `\not` or `\neg`    | negation       |
| ∧      | `\and`              | logical and    |
| ∨      | `\or`               | logical or     |
| →      | `\to` or `\r`       | implication    |
| ↔      | `\iff` or `\lr`     | if and only if |
| ⊤      | `\top`              | true           |
| ⊥      | `\bot`              | false          |

### Comparison operators

| Symbol | Input     | Meaning               |
| ------ | --------- | --------------------- |
| ≤      | `\le`     | less than or equal    |
| ≥      | `\ge`     | greater than or equal |
| ≠      | `\ne`     | not equal             |
| ≈      | `\approx` | approximately equal   |
| ≡      | `\equiv`  | equivalent            |

### Set operators

| Symbol | Input              | Meaning        |
| ------ | ------------------ | -------------- |
| ∈      | `\in`              | membership     |
| ∉      | `\notin`           | non-membership |
| ⊆      | `\subseteq`        | subset         |
| ⊂      | `\subset`          | proper subset  |
| ∪      | `\union` or `\cup` | union          |
| ∩      | `\inter` or `\cap` | intersection   |
| ∅      | `\emptyset`        | empty set      |

### Other mathematical symbols

| Symbol | Input               | Meaning                     |
| ------ | ------------------- | --------------------------- |
| λ      | `\lambda` or `\lam` | lambda (anonymous function) |
| Σ      | `\Sigma` or `\sum`  | summation                   |
| Π      | `\Pi` or `\prod`    | product                     |
| ∞      | `\infty`            | infinity                    |
| √      | `\sqrt`             | square root                 |
| °      | `\deg` or `\circ`   | degrees / composition       |
| ×      | `\times`            | Cartesian product           |

### Proof symbols

| Symbol | Input                 | Meaning / where you see it                             |
| ------ | --------------------- | ------------------------------------------------------ |
| ⟨ ⟩    | `\langle` / `\rangle` | anonymous constructor and pairs                        |
| ⊢      | `\vdash` or `\|-`     | turnstile: separates context from goal in the Infoview |
| ·      | `\cdot` or `\.`       | focus placeholder in tactic proofs: `· exact h`        |
| ‹ ›    | `\f<` / `\f>`         | assumption lookup: finds hypothesis P in context       |
| ⁻¹     | `\inv` or `\-1`       | group inverse of an element                            |

### Greek letters (type variables)

| Symbol | Input      | Symbol | Input    |
| ------ | ---------- | ------ | -------- |
| α      | `\alpha`   | β      | `\beta`  |
| γ      | `\gamma`   | δ      | `\delta` |
| ε      | `\epsilon` | ζ      | `\zeta`  |
| η      | `\eta`     | θ      | `\theta` |
| μ      | `\mu`      | ν      | `\nu`    |
| ξ      | `\xi`      | ρ      | `\rho`   |
| σ      | `\sigma`   | τ      | `\tau`   |
| φ      | `\phi`     | ψ      | `\psi`   |
| ω      | `\omega`   | Ω      | `\Omega` |

### Arrows

| Symbol | Input                      | Meaning             |
| ------ | -------------------------- | ------------------- |
| →      | `\to` or `\r`              | right arrow         |
| ←      | `\leftarrow` or `\l`       | left arrow          |
| ↔      | `\leftrightarrow` or `\lr` | bidirectional arrow |
| ⇒      | `\Rightarrow` or `\=>`     | double right arrow  |
| ⇐      | `\Leftarrow` or `\<=`      | double left arrow   |

## Practical examples

```lean
-- Example 1: quantifiers
theorem example1 : ∀ n : ℕ, n ≤ n + 1 := by
  intro n
  exact Nat.le_succ n

-- Example 2: propositional logic
theorem example2 : ∀ P Q : Prop, P ∧ Q → Q ∧ P := by
  intro P Q h
  exact ⟨h.2, h.1⟩

-- Example 3: sets (requires Mathlib)
def example3 (x : ℕ) : x ∈ ({1, 2, 3} : Set ℕ) ∨ x ∉ ({1, 2, 3} : Set ℕ) :=
  Classical.em _

-- Example 4: Greek letters as type variables
theorem example4 : ∀ (α : Type) (a b : α), a = b → b = a := by
  intro α a b h
  exact h.symm
```

## Notes

**Core vs Mathlib**: `ℕ`, `ℤ`, `ℚ` and all logical symbols are available in the Lean 4 core — no Mathlib needed. `ℝ` and `ℂ` require Mathlib.

**Unicode is syntactic sugar**: the following are exact aliases:

| Unicode | ASCII equivalent        |
| ------- | ----------------------- |
| `ℕ`     | `Nat`                   |
| `→`     | function arrow in types |
| `∀`     | `forall`                |
| `∃`     | `exists`                |

You can always fall back to the ASCII form if you prefer.

## Tips

- Type `\` and wait for the autocomplete menu to browse all available symbols
- Press `Ctrl+Space` to trigger completion suggestions
- Many symbols have short aliases (e.g. `\r` for `→`, `\N` for `ℕ`)
