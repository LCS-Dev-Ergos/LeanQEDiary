# Mathematical Symbols in Lean 4

## Typing Symbols in VS Code

With the Lean 4 extension, type a backslash `\` followed by an abbreviation. A complete abbreviation is replaced automatically when no longer one starts with it; otherwise press `Tab` or move the cursor. `Tab` also completes a partial abbreviation, choosing the shortest match.

## Common Symbols

### Number Sets

| Symbol | Input | Lean type |
| --- | --- | --- |
| ℕ | `\nat` or `\N` | `Nat` (natural numbers) |
| ℤ | `\int` or `\Z` | `Int` (integers) |
| ℚ | `\rat` or `\Q` | `Rat` (rationals) |
| ℝ | `\real` or `\R` | `Real` (reals, Mathlib) |
| ℂ | `\com` or `\C` | `Complex` (complex, Mathlib) |

### Logical Operators

| Symbol | Input | Meaning |
| --- | --- | --- |
| ∀ | `\forall` or `\all` | for all |
| ∃ | `\exists` or `\ex` | there exists |
| ¬ | `\not` or `\neg` | negation |
| ∧ | `\and` | logical and |
| ∨ | `\or` | logical or |
| → | `\to` or `\r` | implication |
| ↔ | `\iff` or `\lr` | if and only if |
| ⊤ | `\top` | top element (`True` for propositions) |
| ⊥ | `\bot` | bottom element (`False` for propositions) |

### Comparison Operators

| Symbol | Input | Meaning |
| --- | --- | --- |
| ≤ | `\le` | less than or equal |
| ≥ | `\ge` | greater than or equal |
| ≠ | `\ne` | not equal |
| ≈ | `\approx` | approximately equal |
| ≡ | `\==` | congruence, as in `a ≡ b [MOD n]` |

### Set Operators

| Symbol | Input | Meaning |
| --- | --- | --- |
| ∈ | `\in` | membership |
| ∉ | `\notin` | non-membership |
| ⊆ | `\subseteq` | subset |
| ⊂ | `\ssub` | proper subset |
| ∪ | `\union` or `\cup` | union |
| ∩ | `\inter` or `\cap` | intersection |
| ∅ | `\emptyset` | empty set |

### Other Mathematical Symbols

| Symbol | Input | Meaning |
| --- | --- | --- |
| λ | `\lambda` or `\lam` | anonymous function; `fun` is the usual form |
| ∑ | `\sum` | finite sum |
| Σ | `\Sigma` | dependent pair type |
| ∏ | `\prod` | finite product |
| ∞ | `\infty` | infinity |
| √ | `\sqrt` | square root |
| ∘ | `\circ` or `\comp` | composition of functions |
| × | `\times` | Cartesian product |
| ∣ | `\dvd` | divides (not the keyboard character `\|`) |

### Proof Symbols

| Symbol | Input | Meaning / where you see it |
| --- | --- | --- |
| ⟨ ⟩ | `\<>`, or `\<` and `\>` | anonymous constructor and pairs |
| ⊢ | `\vdash` or `\|-` | turnstile: separates context from goal in the Infoview |
| · | `\cdot` or `\.` | focus placeholder in tactic proofs: `· exact h` |
| ‹ › | `\f<>`, or `\f<` and `\f>` | assumption lookup: finds hypothesis P in context |
| ⁻¹ | `\inv` or `\-1` | group inverse of an element |

### Algebra and Topology

| Symbol | Input | Meaning |
| --- | --- | --- |
| ⧸ | `\quot` | quotient, as in `G ⧸ H` (not the keyboard character `/`) |
| • | `\smul` | action of a group or scalar |
| ≃ | `\equiv` or `\simeq` | equivalence of types; `≃*` is an isomorphism of groups |
| ≃ₜ | `\equiv` then `\_t` | homeomorphism |

### Greek Letters

| Symbol | Input | Symbol | Input |
| --- | --- | --- | --- |
| α | `\alpha` | β | `\beta` |
| γ | `\gamma` | δ | `\delta` |
| ε | `\epsilon` | ζ | `\zeta` |
| η | `\eta` | θ | `\theta` |
| μ | `\mu` | ν | `\nu` |
| ξ | `\xi` | ρ | `\rho` |
| σ | `\sigma` | τ | `\tau` |
| φ | `\phi` | ψ | `\psi` |
| ω | `\omega` | Ω | `\Omega` |

### Arrows

| Symbol | Input | Meaning |
| --- | --- | --- |
| → | `\to` or `\r` | right arrow |
| ← | `\leftarrow` or `\l` | left arrow |
| ↔ | `\leftrightarrow` or `\lr` | bidirectional arrow |
| ⇒ | `\Rightarrow` or `\=>` | double right arrow |
| ⇐ | `\Leftarrow` or `\l=` | double left arrow |

## Practical Examples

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
theorem example3 (x : ℕ) : x ∈ ({1, 2, 3} : Set ℕ) ∨ x ∉ ({1, 2, 3} : Set ℕ) :=
  Classical.em _

-- Example 4: Greek letters as type variables
theorem example4 : ∀ (α : Type) (a b : α), a = b → b = a := by
  intro α a b h
  exact h.symm
```

## Notes

**Core vs Mathlib**: `ℕ`, `ℤ`, `ℚ` and all logical symbols are available in core Lean, without Mathlib. `ℝ` and `ℂ` require Mathlib.

**Unicode is syntactic sugar**: the following are exact aliases:

| Unicode | ASCII equivalent |
| --- | --- |
| `ℕ` | `Nat` |
| `→` | function arrow in types |
| `∀` | `forall` |
| `∃` | `exists` |

You can always fall back to the ASCII form if you prefer.

## Tips

- Type `\` and wait for the autocomplete menu to browse all available symbols
- Press `Ctrl+Space` to trigger completion suggestions
- Many symbols have short aliases (e.g. `\r` for `→`, `\N` for `ℕ`)
