/-
  Version WITHOUT Mathlib - much lighter!

  Proof of Gauss's Theorem using only standard Lean 4.
  This version takes only a few MB instead of 6 GB.

  MATHEMATICAL SYMBOLS - How to type them in VSCode:

  In VSCode with the Lean 4 extension, type backslash followed by the name:
  - ℕ : type \nat or \N     (set of natural numbers)
  - ∀ : type \forall or \all (for all)
  - → : type \to or \r       (implication/arrow)
  - ≤ : type \le             (less than or equal)
  - ≥ : type \ge             (greater than or equal)
  - ∈ : type \in             (membership)
  - ∉ : type \notin          (non-membership)
  - ≠ : type \ne             (not equal)
  - ∧ : type \and            (logical and)
  - ∨ : type \or             (logical or)
  - ¬ : type \not            (negation)
  - ∃ : type \exists         (there exists)
  - λ : type \lambda or \lam (lambda)

  NOTE: ℕ is just an alias for Nat, they are the same type!
-/

namespace GaussSumBasic

/-- Function that computes the sum of the first n natural numbers -/
def sum : Nat → Nat
  | 0 => 0
  | n + 1 => sum n + (n + 1)

/-- Basic properties -/
theorem sum_zero : sum 0 = 0 := rfl

theorem sum_succ (n : Nat) : sum (n + 1) = sum n + (n + 1) := rfl

/--
  Gauss's theorem: 2 * sum n = n * (n + 1)
  Proof by induction WITHOUT advanced tactics
-/
theorem sum_formula (n : Nat) : 2 * sum n = n * (n + 1) := by
  induction n with
  | zero =>
    -- Base case: 2 * 0 = 0 * 1
    rfl
  | succ k ih =>
    -- Inductive step
    -- Goal:  2 * sum (k + 1) = (k + 1) * (k + 2)
    -- Known: 2 * sum k = k * (k + 1)  [ih]

    -- Expand sum (k + 1)
    have h1 : sum (k + 1) = sum k + (k + 1) := sum_succ k

    calc 2 * sum (k + 1)
        = 2 * (sum k + (k + 1))     := by rw [h1]
      _ = 2 * sum k + 2 * (k + 1)   := Nat.mul_add 2 (sum k) (k + 1)
      _ = k * (k + 1) + 2 * (k + 1) := by rw [ih]
      _ = (k + 2) * (k + 1)         := by
          -- Factor: a * c + b * c = (a + b) * c
          rw [← Nat.add_mul]
      _ = (k + 1) * (k + 2)         := Nat.mul_comm (k + 2) (k + 1)

/-- Verification with concrete computations -/
example : 2 * sum 5 = 5 * 6 := rfl
example : 2 * sum 10 = 10 * 11 := rfl

/-- Property: sum is non-decreasing -/
theorem sum_le_succ (n : Nat) : sum n ≤ sum (n + 1) := by
  rw [sum_succ]
  exact Nat.le_add_right (sum n) (n + 1)

-- Examples using mathematical symbols
section SymbolExamples

/-- Universal quantifier ∀ (type \all) -/
theorem forall_example : ∀ n : Nat, sum n ≤ sum (n + 1) := by
  intro n
  exact sum_le_succ n

/-- Arrow -> (type \to) is used for implications -/
theorem implication_example : ∀ n : Nat, n > 0 → sum n > 0 := by
  intro n hn
  cases n with
  | zero => contradiction
  | succ k =>
    rw [sum_succ]
    exact Nat.add_pos_right (sum k) (Nat.succ_pos k)

/-- Not equal ≠ (type \ne) -/
theorem ne_example : ∀ n : Nat, n > 0 → sum n ≠ 0 := by
  intro n hn h
  have : sum n > 0 := implication_example n hn
  rw [h] at this
  exact Nat.lt_irrefl 0 this

end SymbolExamples

end GaussSumBasic
