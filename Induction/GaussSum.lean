/-
  Proof of Gauss's Theorem for the sum of the first n natural numbers

  Theorem: ∑(i=1 to n) i = n(n+1)/2

  This file proves the theorem using induction on natural numbers
  and illustrates the main constructs of Lean 4.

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

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

namespace GaussSum

/-- Function that computes the sum of the first n natural numbers -/
def sum : ℕ → ℕ
  | 0 => 0
  | n + 1 => sum n + (n + 1)

/-- Computation examples - verifies that the function computes correctly -/
example : sum 5 = 15 := rfl
example : sum 10 = 55 := rfl

/-- Auxiliary lemma: basic property of sum -/
lemma sum_zero : sum 0 = 0 := by
  rfl

lemma sum_succ (n : Nat) : sum (n + 1) = sum n + (n + 1) := by
  rfl

/--
  Main theorem: the sum of the first n natural numbers
  equals n(n+1)/2

  Proof by induction on natural numbers using calc blocks
-/
theorem sum_formula (n : ℕ) : 2 * sum n = n * (n + 1) := by
  induction n with
  | zero =>
    -- Base case: n = 0
    -- We need to show: 2 * sum 0 = 0 * (0 + 1)
    simp [sum]

  | succ k ih =>
    -- Inductive step: assume true for k, prove for k + 1
    -- Induction hypothesis (IH): 2 * sum k = k * (k + 1)
    -- Goal: 2 * sum (k + 1) = (k + 1) * (k + 2)

    -- Use a calc block to show the proof step by step
    calc 2 * sum (k + 1)
        = 2 * (sum k + (k + 1))     := by rw [sum_succ]
      _ = 2 * sum k + 2 * (k + 1)   := by ring
      _ = k * (k + 1) + 2 * (k + 1) := by rw [ih]
      _ = (k + 2) * (k + 1)         := by ring
      _ = (k + 1) * (k + 2)         := by ring

/-- Property: sum is monotonically increasing -/
theorem sum_monotone (n m : ℕ) (h : n ≤ m) : sum n ≤ sum m := by
  induction h with
  | refl =>
    -- Reflexive case: n = m
    rfl
  | step _ ih =>
    -- Step case: if n ≤ m then n ≤ m + 1
    calc sum n ≤ sum _ := ih
      _ ≤ sum _ + (_ + 1) := Nat.le_add_right _ _
      _ = sum (_ + 1) := by rw [sum_succ]

/-- Property: sum is always positive for n > 0 -/
theorem sum_pos (n : ℕ) (h : 0 < n) : 0 < sum n := by
  cases n with
  | zero =>
    -- Impossible case: 0 < 0
    contradiction
  | succ k =>
    -- Case n = k + 1
    rw [sum_succ]
    apply Nat.add_pos_right
    exact Nat.succ_pos k

/-- Lemma: 2 * sum n equals n * (n + 1) -/
lemma sum_mul_two (n : ℕ) : 2 * sum n = n * (n + 1) :=
  sum_formula n

/-- Gauss's formula -/
theorem gauss_formula (n : ℕ) : 2 * sum n = n * (n + 1) := by
  exact sum_formula n

/-- Verification of the theorem on concrete cases -/
example : 2 * sum 0 = 0 * (0 + 1) := by simp [sum]
example : 2 * sum 1 = 1 * (1 + 1) := by norm_num [sum]
example : 2 * sum 5 = 5 * (5 + 1) := by norm_num [sum]

end GaussSum
