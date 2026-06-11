module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic

/-!
# Gauss's Sum Formula

The sum of the first `n` positive integers, defined by recursion, satisfies
`2 * sum n = n * (n + 1)`. Stating the formula without division keeps the proof inside `ℕ`.

`LeanQEDiary.Induction.GaussSumBasic` proves the same result without Mathlib.
-/

@[expose] public section

namespace GaussSum

/-- The sum `1 + 2 + ⋯ + n`. -/
def sum : ℕ → ℕ
  | 0 => 0
  | n + 1 => sum n + (n + 1)

example : sum 5 = 15 := rfl
example : sum 10 = 55 := rfl

lemma sum_zero : sum 0 = 0 := rfl

lemma sum_succ (n : ℕ) : sum (n + 1) = sum n + (n + 1) := rfl

/-- **Gauss's formula**, by induction on `n`. -/
theorem sum_formula (n : ℕ) : 2 * sum n = n * (n + 1) := by
  induction n with
  | zero => simp [sum]
  | succ k ih =>
    calc 2 * sum (k + 1)
        = 2 * (sum k + (k + 1))     := by rw [sum_succ]
      _ = 2 * sum k + 2 * (k + 1)   := by ring
      _ = k * (k + 1) + 2 * (k + 1) := by rw [ih]
      _ = (k + 1) * (k + 2)         := by ring

/-- `sum` is monotone, by induction on the proof of `n ≤ m`. -/
theorem sum_monotone (n m : ℕ) (h : n ≤ m) : sum n ≤ sum m := by
  induction h with
  | refl => rfl
  | step _ ih =>
    calc sum n ≤ sum _ := ih
      _ ≤ sum _ + (_ + 1) := Nat.le_add_right _ _
      _ = sum (_ + 1) := by rw [sum_succ]

theorem sum_pos (n : ℕ) (h : 0 < n) : 0 < sum n := by
  cases n with
  | zero => contradiction
  | succ k =>
    rw [sum_succ]
    exact Nat.add_pos_right _ k.succ_pos

end GaussSum
