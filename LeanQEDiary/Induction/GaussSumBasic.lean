module

/-!
# Gauss's Sum Formula Without Mathlib

The result of `LeanQEDiary.Induction.GaussSum`, proved with core Lean only: each algebraic step
that `ring` would close is justified by an explicit `Nat` lemma.
-/

@[expose] public section

namespace GaussSumBasic

/-- The sum `1 + 2 + ⋯ + n`. -/
def sum : Nat → Nat
  | 0 => 0
  | n + 1 => sum n + (n + 1)

theorem sum_zero : sum 0 = 0 := rfl

theorem sum_succ (n : Nat) : sum (n + 1) = sum n + (n + 1) := rfl

/-- **Gauss's formula**, by induction on `n`. -/
theorem sum_formula (n : Nat) : 2 * sum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc 2 * sum (k + 1)
        = 2 * (sum k + (k + 1))     := by rw [sum_succ]
      _ = 2 * sum k + 2 * (k + 1)   := Nat.mul_add 2 (sum k) (k + 1)
      _ = k * (k + 1) + 2 * (k + 1) := by rw [ih]
      _ = (k + 2) * (k + 1)         := by rw [← Nat.add_mul]
      _ = (k + 1) * (k + 2)         := Nat.mul_comm (k + 2) (k + 1)

example : 2 * sum 5 = 5 * 6 := rfl
example : 2 * sum 10 = 10 * 11 := rfl

theorem sum_le_succ (n : Nat) : sum n ≤ sum (n + 1) := by
  rw [sum_succ]
  exact Nat.le_add_right (sum n) (n + 1)

theorem sum_pos (n : Nat) (hn : n > 0) : sum n > 0 := by
  cases n with
  | zero => contradiction
  | succ k =>
    rw [sum_succ]
    exact Nat.add_pos_right (sum k) k.succ_pos

/-- `a ≠ b` unfolds to `a = b → False`, so the proof introduces the equality as a hypothesis. -/
theorem sum_ne_zero (n : Nat) (hn : n > 0) : sum n ≠ 0 := by
  intro h
  have hpos : sum n > 0 := sum_pos n hn
  rw [h] at hpos
  exact Nat.lt_irrefl 0 hpos

end GaussSumBasic
