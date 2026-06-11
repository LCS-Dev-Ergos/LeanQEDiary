module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Introduction to Groups

Basic consequences of the group axioms through Mathlib's `Group` and `AddCommGroup` type classes,
with concrete computations in `ℤ` and `ZMod n`.
-/

@[expose] public section

namespace AlgebraGroups

section BasicProperties

variable {G : Type*} [Group G]

/-- A left identity is the identity. -/
theorem identity_unique (e : G) (h : ∀ a : G, e * a = a) : e = 1 := by
  simpa using h 1

theorem double_inv (a : G) : (a⁻¹)⁻¹ = a :=
  inv_inv a

theorem left_cancel {a b c : G} (h : a * b = a * c) : b = c :=
  mul_left_cancel h

theorem right_cancel {a b c : G} (h : b * a = c * a) : b = c :=
  mul_right_cancel h

/-- Inversion reverses products. -/
theorem inv_of_product (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  mul_inv_rev a b

/-- Conjugation by `a` preserves products. -/
example (a b c : G) : a * (b * c) * a⁻¹ = (a * b * a⁻¹) * (a * c * a⁻¹) := by group

end BasicProperties

section IntegerGroup

example (n : ℤ) : n + (-n) = 0 := by ring

example (m n : ℤ) : m + n = n + m := by ring

example : (7 : ℤ) + (-3) = 4 := by norm_num
example : (-5 : ℤ) + 5 = 0 := by norm_num
example : (0 : ℤ) + 42 = 42 := by norm_num

end IntegerGroup

section ModularArithmetic

example : (3 : ZMod 5) + 4 = 2 := by decide

example : (3 : ZMod 5) * 4 = 2 := by decide

/-- Every nonzero element of `ℤ/5ℤ` is invertible, as expected for a prime modulus. -/
example : ∀ a : ZMod 5, a ≠ 0 → ∃ b, a * b = 1 := by decide

/-- `ℤ/4ℤ` is not a field: `2` has no multiplicative inverse. -/
example : ∀ k : ZMod 4, (2 : ZMod 4) * k ≠ 1 := by decide

end ModularArithmetic

section AbelianGroups

variable {A : Type*} [AddCommGroup A]

theorem comm (a b : A) : a + b = b + a :=
  add_comm a b

example (a b : A) : a - b = a + (-b) :=
  sub_eq_add_neg a b

theorem neg_neg_eq (a : A) : -(-a) = a :=
  neg_neg a

/-- Additive counterpart of `inv_of_product`. -/
theorem neg_of_sum (a b : A) : -(a + b) = -b + -a :=
  neg_add_rev a b

end AbelianGroups

end AlgebraGroups
