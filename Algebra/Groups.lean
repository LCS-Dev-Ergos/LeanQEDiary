/-
  Introduction to Group Theory in Lean 4

  A group is a set G with a binary operation * satisfying:
    1. Associativity : (a * b) * c = a * (b * c)
    2. Identity      : ∃ e, e * a = a * e = a
    3. Inverses      : ∀ a, ∃ a⁻¹, a * a⁻¹ = a⁻¹ * a = e

  This file explores the Group typeclass from Mathlib and proves
  basic properties, with concrete examples.

  Useful input shortcuts:
  - ⁻¹ : type \inv or \-1
  - · : type \cdot or \.
  - * : regular asterisk
-/

import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

namespace AlgebraGroups

-- =====---------------------------------------------------=====
-- SECTION 1: Basic properties from the Group typeclass
-- =====---------------------------------------------------=====

section BasicProperties

variable {G : Type*} [Group G]

/-- The left identity is the unique identity element -/
theorem identity_unique (e : G) (h : ∀ a : G, e * a = a) : e = 1 := by
  have h1 : e * 1 = 1 := h 1
  simpa using h1

/-- The inverse of the inverse is the element itself -/
theorem double_inv (a : G) : (a⁻¹)⁻¹ = a :=
  inv_inv a

/-- Left cancellation: if a * b = a * c then b = c -/
theorem left_cancel {a b c : G} (h : a * b = a * c) : b = c :=
  mul_left_cancel h

/-- Right cancellation: if b * a = c * a then b = c -/
theorem right_cancel {a b c : G} (h : b * a = c * a) : b = c :=
  mul_right_cancel h

/-- The inverse of a product reverses the order: (a * b)⁻¹ = b⁻¹ * a⁻¹ -/
theorem inv_of_product (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  mul_inv_rev a b

/-- Conjugation: a * b * a⁻¹ is another element of G -/
example (a b : G) : a * b * a⁻¹ ∈ (Set.univ : Set G) := Set.mem_univ _

end BasicProperties

-- =====---------------------------------------------------=====
-- SECTION 2: Integers under addition (ℤ, +)
-- =====---------------------------------------------------=====

section IntegerGroup

/-- Every integer has an additive inverse -/
example (n : ℤ) : n + (-n) = 0 := by ring

/-- ℤ is abelian: addition commutes -/
example (m n : ℤ) : m + n = n + m := by ring

/-- Concrete computations -/
example : (7 : ℤ) + (-3) = 4  := by norm_num
example : (-5 : ℤ) + 5  = 0   := by norm_num
example : (0 : ℤ) + 42  = 42  := by norm_num

end IntegerGroup

-- =====---------------------------------------------------=====
-- SECTION 3: Modular arithmetic — ZMod n
-- =====---------------------------------------------------=====

section ModularArithmetic

/-- In ℤ/5ℤ, addition wraps around: 3 + 4 ≡ 2 (mod 5) -/
example : (3 : ZMod 5) + 4 = 2 := by decide

/-- Multiplication in ℤ/5ℤ: 3 * 4 ≡ 2 (mod 5) -/
example : (3 : ZMod 5) * 4 = 2 := by decide

/-- ℤ/5ℤ is a field (5 is prime): every non-zero element is invertible -/
example : (3 : ZMod 5) * 2 = 1 := by decide  -- 3 and 2 are inverses mod 5

/-- ℤ/4ℤ is NOT a field: 2 has no multiplicative inverse -/
example : ∀ k : ZMod 4, (2 : ZMod 4) * k ≠ 1 := by decide

end ModularArithmetic

-- =====---------------------------------------------------=====
-- SECTION 4: Abelian groups
-- =====---------------------------------------------------=====

section AbelianGroups

variable {A : Type*} [AddCommGroup A]

/-- In an abelian group, addition commutes -/
theorem comm (a b : A) : a + b = b + a :=
  add_comm a b

/-- Subtraction is addition of the negation -/
example (a b : A) : a - b = a + (-b) :=
  sub_eq_add_neg a b

/-- Double negation in additive notation -/
theorem neg_neg_eq (a : A) : -(-a) = a :=
  neg_neg a

/-- The negation of a sum reverses the order -/
theorem neg_of_sum (a b : A) : -(a + b) = -b + -a := by
  rw [neg_add_rev]

end AbelianGroups

end AlgebraGroups
