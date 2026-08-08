module

public import Mathlib.Algebra.Group.Basic

/-!
# The Eckmann-Hilton Argument

Two unital operations on the same set that satisfy the interchange law are equal, commutative and
associative. On loops in a topological group, concatenation and pointwise multiplication are such a
pair, so the fundamental group is abelian.

Mathlib provides the argument in the namespace `EckmannHilton`.
-/

@[expose] public section

namespace EckmannHiltonArgument

variable {X : Type*}

/-- `e` is a two-sided unit for the operation `f`. -/
structure IsUnit (f : X → X → X) (e : X) : Prop where
  left (a : X) : f e a = a
  right (a : X) : f a e = a

/-- The interchange law between `f` and `g`. -/
def Interchange (f g : X → X → X) : Prop :=
  ∀ a b c d, f (g a b) (g c d) = g (f a c) (f b d)

variable {f g : X → X → X} {e u : X}

theorem unit_eq (hf : IsUnit f e) (hg : IsUnit g u) (h : Interchange f g) : e = u :=
  calc e = f e e := (hf.left e).symm
    _ = f (g u e) (g e u) := by rw [hg.left, hg.right]
    _ = g (f u e) (f e u) := h ..
    _ = u := by rw [hf.right, hf.left, hg.left]

theorem op_eq (hf : IsUnit f e) (hg : IsUnit g u) (h : Interchange f g) (a b : X) :
    f a b = g a b := by
  obtain rfl := unit_eq hf hg h
  calc f a b = f (g a e) (g e b) := by rw [hg.right, hg.left]
    _ = g (f a e) (f e b) := h ..
    _ = g a b := by rw [hf.right, hf.left]

theorem op_comm (hf : IsUnit f e) (hg : IsUnit g u) (h : Interchange f g) (a b : X) :
    f a b = f b a := by
  obtain rfl := unit_eq hf hg h
  calc f a b = f (g e a) (g b e) := by rw [hg.left, hg.right]
    _ = g (f e b) (f a e) := h ..
    _ = g b a := by rw [hf.left, hf.right]
    _ = f b a := (op_eq hf hg h b a).symm

theorem op_assoc (hf : IsUnit f e) (hg : IsUnit g u) (h : Interchange f g) (a b c : X) :
    f (f a b) c = f a (f b c) := by
  obtain rfl := unit_eq hf hg h
  calc f (f a b) c = f (g a b) (g e c) := by rw [op_eq hf hg h a b, hg.left]
    _ = g (f a e) (f b c) := h ..
    _ = f a (f b c) := by rw [hf.right, op_eq hf hg h a]

/-- A group whose multiplication satisfies the interchange law with itself is abelian. -/
example {G : Type*} [Group G] (h : Interchange (X := G) (· * ·) (· * ·)) (a b : G) :
    a * b = b * a :=
  have hG : IsUnit (X := G) (· * ·) 1 := ⟨one_mul, mul_one⟩
  op_comm hG hG h a b

end EckmannHiltonArgument
