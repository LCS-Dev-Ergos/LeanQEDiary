module

/-!
# Structural Induction

Every inductive type has an induction principle with one case per constructor and one hypothesis
per recursive argument. Induction on `ℕ` is the instance for `zero` and `succ`; this file applies
the same idea to lists and binary trees, using core Lean only.
-/

@[expose] public section

namespace StructuralInduction

section Lists

variable {α : Type _}

theorem length_append (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => rw [List.nil_append, List.length_nil, Nat.zero_add]
  | cons x xs ih => rw [List.cons_append, List.length_cons, ih, List.length_cons, Nat.add_right_comm]

theorem reverse_append (xs ys : List α) : (xs ++ ys).reverse = ys.reverse ++ xs.reverse := by
  induction xs with
  | nil => rw [List.nil_append, List.reverse_nil, List.append_nil]
  | cons x xs ih =>
    rw [List.cons_append, List.reverse_cons, ih, List.reverse_cons, List.append_assoc]

/-- Reversal is an involution. The inductive step needs `reverse_append`. -/
theorem reverse_reverse (xs : List α) : xs.reverse.reverse = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, reverse_append, ih]
    rfl

end Lists

/-- Binary trees with values at the internal nodes. -/
inductive Tree (α : Type _) where
  | leaf : Tree α
  | node (left : Tree α) (value : α) (right : Tree α) : Tree α

namespace Tree

variable {α : Type _}

/-- The number of leaves. -/
def leaves : Tree α → Nat
  | leaf => 1
  | node l _ r => l.leaves + r.leaves

/-- The number of internal nodes. -/
def nodes : Tree α → Nat
  | leaf => 0
  | node l _ r => l.nodes + r.nodes + 1

/-- The tree with left and right exchanged at every node. -/
def mirror : Tree α → Tree α
  | leaf => leaf
  | node l a r => node r.mirror a l.mirror

/-- A binary tree has one more leaf than internal nodes. There are two induction hypotheses, one
for each subtree. -/
theorem leaves_eq_nodes_add_one (t : Tree α) : t.leaves = t.nodes + 1 := by
  induction t with
  | leaf => rfl
  | node l a r ihl ihr =>
    rw [leaves, nodes, ihl, ihr]
    exact Nat.add_add_add_comm ..

theorem mirror_mirror (t : Tree α) : t.mirror.mirror = t := by
  induction t with
  | leaf => rfl
  | node l a r ihl ihr => rw [mirror, mirror, ihl, ihr]

end Tree

end StructuralInduction
