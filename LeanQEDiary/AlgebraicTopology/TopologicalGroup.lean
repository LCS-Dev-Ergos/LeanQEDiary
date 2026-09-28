module

public import LeanQEDiary.Algebra.EckmannHilton
public import LeanQEDiary.AlgebraicTopology.Product
public import Mathlib.Topology.Algebra.Monoid.Defs

/-!
# The Fundamental Group of a Topological Group

Loops based at the identity of a topological group can be concatenated or multiplied pointwise. The
two operations satisfy the interchange law, so the Eckmann-Hilton argument shows that the
fundamental group is abelian. Inverses play no role: a topological monoid is enough.
-/

@[expose] public section

namespace TopologicalGroupLoops

open EckmannHiltonArgument FundamentalGroup

variable {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]

/-- Pointwise multiplication of loops, as the map induced by `G × G → G`. -/
noncomputable def pointwise (p q : FundamentalGroup G 1) : FundamentalGroup G 1 :=
  mapOfEq (⟨fun z : G × G => z.1 * z.2, continuous_mul⟩ : C(G × G, G)) (mul_one 1)
    ((ProductGroup.mulEquivProd 1 1).symm (p, q))

/-- Interchange holds because `pointwise` is a composition of homomorphisms. -/
theorem interchange : Interchange (X := FundamentalGroup G 1) (· * ·) pointwise := by
  intro a b c d
  simp only [pointwise, ← map_mul, Prod.mk_mul_mk]

theorem isUnit_pointwise : IsUnit (X := FundamentalGroup G 1) pointwise 1 where
  left := by
    rintro ⟨⟨γ⟩⟩
    rw [pointwise, mapOfEq_apply]
    refine congrArg (fun δ : Path (1 : G) 1 => fromPath (.mk δ)) ?_
    ext t
    exact one_mul (γ t)
  right := by
    rintro ⟨⟨γ⟩⟩
    rw [pointwise, mapOfEq_apply]
    refine congrArg (fun δ : Path (1 : G) 1 => fromPath (.mk δ)) ?_
    ext t
    exact mul_one (γ t)

/-- The fundamental group of a topological group, based at the identity, is abelian. -/
theorem mul_comm (p q : FundamentalGroup G 1) : p * q = q * p :=
  op_comm ⟨one_mul, mul_one⟩ isUnit_pointwise interchange p q

/-- Concatenation and pointwise multiplication give the same class. -/
theorem mul_eq_pointwise (p q : FundamentalGroup G 1) : p * q = pointwise p q :=
  op_eq ⟨one_mul, mul_one⟩ isUnit_pointwise interchange p q

end TopologicalGroupLoops
