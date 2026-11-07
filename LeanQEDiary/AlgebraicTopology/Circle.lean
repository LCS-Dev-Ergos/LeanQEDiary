module

public import LeanQEDiary.AlgebraicTopology.FundamentalGroup
public import LeanQEDiary.AlgebraicTopology.Product
public import LeanQEDiary.Topology.Circle
public import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# The Circle and the Torus

Mathlib proves that `π₁(ℝ ⧸ ℤ) ≃* ℤ` by lifting loops along the covering `ℝ → ℝ ⧸ ℤ`; the
isomorphism is the winding number. This file transports the result to the unit circle in `ℂ` and
derives that the circle is neither simply connected nor contractible, and that the fundamental
group of the torus is `ℤ × ℤ`.

The group `ℤ` appears as `Multiplicative ℤ` because fundamental groups are written
multiplicatively.
-/

@[expose] public section

namespace CircleGroup

/-- The fundamental group of the unit circle is infinite cyclic. -/
noncomputable def mulEquivInt (x : AddCircle (1 : ℝ)) :
    FundamentalGroup Circle (CircleQuotient.homeomorphCircle x) ≃* Multiplicative ℤ :=
  (InducedMaps.mulEquivOfHomeomorph CircleQuotient.homeomorphCircle x).symm.trans
    (AddCircle.windingNumberIso x)

theorem not_simplyConnectedSpace : ¬ SimplyConnectedSpace Circle := fun _ =>
  not_subsingleton (Multiplicative ℤ) (mulEquivInt 0).symm.toEquiv.subsingleton

theorem not_contractibleSpace : ¬ ContractibleSpace Circle := fun _ =>
  not_simplyConnectedSpace inferInstance

/-- The fundamental group of the torus is free abelian of rank two. -/
noncomputable def torusMulEquiv (x y : AddCircle (1 : ℝ)) :
    FundamentalGroup (Circle × Circle)
      (CircleQuotient.homeomorphCircle x, CircleQuotient.homeomorphCircle y) ≃*
      Multiplicative ℤ × Multiplicative ℤ :=
  (ProductGroup.mulEquivProd _ _).trans ((mulEquivInt x).prodCongr (mulEquivInt y))

end CircleGroup
