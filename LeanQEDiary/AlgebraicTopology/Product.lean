module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Product

/-!
# The Fundamental Group of a Product

A loop in `X × Y` is a pair of loops, and the same holds for homotopies. Hence
`π₁(X × Y, (x, y)) ≃* π₁(X, x) × π₁(Y, y)`.

Mathlib states this for fundamental groupoids, as `FundamentalGroupoidFunctor.prodIso`.
-/

@[expose] public section

namespace ProductGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The isomorphism given by the two projections. -/
noncomputable def mulEquivProd (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun := (FundamentalGroup.map ContinuousMap.fst (x, y)).prod
    (FundamentalGroup.map ContinuousMap.snd (x, y))
  invFun p := .of (Path.Homotopic.prod p.1.asHom p.2.asHom)
  left_inv := by
    rintro ⟨⟨γ⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨⟨γ⟩⟩, ⟨⟨δ⟩⟩⟩
    rfl
  map_mul' := map_mul _

end ProductGroup
