module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Maps Induced on the Fundamental Group

A continuous map `f` with `f x = y` induces a homomorphism `π₁(X, x) → π₁(Y, y)`, which Mathlib
calls `FundamentalGroup.mapOfEq`. This file proves that the construction is functorial. It follows
that homeomorphic spaces have isomorphic fundamental groups, and that a retract includes
injectively on `π₁`.
-/

@[expose] public section

namespace InducedMaps

open FundamentalGroup

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem mapOfEq_id {x : X} (p : FundamentalGroup X x) :
    mapOfEq (ContinuousMap.id X) rfl p = p := by
  obtain ⟨⟨γ⟩⟩ := p
  rw [mapOfEq_apply]
  rfl

theorem mapOfEq_comp (g : C(Y, Z)) (f : C(X, Y)) {x : X} {y : Y} {z : Z} (hf : f x = y)
    (hg : g y = z) (p : FundamentalGroup X x) :
    mapOfEq (g.comp f) ((congrArg g hf).trans hg) p = mapOfEq g hg (mapOfEq f hf p) := by
  subst hf hg
  obtain ⟨⟨γ⟩⟩ := p
  rw [mapOfEq_apply, mapOfEq_apply, mapOfEq_apply]
  rfl

/-- If `r ∘ i = id`, then `r` undoes on loops what `i` does. -/
theorem mapOfEq_leftInverse {i : C(X, Y)} {r : C(Y, X)} (h : r.comp i = ContinuousMap.id X)
    {x : X} {y : Y} (hi : i x = y) (hr : r y = x) :
    Function.LeftInverse (mapOfEq r hr) (mapOfEq i hi) := by
  intro p
  rw [← mapOfEq_comp r i hi hr]
  simp only [h]
  exact mapOfEq_id p

/-- The inclusion of a retract is injective on fundamental groups. -/
theorem mapOfEq_injective_of_retraction {i : C(X, Y)} {r : C(Y, X)}
    (h : r.comp i = ContinuousMap.id X) (x : X) :
    Function.Injective (mapOfEq i (rfl : i x = i x)) :=
  (mapOfEq_leftInverse h rfl (DFunLike.congr_fun h x)).injective

/-- A homeomorphism induces an isomorphism of fundamental groups. -/
noncomputable def mulEquivOfHomeomorph (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := mapOfEq ⟨e, e.continuous⟩ rfl
  invFun := mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x)
  left_inv := mapOfEq_leftInverse (by ext; simp) _ _
  right_inv := mapOfEq_leftInverse (by ext; simp) _ _
  map_mul' := map_mul _

end InducedMaps
