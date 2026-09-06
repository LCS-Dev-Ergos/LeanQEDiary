module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Homotopy and Contractibility

In a convex set every map can be deformed to a constant along straight segments. Convex sets are
therefore contractible, and contractible spaces are simply connected.
-/

@[expose] public section

namespace HomotopyBasics

open scoped unitInterval

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {s : Set E}

/-- The straight-line homotopy `(t, x) ↦ (1 - t) • x + t • x₀` from the identity of a convex set to
a constant map. -/
def straightLine (hs : Convex ℝ s) (x₀ : s) :
    (ContinuousMap.id s).Homotopy (ContinuousMap.const s x₀) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (p.2 : E) + (p.1 : ℝ) • (x₀ : E),
    hs p.2.2 x₀.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by ext; simp
  map_one_left x := by ext; simp

theorem contractibleSpace_of_convex (hs : Convex ℝ s) (hne : s.Nonempty) : ContractibleSpace s := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact (contractible_iff_id_nullhomotopic s).mpr ⟨⟨x₀, hx₀⟩, ⟨straightLine hs ⟨x₀, hx₀⟩⟩⟩

/-- Simple connectedness is invariant under homotopy equivalence, and a contractible space is
homotopy equivalent to a point. -/
theorem simplyConnectedSpace_of_contractible (X : Type*) [TopologicalSpace X]
    [ContractibleSpace X] : SimplyConnectedSpace X :=
  SimplyConnectedSpace.ofContractible X

/-- The closed disk is simply connected. -/
theorem simplyConnectedSpace_closedDisk :
    SimplyConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
  have := contractibleSpace_of_convex (convex_closedBall (0 : ℂ) 1) ⟨0, by simp⟩
  simplyConnectedSpace_of_contractible _

end HomotopyBasics
