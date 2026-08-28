module

public import LeanQEDiary.Topology.Continuity
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Connectedness as an Invariant

Removing a point disconnects the line but not the plane, so `ℝ` and `ℝ × ℝ` are not homeomorphic.
The fundamental group refines this strategy: compare spaces through an invariant.
-/

@[expose] public section

namespace Connectedness

open Set

/-- A path-connected space is connected: any two points lie in the image of a path. -/
theorem connectedSpace_of_pathConnectedSpace (X : Type*) [TopologicalSpace X]
    [PathConnectedSpace X] : ConnectedSpace X where
  isPreconnected_univ := isPreconnected_of_forall_pair fun x _ y _ =>
    let γ := PathConnectedSpace.somePath x y
    ⟨γ '' univ, subset_univ _, ⟨0, trivial, γ.source⟩, ⟨1, trivial, γ.target⟩,
      ContinuousImages.isPreconnected_image isPreconnected_univ γ.continuous⟩
  toNonempty := PathConnectedSpace.nonempty

/-- The half-lines on either side of `a` separate `ℝ \ {a}`. -/
theorem not_isPreconnected_compl_singleton (a : ℝ) : ¬ IsPreconnected ({a}ᶜ : Set ℝ) := by
  intro h
  obtain ⟨x, -, hlt, hgt⟩ := h (Iio a) (Ioi a) isOpen_Iio isOpen_Ioi
    (fun x hx => lt_or_gt_of_ne hx) ⟨a - 1, by simp, by simp⟩ ⟨a + 1, by simp, by simp⟩
  exact lt_asymm (mem_Iio.mp hlt) (mem_Ioi.mp hgt)

theorem isPreconnected_compl_singleton_plane (p : ℝ × ℝ) :
    IsPreconnected ({p}ᶜ : Set (ℝ × ℝ)) := by
  refine (isConnected_compl_singleton_of_one_lt_rank ?_ p).isPreconnected
  rw [rank_prod', Module.rank_self]
  norm_num

/-- The line and the plane are not homeomorphic. -/
theorem isEmpty_homeomorph_line_plane : IsEmpty (ℝ ≃ₜ ℝ × ℝ) := by
  refine ⟨fun e => not_isPreconnected_compl_singleton (e.symm 0) ?_⟩
  rw [← image_singleton, ← image_compl_eq e.symm.bijective]
  exact ContinuousImages.isPreconnected_image (isPreconnected_compl_singleton_plane 0)
    e.symm.continuous

end Connectedness
