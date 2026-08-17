module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Continuous Images

Compactness and connectedness pass to continuous images. As a consequence, a continuous bijection
from a compact space to a Hausdorff space is a homeomorphism.

Mathlib provides these results as `IsCompact.image`, `IsPreconnected.image` and
`Continuous.homeoOfEquivCompactToT2`.
-/

@[expose] public section

namespace ContinuousImages

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}

/-- An open cover of the image pulls back to an open cover of `s`. -/
theorem isCompact_image (hs : IsCompact s) (hf : Continuous f) : IsCompact (f '' s) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcover
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun i => f ⁻¹' U i) (fun i => (hU i).preimage hf)
    (by rwa [← Set.preimage_iUnion, ← Set.image_subset_iff])
  exact ⟨t, by rwa [Set.image_subset_iff, Set.preimage_iUnion₂]⟩

/-- A separation of the image pulls back to a separation of `s`. -/
theorem isPreconnected_image (hs : IsPreconnected s) (hf : Continuous f) :
    IsPreconnected (f '' s) := by
  rintro u v hu hv huv ⟨_, ⟨x, hxs, rfl⟩, hxu⟩ ⟨_, ⟨y, hys, rfl⟩, hyv⟩
  obtain ⟨z, hzs, hzu, hzv⟩ := hs (f ⁻¹' u) (f ⁻¹' v) (hu.preimage hf) (hv.preimage hf)
    (fun x hx => huv ⟨x, hx, rfl⟩) ⟨x, hxs, hxu⟩ ⟨y, hys, hyv⟩
  exact ⟨f z, ⟨z, hzs, rfl⟩, hzu, hzv⟩

/-- A continuous bijection from a compact space to a Hausdorff space is a homeomorphism: closed
sets are compact, so their images are compact, hence closed. -/
def homeomorphOfCompactHausdorff [CompactSpace X] [T2Space Y] (e : X ≃ Y) (he : Continuous e) :
    X ≃ₜ Y where
  toEquiv := e
  continuous_toFun := he
  continuous_invFun := continuous_iff_isClosed.mpr fun s hs => by
    have himage : IsClosed (e '' s) := (isCompact_image hs.isCompact he).isClosed
    rwa [e.image_eq_preimage_symm] at himage

end ContinuousImages
