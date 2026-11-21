module

public import LeanQEDiary.Algebra.Actions
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Covering Maps and Monodromy

A covering map `p : E → X` induces an injection on fundamental groups. Lifting loops makes
`π₁(X, p e)` act on the fiber over `p e`; the stabilizer of `e` is the image of `π₁(E, e)`. When
`E` is path-connected the action is transitive, so the number of sheets is the index of that image.
-/

@[expose] public section

namespace CoveringMaps

open MulAction

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- The homomorphism `π₁(E, e) → π₁(X, p e)`. -/
noncomputable def induced (cov : IsCoveringMap p) (e : E) :
    FundamentalGroup E e →* FundamentalGroup X (p e) :=
  FundamentalGroup.map ⟨p, cov.continuous⟩ e

/-- A homotopy between projected loops lifts to a homotopy between the loops. -/
theorem induced_injective (cov : IsCoveringMap p) (e : E) :
    Function.Injective (induced cov e) := by
  rintro ⟨γ⟩ ⟨δ⟩ h
  exact congrArg _ (cov.injective_path_homotopic_map e e (congrArg (·.asHom) h))

/-- A loop fixes `e` exactly when its lift starting at `e` is a loop. -/
theorem stabilizer_eq_range (cov : IsCoveringMap p) (e : E) :
    letI := cov.fundamentalGroupMulAction (p e)
    stabilizer (FundamentalGroup X (p e)) (⟨e, rfl⟩ : p ⁻¹' {p e}) = (induced cov e).range := by
  let _ := cov.fundamentalGroupMulAction (p e)
  ext ⟨γ⟩
  change Path.Homotopic.Quotient (p e) (p e) at γ
  constructor
  · intro h
    have hend : cov.monodromy γ ⟨e, rfl⟩ = ⟨e, rfl⟩ := h
    let Γ : Path.Homotopic.Quotient e e :=
      (cov.liftPathQuotient γ ⟨e, rfl⟩).cast rfl (congrArg Subtype.val hend).symm
    have hΓ : Γ.map ⟨p, cov.continuous⟩ = γ := by
      rw [Path.Homotopic.Quotient.map_cast, cov.map_liftPathQuotient]
      exact (Path.Homotopic.Quotient.cast_cast ..).trans (Path.Homotopic.Quotient.cast_rfl_rfl γ)
    exact ⟨.of Γ, congrArg _ hΓ⟩
  · rintro ⟨⟨δ⟩, hδ⟩
    rw [← hδ]
    exact cov.monodromy_map δ

/-- If `E` is path-connected, projecting a path from `e` to `e'` gives a loop that moves `e` to
`e'`. -/
theorem orbit_eq_univ [PathConnectedSpace E] (cov : IsCoveringMap p) (e : E) :
    letI := cov.fundamentalGroupMulAction (p e)
    orbit (FundamentalGroup X (p e)) (⟨e, rfl⟩ : p ⁻¹' {p e}) = Set.univ := by
  let _ := cov.fundamentalGroupMulAction (p e)
  refine Set.eq_univ_of_forall fun ⟨e', he'⟩ => ?_
  let Γ : Path.Homotopic.Quotient e e' := .mk (PathConnectedSpace.somePath e e')
  let γ : Path.Homotopic.Quotient (p e) (p e) :=
    (Γ.map ⟨p, cov.continuous⟩).cast rfl (Eq.symm he')
  have hγ : cov.monodromy γ ⟨e, rfl⟩ = ⟨e', he'⟩ :=
    cov.monodromy_eq_of_map_eq Γ ((Path.Homotopic.Quotient.cast_cast ..).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm
  exact ⟨.of γ, hγ⟩

/-- The number of sheets of a path-connected covering is the index of `π₁(E, e)` in
`π₁(X, p e)`. -/
theorem card_fiber_eq_index [PathConnectedSpace E] (cov : IsCoveringMap p) (e : E) :
    Nat.card (p ⁻¹' {p e}) = (induced cov e).range.index := by
  let _ := cov.fundamentalGroupMulAction (p e)
  rw [← stabilizer_eq_range, Subgroup.index,
    Nat.card_congr (Equiv.ofBijective _ (GroupActions.cosetToOrbit_bijective _)), orbit_eq_univ,
    Nat.card_congr (Equiv.Set.univ _)]

end CoveringMaps
