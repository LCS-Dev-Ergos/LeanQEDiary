module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Group Actions

The orbit of a point corresponds to the cosets of its stabilizer. Combined with Lagrange's theorem
this counts orbits; for a covering map, it describes the action of the fundamental group on a fiber.

Cardinalities use `Nat.card`, which is `0` on infinite types, so no finiteness is assumed.
-/

@[expose] public section

namespace GroupActions

open MulAction

variable {G X : Type*} [Group G]

/-- **Lagrange's theorem**: `G` is a disjoint union of cosets of `H`, each in bijection with `H`. -/
theorem card_eq_card_quotient_mul_card (H : Subgroup G) :
    Nat.card G = Nat.card (G ⧸ H) * Nat.card H := by
  rw [Nat.card_congr Subgroup.groupEquivQuotientProdSubgroup, Nat.card_prod]

theorem card_subgroup_dvd (H : Subgroup G) : Nat.card H ∣ Nat.card G :=
  Dvd.intro_left _ (card_eq_card_quotient_mul_card H).symm

variable [MulAction G X]

/-- Two elements move `x` to the same point exactly when they lie in the same left coset of the
stabilizer. -/
theorem smul_eq_smul_iff (a b : G) (x : X) : a • x = b • x ↔ a⁻¹ * b ∈ stabilizer G x := by
  rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-- The map `g ↦ g • x`, defined on cosets of the stabilizer. -/
def cosetToOrbit (x : X) : G ⧸ stabilizer G x → orbit G x :=
  Quotient.lift (fun g => ⟨g • x, g, rfl⟩) fun a b hab =>
    Subtype.ext ((smul_eq_smul_iff a b x).mpr (QuotientGroup.leftRel_apply.mp hab))

theorem cosetToOrbit_bijective (x : X) : Function.Bijective (cosetToOrbit (G := G) x) := by
  constructor
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact QuotientGroup.eq.mpr ((smul_eq_smul_iff a b x).mp (congrArg Subtype.val hab))
  · rintro ⟨_, g, rfl⟩
    exact ⟨g, rfl⟩

/-- **Orbit-stabilizer theorem**. -/
theorem card_orbit_mul_card_stabilizer (x : X) :
    Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (cosetToOrbit_bijective x)),
    ← card_eq_card_quotient_mul_card]

end GroupActions
