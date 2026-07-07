module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Group Homomorphisms

The kernel of a homomorphism is normal, it detects injectivity, and the quotient by it is the
image. Maps induced on fundamental groups are studied through these three facts.

Mathlib provides them as `MonoidHom.normal_ker`, `MonoidHom.ker_eq_bot_iff` and
`QuotientGroup.quotientKerEquivRange`.
-/

@[expose] public section

namespace GroupHomomorphisms

variable {G H : Type*} [Group G] [Group H] (φ : G →* H)

theorem ker_normal : φ.ker.Normal where
  conj_mem n hn g := by
    rw [MonoidHom.mem_ker] at hn ⊢
    rw [map_mul, map_mul, hn, mul_one, map_inv, mul_inv_cancel]

/-- A homomorphism is injective exactly when its kernel is trivial: `φ a = φ b` means that
`a * b⁻¹` lies in the kernel. -/
theorem injective_iff_ker_eq_bot : Function.Injective φ ↔ φ.ker = ⊥ := by
  constructor
  · intro hφ
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_bot]
    exact ⟨fun hg => hφ (hg.trans (map_one φ).symm), fun hg => hg ▸ map_one φ⟩
  · intro hker a b hab
    have hmem : a * b⁻¹ ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
    rw [hker, Subgroup.mem_bot] at hmem
    exact mul_inv_eq_one.mp hmem

/-- The homomorphism `G ⧸ ker φ → range φ` induced by `φ`. -/
def kerLift : G ⧸ φ.ker →* φ.range :=
  QuotientGroup.lift φ.ker φ.rangeRestrict fun _ hg => Subtype.ext hg

theorem kerLift_injective : Function.Injective (kerLift φ) :=
  (injective_iff_map_eq_one _).mpr fun x => QuotientGroup.induction_on x fun g hg =>
    (QuotientGroup.eq_one_iff g).mpr (congrArg Subtype.val hg)

theorem kerLift_surjective : Function.Surjective (kerLift φ) := by
  rintro ⟨_, g, rfl⟩
  exact ⟨g, rfl⟩

/-- **First isomorphism theorem**: `G ⧸ ker φ ≃* range φ`. -/
noncomputable def quotientKerEquivRange : G ⧸ φ.ker ≃* φ.range :=
  MulEquiv.ofBijective (kerLift φ) ⟨kerLift_injective φ, kerLift_surjective φ⟩

end GroupHomomorphisms
