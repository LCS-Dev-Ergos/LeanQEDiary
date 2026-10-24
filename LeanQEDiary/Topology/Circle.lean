module

public import LeanQEDiary.Topology.Continuity
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The Circle as a Quotient

The map `t ↦ exp (2πit)` identifies `ℝ ⧸ ℤ` with the unit circle in `ℂ`. The quotient is compact
and the circle is Hausdorff, so it suffices to check that the induced map is a continuous bijection.

Mathlib provides this homeomorphism, for any nonzero period, as `AddCircle.homeomorphCircle`.
-/

@[expose] public section

namespace CircleQuotient

open Real

/-- The map `t ↦ exp (2πit)`, which wraps the line around the circle. -/
noncomputable def wrap (t : ℝ) : Circle := Circle.exp (2 * π * t)

theorem continuous_wrap : Continuous wrap := by
  unfold wrap
  fun_prop

theorem wrap_eq_wrap_iff (s t : ℝ) : wrap s = wrap t ↔ ∃ n : ℤ, s = t + n := by
  rw [wrap, wrap, Circle.exp_eq_exp]
  refine exists_congr fun n => ?_
  rw [show 2 * π * t + n * (2 * π) = 2 * π * (t + n) by ring]
  exact mul_right_inj' two_pi_pos.ne'

theorem wrap_surjective : Function.Surjective wrap := by
  intro z
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  rw [wrap, mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]

/-- Two real numbers have the same class in `ℝ ⧸ ℤ` exactly when they differ by an integer. -/
theorem coe_eq_coe_iff (s t : ℝ) : (s : AddCircle (1 : ℝ)) = t ↔ ∃ n : ℤ, s = t + n := by
  rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_one]
  constructor <;> intro h <;> linarith

/-- The map induced by `wrap` on `ℝ ⧸ ℤ`. -/
noncomputable def ofQuotient : AddCircle (1 : ℝ) → Circle :=
  Quotient.lift wrap fun s t hst =>
    (wrap_eq_wrap_iff s t).mpr ((coe_eq_coe_iff s t).mp (Quotient.sound hst))

theorem continuous_ofQuotient : Continuous ofQuotient :=
  continuous_wrap.quotient_lift _

theorem ofQuotient_bijective : Function.Bijective ofQuotient := by
  constructor
  · rintro ⟨s⟩ ⟨t⟩ hst
    exact (coe_eq_coe_iff s t).mpr ((wrap_eq_wrap_iff s t).mp hst)
  · intro z
    obtain ⟨t, rfl⟩ := wrap_surjective z
    exact ⟨t, rfl⟩

/-- `ℝ ⧸ ℤ` is homeomorphic to the unit circle. -/
noncomputable def homeomorphCircle : AddCircle (1 : ℝ) ≃ₜ Circle :=
  ContinuousImages.homeomorphOfCompactHausdorff (Equiv.ofBijective _ ofQuotient_bijective)
    continuous_ofQuotient

end CircleQuotient
