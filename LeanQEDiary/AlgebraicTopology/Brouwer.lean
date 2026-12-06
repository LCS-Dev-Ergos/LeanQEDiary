module

public import LeanQEDiary.AlgebraicTopology.Circle
public import LeanQEDiary.Topology.Homotopy
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Brouwer's Fixed Point Theorem in Dimension Two

The circle is not a retract of the closed disk, because `π₁` of the circle would then embed in the
trivial group. If a continuous map `f` of the disk had no fixed point, following the ray from `f x`
through `x` until it leaves the disk would define such a retraction.
-/

@[expose] public section

namespace Brouwer

open scoped RealInnerProductSpace

/-- The closed unit disk in `ℂ`. -/
abbrev Disk : Type := Metric.closedBall (0 : ℂ) 1

/-- The inclusion of the unit circle in the disk. -/
def inclusion : C(Circle, Disk) where
  toFun z := ⟨z, by simp⟩
  continuous_toFun := by fun_prop

/-- **No-retraction theorem**: no continuous map from the disk to the circle fixes the circle. -/
theorem no_retraction (r : C(Disk, Circle)) : ¬ ∀ z, r (inclusion z) = z := by
  intro hr
  have : SimplyConnectedSpace Disk := HomotopyBasics.simplyConnectedSpace_closedDisk
  have hinj := InducedMaps.mapOfEq_injective_of_retraction (i := inclusion) (r := r)
    (ContinuousMap.ext hr) (CircleQuotient.homeomorphCircle 0)
  have := hinj.subsingleton
  exact not_subsingleton (Multiplicative ℤ)
    (CircleGroup.mulEquivInt 0).symm.toEquiv.subsingleton

section Ray

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The larger root `t` of `‖x + t • v‖ ^ 2 = 1`. -/
noncomputable def exitTime (x v : E) : ℝ :=
  (-⟪x, v⟫ + √(⟪x, v⟫ ^ 2 + ‖v‖ ^ 2 * (1 - ‖x‖ ^ 2))) / ‖v‖ ^ 2

/-- The point where the ray from `x` in the direction `v` leaves the unit ball. -/
noncomputable def exitPoint (x v : E) : E := x + exitTime x v • v

theorem norm_exitPoint {x v : E} (hx : ‖x‖ ≤ 1) (hv : v ≠ 0) : ‖exitPoint x v‖ = 1 := by
  have hv' : 0 < ‖v‖ ^ 2 := by positivity
  have hx' : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hroot := Real.sq_sqrt (add_nonneg (sq_nonneg ⟪x, v⟫) (mul_nonneg hv'.le hx'))
  have htime : exitTime x v * ‖v‖ ^ 2 =
      -⟪x, v⟫ + √(⟪x, v⟫ ^ 2 + ‖v‖ ^ 2 * (1 - ‖x‖ ^ 2)) := div_mul_cancel₀ _ hv'.ne'
  set s := √(⟪x, v⟫ ^ 2 + ‖v‖ ^ 2 * (1 - ‖x‖ ^ 2))
  have hsq : ‖exitPoint x v‖ ^ 2 = 1 := by
    rw [exitPoint, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine mul_left_cancel₀ hv'.ne' ?_
    linear_combination (⟪x, v⟫ + exitTime x v * ‖v‖ ^ 2 + s) * htime + hroot
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

/-- A point of the sphere is its own exit point when `v` does not point inwards. -/
theorem exitPoint_eq_self {x v : E} (hx : ‖x‖ = 1) (hv : 0 ≤ ⟪x, v⟫) : exitPoint x v = x := by
  simp [exitPoint, exitTime, hx, Real.sqrt_sq hv]

theorem continuous_exitPoint {X : Type*} [TopologicalSpace X] {g h : X → E} (hg : Continuous g)
    (hh : Continuous h) (hne : ∀ x, h x ≠ 0) : Continuous fun x => exitPoint (g x) (h x) := by
  unfold exitPoint exitTime
  have hne' : ∀ x, ‖h x‖ ^ 2 ≠ 0 := fun x => by simpa using hne x
  fun_prop (disch := assumption)

end Ray

/-- **Brouwer's fixed point theorem** for the closed disk. -/
theorem exists_fixedPoint (f : C(Disk, Disk)) : ∃ x, f x = x := by
  by_contra! hf
  have hne (x : Disk) : (x : ℂ) - f x ≠ 0 := sub_ne_zero.mpr fun h => hf x (Subtype.ext h.symm)
  have hnorm (x : Disk) : ‖(x : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  let r : C(Disk, Circle) :=
    { toFun x := ⟨exitPoint (x : ℂ) (x - f x),
        mem_sphere_zero_iff_norm.mpr (norm_exitPoint (hnorm x) (hne x))⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_exitPoint (by fun_prop) (by fun_prop) hne) _ }
  refine no_retraction r fun z => Subtype.ext ?_
  refine exitPoint_eq_self z.norm_coe ?_
  have hle : ⟪(z : ℂ), (f (inclusion z) : ℂ)⟫ ≤ 1 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [z.norm_coe, one_mul]
    exact hnorm _
  change 0 ≤ ⟪(z : ℂ), (z : ℂ) - f (inclusion z)⟫
  rw [inner_sub_right, real_inner_self_eq_norm_sq, z.norm_coe]
  linarith

end Brouwer
