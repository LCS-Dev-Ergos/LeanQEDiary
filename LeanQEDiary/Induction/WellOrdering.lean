module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Basic

/-!
# Strong Induction and the Well-Ordering Principle

Strong induction follows from ordinary induction, and the well-ordering of `ℕ` follows from strong
induction. A minimality argument then produces a prime divisor of every `n ≥ 2`.

Mathlib provides these results as `Nat.strong_induction_on`, `Nat.find` and
`Nat.exists_prime_and_dvd`.
-/

@[expose] public section

namespace WellOrdering

/-- **Strong induction**: ordinary induction applied to the statement "`P` holds below `n`". -/
theorem strong_induction {P : ℕ → Prop} (h : ∀ n, (∀ m < n, P m) → P n) (n : ℕ) : P n := by
  have below : ∀ k, ∀ m < k, P m := by
    intro k
    induction k with
    | zero => intro m hm; exact absurd hm m.not_lt_zero
    | succ k ih => intro m hm; exact h m fun j hj => ih j (hj.trans_le (Nat.le_of_lt_succ hm))
  exact h n (below n)

/-- **Well-ordering principle**: every nonempty set of natural numbers has a least element. If
there were none, strong induction would show that the set is empty. Unlike strong induction, this
needs classical logic. -/
theorem exists_least (S : Set ℕ) (hS : S.Nonempty) : ∃ m ∈ S, ∀ n ∈ S, m ≤ n := by
  by_contra hno
  obtain ⟨n, hn⟩ := hS
  refine strong_induction (P := (· ∉ S)) (fun k ih hk => ?_) n hn
  exact hno ⟨k, hk, fun j hj => not_lt.mp fun hjk => ih j hjk hj⟩

/-- Every `n ≥ 2` has a prime divisor, namely its least divisor greater than `1`. -/
theorem exists_prime_dvd (n : ℕ) (hn : 2 ≤ n) : ∃ p, p.Prime ∧ p ∣ n := by
  obtain ⟨p, ⟨hp, hpn⟩, hmin⟩ := exists_least {d | 2 ≤ d ∧ d ∣ n} ⟨n, hn, dvd_rfl⟩
  refine ⟨p, Nat.prime_def_lt.mpr ⟨hp, fun m hmp hm => ?_⟩, hpn⟩
  have hpos : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
  by_contra hne
  have hle : p ≤ m := hmin m ⟨by omega, hm.trans hpn⟩
  omega

end WellOrdering
