import OMAStatements.S_oeis_a004125
import Mathlib

/-!
# A004125 (sums of remainders): `n` is perfect iff `a(n) = a(n - 1) - 1`

Passing from `m` to `m + 1`, the remainder modulo `k` goes up by `1`, except when `k ∣ m + 1`,
where it drops from `k - 1` to `0`:

  `(m + 1) % k = m % k + 1 - (if k ∣ m + 1 then k else 0)`.

Summing over `k = 1, …, m` (the term `k = m + 1` is `0`) gives
`a(m + 1) = a(m) + m - s(m + 1)`, where `s` is the sum of the proper divisors.
So `a(m + 1) = a(m) - 1` holds exactly when `s(m + 1) = m + 1`, i.e. when `m + 1` is perfect.
-/

namespace OMA.S_oeis_a004125

open Finset

/-- How a remainder changes when the dividend grows by one. -/
lemma mod_step (m k : ℕ) (hk : 0 < k) :
    (((m + 1) % k : ℕ) : ℤ) = ((m % k : ℕ) : ℤ) + 1 - (if k ∣ m + 1 then (k : ℤ) else 0) := by
  have hr : m % k < k := Nat.mod_lt _ hk
  have hm : k * (m / k) + m % k = m := Nat.div_add_mod m k
  by_cases h : m % k + 1 = k
  · have hd : k ∣ m + 1 := ⟨m / k + 1, by rw [mul_add, mul_one]; omega⟩
    rw [if_pos hd, Nat.mod_eq_zero_of_dvd hd]
    omega
  · have hlt : m % k + 1 < k := by omega
    have hmod : (m + 1) % k = m % k + 1 := by
      have e : m + 1 = k * (m / k) + (m % k + 1) := by omega
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hnd : ¬ k ∣ m + 1 := by
      intro hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    rw [if_neg hnd, hmod]
    push_cast
    ring

/-- The divisors of `m + 1` among `1, …, m` are its proper divisors. -/
lemma filter_dvd (m : ℕ) : (Icc 1 m).filter (fun k => k ∣ m + 1) = (m + 1).properDivisors := by
  ext k
  simp only [mem_filter, mem_Icc, Nat.mem_properDivisors]
  constructor
  · rintro ⟨⟨-, h2⟩, hd⟩
    exact ⟨hd, by omega⟩
  · rintro ⟨hd, hlt⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.succ_pos m), by omega⟩, hd⟩

/-- `a(m + 1) = a(m) + m - s(m + 1)`. -/
lemma a_succ (m : ℕ) :
    (a (m + 1) : ℤ) = a m + m - ((∑ i ∈ (m + 1).properDivisors, i : ℕ) : ℤ) := by
  have h1 : ∑ k ∈ Icc 1 m, (((m + 1) % k : ℕ) : ℤ) =
      ∑ k ∈ Icc 1 m, ((m % k : ℕ) : ℤ) + m -
        ∑ k ∈ Icc 1 m, (if k ∣ m + 1 then (k : ℤ) else 0) := by
    rw [Finset.sum_congr rfl (fun k hk => mod_step m k (by have := mem_Icc.mp hk; omega))]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
  have h2 : ∑ k ∈ Icc 1 m, (if k ∣ m + 1 then (k : ℤ) else 0) =
      ((∑ i ∈ (m + 1).properDivisors, i : ℕ) : ℤ) := by
    rw [← Finset.sum_filter, filter_dvd]
    push_cast
    rfl
  unfold a
  rw [Finset.sum_Icc_succ_top (by omega), Nat.mod_self, add_zero, Nat.cast_sum, Nat.cast_sum,
    h1, h2]

end OMA.S_oeis_a004125

open OMA.S_oeis_a004125 in
theorem OMA.solution : type_of% @OMA.S_oeis_a004125.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.perfect_iff_sum_properDivisors (Nat.succ_pos m), a_succ]
  constructor
  · intro h
    rw [h]
    push_cast
    ring
  · intro h
    have h' : ((∑ i ∈ (m + 1).properDivisors, i : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    exact_mod_cast h'
