import OMAStatements.S_oeis_a001511
import Mathlib

/-!
# OEIS A001511: the sum of `k`-th powers of the odd divisors divides that of the even divisors

Write `O(n)` and `E(n)` for the sums of `d^k` over the odd, respectively even, divisors of `n`.

* If `n` is odd it has no even divisors, so `E(n) = 0`.
* If `n = 2M`, the odd divisors of `n` are those of `M`, and the even divisors of `n` are the
  doubles of the divisors of `M`. Hence `O(2M) = O(M)` and
  `E(2M) = 2^k (O(M) + E(M))`.

By induction `O(M) ∣ E(M)`, so `O(2M) = O(M)` divides `E(2M)`.
-/

namespace OMA.A001511

/-- The odd divisors of `2M` are the odd divisors of `M`. -/
lemma odd_divisors_two_mul (M : ℕ) (hM : 0 < M) :
    (2 * M).divisors.filter (fun d => Odd d) = M.divisors.filter (fun d => Odd d) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hodd⟩
    refine ⟨⟨?_, hM.ne'⟩, hodd⟩
    have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hodd
    exact hcop.dvd_of_dvd_mul_left hd
  · rintro ⟨⟨hd, -⟩, hodd⟩
    exact ⟨⟨Dvd.dvd.mul_left hd 2, by omega⟩, hodd⟩

/-- The even divisors of `2M` are the doubles of the divisors of `M`. -/
lemma even_divisors_two_mul (M : ℕ) (hM : 0 < M) :
    (2 * M).divisors.filter (fun d => Even d) = M.divisors.image (fun d => 2 * d) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, heven⟩
    obtain ⟨c, rfl⟩ := even_iff_two_dvd.mp heven
    exact ⟨c, ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd, hM.ne'⟩, rfl⟩
  · rintro ⟨c, ⟨hc, -⟩, rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left 2 hc, by omega⟩, even_two_mul c⟩

/-- `E(2M) = 2^k (O(M) + E(M))`. -/
lemma even_sum_two_mul (M k : ℕ) (hM : 0 < M) :
    ∑ d ∈ (2 * M).divisors.filter (fun d => Even d), d ^ k
      = 2 ^ k * (∑ d ∈ M.divisors.filter (fun d => Odd d), d ^ k
          + ∑ d ∈ M.divisors.filter (fun d => Even d), d ^ k) := by
  rw [even_divisors_two_mul M hM,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by norm_num) h)]
  have hsplit : ∑ d ∈ M.divisors.filter (fun d => Odd d), d ^ k
      + ∑ d ∈ M.divisors.filter (fun d => Even d), d ^ k = ∑ d ∈ M.divisors, d ^ k := by
    rw [← Finset.sum_filter_add_sum_filter_not M.divisors (fun d => Odd d) (fun d => d ^ k)]
    congr 2
    exact Finset.filter_congr fun d _ => Nat.not_odd_iff_even.symm
  rw [hsplit, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => mul_pow 2 d k

end OMA.A001511

open OMA.A001511 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001511.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn k
    rcases Nat.even_or_odd n with heven | hodd
    · -- `n = 2M`
      obtain ⟨M, rfl⟩ := even_iff_two_dvd.mp heven
      have hM : 0 < M := by omega
      rw [odd_divisors_two_mul M hM, even_sum_two_mul M k hM]
      exact Dvd.dvd.mul_left (dvd_add (dvd_refl _) (ih M (by omega) hM k)) _
    · -- no even divisors
      have hempty : n.divisors.filter (fun d => Even d) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro d hd heven
        have hdn := Nat.dvd_of_mem_divisors hd
        exact (Nat.not_even_iff_odd.mpr hodd) (heven.trans_dvd hdn)
      rw [hempty, Finset.sum_empty]
      exact dvd_zero _
