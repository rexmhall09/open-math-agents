import OMAStatements.S_oeis_a002627
import Mathlib

/-!
# OEIS A002627: Mathar's three-term recurrence

`a(0) = 0`, `a(n) = n a(n-1) + 1`. Mathar's recurrence
`a(n) - (n+1) a(n-1) + (n-1) a(n-2) = 0` follows by using the defining rule twice:

  `a(n) - (n+1) a(n-1) = 1 - a(n-1) = 1 - ((n-1) a(n-2) + 1) = -(n-1) a(n-2)`.
-/

open OMA.S_oeis_a002627

namespace OMA.A002627

/-- The defining rule, read in `ℤ`. -/
lemma a_succ (n : ℕ) : (a (n + 1) : ℤ) = ((n : ℤ) + 1) * a n + 1 := by
  rw [a]; push_cast; ring

end OMA.A002627

open OMA.A002627 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002627.main := by
  intro n hn
  -- write `n = m + 2`
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h2 : m + 2 - 1 = m + 1 := by omega
  have h3 : m + 2 - 2 = m := by omega
  rw [h2, h3, a_succ (m + 1), a_succ m]
  push_cast
  ring
