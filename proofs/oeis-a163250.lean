import OMAStatements.S_oeis_a163250
import Mathlib

/-!
# OEIS A163250: `a(n) = F(n+6) - (n² + 4n + 8)` satisfies `a(n) = (n-1)² + a(n-1) + a(n-2)`

Use `F(n+6) = F(n+5) + F(n+4)`; the polynomial parts satisfy
`-(n² + 4n + 8) = (n-1)² - ((n-1)² + 4(n-1) + 8) - ((n-2)² + 4(n-2) + 8)`.
-/

open OMA.S_oeis_a163250

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]
  unfold a
  have hfib : Nat.fib (m + 2 + 6) = Nat.fib (m + 6) + Nat.fib (m + 1 + 6) := by
    rw [show m + 2 + 6 = (m + 6) + 2 by omega, Nat.fib_add_two, show m + 1 + 6 = m + 6 + 1 by omega]
  rw [hfib]
  push_cast
  ring
