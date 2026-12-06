import PEqualNP.Defs

namespace FlowCount
open Finset
variable {T : Type} [Fintype T]

/-- Tagged intermediate sites have a source slot from outside or another tagged
site. The sum includes both read slots even when they use the same predecessor. -/
theorem balance (port exit : T → Nat) (edge : T → T → Nat)
    (origin : ∀ j, 1 ≤ port j + ∑ i, edge i j)
    (live : ∀ i, 1 ≤ exit i + ∑ j, edge i j) :
    (∑ j, (port j + (∑ i, edge i j) - 1)) + (∑ i, exit i) =
    (∑ j, port j) + ∑ i, (exit i + (∑ j, edge i j) - 1) := by
  classical
  have input : (∑ j, (port j + (∑ i, edge i j) - 1)) + (∑ _ : T, 1) =
      (∑ j, port j) + ∑ j, ∑ i, edge i j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := origin j
    omega
  have output : (∑ i, (exit i + (∑ j, edge i j) - 1)) + (∑ _ : T, 1) =
      (∑ i, exit i) + ∑ i, ∑ j, edge i j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h := live i
    omega
  have swap : (∑ j, ∑ i, edge i j) = ∑ i, ∑ j, edge i j := Finset.sum_comm
  omega

theorem four_cover : ∀ S : Finset (Fin 4),
    (∀ i j : Fin 4, i ≠ j → i∈S ∨ j∈S) → 3 ≤ S.card := by decide +kernel

/-- A restricted minor still needs 52 physical lines, 22 of them raw. At least
19 of the mandatory sources are extinguished and the charged pivots cover K4. -/
theorem price {minor binary inactiveRaw kept dropped : Nat} (S : Finset (Fin 4))
    (cover : ∀ i j : Fin 4, i ≠ j → i∈S ∨ j∈S)
    (projected : minor ≤ 22+kept) (raws : 19 ≤ inactiveRaw)
    (charge : inactiveRaw+S.card ≤ dropped) (tape : kept+dropped ≤ binary) :
    minor ≤ binary := by
  have := four_cover S cover
  omega

theorem finalPivot {n q plus minus positiveMinor negativeMinor : Nat}
    (plus_shelf : positiveMinor ≤ plus) (minus_shelf : negativeMinor ≤ minus+18)
    (shared : 46+plus+minus ≤ n+q) :
    28+positiveMinor+negativeMinor ≤ n+q := by omega
end FlowCount
