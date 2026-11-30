import PEqualNP.Defs
open scoped BigOperators
namespace DistributedPort
/-- For every actually used OR support, distribute one scaled gate over the
terminal contexts that use it. A separate item price may be certified on
each rectangle while accommodating ORs shared across many rectangles. -/
theorem bill {E J K : Type} [Fintype E] [Fintype J] [Fintype K]
    (D : Nat) (weights : E → Nat) (receipts : J → E → Nat)
    (privateFee : J → Nat) (paid : K → Nat) (share : J → K → Nat)
    (covered : ∀ e, weights e ≤ ∑ j, receipts j e)
    (invoices : ∀ j, (∑ e, receipts j e) ≤ D * privateFee j + ∑ k, share j k)
    (budget : ∀ k, (∑ j, share j k) ≤ D * paid k) :
    (∑ e, weights e) ≤ D * ((∑ j, privateFee j) + ∑ k, paid k) := by
  calc
    (∑ e, weights e) ≤ ∑ e, ∑ j, receipts j e := Finset.sum_le_sum fun e _ => covered e
    _ = ∑ j, ∑ e, receipts j e := Finset.sum_comm
    _ ≤ ∑ j, (D * privateFee j + ∑ k, share j k) := Finset.sum_le_sum fun j _ => invoices j
    _ = (∑ j, D * privateFee j) + ∑ k, ∑ j, share j k := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun j k => share j k)]
    _ ≤ (∑ j, D * privateFee j) + ∑ k, D * paid k :=
      Nat.add_le_add_left (Finset.sum_le_sum fun k _ => budget k) _
    _ = D * ((∑ j, privateFee j) + ∑ k, paid k) := by
      simp only [Nat.mul_add, Finset.mul_sum]
end DistributedPort
