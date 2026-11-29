import PEqualNP.Defs
namespace PortBudget9815
abbrev Wire (p q m : Nat) := Fin p ⊕ (Fin q ⊕ Fin m)
def out {p q m : Nat} (r : Fin m) : Wire p q m := Sum.inr (Sum.inr r)

theorem budget {p q b u : Nat} (r : Fin (b+u)) (reads : List (Wire p q (b+u)))
    (live : ∀ a, a ≠ out r → a ∈ reads) (slots : reads.length ≤ 2*b+u) :
    p+q+(reads.length-reads.toFinset.card) ≤ b+1 := by
  classical
  have need : (Finset.univ.erase (out r) : Finset (Wire p q (b+u))) ⊆ reads.toFinset := by
    intro a h
    exact List.mem_toFinset.mpr (live a (Finset.mem_erase.mp h).1)
  have c := Finset.card_le_card need
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at c
  simp only [Finset.card_univ,Wire,Fintype.card_sum,Fintype.card_fin] at c
  have used : reads.toFinset.card ≤ reads.length := List.toFinset_card_le
  have pos := r.isLt
  omega

theorem pureTen {p q b u pure : Nat} (r : Fin (b+u)) (reads : List (Wire p q (b+u)))
    (live : ∀ a, a ≠ out r → a ∈ reads) (slots : reads.length ≤ 2*b+u)
    (left : 7≤p) (right : 7≤q) (binary : b+pure≤23) :
    13≤b ∧ p+q+(reads.length-reads.toFinset.card)+pure≤24 ∧ pure≤10 :=
  have h := budget r reads live slots
  by omega
end PortBudget9815
