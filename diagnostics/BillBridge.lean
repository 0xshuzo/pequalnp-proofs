import PEqualNP.Defs
namespace ElaborationPilot
abbrev V := Fin 5 × Fin 4
variable (bank : V → List Nat)
theorem certifyBill (t : Finset V) (score : Nat → Nat) (fee : V → Nat)
    (top mass : Nat)
    (ok : (decide (∀ h : V, h ∈ t → fee h ≤ top ∧
       (bank h).all (fun m => decide (score m ≤ fee h)) = true) &&
       decide ((∑ h ∈ t,fee h) + (10-t.card)*top < mass)) = true) :
    (∀ h ∈ t,fee h ≤ top) ∧ (∀ h ∈ t,∀ m ∈ bank h, score m ≤ fee h) ∧
    ((∑ h ∈ t,fee h) + (10-t.card)*top < mass) := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
  have hh : ∀ h : V, h ∈ t → fee h ≤ top ∧
      (bank h).all (fun m => decide (score m ≤ fee h)) = true :=
    of_decide_eq_true hl
  refine ⟨fun h ht => (hh h ht).1, ?_, of_decide_eq_true hr⟩
  intro h ht m hm
  exact of_decide_eq_true ((List.all_eq_true.mp (hh h ht).2) m hm)

end ElaborationPilot
