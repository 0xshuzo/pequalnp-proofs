import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18958.Minor.ChartLogic
abbrev U := Fin 16
variable (vertex : Fin 96 → Fin 4 → U) (label : Nat → Fin 96)
def fresh (i : Nat) (S : Finset U) : Bool := (List.finRange 4).all fun j => decide (vertex (label i) j∉S)
def cert : Nat → Nat → Finset U → Bool
  | 0,i,S => fresh vertex label i S
  | k+1,i,S => fresh vertex label i S && (List.finRange 4).all fun j =>
               cert k (4*i+1+j.val) (insert (vertex (label i) j) S)
theorem avoidance (k i : Nat) (S D : Finset U) (good : cert vertex label k i S=true)
    (budget : (D\S).card≤k) : ∃ q : Fin 96, ∀j : Fin 4, vertex q j∉D := by
  induction k generalizing i S with
  | zero =>
    have f : ∀j : Fin 4, vertex (label i) j∉S := fun j =>
      of_decide_eq_true (List.all_eq_true.mp good j (List.mem_finRange j))
    refine ⟨label i,fun j v => ?_⟩
    have mem : vertex (label i) j∈D\S := Finset.mem_sdiff.mpr ⟨v,f j⟩
    have pos := Finset.card_pos.mpr ⟨_,mem⟩
    omega
  | succ k ih =>
    have both (a b : Bool) (h : (a && b)=true) : a=true ∧ b=true := by
      cases a <;> cases b <;> simp_all
    have pair := both (fresh vertex label i S) ((List.finRange 4).all fun j =>
      cert vertex label k (4*i+1+j.val) (insert (vertex (label i) j) S)) good
    have f : ∀j : Fin 4, vertex (label i) j∉S := fun j =>
      of_decide_eq_true (List.all_eq_true.mp pair.1 j (List.mem_finRange j))
    by_cases h : ∀j : Fin 4, vertex (label i) j∉D
    · exact ⟨label i,h⟩
    · push_neg at h
      obtain ⟨j,inD⟩ := h
      let v := vertex (label i) j
      have mem : v∈D\S := Finset.mem_sdiff.mpr ⟨inD,f j⟩
      have eq : D\insert v S=(D\S).erase v := by
        ext u
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
        tauto
      have nextBudget : (D\insert v S).card≤k := by
        rw [eq,Finset.card_erase_of_mem mem]
        omega
      exact ih (4*i+1+j.val) (insert v S) (List.all_eq_true.mp pair.2 j (List.mem_finRange j)) nextBudget

end PEqualNP.Outside.L_meta_18958.Minor.ChartLogic
