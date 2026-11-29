import PEqualNP.Defs

namespace UnionLaw
open Finset

/-- Counts on an upper-triangular table uniquely determine a boolean
decoder. Repeated occurrences of a signature do not affect the argument. -/
theorem unique {n : Nat} {J : Type*} [Fintype J] (join : Fin n → J → Fin n)
    (above : ∀ a b, a ≤ join a b) (diagonal : ∀ a, ∃ b, join a b = a)
    (D E : Fin n → Bool)
    (same : ∀ a, (univ.filter fun b => D (join a b) = true).card =
                  (univ.filter fun b => E (join a b) = true).card) :
    D = E := by
  classical
  funext a
  induction score : n-a.val using Nat.strong_induction_on generalizing a with
  | ind v ih =>
    have higher (c : Fin n) (hc : a < c) : D c = E c := by
      have cv := c.isLt
      have av : a.val < c.val := hc
      have sm : n-c.val < v := by omega
      exact ih _ sm c rfl
    obtain ⟨zero,base⟩ := diagonal a
    have force (P Q : Fin n → Bool) (hP : P a = false) (hQ : Q a = true)
        (other : ∀ c, a < c → P c = Q c) :
        (univ.filter fun b => P (join a b) = true).card <
          (univ.filter fun b => Q (join a b) = true).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro x hx
        obtain ⟨_,yes⟩ := mem_filter.mp hx
        have yn : join a x ≠ a := by
          intro eq
          simp [eq,hP] at yes
        have gt : a < join a x := lt_of_le_of_ne (above a x) (Ne.symm yn)
        exact mem_filter.mpr ⟨mem_univ _,(other _ gt).symm.trans yes⟩
      · intro eq
        have zr : zero ∈ univ.filter (fun b => Q (join a b) = true) :=
          mem_filter.mpr ⟨mem_univ _,by simpa [base] using hQ⟩
        rw [← eq] at zr
        simpa [base,hP] using (mem_filter.mp zr).2
    cases p : D a <;> cases q : E a
    · rfl
    · exact False.elim ((Nat.ne_of_lt (force D E p q higher)) (same a))
    · exact False.elim ((Nat.ne_of_lt (force E D q p (fun c z => (higher c z).symm))) (same a).symm)
    · rfl
end UnionLaw
