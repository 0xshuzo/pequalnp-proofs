import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_772_aux
open Finset

theorem differentLeaf {n D : Nat} (op sgn : Nat→Prop) (lit : Nat→Fin n)
    (val : Finset (Fin n)→Nat→Prop)
    (gates : ∀ S j, 1≤j → j<2^D →
      (val S j ↔ ((op j ∧ val S (2*j) ∧ val S (2*j+1)) ∨
        (¬op j ∧ (val S (2*j) ∨ val S (2*j+1))))))
    (leaves : ∀ S j, 2^D≤j → j<2^(D+1) → (val S j ↔ (lit j∈S ↔ sgn j)))
    (A B : Finset (Fin n)) (yes : val A 1) (no : ¬val B 1) :
    ∃ j, 2^D≤j ∧ j<2^(D+1) ∧
      ((sgn j ∧ lit j∈A ∧ lit j∉B) ∨ (¬sgn j ∧ lit j∈B ∧ lit j∉A)) := by
  classical
  let Outcome := ∃ j, 2^D≤j ∧ j<2^(D+1) ∧
      ((sgn j ∧ lit j∈A ∧ lit j∉B) ∨ (¬sgn j ∧ lit j∈B ∧ lit j∉A))
  have go : ∀ r u : Nat, 2^(D+1)-u=r → 1≤u → u<2^(D+1) → val A u → ¬val B u → Outcome := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro u eq pos bound ha hb
      by_cases leaf : 2^D≤u
      · refine ⟨u,leaf,bound,?_⟩
        rw [leaves A u leaf bound] at ha
        rw [leaves B u leaf bound] at hb
        tauto
      · have small : u<2^D := by omega
        have step : (val A (2*u) ∧ ¬ val B (2*u)) ∨ (val A (2*u+1) ∧ ¬ val B (2*u+1)) := by
          rw [gates A u pos small] at ha
          rw [gates B u pos small] at hb
          tauto
        have endEq : 2^(D+1)=2^D*2 := pow_succ _ _
        rcases step with h|h
        · exact ih _ (by omega) (2*u) rfl (by omega) (by omega) h.1 h.2
        · exact ih _ (by omega) (2*u+1) rfl (by omega) (by omega) h.1 h.2
  apply go _ 1 rfl (by omega) _ yes no
  rw [pow_succ]
  have : 0<(2:Nat)^D := by positivity
  omega

theorem signedSwap {n D : Nat} (op sgn : Nat→Prop) (lit : Nat→Fin n)
    (val : Finset (Fin n)→Nat→Prop)
    (gates : ∀ S j, 1≤j → j<2^D →
      (val S j ↔ ((op j ∧ val S (2*j) ∧ val S (2*j+1)) ∨
        (¬op j ∧ (val S (2*j) ∨ val S (2*j+1))))))
    (leaves : ∀ S j, 2^D≤j → j<2^(D+1) → (val S j ↔ (lit j∈S ↔ sgn j)))
    (R : Finset (Fin n)) (i j : Fin n)
    (yes : val (insert i R) 1) (no : ¬val (insert j R) 1) :
    (∃ b,2^D≤b ∧ b<2^(D+1) ∧ sgn b ∧ lit b=i) ∨
    (∃ b,2^D≤b ∧ b<2^(D+1) ∧ ¬sgn b ∧ lit b=j) := by
  obtain ⟨b,lo,hi,yes|no⟩ := differentLeaf op sgn lit val gates leaves _ _ yes no
  · left
    exact ⟨b,lo,hi,yes.1,(mem_insert.mp yes.2.1).resolve_right (fun h=>yes.2.2 (mem_insert_of_mem h))⟩
  · right
    exact ⟨b,lo,hi,no.1,(mem_insert.mp no.2.1).resolve_right (fun h=>no.2.2 (mem_insert_of_mem h))⟩
end PEqualNP.Outside.L_clb_772_aux
