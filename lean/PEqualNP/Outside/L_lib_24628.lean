import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24628

theorem add_edge (n : ℕ) (adj : Fin n → Fin n → Bool) (x y : Fin n) (hxy : x ≠ y) (hf : adj x y = false)
    (hs : ∀ u v, adj u v = adj v u) (hl : ∀ u, adj u u = false) (adj' : Fin n → Fin n → Bool)
    (h : adj' = fun u v => if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then true else adj u v) :
    (∀ u v, adj' u v = adj' v u) ∧ (∀ u, adj' u u = false) ∧
    (Finset.univ.filter fun p : Fin n × Fin n => adj' p.1 p.2 = false).card <
      (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = false).card := by
  subst h
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    dsimp only
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · have h' : (v = x ∧ u = y) ∨ (v = y ∧ u = x) := by tauto
      rw [if_pos h, if_pos h']
    · have h' : ¬ ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) := by tauto
      rw [if_neg h, if_neg h']
      exact hs u v
  · intro u
    dsimp only
    have h : ¬ ((u = x ∧ u = y) ∨ (u = y ∧ u = x)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hxy (h1.symm.trans h2)
      · exact hxy (h2.symm.trans h1)
    rw [if_neg h]
    exact hl u
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(x, y), ?_, ?_⟩
      · simp [hf]
      · simp
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_cases h : (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x)
      · rw [if_pos h] at hp
        exact absurd hp (by simp)
      · rw [if_neg h] at hp
        exact hp

end PEqualNP.Outside.L_lib_24628

open PEqualNP.UniformTemplate PEqualNP.Outside.L_lib_24628 in
theorem PEqualNP.Outside.L_lib_24628 : (∀ (n : ℕ) (P : (Fin n → Fin n → Bool) → Prop),
  (∀ adj : Fin n → Fin n → Bool, (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
     (∀ x y z, adj x y = false → adj y z = false → adj x z = false) → P adj) →
  (∀ (adj : Fin n → Fin n → Bool) (a b c : Fin n),
     (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
     adj a b = false → adj b c = false → adj a c = true →
     P (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else adj u v) →
     P (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else adj u v) →
     P adj) →
  ∀ adj : Fin n → Fin n → Bool, (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) → P adj) := by
  intro n P h1 h2
  suffices H : ∀ (k : ℕ) (adj : Fin n → Fin n → Bool), (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = false).card = k → (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) → P adj by
    intro adj hs hl
    exact H _ adj rfl hs hl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro adj hk hs hl
    by_cases ht : ∀ x y z, adj x y = false → adj y z = false → adj x z = false
    · exact h1 adj hs hl ht
    · push_neg at ht
      obtain ⟨a, b, c, hab, hbc, hac⟩ := ht
      have hac' : adj a c = true := by simpa using hac
      have hne_ab : a ≠ b := by
        intro e
        rw [e, hbc] at hac'
        exact Bool.false_ne_true hac'
      have hne_bc : b ≠ c := by
        intro e
        rw [← e, hab] at hac'
        exact Bool.false_ne_true hac'
      have A1 := add_edge n adj a b hne_ab hab hs hl _ rfl
      have A2 := add_edge n adj b c hne_bc hbc hs hl _ rfl
      rw [hk] at A1 A2
      exact h2 adj a b c hs hl hab hbc hac' (ih _ A1.2.2 _ rfl A1.1 A1.2.1) (ih _ A2.2.2 _ rfl A2.1 A2.2.1)
