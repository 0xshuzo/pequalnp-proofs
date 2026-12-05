import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_25035_aux

theorem greedy (n k : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin k))
    (p : Fin n → ℕ)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    (hinj : ∀ u v, u ≠ v → p u ≠ p v)
    (hL : ∀ v, (Finset.univ.filter fun y : Fin n => adj v y = true ∧ p y < p v).card
      < (L v).card) (S : Finset (Fin n)) :
    ∃ c : Fin n → Fin k, (∀ v ∈ S, c v ∈ L v) ∧
      ∀ u ∈ S, ∀ v ∈ S, adj u v = true → c u ≠ c v := by
  induction S using Finset.induction_on_max_value (f := p) with
  | empty =>
    refine ⟨fun v => (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hL v))).choose,
      ?_, ?_⟩
    · intro v hv
      simp at hv
    · intro u hu
      simp at hu
  | insert a S haS hmax ih =>
    obtain ⟨c, hc1, hc2⟩ := ih
    classical
    set F : Finset (Fin k) := (S.filter (fun y => adj a y = true)).image c with hFdef
    have hF : F.card < (L a).card := by
      calc F.card ≤ (S.filter (fun y => adj a y = true)).card := Finset.card_image_le
        _ ≤ (Finset.univ.filter fun y : Fin n => adj a y = true ∧ p y < p a).card := by
          apply Finset.card_le_card
          intro y hy
          rw [Finset.mem_filter] at hy
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hy.2, ?_⟩
          have hya : y ≠ a := fun h => haS (h ▸ hy.1)
          exact lt_of_le_of_ne (hmax y hy.1) (hinj y a hya)
        _ < (L a).card := hL a
    obtain ⟨col, hcolL, hcolF⟩ := Finset.exists_mem_notMem_of_card_lt_card hF
    have hmemF : ∀ y ∈ S, adj a y = true → c y ∈ F := by
      intro y hy hadj
      exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hy, hadj⟩)
    refine ⟨Function.update c a col, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with h | h
      · subst h
        simpa using hcolL
      · have hva : v ≠ a := fun e => haS (e ▸ h)
        rw [Function.update_of_ne hva]
        exact hc1 v h
    · intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with hu' | hu' <;>
        rcases Finset.mem_insert.mp hv with hv' | hv'
      · subst hu'; subst hv'
        rw [hirr] at hadj
        exact absurd hadj (by simp)
      · subst hu'
        have hva : v ≠ u := fun e => haS (e ▸ hv')
        rw [Function.update_self, Function.update_of_ne hva]
        intro e
        apply hcolF
        rw [e]
        exact hmemF v hv' hadj
      · subst hv'
        have hua : u ≠ v := fun e => haS (e ▸ hu')
        rw [Function.update_self, Function.update_of_ne hua]
        intro e
        apply hcolF
        rw [← e]
        exact hmemF u hu' (by rw [hsym]; exact hadj)
      · have hua : u ≠ a := fun e => haS (e ▸ hu')
        have hva : v ≠ a := fun e => haS (e ▸ hv')
        rw [Function.update_of_ne hua, Function.update_of_ne hva]
        exact hc2 u hu' v hv' hadj

end PEqualNP.Outside.L_lib_25035_aux

theorem PEqualNP.Outside.L_lib_25035 : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin k)) (p : Fin n → ℕ),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ u v, u ≠ v → p u ≠ p v) →
  (∀ v, (Finset.univ.filter fun y : Fin n => adj v y = true ∧ p y < p v).card < (L v).card) →
  ∃ c : Fin n → Fin k, (∀ v, c v ∈ L v) ∧ ∀ u v, adj u v = true → c u ≠ c v := by
  intro n k adj L p hsym hirr hinj hL
  obtain ⟨c, hc1, hc2⟩ :=
    PEqualNP.Outside.L_lib_25035_aux.greedy n k adj L p hsym hirr hinj hL Finset.univ
  exact ⟨c, fun v => hc1 v (Finset.mem_univ v),
    fun u v h => hc2 u (Finset.mem_univ u) v (Finset.mem_univ v) h⟩
