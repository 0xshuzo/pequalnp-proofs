import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25034

theorem partial_col (n k : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin k))
    (hsym : ∀ u v, adj u v = adj v u) (hloop : ∀ u, adj u u = false)
    (hdeg : ∀ v, (Finset.univ.filter fun y : Fin n => adj v y = true).card < (L v).card)
    (S : Finset (Fin n)) :
    ∃ c : Fin n → Fin k, (∀ v, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, adj u v = true → c u ≠ c v := by
  induction S using Finset.induction_on with
  | empty =>
    have hne : ∀ v, (L v).Nonempty := fun v =>
      Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hdeg v))
    exact ⟨fun v => (hne v).choose, fun v => (hne v).choose_spec, by simp⟩
  | insert a S ha ih =>
    obtain ⟨c, hcL, hcS⟩ := ih
    have hlt : ((Finset.univ.filter fun y : Fin n => adj a y = true).image c).card < (L a).card :=
      lt_of_le_of_lt Finset.card_image_le (hdeg a)
    obtain ⟨col, hcolL, hcolF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hfree : ∀ y, adj a y = true → c y ≠ col := by
      intro y hy he
      apply hcolF
      exact Finset.mem_image.mpr ⟨y, by simp [hy], he⟩
    refine ⟨Function.update c a col, ?_, ?_⟩
    · intro v
      by_cases hv : v = a
      · subst hv; simpa using hcolL
      · simp [Function.update_of_ne hv, hcL v]
    · intro u hu v hv huv
      by_cases hua : u = a
      · subst hua
        have hva : v ≠ u := by
          rintro rfl; simp [hloop] at huv
        rw [Function.update_self, Function.update_of_ne hva]
        exact fun h => hfree v huv h.symm
      · by_cases hva : v = a
        · subst hva
          rw [Function.update_self, Function.update_of_ne hua]
          exact hfree u (by rw [hsym]; exact huv)
        · rw [Function.update_of_ne hua, Function.update_of_ne hva]
          exact hcS u ((Finset.mem_insert.mp hu).resolve_left hua) v
            ((Finset.mem_insert.mp hv).resolve_left hva) huv

end PEqualNP.Outside.L_lib_25034

theorem PEqualNP.Outside.L_lib_25034 : (
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Finset (Fin k)),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ v, (Finset.univ.filter fun y : Fin n => adj v y = true).card < (L v).card) →
    ∃ c : Fin n → Fin k, (∀ v, c v ∈ L v) ∧ ∀ u v, adj u v = true → c u ≠ c v
  ) := by
  intro n k adj L hsym hloop hdeg
  obtain ⟨c, h1, h2⟩ :=
    PEqualNP.Outside.L_lib_25034.partial_col n k adj L hsym hloop hdeg Finset.univ
  exact ⟨c, h1, fun u v huv => h2 u (Finset.mem_univ _) v (Finset.mem_univ _) huv⟩
