import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24679 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) → adj a b = true →
    (∀ v, v ≠ a → v ≠ b → (adj a v = true ∨ adj b v = true)) →
    ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
      ∃ p : Fin n → Bool,
        (∀ v, v ≠ a → v ≠ b → adj a v = true → adj b v = true → p v = true) ∧
        (∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → adj u v = true → ¬ (p u = true ∧ p v = true)) ∧
        (∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → adj u v = true → adj a u = adj a v → adj b u = adj b v →
          ¬ (adj a u = true ∧ adj b u = true) → (p u = true ∨ p v = true))) := by
  intro n adj a b hirr hsym hab hcov
  classical
  have hab_ne : a ≠ b := by
    rintro rfl
    rw [hirr] at hab
    exact absurd hab (by decide)
  constructor
  · rintro ⟨c, hc⟩
    have hcab : c a ≠ c b := hc a b hab
    have h3 : ∀ p q r s : Fin 3, r ≠ s → p ≠ r → p ≠ s → q ≠ r → q ≠ s → p = q := by decide
    refine ⟨fun v => decide (c v ≠ c a ∧ c v ≠ c b), ?_, ?_, ?_⟩
    · intro v hva hvb hav hbv
      simp only [decide_eq_true_eq]
      exact ⟨fun h => hc a v hav h.symm, fun h => hc b v hbv h.symm⟩
    · rintro u v hua hub hva hvb huv ⟨hpu, hpv⟩
      simp only [decide_eq_true_eq] at hpu hpv
      exact hc u v huv (h3 (c u) (c v) (c a) (c b) hcab hpu.1 hpu.2 hpv.1 hpv.2)
    · intro u v hua hub hva hvb huv hau _hbu _hnot
      by_contra hpp
      have hpu : ¬ (c u ≠ c a ∧ c u ≠ c b) := fun h => hpp (Or.inl (decide_eq_true h))
      have hpv : ¬ (c v ≠ c a ∧ c v ≠ c b) := fun h => hpp (Or.inr (decide_eq_true h))
      by_cases hau' : adj a u = true
      · have hav' : adj a v = true := by rw [← hau]; exact hau'
        have e1 : c u = c b := by
          by_contra h
          exact hpu ⟨fun h' => hc a u hau' h'.symm, h⟩
        have e2 : c v = c b := by
          by_contra h
          exact hpv ⟨fun h' => hc a v hav' h'.symm, h⟩
        exact hc u v huv (e1.trans e2.symm)
      · have hav' : ¬ adj a v = true := by rw [← hau]; exact hau'
        have hbu' : adj b u = true := by
          rcases hcov u hua hub with h | h
          · exact absurd h hau'
          · exact h
        have hbv' : adj b v = true := by
          rcases hcov v hva hvb with h | h
          · exact absurd h hav'
          · exact h
        have e1 : c u = c a := by
          by_contra h
          exact hpu ⟨h, fun h' => hc b u hbu' h'.symm⟩
        have e2 : c v = c a := by
          by_contra h
          exact hpv ⟨h, fun h' => hc b v hbv' h'.symm⟩
        exact hc u v huv (e1.trans e2.symm)
  · rintro ⟨p, hp1, hp2, hp3⟩
    obtain ⟨col, hcol⟩ : ∃ col : Fin n → Fin 3, ∀ v, col v =
        if v = a then 0 else if v = b then 1 else if p v = true then 2
        else if adj a v = true then 1 else 0 := ⟨_, fun _ => rfl⟩
    have ca : col a = 0 := by rw [hcol, if_pos rfl]
    have cb : col b = 1 := by rw [hcol, if_neg (Ne.symm hab_ne), if_pos rfl]
    have cv : ∀ v, v ≠ a → v ≠ b →
        col v = if p v = true then 2 else if adj a v = true then 1 else 0 := by
      intro v h1 h2
      rw [hcol, if_neg h1, if_neg h2]
    have c0 : ∀ v, v ≠ a → v ≠ b → adj a v = true → col v ≠ 0 := by
      intro v h1 h2 h3
      rw [cv v h1 h2]
      split_ifs with h4 h5 <;> first | decide | exact absurd h3 h5
    have c1 : ∀ v, v ≠ a → v ≠ b → adj b v = true → col v ≠ 1 := by
      intro v h1 h2 h3
      rw [cv v h1 h2]
      split_ifs with h4 h5
      · decide
      · exact absurd (hp1 v h1 h2 h5 h3) h4
      · decide
    have hside : ∀ u v, adj u v = true → (u = a ∨ u = b) → col u ≠ col v := by
      intro u v huv hu
      rcases hu with hu | hu
      · rw [hu] at huv ⊢
        by_cases hvb : v = b
        · rw [hvb, ca, cb]
          decide
        · have hva : v ≠ a := by
            rintro rfl
            rw [hirr] at huv
            exact absurd huv (by decide)
          rw [ca]
          exact (c0 v hva hvb huv).symm
      · rw [hu] at huv ⊢
        by_cases hva : v = a
        · rw [hva, ca, cb]
          decide
        · have hvb : v ≠ b := by
            rintro rfl
            rw [hirr] at huv
            exact absurd huv (by decide)
          rw [cb]
          exact (c1 v hva hvb huv).symm
    refine ⟨col, ?_⟩
    intro u v huv
    by_cases hu : u = a ∨ u = b
    · exact hside u v huv hu
    by_cases hv : v = a ∨ v = b
    · exact fun h => hside v u (by rw [hsym]; exact huv) hv h.symm
    push_neg at hu hv
    obtain ⟨hua, hub⟩ := hu
    obtain ⟨hva, hvb⟩ := hv
    rw [cv u hua hub, cv v hva hvb]
    by_cases hpu : p u = true
    · by_cases hpv : p v = true
      · exact absurd ⟨hpu, hpv⟩ (hp2 u v hua hub hva hvb huv)
      · rw [if_pos hpu, if_neg hpv]
        split_ifs <;> decide
    · by_cases hpv : p v = true
      · rw [if_neg hpu, if_pos hpv]
        split_ifs <;> decide
      · rw [if_neg hpu, if_neg hpv]
        by_cases hau : adj a u = true <;> by_cases hav : adj a v = true
        · rw [if_pos hau, if_pos hav]
          intro _
          have hbu : adj b u = false := by
            by_contra h
            exact hpu (hp1 u hua hub hau (by simpa using h))
          have hbv : adj b v = false := by
            by_contra h
            exact hpv (hp1 v hva hvb hav (by simpa using h))
          rcases hp3 u v hua hub hva hvb huv (by rw [hau, hav]) (by rw [hbu, hbv])
            (by rw [hbu]; simp) with h | h
          · exact hpu h
          · exact hpv h
        · rw [if_pos hau, if_neg hav]
          decide
        · rw [if_neg hau, if_pos hav]
          decide
        · rw [if_neg hau, if_neg hav]
          intro _
          have hbu : adj b u = true := by
            rcases hcov u hua hub with h | h
            · exact absurd h hau
            · exact h
          have hbv : adj b v = true := by
            rcases hcov v hva hvb with h | h
            · exact absurd h hav
            · exact h
          have hau' : adj a u = false := by simpa using hau
          have hav' : adj a v = false := by simpa using hav
          rcases hp3 u v hua hub hva hvb huv (by rw [hau', hav']) (by rw [hbu, hbv])
            (by rw [hau']; simp) with h | h
          · exact hpu h
          · exact hpv h
