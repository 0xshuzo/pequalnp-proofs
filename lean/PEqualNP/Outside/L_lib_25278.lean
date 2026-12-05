import Mathlib.Data.Fintype.Pi

theorem PEqualNP.Outside.L_lib_25278 : (∀ n k : ℕ, 1 ≤ n →
  (Finset.univ.filter fun c : Fin (n + 1) → Fin k => (∀ u v : Fin (n + 1), u.val + 1 = v.val → c u ≠ c v) ∧ c (Fin.last n) = c 0).card =
  (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v : Fin n, v.val = (u.val + 1) % n → c u ≠ c v).card) := by
  intro n k hn
  refine Finset.card_bij (fun c _ => fun u : Fin n => c u.castSucc) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with ⟨hpath, hlast⟩
    intro u v huv
    by_cases hlt : u.val + 1 < n
    · have hv : v.val = u.val + 1 := by
        rw [huv, Nat.mod_eq_of_lt hlt]
      exact hpath u.castSucc v.castSucc (by simpa using hv.symm)
    · have hu : u.val + 1 = n := by omega
      have hv0 : v.val = 0 := by rw [huv, hu, Nat.mod_self]
      have hvc : v.castSucc = (0 : Fin (n + 1)) := by
        apply Fin.ext
        simpa using hv0
      rw [hvc, ← hlast]
      exact hpath u.castSucc (Fin.last n) (by simpa using hu)
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    funext x
    refine Fin.lastCases ?_ (fun u => congrFun heq u) x
    rw [hc₁.2, hc₂.2]
    have h0 : (0 : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc := by
      apply Fin.ext
      rfl
    rw [h0]
    exact congrFun heq ⟨0, by omega⟩
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    let c : Fin (n + 1) → Fin k := Fin.lastCases (d ⟨0, by omega⟩) d
    refine ⟨c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro u v huv
        have hu_lt : u.val < n := by omega
        let u' : Fin n := ⟨u.val, hu_lt⟩
        have hu_eq : u = u'.castSucc := by apply Fin.ext; rfl
        rw [hu_eq]
        change c u'.castSucc ≠ c v
        simp only [c, Fin.lastCases_castSucc]
        by_cases hv_lt : v.val < n
        · let v' : Fin n := ⟨v.val, hv_lt⟩
          have hv_eq : v = v'.castSucc := by apply Fin.ext; rfl
          rw [hv_eq, Fin.lastCases_castSucc]
          apply hd u' v'
          have : v'.val = u'.val + 1 := by simpa [u', v'] using huv.symm
          rw [this, Nat.mod_eq_of_lt (by omega)]
        · have hv_eq : v = Fin.last n := by
            apply Fin.ext
            simp only [Fin.val_last]
            omega
          rw [hv_eq, Fin.lastCases_last]
          apply hd u' ⟨0, by omega⟩
          have : u'.val + 1 = n := by simpa [u'] using (by omega : u.val + 1 = n)
          simp [this]
      · have h0 : (0 : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc := by
          apply Fin.ext
          rfl
        rw [h0]
        simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc]
    · funext u
      simp [c]
