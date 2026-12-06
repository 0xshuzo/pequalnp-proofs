import Mathlib

theorem PEqualNP.Outside.L_lib_25170 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n) (k : Fin 3),
      (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
      (∀ v, v ≠ a → adj a v = true) →
      2 * (Finset.univ.filter fun c : Fin n → Fin 3 => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = k).card =
      (Finset.univ.filter fun b : Fin n → Bool => ∀ u v, u ≠ a → v ≠ a → adj u v = true → b u ≠ b v).card := by
  intro n adj a k hsym hirr hadj
  classical
  set S := Finset.univ.filter fun c : Fin n → Fin 3 => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = k
  set T := Finset.univ.filter fun b : Fin n → Bool => ∀ u v, u ≠ a → v ≠ a → adj u v = true → b u ≠ b v
  let c0 : Fin 3 := k + 1
  let c1 : Fin 3 := k + 2
  have hc0k : c0 ≠ k := by fin_cases k <;> decide
  have hc1k : c1 ≠ k := by fin_cases k <;> decide
  have hc01 : c0 ≠ c1 := by fin_cases k <;> decide
  have hother : ∀ x : Fin 3, x ≠ k → x = c0 ∨ x = c1 := by
    intro x hx; fin_cases k <;> fin_cases x <;> simp [c0, c1] at hx ⊢
  have hcard : (Finset.univ (α := Bool) ×ˢ S).card = T.card := by
    refine Finset.card_bij
      (fun p _ => fun v => if v = a then p.1 else decide (p.2 v = c1)) ?_ ?_ ?_
    · rintro ⟨ba, c⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter] at hp
      rcases hp with ⟨hcol, hca⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v hu hv huv
      simp only [hu, hv, ↓reduceIte]
      have hcu : c u ≠ k := by
        have := hcol a u (hadj u hu)
        rw [hca] at this; exact this.symm
      have hcv : c v ≠ k := by
        have := hcol a v (hadj v hv)
        rw [hca] at this; exact this.symm
      have huv_ne : c u ≠ c v := hcol u v huv
      rcases hother (c u) hcu with hu0 | hu1 <;> rcases hother (c v) hcv with hv0 | hv1
      · exact absurd (hu0.trans hv0.symm) huv_ne
      · simp [hu0, hv1, hc01]
      · simp [hu1, hv0, hc01]
      · exact absurd (hu1.trans hv1.symm) huv_ne
    · rintro ⟨ba1, c1'⟩ hp1 ⟨ba2, c2'⟩ hp2 h
      simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter] at hp1 hp2
      have hba : ba1 = ba2 := by
        have := congrFun h a
        simpa using this
      have hc : c1' = c2' := by
        funext v
        by_cases hv : v = a
        · subst hv; exact hp1.2.trans hp2.2.symm
        · have hv_eq := congrFun h v
          simp only [hv, ↓reduceIte] at hv_eq
          have h1 : c1' v ≠ k := by
            have := hp1.1 a v (hadj v hv); rw [hp1.2] at this; exact this.symm
          have h2 : c2' v ≠ k := by
            have := hp2.1 a v (hadj v hv); rw [hp2.2] at this; exact this.symm
          rcases hother (c1' v) h1 with h10 | h11 <;> rcases hother (c2' v) h2 with h20 | h21
          · exact h10.trans h20.symm
          · simp [h10, h21, hc01] at hv_eq
          · simp [h11, h20, hc01] at hv_eq
          · exact h11.trans h21.symm
      exact Prod.ext hba hc
    · intro b hb
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨(b a, fun v => if v = a then k else if b v then c1 else c0), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
        refine ⟨?_, by simp⟩
        intro u v huv
        by_cases hu : u = a <;> by_cases hv : v = a
        · subst hu hv; simp [hirr] at huv
        · subst hu; simp only [↓reduceIte, hv]
          cases b v <;> simp [hc0k.symm, hc1k.symm]
        · subst hv; simp only [hu, ↓reduceIte]
          cases b u <;> simp [hc0k, hc1k]
        · simp only [hu, hv, ↓reduceIte]
          have hne := hb u v hu hv huv
          cases hbu : b u <;> cases hbv : b v <;> simp [hbu, hbv] at hne ⊢
          · exact hc01
          · exact hc01.symm
      · ext v
        by_cases hv : v = a
        · subst hv; simp
        · simp only [hv, ↓reduceIte]
          cases b v <;> simp [hc01]
  rw [← hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool]
