import Mathlib

theorem PEqualNP.Outside.L_lib_25169 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n), a ≠ b →
      (Finset.univ.filter fun c : Fin n → Fin 3 =>
          ∀ x y, (∃ u v : Fin n, (if u = b then a else u) = x ∧ (if v = b then a else v) = y ∧ adj u v = true) → c x ≠ c y).card =
      3 * (Finset.univ.filter fun c : Fin n → Fin 3 => (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = c b).card := by
  intro n adj a b hab
  classical
  set S := Finset.univ.filter fun c : Fin n → Fin 3 =>
    ∀ x y, (∃ u v : Fin n, (if u = b then a else u) = x ∧ (if v = b then a else v) = y ∧ adj u v = true) → c x ≠ c y
  set T := Finset.univ.filter fun c : Fin n → Fin 3 =>
    (∀ u v, adj u v = true → c u ≠ c v) ∧ c a = c b
  have hcard : S.card = (Finset.univ (α := Fin 3) ×ˢ T).card := by
    refine Finset.card_bij (fun c _ => (c b, Function.update c b (c a))) ?_ ?_ ?_
    · intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_product, Finset.mem_univ, true_and, T, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · intro u v huv
        have hne := hc (if u = b then a else u) (if v = b then a else v) ⟨u, v, rfl, rfl, huv⟩
        by_cases hu : u = b <;> by_cases hv : v = b <;> simp [hu, hv] at hne ⊢
        all_goals exact hne
      · simp [hab]
    · intro c1 _ c2 _ h
      have hb : c1 b = c2 b := congrArg Prod.fst h
      have hu : Function.update c1 b (c1 a) = Function.update c2 b (c2 a) := congrArg Prod.snd h
      funext x
      by_cases hx : x = b
      · subst hx; exact hb
      · have := congrFun hu x
        simpa [hx] using this
    · intro p hp
      rcases p with ⟨col, c⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, T, Finset.mem_filter] at hp
      rcases hp with ⟨hcol, hcab⟩
      refine ⟨Function.update c b col, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro x y ⟨u, v, rfl, rfl, huv⟩
        have hne := hcol u v huv
        by_cases hu : u = b <;> by_cases hv : v = b <;> simp [hu, hv, hab] at hne ⊢
        · rwa [← hcab] at hne
        · rwa [← hcab] at hne
        · exact hne
      · refine Prod.ext (by simp) ?_
        funext x
        by_cases hx : x = b
        · subst hx; simp [hab, hcab]
        · simp [hx]
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]
