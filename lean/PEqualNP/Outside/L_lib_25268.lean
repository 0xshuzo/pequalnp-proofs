import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25268 :
    ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n),
      (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
      (∀ x y, x ≠ y → adj a x = true → adj a y = true → adj x y = true) →
      k * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
      (k - (Finset.univ.filter fun y : Fin n => adj a y = true).card) *
        (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v).card := by
  intro n k adj a hsym hirr hclq
  let S : Finset (Fin n → Fin k) :=
    Finset.univ.filter fun c => ∀ u v, adj u v = true → c u ≠ c v
  let T : Finset (Fin n → Fin k) :=
    Finset.univ.filter fun c => ∀ u v, u ≠ a → v ≠ a → adj u v = true → c u ≠ c v
  let N : Finset (Fin n) := Finset.univ.filter fun y => adj a y = true
  let free : (Fin n → Fin k) → Finset (Fin k) :=
    fun c => Finset.univ.filter fun x => ∀ y, adj a y = true → c y ≠ x
  have h1 : k * S.card = ∑ c ∈ T, (free c).card := by
    have hcard : (S ×ˢ (Finset.univ : Finset (Fin k))).card = (T.sigma free).card := by
      refine Finset.card_bij (fun p _ => (⟨Function.update p.1 a p.2, p.1 a⟩ : Σ _ : Fin n → Fin k, Fin k)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hpS, _⟩
        have hc := (Finset.mem_filter.mp hpS).2
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro u v hu hv huv
          dsimp only
          rw [Function.update_of_ne hu, Function.update_of_ne hv]
          exact hc u v huv
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro y hy
          dsimp only
          have hya : y ≠ a := by
            intro h
            subst h
            rw [hirr] at hy
            cases hy
          rw [Function.update_of_ne hya]
          exact (hc a y hy).symm
      · intro p1 _ p2 _ heq
        have h2 : p1.1 a = p2.1 a := by
          have := congrArg Sigma.snd heq
          exact this
        have h1' : Function.update p1.1 a p1.2 = Function.update p2.1 a p2.2 := by
          have := congrArg Sigma.fst heq
          exact this
        have hp2 : p1.2 = p2.2 := by
          have := congrFun h1' a
          simpa using this
        have hp1 : p1.1 = p2.1 := by
          funext i
          by_cases hi : i = a
          · subst hi; exact h2
          · have := congrFun h1' i
            simpa [Function.update_of_ne hi] using this
        exact Prod.ext hp1 hp2
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨hqT, hqf⟩
        have hcT := (Finset.mem_filter.mp hqT).2
        have hcf := (Finset.mem_filter.mp hqf).2
        refine ⟨(Function.update q.1 a q.2, q.1 a), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro u v huv
          dsimp only
          by_cases hu : u = a
          · subst hu
            have hv : v ≠ u := by
              intro h; subst h; rw [hirr] at huv; cases huv
            rw [Function.update_self, Function.update_of_ne hv]
            exact (hcf v huv).symm
          · by_cases hv : v = a
            · subst hv
              rw [Function.update_of_ne hu, Function.update_self]
              rw [hsym] at huv
              exact hcf u huv
            · rw [Function.update_of_ne hu, Function.update_of_ne hv]
              exact hcT u v hu hv huv
        · refine Sigma.ext ?_ (heq_of_eq (by simp))
          funext i
          dsimp only
          by_cases hi : i = a
          · subst hi; simp
          · simp [Function.update_of_ne hi]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hcard
    rw [Finset.card_sigma] at hcard
    exact hcard
  have h2 : ∀ c ∈ T, (free c).card = k - N.card := by
    intro c hc
    have hcT := (Finset.mem_filter.mp hc).2
    have hfeq : free c = Finset.univ \ N.image c := by
      ext x
      simp only [free, N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_image, not_exists, not_and]
    rw [hfeq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hinj : Set.InjOn c (N : Set (Fin n)) := by
      intro x hx y hy hxy
      by_contra hne
      have hx' : adj a x = true := (Finset.mem_filter.mp hx).2
      have hy' : adj a y = true := (Finset.mem_filter.mp hy).2
      have hxa : x ≠ a := by intro h; subst h; rw [hirr] at hx'; cases hx'
      have hya : y ≠ a := by intro h; subst h; rw [hirr] at hy'; cases hy'
      exact hcT x y hxa hya (hclq x y hne hx' hy') hxy
    rw [Finset.card_image_of_injOn hinj]
  change k * S.card = (k - N.card) * T.card
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
