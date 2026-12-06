import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25594 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3), 3 ≤ n →
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ x y z, adj x y = true → adj y z = true → adj x z = true → False) →
  (∀ u v, adj u v = true → c u ≠ c v) →
  (Finset.univ.filter (fun col : Fin n → Fin 3 => ∀ u v : Fin n, adj u v = true → col u ≠ col v)).card = 6 →
  let step : Finset (Fin n) → Finset (Fin n) := fun X =>
    X ∪ Finset.univ.filter (fun v : Fin n => ∃ a ∈ X, ∃ b ∈ X, adj v a = true ∧ adj v b = true ∧ c a ≠ c b)
  ∀ u v : Fin n,
    (c u ≠ c v → Nat.iterate step n ({u, v} : Finset (Fin n)) =
      ({u, v} : Finset (Fin n)) ∪ Finset.univ.filter (fun x : Fin n => adj x u = true ∧ adj x v = true)) ∧
    Nat.iterate step n ({u, v} : Finset (Fin n)) ≠ Finset.univ := by
  intro n adj c hn3 hsym hirr htf hc hcard6
  dsimp only
  let step : Finset (Fin n) → Finset (Fin n) := fun X =>
    X ∪ Finset.univ.filter (fun v : Fin n => ∃ a ∈ X, ∃ b ∈ X, adj v a = true ∧ adj v b = true ∧ c a ≠ c b)
  have hiter_fix : ∀ (Y : Finset (Fin n)), step Y = Y → ∀ k : ℕ, Nat.iterate step k Y = Y := by
    intro Y hY k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, hY, ih]
  have hthird : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by
    decide
  intro u v
  have hpart1 : c u ≠ c v →
      Nat.iterate step n ({u, v} : Finset (Fin n)) =
        ({u, v} : Finset (Fin n)) ∪ Finset.univ.filter (fun x : Fin n => adj x u = true ∧ adj x v = true) := by
    intro hcuv
    let Y : Finset (Fin n) :=
      ({u, v} : Finset (Fin n)) ∪ Finset.univ.filter (fun x : Fin n => adj x u = true ∧ adj x v = true)
    have hstep1 : step ({u, v} : Finset (Fin n)) = Y := by
      ext x
      simp only [step, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hx | ⟨a, ha, b, hb, hxa, hxb, hcab⟩)
        · exact Or.inl hx
        · right
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hcab
          · exact ⟨hxa, hxb⟩
          · exact ⟨hxb, hxa⟩
          · exact absurd rfl hcab
      · rintro (hx | ⟨hxu, hxv⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨u, Or.inl rfl, v, Or.inr rfl, hxu, hxv, hcuv⟩
    have hfix : step Y = Y := by
      ext w
      simp only [step, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hw | ⟨a, haY, b, hbY, hwa, hwb, hcab⟩)
        · exact hw
        · simp only [Y, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_univ, true_and] at haY hbY ⊢
          rcases haY with (rfl | rfl) | ⟨hau, hav⟩
          · rcases hbY with (rfl | rfl) | ⟨hbu, hbv⟩
            · exact absurd rfl hcab
            · exact Or.inr ⟨hwa, hwb⟩
            · exact False.elim (htf w a b hwa (by rw [hsym]; exact hbu) hwb)
          · rcases hbY with (rfl | rfl) | ⟨hbu, hbv⟩
            · exact Or.inr ⟨hwb, hwa⟩
            · exact absurd rfl hcab
            · exact False.elim (htf w a b hwa (by rw [hsym]; exact hbv) hwb)
          · rcases hbY with (rfl | rfl) | ⟨hbu, hbv⟩
            · exact False.elim (htf w b a hwb (by rw [hsym]; exact hau) hwa)
            · exact False.elim (htf w b a hwb (by rw [hsym]; exact hav) hwa)
            · have heq := hthird (c u) (c v) (c a) (c b) hcuv (hc a u hau) (hc a v hav) (hc b u hbu) (hc b v hbv)
              exact absurd heq hcab
      · intro hw; exact Or.inl hw
    have hn_eq : n = (n - 1) + 1 := by omega
    have h1 : Nat.iterate step n ({u, v} : Finset (Fin n)) =
        Nat.iterate step ((n - 1) + 1) ({u, v} : Finset (Fin n)) :=
      congrArg (fun k => Nat.iterate step k ({u, v} : Finset (Fin n))) hn_eq
    rw [h1, Function.iterate_succ_apply, hstep1]
    exact hiter_fix Y hfix (n - 1)
  refine ⟨hpart1, ?_⟩
  by_cases hcuv : c u = c v
  · have hfix0 : step ({u, v} : Finset (Fin n)) = {u, v} := by
      ext w
      simp only [step, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hw | ⟨a, ha, b, hb, _, _, hcab⟩)
        · exact hw
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hcab
          · exact absurd hcuv hcab
          · exact absurd hcuv.symm hcab
          · exact absurd rfl hcab
      · intro hw; exact Or.inl hw
    rw [hiter_fix {u, v} hfix0 n]
    intro heq
    have hle : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [heq, huniv] at hle
    omega
  · rw [hpart1 hcuv]
    intro hY
    have hnotall : ∃ w0 : Fin n, w0 ∉ ({u, v} : Finset (Fin n)) := by
      by_contra hno
      push_neg at hno
      have heq : ({u, v} : Finset (Fin n)) = Finset.univ := Finset.eq_univ_of_forall hno
      have hle : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
      rw [heq, huniv] at hle
      omega
    rcases hnotall with ⟨w0, hw0_not⟩
    have hw0_in : w0 ∈ ({u, v} : Finset (Fin n)) ∪ Finset.univ.filter (fun x : Fin n => adj x u = true ∧ adj x v = true) := by
      rw [hY]; exact Finset.mem_univ w0
    have hw0_adj : adj w0 u = true ∧ adj w0 v = true := by
      rcases Finset.mem_union.mp hw0_in with h | h
      · exact absurd h hw0_not
      · exact (Finset.mem_filter.mp h).2
    have hadj_uv : adj u v = false := by
      by_contra h
      have huv : adj u v = true := Bool.eq_true_of_not_eq_false h
      exact htf w0 u v hw0_adj.1 huv hw0_adj.2
    have hcsurj : ∀ k : Fin 3, ∃ x : Fin n, c x = k := by
      intro k
      by_cases h1 : k = c u
      · exact ⟨u, h1.symm⟩
      · by_cases h2 : k = c v
        · exact ⟨v, h2.symm⟩
        · exact ⟨w0, hthird (c u) (c v) (c w0) k hcuv (hc w0 u hw0_adj.1) (hc w0 v hw0_adj.2) h1 h2⟩
    let P := Finset.univ.filter (fun col : Fin n → Fin 3 => ∀ x y : Fin n, adj x y = true → col x ≠ col y)
    let S6 := (Finset.univ : Finset (Equiv.Perm (Fin 3))).image (fun π => fun x => π (c x))
    have hS6_sub : S6 ⊆ P := by
      intro col hcol
      rcases Finset.mem_image.mp hcol with ⟨π, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro x y hxy heq
      exact hc x y hxy (π.injective heq)
    have hS6_inj : Set.InjOn (fun (π : Equiv.Perm (Fin 3)) => fun x => π (c x)) (Finset.univ : Finset (Equiv.Perm (Fin 3))) := by
      intro π1 _ π2 _ heq
      ext k
      rcases hcsurj k with ⟨x, rfl⟩
      exact congrArg Fin.val (congrFun heq x)
    have hS6_card : S6.card = 6 := by
      rw [Finset.card_image_of_injOn hS6_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      decide
    let csame : Fin n → Fin 3 := fun x => if x = u ∨ x = v then 0 else 1
    have hcsame_P : csame ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro x y hxy
      dsimp only [csame]
      split_ifs with hx hy hy
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rw [hirr] at hxy; exact Bool.noConfusion hxy
        · rw [hadj_uv] at hxy; exact Bool.noConfusion hxy
        · rw [hsym, hadj_uv] at hxy; exact Bool.noConfusion hxy
        · rw [hirr] at hxy; exact Bool.noConfusion hxy
      · decide
      · decide
      · have hx_in : x ∈ ({u, v} : Finset (Fin n)) ∪ Finset.univ.filter (fun z : Fin n => adj z u = true ∧ adj z v = true) := by
          rw [hY]; exact Finset.mem_univ x
        have hy_in : y ∈ ({u, v} : Finset (Fin n)) ∪ Finset.univ.filter (fun z : Fin n => adj z u = true ∧ adj z v = true) := by
          rw [hY]; exact Finset.mem_univ y
        have hx_adj : adj x u = true ∧ adj x v = true := by
          rcases Finset.mem_union.mp hx_in with h | h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h; exact absurd h hx
          · exact (Finset.mem_filter.mp h).2
        have hy_adj : adj y u = true ∧ adj y v = true := by
          rcases Finset.mem_union.mp hy_in with h | h
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h; exact absurd h hy
          · exact (Finset.mem_filter.mp h).2
        have hce : c x = c y := hthird (c u) (c v) (c x) (c y) hcuv
          (hc x u hx_adj.1) (hc x v hx_adj.2) (hc y u hy_adj.1) (hc y v hy_adj.2)
        exact absurd hce (hc x y hxy)
    have hcsame_not : csame ∉ S6 := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨π, _, heq⟩
      have hu0 : π (c u) = 0 := by have := congrFun heq u; simpa [csame] using this
      have hv0 : π (c v) = 0 := by have := congrFun heq v; simpa [csame] using this
      exact hcuv (π.injective (hu0.trans hv0.symm))
    have hsub7 : insert csame S6 ⊆ P := Finset.insert_subset hcsame_P hS6_sub
    have hcard7 : (insert csame S6).card = 7 := by
      rw [Finset.card_insert_of_notMem hcsame_not, hS6_card]
    have hle : 7 ≤ P.card := hcard7 ▸ Finset.card_le_card hsub7
    dsimp only [P] at hle
    omega
