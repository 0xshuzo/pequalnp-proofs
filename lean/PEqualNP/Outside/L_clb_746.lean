import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_746 : ∀ (n l g M : ℕ) (X Y : Finset (Finset (Fin n))) (tm : Fin M → Finset (Fin n × Bool)), 1 ≤ n → 1 ≤ g →
  (∀ x ∈ X, x.card = l) → (∀ y ∈ Y, y.card = l + g) → (∀ x ∈ X, ∀ y ∈ Y, ¬ x ⊆ y) →
  (∀ x ∈ X, ∃ a : Fin M, ∀ p ∈ tm a, (p.1 ∈ x ↔ p.2 = true)) →
  (∀ y ∈ Y, ∀ s : Finset (Fin n), s ⊆ y → s.card = l → ¬ ∃ a : Fin M, ∀ p ∈ tm a, (p.1 ∈ s ↔ p.2 = true)) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ Nat.clog 2 M + 1 + 2 * Nat.clog 2 (n + 1) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x ∈ X, ∀ y ∈ Y, (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y := by
  intro n l g M X Y tm hn _ hx_card hy_card _ hx_tm hy_tm
  classical
  have hdecode : ∀ (k m : ℕ), m < 2 ^ k →
      (Finset.range k).sum (fun i => if m.testBit i then 2 ^ i else 0) = m := by
    intro k
    induction k with
    | zero =>
      intro m hm; simp only [Finset.range_zero, Finset.sum_empty]; omega
    | succ k ih =>
      intro m hm
      rw [Finset.sum_range_succ']
      have hih := ih (m / 2) (by rw [pow_succ'] at hm; omega)
      have hshift : (Finset.range k).sum (fun i => if m.testBit (i + 1) then 2 ^ (i + 1) else 0) =
          2 * (Finset.range k).sum (fun i => if (m / 2).testBit i then 2 ^ i else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.testBit_succ, pow_succ']
        split_ifs <;> omega
      rw [hshift, hih]
      have h0 : (if m.testBit 0 then 2 ^ 0 else 0) = m % 2 := by
        rw [Nat.testBit_zero]
        have : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      rw [h0]; omega
  have hbits_eq : ∀ (k a b : ℕ), a < 2 ^ k → b < 2 ^ k →
      (∀ i < k, a.testBit i = b.testBit i) → a = b := by
    intro k a b ha hb hab
    rw [← hdecode k a ha, ← hdecode k b hb]
    exact Finset.sum_congr rfl fun i hi => by rw [hab i (Finset.mem_range.mp hi)]
  by_cases hM0 : M = 0
  · refine ⟨0, fun _ _ t => Fin.elim0 t, fun _ => ⟨0, hn⟩, Nat.zero_le _, fun t => Fin.elim0 t, ?_⟩
    intro x hx
    obtain ⟨a, _⟩ := hx_tm x hx
    exact Fin.elim0 (hM0 ▸ a)
  · have hM : 0 < M := Nat.pos_of_ne_zero hM0
    let bM : ℕ := Nat.clog 2 M
    let bN : ℕ := Nat.clog 2 (n + 1)
    let d : ℕ := bM + 1 + 2 * bN
    have hM_pow : M ≤ 2 ^ bM := Nat.le_pow_clog (by omega) M
    have hn_pow : n + 1 ≤ 2 ^ bN := Nat.le_pow_clog (by omega) (n + 1)
    let bitXor : Finset (Fin n) → ℕ → Bool := fun S i =>
      ((S.filter (fun v => v.1.testBit i)).card % 2 == 1)
    have hxor_insert : ∀ (S : Finset (Fin n)) (v : Fin n) (i : ℕ), v ∉ S →
        (bitXor (insert v S) i != bitXor S i) = v.1.testBit i := by
      intro S v i hv
      dsimp only [bitXor]
      rw [Finset.filter_insert]
      by_cases hbit : v.1.testBit i = true
      · simp only [hbit, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_filter.mp h).1)]
        have : (S.filter (fun v => v.1.testBit i)).card % 2 = 0 ∨
               (S.filter (fun v => v.1.testBit i)).card % 2 = 1 := by omega
        rcases this with h | h <;> simp [Nat.add_mod, h]
      · have hf : v.1.testBit i = false := Bool.eq_false_iff.mpr hbit
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        cases ((S.filter (fun v => v.1.testBit i)).card % 2 == 1) <;> rfl
    let pickA : Finset (Fin n) → Fin M := fun x =>
      if h : ∃ a : Fin M, ∀ p ∈ tm a, (p.1 ∈ x ↔ p.2 = true) then Classical.choose h else ⟨0, hM⟩
    let P_of : Fin M → Finset (Fin n) := fun a => ((tm a).filter (fun p => p.2 = true)).image Prod.fst
    let N_of : Fin M → Finset (Fin n) := fun a => ((tm a).filter (fun p => p.2 = false)).image Prod.fst
    let pickV : Fin M → Finset (Fin n) → Fin n := fun a y =>
      if h : (P_of a \ y).Nonempty then Classical.choose h else ⟨0, hn⟩
    let τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool := fun x y t =>
      if h1 : t.1 < bM then (pickA x).1.testBit t.1
      else if h2 : t.1 < bM + bN then bitXor x (t.1 - bM)
      else if h3 : t.1 = bM + bN then decide ((y ∩ N_of (pickA x)).card ≤ g)
      else
        let a := pickA x
        if (y ∩ N_of a).card ≤ g then (pickV a y).1.testBit (t.1 - (bM + bN + 1))
        else bitXor (y \ N_of a) (t.1 - (bM + bN + 1))
    let o : (Fin d → Bool) → Fin n := fun w =>
      let val : ℕ :=
        if w ⟨bM + bN, by omega⟩ then
          (Finset.range bN).sum (fun i =>
            if h : i < bN then if w ⟨bM + bN + 1 + i, by omega⟩ then 2 ^ i else 0 else 0)
        else
          (Finset.range bN).sum (fun i =>
            if h : i < bN then
              if (w ⟨bM + i, by omega⟩ != w ⟨bM + bN + 1 + i, by omega⟩) then 2 ^ i else 0
            else 0)
      if h : val < n then ⟨val, h⟩ else ⟨0, hn⟩
    refine ⟨d, τ, o, le_rfl, ?_, ?_⟩
    · intro t w
      by_cases h12 : t.1 < bM + bN
      · left
        intro x y y' _ _
        dsimp only [τ]
        by_cases h1 : t.1 < bM
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, h12, ↓reduceDIte]
      · right
        intro x x' y hx hx'
        have hpa : pickA x = pickA x' := by
          apply Fin.ext
          apply hbits_eq bM (pickA x).1 (pickA x').1
            (lt_of_lt_of_le (pickA x).2 hM_pow) (lt_of_lt_of_le (pickA x').2 hM_pow)
          intro i hi
          have hu : (⟨i, by omega⟩ : Fin d) < t := by change i < t.1; omega
          have heq := (hx ⟨i, by omega⟩ hu).trans (hx' ⟨i, by omega⟩ hu).symm
          dsimp only [τ] at heq
          have hi' : (⟨i, by omega⟩ : Fin d).1 < bM := hi
          simp only [hi', ↓reduceDIte] at heq
          exact heq
        dsimp only [τ]
        have h1 : ¬ t.1 < bM := by omega
        simp only [h1, h12, ↓reduceDIte, hpa]
    · intro x hx y hy hdiff
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
      have hv_mem : v ∈ x \ y := hv ▸ Finset.mem_singleton_self v
      have hvx : v ∈ x := (Finset.mem_sdiff.mp hv_mem).1
      have hvy : v ∉ y := (Finset.mem_sdiff.mp hv_mem).2
      have hax : ∀ p ∈ tm (pickA x), (p.1 ∈ x ↔ p.2 = true) := by
        have hex := hx_tm x hx
        dsimp only [pickA]
        simp only [hex, ↓reduceDIte]
        exact Classical.choose_spec hex
      set a := pickA x with ha_def
      have hPx : P_of a ⊆ x := by
        intro u hu
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp1 := (Finset.mem_filter.mp hp).1
        have hp2 := (Finset.mem_filter.mp hp).2
        exact (hax p hp1).mpr hp2
      have hNx : Disjoint (N_of a) x := by
        refine Finset.disjoint_left.mpr fun u hu hux => ?_
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        have hp1 := (Finset.mem_filter.mp hp).1
        have hp2 := (Finset.mem_filter.mp hp).2
        have htrue := (hax p hp1).mp hux
        rw [hp2] at htrue
        exact Bool.false_ne_true htrue
      have hsat_from : ∀ s : Finset (Fin n), P_of a ⊆ s → Disjoint (N_of a) s →
          ∀ p ∈ tm a, (p.1 ∈ s ↔ p.2 = true) := by
        intro s hPs hNs p hp
        cases hp2 : p.2
        · simp only [Bool.false_eq_true, iff_false]
          have hpN : p.1 ∈ N_of a := Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩, rfl⟩
          exact Finset.disjoint_left.mp hNs hpN
        · simp only [iff_true]
          have hpP : p.1 ∈ P_of a := Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩, rfl⟩
          exact hPs hpP
      have hv_lt : v.1 < 2 ^ bN := lt_of_lt_of_le (Nat.lt_succ_of_lt v.2) hn_pow
      have ho_eq_v : o (τ x y) = v := by
        have hflag : τ x y ⟨bM + bN, by omega⟩ = decide ((y ∩ N_of a).card ≤ g) := by
          dsimp only [τ]
          have h1 : ¬ (bM + bN < bM) := by omega
          have h2 : ¬ (bM + bN < bM + bN) := by omega
          simp only [h1, h2, ↓reduceDIte, ← ha_def]
        by_cases hNg : (y ∩ N_of a).card ≤ g
        · have hne : (P_of a \ y).Nonempty := by
            by_contra hne
            have hPy : P_of a ⊆ y := by
              intro u hu
              by_contra huy
              exact hne ⟨u, Finset.mem_sdiff.mpr ⟨hu, huy⟩⟩
            have hPu : P_of a ⊆ y \ N_of a := fun u hu =>
              Finset.mem_sdiff.mpr ⟨hPy hu, fun huN => Finset.disjoint_left.mp hNx huN (hPx hu)⟩
            have hy_c := hy_card y hy
            have hx_c := hx_card x hx
            have hu_lo : l ≤ (y \ N_of a).card := by
              have h1 := Finset.card_sdiff_add_card_inter y (N_of a)
              omega
            have hP_le : (P_of a).card ≤ l := hx_c ▸ Finset.card_le_card hPx
            have hrem : l - (P_of a).card ≤ ((y \ N_of a) \ P_of a).card := by
              have h1 := Finset.card_sdiff_add_card_eq_card hPu
              omega
            obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hrem
            let s := P_of a ∪ t
            have hdisj_Pt : Disjoint (P_of a) t := Finset.disjoint_right.mpr fun u hut =>
              (Finset.mem_sdiff.mp (ht_sub hut)).2
            have hs_card : s.card = l := by
              rw [Finset.card_union_of_disjoint hdisj_Pt, ht_card]; omega
            have hs_sub_u : s ⊆ y \ N_of a :=
              Finset.union_subset hPu (Finset.Subset.trans ht_sub Finset.sdiff_subset)
            have hs_sub_y : s ⊆ y := Finset.Subset.trans hs_sub_u Finset.sdiff_subset
            have hNs : Disjoint (N_of a) s := Finset.disjoint_right.mpr fun u hus =>
              (Finset.mem_sdiff.mp (hs_sub_u hus)).2
            exact hy_tm y hy s hs_sub_y hs_card ⟨a, hsat_from s Finset.subset_union_left hNs⟩
          have hpv_eq : pickV a y = v := by
            have hmem : pickV a y ∈ P_of a \ y := by
              dsimp only [pickV]; simp only [hne, ↓reduceDIte]; exact Classical.choose_spec hne
            have hsub : P_of a \ y ⊆ x \ y := Finset.sdiff_subset_sdiff hPx (Finset.Subset.refl y)
            exact Finset.mem_singleton.mp (hv ▸ hsub hmem)
          have hval : (Finset.range bN).sum (fun i =>
              if h : i < bN then if τ x y ⟨bM + bN + 1 + i, by omega⟩ then 2 ^ i else 0 else 0) = v.1 := by
            rw [← hdecode bN v.1 hv_lt]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i < bN := Finset.mem_range.mp hi
            simp only [hi', ↓reduceDIte]
            have hbit : τ x y ⟨bM + bN + 1 + i, by omega⟩ = v.1.testBit i := by
              dsimp only [τ]
              have h1 : ¬ (bM + bN + 1 + i < bM) := by omega
              have h2 : ¬ (bM + bN + 1 + i < bM + bN) := by omega
              have h3 : ¬ (bM + bN + 1 + i = bM + bN) := by omega
              have hsub_i : bM + bN + 1 + i - (bM + bN + 1) = i := by omega
              simp only [h1, h2, h3, ↓reduceDIte, ← ha_def, hNg, ↓reduceIte, hpv_eq, hsub_i]
            rw [hbit]
          dsimp only [o]
          simp only [hflag, decide_eq_true hNg, ↓reduceIte, hval, v.2, ↓reduceDIte]
        · have hyx_card : (y \ x).card = g + 1 := by
            have h1 := Finset.card_sdiff_add_card_inter x y
            have h2 := Finset.card_sdiff_add_card_inter y x
            rw [Finset.inter_comm] at h2
            have hx_c := hx_card x hx
            have hy_c := hy_card y hy
            omega
          have hyN_sub : y ∩ N_of a ⊆ y \ x := fun u hu =>
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1,
              fun hux => Finset.disjoint_left.mp hNx (Finset.mem_inter.mp hu).2 hux⟩
          have hyN_eq : y ∩ N_of a = y \ x :=
            Finset.eq_of_subset_of_card_le hyN_sub (by omega)
          have hsdiff_eq : y \ N_of a = x ∩ y := by
            ext u
            simp only [Finset.mem_sdiff, Finset.mem_inter]
            constructor
            · rintro ⟨huy, huN⟩
              have hnot : u ∉ y ∩ N_of a := fun h => huN (Finset.mem_inter.mp h).2
              rw [hyN_eq, Finset.mem_sdiff] at hnot
              exact ⟨by tauto, huy⟩
            · rintro ⟨hux, huy⟩
              exact ⟨huy, fun huN => Finset.disjoint_left.mp hNx huN hux⟩
          have hx_ins : x = insert v (x ∩ y) := by
            ext u
            simp only [Finset.mem_insert, Finset.mem_inter]
            constructor
            · intro hux
              by_cases huy : u ∈ y
              · exact Or.inr ⟨hux, huy⟩
              · exact Or.inl (Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr ⟨hux, huy⟩))
            · rintro (rfl | ⟨hux, _⟩)
              · exact hvx
              · exact hux
          have hv_not : v ∉ x ∩ y := fun h => hvy (Finset.mem_inter.mp h).2
          have hval : (Finset.range bN).sum (fun i =>
              if h : i < bN then
                if (τ x y ⟨bM + i, by omega⟩ != τ x y ⟨bM + bN + 1 + i, by omega⟩) then 2 ^ i else 0
              else 0) = v.1 := by
            rw [← hdecode bN v.1 hv_lt]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i < bN := Finset.mem_range.mp hi
            simp only [hi', ↓reduceDIte]
            have hA : τ x y ⟨bM + i, by omega⟩ = bitXor x i := by
              dsimp only [τ]
              have h1 : ¬ (bM + i < bM) := by omega
              have h2 : bM + i < bM + bN := by omega
              have hsub_i : bM + i - bM = i := by omega
              simp only [h1, h2, ↓reduceDIte, hsub_i]
            have hB : τ x y ⟨bM + bN + 1 + i, by omega⟩ = bitXor (x ∩ y) i := by
              dsimp only [τ]
              have h1 : ¬ (bM + bN + 1 + i < bM) := by omega
              have h2 : ¬ (bM + bN + 1 + i < bM + bN) := by omega
              have h3 : ¬ (bM + bN + 1 + i = bM + bN) := by omega
              have hsub_i : bM + bN + 1 + i - (bM + bN + 1) = i := by omega
              simp only [h1, h2, h3, ↓reduceDIte, ← ha_def, hNg, ↓reduceIte, hsdiff_eq, hsub_i]
            have hA' : τ x y ⟨bM + i, by omega⟩ = bitXor (insert v (x ∩ y)) i :=
              hA.trans (congrArg (fun S => bitXor S i) hx_ins)
            rw [hA', hB, hxor_insert (x ∩ y) v i hv_not]
          dsimp only [o]
          simp only [hflag, decide_eq_false hNg, Bool.false_eq_true, ↓reduceIte, hval, v.2, ↓reduceDIte]
      rw [ho_eq_v]
      exact ⟨hvx, hvy⟩
