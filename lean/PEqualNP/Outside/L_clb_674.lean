import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_674 : ∀ (n l g e : ℕ) (A B : Finset (Finset (Fin n))) (M : Finset (Fin n) × Finset (Fin n) → Finset (Fin n)),
  1 ≤ l → l + g + 1 ≤ n → e ≤ g →
  (∀ x ∈ A, x.card = l) → (∀ y ∈ B, y.card = l + g) →
  (∀ x ∈ A, ∀ y ∈ B, (x \ y).card ≠ 1) →
  (∀ p ∈ A ×ˢ B, p.1 ⊆ p.2 →
    p.1 ⊆ M p ∧ M p ⊆ p.2 ∧ (∀ x ∈ A, x ⊆ M p → x = p.1) ∧ (∀ y ∈ B, M p ⊆ y → y = p.2)) →
  ((A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2 ∧ (M p).card = l + e)).card *
      (l * (n - l - g)) ≤
    Nat.choose n (l + e) * min ((e + 1) * (n - l - e)) ((g - e + 1) * (l + e)) := by
  intro n l g e A B M hl hn heg hA hB hdiff hM
  classical
  set P := (A ×ˢ B).filter (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ⊆ p.2 ∧ (M p).card = l + e) with hP
  have memP : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 ⊆ p.2 ∧ (M p).card = l + e := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  have Mprop : ∀ p ∈ P, p.1 ⊆ M p ∧ M p ⊆ p.2 ∧ (∀ x ∈ A, x ⊆ M p → x = p.1) ∧
      (∀ y ∈ B, M p ⊆ y → y = p.2) := by
    intro p hp
    obtain ⟨h1, h2, h3, _⟩ := memP p hp
    exact hM p (Finset.mem_product.2 ⟨h1, h2⟩) h3
  have Minj : ∀ p ∈ P, ∀ q ∈ P, M p = M q → p = q := by
    intro p hp q hq h
    obtain ⟨hqA, hqB, -, -⟩ := memP q hq
    obtain ⟨-, -, hp3, hp4⟩ := Mprop p hp
    obtain ⟨hq1, hq2, -, -⟩ := Mprop q hq
    have e1 : q.1 = p.1 := hp3 q.1 hqA (by rw [h]; exact hq1)
    have e2 : q.2 = p.2 := hp4 q.2 hqB (by rw [h]; exact hq2)
    exact Prod.ext e1.symm e2.symm

  have swap : ∀ x ∈ A, ∀ y ∈ B, ∀ c : Fin n, x ⊆ insert c y → c ∈ x → c ∈ y := by
    intro x hx y hy c hxy hc
    by_contra hcy
    apply hdiff x hx y hy
    have : x \ y = {c} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hzx, hzy⟩
        have := hxy hzx
        rw [Finset.mem_insert] at this
        rcases this with h | h
        · exact h
        · exact absurd h hzy
      · rintro rfl
        exact ⟨hc, hcy⟩
    rw [this, Finset.card_singleton]
  set D : Finset (Σ _ : Finset (Fin n) × Finset (Fin n), Fin n × Fin n) := P.sigma (fun p => p.1 ×ˢ p.2ᶜ) with hD
  have cardD : D.card = P.card * (l * (n - l - g)) := by
    rw [hD, Finset.card_sigma]
    apply Finset.sum_const_nat
    intro p hp
    obtain ⟨hpA, hpB, -, -⟩ := memP p hp
    rw [Finset.card_product, Finset.card_compl, Fintype.card_fin, hA _ hpA, hB _ hpB]
    congr 1
    omega
  obtain ⟨F, hF⟩ : ∃ F : (Σ _ : Finset (Fin n) × Finset (Fin n), Fin n × Fin n) → Finset (Fin n),
      ∀ d, F d = insert d.2.2 ((M d.1).erase d.2.1) := ⟨_, fun _ => rfl⟩
  have hDf : ∀ d ∈ D, d.1 ∈ P ∧ d.2.1 ∈ d.1.1 ∧ d.2.2 ∉ d.1.2 ∧ d.2.1 ∈ M d.1 ∧ d.2.2 ∉ M d.1 ∧
      M d.1 = insert d.2.1 ((F d).erase d.2.2) ∧ (F d).card = l + e ∧ d.2.1 ∉ F d ∧ d.2.2 ∈ F d := by
    intro d hd
    rw [hD, Finset.mem_sigma, Finset.mem_product, Finset.mem_compl] at hd
    obtain ⟨hp, ha, hb⟩ := hd
    obtain ⟨hx, hy, -, -⟩ := Mprop _ hp
    have haM : d.2.1 ∈ M d.1 := hx ha
    have hbM : d.2.2 ∉ M d.1 := fun h => hb (hy h)
    have hbE : d.2.2 ∉ (M d.1).erase d.2.1 := fun h => hbM (Finset.mem_of_mem_erase h)
    refine ⟨hp, ha, hb, haM, hbM, ?_, ?_, ?_, ?_⟩
    · rw [hF, Finset.erase_insert hbE, Finset.insert_erase haM]
    · rw [hF, Finset.card_insert_of_notMem hbE, Finset.card_erase_of_mem haM, (memP _ hp).2.2.2]
      omega
    · rw [hF, Finset.mem_insert]
      rintro (h | h)
      · exact hbM (h ▸ haM)
      · exact (Finset.notMem_erase _ _) h
    · rw [hF]; exact Finset.mem_insert_self _ _
  have hinj : ∀ d ∈ D, ∀ d' ∈ D, F d = F d' → d.2 = d'.2 → d = d' := by
    rintro ⟨p, ab⟩ hd ⟨p', ab'⟩ hd' hFF hab
    obtain ⟨hp, -, -, -, -, hMp, -⟩ := hDf _ hd
    obtain ⟨hp', -, -, -, -, hMp', -⟩ := hDf _ hd'
    simp only at hab hMp hMp' hp hp'
    subst hab
    have : p = p' := Minj p hp p' hp' (by rw [hMp, hMp', hFF])
    subst this
    rfl
  set U := Finset.powersetCard (l + e) (Finset.univ : Finset (Fin n)) with hU
  have hU1 : ∀ d ∈ D, F d ∈ U := by
    intro d hd
    rw [hU, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (hDf d hd).2.2.2.2.2.2.1⟩
  have fib1 : ∀ T ∈ U, (D.filter (fun d => F d = T)).card ≤ (e + 1) * (n - l - e) := by
    intro T hT
    have hTc : T.card = l + e := (Finset.mem_powersetCard.1 hT).2
    have hcT : Tᶜ.card = n - l - e := by
      rw [Finset.card_compl, Fintype.card_fin, hTc]; omega
    rw [← hcT]
    apply Finset.card_le_mul_card_image_of_maps_to (f := fun d => d.2.1)
    · intro d hd
      rw [Finset.mem_filter] at hd
      rw [Finset.mem_compl, ← hd.2]
      exact (hDf d hd.1).2.2.2.2.2.2.2.1
    · intro a _
      set G := (D.filter (fun d => F d = T)).filter (fun d => d.2.1 = a) with hG
      rcases G.eq_empty_or_nonempty with h0 | ⟨d0, hd0⟩
      · rw [h0]; simp
      have hd0' := hd0
      rw [hG, Finset.mem_filter, Finset.mem_filter] at hd0'
      obtain ⟨⟨hd0D, hT0⟩, ha0⟩ := hd0'
      obtain ⟨hp0, hx0, hy0, haM0, hbM0, hM0, -, -, -⟩ := hDf d0 hd0D
      obtain ⟨hp0A, hp0B, -, hc0⟩ := memP _ hp0
      obtain ⟨hsub0, -, -, -⟩ := Mprop _ hp0
      calc G.card ≤ (insert d0.2.2 (M d0.1 \ d0.1.1)).card := by
            apply Finset.card_le_card_of_injOn (fun d => d.2.2)
            · intro d hd
              have hd' := hd
              rw [hG, Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hd'
              obtain ⟨⟨hdD, hTd⟩, had⟩ := hd'
              obtain ⟨hp, hx, hy, haM, hbM, hMd, -, -, hbT⟩ := hDf d hdD
              obtain ⟨hpA, hpB, hpsub, -⟩ := memP _ hp
              obtain ⟨hsub, hMy, -, -⟩ := Mprop _ hp
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_sdiff]
              by_cases hbb : d.2.2 = d0.2.2
              · exact Or.inl hbb
              right
              rw [hTd, ← hT0] at hbT
              have hbM0 : d.2.2 ∈ M d0.1 := by
                rw [hF, Finset.mem_insert] at hbT
                rcases hbT with h | h
                · exact absurd h hbb
                · exact Finset.mem_of_mem_erase h
              refine ⟨hbM0, fun hbx => hy ?_⟩
              apply swap _ hp0A _ hpB _ _ hbx
              intro z hz
              have hzM := hsub0 hz
              rw [Finset.mem_insert]
              by_cases hza : z = d0.2.1
              · right; rw [hza, ha0, ← had]; exact hpsub hx
              · have hzT : z ∈ T := by
                  rw [← hT0, hF, Finset.mem_insert]
                  exact Or.inr (Finset.mem_erase.2 ⟨hza, hzM⟩)
                rw [← hTd, hF, Finset.mem_insert] at hzT
                rcases hzT with h | h
                · left; exact h
                · right; exact hMy (Finset.mem_of_mem_erase h)
            · intro d hd d' hd' hbb
              rw [hG, Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hd hd'
              apply hinj d hd.1.1 d' hd'.1.1 (by rw [hd.1.2, hd'.1.2])
              exact Prod.ext (by rw [hd.2, hd'.2]) hbb
        _ ≤ (M d0.1 \ d0.1.1).card + 1 := Finset.card_insert_le _ _
        _ = e + 1 := by
            rw [Finset.card_sdiff_of_subset hsub0, hc0, hA _ hp0A]; omega
  have fib2 : ∀ T ∈ U, (D.filter (fun d => F d = T)).card ≤ (g - e + 1) * (l + e) := by
    intro T hT
    have hTc : T.card = l + e := (Finset.mem_powersetCard.1 hT).2
    rw [← hTc]
    apply Finset.card_le_mul_card_image_of_maps_to (f := fun d => d.2.2)
    · intro d hd
      rw [Finset.mem_filter] at hd
      rw [← hd.2]
      exact (hDf d hd.1).2.2.2.2.2.2.2.2
    · intro b _
      set G := (D.filter (fun d => F d = T)).filter (fun d => d.2.2 = b) with hG
      rcases G.eq_empty_or_nonempty with h0 | ⟨d0, hd0⟩
      · rw [h0]; simp
      have hd0' := hd0
      rw [hG, Finset.mem_filter, Finset.mem_filter] at hd0'
      obtain ⟨⟨hd0D, hT0⟩, hb0⟩ := hd0'
      obtain ⟨hp0, hx0, hy0, haM0, hbM0, hM0, -, -, -⟩ := hDf d0 hd0D
      obtain ⟨hp0A, hp0B, -, hc0⟩ := memP _ hp0
      obtain ⟨-, hMy0, -, -⟩ := Mprop _ hp0
      calc G.card ≤ (insert d0.2.1 (d0.1.2 \ M d0.1)).card := by
            apply Finset.card_le_card_of_injOn (fun d => d.2.1)
            · intro d hd
              have hd' := hd
              rw [hG, Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hd'
              obtain ⟨⟨hdD, hTd⟩, hbd⟩ := hd'
              obtain ⟨hp, hx, hy, haM, hbM, hMd, -, haT, -⟩ := hDf d hdD
              obtain ⟨hpA, hpB, hpsub, -⟩ := memP _ hp
              obtain ⟨hsub, hMy, -, -⟩ := Mprop _ hp
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_sdiff]
              by_cases haa : d.2.1 = d0.2.1
              · exact Or.inl haa
              right
              rw [hTd] at haT hMd
              rw [hT0, hb0, ← hbd] at hM0
              have haM0 : d.2.1 ∉ M d0.1 := by
                rw [hM0, Finset.mem_insert]
                rintro (h | h)
                · exact haa h
                · exact haT (Finset.mem_of_mem_erase h)
              refine ⟨?_, haM0⟩
              apply swap _ hpA _ hp0B _ _ hx
              intro z hz
              have hzM := hsub hz
              rw [hMd, Finset.mem_insert] at hzM
              rw [Finset.mem_insert]
              rcases hzM with h | h
              · left; exact h
              · right; apply hMy0; rw [hM0]; exact Finset.mem_insert_of_mem h
            · intro d hd d' hd' haa
              rw [hG, Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hd hd'
              apply hinj d hd.1.1 d' hd'.1.1 (by rw [hd.1.2, hd'.1.2])
              exact Prod.ext haa (by rw [hd.2, hd'.2])
        _ ≤ (d0.1.2 \ M d0.1).card + 1 := Finset.card_insert_le _ _
        _ = g - e + 1 := by
            rw [Finset.card_sdiff_of_subset hMy0, hc0, hB _ hp0B]; omega
  rw [← cardD]
  have hUc : U.card = Nat.choose n (l + e) := by
    rw [hU, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hUc, mul_comm]
  apply Finset.card_le_mul_card_image_of_maps_to hU1
  intro T hT
  exact le_min (fib1 T hT) (fib2 T hT)
