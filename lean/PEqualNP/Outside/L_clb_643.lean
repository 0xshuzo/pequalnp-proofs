import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_643_aux

lemma bne_tri_true {a b c : Bool} (h : ((a != b) != c) = true) :
    a = true ∨ b = true ∨ c = true := by
  cases a <;> cases b <;> cases c <;> simp at h ⊢

lemma extInj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S₀ S : Finset α) (C : Finset β) (f : α → β) (d : β)
    (hsub : S₀ ⊆ S) (himg : ∀ u ∈ S₀, f u ∈ C) (hinj : Set.InjOn f S₀)
    (hcard : S.card ≤ C.card) :
    ∃ g : α → β, (∀ u ∈ S₀, g u = f u) ∧ (∀ u ∈ S, g u ∈ C) ∧ Set.InjOn g S := by
  have hsub_img : S₀.image f ⊆ C := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact himg a ha
  have hcard_img : (S₀.image f).card = S₀.card := Finset.card_image_of_injOn hinj
  have hle : (S \ S₀).card ≤ (C \ S₀.image f).card := by
    have h1 : (S \ S₀).card + S₀.card = S.card := Finset.card_sdiff_add_card_eq_card hsub
    have h2 : (C \ S₀.image f).card + (S₀.image f).card = C.card :=
      Finset.card_sdiff_add_card_eq_card hsub_img
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
  let e : ↥(S \ S₀) ≃ ↥T := Finset.equivOfCardEq hTcard.symm
  refine ⟨fun x => if hx : x ∈ S₀ then f x else if hx' : x ∈ S \ S₀ then (e ⟨x, hx'⟩).1 else d, ?_, ?_, ?_⟩
  · intro u hu
    simp [hu]
  · intro u hu
    by_cases hu0 : u ∈ S₀
    · simp [hu0, himg u hu0]
    · have hu' : u ∈ S \ S₀ := Finset.mem_sdiff.mpr ⟨hu, hu0⟩
      simp only [hu0, ↓reduceDIte, hu']
      exact (Finset.mem_sdiff.mp (hTsub (e ⟨u, hu'⟩).2)).1
  · intro u hu v hv heq
    by_cases hu0 : u ∈ S₀ <;> by_cases hv0 : v ∈ S₀
    · simp only [hu0, hv0, ↓reduceDIte] at heq
      exact hinj hu0 hv0 heq
    · have hv' : v ∈ S \ S₀ := Finset.mem_sdiff.mpr ⟨hv, hv0⟩
      simp only [hu0, hv0, ↓reduceDIte, hv'] at heq
      have hmem : f u ∈ S₀.image f := Finset.mem_image_of_mem f hu0
      have hnot : (e ⟨v, hv'⟩).1 ∉ S₀.image f := (Finset.mem_sdiff.mp (hTsub (e ⟨v, hv'⟩).2)).2
      exact False.elim (hnot (heq ▸ hmem))
    · have hu' : u ∈ S \ S₀ := Finset.mem_sdiff.mpr ⟨hu, hu0⟩
      simp only [hu0, hv0, ↓reduceDIte, hu'] at heq
      have hmem : f v ∈ S₀.image f := Finset.mem_image_of_mem f hv0
      have hnot : (e ⟨u, hu'⟩).1 ∉ S₀.image f := (Finset.mem_sdiff.mp (hTsub (e ⟨u, hu'⟩).2)).2
      exact False.elim (hnot (heq.symm ▸ hmem))
    · have hu' : u ∈ S \ S₀ := Finset.mem_sdiff.mpr ⟨hu, hu0⟩
      have hv' : v ∈ S \ S₀ := Finset.mem_sdiff.mpr ⟨hv, hv0⟩
      simp only [hu0, hv0, ↓reduceDIte, hu', hv'] at heq
      have hsub_eq : e ⟨u, hu'⟩ = e ⟨v, hv'⟩ := Subtype.ext heq
      exact congrArg Subtype.val (e.injective hsub_eq)

lemma case_disjoint
    (q k r : ℕ) (A T J₁ J₂ J₃ : Finset (Fin q)) (y : Fin q → Fin (k - 1))
    (b₁ b₂ b₃ : Fin q → Fin q → Bool)
    (hr2 : 2 ≤ r) (hrk : r ≤ k - 2) (hA : A.card = k - r) (hTA : T ⊆ A)
    (hy : ∀ u ∈ T, ∀ v ∈ T, y u = y v → u = v)
    (hJ₁ : J₁.card = r) (hJ₂ : J₂.card = r) (hJ₃ : J₃.card = r)
    (hd₁ : Disjoint J₁ A) (hd₂ : Disjoint J₂ A) (hd₃ : Disjoint J₃ A)
    (hd₁₂ : Disjoint J₁ J₂) (h31 : (J₃ ∩ J₁).Nonempty) (h32 : (J₃ ∩ J₂).Nonempty)
    (hb₁_sub : ∀ i j : Fin q, b₁ i j = true → i ∈ A ∪ J₁ ∧ j ∈ A ∪ J₁)
    (hb₂_sub : ∀ i j : Fin q, b₂ i j = true → i ∈ A ∪ J₂ ∧ j ∈ A ∪ J₂)
    (hb₃_sub : ∀ i j : Fin q, b₃ i j = true → i ∈ A ∪ J₃ ∧ j ∈ A ∪ J₃)
    (hb₁_full : ∀ i ∈ A ∪ J₁, ∀ j ∈ A ∪ J₁, i ≠ j → ¬ (i ∈ T ∧ j ∈ T) → b₁ i j = true)
    (hb₂_full : ∀ i ∈ A ∪ J₂, ∀ j ∈ A ∪ J₂, i ≠ j → ¬ (i ∈ T ∧ j ∈ T) → b₂ i j = true)
    (hb₃_full : ∀ i ∈ A ∪ J₃, ∀ j ∈ A ∪ J₃, i ≠ j → ¬ (i ∈ T ∧ j ∈ T) → b₃ i j = true) :
    ∃ χ : Fin q → Fin (k - 1), (∀ u ∈ T, χ u = y u) ∧
      ∀ i j : Fin q, i ≠ j → ((b₁ i j != b₂ i j) != b₃ i j) = true → χ i ≠ χ j := by
  have hk4 : 4 ≤ k := by omega
  let c0 : Fin (k - 1) := ⟨0, by omega⟩
  have hAcard_le : A.card ≤ (Finset.univ : Finset (Fin (k - 1))).card := by
    simp [hA]; omega
  obtain ⟨χA, hχA_T, _, hχA_inj⟩ :=
    extInj T A Finset.univ y c0 hTA (fun _ _ => Finset.mem_univ _)
      (fun u hu v hv h => hy u hu v hv h) hAcard_le
  let CA : Finset (Fin (k - 1)) := A.image χA
  let Crem : Finset (Fin (k - 1)) := Finset.univ \ CA
  have hCA_card : CA.card = k - r := by
    rw [Finset.card_image_of_injOn hχA_inj, hA]
  have hCrem_card : Crem.card = r - 1 := by
    have h1 : Crem.card + CA.card = (Finset.univ : Finset (Fin (k - 1))).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ CA)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hCA_gt1 : 1 < CA.card := by omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp hCA_gt1
  obtain ⟨u, hu31⟩ := h31
  obtain ⟨v, hv32⟩ := h32
  have hu3 : u ∈ J₃ := (Finset.mem_inter.mp hu31).1
  have hu1 : u ∈ J₁ := (Finset.mem_inter.mp hu31).2
  have hv3 : v ∈ J₃ := (Finset.mem_inter.mp hv32).1
  have hv2 : v ∈ J₂ := (Finset.mem_inter.mp hv32).2
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hd₁₂ hu1 (h ▸ hv2)
  have huA : u ∉ A := Finset.disjoint_left.mp hd₁ hu1
  have hvA : v ∉ A := Finset.disjoint_left.mp hd₂ hv2
  have hu2 : u ∉ J₂ := Finset.disjoint_left.mp hd₁₂ hu1
  have hv1 : v ∉ J₁ := Finset.disjoint_right.mp hd₁₂ hv2
  let J₁' : Finset (Fin q) := J₁.erase u
  let J₂' : Finset (Fin q) := J₂.erase v
  let J₃' : Finset (Fin q) := (J₃.erase u).erase v
  have hJ₁'_card : J₁'.card = r - 1 := by rw [Finset.card_erase_of_mem hu1, hJ₁]
  have hJ₂'_card : J₂'.card = r - 1 := by rw [Finset.card_erase_of_mem hv2, hJ₂]
  have hv_in_e : v ∈ J₃.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv3⟩
  have hJ₃'_card : J₃'.card = r - 2 := by
    rw [Finset.card_erase_of_mem hv_in_e, Finset.card_erase_of_mem hu3, hJ₃]; omega
  obtain ⟨χ₃, _, hχ₃_mem, hχ₃_inj⟩ :=
    extInj ∅ J₃' Crem (fun _ => c0) c0 (Finset.empty_subset _) (by simp)
      (by intro a ha; simp at ha) (by omega)
  let I₁ : Finset (Fin q) := J₃' ∩ J₁'
  obtain ⟨χ₁, hχ₁_I, hχ₁_mem, hχ₁_inj⟩ :=
    extInj I₁ J₁' Crem χ₃ c0 Finset.inter_subset_right
      (fun x hx => hχ₃_mem x (Finset.mem_inter.mp hx).1)
      (hχ₃_inj.mono (by intro x hx; exact (Finset.mem_inter.mp hx).1))
      (by omega)
  let I₂ : Finset (Fin q) := J₃' ∩ J₂'
  obtain ⟨χ₂, hχ₂_I, hχ₂_mem, hχ₂_inj⟩ :=
    extInj I₂ J₂' Crem χ₃ c0 Finset.inter_subset_right
      (fun x hx => hχ₃_mem x (Finset.mem_inter.mp hx).1)
      (hχ₃_inj.mono (by intro x hx; exact (Finset.mem_inter.mp hx).1))
      (by omega)
  let χ : Fin q → Fin (k - 1) := fun x =>
    if x ∈ A then χA x
    else if x = u then c₁
    else if x = v then c₂
    else if x ∈ J₁' then χ₁ x
    else if x ∈ J₂' then χ₂ x
    else χ₃ x
  have hχ_A : ∀ x ∈ A, χ x = χA x := fun x hx => by simp [χ, hx]
  have hχ_u : χ u = c₁ := by simp [χ, huA]
  have hχ_v : χ v = c₂ := by simp [χ, hvA, huv.symm]
  have hχ_J₁' : ∀ x ∈ J₁', χ x = χ₁ x := by
    intro x hx
    have hx1 : x ∈ J₁ := Finset.mem_of_mem_erase hx
    have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
    have hxA : x ∉ A := Finset.disjoint_left.mp hd₁ hx1
    have hxv : x ≠ v := fun h => hv1 (h ▸ hx1)
    simp [χ, hxA, hxu, hxv, hx]
  have hχ_J₂' : ∀ x ∈ J₂', χ x = χ₂ x := by
    intro x hx
    have hx2 : x ∈ J₂ := Finset.mem_of_mem_erase hx
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    have hxA : x ∉ A := Finset.disjoint_left.mp hd₂ hx2
    have hxu : x ≠ u := fun h => hu2 (h ▸ hx2)
    have hxJ₁' : x ∉ J₁' := fun h => Finset.disjoint_left.mp hd₁₂ (Finset.mem_of_mem_erase h) hx2
    simp [χ, hxA, hxu, hxv, hxJ₁', hx]
  have hχ_J₃' : ∀ x ∈ J₃', χ x = χ₃ x := by
    intro x hx
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    have hx' : x ∈ J₃.erase u := (Finset.mem_erase.mp hx).2
    have hxu : x ≠ u := (Finset.mem_erase.mp hx').1
    have hx3 : x ∈ J₃ := (Finset.mem_erase.mp hx').2
    have hxA : x ∉ A := Finset.disjoint_left.mp hd₃ hx3
    by_cases hx1 : x ∈ J₁'
    · rw [hχ_J₁' x hx1, hχ₁_I x (Finset.mem_inter.mpr ⟨hx, hx1⟩)]
    · by_cases hx2 : x ∈ J₂'
      · rw [hχ_J₂' x hx2, hχ₂_I x (Finset.mem_inter.mpr ⟨hx, hx2⟩)]
      · simp [χ, hxA, hxu, hxv, hx1, hx2]
  have hχ_mem_CA : ∀ x, x ∈ A ∨ x = u ∨ x = v → χ x ∈ CA := by
    intro x hx
    rcases hx with hxA | rfl | rfl
    · rw [hχ_A x hxA]; exact Finset.mem_image_of_mem χA hxA
    · rw [hχ_u]; exact hc₁
    · rw [hχ_v]; exact hc₂
  have hχ_not_CA : ∀ x, x ∈ J₁' ∨ x ∈ J₂' ∨ x ∈ J₃' → χ x ∉ CA := by
    intro x hx
    rcases hx with h | h | h
    · rw [hχ_J₁' x h]; exact (Finset.mem_sdiff.mp (hχ₁_mem x h)).2
    · rw [hχ_J₂' x h]; exact (Finset.mem_sdiff.mp (hχ₂_mem x h)).2
    · rw [hχ_J₃' x h]; exact (Finset.mem_sdiff.mp (hχ₃_mem x h)).2
  have hno_edge_Au : ∀ a ∈ A, ∀ i j : Fin q, (i = a ∧ j = u ∨ i = u ∧ j = a) →
      ((b₁ i j != b₂ i j) != b₃ i j) = false := by
    intro a ha i j hij
    have hne : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact fun h => huA (h ▸ ha); exact fun h => huA (h.symm ▸ ha)]
    have hnotT : ¬ (i ∈ T ∧ j ∈ T) := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => huA (hTA h.2)
      · exact fun h => huA (hTA h.1)
    have h1 : b₁ i j = true := by
      apply hb₁_full i _ j _ hne hnotT <;>
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hu1]
    have h3 : b₃ i j = true := by
      apply hb₃_full i _ j _ hne hnotT <;>
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hu3]
    have h2 : b₂ i j = false := by
      cases hb : b₂ i j with
      | false => rfl
      | true =>
        have hmem := hb₂_sub i j hb
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases Finset.mem_union.mp hmem.2 with h | h <;> contradiction
        · rcases Finset.mem_union.mp hmem.1 with h | h <;> contradiction
    simp [h1, h2, h3]
  have hno_edge_Av : ∀ a ∈ A, ∀ i j : Fin q, (i = a ∧ j = v ∨ i = v ∧ j = a) →
      ((b₁ i j != b₂ i j) != b₃ i j) = false := by
    intro a ha i j hij
    have hne : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact fun h => hvA (h ▸ ha); exact fun h => hvA (h.symm ▸ ha)]
    have hnotT : ¬ (i ∈ T ∧ j ∈ T) := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => hvA (hTA h.2)
      · exact fun h => hvA (hTA h.1)
    have h2 : b₂ i j = true := by
      apply hb₂_full i _ j _ hne hnotT <;>
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hv2]
    have h3 : b₃ i j = true := by
      apply hb₃_full i _ j _ hne hnotT <;>
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hv3]
    have h1 : b₁ i j = false := by
      cases hb : b₁ i j with
      | false => rfl
      | true =>
        have hmem := hb₁_sub i j hb
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases Finset.mem_union.mp hmem.2 with h | h <;> contradiction
        · rcases Finset.mem_union.mp hmem.1 with h | h <;> contradiction
    simp [h1, h2, h3]
  refine ⟨χ, ?_, ?_⟩
  · intro x hx
    rw [hχ_A x (hTA hx), hχA_T x hx]
  · intro i j hij hxor heq
    have hone : b₁ i j = true ∨ b₂ i j = true ∨ b₃ i j = true := bne_tri_true hxor
    have hmem_all : ∀ x, x ∈ A ∪ J₁ ∨ x ∈ A ∪ J₂ ∨ x ∈ A ∪ J₃ →
        (x ∈ A ∨ x = u ∨ x = v) ∨ (x ∈ J₁' ∨ x ∈ J₂' ∨ x ∈ J₃') := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl (Or.inl hxA)
      · by_cases hxu : x = u
        · exact Or.inl (Or.inr (Or.inl hxu))
        · by_cases hxv : x = v
          · exact Or.inl (Or.inr (Or.inr hxv))
          · right
            rcases hx with h | h | h
            · left
              exact Finset.mem_erase.mpr ⟨hxu, (Finset.mem_union.mp h).resolve_left hxA⟩
            · right; left
              exact Finset.mem_erase.mpr ⟨hxv, (Finset.mem_union.mp h).resolve_left hxA⟩
            · right; right
              exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, (Finset.mem_union.mp h).resolve_left hxA⟩⟩
    have hi_in : i ∈ A ∪ J₁ ∨ i ∈ A ∪ J₂ ∨ i ∈ A ∪ J₃ := by
      rcases hone with h | h | h
      · exact Or.inl (hb₁_sub i j h).1
      · exact Or.inr (Or.inl (hb₂_sub i j h).1)
      · exact Or.inr (Or.inr (hb₃_sub i j h).1)
    have hj_in : j ∈ A ∪ J₁ ∨ j ∈ A ∪ J₂ ∨ j ∈ A ∪ J₃ := by
      rcases hone with h | h | h
      · exact Or.inl (hb₁_sub i j h).2
      · exact Or.inr (Or.inl (hb₂_sub i j h).2)
      · exact Or.inr (Or.inr (hb₃_sub i j h).2)
    rcases hmem_all i hi_in with hiA | hiJ <;> rcases hmem_all j hj_in with hjA | hjJ
    · rcases hiA with hiA | hiu | hiv <;> rcases hjA with hjA | hju | hjv
      · rw [hχ_A i hiA, hχ_A j hjA] at heq
        exact hij (hχA_inj hiA hjA heq)
      · exact Bool.false_ne_true (hno_edge_Au i hiA i j (Or.inl ⟨rfl, hju⟩) ▸ hxor)
      · exact Bool.false_ne_true (hno_edge_Av i hiA i j (Or.inl ⟨rfl, hjv⟩) ▸ hxor)
      · exact Bool.false_ne_true (hno_edge_Au j hjA i j (Or.inr ⟨hiu, rfl⟩) ▸ hxor)
      · exact hij (hiu.trans hju.symm)
      · rw [hiu, hjv, hχ_u, hχ_v] at heq; exact hc12 heq
      · exact Bool.false_ne_true (hno_edge_Av j hjA i j (Or.inr ⟨hiv, rfl⟩) ▸ hxor)
      · rw [hiv, hju, hχ_v, hχ_u] at heq; exact hc12 heq.symm
      · exact hij (hiv.trans hjv.symm)
    · exact hχ_not_CA j hjJ (heq ▸ hχ_mem_CA i hiA)
    · exact hχ_not_CA i hiJ (heq.symm ▸ hχ_mem_CA j hjA)
    · have hi_not : ¬ (i ∈ A ∨ i = u ∨ i = v) := fun h => hχ_not_CA i hiJ (hχ_mem_CA i h)
      have hj_not : ¬ (j ∈ A ∨ j = u ∨ j = v) := fun h => hχ_not_CA j hjJ (hχ_mem_CA j h)
      push_neg at hi_not hj_not
      rcases hone with h | h | h
      · have hi1 : i ∈ J₁' := Finset.mem_erase.mpr ⟨hi_not.2.1, (Finset.mem_union.mp (hb₁_sub i j h).1).resolve_left hi_not.1⟩
        have hj1 : j ∈ J₁' := Finset.mem_erase.mpr ⟨hj_not.2.1, (Finset.mem_union.mp (hb₁_sub i j h).2).resolve_left hj_not.1⟩
        rw [hχ_J₁' i hi1, hχ_J₁' j hj1] at heq
        exact hij (hχ₁_inj hi1 hj1 heq)
      · have hi2 : i ∈ J₂' := Finset.mem_erase.mpr ⟨hi_not.2.2, (Finset.mem_union.mp (hb₂_sub i j h).1).resolve_left hi_not.1⟩
        have hj2 : j ∈ J₂' := Finset.mem_erase.mpr ⟨hj_not.2.2, (Finset.mem_union.mp (hb₂_sub i j h).2).resolve_left hj_not.1⟩
        rw [hχ_J₂' i hi2, hχ_J₂' j hj2] at heq
        exact hij (hχ₂_inj hi2 hj2 heq)
      · have hi3 : i ∈ J₃' := Finset.mem_erase.mpr ⟨hi_not.2.2, Finset.mem_erase.mpr ⟨hi_not.2.1, (Finset.mem_union.mp (hb₃_sub i j h).1).resolve_left hi_not.1⟩⟩
        have hj3 : j ∈ J₃' := Finset.mem_erase.mpr ⟨hj_not.2.2, Finset.mem_erase.mpr ⟨hj_not.2.1, (Finset.mem_union.mp (hb₃_sub i j h).2).resolve_left hj_not.1⟩⟩
        rw [hχ_J₃' i hi3, hχ_J₃' j hj3] at heq
        exact hij (hχ₃_inj hi3 hj3 heq)

lemma case_triangle
    (q k r : ℕ) (A T J₁ J₂ J₃ : Finset (Fin q)) (y : Fin q → Fin (k - 1))
    (b₁ b₂ b₃ : Fin q → Fin q → Bool)
    (hr2 : 2 ≤ r) (hrk : r ≤ k - 2) (hA : A.card = k - r) (hTA : T ⊆ A)
    (hy : ∀ u ∈ T, ∀ v ∈ T, y u = y v → u = v)
    (hJ₁ : J₁.card = r) (hJ₂ : J₂.card = r) (hJ₃ : J₃.card = r)
    (hd₁ : Disjoint J₁ A) (hd₂ : Disjoint J₂ A) (hd₃ : Disjoint J₃ A)
    (hr_eq : r = 2)
    (h12 : (J₁ ∩ J₂).card = 1) (h23 : (J₂ ∩ J₃).card = 1) (h13 : (J₁ ∩ J₃).card = 1)
    (h123 : J₁ ∩ J₂ ∩ J₃ = ∅)
    (hb₁_sub : ∀ i j : Fin q, b₁ i j = true → i ∈ A ∪ J₁ ∧ j ∈ A ∪ J₁)
    (hb₂_sub : ∀ i j : Fin q, b₂ i j = true → i ∈ A ∪ J₂ ∧ j ∈ A ∪ J₂)
    (hb₃_sub : ∀ i j : Fin q, b₃ i j = true → i ∈ A ∪ J₃ ∧ j ∈ A ∪ J₃)
    (hb₁_full : ∀ i ∈ A ∪ J₁, ∀ j ∈ A ∪ J₁, i ≠ j → ¬ (i ∈ T ∧ j ∈ T) → b₁ i j = true)
    (hb₂_full : ∀ i ∈ A ∪ J₂, ∀ j ∈ A ∪ J₂, i ≠ j → ¬ (i ∈ T ∧ j ∈ T) → b₂ i j = true)
    (hb₃_full : ∀ i ∈ A ∪ J₃, ∀ j ∈ A ∪ J₃, i ≠ j → ¬ (i ∈ T ∧ j ∈ T) → b₃ i j = true) :
    ∃ χ : Fin q → Fin (k - 1), (∀ u ∈ T, χ u = y u) ∧
      ∀ i j : Fin q, i ≠ j → ((b₁ i j != b₂ i j) != b₃ i j) = true → χ i ≠ χ j := by
  have hk4 : 4 ≤ k := by omega
  let c0 : Fin (k - 1) := ⟨0, by omega⟩
  let c1 : Fin (k - 1) := ⟨1, by omega⟩
  let c2 : Fin (k - 1) := ⟨2, by omega⟩
  have hAcard_le : A.card ≤ (Finset.univ : Finset (Fin (k - 1))).card := by
    simp [hA]; omega
  obtain ⟨χA, hχA_T, _, hχA_inj⟩ :=
    extInj T A Finset.univ y c0 hTA (fun _ _ => Finset.mem_univ _)
      (fun u hu v hv h => hy u hu v hv h) hAcard_le
  obtain ⟨z₃, hz₃⟩ := Finset.card_eq_one.mp h12
  obtain ⟨z₁, hz₁⟩ := Finset.card_eq_one.mp h23
  obtain ⟨z₂, hz₂⟩ := Finset.card_eq_one.mp h13
  have hz₃_mem : z₃ ∈ J₁ ∧ z₃ ∈ J₂ := Finset.mem_inter.mp (hz₃.symm ▸ Finset.mem_singleton_self z₃)
  have hz₁_mem : z₁ ∈ J₂ ∧ z₁ ∈ J₃ := Finset.mem_inter.mp (hz₁.symm ▸ Finset.mem_singleton_self z₁)
  have hz₂_mem : z₂ ∈ J₁ ∧ z₂ ∈ J₃ := Finset.mem_inter.mp (hz₂.symm ▸ Finset.mem_singleton_self z₂)
  have hnot123 : ∀ x, x ∈ J₁ → x ∈ J₂ → x ∈ J₃ → False := by
    intro x h1 h2 h3
    have hx : x ∈ J₁ ∩ J₂ ∩ J₃ := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, h3⟩
    rw [h123] at hx
    exact Finset.notMem_empty x hx
  have hz₁_n1 : z₁ ∉ J₁ := fun h => hnot123 z₁ h hz₁_mem.1 hz₁_mem.2
  have hz₂_n2 : z₂ ∉ J₂ := fun h => hnot123 z₂ hz₂_mem.1 h hz₂_mem.2
  have hz₃_n3 : z₃ ∉ J₃ := fun h => hnot123 z₃ hz₃_mem.1 hz₃_mem.2 h
  have h12_ne : z₁ ≠ z₂ := fun h => hz₁_n1 (h ▸ hz₂_mem.1)
  have h13_ne : z₁ ≠ z₃ := fun h => hz₁_n1 (h ▸ hz₃_mem.1)
  have h23_ne : z₂ ≠ z₃ := fun h => hz₂_n2 (h ▸ hz₃_mem.2)
  have hJ₁_eq : ({z₂, z₃} : Finset (Fin q)) = J₁ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hz₂_mem.1; exact hz₃_mem.1
    · rw [Finset.card_pair h23_ne, hJ₁, hr_eq]
  have hJ₂_eq : ({z₁, z₃} : Finset (Fin q)) = J₂ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hz₁_mem.1; exact hz₃_mem.2
    · rw [Finset.card_pair h13_ne, hJ₂, hr_eq]
  have hJ₃_eq : ({z₁, z₂} : Finset (Fin q)) = J₃ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hz₁_mem.2; exact hz₂_mem.2
    · rw [Finset.card_pair h12_ne, hJ₃, hr_eq]
  have hz₁A : z₁ ∉ A := Finset.disjoint_left.mp hd₂ hz₁_mem.1
  have hz₂A : z₂ ∉ A := Finset.disjoint_left.mp hd₁ hz₂_mem.1
  have hz₃A : z₃ ∉ A := Finset.disjoint_left.mp hd₁ hz₃_mem.1
  let χ : Fin q → Fin (k - 1) := fun x =>
    if x ∈ A then χA x
    else if x = z₁ then c0
    else if x = z₂ then c1
    else c2
  have hno_Az : ∀ a ∈ A, ∀ z ∈ ({z₁, z₂, z₃} : Finset (Fin q)),
      ∀ i j : Fin q, (i = a ∧ j = z ∨ i = z ∧ j = a) →
      ((b₁ i j != b₂ i j) != b₃ i j) = false := by
    intro a ha z hz i j hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · have hne : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact fun h => hz₁A (h ▸ ha); exact fun h => hz₁A (h.symm ▸ ha)]
      have hnotT : ¬ (i ∈ T ∧ j ∈ T) := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fun h => hz₁A (hTA h.2)
        · exact fun h => hz₁A (hTA h.1)
      have h2 : b₂ i j = true := hb₂_full i (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₁_mem.1])
        j (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₁_mem.1]) hne hnotT
      have h3 : b₃ i j = true := hb₃_full i (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₁_mem.2])
        j (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₁_mem.2]) hne hnotT
      have h1 : b₁ i j = false := by
        cases hb : b₁ i j with
        | false => rfl
        | true =>
          have hm := hb₁_sub i j hb
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases Finset.mem_union.mp hm.2 with h | h <;> contradiction
          · rcases Finset.mem_union.mp hm.1 with h | h <;> contradiction
      simp [h1, h2, h3]
    · have hne : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact fun h => hz₂A (h ▸ ha); exact fun h => hz₂A (h.symm ▸ ha)]
      have hnotT : ¬ (i ∈ T ∧ j ∈ T) := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fun h => hz₂A (hTA h.2)
        · exact fun h => hz₂A (hTA h.1)
      have h1 : b₁ i j = true := hb₁_full i (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₂_mem.1])
        j (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₂_mem.1]) hne hnotT
      have h3 : b₃ i j = true := hb₃_full i (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₂_mem.2])
        j (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₂_mem.2]) hne hnotT
      have h2 : b₂ i j = false := by
        cases hb : b₂ i j with
        | false => rfl
        | true =>
          have hm := hb₂_sub i j hb
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases Finset.mem_union.mp hm.2 with h | h <;> contradiction
          · rcases Finset.mem_union.mp hm.1 with h | h <;> contradiction
      simp [h1, h2, h3]
    · have hne : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact fun h => hz₃A (h ▸ ha); exact fun h => hz₃A (h.symm ▸ ha)]
      have hnotT : ¬ (i ∈ T ∧ j ∈ T) := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fun h => hz₃A (hTA h.2)
        · exact fun h => hz₃A (hTA h.1)
      have h1 : b₁ i j = true := hb₁_full i (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₃_mem.1])
        j (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₃_mem.1]) hne hnotT
      have h2 : b₂ i j = true := hb₂_full i (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₃_mem.2])
        j (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hz₃_mem.2]) hne hnotT
      have h3 : b₃ i j = false := by
        cases hb : b₃ i j with
        | false => rfl
        | true =>
          have hm := hb₃_sub i j hb
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases Finset.mem_union.mp hm.2 with h | h <;> contradiction
          · rcases Finset.mem_union.mp hm.1 with h | h <;> contradiction
      simp [h1, h2, h3]
  refine ⟨χ, ?_, ?_⟩
  · intro x hx
    simp [χ, hTA hx, hχA_T x hx]
  · intro i j hij hxor heq
    have hone : b₁ i j = true ∨ b₂ i j = true ∨ b₃ i j = true := bne_tri_true hxor
    have hmem_z : ∀ x, x ∈ A ∪ J₁ ∨ x ∈ A ∪ J₂ ∨ x ∈ A ∪ J₃ →
        x ∈ A ∨ x = z₁ ∨ x = z₂ ∨ x = z₃ := by
      intro x hx
      rw [← hJ₁_eq, ← hJ₂_eq, ← hJ₃_eq] at hx
      rcases hx with h | h | h <;> rcases Finset.mem_union.mp h with hA' | hJ'
      · exact Or.inl hA'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hJ'
        rcases hJ' with rfl | rfl <;> tauto
      · exact Or.inl hA'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hJ'
        rcases hJ' with rfl | rfl <;> tauto
      · exact Or.inl hA'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hJ'
        rcases hJ' with rfl | rfl <;> tauto
    have hi_m : i ∈ A ∨ i = z₁ ∨ i = z₂ ∨ i = z₃ := hmem_z i (by
      rcases hone with h | h | h
      · exact Or.inl (hb₁_sub i j h).1
      · exact Or.inr (Or.inl (hb₂_sub i j h).1)
      · exact Or.inr (Or.inr (hb₃_sub i j h).1))
    have hj_m : j ∈ A ∨ j = z₁ ∨ j = z₂ ∨ j = z₃ := hmem_z j (by
      rcases hone with h | h | h
      · exact Or.inl (hb₁_sub i j h).2
      · exact Or.inr (Or.inl (hb₂_sub i j h).2)
      · exact Or.inr (Or.inr (hb₃_sub i j h).2))
    rcases hi_m with hiA | hi1 | hi2 | hi3 <;> rcases hj_m with hjA | hj1 | hj2 | hj3
    · simp only [χ, hiA, hjA, ↓reduceIte] at heq
      exact hij (hχA_inj hiA hjA heq)
    · exact Bool.false_ne_true (hno_Az i hiA z₁ (by simp) i j (Or.inl ⟨rfl, hj1⟩) ▸ hxor)
    · exact Bool.false_ne_true (hno_Az i hiA z₂ (by simp) i j (Or.inl ⟨rfl, hj2⟩) ▸ hxor)
    · exact Bool.false_ne_true (hno_Az i hiA z₃ (by simp) i j (Or.inl ⟨rfl, hj3⟩) ▸ hxor)
    · exact Bool.false_ne_true (hno_Az j hjA z₁ (by simp) i j (Or.inr ⟨hi1, rfl⟩) ▸ hxor)
    · exact hij (hi1.trans hj1.symm)
    · rw [hi1, hj2] at heq
      simp only [χ, hz₁A, hz₂A, h12_ne.symm, ↓reduceIte, c0, c1, Fin.mk.injEq] at heq; omega
    · rw [hi1, hj3] at heq
      simp only [χ, hz₁A, hz₃A, h13_ne.symm, h23_ne.symm, ↓reduceIte, c0, c2, Fin.mk.injEq] at heq; omega
    · exact Bool.false_ne_true (hno_Az j hjA z₂ (by simp) i j (Or.inr ⟨hi2, rfl⟩) ▸ hxor)
    · rw [hi2, hj1] at heq
      simp only [χ, hz₁A, hz₂A, h12_ne.symm, ↓reduceIte, c0, c1, Fin.mk.injEq] at heq; omega
    · exact hij (hi2.trans hj2.symm)
    · rw [hi2, hj3] at heq
      simp only [χ, hz₂A, hz₃A, h12_ne.symm, h13_ne.symm, h23_ne.symm, ↓reduceIte, c1, c2, Fin.mk.injEq] at heq; omega
    · exact Bool.false_ne_true (hno_Az j hjA z₃ (by simp) i j (Or.inr ⟨hi3, rfl⟩) ▸ hxor)
    · rw [hi3, hj1] at heq
      simp only [χ, hz₁A, hz₃A, h13_ne.symm, h23_ne.symm, ↓reduceIte, c0, c2, Fin.mk.injEq] at heq; omega
    · rw [hi3, hj2] at heq
      simp only [χ, hz₂A, hz₃A, h12_ne.symm, h13_ne.symm, h23_ne.symm, ↓reduceIte, c1, c2, Fin.mk.injEq] at heq; omega
    · exact hij (hi3.trans hj3.symm)

end PEqualNP.Outside.L_clb_643_aux

theorem PEqualNP.Outside.L_clb_643 :
∀ (q k r : ℕ) (A T J₁ J₂ J₃ : Finset (Fin q)) (y : Fin q → Fin (k - 1)) (b₁ b₂ b₃ : Fin q → Fin q → Bool),
  2 ≤ r → r ≤ k - 2 → A.card = k - r → T ⊆ A → (∀ u ∈ T, ∀ v ∈ T, y u = y v → u = v) →
  J₁.card = r → J₂.card = r → J₃.card = r → Disjoint J₁ A → Disjoint J₂ A → Disjoint J₃ A →
  ((Disjoint J₁ J₂ ∧ (J₃ ∩ J₁).Nonempty ∧ (J₃ ∩ J₂).Nonempty) ∨
    (r = 2 ∧ (J₁ ∩ J₂).card = 1 ∧ (J₂ ∩ J₃).card = 1 ∧ (J₁ ∩ J₃).card = 1 ∧ J₁ ∩ J₂ ∩ J₃ = ∅)) →
  (∀ i j : Fin q, b₁ i j = true → i ∈ A ∪ J₁ ∧ j ∈ A ∪ J₁) →
  (∀ i j : Fin q, b₂ i j = true → i ∈ A ∪ J₂ ∧ j ∈ A ∪ J₂) →
  (∀ i j : Fin q, b₃ i j = true → i ∈ A ∪ J₃ ∧ j ∈ A ∪ J₃) →
  (∀ i ∈ A ∪ J₁, ∀ j ∈ A ∪ J₁, i ≠ j → ¬ (i ∈ T ∧ j ∈ T) → b₁ i j = true) →
  (∀ i ∈ A ∪ J₂, ∀ j ∈ A ∪ J₂, i ≠ j → ¬ (i ∈ T ∧ j ∈ T) → b₂ i j = true) →
  (∀ i ∈ A ∪ J₃, ∀ j ∈ A ∪ J₃, i ≠ j → ¬ (i ∈ T ∧ j ∈ T) → b₃ i j = true) →
  ∃ χ : Fin q → Fin (k - 1), (∀ u ∈ T, χ u = y u) ∧
    ∀ i j : Fin q, i ≠ j → ((b₁ i j != b₂ i j) != b₃ i j) = true → χ i ≠ χ j := by
  intro q k r A T J₁ J₂ J₃ y b₁ b₂ b₃ hr2 hrk hA hTA hy hJ₁ hJ₂ hJ₃ hd₁ hd₂ hd₃ hcase
    hb₁_sub hb₂_sub hb₃_sub hb₁_full hb₂_full hb₃_full
  rcases hcase with ⟨hd₁₂, h31, h32⟩ | ⟨hr_eq, h12, h23, h13, h123⟩
  · exact PEqualNP.Outside.L_clb_643_aux.case_disjoint q k r A T J₁ J₂ J₃ y b₁ b₂ b₃
      hr2 hrk hA hTA hy hJ₁ hJ₂ hJ₃ hd₁ hd₂ hd₃ hd₁₂ h31 h32
      hb₁_sub hb₂_sub hb₃_sub hb₁_full hb₂_full hb₃_full
  · exact PEqualNP.Outside.L_clb_643_aux.case_triangle q k r A T J₁ J₂ J₃ y b₁ b₂ b₃
      hr2 hrk hA hTA hy hJ₁ hJ₂ hJ₃ hd₁ hd₂ hd₃ hr_eq h12 h23 h13 h123
      hb₁_sub hb₂_sub hb₃_sub hb₁_full hb₂_full hb₃_full
