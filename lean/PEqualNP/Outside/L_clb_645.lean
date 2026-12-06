import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_645_aux

lemma bne_tri_true {a b c : Bool} (h : ((a != b) != c) = true) :
    a = true ∨ b = true ∨ c = true := by
  cases a <;> cases b <;> cases c <;> simp at h ⊢

lemma zmod2_vec_add_self {d : ℕ} (v : Fin d → ZMod 2) : v + v = 0 := by
  funext i
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h (v i)

lemma exists_finset_sum_eq_of_mem_span {a d : ℕ} (w : Fin a → (Fin d → ZMod 2))
    (t : Fin d → ZMod 2) (S : Set (Fin a))
    (ht : t ∈ Submodule.span (ZMod 2) (Set.image w S)) :
    ∃ J : Finset (Fin a), (∀ j ∈ J, j ∈ S) ∧ (∑ j ∈ J, w j) = t := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨{j}, fun j' hj' => by simp only [Finset.mem_singleton] at hj'; exact hj' ▸ hj, by simp⟩
  · exact ⟨∅, by simp, by simp⟩
  · rintro x y _ _ ⟨J₁, hJ₁S, rfl⟩ ⟨J₂, hJ₂S, rfl⟩
    let J := (J₁ \ J₂) ∪ (J₂ \ J₁)
    refine ⟨J, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_union.mp hj with h | h
      · exact hJ₁S j (Finset.mem_sdiff.mp h).1
      · exact hJ₂S j (Finset.mem_sdiff.mp h).1
    · have hsum_ite : ∀ X : Finset (Fin a), (∑ j ∈ X, w j) = ∑ j : Fin a, if j ∈ X then w j else 0 := by
        intro X; rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum_ite J, hsum_ite J₁, hsum_ite J₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : j ∈ J₁ <;> by_cases h2 : j ∈ J₂ <;> simp [J, h1, h2, zmod2_vec_add_self]
  · rintro c x _ ⟨J, hJS, rfl⟩
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨J, hJS, by simp⟩

lemma mem_span_of_finset_sum_eq {a d : ℕ} (w : Fin a → (Fin d → ZMod 2))
    (t : Fin d → ZMod 2) (S : Set (Fin a)) (J : Finset (Fin a))
    (hJS : ∀ j ∈ J, j ∈ S) (hsum : (∑ j ∈ J, w j) = t) :
    t ∈ Submodule.span (ZMod 2) (Set.image w S) := by
  rw [← hsum]
  exact Submodule.sum_mem _ fun j hj => Submodule.subset_span ⟨j, hJS j hj, rfl⟩

lemma sum_xor3_eq {a d : ℕ} (w : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
    (J₁ J₂ J₃ : Finset (Fin a))
    (h1 : (∑ j ∈ J₁, w j) = t) (h2 : (∑ j ∈ J₂, w j) = t) (h3 : (∑ j ∈ J₃, w j) = t) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin a => ((decide (j ∈ J₁) != decide (j ∈ J₂)) != decide (j ∈ J₃)) = true), w j) = t := by
  have hsum_ite : ∀ X : Finset (Fin a), (∑ j ∈ X, w j) = ∑ j : Fin a, if j ∈ X then w j else 0 := by
    intro X; rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hadd : (∑ j ∈ J₁, w j) + (∑ j ∈ J₂, w j) + (∑ j ∈ J₃, w j) = t := by
    rw [h1, h2, h3, zmod2_vec_add_self, zero_add]
  rw [← hadd, hsum_ite, hsum_ite J₁, hsum_ite J₂, hsum_ite J₃, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj1 : j ∈ J₁ <;> by_cases hj2 : j ∈ J₂ <;> by_cases hj3 : j ∈ J₃ <;>
    simp [hj1, hj2, hj3, zmod2_vec_add_self]

def bOfJ {q a : ℕ} (lab : Fin a → Fin q × Fin q) (J : Finset (Fin a)) (u v : Fin q) : Bool :=
  decide (∃ j ∈ J, lab j = (u, v) ∨ lab j = (v, u))

lemma bOfJ_symm {q a : ℕ} (lab : Fin a → Fin q × Fin q) (J : Finset (Fin a)) (u v : Fin q) :
    bOfJ lab J u v = bOfJ lab J v u := by
  simp only [bOfJ, or_comm]

lemma bOfJ_sub {q a : ℕ} (lab : Fin a → Fin q × Fin q) (J : Finset (Fin a)) (K : Finset (Fin q))
    (hJK : ∀ j ∈ J, (lab j).1 ∈ K ∧ (lab j).2 ∈ K) (u v : Fin q) (h : bOfJ lab J u v = true) :
    u ∈ K ∧ v ∈ K := by
  rw [bOfJ, decide_eq_true_eq] at h
  rcases h with ⟨j, hj, h1 | h2⟩
  · have hm := hJK j hj
    rw [h1] at hm; exact hm
  · have hm := hJK j hj
    rw [h2] at hm; exact ⟨hm.2, hm.1⟩

lemma bOfJ_lab_eq {q a : ℕ} (lab : Fin a → Fin q × Fin q)
    (hinj : Function.Injective lab) (hlt : ∀ j : Fin a, (lab j).1 < (lab j).2)
    (J : Finset (Fin a)) (j : Fin a) :
    bOfJ lab J (lab j).1 (lab j).2 = decide (j ∈ J) := by
  unfold bOfJ
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j', hj', h1 | h2⟩
    · have : j' = j := hinj (by rw [h1])
      exact this ▸ hj'
    · have hlt1 := hlt j'
      have hlt2 := hlt j
      have hfst : (lab j').1 = (lab j).2 := congrArg Prod.fst h2
      have hsnd : (lab j').2 = (lab j).1 := congrArg Prod.snd h2
      rw [hfst, hsnd] at hlt1
      exact False.elim (lt_asymm hlt1 hlt2)
  · intro hj
    exact ⟨j, hj, Or.inl rfl⟩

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
  · intro u hu; simp [hu]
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

lemma edge_complete_on_K
    (q k a d : ℕ) (w : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
    (lab : Fin a → Fin q × Fin q) (D K : Finset (Fin q)) (y : Fin q → Fin (k - 1))
    (J : Finset (Fin a))
    (hk2 : 2 ≤ k) (hKcard : K.card = k)
    (hJK : ∀ j ∈ J, (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2)
    (hsum : (∑ j ∈ J, w j) = t)
    (hy_inj : ∀ u ∈ K ∩ D, ∀ v ∈ K ∩ D, y u = y v → u = v)
    (hrej : ∀ χ : Fin q → Fin (k - 1), (∀ u ∈ D, χ u = y u) →
      t ∉ Submodule.span (ZMod 2) (Set.image w {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})) :
    ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ¬ (u ∈ K ∩ D ∧ v ∈ K ∩ D) → bOfJ lab J u v = true := by
  have haux : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → v ∉ K ∩ D → bOfJ lab J u v = true := by
    intro u hu v hv huv hvnot
    cases hb : bOfJ lab J u v with
    | true => rfl
    | false =>
      exfalso
      have hvD : v ∉ D := fun h => hvnot (Finset.mem_inter.mpr ⟨hv, h⟩)
      have hTsub : K ∩ D ⊆ K.erase v := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), (Finset.mem_inter.mp hx).1⟩
      have hKerase_card : (K.erase v).card = k - 1 := by
        rw [Finset.card_erase_of_mem hv, hKcard]
      let c0 : Fin (k - 1) := ⟨0, by omega⟩
      obtain ⟨χ0, hχ0_T, _, hχ0_inj⟩ :=
        extInj (K ∩ D) (K.erase v) Finset.univ y c0 hTsub
          (fun _ _ => Finset.mem_univ _) (fun x hx z hz h => hy_inj x hx z hz h)
          (by simp [hKerase_card])
      let χ : Fin q → Fin (k - 1) := fun x =>
        if x = v then χ0 u else if x ∈ K then χ0 x else y x
      have hχD : ∀ x ∈ D, χ x = y x := by
        intro x hx
        have hxv : x ≠ v := fun h => hvD (h ▸ hx)
        by_cases hxK : x ∈ K
        · simp [χ, hxv, hxK, hχ0_T x (Finset.mem_inter.mpr ⟨hxK, hx⟩)]
        · simp [χ, hxv, hxK]
      have hspan : t ∈ Submodule.span (ZMod 2) (Set.image w {j : Fin a | χ (lab j).1 ≠ χ (lab j).2}) := by
        apply mem_span_of_finset_sum_eq w t _ J _ hsum
        intro j hj
        have hmem := hJK j hj
        have hb_ij : bOfJ lab J (lab j).1 (lab j).2 = true := by
          rw [bOfJ, decide_eq_true_eq]; exact ⟨j, hj, Or.inl rfl⟩
        have hnot_uv : ¬ ((lab j).1 = u ∧ (lab j).2 = v) := by
          rintro ⟨h1, h2⟩; rw [h1, h2] at hb_ij; rw [hb] at hb_ij; exact Bool.false_ne_true hb_ij
        have hnot_vu : ¬ ((lab j).1 = v ∧ (lab j).2 = u) := by
          rintro ⟨h1, h2⟩; rw [h1, h2, bOfJ_symm] at hb_ij; rw [hb] at hb_ij; exact Bool.false_ne_true hb_ij
        have hu_er : u ∈ K.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
        intro heq
        by_cases h1v : (lab j).1 = v
        · have h2v : (lab j).2 ≠ v := fun h => hmem.2.2 (h1v.trans h.symm)
          have h2u : (lab j).2 ≠ u := fun h => hnot_vu ⟨h1v, h⟩
          have h2_er : (lab j).2 ∈ K.erase v := Finset.mem_erase.mpr ⟨h2v, hmem.2.1⟩
          simp only [χ, h1v, ↓reduceIte, h2v, hmem.2.1] at heq
          exact h2u (hχ0_inj hu_er h2_er heq).symm
        · by_cases h2v : (lab j).2 = v
          · have h1u : (lab j).1 ≠ u := fun h => hnot_uv ⟨h, h2v⟩
            have h1_er : (lab j).1 ∈ K.erase v := Finset.mem_erase.mpr ⟨h1v, hmem.1⟩
            simp only [χ, h1v, h2v, ↓reduceIte, hmem.1] at heq
            exact h1u (hχ0_inj h1_er hu_er heq)
          · have h1_er : (lab j).1 ∈ K.erase v := Finset.mem_erase.mpr ⟨h1v, hmem.1⟩
            have h2_er : (lab j).2 ∈ K.erase v := Finset.mem_erase.mpr ⟨h2v, hmem.2.1⟩
            simp only [χ, h1v, h2v, ↓reduceIte, hmem.1, hmem.2.1] at heq
            exact hmem.2.2 (hχ0_inj h1_er h2_er heq)
      exact hrej χ hχD hspan
  intro u hu v hv huv hnot
  by_cases hvT : v ∈ K ∩ D
  · have huT : u ∉ K ∩ D := fun h => hnot ⟨h, hvT⟩
    rw [bOfJ_symm]
    exact haux v hv u hu huv.symm huT
  · exact haux u hu v hv huv hvT

lemma star_card_le {n : ℕ} (C : Finset (Finset (Fin n))) (a : Fin n)
    (hcard : ∀ e ∈ C, e.card = 2) (ha : ∀ e ∈ C, a ∈ e) :
    C.card ≤ (C.biUnion id).card := by
  have hsub : C ⊆ ((C.biUnion id).erase a).image (fun x => ({a, x} : Finset (Fin n))) := by
    intro e he
    have he1 : (e.erase a).card = 1 := by rw [Finset.card_erase_of_mem (ha e he), hcard e he]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp he1
    have hxe : x ∈ e.erase a := hx.symm ▸ Finset.mem_singleton_self x
    have hxa : x ≠ a := (Finset.mem_erase.mp hxe).1
    have hxin : x ∈ e := Finset.mem_of_mem_erase hxe
    apply Finset.mem_image.mpr
    refine ⟨x, Finset.mem_erase.mpr ⟨hxa, Finset.mem_biUnion.mpr ⟨e, he, hxin⟩⟩, ?_⟩
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hya : y = a
    · subst hya; simp [ha e he]
    · constructor
      · rintro (rfl | rfl); exact ha e he; exact hxin
      · intro hye
        right
        have : y ∈ e.erase a := Finset.mem_erase.mpr ⟨hya, hye⟩
        rw [hx, Finset.mem_singleton] at this
        exact this
  calc C.card ≤ (((C.biUnion id).erase a).image (fun x => ({a, x} : Finset (Fin n)))).card :=
        Finset.card_le_card hsub
    _ ≤ ((C.biUnion id).erase a).card := Finset.card_image_le
    _ ≤ (C.biUnion id).card := Finset.card_erase_le

lemma intersecting_r2_bound {n : ℕ} (C : Finset (Finset (Fin n)))
    (hcard : ∀ e ∈ C, e.card = 2)
    (hinter : ∀ e₁ ∈ C, ∀ e₂ ∈ C, (e₁ ∩ e₂).Nonempty) :
    C.card ≤ (C.biUnion id).card := by
  by_cases hne : C.Nonempty
  · obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨a, b, hab, he₀_eq⟩ := Finset.card_eq_two.mp (hcard e₀ he₀)
    by_cases ha : ∀ e ∈ C, a ∈ e
    · exact star_card_le C a hcard ha
    · push_neg at ha
      obtain ⟨e₁, he₁, ha1⟩ := ha
      obtain ⟨x, hx⟩ := hinter e₁ he₁ e₀ he₀
      have hx1 : x ∈ e₁ := (Finset.mem_inter.mp hx).1
      have hx0 : x ∈ e₀ := (Finset.mem_inter.mp hx).2
      rw [he₀_eq] at hx0
      have hb1 : b ∈ e₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
        rcases hx0 with rfl | rfl
        · exact False.elim (ha1 hx1)
        · exact hx1
      have he1_er : (e₁.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb1, hcard e₁ he₁]
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp he1_er
      have hce1 : c ∈ e₁.erase b := hc.symm ▸ Finset.mem_singleton_self c
      have hcb : c ≠ b := (Finset.mem_erase.mp hce1).1
      have hc1 : c ∈ e₁ := Finset.mem_of_mem_erase hce1
      have hca : c ≠ a := fun h => ha1 (h ▸ hc1)
      have he₁_eq : e₁ = {b, c} := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          by_cases hyb : y = b
          · subst hyb; simp
          · have : y ∈ e₁.erase b := Finset.mem_erase.mpr ⟨hyb, hy⟩
            rw [hc, Finset.mem_singleton] at this; subst this; simp
        · rw [Finset.card_pair hcb.symm, hcard e₁ he₁]
      by_cases hb : ∀ e ∈ C, b ∈ e
      · exact star_card_le C b hcard hb
      · push_neg at hb
        obtain ⟨e₂, he₂, hb2⟩ := hb
        have ha2 : a ∈ e₂ := by
          obtain ⟨y, hy⟩ := hinter e₂ he₂ e₀ he₀
          have hy2 := (Finset.mem_inter.mp hy).1
          have hy0 := (Finset.mem_inter.mp hy).2
          rw [he₀_eq, Finset.mem_insert, Finset.mem_singleton] at hy0
          rcases hy0 with rfl | rfl; exact hy2; exact False.elim (hb2 hy2)
        have hc2 : c ∈ e₂ := by
          obtain ⟨y, hy⟩ := hinter e₂ he₂ e₁ he₁
          have hy2 := (Finset.mem_inter.mp hy).1
          have hy1 := (Finset.mem_inter.mp hy).2
          rw [he₁_eq, Finset.mem_insert, Finset.mem_singleton] at hy1
          rcases hy1 with rfl | rfl; exact False.elim (hb2 hy2); exact hy2
        have he₂_eq : e₂ = {a, c} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl; exact ha2; exact hc2
          · rw [hcard e₂ he₂, Finset.card_pair hca.symm]
        have hCsub : C ⊆ ({({a, b} : Finset (Fin n)), {b, c}, {a, c}} : Finset (Finset (Fin n))) := by
          intro e he
          have he_pair : ∀ x y : Fin n, x ≠ y → x ∈ e → y ∈ e → e = {x, y} := by
            intro x y hxy hx' hy'
            symm; apply Finset.eq_of_subset_of_card_le
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact hx'; exact hy'
            · rw [hcard e he, Finset.card_pair hxy]
          by_cases hae : a ∈ e
          · by_cases hbe : b ∈ e
            · simp [he_pair a b hab hae hbe]
            · obtain ⟨y, hy⟩ := hinter e he e₁ he₁
              have hye := (Finset.mem_inter.mp hy).1
              have hy1 := (Finset.mem_inter.mp hy).2
              rw [he₁_eq, Finset.mem_insert, Finset.mem_singleton] at hy1
              rcases hy1 with hyb | hyc
              · rw [hyb] at hye; exact False.elim (hbe hye)
              · rw [hyc] at hye; simp [he_pair a c hca.symm hae hye]
          · by_cases hbe : b ∈ e
            · obtain ⟨y, hy⟩ := hinter e he e₂ he₂
              have hye := (Finset.mem_inter.mp hy).1
              have hy2 := (Finset.mem_inter.mp hy).2
              rw [he₂_eq, Finset.mem_insert, Finset.mem_singleton] at hy2
              rcases hy2 with hya | hyc
              · rw [hya] at hye; exact False.elim (hae hye)
              · rw [hyc] at hye; simp [he_pair b c hcb.symm hbe hye]
            · obtain ⟨y, hy⟩ := hinter e he e₀ he₀
              have hye := (Finset.mem_inter.mp hy).1
              have hy0 := (Finset.mem_inter.mp hy).2
              rw [he₀_eq, Finset.mem_insert, Finset.mem_singleton] at hy0
              rcases hy0 with rfl | rfl
              · exact False.elim (hae hye)
              · exact False.elim (hbe hye)
        have hVsub : ({a, b, c} : Finset (Fin n)) ⊆ C.biUnion id := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.mem_biUnion.mpr ⟨e₀, he₀, he₀_eq ▸ by simp⟩
          · exact Finset.mem_biUnion.mpr ⟨e₀, he₀, he₀_eq ▸ by simp⟩
          · exact Finset.mem_biUnion.mpr ⟨e₁, he₁, he₁_eq ▸ by simp⟩
        have hVcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hcb.symm]
        have hC3 : C.card ≤ 3 := by
          calc C.card ≤ ({({a, b} : Finset (Fin n)), {b, c}, {a, c}} : Finset (Finset (Fin n))).card :=
                Finset.card_le_card hCsub
            _ ≤ 3 := by
                calc ({({a, b} : Finset (Fin n)), {b, c}, {a, c}} : Finset (Finset (Fin n))).card
                    ≤ ({({b, c} : Finset (Fin n)), {a, c}} : Finset (Finset (Fin n))).card + 1 := Finset.card_insert_le _ _
                  _ ≤ ({({a, c} : Finset (Fin n))} : Finset (Finset (Fin n))).card + 1 + 1 := by
                      have := Finset.card_insert_le ({b, c} : Finset (Fin n)) {({a, c} : Finset (Fin n))}; omega
                  _ = 3 := by simp
        have h3V : 3 ≤ (C.biUnion id).card := by
          rw [← hVcard]; exact Finset.card_le_card hVsub
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma hypergraph_bound_by_card {n r : ℕ}
    (hr : 2 ≤ r)
    (hstep : ∀ C : Finset (Finset (Fin n)), (∀ J ∈ C, J.card = r) →
      (∀ S : Finset (Fin n), S.card ≤ r - 2 →
        ∀ J₁ ∈ C, ∀ J₂ ∈ C, ∀ J₃ ∈ C, S ⊆ J₁ → S ⊆ J₂ → S ⊆ J₃ →
        Disjoint (J₁ \ S) (J₂ \ S) →
        ¬ (((J₃ \ S) ∩ (J₁ \ S)).Nonempty ∧ ((J₃ \ S) ∩ (J₂ \ S)).Nonempty)) →
      (∀ J₁ ∈ C, ∀ J₂ ∈ C, (J₁ ∩ J₂).Nonempty) →
      2 * C.card ≤ r.factorial * (C.biUnion id).card) :
    ∀ m : ℕ, ∀ H : Finset (Finset (Fin n)), H.card ≤ m →
      (∀ J ∈ H, J.card = r) →
      (∀ S : Finset (Fin n), S.card ≤ r - 2 →
        ∀ J₁ ∈ H, ∀ J₂ ∈ H, ∀ J₃ ∈ H, S ⊆ J₁ → S ⊆ J₂ → S ⊆ J₃ →
        Disjoint (J₁ \ S) (J₂ \ S) →
        ¬ (((J₃ \ S) ∩ (J₁ \ S)).Nonempty ∧ ((J₃ \ S) ∩ (J₂ \ S)).Nonempty)) →
      2 * H.card ≤ r.factorial * (H.biUnion id).card := by
  intro m
  induction m with
  | zero =>
    intro H hH _ _
    have h0 : H.card = 0 := by omega
    rw [h0]; simp
  | succ m ih =>
    intro H hH hcard hforb
    by_cases hne : H.Nonempty
    · obtain ⟨J₀, hJ₀⟩ := hne
      let C := H.filter (fun J => (J ∩ J₀).Nonempty)
      let H' := H.filter (fun J => ¬ (J ∩ J₀).Nonempty)
      have hJ₀_C : J₀ ∈ C := by
        refine Finset.mem_filter.mpr ⟨hJ₀, ?_⟩
        rw [Finset.inter_self]
        exact Finset.card_pos.mp (by have := hcard J₀ hJ₀; omega)
      have hH_card : H.card = C.card + H'.card := by
        simpa [C, H'] using (Finset.card_filter_add_card_filter_not (s := H) (p := fun J => (J ∩ J₀).Nonempty)).symm
      have hH'_le : H'.card ≤ m := by
        have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨J₀, hJ₀_C⟩
        omega
      have hC_inter : ∀ J₁ ∈ C, ∀ J₂ ∈ C, (J₁ ∩ J₂).Nonempty := by
        intro J₁ h1 J₂ h2
        by_contra hempty
        have hdisj : Disjoint J₁ J₂ := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
        have h1H := (Finset.mem_filter.mp h1).1
        have h2H := (Finset.mem_filter.mp h2).1
        have hm1 := (Finset.mem_filter.mp h1).2
        have hm2 := (Finset.mem_filter.mp h2).2
        have hf := hforb ∅ (by simp) J₁ h1H J₂ h2H J₀ hJ₀ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
          (by simpa using hdisj)
        apply hf
        simp only [Finset.sdiff_empty]
        exact ⟨by rwa [Finset.inter_comm], by rwa [Finset.inter_comm]⟩
      have hdisj_V : Disjoint (C.biUnion id) (H'.biUnion id) := by
        rw [Finset.disjoint_left]
        intro x hxC hxH'
        rcases Finset.mem_biUnion.mp hxC with ⟨J₁, h1, hx1⟩
        rcases Finset.mem_biUnion.mp hxH' with ⟨J₂, h2, hx2⟩
        have h1H := (Finset.mem_filter.mp h1).1
        have h2H := (Finset.mem_filter.mp h2).1
        have hm1 := (Finset.mem_filter.mp h1).2
        have hnot2 := (Finset.mem_filter.mp h2).2
        have hdisj02 : Disjoint J₀ J₂ := Finset.disjoint_iff_inter_eq_empty.mpr (by
          rw [Finset.inter_comm]; exact Finset.not_nonempty_iff_eq_empty.mp hnot2)
        have hf := hforb ∅ (by simp) J₀ hJ₀ J₂ h2H J₁ h1H (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _)
          (by simpa using hdisj02)
        apply hf
        simp only [Finset.sdiff_empty]
        exact ⟨hm1, ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩⟩
      have hV_union : C.biUnion id ∪ H'.biUnion id = H.biUnion id := by
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_filter, C, H']
        constructor
        · rintro (⟨J, ⟨hJH, _⟩, hxJ⟩ | ⟨J, ⟨hJH, _⟩, hxJ⟩) <;> exact ⟨J, hJH, hxJ⟩
        · rintro ⟨J, hJH, hxJ⟩
          by_cases h : (J ∩ J₀).Nonempty
          · exact Or.inl ⟨J, ⟨hJH, h⟩, hxJ⟩
          · exact Or.inr ⟨J, ⟨hJH, h⟩, hxJ⟩
      have hV_card : (H.biUnion id).card = (C.biUnion id).card + (H'.biUnion id).card := by
        rw [← hV_union, Finset.card_union_of_disjoint hdisj_V]
      have hC_bd := hstep C (fun J hJ => hcard J (Finset.mem_filter.mp hJ).1)
        (fun S hS J₁ h1 J₂ h2 J₃ h3 => hforb S hS J₁ (Finset.mem_filter.mp h1).1 J₂ (Finset.mem_filter.mp h2).1 J₃ (Finset.mem_filter.mp h3).1)
        hC_inter
      have hH'_bd := ih H' hH'_le (fun J hJ => hcard J (Finset.mem_filter.mp hJ).1)
        (fun S hS J₁ h1 J₂ h2 J₃ h3 => hforb S hS J₁ (Finset.mem_filter.mp h1).1 J₂ (Finset.mem_filter.mp h2).1 J₃ (Finset.mem_filter.mp h3).1)
      rw [hH_card, hV_card, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add hC_bd hH'_bd
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma hypergraph_bound {n : ℕ} :
    ∀ r : ℕ, 2 ≤ r → ∀ H : Finset (Finset (Fin n)),
      (∀ J ∈ H, J.card = r) →
      (∀ S : Finset (Fin n), S.card ≤ r - 2 →
        ∀ J₁ ∈ H, ∀ J₂ ∈ H, ∀ J₃ ∈ H, S ⊆ J₁ → S ⊆ J₂ → S ⊆ J₃ →
        Disjoint (J₁ \ S) (J₂ \ S) →
        ¬ (((J₃ \ S) ∩ (J₁ \ S)).Nonempty ∧ ((J₃ \ S) ∩ (J₂ \ S)).Nonempty)) →
      2 * H.card ≤ r.factorial * (H.biUnion id).card := by
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r ih =>
    intro hr
    by_cases hr2 : r = 1
    · subst hr2
      intro H hcard hforb
      refine hypergraph_bound_by_card (by omega) ?_ H.card H le_rfl hcard hforb
      intro C hCcard _ hCinter
      have h := intersecting_r2_bound C hCcard hCinter
      have : (2 : ℕ).factorial = 2 := by decide
      rw [this]; omega
    · have hr' : 2 ≤ r := by omega
      intro H hcard hforb
      refine hypergraph_bound_by_card (by omega) ?_ H.card H le_rfl hcard hforb
      intro C hCcard hCforb hCinter
      by_cases hne : C.Nonempty
      · obtain ⟨J₀, hJ₀⟩ := hne
        have hC_sum : C.card ≤ ∑ v ∈ J₀, (C.filter (fun J => v ∈ J)).card := by
          have hsub : C ⊆ J₀.biUnion (fun v => C.filter (fun J => v ∈ J)) := by
            intro J hJ
            obtain ⟨v, hv⟩ := hCinter J hJ J₀ hJ₀
            exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).2,
              Finset.mem_filter.mpr ⟨hJ, (Finset.mem_inter.mp hv).1⟩⟩
          exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hlink_bd : ∀ v ∈ J₀, 2 * (C.filter (fun J => v ∈ J)).card ≤ r.factorial * (C.biUnion id).card := by
          intro v _
          let Cv := C.filter (fun J => v ∈ J)
          let Lv := Cv.image (fun J => J.erase v)
          have hLv_card : Lv.card = Cv.card := by
            apply Finset.card_image_of_injOn
            intro J₁ h1 J₂ h2 heq
            have hv1 := (Finset.mem_filter.mp h1).2
            have hv2 := (Finset.mem_filter.mp h2).2
            dsimp only at heq
            rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
          have hLv_ucard : ∀ J' ∈ Lv, J'.card = r := by
            intro J' hJ'
            rcases Finset.mem_image.mp hJ' with ⟨J, hJ, rfl⟩
            have hvJ := (Finset.mem_filter.mp hJ).2
            have hJc := hCcard J (Finset.mem_filter.mp hJ).1
            rw [Finset.card_erase_of_mem hvJ, hJc]; omega
          have hLv_Vsub : Lv.biUnion id ⊆ C.biUnion id := by
            intro x hx
            rcases Finset.mem_biUnion.mp hx with ⟨J', hJ', hxJ'⟩
            rcases Finset.mem_image.mp hJ' with ⟨J, hJ, rfl⟩
            exact Finset.mem_biUnion.mpr ⟨J, (Finset.mem_filter.mp hJ).1, Finset.mem_of_mem_erase hxJ'⟩
          have hLv_forb : ∀ S : Finset (Fin n), S.card ≤ r - 2 →
              ∀ J₁' ∈ Lv, ∀ J₂' ∈ Lv, ∀ J₃' ∈ Lv, S ⊆ J₁' → S ⊆ J₂' → S ⊆ J₃' →
              Disjoint (J₁' \ S) (J₂' \ S) →
              ¬ (((J₃' \ S) ∩ (J₁' \ S)).Nonempty ∧ ((J₃' \ S) ∩ (J₂' \ S)).Nonempty) := by
            intro S hS J₁' h1' J₂' h2' J₃' h3' hS1 hS2 hS3 hdisj
            rcases Finset.mem_image.mp h1' with ⟨J₁, h1, rfl⟩
            rcases Finset.mem_image.mp h2' with ⟨J₂, h2, rfl⟩
            rcases Finset.mem_image.mp h3' with ⟨J₃, h3, rfl⟩
            have hvS : v ∉ S := fun hv => (Finset.notMem_erase v J₁) (hS1 hv)
            have hS'_card : (insert v S).card ≤ r + 1 - 2 := by
              rw [Finset.card_insert_of_notMem hvS]; omega
            have hsub_ins : ∀ J : Finset (Fin n), v ∈ J → S ⊆ J.erase v → insert v S ⊆ J := by
              intro J hvJ hSJ x hx
              rcases Finset.mem_insert.mp hx with rfl | hxS
              · exact hvJ
              · exact Finset.mem_of_mem_erase (hSJ hxS)
            have hsdiff_eq : ∀ J : Finset (Fin n), J \ insert v S = J.erase v \ S := by
              intro J; ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
              tauto
            have hf := hCforb (insert v S) hS'_card
              J₁ (Finset.mem_filter.mp h1).1 J₂ (Finset.mem_filter.mp h2).1 J₃ (Finset.mem_filter.mp h3).1
              (hsub_ins J₁ (Finset.mem_filter.mp h1).2 hS1)
              (hsub_ins J₂ (Finset.mem_filter.mp h2).2 hS2)
              (hsub_ins J₃ (Finset.mem_filter.mp h3).2 hS3)
              (by rw [hsdiff_eq, hsdiff_eq]; exact hdisj)
            rwa [hsdiff_eq, hsdiff_eq, hsdiff_eq] at hf
          have hih := ih hr' Lv hLv_ucard hLv_forb
          rw [hLv_card] at hih
          exact hih.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hLv_Vsub))
        calc 2 * C.card ≤ 2 * ∑ v ∈ J₀, (C.filter (fun J => v ∈ J)).card := Nat.mul_le_mul_left 2 hC_sum
          _ = ∑ v ∈ J₀, 2 * (C.filter (fun J => v ∈ J)).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _v ∈ J₀, r.factorial * (C.biUnion id).card := Finset.sum_le_sum hlink_bd
          _ = J₀.card * (r.factorial * (C.biUnion id).card) := by simp
          _ = (r + 1).factorial * (C.biUnion id).card := by
              rw [hCcard J₀ hJ₀, Nat.factorial_succ, mul_assoc]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma pow_le_descFactorial (a b : ℕ) (hba : b ≤ a) : (a - b) ^ b ≤ a.descFactorial b := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, pow_succ, mul_comm (a - b)]
    have h1 : (a - (b + 1)) ^ b ≤ (a - b) ^ b := Nat.pow_le_pow_left (by omega) b
    have h2 : a - (b + 1) ≤ a - b := by omega
    exact (Nat.mul_le_mul h1 h2).trans (Nat.mul_le_mul_right (a - b) (ih a (by omega)))

lemma descFactorial_succ_left (m k : ℕ) : (m + 1).descFactorial (k + 1) = (m + 1) * m.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ]
    have : m + 1 - (k + 1) = m - k := by omega
    rw [this]; ring

lemma choose_desc_ineq (M k s r : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hsk : s ≤ k) (hkM : k + 1 ≤ M) :
    (M - k) ^ (r - 1) * (M.choose (s - r) * (M - (s - r))) ≤
      r.factorial * (M.choose s * s.choose r) := by
  have hcmul : M.choose s * s.choose (s - r) = M.choose (s - r) * (M - (s - r)).choose (s - (s - r)) :=
    Nat.choose_mul (n := M) (k := s) (s := s - r) (by omega)
  have hsr_eq : s - (s - r) = r := by omega
  have hsymm : s.choose (s - r) = s.choose r := Nat.choose_symm hrs
  rw [hsymm, hsr_eq] at hcmul
  have hdesc_eq : (M - (s - r)).descFactorial r = r.factorial * (M - (s - r)).choose r :=
    Nat.descFactorial_eq_factorial_mul_choose (M - (s - r)) r
  have hdesc_split : (M - (s - r)).descFactorial r =
      (M - (s - r)) * (M - (s - r) - 1).descFactorial (r - 1) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hpos : M - (s - (r' + 1)) - 1 + 1 = M - (s - (r' + 1)) := by omega
    have h := descFactorial_succ_left (M - (s - (r' + 1)) - 1) r'
    rwa [hpos] at h
  have hpow : (M - k) ^ (r - 1) ≤ (M - (s - r) - 1).descFactorial (r - 1) := by
    have h1 : (M - k) ^ (r - 1) ≤ (M - (s - r) - 1 - (r - 1)) ^ (r - 1) :=
      Nat.pow_le_pow_left (by omega) (r - 1)
    exact h1.trans (pow_le_descFactorial (M - (s - r) - 1) (r - 1) (by omega))
  calc (M - k) ^ (r - 1) * (M.choose (s - r) * (M - (s - r)))
      = M.choose (s - r) * ((M - (s - r)) * (M - k) ^ (r - 1)) := by ring
    _ ≤ M.choose (s - r) * ((M - (s - r)) * (M - (s - r) - 1).descFactorial (r - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
    _ = M.choose (s - r) * (M - (s - r)).descFactorial r := by rw [← hdesc_split]
    _ = M.choose (s - r) * (r.factorial * (M - (s - r)).choose r) := by rw [hdesc_eq]
    _ = r.factorial * (M.choose (s - r) * (M - (s - r)).choose r) := by ring
    _ = r.factorial * (M.choose s * s.choose r) := by rw [hcmul]

lemma card_filter_inter_card {q : ℕ} (D : Finset (Fin q)) (m t : ℕ) (ht : t ≤ m) :
    (Finset.univ.filter (fun A : Finset (Fin q) => A.card = m ∧ (A ∩ D).card = t)).card =
      D.card.choose t * (q - D.card).choose (m - t) := by
  let S := Finset.univ.filter (fun A : Finset (Fin q) => A.card = m ∧ (A ∩ D).card = t)
  let P := D.powersetCard t ×ˢ (Finset.univ \ D).powersetCard (m - t)
  have hbij : S.card = P.card := by
    apply Finset.card_bij (fun A _ => (A ∩ D, A \ D))
    · intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨hAm, hAt⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hAt⟩,
        Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · dsimp only
        have hsplit := Finset.card_sdiff_add_card_inter A D
        omega
    · intro A₁ _ A₂ _ heq
      have h1 : A₁ ∩ D = A₂ ∩ D := congrArg Prod.fst heq
      have h2 : A₁ \ D = A₂ \ D := congrArg Prod.snd heq
      rw [← Finset.sdiff_union_inter A₁ D, ← Finset.sdiff_union_inter A₂ D, h1, h2]
    · rintro ⟨X, Y⟩ hXY
      rcases Finset.mem_product.mp hXY with ⟨hX, hY⟩
      rcases Finset.mem_powersetCard.mp hX with ⟨hXD, hXt⟩
      rcases Finset.mem_powersetCard.mp hY with ⟨hYD, hYm⟩
      have hdisj : Disjoint X Y := by
        rw [Finset.disjoint_left]
        intro x hxX hxY
        exact (Finset.mem_sdiff.mp (hYD hxY)).2 (hXD hxX)
      have hYnotD : ∀ y ∈ Y, y ∉ D := fun y hy => (Finset.mem_sdiff.mp (hYD hy)).2
      have hinter_eq : (X ∪ Y) ∩ D = X := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxX | hxY, hxD⟩
          · exact hxX
          · exact False.elim (hYnotD x hxY hxD)
        · intro hxX; exact ⟨Or.inl hxX, hXD hxX⟩
      have hsdiff_eq : (X ∪ Y) \ D = Y := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxX | hxY, hxD⟩
          · exact False.elim (hxD (hXD hxX))
          · exact hxY
        · intro hxY; exact ⟨Or.inr hxY, hYnotD x hxY⟩
      refine ⟨X ∪ Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext hinter_eq hsdiff_eq⟩
      · rw [Finset.card_union_of_disjoint hdisj, hXt, hYm]; omega
      · rw [hinter_eq, hXt]
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  have hcomp : (Finset.univ \ D).card = q - D.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [hcomp]

lemma fiber_card_A_sub_K {q : ℕ} (D K : Finset (Fin q)) (k r t : ℕ)
    (hKcard : K.card = k) (hKt : (K ∩ D).card = t) (hr : r ≤ k - t) :
    ((Finset.univ.filter (fun A : Finset (Fin q) => A.card = k - r ∧ (A ∩ D).card = t)).filter
      (fun A => A ⊆ K)).card = (k - t).choose r := by
  let S := (Finset.univ.filter (fun A : Finset (Fin q) => A.card = k - r ∧ (A ∩ D).card = t)).filter (fun A => A ⊆ K)
  let P := (K \ D).powersetCard (k - r - t)
  have hbij : S.card = P.card := by
    apply Finset.card_bij (fun A _ => A \ D)
    · intro A hA
      have hA1 := (Finset.mem_filter.mp hA).1
      have hAK := (Finset.mem_filter.mp hA).2
      rcases (Finset.mem_filter.mp hA1).2 with ⟨hAcard, hAt⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hAK Finset.Subset.rfl, ?_⟩
      have hsplit := Finset.card_sdiff_add_card_inter A D
      omega
    · intro A₁ h1 A₂ h2 heq
      have h1K := (Finset.mem_filter.mp h1).2
      have h2K := (Finset.mem_filter.mp h2).2
      have h1t := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
      have h2t := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
      have h1inter : A₁ ∩ D = K ∩ D := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_inter_right h1K) (by omega)
      have h2inter : A₂ ∩ D = K ∩ D := Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_inter_right h2K) (by omega)
      rw [← Finset.sdiff_union_inter A₁ D, ← Finset.sdiff_union_inter A₂ D, heq, h1inter, h2inter]
    · intro Y hY
      rcases Finset.mem_powersetCard.mp hY with ⟨hYsub, hYcard⟩
      let A := (K ∩ D) ∪ Y
      have hdisj : Disjoint (K ∩ D) Y := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (hYsub hx2)).2 (Finset.mem_inter.mp hx1).2
      have hAK : A ⊆ K := Finset.union_subset Finset.inter_subset_left (hYsub.trans Finset.sdiff_subset)
      have hAinter : A ∩ D = K ∩ D := by
        ext x; simp only [A, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx1 | hx2, hxD⟩
          · exact hx1
          · exact False.elim ((Finset.mem_sdiff.mp (hYsub hx2)).2 hxD)
        · intro hx; exact ⟨Or.inl hx, hx.2⟩
      have hAsdiff : A \ D = Y := by
        ext x; simp only [A, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨⟨_, hxD⟩ | hxY, hnotD⟩
          · exact False.elim (hnotD hxD)
          · exact hxY
        · intro hxY; exact ⟨Or.inr hxY, (Finset.mem_sdiff.mp (hYsub hxY)).2⟩
      have htk : t ≤ k := by rw [← hKt, ← hKcard]; exact Finset.card_le_card Finset.inter_subset_left
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hAK⟩, hAsdiff⟩
      · rw [Finset.card_union_of_disjoint hdisj, hKt, hYcard]; omega
      · rw [hAinter, hKt]
  rw [hbij, Finset.card_powersetCard]
  have hKsdiff : (K \ D).card = k - t := by
    have hsplit := Finset.card_sdiff_add_card_inter K D
    omega
  rw [hKsdiff]
  have hsym : (k - t).choose (k - r - t) = (k - t).choose r := by
    have h1 : k - r - t = (k - t) - r := by omega
    rw [h1]
    exact Nat.choose_symm hr
  exact hsym

lemma vandermonde_le (a b k m : ℕ) (hm : m ≤ k) :
    ∑ t ∈ Finset.range (m + 1), a.choose t * b.choose (k - t) ≤ (a + b).choose k := by
  have h1 : ∑ t ∈ Finset.range (m + 1), a.choose t * b.choose (k - t) ≤
      ∑ t ∈ Finset.range (k + 1), a.choose t * b.choose (k - t) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h2 : ∑ t ∈ Finset.range (k + 1), a.choose t * b.choose (k - t) = (a + b).choose k := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)]
  omega

lemma good_bound
    (q k r a d : ℕ) (w : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2)
    (lab : Fin a → Fin q × Fin q) (D : Finset (Fin q)) (Y : Set (Fin q → Fin (k - 1)))
    (hr2 : 2 ≤ r) (hrk : r ≤ k - 2) (hq : D.card + k + 1 ≤ q)
    (hlab_inj : Function.Injective lab) (hlab_lt : ∀ j : Fin a, (lab j).1 < (lab j).2)
    (hrej : ∀ χ : Fin q → Fin (k - 1), (∃ y ∈ Y, ∀ u ∈ D, χ u = y u) →
      t ∉ Submodule.span (ZMod 2) (Set.image w {j : Fin a | χ (lab j).1 ≠ χ (lab j).2}))
    (Good : Finset (Finset (Fin q)))
    (hGood : ∀ K ∈ Good, K.card = k ∧
      t ∈ Submodule.span (ZMod 2)
        (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2}) ∧
      (∃ y ∈ Y, ∀ u ∈ K ∩ D, ∀ v ∈ K ∩ D, y u = y v → u = v) ∧
      (K ∩ D).card ≤ k - r) :
    2 * (q - D.card - k) ^ (r - 1) * Good.card ≤ r.factorial ^ 2 * q.choose k := by
  have hk4 : 4 ≤ k := by omega
  have hchoose_J : ∀ K : Finset (Fin q),
      ∃ J : Finset (Fin a), K ∈ Good →
        (∀ j ∈ J, (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2) ∧
        (∑ j ∈ J, w j) = t := by
    intro K
    by_cases hK : K ∈ Good
    · obtain ⟨J, hJS, hsum⟩ := exists_finset_sum_eq_of_mem_span w t _ (hGood K hK).2.1
      exact ⟨J, fun _ => ⟨hJS, hsum⟩⟩
    · exact ⟨∅, fun h => False.elim (hK h)⟩
  choose Jof hJof using hchoose_J
  have hfiber_A : ∀ s : ℕ, s ≤ k - r → ∀ A : Finset (Fin q), A.card = k - r → (A ∩ D).card = s →
      2 * (Good.filter (fun K => (K ∩ D).card = s ∧ A ⊆ K)).card ≤
        r.factorial * (q - D.card - (k - r - s)) := by
    intro s hs A hAcard hAs
    let GA := Good.filter (fun K => (K ∩ D).card = s ∧ A ⊆ K)
    let HA := GA.image (fun K => K \ A)
    have hHA_card : HA.card = GA.card := by
      apply Finset.card_image_of_injOn
      intro K₁ h1 K₂ h2 heq
      have hA1 := (Finset.mem_filter.mp h1).2.2
      have hA2 := (Finset.mem_filter.mp h2).2.2
      dsimp only at heq
      rw [← Finset.union_sdiff_of_subset hA1, ← Finset.union_sdiff_of_subset hA2, heq]
    have hHA_rcard : ∀ J ∈ HA, J.card = r := by
      intro J hJ
      rcases Finset.mem_image.mp hJ with ⟨K, hK, rfl⟩
      have hKc := (hGood K (Finset.mem_filter.mp hK).1).1
      have hAK := (Finset.mem_filter.mp hK).2.2
      have hsp := Finset.card_sdiff_add_card_eq_card hAK
      omega
    have hHA_Vcard : (HA.biUnion id).card ≤ q - D.card - (k - r - s) := by
      have hsub : HA.biUnion id ⊆ Finset.univ \ (A ∪ D) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨J, hJ, hxJ⟩
        rcases Finset.mem_image.mp hJ with ⟨K, hK, rfl⟩
        have hAK := (Finset.mem_filter.mp hK).2.2
        have hKs := (Finset.mem_filter.mp hK).2.1
        have hxK := (Finset.mem_sdiff.mp hxJ).1
        have hxA := (Finset.mem_sdiff.mp hxJ).2
        have hAD_eq : A ∩ D = K ∩ D := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_inter_right hAK) (by omega)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
        intro hxAD
        rcases Finset.mem_union.mp hxAD with h | hxD
        · exact hxA h
        · have hxKD : x ∈ K ∩ D := Finset.mem_inter.mpr ⟨hxK, hxD⟩
          rw [← hAD_eq] at hxKD
          exact hxA (Finset.mem_inter.mp hxKD).1
      have hAUD : (A ∪ D).card = D.card + (k - r - s) := by
        have h1 := Finset.card_union_add_card_inter A D
        omega
      have hc : (Finset.univ \ (A ∪ D)).card = q - D.card - (k - r - s) := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ D))
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        omega
      rw [← hc]
      exact Finset.card_le_card hsub
    have hHA_forb : ∀ S : Finset (Fin q), S.card ≤ r - 2 →
        ∀ J₁ ∈ HA, ∀ J₂ ∈ HA, ∀ J₃ ∈ HA, S ⊆ J₁ → S ⊆ J₂ → S ⊆ J₃ →
        Disjoint (J₁ \ S) (J₂ \ S) →
        ¬ (((J₃ \ S) ∩ (J₁ \ S)).Nonempty ∧ ((J₃ \ S) ∩ (J₂ \ S)).Nonempty) := by
      intro S hS J₁ h1 J₂ h2 J₃ h3 hS1 hS2 hS3 hdisj ⟨h31, h32⟩
      rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨K₂, hK₂, rfl⟩
      rcases Finset.mem_image.mp h3 with ⟨K₃, hK₃, rfl⟩
      have hK₁G := (Finset.mem_filter.mp hK₁).1
      have hK₂G := (Finset.mem_filter.mp hK₂).1
      have hK₃G := (Finset.mem_filter.mp hK₃).1
      have hAK₁ := (Finset.mem_filter.mp hK₁).2.2
      have hAK₂ := (Finset.mem_filter.mp hK₂).2.2
      have hAK₃ := (Finset.mem_filter.mp hK₃).2.2
      have hKD₁ : K₁ ∩ D = A ∩ D := (Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_inter_right hAK₁) (by have := (Finset.mem_filter.mp hK₁).2.1; omega)).symm
      have hKD₂ : K₂ ∩ D = A ∩ D := (Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_inter_right hAK₂) (by have := (Finset.mem_filter.mp hK₂).2.1; omega)).symm
      have hKD₃ : K₃ ∩ D = A ∩ D := (Finset.eq_of_subset_of_card_le
        (Finset.inter_subset_inter_right hAK₃) (by have := (Finset.mem_filter.mp hK₃).2.1; omega)).symm
      obtain ⟨y, hyY, hy_inj⟩ := (hGood K₁ hK₁G).2.2.1
      rw [hKD₁] at hy_inj
      let A' := A ∪ S
      let r' := r - S.card
      have hdisj_SA : Disjoint S A := by
        rw [Finset.disjoint_left]
        intro x hxS hxA
        exact (Finset.mem_sdiff.mp (hS1 hxS)).2 hxA
      have hA'_card : A'.card = k - r' := by
        rw [Finset.card_union_of_disjoint hdisj_SA.symm, hAcard]; omega
      have hTA' : A ∩ D ⊆ A' := Finset.inter_subset_left.trans Finset.subset_union_left
      have hU_eq : ∀ K : Finset (Fin q), A ⊆ K → S ⊆ K \ A → A' ∪ ((K \ A) \ S) = K := by
        intro K hAK hSK
        ext x; simp only [A', Finset.mem_union, Finset.mem_sdiff]
        by_cases hxA : x ∈ A
        · simp [hxA, hAK hxA]
        · by_cases hxS : x ∈ S
          · simp [hxA, hxS, (Finset.mem_sdiff.mp (hSK hxS)).1]
          · simp [hxA, hxS]
      have hdisj_J' : ∀ K : Finset (Fin q), Disjoint ((K \ A) \ S) A' := by
        intro K; rw [Finset.disjoint_left]
        intro x hx hxA'
        have hx1 := (Finset.mem_sdiff.mp hx).1
        have hxS := (Finset.mem_sdiff.mp hx).2
        rcases Finset.mem_union.mp hxA' with hxA | hxS'
        · exact (Finset.mem_sdiff.mp hx1).2 hxA
        · exact hxS hxS'
      have hcard_J' : ∀ K ∈ GA, S ⊆ K \ A → ((K \ A) \ S).card = r' := by
        intro K hK hSK
        have h1 := Finset.card_sdiff_add_card_eq_card hSK
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hK).2.2
        have hKc := (hGood K (Finset.mem_filter.mp hK).1).1
        omega
      have hfull_K : ∀ K ∈ GA, K ∩ D = A ∩ D →
          ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ¬ (i ∈ A ∩ D ∧ j ∈ A ∩ D) → bOfJ lab (Jof K) i j = true := by
        intro K hK hKD i hi j hj hij hnot
        have hKG := (Finset.mem_filter.mp hK).1
        rw [← hKD] at hnot
        exact edge_complete_on_K q k a d w t lab D K y (Jof K) (by omega)
          (hGood K hKG).1 (hJof K hKG).1 (hJof K hKG).2
          (by rw [hKD]; exact hy_inj)
          (fun χ hχ => hrej χ ⟨y, hyY, hχ⟩) i hi j hj hij hnot
      have hsub_K : ∀ K ∈ GA, ∀ i j : Fin q, bOfJ lab (Jof K) i j = true → i ∈ K ∧ j ∈ K := by
        intro K hK i j hb
        have hKG := (Finset.mem_filter.mp hK).1
        exact bOfJ_sub lab (Jof K) K (fun e he => ⟨((hJof K hKG).1 e he).1, ((hJof K hKG).1 e he).2.1⟩) i j hb
      obtain ⟨χ₀, hχ₀_T, hχ₀_prop⟩ := case_disjoint q k r' A' (A ∩ D)
        ((K₁ \ A) \ S) ((K₂ \ A) \ S) ((K₃ \ A) \ S) y
        (bOfJ lab (Jof K₁)) (bOfJ lab (Jof K₂)) (bOfJ lab (Jof K₃))
        (by omega) (by omega) hA'_card hTA' hy_inj
        (hcard_J' K₁ hK₁ hS1) (hcard_J' K₂ hK₂ hS2) (hcard_J' K₃ hK₃ hS3)
        (hdisj_J' K₁) (hdisj_J' K₂) (hdisj_J' K₃) hdisj h31 h32
        (by rw [hU_eq K₁ hAK₁ hS1]; exact hsub_K K₁ hK₁)
        (by rw [hU_eq K₂ hAK₂ hS2]; exact hsub_K K₂ hK₂)
        (by rw [hU_eq K₃ hAK₃ hS3]; exact hsub_K K₃ hK₃)
        (by rw [hU_eq K₁ hAK₁ hS1]; exact hfull_K K₁ hK₁ hKD₁)
        (by rw [hU_eq K₂ hAK₂ hS2]; exact hfull_K K₂ hK₂ hKD₂)
        (by rw [hU_eq K₃ hAK₃ hS3]; exact hfull_K K₃ hK₃ hKD₃)
      let χ : Fin q → Fin (k - 1) := fun x => if x ∈ D then y x else χ₀ x
      have hχ_agree : ∀ K ∈ GA, K ∩ D = A ∩ D → ∀ x ∈ K, χ x = χ₀ x := by
        intro K _ hKD x hxK
        by_cases hxD : x ∈ D
        · have hxAD : x ∈ A ∩ D := hKD ▸ Finset.mem_inter.mpr ⟨hxK, hxD⟩
          simp [χ, hxD, hχ₀_T x hxAD]
        · simp [χ, hxD]
      let Jxor := Finset.univ.filter (fun j : Fin a =>
        ((decide (j ∈ Jof K₁) != decide (j ∈ Jof K₂)) != decide (j ∈ Jof K₃)) = true)
      have hsum_xor : (∑ j ∈ Jxor, w j) = t :=
        sum_xor3_eq w t (Jof K₁) (Jof K₂) (Jof K₃)
          (hJof K₁ hK₁G).2 (hJof K₂ hK₂G).2 (hJof K₃ hK₃G).2
      have hspan : t ∈ Submodule.span (ZMod 2) (Set.image w {j : Fin a | χ (lab j).1 ≠ χ (lab j).2}) := by
        apply mem_span_of_finset_sum_eq w t _ Jxor _ hsum_xor
        intro j hj
        have hxor_j : ((decide (j ∈ Jof K₁) != decide (j ∈ Jof K₂)) != decide (j ∈ Jof K₃)) = true :=
          (Finset.mem_filter.mp hj).2
        have hxor_b : ((bOfJ lab (Jof K₁) (lab j).1 (lab j).2 != bOfJ lab (Jof K₂) (lab j).1 (lab j).2) !=
            bOfJ lab (Jof K₃) (lab j).1 (lab j).2) = true := by
          rw [bOfJ_lab_eq lab hlab_inj hlab_lt, bOfJ_lab_eq lab hlab_inj hlab_lt, bOfJ_lab_eq lab hlab_inj hlab_lt]
          exact hxor_j
        have hne_j : (lab j).1 ≠ (lab j).2 := ne_of_lt (hlab_lt j)
        have hχ0_ne : χ₀ (lab j).1 ≠ χ₀ (lab j).2 := hχ₀_prop (lab j).1 (lab j).2 hne_j hxor_b
        have hone := bne_tri_true hxor_j
        have hmem_pair : ((lab j).1 ∈ K₁ ∧ (lab j).2 ∈ K₁) ∨ ((lab j).1 ∈ K₂ ∧ (lab j).2 ∈ K₂) ∨
            ((lab j).1 ∈ K₃ ∧ (lab j).2 ∈ K₃) := by
          rcases hone with h | h | h
          · rw [decide_eq_true_eq] at h
            exact Or.inl ⟨((hJof K₁ hK₁G).1 j h).1, ((hJof K₁ hK₁G).1 j h).2.1⟩
          · rw [decide_eq_true_eq] at h
            exact Or.inr (Or.inl ⟨((hJof K₂ hK₂G).1 j h).1, ((hJof K₂ hK₂G).1 j h).2.1⟩)
          · rw [decide_eq_true_eq] at h
            exact Or.inr (Or.inr ⟨((hJof K₃ hK₃G).1 j h).1, ((hJof K₃ hK₃G).1 j h).2.1⟩)
        show χ (lab j).1 ≠ χ (lab j).2
        rcases hmem_pair with ⟨h11, h12⟩ | ⟨h21, h22⟩ | ⟨h31, h32⟩
        · rw [hχ_agree K₁ hK₁ hKD₁ _ h11, hχ_agree K₁ hK₁ hKD₁ _ h12]; exact hχ0_ne
        · rw [hχ_agree K₂ hK₂ hKD₂ _ h21, hχ_agree K₂ hK₂ hKD₂ _ h22]; exact hχ0_ne
        · rw [hχ_agree K₃ hK₃ hKD₃ _ h31, hχ_agree K₃ hK₃ hKD₃ _ h32]; exact hχ0_ne
      exact hrej χ ⟨y, hyY, fun u hu => by simp [χ, hu]⟩ hspan
    have hhb := hypergraph_bound r hr2 HA hHA_rcard hHA_forb
    rw [hHA_card] at hhb
    exact hhb.trans (Nat.mul_le_mul_left _ hHA_Vcard)
  have hlayer : ∀ s ∈ Finset.range (k - r + 1),
      2 * (q - D.card - k) ^ (r - 1) * (Good.filter (fun K => (K ∩ D).card = s)).card ≤
        r.factorial ^ 2 * (D.card.choose s * (q - D.card).choose (k - s)) := by
    intro s hs_mem
    have hs : s ≤ k - r := by simp only [Finset.mem_range] at hs_mem; omega
    let Gs := Good.filter (fun K => (K ∩ D).card = s)
    let As := Finset.univ.filter (fun A : Finset (Fin q) => A.card = k - r ∧ (A ∩ D).card = s)
    let P := (As ×ˢ Gs).filter (fun p => p.1 ⊆ p.2)
    have hP_K : P.card = Gs.card * (k - s).choose r := by
      have h1 : P.card = ∑ K ∈ Gs, (As.filter (fun A => A ⊆ K)).card := by
        have hbi : P.card = (Gs.biUnion (fun K => (As.filter (fun A => A ⊆ K)).image (fun A => (A, K)))).card := by
          congr 1; ext ⟨A, K⟩
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hA, hK⟩, hAK⟩; exact ⟨K, hK, A, ⟨hA, hAK⟩, rfl, rfl⟩
          · rintro ⟨K', hK', A', ⟨hA', hAK'⟩, rfl, rfl⟩; exact ⟨⟨hA', hK'⟩, hAK'⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun K _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
        · intro K₁ _ K₂ _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨A₁, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨A₂, _, heq⟩
          exact hne (congrArg Prod.snd heq).symm
      rw [h1]
      have hconst : ∀ K ∈ Gs, (As.filter (fun A => A ⊆ K)).card = (k - s).choose r := by
        intro K hK
        have hKG := (Finset.mem_filter.mp hK).1
        have hKs := (Finset.mem_filter.mp hK).2
        exact fiber_card_A_sub_K D K k r s (hGood K hKG).1 hKs (by omega)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hP_A : 2 * P.card ≤ r.factorial * As.card * (q - D.card - (k - r - s)) := by
      have h1 : P.card = ∑ A ∈ As, (Gs.filter (fun K => A ⊆ K)).card := by
        have hbi : P.card = (As.biUnion (fun A => (Gs.filter (fun K => A ⊆ K)).image (fun K => (A, K)))).card := by
          congr 1; ext ⟨A, K⟩
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hA, hK⟩, hAK⟩; exact ⟨A, hA, K, ⟨hK, hAK⟩, rfl, rfl⟩
          · rintro ⟨A', hA', K', ⟨hK', hAK'⟩, rfl, rfl⟩; exact ⟨⟨hA', hK'⟩, hAK'⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        · intro A₁ _ A₂ _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨K₁, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨K₂, _, heq⟩
          exact hne (congrArg Prod.fst heq).symm
      rw [h1, Finset.mul_sum]
      calc ∑ A ∈ As, 2 * (Gs.filter (fun K => A ⊆ K)).card
          ≤ ∑ _A ∈ As, r.factorial * (q - D.card - (k - r - s)) := by
            refine Finset.sum_le_sum fun A hA => ?_
            rcases (Finset.mem_filter.mp hA).2 with ⟨hAc, hAs⟩
            have hfilt : Gs.filter (fun K => A ⊆ K) = Good.filter (fun K => (K ∩ D).card = s ∧ A ⊆ K) := by
              ext K; simp [Gs, and_assoc]
            rw [hfilt]
            exact hfiber_A s hs A hAc hAs
        _ = As.card * (r.factorial * (q - D.card - (k - r - s))) := by simp
        _ = r.factorial * As.card * (q - D.card - (k - r - s)) := by ring
    have hAs_card : As.card = D.card.choose s * (q - D.card).choose (k - r - s) :=
      card_filter_inter_card D (k - r) s hs
    have hchoose_pos : 0 < (k - s).choose r := Nat.choose_pos (by omega)
    have hcd := choose_desc_ineq (q - D.card) k (k - s) r (by omega) (by omega) (by omega) (by omega)
    have hsub_eq : k - s - r = k - r - s := by omega
    rw [hsub_eq] at hcd
    have hmul : 2 * (q - D.card - k) ^ (r - 1) * Gs.card * (k - s).choose r ≤
        r.factorial ^ 2 * (D.card.choose s * (q - D.card).choose (k - s)) * (k - s).choose r := by
      calc 2 * (q - D.card - k) ^ (r - 1) * Gs.card * (k - s).choose r
          = (q - D.card - k) ^ (r - 1) * (2 * P.card) := by rw [hP_K]; ring
        _ ≤ (q - D.card - k) ^ (r - 1) * (r.factorial * As.card * (q - D.card - (k - r - s))) :=
            Nat.mul_le_mul_left _ hP_A
        _ = r.factorial * D.card.choose s *
              ((q - D.card - k) ^ (r - 1) * ((q - D.card).choose (k - r - s) * (q - D.card - (k - r - s)))) := by
            rw [hAs_card]; ring
        _ ≤ r.factorial * D.card.choose s * (r.factorial * ((q - D.card).choose (k - s) * (k - s).choose r)) :=
            Nat.mul_le_mul_left _ hcd
        _ = r.factorial ^ 2 * (D.card.choose s * (q - D.card).choose (k - s)) * (k - s).choose r := by ring
    exact Nat.le_of_mul_le_mul_right hmul hchoose_pos
  have hGood_sum : Good.card = ∑ s ∈ Finset.range (k - r + 1), (Good.filter (fun K => (K ∩ D).card = s)).card := by
    have hbi : Good = (Finset.range (k - r + 1)).biUnion (fun s => Good.filter (fun K => (K ∩ D).card = s)) := by
      ext K; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hK
        exact ⟨(K ∩ D).card, by have := (hGood K hK).2.2.2; omega, hK, rfl⟩
      · rintro ⟨_, _, hK, _⟩; exact hK
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro s₁ _ s₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro K h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc 2 * (q - D.card - k) ^ (r - 1) * Good.card
      = ∑ s ∈ Finset.range (k - r + 1), 2 * (q - D.card - k) ^ (r - 1) * (Good.filter (fun K => (K ∩ D).card = s)).card := by
        rw [hGood_sum, Finset.mul_sum]
    _ ≤ ∑ s ∈ Finset.range (k - r + 1), r.factorial ^ 2 * (D.card.choose s * (q - D.card).choose (k - s)) :=
        Finset.sum_le_sum hlayer
    _ = r.factorial ^ 2 * ∑ s ∈ Finset.range (k - r + 1), D.card.choose s * (q - D.card).choose (k - s) := by
        rw [← Finset.mul_sum]
    _ ≤ r.factorial ^ 2 * (D.card + (q - D.card)).choose k :=
        Nat.mul_le_mul_left _ (vandermonde_le D.card (q - D.card) k (k - r) (by omega))
    _ = r.factorial ^ 2 * q.choose k := by
        have : D.card + (q - D.card) = q := by omega
        rw [this]

lemma ncard_set_eq_filter_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

end PEqualNP.Outside.L_clb_645_aux

theorem PEqualNP.Outside.L_clb_645 :
∀ (q k r a d : ℕ) (w : Fin a → (Fin d → ZMod 2)) (t : Fin d → ZMod 2) (lab : Fin a → Fin q × Fin q)
  (F : Finset (Fin q)) (φ : Fin q → Fin (k - 1)),
  2 ≤ r → r ≤ k - 2 → F.card + k + 1 ≤ q →
  Function.Injective lab → (∀ j : Fin a, (lab j).1 < (lab j).2) →
  (∀ χ : Fin q → Fin (k - 1), (∀ u ∈ F, χ u = φ u) →
    t ∉ Submodule.span (ZMod 2) (Set.image w {j : Fin a | χ (lab j).1 ≠ χ (lab j).2})) →
  2 * (q - F.card - k) ^ (r - 1) *
      {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
        (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2})}.ncard ≤
    2 * (q - F.card - k) ^ (r - 1) *
        ({K : Finset (Fin q) | K.card = k ∧ ∃ u ∈ K ∩ F, ∃ v ∈ K ∩ F, u ≠ v ∧ φ u = φ v}.ncard +
          {K : Finset (Fin q) | K.card = k ∧ k - r + 1 ≤ (K ∩ F).card ∧
            ∀ u ∈ K ∩ F, ∀ v ∈ K ∩ F, φ u = φ v → u = v}.ncard) +
      r.factorial ^ 2 * q.choose k := by
  classical
  intro q k r a d w t lab F φ hr2 hrk hq hlab_inj hlab_lt hrej
  let Acc := Finset.univ.filter fun K : Finset (Fin q) =>
    K.card = k ∧ t ∈ Submodule.span (ZMod 2)
      (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2})
  let N1 := Finset.univ.filter fun K : Finset (Fin q) =>
    K.card = k ∧ ∃ u ∈ K ∩ F, ∃ v ∈ K ∩ F, u ≠ v ∧ φ u = φ v
  let N2 := Finset.univ.filter fun K : Finset (Fin q) =>
    K.card = k ∧ k - r + 1 ≤ (K ∩ F).card ∧
      ∀ u ∈ K ∩ F, ∀ v ∈ K ∩ F, φ u = φ v → u = v
  let Good := Finset.univ.filter fun K : Finset (Fin q) =>
    K.card = k ∧
    t ∈ Submodule.span (ZMod 2)
      (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2}) ∧
    (∃ y ∈ ({φ} : Set (Fin q → Fin (k - 1))), ∀ u ∈ K ∩ F, ∀ v ∈ K ∩ F, y u = y v → u = v) ∧
    (K ∩ F).card ≤ k - r
  have hAcc : {K : Finset (Fin q) | K.card = k ∧ t ∈ Submodule.span (ZMod 2)
      (Set.image w {j : Fin a | (lab j).1 ∈ K ∧ (lab j).2 ∈ K ∧ (lab j).1 ≠ (lab j).2})}.ncard = Acc.card :=
    PEqualNP.Outside.L_clb_645_aux.ncard_set_eq_filter_card _
  have hN1 : {K : Finset (Fin q) | K.card = k ∧ ∃ u ∈ K ∩ F, ∃ v ∈ K ∩ F, u ≠ v ∧ φ u = φ v}.ncard = N1.card :=
    PEqualNP.Outside.L_clb_645_aux.ncard_set_eq_filter_card _
  have hN2 : {K : Finset (Fin q) | K.card = k ∧ k - r + 1 ≤ (K ∩ F).card ∧
      ∀ u ∈ K ∩ F, ∀ v ∈ K ∩ F, φ u = φ v → u = v}.ncard = N2.card :=
    PEqualNP.Outside.L_clb_645_aux.ncard_set_eq_filter_card _
  rw [hAcc, hN1, hN2]
  have hsub : Acc ⊆ N1 ∪ N2 ∪ Good := by
    intro K hK
    rcases (Finset.mem_filter.mp hK).2 with ⟨hKc, hKt⟩
    by_cases h1 : ∃ u ∈ K ∩ F, ∃ v ∈ K ∩ F, u ≠ v ∧ φ u = φ v
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKc, h1⟩))
    · have hinj : ∀ u ∈ K ∩ F, ∀ v ∈ K ∩ F, φ u = φ v → u = v := by
        intro u hu v hv heq
        by_contra hne
        exact h1 ⟨u, hu, v, hv, hne, heq⟩
      by_cases h2 : k - r + 1 ≤ (K ∩ F).card
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKc, h2, hinj⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKc, hKt, ⟨φ, Set.mem_singleton φ, hinj⟩, by omega⟩)
  have hcard_le : Acc.card ≤ N1.card + N2.card + Good.card := by
    calc Acc.card ≤ (N1 ∪ N2 ∪ Good).card := Finset.card_le_card hsub
      _ ≤ (N1 ∪ N2).card + Good.card := Finset.card_union_le _ _
      _ ≤ N1.card + N2.card + Good.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hrej' : ∀ χ : Fin q → Fin (k - 1), (∃ y ∈ ({φ} : Set (Fin q → Fin (k - 1))), ∀ u ∈ F, χ u = y u) →
      t ∉ Submodule.span (ZMod 2) (Set.image w {j : Fin a | χ (lab j).1 ≠ χ (lab j).2}) := by
    rintro χ ⟨y, hy, hχ⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hrej χ hχ
  have hGbd := PEqualNP.Outside.L_clb_645_aux.good_bound q k r a d w t lab F ({φ} : Set (Fin q → Fin (k - 1)))
    hr2 hrk hq hlab_inj hlab_lt hrej' Good (fun K hK => (Finset.mem_filter.mp hK).2)
  calc 2 * (q - F.card - k) ^ (r - 1) * Acc.card
      ≤ 2 * (q - F.card - k) ^ (r - 1) * (N1.card + N2.card + Good.card) :=
        Nat.mul_le_mul_left _ hcard_le
    _ = 2 * (q - F.card - k) ^ (r - 1) * (N1.card + N2.card) +
        2 * (q - F.card - k) ^ (r - 1) * Good.card := by ring
    _ ≤ 2 * (q - F.card - k) ^ (r - 1) * (N1.card + N2.card) + r.factorial ^ 2 * q.choose k :=
        Nat.add_le_add_left hGbd _
