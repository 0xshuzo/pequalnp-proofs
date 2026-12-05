import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24549 : (
  ∀ (n k : ℕ) (A : Fin n → Fin n → Bool) (c : Fin n → Fin k),
    (∀ x y, A x y = true → A y x = true) →
    let f : (Fin n → Fin k) → ℕ := fun d =>
      (Finset.univ.filter (fun e : Fin n × Fin n => A e.1 e.2 = true ∧ d e.1 = d e.2)).card
    ((∀ (a b : Fin k) (K : Finset (Fin n)), a ≠ b →
        (∀ x ∈ K, c x = a ∨ c x = b) →
        (∀ x y, A x y = true → x ∈ K → (c y = a ∨ c y = b) → c x ≠ c y → y ∈ K) →
        f c ≤ f (fun z => if z ∈ K then (if c z = a then b else a) else c z)) ↔
      (∀ x y, A x y = true → c x = c y → ∀ b : Fin k, b ≠ c x →
        Relation.ReflTransGen
          (fun p q => A p q = true ∧ c p ≠ c q ∧ (c p = c x ∨ c p = b) ∧ (c q = c x ∨ c q = b))
          x y))
  ) := by
  classical
  intro n k A c hsym f
  constructor
  · intro H x y hxy hcxy b hb
    by_contra hnr
    let K : Finset (Fin n) := Finset.univ.filter
      (fun z => Relation.ReflTransGen
        (fun p q => A p q = true ∧ c p ≠ c q ∧ (c p = c x ∨ c p = b) ∧ (c q = c x ∨ c q = b)) x z)
    have hmem : ∀ z, z ∈ K ↔ Relation.ReflTransGen
        (fun p q => A p q = true ∧ c p ≠ c q ∧ (c p = c x ∨ c p = b) ∧ (c q = c x ∨ c q = b)) x z := by
      intro z; simp [K]
    have hKcol : ∀ z ∈ K, c z = c x ∨ c z = b := by
      intro z hz
      rw [hmem] at hz
      induction hz with
      | refl => exact Or.inl rfl
      | tail _ hs _ => exact hs.2.2.2
    have hKcl : ∀ u v, A u v = true → u ∈ K → (c v = c x ∨ c v = b) → c u ≠ c v → v ∈ K := by
      intro u v huv hu hcv hne
      rw [hmem] at hu ⊢
      exact Relation.ReflTransGen.tail hu ⟨huv, hne, hKcol u ((hmem u).2 hu), hcv⟩
    have hyK : y ∉ K := by rw [hmem]; exact hnr
    have hxK : x ∈ K := (hmem x).2 Relation.ReflTransGen.refl
    have hle := H (c x) b K (Ne.symm hb) hKcol hKcl
    have hsub : (Finset.univ.filter (fun e : Fin n × Fin n => A e.1 e.2 = true ∧
        (fun z => if z ∈ K then (if c z = c x then b else c x) else c z) e.1 =
        (fun z => if z ∈ K then (if c z = c x then b else c x) else c z) e.2)) ⊂
        (Finset.univ.filter (fun e : Fin n × Fin n => A e.1 e.2 = true ∧ c e.1 = c e.2)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨(x, y), ?_, ?_⟩
        · simp [hxy, hcxy]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro _
          simp only [hxK, hyK, if_true, if_false, if_pos rfl]
          intro h
          apply hb
          exact h.trans hcxy.symm
      · rintro ⟨u, v⟩ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        obtain ⟨huv, hg⟩ := h
        refine ⟨huv, ?_⟩
        by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
        · simp only [hu, hv, if_true] at hg
          have hu' := hKcol u hu
          have hv' := hKcol v hv
          rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv' <;> simp_all
        · exfalso
          simp only [hu, hv, if_true, if_false] at hg
          have hcv : c v = c x ∨ c v = b := by
            have hu' := hKcol u hu
            split_ifs at hg with h1
            · exact Or.inr hg.symm
            · exact Or.inl hg.symm
          have hne : c u ≠ c v := by
            have hu' := hKcol u hu
            split_ifs at hg with h1
            · rw [← hg, h1]; exact fun h => hb h.symm
            · rw [← hg]
              rcases hu' with h2 | h2
              · exact absurd h2 h1
              · rw [h2]; exact hb
          exact hv (hKcl u v huv hu hcv hne)
        · exfalso
          simp only [hu, hv, if_true, if_false] at hg
          have hcu : c u = c x ∨ c u = b := by
            have hv' := hKcol v hv
            split_ifs at hg with h1
            · exact Or.inr hg
            · exact Or.inl hg
          have hne : c v ≠ c u := by
            have hv' := hKcol v hv
            split_ifs at hg with h1
            · rw [hg, h1]; exact fun h => hb h.symm
            · rw [hg]
              rcases hv' with h2 | h2
              · exact absurd h2 h1
              · rw [h2]; exact hb
          exact hu (hKcl v u (hsym _ _ huv) hv hcu hne)
        · simp only [hu, hv, if_false] at hg
          exact hg
    have := Finset.card_lt_card hsub
    exact absurd hle (not_le.2 this)
  · intro H a b K hab hKcol hKcl
    have hmono : ∀ s t, s ∈ K → A s t = true → c s = c t → t ∈ K := by
      intro s t hs hst hct
      have hcs := hKcol s hs
      obtain ⟨b', hb'1, hb'2⟩ : ∃ b', b' ≠ c s ∧ (b' = a ∨ b' = b) := by
        rcases hcs with h | h
        · exact ⟨b, by rw [h]; exact fun h' => hab h'.symm, Or.inr rfl⟩
        · exact ⟨a, by rw [h]; exact hab, Or.inl rfl⟩
      have hr := H s t hst hct b' hb'1
      have hall : ∀ w, Relation.ReflTransGen
          (fun p q => A p q = true ∧ c p ≠ c q ∧ (c p = c s ∨ c p = b') ∧ (c q = c s ∨ c q = b')) s w →
          w ∈ K := by
        intro w hw
        induction hw with
        | refl => exact hs
        | tail _ hstep ih =>
          obtain ⟨h1, h2, h3, h4⟩ := hstep
          refine hKcl _ _ h1 ih ?_ h2
          rcases h4 with h | h
          · rw [h]; exact hcs
          · rw [h]; exact hb'2
      exact hall t hr
    apply Finset.card_le_card
    rintro ⟨u, v⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    obtain ⟨huv, hcuv⟩ := h
    refine ⟨huv, ?_⟩
    by_cases hu : u ∈ K <;> by_cases hv : v ∈ K
    · simp only [hu, hv, if_true, hcuv]
    · exact absurd (hmono u v hu huv hcuv) hv
    · exact absurd (hmono v u hv (hsym _ _ huv) hcuv.symm) hu
    · simp only [hu, hv, if_false, hcuv]
