import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24751

lemma clique_of_finset {n k : ℕ} (adj : Fin n → Fin n → Bool) (S : Finset (Fin n))
    (hS : ∀ u v, u ∈ S → v ∈ S → u ≠ v → adj u v = true) (h : k + 1 ≤ S.card) :
    ∃ f : Fin (k + 1) → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true := by
  refine ⟨fun i => (S.equivFin.symm (Fin.castLE h i)).1, ?_⟩
  intro i j hij
  apply hS
  · exact (S.equivFin.symm (Fin.castLE h i)).2
  · exact (S.equivFin.symm (Fin.castLE h j)).2
  · intro heq
    apply hij
    have h1 := S.equivFin.symm.injective (Subtype.ext heq)
    exact Fin.castLE_injective h h1

end PEqualNP.Outside.L_lib_24751

open PEqualNP.Outside.L_lib_24751 in

theorem PEqualNP.Outside.L_lib_24751 : (∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (K : Finset (Fin n)),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ u v, u ∈ K → v ∈ K → u ≠ v → adj u v = true) →
  (∀ u v, u ∉ K → v ∉ K → adj u v = false) →
  ((∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
   ¬ ∃ f : Fin (k + 1) → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true)) := by
  intro n k adj K hsym hirr hK hI
  constructor
  · rintro ⟨c, hc⟩ ⟨f, hf⟩
    have hinj : Function.Injective (fun i => c (f i)) := by
      intro i j hij
      by_contra hne
      exact hc _ _ (hf i j hne) hij
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  · intro hno
    have hKle : K.card ≤ k := by
      by_contra h
      exact hno (clique_of_finset adj K hK (by omega))
    let e : K → Fin k := fun x => Fin.castLE hKle (K.equivFin x)
    have einj : Function.Injective e := by
      intro a b hab
      exact K.equivFin.injective (Fin.castLE_injective hKle hab)
    have key : ∀ v, v ∉ K → ∃ col : Fin k, ∀ u (hu : u ∈ K), adj u v = true → e ⟨u, hu⟩ ≠ col := by
      intro v hv
      rcases lt_or_eq_of_le hKle with hlt | heq
      · refine ⟨⟨K.card, hlt⟩, ?_⟩
        intro u hu _ h
        have h1 := congrArg Fin.val h
        have h2 := (K.equivFin ⟨u, hu⟩).isLt
        simp [e] at h1
        omega
      · have : ∃ w, w ∈ K ∧ adj w v = false := by
          by_contra hcon
          have hall : ∀ w ∈ K, adj w v = true := by
            intro w hw
            by_contra h
            exact hcon ⟨w, hw, by simpa using h⟩
          apply hno
          apply clique_of_finset adj (insert v K)
          · intro a b ha hb hab
            rcases Finset.mem_insert.mp ha with ha' | ha'
            · rcases Finset.mem_insert.mp hb with hb' | hb'
              · exact absurd (ha'.trans hb'.symm) hab
              · rw [ha', hsym]
                exact hall b hb'
            · rcases Finset.mem_insert.mp hb with hb' | hb'
              · rw [hb']
                exact hall a ha'
              · exact hK a b ha' hb' hab
          · rw [Finset.card_insert_of_notMem hv]
            omega
        obtain ⟨w, hw, hwv⟩ := this
        refine ⟨e ⟨w, hw⟩, ?_⟩
        intro u hu huv h
        have h1 : u = w := congrArg Subtype.val (einj h)
        rw [h1, hwv] at huv
        exact Bool.false_ne_true huv
    choose g hg using key
    refine ⟨fun v => if h : v ∈ K then e ⟨v, h⟩ else g v h, ?_⟩
    intro u v huv hcol
    by_cases hu : u ∈ K
    · by_cases hv : v ∈ K
      · simp only [dif_pos hu, dif_pos hv] at hcol
        have h1 : u = v := congrArg Subtype.val (einj hcol)
        rw [h1, hirr] at huv
        exact Bool.false_ne_true huv
      · simp only [dif_pos hu, dif_neg hv] at hcol
        exact hg v hv u hu huv hcol
    · by_cases hv : v ∈ K
      · simp only [dif_neg hu, dif_pos hv] at hcol
        rw [hsym] at huv
        exact hg u hu v hv huv hcol.symm
      · rw [hI u v hu hv] at huv
        exact Bool.false_ne_true huv
