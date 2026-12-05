import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25018_aux

theorem main :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
      (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
      (∀ a b, adj a b = true → ∃ c : Fin n → Fin 3,
         ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
      3 * (Finset.univ.filter fun v : Fin n => ∃ y, adj v y = true).card ≤
        (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = true).card := by
  intro n adj hsym hirr hnot hmin
  have hdeg : ∀ v : Fin n, (∃ y, adj v y = true) →
      3 ≤ (Finset.univ.filter fun u : Fin n => adj v u = true).card := by
    intro v ⟨y, hvy⟩
    by_contra hlt
    let Nv : Finset (Fin n) := Finset.univ.filter fun u : Fin n => adj v u = true
    have hle : Nv.card ≤ 2 := by dsimp only [Nv]; omega
    obtain ⟨c, hc⟩ := hmin v y hvy
    have himg : (Nv.image c).card < (Finset.univ : Finset (Fin 3)).card := by
      have h1 : (Nv.image c).card ≤ Nv.card := Finset.card_image_le
      have h2 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      omega
    have hss : Nv.image c ⊂ (Finset.univ : Finset (Fin 3)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
        rw [heq] at himg; exact Nat.lt_irrefl _ himg⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_of_ssubset hss
    apply hnot
    refine ⟨fun x => if x = v then k else c x, ?_⟩
    intro u w huw
    by_cases huv : u = v
    · subst huv
      have hwv : w ≠ u := fun h => by subst h; rw [hirr] at huw; cases huw
      simp only [↓reduceIte, hwv]
      intro hkw
      apply hk
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩, hkw.symm⟩
    · by_cases hwv : w = v
      · subst hwv
        simp only [huv, ↓reduceIte]
        intro hck
        apply hk
        have hwu : adj w u = true := by rw [hsym]; exact huw
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hwu⟩, hck⟩
      · simp only [huv, hwv, ↓reduceIte]
        exact hc u w huw (fun h => huv h.1) (fun h => hwv h.2)
  have hcount : (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = true).card =
      ∑ v : Fin n, (Finset.univ.filter fun u : Fin n => adj v u = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
  rw [hcount]
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n => ∃ y, adj v y = true
  calc 3 * S.card
      = S.card * 3 := Nat.mul_comm _ _
    _ = ∑ _v ∈ S, 3 := (Finset.sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ v ∈ S, (Finset.univ.filter fun u : Fin n => adj v u = true).card :=
        Finset.sum_le_sum fun v hv => hdeg v (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : Fin n, (Finset.univ.filter fun u : Fin n => adj v u = true).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)

end PEqualNP.Outside.L_lib_25018_aux

theorem PEqualNP.Outside.L_lib_25018 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
    (∀ a b, adj a b = true → ∃ c : Fin n → Fin 3,
       ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
    3 * (Finset.univ.filter fun v : Fin n => ∃ y, adj v y = true).card ≤
      (Finset.univ.filter fun p : Fin n × Fin n => adj p.1 p.2 = true).card
  ) :=
  PEqualNP.Outside.L_lib_25018_aux.main
