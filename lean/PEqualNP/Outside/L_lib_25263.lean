import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25263

private theorem countMerged {n k : ℕ} (s : Finset (Fin n → Fin k)) {a b : Fin n}
    (hab : a ≠ b) :
    (Finset.univ.filter fun c : Fin n → Fin k =>
      (fun u => c (if u = b then a else u)) ∈ s).card =
    k * (s.filter fun c => c a = c b).card := by
  let merge (c : Fin n → Fin k) := fun u => c (if u = b then a else u)
  let restore (p : Fin k × (Fin n → Fin k)) := fun u => if u = b then p.1 else p.2 u
  have hinv (p : Fin k × (Fin n → Fin k)) (heq : p.2 a = p.2 b) :
      merge (restore p) = p.2 := by
    funext u
    by_cases hu : u = b
    · subst u
      simpa [merge, restore, hab] using heq
    · simp [merge, restore, hu]
  calc
    _ = ((Finset.univ : Finset (Fin k)).product (s.filter fun c => c a = c b)).card := by
      refine Finset.card_bij' (fun c _ => (c b, merge c)) (fun p _ => restore p) ?_ ?_ ?_ ?_
      · intro c hc
        exact Finset.mk_mem_product (Finset.mem_univ _)
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2, by simp [merge, hab]⟩)
      · intro p hp
        obtain ⟨hs, heq⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change merge (restore p) ∈ s
        rwa [hinv p heq]
      · intro c _
        funext u
        by_cases hu : u = b <;> simp [restore, merge, hu]
      · intro p hp
        apply Prod.ext
        · simp [restore]
        · exact hinv p (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    _ = _ := by simp

end PEqualNP.Outside.L_lib_25263

open PEqualNP.Outside.L_lib_25263 in
theorem PEqualNP.Outside.L_lib_25263 : (∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n), a ≠ b →
  k * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v).card =
  k * (Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, (adj u v = true ∨ (u = a ∧ v = b)) → c u ≠ c v).card +
  (Finset.univ.filter fun c : Fin n → Fin k =>
      ∀ x y, (∃ u v : Fin n, (if u = b then a else u) = x ∧ (if v = b then a else v) = y ∧ adj u v = true) → c x ≠ c y).card) := by
  intro n k adj a b hab
  let proper := Finset.univ.filter fun c : Fin n → Fin k => ∀ u v, adj u v = true → c u ≠ c v
  have hpart := Finset.card_filter_add_card_filter_not (s := proper) (fun c => c a = c b)
  calc
    k * proper.card = k * (proper.filter fun c => c a ≠ c b).card +
        k * (proper.filter fun c => c a = c b).card := by
      rw [← Nat.mul_add, Nat.add_comm, hpart]
    _ = _ := by
      apply congrArg₂ Nat.add
      · apply congrArg (k * ·)
        apply congrArg Finset.card
        ext c
        simp only [proper, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h, hne⟩ u v (huv | ⟨rfl, rfl⟩)
          · exact h u v huv
          · exact hne
        · intro h
          exact ⟨fun u v huv => h u v (Or.inl huv), h a b (Or.inr ⟨rfl, rfl⟩)⟩
      · rw [← countMerged proper hab]
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro c _
        simp only [proper, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro h x y ⟨u, v, rfl, rfl, huv⟩
          exact h u v huv
        · intro h u v huv
          exact h _ _ ⟨u, v, rfl, rfl, huv⟩
