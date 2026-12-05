import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25319_aux

theorem minus_two {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ u v, adj u v = adj v u)
    (hl : ∀ u, adj u u = false) (x y : Fin n) (hxy : adj x y = true) :
    ((Finset.univ.filter (fun q : Fin n × Fin n => adj q.1 q.2 = true)) \ {(x, y), (y, x)}).card + 2 =
      (Finset.univ.filter (fun q : Fin n × Fin n => adj q.1 q.2 = true)).card := by
  have hne : x ≠ y := by
    rintro rfl
    rw [hl] at hxy
    exact absurd hxy (by decide)
  have hsub : ({(x, y), (y, x)} : Finset (Fin n × Fin n)) ⊆
      Finset.univ.filter (fun q : Fin n × Fin n => adj q.1 q.2 = true) := by
    intro q hq
    rw [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · simpa using hxy
    · simpa [hs y x] using hxy
  have hc : ({(x, y), (y, x)} : Finset (Fin n × Fin n)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  rw [← hc]
  exact Finset.card_sdiff_add_card_eq_card hsub

end PEqualNP.Outside.L_lib_25319_aux

theorem PEqualNP.Outside.L_lib_25319 :
    ∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
      (adjH : Fin m → Fin m → Bool) (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m)
      (x1 y1 : Fin n1) (x2 y2 : Fin n2),
      (∀ u v, adj1 u v = adj1 v u) → (∀ u, adj1 u u = false) →
      (∀ u v, adj2 u v = adj2 v u) → (∀ u, adj2 u u = false) →
      adj1 x1 y1 = true → adj2 x2 y2 = true →
      (∀ u v, f1 u = f1 v → u = v) → (∀ u v, f2 u = f2 v → u = v) →
      f1 x1 = f2 x2 →
      (∀ u v, f1 u = f2 v → u = x1 ∧ v = x2) →
      (∀ a b : Fin m, adjH a b = true ↔
        ((∃ u v : Fin n1, adj1 u v = true ∧ ¬ (u = x1 ∧ v = y1) ∧ ¬ (u = y1 ∧ v = x1) ∧ f1 u = a ∧ f1 v = b) ∨
         (∃ u v : Fin n2, adj2 u v = true ∧ ¬ (u = x2 ∧ v = y2) ∧ ¬ (u = y2 ∧ v = x2) ∧ f2 u = a ∧ f2 v = b) ∨
         (a = f1 y1 ∧ b = f2 y2) ∨ (a = f2 y2 ∧ b = f1 y1))) →
      (Finset.univ.filter (fun q : Fin m × Fin m => adjH q.1 q.2 = true)).card + 2 =
        (Finset.univ.filter (fun q : Fin n1 × Fin n1 => adj1 q.1 q.2 = true)).card +
        (Finset.univ.filter (fun q : Fin n2 × Fin n2 => adj2 q.1 q.2 = true)).card := by
  intro n1 n2 m adj1 adj2 adjH f1 f2 x1 y1 x2 y2 hs1 hl1 hs2 hl2 he1 he2 hi1 hi2 hx hcross hH
  classical
  have hxy1 : x1 ≠ y1 := by rintro rfl; rw [hl1] at he1; exact absurd he1 (by decide)
  have hxy2 : x2 ≠ y2 := by rintro rfl; rw [hl2] at he2; exact absurd he2 (by decide)
  have c1 := PEqualNP.Outside.L_lib_25319_aux.minus_two adj1 hs1 hl1 x1 y1 he1
  have c2 := PEqualNP.Outside.L_lib_25319_aux.minus_two adj2 hs2 hl2 x2 y2 he2
  set E1 := (Finset.univ.filter (fun q : Fin n1 × Fin n1 => adj1 q.1 q.2 = true)) \ {(x1, y1), (y1, x1)}
  set E2 := (Finset.univ.filter (fun q : Fin n2 × Fin n2 => adj2 q.1 q.2 = true)) \ {(x2, y2), (y2, x2)}
  let g1 : Fin n1 × Fin n1 → Fin m × Fin m := fun q => (f1 q.1, f1 q.2)
  let g2 : Fin n2 × Fin n2 → Fin m × Fin m := fun q => (f2 q.1, f2 q.2)
  have hg1 : Function.Injective g1 := fun p q h => by
    simp only [g1, Prod.mk.injEq] at h
    exact Prod.ext (hi1 _ _ h.1) (hi1 _ _ h.2)
  have hg2 : Function.Injective g2 := fun p q h => by
    simp only [g2, Prod.mk.injEq] at h
    exact Prod.ext (hi2 _ _ h.1) (hi2 _ _ h.2)
  let C : Finset (Fin m × Fin m) := {(f1 y1, f2 y2), (f2 y2, f1 y1)}
  have hyy : f1 y1 ≠ f2 y2 := fun h => hxy1 (hcross _ _ h).1.symm
  have hC : C.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hyy]), Finset.card_singleton]
  have mem1 : ∀ a b : Fin m, (a, b) ∈ E1.image g1 ↔ ∃ u v : Fin n1, adj1 u v = true ∧
      ¬ (u = x1 ∧ v = y1) ∧ ¬ (u = y1 ∧ v = x1) ∧ f1 u = a ∧ f1 v = b := by
    intro a b
    simp only [E1, g1, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨u, v, h1, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h), h3, h4⟩
    · rintro ⟨u, v, h1, h2, h3, h4, h5⟩
      exact ⟨u, v, ⟨h1, fun h => h.elim h2 h3⟩, h4, h5⟩
  have mem2 : ∀ a b : Fin m, (a, b) ∈ E2.image g2 ↔ ∃ u v : Fin n2, adj2 u v = true ∧
      ¬ (u = x2 ∧ v = y2) ∧ ¬ (u = y2 ∧ v = x2) ∧ f2 u = a ∧ f2 v = b := by
    intro a b
    simp only [E2, g2, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨u, v, h1, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h), h3, h4⟩
    · rintro ⟨u, v, h1, h2, h3, h4, h5⟩
      exact ⟨u, v, ⟨h1, fun h => h.elim h2 h3⟩, h4, h5⟩
  have hEH : Finset.univ.filter (fun q : Fin m × Fin m => adjH q.1 q.2 = true) =
      E1.image g1 ∪ E2.image g2 ∪ C := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hH, mem1, mem2, C,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, or_assoc]
  have d12 : Disjoint (E1.image g1) (E2.image g2) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨u, v, ha, -, -, rfl, rfl⟩ := (mem1 _ _).mp h1
    obtain ⟨u', v', -, -, -, hu, hv⟩ := (mem2 _ _).mp h2
    have := (hcross _ _ hu.symm).1
    have := (hcross _ _ hv.symm).1
    subst u v
    rw [hl1] at ha
    exact absurd ha (by decide)
  have d3 : Disjoint (E1.image g1 ∪ E2.image g2) C := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h hc
    simp only [C, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hc
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨u, v, -, -, -, hu, hv⟩ := (mem1 _ _).mp h
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy2 (hcross _ _ hv).2.symm
      · exact hxy2 (hcross _ _ hu).2.symm
    · obtain ⟨u, v, -, -, -, hu, hv⟩ := (mem2 _ _).mp h
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy1 (hcross _ _ hu.symm).1.symm
      · exact hxy1 (hcross _ _ hv.symm).1.symm
  rw [hEH, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d12,
    Finset.card_image_of_injective _ hg1, Finset.card_image_of_injective _ hg2, hC, ← c1, ← c2]
  omega
