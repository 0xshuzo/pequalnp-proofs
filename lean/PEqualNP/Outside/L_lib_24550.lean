import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24550 : (
  ∀ (m : ℕ),
    let A : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3 × Fin 3 × Fin (m + 1) → Bool := fun x y =>
      decide ((x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1) ∨
        (x = (0, 0, 0) ∧ y = (0, 1, 0)) ∨ (x = (0, 1, 0) ∧ y = (0, 0, 0)))
    let f : (Fin 3 × Fin 3 × Fin (m + 1) → Fin 3) → ℕ := fun d =>
      (Finset.univ.filter (fun e : (Fin 3 × Fin 3 × Fin (m + 1)) × (Fin 3 × Fin 3 × Fin (m + 1)) =>
        A e.1 e.2 = true ∧ d e.1 = d e.2)).card
    let c : Fin 3 × Fin 3 × Fin (m + 1) → Fin 3 := fun x => x.1
    f c = 2 ∧
    ∀ (v : Fin 3 × Fin 3 × Fin (m + 1)) (a : Fin 3), a ≠ c v →
      f c + 2 * (2 * m + 1) ≤ f (fun z => if z = v then a else c z)
  ) := by
  intro m A f c
  have h1 : f c = 2 := by
    have : (Finset.univ.filter (fun e : (Fin 3 × Fin 3 × Fin (m + 1)) × (Fin 3 × Fin 3 × Fin (m + 1)) =>
        A e.1 e.2 = true ∧ c e.1 = c e.2)) =
        {(((0, 0, 0) : Fin 3 × Fin 3 × Fin (m + 1)), ((0, 1, 0) : Fin 3 × Fin 3 × Fin (m + 1))),
         (((0, 1, 0) : Fin 3 × Fin 3 × Fin (m + 1)), ((0, 0, 0) : Fin 3 × Fin 3 × Fin (m + 1)))} := by
      ext ⟨⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩⟩
      simp only [A, c, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨h | h | h, h2⟩
        · exact absurd h2 h.1
        · left; exact h
        · right; exact h
      · rintro (h | h)
        · obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := h
          subst a1 a2 a3 b1 b2 b3
          simp
        · obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := h
          subst a1 a2 a3 b1 b2 b3
          simp
    show (Finset.univ.filter (fun e : (Fin 3 × Fin 3 × Fin (m + 1)) × (Fin 3 × Fin 3 × Fin (m + 1)) =>
        A e.1 e.2 = true ∧ c e.1 = c e.2)).card = 2
    rw [this]
    exact Finset.card_pair (by simp)
  refine ⟨h1, ?_⟩
  intro v a hav
  have hav' : a ≠ v.1 := hav
  let Y : Finset (Fin 3 × Fin 3 × Fin (m + 1)) :=
    Finset.univ.filter (fun y => y.1 = a ∧ y.2.1 ≠ v.2.1)
  have hY : Y.card = 2 * m + 2 := by
    have hYe : Y = ({a} : Finset (Fin 3)) ×ˢ
        ((Finset.univ.filter (fun w : Fin 3 => w ≠ v.2.1)) ×ˢ (Finset.univ : Finset (Fin (m + 1)))) := by
      ext ⟨y1, y2, y3⟩
      simp [Y]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
    have h2 : (Finset.univ.filter (fun w : Fin 3 => w ≠ v.2.1)).card = 2 := by
      rw [Finset.filter_ne' , Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    rw [hYe, Finset.card_product, Finset.card_product, h2]
    simp
    ring
  let T : Finset ((Fin 3 × Fin 3 × Fin (m + 1)) × (Fin 3 × Fin 3 × Fin (m + 1))) :=
    (Y.image (fun y => (v, y))) ∪ (Y.image (fun y => (y, v)))
  have hyv : ∀ y ∈ Y, y ≠ v := by
    intro y hy h
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    apply hav'
    rw [← hy.1, h]
  have hT : T.card = 4 * m + 4 := by
    have hd : Disjoint (Y.image (fun y => (v, y))) (Y.image (fun y => (y, v))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.1 hp1
      obtain ⟨y2, hy2, h⟩ := Finset.mem_image.1 hp2
      have e1 : y2 = v := (Prod.mk.inj h).1
      exact hyv y2 hy2 e1
    have hi1 : Function.Injective (fun y : Fin 3 × Fin 3 × Fin (m + 1) => (v, y)) :=
      fun a b h => (Prod.mk.inj h).2
    have hi2 : Function.Injective (fun y : Fin 3 × Fin 3 × Fin (m + 1) => (y, v)) :=
      fun a b h => (Prod.mk.inj h).1
    show ((Y.image (fun y => (v, y))) ∪ (Y.image (fun y => (y, v)))).card = 4 * m + 4
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hi1,
      Finset.card_image_of_injective _ hi2, hY]
    ring
  have hsub : T ⊆ (Finset.univ.filter
      (fun e : (Fin 3 × Fin 3 × Fin (m + 1)) × (Fin 3 × Fin 3 × Fin (m + 1)) =>
        A e.1 e.2 = true ∧ (fun z => if z = v then a else c z) e.1 =
          (fun z => if z = v then a else c z) e.2)) := by
    intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
      have hyv' := hyv y hy
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, decide_eq_true_eq, c,
        if_true, hyv', if_false]
      refine ⟨Or.inl ⟨?_, fun h => hy.2 h.symm⟩, ?_⟩
      · rw [hy.1]; exact fun h => hav' h.symm
      · exact hy.1.symm
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
      have hyv' := hyv y hy
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, decide_eq_true_eq, c,
        if_true, hyv', if_false]
      refine ⟨Or.inl ⟨?_, hy.2⟩, ?_⟩
      · rw [hy.1]; exact hav'
      · exact hy.1
  have := Finset.card_le_card hsub
  rw [h1]
  show 2 + 2 * (2 * m + 1) ≤ (Finset.univ.filter
      (fun e : (Fin 3 × Fin 3 × Fin (m + 1)) × (Fin 3 × Fin 3 × Fin (m + 1)) =>
        A e.1 e.2 = true ∧ (fun z => if z = v then a else c z) e.1 =
          (fun z => if z = v then a else c z) e.2)).card
  omega
