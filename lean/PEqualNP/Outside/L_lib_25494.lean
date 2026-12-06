import Mathlib
import PEqualNP.Defs

open Finset in
theorem PEqualNP.Outside.L_lib_25494 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (A B l t : Nat) (m : Fin A → Nat) (w : Fin A → Nat → Finset (Fin l)),
      let recv := fun a r : Finset (Fin l) => r ⊆ a ∧ a.card ≤ r.card+t
      let before := fun (i j : Fin A) (u v : Nat) => i < j ∨ (i = j ∧ u < v)
      let deficit := A*B - Finset.univ.sum m
      let width := B-deficit
      (∀ i u v, u ≤ v → v < m i → w i u ⊆ w i v) →
      (∀ (s : Nat) (idx : Fin s → Fin A) (pos : Fin s → Nat) (r : Fin s → Finset (Fin l)),
        (∀ q, pos q < m (idx q) ∧ recv (w (idx q) (pos q)) (r q)) →
        (∀ p q, p < q → before (idx p) (idx q) (pos p) (pos q) ∧ r p ⊆ r q) → s ≤ B) →
      (∀ i, m i ≤ B) ∧ (deficit < B →
        ∃ start : Fin A → Nat, (∀ i, start i + width ≤ m i) ∧
          ∀ i j : Fin A, i < j → ∀ u v : Fin width, v ≤ u →
            t < ((w i (start i+u.val)).filter (fun h => h ∉ w j (start j+v.val))).card) := by
  intro A B l t m w recv before deficit width increasing limit
  have bounded (i : Fin A) : m i ≤ B := by
    apply limit (m i) (fun _ => i) Fin.val (fun q => w i q.val)
    · intro q
      exact ⟨q.isLt, subset_rfl, Nat.le_add_right _ _⟩
    · intro p q hpq
      exact ⟨Or.inr ⟨rfl, hpq⟩, increasing i _ _ hpq.le q.isLt⟩
  refine ⟨bounded, ?_⟩
  intro hDef
  let missing (i : Fin A) := B - m i
  let later (i : Fin A) := (univ : Finset (Fin A)).filter (fun j => i < j)
  let start (i : Fin A) := ∑ j ∈ later i, missing j
  have total : (∑ i : Fin A, missing i) = deficit := by
    have h : (∑ i : Fin A, missing i) + ∑ i : Fin A, m i = A * B := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i : Fin A, B :=
          sum_congr rfl (fun i _ => Nat.sub_add_cancel (bounded i))
        _ = _ := by simp
    change _ = A * B - ∑ i : Fin A, m i
    omega
  have trim (i : Fin A) : missing i + start i ≤ deficit := by
    have hNot : i ∉ later i := by simp [later]
    have h : (∑ z ∈ insert i (later i), missing z) ≤ ∑ z : Fin A, missing z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hNot, total] at h
    exact h
  have align {i j : Fin A} (hij : i < j) : missing j + start j ≤ start i := by
    have hNot : j ∉ later j := by simp [later]
    have sub : insert j (later j) ⊆ later i := by
      intro k hk
      rcases mem_insert.mp hk with h | h
      · subst k
        exact mem_filter.mpr ⟨mem_univ _, hij⟩
      · exact mem_filter.mpr ⟨mem_univ _, hij.trans (mem_filter.mp h).2⟩
    have h : (∑ z ∈ insert j (later j), missing z) ≤ ∑ z ∈ later i, missing z :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hNot] at h
    exact h
  have windows (i : Fin A) : start i + width ≤ m i := by
    have h := trim i
    have hi := bounded i
    change B - m i + start i ≤ deficit at h
    change start i + (B - deficit) ≤ m i
    omega
  refine ⟨start, windows, ?_⟩
  intro i j hij u v hvu
  let a := start i + u.val
  let b := start j + v.val
  let last := w j b
  have ha : a < m i := by
    have h := windows i
    have hu := u.isLt
    dsimp only [a]
    omega
  have hb : b < m j := by
    have h := windows j
    have hv := v.isLt
    dsimp only [b]
    omega
  by_contra h
  have small : (w i a \ last).card ≤ t := by
    have identical : @Finset.filter _ (fun x => x ∉ last)
        (fun x => Classical.propDecidable (x ∉ last)) (w i a) = w i a \ last := by
      ext x
      simp
    have hc : (@Finset.filter _ (fun x => x ∉ last)
        (fun x => Classical.propDecidable (x ∉ last)) (w i a)).card ≤ t := Nat.le_of_not_gt h
    rwa [identical] at hc
  let size := a + 1 + (m j - b)
  have tooLong : B < size := by
    have h := align hij
    have hj := bounded j
    change B - m j + start j ≤ start i at h
    change v.val ≤ u.val at hvu
    dsimp only [size, a, b]
    omega
  let idx (q : Fin size) : Fin A := if q.val < a + 1 then i else j
  let pos (q : Fin size) : Nat := if q.val < a + 1 then q.val else b + (q.val - (a + 1))
  let reading (q : Fin size) : Finset (Fin l) :=
    if q.val < a + 1 then w i q.val ∩ last else w j (b + (q.val - (a + 1)))
  have admissible (q : Fin size) :
      pos q < m (idx q) ∧ recv (w (idx q) (pos q)) (reading q) := by
    by_cases hq : q.val < a + 1
    · have qa : q.val ≤ a := by omega
      have hsub := increasing i q.val a qa ha
      have hLoss := (card_le_card (sdiff_subset_sdiff_left last hsub)).trans small
      have equal : w i q.val \ (w i q.val ∩ last) = w i q.val \ last := by
        ext x
        simp only [mem_sdiff, mem_inter]
        tauto
      have hsubset : w i q.val ∩ last ⊆ w i q.val := inter_subset_left
      have hcard := card_sdiff_of_subset hsubset
      rw [equal] at hcard
      simp only [pos, idx, reading, ite_eq_left hq]
      refine ⟨lt_of_le_of_lt qa ha, hsubset, ?_⟩
      have hmono := card_le_card hsubset
      omega
    · have hqM : b + (q.val - (a + 1)) < m j := by
        have qLt := q.isLt
        change q.val < a + 1 + (m j - b) at qLt
        omega
      simp only [pos, idx, reading, ite_eq_right hq]
      exact ⟨hqM, subset_rfl, Nat.le_add_right _ _⟩
  have linked (p q : Fin size) (hpq : p < q) :
      before (idx p) (idx q) (pos p) (pos q) ∧ reading p ⊆ reading q := by
    change p.val < q.val at hpq
    by_cases hq : q.val < a + 1
    · have hp : p.val < a + 1 := by omega
      have qM : q.val < m i := by omega
      have sub := increasing i p.val q.val hpq.le qM
      simp only [idx, pos, reading, ite_eq_left hp, ite_eq_left hq]
      exact ⟨Or.inr ⟨rfl, hpq⟩,
        fun x hx => mem_inter.mpr ⟨sub (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩⟩
    · have qM : b + (q.val - (a + 1)) < m j := by
        have qLt := q.isLt
        change q.val < a + 1 + (m j - b) at qLt
        omega
      by_cases hp : p.val < a + 1
      · have tail := increasing j b (b + (q.val - (a + 1))) (by omega) qM
        simp only [idx, pos, reading, ite_eq_left hp, ite_eq_right hq]
        exact ⟨Or.inl hij, inter_subset_right.trans tail⟩
      · have rise : b + (p.val - (a + 1)) < b + (q.val - (a + 1)) := by omega
        simp only [idx, pos, reading, ite_eq_right hp, ite_eq_right hq]
        exact ⟨Or.inr ⟨rfl, rise⟩, increasing j _ _ rise.le qM⟩
  exact (Nat.not_le_of_lt tooLong) (limit size idx pos reading admissible linked)
