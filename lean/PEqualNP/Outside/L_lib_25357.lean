import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25357 :
  ∀ (r w : ℕ) (N Bv : Finset ℕ) (Be : Finset (ℕ × ℕ)), r ≤ N.card → w ∉ N → Bv.card + Be.card + 1 ≤ r →
    ∃ u ∈ N, u ∉ Bv ∧ (w, u) ∉ Be ∧ (u, w) ∉ Be := by
  intro r w N Bv Be hr hw hb
  by_contra h
  push_neg at h
  have hsub : N ⊆ Bv ∪ Be.image (fun e => if e.1 = w then e.2 else e.1) := by
    intro u hu
    rw [Finset.mem_union, Finset.mem_image]
    by_cases h1 : u ∈ Bv
    · exact Or.inl h1
    · right
      by_cases h2 : (w, u) ∈ Be
      · exact ⟨(w, u), h2, by simp⟩
      · have h3 := h u hu h1 h2
        have huw : u ≠ w := fun e => hw (e ▸ hu)
        exact ⟨(u, w), h3, by simp [huw]⟩
  have h4 := Finset.card_le_card hsub
  have h5 := Finset.card_union_le Bv (Be.image fun e => if e.1 = w then e.2 else e.1)
  have h6 := Finset.card_image_le (s := Be) (f := fun e => if e.1 = w then e.2 else e.1)
  omega
