import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24745 : (
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
    (∀ v, (Finset.univ.filter fun y : Fin n => adj v y = true).card ≤ k) →
    ∃ c : Fin n → Fin (k + 1), ∀ u v, adj u v = true → c u ≠ c v
  ) := by
  intro n k adj hs h0 hdeg
  classical
  have main : ∀ T : Finset (Fin n), ∃ c : Fin n → Fin (k + 1),
      ∀ u ∈ T, ∀ v ∈ T, adj u v = true → c u ≠ c v := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert x T hx ih =>
      obtain ⟨c, hc⟩ := ih
      have hcard : ((Finset.univ.filter fun y => adj x y = true).image c).card < k + 1 :=
        lt_of_le_of_lt (Finset.card_image_le.trans (hdeg x)) (Nat.lt_succ_self k)
      obtain ⟨col, hcol⟩ : ∃ col : Fin (k + 1),
          col ∉ (Finset.univ.filter fun y => adj x y = true).image c := by
        by_contra hno
        push_neg at hno
        have : (Finset.univ.filter fun y => adj x y = true).image c = Finset.univ :=
          Finset.eq_univ_iff_forall.2 hno
        rw [this] at hcard
        simp at hcard
      refine ⟨Function.update c x col, ?_⟩
      intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · rw [hu, hv] at huv
        rw [h0] at huv
        exact absurd huv (by simp)
      · have hvx : v ≠ x := fun e => hx (e ▸ hv)
        rw [hu] at huv ⊢
        rw [Function.update_of_ne hvx]
        simp only [Function.update_self]
        intro e
        exact hcol (Finset.mem_image.2 ⟨v, by simpa using huv, e.symm⟩)
      · have hux : u ≠ x := fun e => hx (e ▸ hu)
        rw [hv] at huv ⊢
        rw [hs] at huv
        rw [Function.update_of_ne hux]
        simp only [Function.update_self]
        intro e
        exact hcol (Finset.mem_image.2 ⟨u, by simpa using huv, e⟩)
      · have hux : u ≠ x := fun e => hx (e ▸ hu)
        have hvx : v ≠ x := fun e => hx (e ▸ hv)
        rw [Function.update_of_ne hux, Function.update_of_ne hvx]
        exact hc u hu v hv huv
  obtain ⟨c, hc⟩ := main Finset.univ
  exact ⟨c, fun u v h => hc u (Finset.mem_univ _) v (Finset.mem_univ _) h⟩
