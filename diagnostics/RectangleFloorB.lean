import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18878_aux.Rectangles
abbrev Cell := Fin 6 × Fin 11
def E : Finset Cell := {(0,0), (0,1), (0,2), (0,6), (1,1), (1,3), (1,4), (1,8), (2,2), (2,4), (2,5), (2,9), (3,3), (3,5), (3,6), (3,10), (4,0), (4,5), (4,7), (4,8), (5,1), (5,7), (5,9), (5,10)}
def M : Finset Cell := {(0,0), (1,1), (2,2), (3,3), (4,5), (5,7)}
private theorem c4 : ∀ a b : Fin 6, ∀ c d : Fin 11, (a,c) ∈ E → (a,d) ∈ E → (b,c) ∈ E → (b,d) ∈ E → a = b ∨ c = d := by
  have t : ∀ u ∈ E, ∀ v ∈ E, (u.1,v.2) ∈ E → (v.1,u.2) ∈ E → u.1 = v.1 ∨ u.2 = v.2 := by decide +kernel
  intro a b c d h₁ h₂ h₃ h₄
  exact t (a,c) h₁ (b,d) h₄ h₂ h₃
private theorem matching : ∀ u ∈ M, ∀ v ∈ M, (u.1 = v.1 ∨ u.2 = v.2) → u = v := by decide +kernel
private theorem eq_of_small {α : Type} [DecidableEq α] {s : Finset α} (hs : s.card ≤ 1) {u v : α} (hu : u ∈ s) (hv : v ∈ s) : u = v := by
  by_contra h
  have := Finset.one_lt_card.mpr ⟨u,hu,v,hv,h⟩
  omega
abbrev Rct := Finset (Fin 6) × Finset (Fin 11)
def cells (r : Rct) : Finset Cell := r.1 ×ˢ r.2
def wt (s : Finset Cell) : ℕ := s.card + (s ∩ M).card
private theorem localBound (r : Rct) (hr : cells r ⊆ E) : wt (cells r) ≤ r.1.card + r.2.card := by
  have hs : r.1.card ≤ 1 ∨ r.2.card ≤ 1 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h.1
    obtain ⟨c,hc,d,hd,hcd⟩ := Finset.one_lt_card.mp h.2
    exact (c4 a b c d (hr (Finset.mem_product.mpr ⟨ha,hc⟩)) (hr (Finset.mem_product.mpr ⟨ha,hd⟩)) (hr (Finset.mem_product.mpr ⟨hb,hc⟩)) (hr (Finset.mem_product.mpr ⟨hb,hd⟩))).elim hab hcd
  have hm : (cells r ∩ M).card ≤ 1 := by
    by_contra! h
    obtain ⟨u,hu,v,hv,hn⟩ := Finset.one_lt_card.mp h
    obtain ⟨hu1,hu2⟩ := Finset.mem_inter.mp hu
    obtain ⟨hv1,hv2⟩ := Finset.mem_inter.mp hv
    have hu' := Finset.mem_product.mp hu1
    have hv' := Finset.mem_product.mp hv1
    refine hn (matching u hu2 v hv2 ?_)
    exact hs.imp (fun h => eq_of_small h hu'.1 hv'.1) (fun h => eq_of_small h hu'.2 hv'.2)
  have hc : (cells r ∩ M).card ≤ (cells r).card := Finset.card_le_card Finset.inter_subset_left
  dsimp only [wt,cells] at *
  rw [Finset.card_product] at hc ⊢
  rcases hs with h | h
  · have hh : r.1.card = 0 ∨ r.1.card = 1 := by omega
    rcases hh with hh | hh <;> simp only [hh,zero_mul,one_mul] at * <;> omega
  · have hh : r.2.card = 0 ∨ r.2.card = 1 := by omega
    rcases hh with hh | hh <;> simp only [hh,mul_zero,mul_one] at * <;> omega
def covered : List Rct → Finset Cell
  | [] => ∅
  | r :: rs => cells r ∪ covered rs
def charge : List Rct → ℕ
  | [] => 0
  | r :: rs => r.1.card + r.2.card + charge rs
private theorem accum (rs : List Rct) (h : covered rs ⊆ E) : wt (covered rs) ≤ charge rs := by
  induction rs with
  | nil => simp [covered,wt,charge]
  | cons r rs ih =>
    have h₁ : cells r ⊆ E := fun _ hx => h (Finset.mem_union_left _ hx)
    have h₂ : covered rs ⊆ E := fun _ hx => h (Finset.mem_union_right _ hx)
    have a := localBound r h₁
    have b := ih h₂
    have x := Finset.card_union_le (cells r) (covered rs)
    have y := Finset.card_union_le (cells r ∩ M) (covered rs ∩ M)
    change wt (cells r ∪ covered rs) ≤ r.1.card + r.2.card + charge rs
    unfold wt at *
    rw [Finset.union_inter_distrib_right]
    omega
theorem rectangleFormulaFloor (rs : List Rct) (h : covered rs = E) : 29 ≤ charge rs - 1 := by
  have a := accum rs (by rw [h])
  rw [h] at a
  have b : wt E = 30 := by decide +kernel
  omega
end PEqualNP.Outside.L_meta_18878_aux.Rectangles
