import PEqualNP.Defs
namespace Plane18488
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev I := Fin 21
abbrev Rect := Finset I × Finset I
def line (p l : I) : Prop := (l.val + 21 - p.val) % 21 ∈ ([0,5,7,17,20] : List ℕ)
instance (p l : I) : Decidable (line p l) := by unfold line; infer_instance
def flags : Finset (I × I) := Finset.univ.filter (fun e => line e.1 e.2)
def cost (r : Rect) := r.1.card + r.2.card - 1
def good (r : Rect) := r.1.Nonempty ∧ r.2.Nonempty ∧ ∀ p ∈ r.1, ∀ l ∈ r.2, line p l
def covers (S : Finset Rect) := ∀ p l, line p l → ∃ r ∈ S, p ∈ r.1 ∧ l ∈ r.2
theorem total : flags.card = 105 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem linear : ∀ p q : I, p ≠ q → ((Finset.univ : Finset I).filter (fun l => line p l ∧ line q l)).card ≤ 1 := by decide +kernel

theorem area (r : Rect) (h : good r) : (r.1 ×ˢ r.2).card = cost r := by
  have hp := Finset.card_pos.mpr h.1
  have hl := Finset.card_pos.mpr h.2.1
  rw [Finset.card_product]
  unfold cost
  by_cases one : r.1.card ≤ 1
  · have e : r.1.card = 1 := by omega
    simp [e]
  · obtain ⟨p,hp',q,hq',ne⟩ := Finset.one_lt_card.mp (by omega : 1 < r.1.card)
    have sub : r.2 ⊆ Finset.univ.filter (fun l => line p l ∧ line q l) := by
      intro l h'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2.2 p hp' l h',h.2.2 q hq' l h'⟩
    have bound := (Finset.card_le_card sub).trans (linear p q ne)
    have e : r.2.card = 1 := by omega
    simp [e]

theorem boxFloor (S : Finset Rect) (ok : ∀ r∈S, good r) (all : covers S) : 105 ≤ ∑ r∈S, cost r := by
  classical
  have sub : flags ⊆ S.biUnion (fun r => r.1 ×ˢ r.2) := by
    rintro ⟨p,l⟩ h
    obtain ⟨r,hr,hp,hl⟩ := all p l (Finset.mem_filter.mp h).2
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_product.mpr ⟨hp,hl⟩⟩
  calc
    105 = flags.card := total.symm
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ r∈S, (r.1 ×ˢ r.2).card := Finset.card_biUnion_le
    _ = _ := Finset.sum_congr rfl (fun r hr => area r (ok r hr))

def nbr (p : I) := Finset.univ.filter (line p)
def star (p : I) : Rect := ({p},nbr p)
def stars := Finset.univ.image star
theorem rows : ∀ p, (nbr p).card=5 := by decide +kernel
theorem starGood : ∀ r∈stars, good r := by
  intro r hr
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hr
  refine ⟨Finset.singleton_nonempty _,Finset.card_pos.mp (by change 0 < (nbr p).card; rw [rows p]; decide),?_⟩
  intro x hx l hl
  have eq : x=p := Finset.mem_singleton.mp hx
  exact eq.symm ▸ (Finset.mem_filter.mp hl).2
theorem starCovers : covers stars := by
  intro p l hl
  exact ⟨star p,Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,Finset.mem_singleton_self _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem starTotal : (∑ r∈stars,cost r) = 105 := by decide +kernel
theorem optimum (k : ℕ) : (∃ S, (∀ r∈S,good r) ∧ covers S ∧ ∑ r∈S,cost r ≤ k+1) ↔ 104 ≤ k := by
  constructor
  · rintro ⟨S,ok,all,h⟩
    have := boxFloor S ok all
    omega
  · intro h
    exact ⟨stars,starGood,starCovers,by rw [starTotal]; omega⟩
end Plane18488
