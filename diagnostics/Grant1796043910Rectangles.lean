import PEqualNP.Defs

namespace PEqualNP.Outside.Grant1796043910Rectangles

def A (r c : Fin 8) := (14500150567228511850 : Nat).testBit (8*r.val+c.val)
def mark : Fin 8 → Fin 8 := ![3,2,6,5,0,1,4,7]

theorem diag : ∀ r, A r (mark r) = true := by decide +kernel

theorem cross : ∀ i j, A i (mark j) = true → A j (mark i) = true → i = j := by
  decide +kernel

theorem rectangle_count {R : Type*} [Fintype R] (row col : R → Fin 8 → Prop)
    (safe : ∀ t i j, row t i → col t j → A i j = true)
    (cover : ∀ i, ∃ t, row t i ∧ col t (mark i)) : 8 ≤ Fintype.card R := by
  classical
  choose owner left right using cover
  have inj : Function.Injective owner := by
    intro i j eq
    apply cross i j
    · exact safe (owner i) i (mark j) (left i) (eq.symm ▸ right j)
    · exact safe (owner j) j (mark i) (left j) (eq ▸ right i)
  simpa using Fintype.card_le_of_injective owner inj

theorem two_rectangles_per_product {k : Nat}
    (row col : (Fin k × Bool) → Fin 8 → Prop)
    (eq : ∀ r c, A r c = true ↔ ∃ t, row t r ∧ col t c) : 4 ≤ k := by
  have bound := rectangle_count row col
    (fun t i j h h' => (eq i j).2 ⟨t,h,h'⟩)
    (fun i => (eq i (mark i)).1 (diag i))
  simp at bound
  omega

end PEqualNP.Outside.Grant1796043910Rectangles
