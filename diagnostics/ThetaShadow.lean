import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9737.ThetaShadow
variable {P L : Type}
def noSquare (E : P → L → Prop) := ∀ p q l m, E p l → E p m → E q l → E q m → p=q ∨ l=m
def interior (E : P → L → Prop) (a : P) (b : L) (p : P) (l : L) := E p b ∧ E a l ∧ E p l

/-- The only true edges in a rectangle that uses the unique false dyad are
two endpoint stars and the interior edges of length-three paths. -/
theorem rectShadow (E : P → L → Prop) (a : P) (b : L)
    (X : Set P) (Y : Set L) (ha : a∈X) (hb : b∈Y)
    (safe : ∀ p∈X, ∀ l∈Y, E p l ∨ (p=a ∧ l=b))
    (p : P) (l : L) (hp : p∈X) (hl : l∈Y) (edge : E p l) :
    p=a ∨ l=b ∨ interior E a b p l := by
  by_cases e : p=a
  · exact Or.inl e
  by_cases f : l=b
  · exact Or.inr (Or.inl f)
  obtain hit|bad := safe p hp b hb
  · obtain back|bad := safe a ha l hl
    · exact Or.inr (Or.inr ⟨hit,back,edge⟩)
    · exact False.elim (f bad.2)
  · exact False.elim (e bad.1)

/-- Once a point of the interior matching is fixed, at most one line joins it.
Dually once its line is fixed, at most one point joins it. -/
theorem matching (E : P → L → Prop) (sq : noSquare E) (a : P) (b : L) (off : ¬E a b) :
    (∀ p l m, interior E a b p l → interior E a b p m → l=m) ∧
    (∀ p q l, interior E a b p l → interior E a b q l → p=q) := by
  constructor
  · rintro p l m ⟨pb,al,pl⟩ ⟨_,am,pm⟩
    rcases sq p a l m pl pm al am with eq|eq
    · exact False.elim (off (eq ▸ pb))
    · exact eq
  · rintro p q l ⟨pb,al,pl⟩ ⟨qb,_,ql⟩
    rcases sq p q l b pl pb ql qb with eq|eq
    · exact eq
    · exact False.elim (off (eq ▸ al))

theorem aggregate {I : Type} (E : P → L → Prop) (a : P) (b : L) (X : I → Set P) (Y : I → Set L)
    (dirty : ∀ i, a ∈ X i ∧ b ∈ Y i)
    (safe : ∀ i p, p ∈ X i → ∀ l, l ∈ Y i → E p l ∨ (p=a ∧ l=b))
    {p : P} {l : L} (hit : ∃ i, p ∈ X i ∧ l ∈ Y i) (edge : E p l) :
    p=a ∨ l=b ∨ interior E a b p l := by
  obtain ⟨i,hp,hl⟩ := hit
  exact rectShadow E a b (X i) (Y i) (dirty i).1 (dirty i).2 (safe i) p l hp hl edge

end PEqualNP.Outside.L_meta_9737.ThetaShadow
