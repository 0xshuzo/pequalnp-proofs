import PEqualNP.Defs

namespace PEqualNP.Outside.Guard9743
variable {P L : Type}
def Hit {I : Type} (X S : I → Prop) := ∃ i, X i ∧ S i
def Tile (U S : P → Prop) (V T : L → Prop) (X : P → Prop) (Y : L → Prop) :=
  Hit X U ∧ Hit Y V ∧ (Hit X S ∨ Hit Y T)
def Sound (E : P → L → Prop) (U S : P → Prop) (V T : L → Prop) :=
  ∀ X Y, Tile U S V T X Y → ∃ p l, X p ∧ Y l ∧ E p l
def Sparse (E : P → L → Prop) :=
  ∀ ⦃p q u v⦄, E p u → E p v → E q u → E q v → p=q ∨ u=v

theorem dyad {E : P → L → Prop} {U S : P → Prop} {V T : L → Prop}
    (ok : Sound E U S V T) {p l} (a : U p) (b : V l) (c : S p ∨ T l) : E p l := by
  have h : Tile U S V T (fun x => x=p) (fun y => y=l) := by
    refine ⟨⟨p,rfl,a⟩,⟨l,rfl,b⟩,?_⟩
    rcases c with c|c
    · exact Or.inl ⟨p,rfl,c⟩
    · exact Or.inr ⟨l,rfl,c⟩
  obtain ⟨q,v,rfl,rfl,e⟩ := ok _ _ h
  exact e

theorem leftSpill {E : P → L → Prop} {U S : P → Prop} {V T : L → Prop}
    (ok : Sound E U S V T) {p z l} (pu : U p) (lv : V l) (sz : S z) (gap : ¬E p l) : E z l := by
  have h : Tile U S V T (fun x => x=p ∨ x=z) (fun y => y=l) :=
    ⟨⟨p,Or.inl rfl,pu⟩,⟨l,rfl,lv⟩,Or.inl ⟨z,Or.inr rfl,sz⟩⟩
  obtain ⟨q,v,hq,rfl,e⟩ := ok _ _ h
  rcases hq with rfl|rfl
  · exact (gap e).elim
  · exact e

theorem centers {E : P → L → Prop} {U S : P → Prop} {V T : L → Prop}
    (ok : Sound E U S V T) {a b} (au : U a) (as' : S a) (bv : V b) (bt : T b) :
    (∀ l, V l → E a l) ∧ (∀ p, U p → E p b) :=
  ⟨fun _ h => dyad ok au h (.inl as'),fun _ h => dyad ok h bv (.inr bt)⟩

theorem innerGap {E : P → L → Prop} (sp : Sparse E)
    {a p : P} {b v : L} (ap : a≠p) (bv : b≠v) (ab : E a b)
    (av : E a v) (pb : E p b) : ¬E p v := by
  intro pv
  rcases sp ab av pb pv with eq|eq
  · exact ap eq
  · exact bv eq

theorem fullGuardLeft {E : P → L → Prop} {U S : P → Prop} {V T : L → Prop}
    (ok : Sound E U S V T) (sp : Sparse E) {a p : P} {b v w : L}
    (au : U a) (as' : S a) (bv : V b) (bt : T b)
    (pu : U p) (ap : a≠p) (vv : V v) (wv : V w)
    (vb : b≠v) (wb : b≠w) (vw : v≠w) : ∀ z, S z ↔ z=a := by
  obtain ⟨left,right⟩ := centers ok au as' bv bt
  intro z
  constructor
  · intro sz
    have zv := leftSpill ok pu vv sz (innerGap sp ap vb (left b bv) (left v vv) (right p pu))
    have zw := leftSpill ok pu wv sz (innerGap sp ap wb (left b bv) (left w wv) (right p pu))
    exact (sp zv zw (left v vv) (left w wv)).resolve_right vw
  · rintro rfl
    exact as'

theorem transpose {E : P → L → Prop} {U S : P → Prop} {V T : L → Prop}
    (ok : Sound E U S V T) : Sound (fun l p => E p l) V T U S := by
  rintro Y X ⟨v,u,g⟩
  obtain ⟨p,l,hp,hl,e⟩ := ok X Y ⟨u,v,g.symm⟩
  exact ⟨l,p,hl,hp,e⟩

theorem transposeSparse {E : P → L → Prop} (sp : Sparse E) : Sparse (fun l p => E p l) := by
  intro u v p q pu qu pv qv
  exact (sp pu pv qu qv).symm
end PEqualNP.Outside.Guard9743
