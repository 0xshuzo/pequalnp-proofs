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
namespace PEqualNP.Outside.Guard9743
variable {P L : Type}
structure Arm (E : P → L → Prop) where
  U : P → Prop
  V : L → Prop
  S : P → Prop
  T : L → Prop
  safe : Sound E U S V T
  row : P
  col : L
  selectedRow : U row ∧ S row
  selectedCol : V col ∧ T col
  twoRows : ∃ p q, U p ∧ U q ∧ p≠q
  twoCols : ∃ l m, V l ∧ V m ∧ l≠m

theorem matchingCenters {E : P → L → Prop} {U S : P → Prop} {V T : L → Prop}
    (ok : Sound E U S V T) (sp : Sparse E) {p q : P} {l m : L}
    (pu : U p) (qu : U q) (lv : V l) (mv : V m) (pq : p≠q) (lm : l≠m)
    (h : S p ∨ T l) (j : S q ∨ T m) : ∃ a b, (U a ∧ S a) ∧ V b ∧ T b := by
  have impossible (cross : E p m) (anti : E q l) : False :=
    (sp (dyad ok pu lv h) cross anti (dyad ok qu mv j)).elim pq lm
  rcases h with hs|ht <;> rcases j with js|jt
  · exact (impossible (dyad ok pu mv (.inl hs)) (dyad ok qu lv (.inl js))).elim
  · exact ⟨p,m,⟨pu,hs⟩,mv,jt⟩
  · exact ⟨q,l,⟨qu,js⟩,lv,ht⟩
  · exact (impossible (dyad ok pu mv (.inr jt)) (dyad ok qu lv (.inr ht))).elim

theorem sameU {E : P → L → Prop} (sp : Sparse E) (a b : Arm E)
    (u : a.U=b.U) : a.col=b.col := by
  obtain ⟨p,q,hp,hq,ne⟩ := a.twoRows
  have p' : b.U p := u ▸ hp
  have q' : b.U q := u ▸ hq
  exact (sp (dyad a.safe hp a.selectedCol.1 (.inr a.selectedCol.2))
    (dyad b.safe p' b.selectedCol.1 (.inr b.selectedCol.2))
    (dyad a.safe hq a.selectedCol.1 (.inr a.selectedCol.2))
    (dyad b.safe q' b.selectedCol.1 (.inr b.selectedCol.2))).resolve_left ne

theorem sameV {E : P → L → Prop} (sp : Sparse E) (a b : Arm E)
    (v : a.V=b.V) : a.row=b.row := by
  obtain ⟨l,m,hl,hm,ne⟩ := a.twoCols
  have l' : b.V l := v ▸ hl
  have m' : b.V m := v ▸ hm
  exact (sp (dyad a.safe a.selectedRow.1 hl (.inl a.selectedRow.2))
    (dyad a.safe a.selectedRow.1 hm (.inl a.selectedRow.2))
    (dyad b.safe b.selectedRow.1 l' (.inl b.selectedRow.2))
    (dyad b.safe b.selectedRow.1 m' (.inl b.selectedRow.2))).resolve_right ne

theorem firstMeet {E : P → L → Prop} (sp : Sparse E) (a b : Arm E)
    (share : (a.U=b.U ∧ a.V=b.V) ∨ (a.U=b.U ∧ a.S=b.S) ∨ (a.V=b.V ∧ a.T=b.T)) :
    (a.row,a.col)=(b.row,b.col) := by
  rcases share with ⟨u,v⟩|⟨u,s⟩|⟨v,t⟩
  · exact Prod.ext (sameV sp a b v) (sameU sp a b u)
  · have h : b.U a.row := u ▸ a.selectedRow.1
    have j : b.S a.row := s ▸ a.selectedRow.2
    obtain ⟨l,m,hl,hm,ne⟩ := b.twoCols
    have eq := (sp (dyad b.safe h hl (.inl j)) (dyad b.safe h hm (.inl j))
      (dyad b.safe b.selectedRow.1 hl (.inl b.selectedRow.2))
      (dyad b.safe b.selectedRow.1 hm (.inl b.selectedRow.2))).resolve_right ne
    exact Prod.ext eq (sameU sp a b u)
  · have h : b.V a.col := v ▸ a.selectedCol.1
    have j : b.T a.col := t ▸ a.selectedCol.2
    obtain ⟨p,q,hp,hq,ne⟩ := b.twoRows
    have eq := (sp (dyad b.safe hp h (.inr j)) (dyad b.safe hp b.selectedCol.1 (.inr b.selectedCol.2))
      (dyad b.safe hq h (.inr j)) (dyad b.safe hq b.selectedCol.1 (.inr b.selectedCol.2))).resolve_left ne
    exact Prod.ext (sameV sp a b v) eq

theorem tariff {anchors stars terms guards pure first joins total : Nat}
    (coverage : 21 ≤ stars+2*anchors)
    (stock : 104+anchors ≤ pure+stars+2*terms)
    (reader : anchors ≤ first) (tree : stars+terms ≤ joins+1)
    (paid : pure+guards+first+stars+terms+joins ≤ total) :
    124+guards ≤ total := by omega
end PEqualNP.Outside.Guard9743
