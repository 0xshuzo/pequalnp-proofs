import PEqualNP.Defs
namespace PEqualNP.Outside.GuardCompletion9743
variable {P L : Type}
def Hits {I} (X T : I → Prop) : Prop := ∃ v, X v ∧ T v
def Edge (E : P → L → Prop) (X : P → Prop) (Y : L → Prop) := ∃ p l, X p ∧ Y l ∧ E p l
def enlarged (E : P → L → Prop) (S : P → Prop) (T : L → Prop) (p : P) (l : L) :=
  E p l ∨ ((∀ z, S z → E z l) ∧ (∀ w, T w → E p w))
theorem characterize (E : P → L → Prop) (U S : P → Prop) (V T : L → Prop) :
    (∀ X Y, Hits X U → Hits Y V → (Hits X S ∨ Hits Y T) → Edge E X Y) ↔
      ∀ p l, U p → V l → enlarged E S T p l := by
  constructor
  · intro h p l pu lv
    by_cases e : E p l
    · exact .inl e
    · right
      constructor
      · intro z sz
        obtain ⟨q,v,hq,hv,eqv⟩ := h (fun x => x=p ∨ x=z) (fun y => y=l)
          ⟨p, .inl rfl, pu⟩ ⟨l, rfl, lv⟩ (.inl ⟨z,.inr rfl,sz⟩)
        subst v
        rcases hq with rfl|rfl
        · exact (e eqv).elim
        · exact eqv
      · intro w tw
        obtain ⟨q,v,hq,hv,eqv⟩ := h (fun x => x=p) (fun y => y=l ∨ y=w)
          ⟨p,rfl,pu⟩ ⟨l,.inl rfl,lv⟩ (.inr ⟨w,.inr rfl,tw⟩)
        subst q
        rcases hv with rfl|rfl
        · exact (e eqv).elim
        · exact eqv
  · rintro h X Y ⟨p,x,pu⟩ ⟨l,y,lv⟩ guard
    rcases h p l pu lv with e|⟨ex,ey⟩
    · exact ⟨p,l,x,y,e⟩
    · rcases guard with ⟨z,xz,sz⟩|⟨w,yw,tw⟩
      · exact ⟨z,l,xz,y,ex z sz⟩
      · exact ⟨p,w,x,yw,ey w tw⟩

theorem completion {K : Type} (E : P → L → Prop) (S : P → Prop) (T : L → Prop)
    (U : K → P → Prop) (V : K → L → Prop) (R : P → L → Prop)
    (safe : ∀ i p l, U i p → V i l → enlarged E S T p l)
    (old : ∀ p l, R p l → E p l)
    (cover : ∀ p l, E p l → R p l ∨ ((S p ∨ T l) ∧ ∃ i, U i p ∧ V i l)) (X Y) :
    Edge E X Y ↔ Edge R X Y ∨ ((Hits X S ∨ Hits Y T) ∧ ∃ i, Hits X (U i) ∧ Hits Y (V i)) := by
  constructor
  · rintro ⟨p,l,x,y,e⟩
    rcases cover p l e with r|⟨g,i,h,j⟩
    · exact .inl ⟨p,l,x,y,r⟩
    · refine .inr ⟨?_,i,⟨p,x,h⟩,⟨l,y,j⟩⟩
      exact g.elim (fun s => .inl ⟨p,x,s⟩) (fun t => .inr ⟨l,y,t⟩)
  · rintro (⟨p,l,x,y,r⟩|⟨g,i,u,v⟩)
    · exact ⟨p,l,x,y,old p l r⟩
    · exact (characterize E (U i) S (V i) T).2 (safe i) X Y u v g
end PEqualNP.Outside.GuardCompletion9743
