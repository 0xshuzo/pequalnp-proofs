import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.OppositeShore

variable {A B : Type}

def seen (R : A → B → Prop) (x : A → Prop) (y : B → Prop) : Prop :=
  ∃ i j, x i ∧ y j ∧ R i j

def small {T : Type} (a b : T) (x : T) : Prop := x=a ∨ x=b

def low (C U Q : A → B → Prop) (x : A → Prop) (y : B → Prop) : Prop :=
  seen C x y ∨ (seen U x y ∧ seen Q x y)

def lowEdge (C U Q : A → B → Prop) (a : A) (b : B) : Prop :=
  C a b ∨ (U a b ∧ Q a b)

/-- A bipartite positive bypass cannot rescue the rectangle spanned by a
missed true edge and a spurious high dyad without accepting a true dyad of
that rectangle.  This permits arbitrary higher minterms in the low clamp. -/
theorem opposite (E C U Q : A → B → Prop)
    (sub : ∀ i j, E i j → U i j) (clean : ∀ i j, C i j → E i j)
    (sound : ∀ x y, low C U Q x y → seen E x y)
    (a c : A) (b d : B) (miss : ¬ lowEdge C U Q a b)
    (trueE : E a b) (bad : U c d) (falseD : ¬ E c d)
    (rescue : low C U Q (small a c) (small b d)) :
    ∃ i j, small a c i ∧ small b d j ∧ E i j ∧ lowEdge C U Q i j := by
  rcases rescue with ⟨i,j,hi,hj,hc⟩ | ⟨_,i,j,hi,hj,hq⟩
  · exact ⟨i,j,hi,hj,clean i j hc,Or.inl hc⟩
  · have lowQ (i : A) (j : B) (e : E i j) (q : Q i j) : lowEdge C U Q i j :=
      Or.inr ⟨sub i j e,q⟩
    rcases hi with hia | hic <;> rcases hj with hjb | hjd
    · subst i
      subst j
      exact (miss (lowQ a b trueE hq)).elim
    · subst i
      subst j
      have hits := sound (small a c) (fun j => j=d)
        (Or.inr ⟨⟨c,d,Or.inr rfl,rfl,bad⟩,⟨a,d,Or.inl rfl,rfl,hq⟩⟩)
      obtain ⟨i,j,hi,hj,edge⟩ := hits
      subst j
      have e : E a d := by
        rcases hi with hi|hi
        · simpa only [hi] using edge
        · exact (falseD (hi ▸ edge)).elim
      exact ⟨a,d,Or.inl rfl,Or.inr rfl,e,lowQ a d e hq⟩
    · subst i
      subst j
      have hits := sound (fun i => i=c) (small b d)
        (Or.inr ⟨⟨c,d,rfl,Or.inr rfl,bad⟩,⟨c,b,rfl,Or.inl rfl,hq⟩⟩)
      obtain ⟨i,j,hi,hj,edge⟩ := hits
      subst i
      have e : E c b := by
        rcases hj with hj|hj
        · simpa only [hj] using edge
        · exact (falseD (hj ▸ edge)).elim
      exact ⟨c,b,Or.inr rfl,Or.inl rfl,e,lowQ c b e hq⟩
    · subst i
      subst j
      have hits := sound (fun i => i=c) (fun j => j=d)
        (Or.inr ⟨⟨c,d,rfl,rfl,bad⟩,⟨c,d,rfl,rfl,hq⟩⟩)
      obtain ⟨i,j,hi,hj,edge⟩ := hits
      subst i
      subst j
      exact (falseD edge).elim

end PEqualNP.Outside.L_meta_9806.OppositeShore
