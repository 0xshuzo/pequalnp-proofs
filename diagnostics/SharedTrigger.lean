import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9806.SharedTrigger

variable {X A I : Type} [Preorder A]

-- Each component can leave arbitrary samples unlabelled.
def Fits (e : X → A) (yes no : I → X → Prop) : Prop :=
  ∃ (s : A → Prop) (D : I → A → Prop → Prop), Monotone s ∧
    (∀ i {v w : A} {u z : Prop}, v ≤ w → (u → z) → D i v u → D i w z) ∧
    (∀ i x, yes i x → D i (e x) (¬ s (e x))) ∧
    (∀ i x, no i x → ¬ D i (e x) (¬ s (e x)))

def Linked (e : X → A) (yes no : I → X → Prop) : Prop :=
  ∃ i j a b c d, yes i a ∧ no i b ∧ yes j c ∧ no j d ∧
    e a ≤ e b ∧ e b ≤ e c ∧ e c ≤ e d

theorem exactCriterion (e : X → A) (yes no : I → X → Prop) :
    Fits e yes no ↔ ¬ Linked e yes no := by
  classical
  constructor
  · rintro ⟨s,D,hs,hd,hy,hn⟩ ⟨i,j,a,b,c,d,pa,nb,pc,nd,ab,bc,cd⟩
    have switch {t : I} {x y : X} (p : yes t x) (n : no t y) (xy : e x ≤ e y) :
        ¬ s (e x) ∧ s (e y) := by
      have block : ¬ ((¬ s (e x)) → ¬ s (e y)) := by
        intro k
        exact hn t y n (hd t xy k (hy t x p))
      tauto
    exact (switch pc nd cd).1 (hs bc (switch pa nb ab).2)
  · intro h
    let s (v : A) : Prop := ∃ i a b, yes i a ∧ no i b ∧ e a ≤ e b ∧ e b ≤ v
    let D (i : I) (v : A) (u : Prop) : Prop :=
      ∃ a, yes i a ∧ e a ≤ v ∧ ((¬ s (e a)) → u)
    refine ⟨s,D,?_,?_,?_,?_⟩
    · intro v w le
      rintro ⟨i,a,b,p,n,ab,bv⟩
      exact ⟨i,a,b,p,n,ab,bv.trans le⟩
    · intro i v w u z le uz
      rintro ⟨a,p,av,k⟩
      exact ⟨a,p,av.trans le, fun m => uz (k m)⟩
    · intro i a p
      exact ⟨a,p,le_rfl,id⟩
    · intro i b n
      rintro ⟨a,pa,ab,k⟩
      have sb : s (e b) := ⟨i,a,b,pa,n,ab,le_rfl⟩
      have sa : ¬ s (e a) := by
        rintro ⟨j,c,d,pc,nd,cd,da⟩
        exact h ⟨j,i,c,d,a,b,pc,nd,pa,n,cd,da,ab⟩
      exact k sa sb

end PEqualNP.Outside.L_meta_9806.SharedTrigger
