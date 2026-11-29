import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9750.ChainSeparator

variable {X A : Type} [Preorder A]
def Four (e : X → A) (P : X → Prop) : Prop :=
  ∃ a b c d, P a ∧ ¬ P b ∧ P c ∧ ¬ P d ∧
    e a ≤ e b ∧ e b ≤ e c ∧ e c ≤ e d

def PosDecoder (D : A → Prop → Prop) : Prop :=
  ∀ {x y : A} {u v : Prop}, x ≤ y → (u → v) → D x u → D y v

def OneNeg (e : X → A) (P : X → Prop) : Prop :=
  ∃ (s : A → Prop) (D : A → Prop → Prop), Monotone s ∧ PosDecoder D ∧
    ∀ x, P x ↔ D (e x) (¬ s (e x))

theorem separating (e : X → A) (P : X → Prop) : OneNeg e P ↔ ¬ Four e P := by
  classical
  constructor
  · rintro ⟨s,D,hs,hd,h⟩ ⟨a,b,c,d,pa,nb,pc,nd,ab,bc,cd⟩
    have switch {x y : X} (p : P x) (n : ¬ P y) (xy : e x ≤ e y) :
        ¬ s (e x) ∧ s (e y) := by
      have block : ¬ ((¬ s (e x)) → ¬ s (e y)) := by
        intro k
        exact n ((h y).2 (hd xy k ((h x).1 p)))
      tauto
    exact (switch pc nd cd).1 ((hs bc) (switch pa nb ab).2)
  · intro no
    let s (v : A) : Prop := ∃ a b, P a ∧ ¬ P b ∧ e a ≤ e b ∧ e b ≤ v
    let D (v : A) (u : Prop) : Prop :=
      ∃ a, P a ∧ e a ≤ v ∧ ((¬ s (e a)) → u)
    refine ⟨s,D,?_,?_,?_⟩
    · intro v w le
      rintro ⟨a,b,p,n,ab,bv⟩
      exact ⟨a,b,p,n,ab,bv.trans le⟩
    · intro v w u z le uz
      rintro ⟨a,p,av,k⟩
      exact ⟨a,p,av.trans le,fun h => uz (k h)⟩
    · intro b
      constructor
      · intro p
        exact ⟨b,p,le_rfl,id⟩
      · rintro ⟨a,pa,ab,k⟩
        by_contra nb
        have sb : s (e b) := ⟨a,b,pa,nb,ab,le_rfl⟩
        have sa : ¬ s (e a) := by
          rintro ⟨x,y,px,ny,xy,ya⟩
          exact no ⟨x,y,a,b,px,ny,pa,nb,xy,ya,ab⟩
        exact k sa sb

theorem noNeg (e : X → A) (P : X → Prop) :
    (∃ d : A → Prop, Monotone d ∧ ∀ x, P x ↔ d (e x)) ↔
      ∀ a b, P a → ¬ P b → ¬ e a ≤ e b := by
  constructor
  · rintro ⟨d,hm,h⟩ a b pa nb ab
    exact nb ((h b).2 (hm ab ((h a).1 pa)))
  · intro no
    refine ⟨fun v => ∃ a, P a ∧ e a ≤ v,?_,?_⟩
    · intro v w le
      rintro ⟨a,p,av⟩
      exact ⟨a,p,av.trans le⟩
    · intro b
      constructor
      · intro pb
        exact ⟨b,pb,le_rfl⟩
      · rintro ⟨a,pa,ab⟩
        by_contra nb
        exact no a b pa nb ab

end PEqualNP.Outside.L_meta_9750.ChainSeparator
