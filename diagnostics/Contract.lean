import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
variable {X J : Type} (I : X → X → Prop) (l r : J → X)
def Socket (a : J) (x : X) := l a=x ∨ r a=x
def Across (x y : X) := ∃ a, (x=l a ∧ y=r a) ∨ (x=r a ∧ y=l a)
def Whole (x y : X) := I x y ∨ Across l r x y
def Reduced (a b : J) := ∃ x y, Socket l r a x ∧ Socket l r b y ∧ ReflTransGen I x y

private theorem walkMap {A B : Type} {P : A → A → Prop} {Q : B → B → Prop}
    (f : A → B) (h : ∀ {a b},P a b → Q (f a) (f b)) {x y} (p : ReflTransGen P x y) :
    ReflTransGen Q (f x) (f y) := by
  induction p with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (h s)

private theorem reverseWalk {P : X → X → Prop} (s : Symmetric P) {x y : X}
    (p : ReflTransGen P x y) : ReflTransGen P y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact (ReflTransGen.single (s e)).trans ih

private theorem common {a : J} {x y : X} (h : Socket l r a x) (k : Socket l r a y) :
    ReflTransGen (Whole I l r) x y := by
  rcases h with h|h <;> rcases k with k|k <;> subst x <;> subst y
  · exact .refl
  · exact .single (Or.inr ⟨a,Or.inl ⟨rfl,rfl⟩⟩)
  · exact .single (Or.inr ⟨a,Or.inr ⟨rfl,rfl⟩⟩)
  · exact .refl

theorem contractBridge (symm : Symmetric I)
    (cover : ∀x, ∃a y, Socket l r a y ∧ ReflTransGen I x y) :
    (∀ x y, ReflTransGen (Whole I l r) x y) ↔ (∀ a b, ReflTransGen (Reduced I l r) a b) := by
  have inside {x y : X} (p : ReflTransGen I x y) : ReflTransGen (Whole I l r) x y :=
    walkMap id (fun {_ _} h=> Or.inl h) p
  constructor
  · intro all a b
    have inv {x} (p : ReflTransGen (Whole I l r) (l a) x) :
        ∃c u, ReflTransGen (Reduced I l r) a c ∧ Socket l r c u ∧ ReflTransGen I u x := by
      induction p with
      | refl => exact ⟨a,l a,.refl,Or.inl rfl,.refl⟩
      | @tail x y _ step ih =>
        obtain ⟨c,u,p,atU,tail⟩:=ih
        rcases step with e|⟨d,h|h⟩
        · exact ⟨c,u,p,atU,tail.tail e⟩
        · exact ⟨d,y,p.tail ⟨u,x,atU,Or.inl h.1.symm,tail⟩,Or.inr h.2.symm,.refl⟩
        · exact ⟨d,y,p.tail ⟨u,x,atU,Or.inr h.1.symm,tail⟩,Or.inl h.2.symm,.refl⟩
    obtain ⟨c,u,path,hit,suf⟩:=inv (all (l a) (l b))
    exact path.tail ⟨u,l b,hit,Or.inl rfl,suf⟩
  · intro all x y
    obtain ⟨a,u,ha,p⟩:=cover x
    obtain ⟨b,v,hb,q⟩:=cover y
    have lift {c d} (t : ReflTransGen (Reduced I l r) c d) : ReflTransGen (Whole I l r) (l c) (l d) := by
      induction t with
      | refl => exact .refl
      | @tail e f _ move ih =>
        obtain ⟨i,j,hi,hj,walk⟩:=move
        exact ((ih.trans (common I l r (Or.inl rfl) hi)).trans (inside walk)).trans
          (common I l r hj (Or.inl rfl))
    exact ((((inside p).trans (common I l r ha (Or.inl rfl))).trans (lift (all a b))).trans
      (common I l r (Or.inl rfl) hb)).trans (inside (reverseWalk symm q))

end PEqualNP.Outside.L_lib_2380_aux
