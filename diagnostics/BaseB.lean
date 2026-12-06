import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
attribute [local instance] Classical.propDecidable Classical.decEq
variable {V E : Type} (s d : E → V)

def Edge (u v : V) : Prop :=
  ∃e, (s e=u ∧ d e=v) ∨ (s e=v ∧ d e=u)

def boundary (f : V → Bool) (e : E) := f (s e) != f (d e)

theorem determined (root : V) (conn : ∀x y, ReflTransGen (Edge s d) x y)
    {f h : V → Bool} (same : boundary s d f=boundary s d h) (base : f root=h root) : f=h := by
  funext v
  have path := conn root v
  induction path with
  | refl => exact base
  | @tail b c _ step ih =>
    obtain ⟨e,h₁|h₂⟩ := step
    · obtain ⟨u,w⟩:=h₁
      have z:=congrFun same e
      change (f (s e) != f (d e))=(h (s e) != h (d e)) at z
      rw [u,w,ih] at z
      revert z
      cases h b <;> cases f c <;> cases h c <;> decide
    · obtain ⟨u,w⟩:=h₂
      have z:=congrFun same e
      change (f (s e) != f (d e))=(h (s e) != h (d e)) at z
      rw [u,w,ih] at z
      revert z
      cases h b <;> cases f c <;> cases h c <;> decide

abbrev Norm (root : V) := {f : V → Bool // f root=false}

noncomputable def normEquiv (root : V) : Norm root ≃ ({x : V // x ≠ root} → Bool) := by
  classical
  exact { toFun := fun f x=>f.val x
          invFun := fun g=>⟨fun x=>if e:x=root then false else g ⟨x,e⟩,by simp⟩
          left_inv := by
            intro f
            apply Subtype.ext
            funext x
            by_cases e:x=root
            · subst x; simp [f.property]
            · simp [e]
          right_inv := by intro g; funext x; simp [x.property] }

variable {s d}
theorem normalized (root : V) (f : V → Bool) :
    ∃ h : Norm root, boundary s d h.val=boundary s d f := by
  refine ⟨⟨fun v=>f v != f root, by simp⟩,?_⟩
  funext e
  simp only [boundary]
  cases f (s e) <;> cases f (d e) <;> cases f root <;> decide

theorem balancedCount [Fintype V] [Fintype E] (root : V) (conn : ∀x y, ReflTransGen (Edge s d) x y) :
    Fintype.card {w : E → Bool // ∃ f : V → Bool, boundary s d f=w} = 2^(Fintype.card V-1) := by
  classical
  let encode (h : Norm root) : {w : E → Bool // ∃ f : V → Bool, boundary s d f=w} :=
    ⟨boundary s d h.val,h.val,rfl⟩
  have inj : Function.Injective encode := by
    intro a b eq
    exact Subtype.ext (determined s d root conn (congrArg Subtype.val eq) (a.property.trans b.property.symm))
  have surj : Function.Surjective encode := by
    rintro ⟨w,f,rfl⟩
    obtain ⟨h,eq⟩ := normalized (s:=s) (d:=d) root f
    exact ⟨h,Subtype.ext eq⟩
  let bij := Equiv.ofBijective encode ⟨inj,surj⟩
  rw [← Fintype.card_congr bij,Fintype.card_congr (normEquiv root)]
  rw [Fintype.card_fun,Fintype.card_bool]
  congr 1
  simpa only [Fintype.card_unique] using Fintype.card_subtype_compl (fun x : V=>x=root)

end PEqualNP.Outside.L_lib_2380_aux

namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
attribute [local instance] Classical.propDecidable Classical.decEq
variable {V E : Type} {s d : E → V}

def Link (s d : E → V) (z : E → Bool) (x y : V × Bool) : Prop :=
  ∃ e, ((s e=x.1 ∧ d e=y.1) ∨ (s e=y.1 ∧ d e=x.1)) ∧ (x.2 != y.2)=z e

private theorem xorFlip (a b : Bool) : ((!a) != (!b))=(a != b) := by cases a <;> cases b <;> decide
private theorem xorComm (a b : Bool) : (a != b)=(b != a) := by cases a <;> cases b <;> decide
private theorem xorUnique (a b t : Bool) : (a != b)=t → b=(a != t) := by cases a <;> cases b <;> cases t <;> decide
private theorem xorRight (a t : Bool) : (a != (a != t))=t := by cases a <;> cases t <;> decide

variable {z : E → Bool}
private theorem revStep {x y : V × Bool} (h : Link s d z x y) : Link s d z y x := by
  obtain ⟨e,h,b⟩:=h
  exact ⟨e,h.symm, (xorComm _ _).trans b⟩

private theorem revPath {x y : V × Bool} (h : ReflTransGen (Link s d z) x y) :
    ReflTransGen (Link s d z) y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact (ReflTransGen.single (revStep step)).trans ih

private def swapSheet (x : V × Bool) : V × Bool := (x.1,!x.2)
private theorem flipPath {x y : V × Bool} (h : ReflTransGen (Link s d z) x y) :
    ReflTransGen (Link s d z) (swapSheet x) (swapSheet y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,h,b⟩:=step
    exact ih.tail ⟨e,h,(xorFlip _ _).trans b⟩

private theorem existsSheet (root : V) (conn : ∀x y, ReflTransGen (Edge s d) x y) (v : V) :
    ∃b, ReflTransGen (Link s d z) (root,false) (v,b) := by
  have path:=conn root v
  induction path with
  | refl => exact ⟨false,.refl⟩
  | tail _ step ih =>
    obtain ⟨b,h⟩:=ih
    obtain ⟨e,eok⟩:=step
    exact ⟨b != z e,h.tail ⟨e,eok,xorRight _ _⟩⟩

theorem unbalancedIff (root : V) (conn : ∀x y, ReflTransGen (Edge s d) x y) :
    (∀x y, ReflTransGen (Link s d z) x y) ↔ ¬ ∃f : V → Bool, boundary s d f=z := by
  constructor
  · intro all ⟨f,bal⟩
    have inv {x y} (h : Link s d z x y) : (x.2 != f x.1)=(y.2 != f y.1) := by
      obtain ⟨e,h,c⟩:=h
      have val:=congrFun bal e
      change (f (s e) != f (d e))=z e at val
      have bits : ∀ a b u v : Bool, (a != b)=(u != v) → (a != u)=(b != v) := by decide
      apply bits
      obtain ⟨u,v⟩|⟨u,v⟩:=h
      · rw [u,v] at val; exact c.trans val.symm
      · rw [u,v] at val; exact (c.trans val.symm).trans (xorComm _ _)
    have const {x y} (h : ReflTransGen (Link s d z) x y) : (x.2 != f x.1)=(y.2 != f y.1) := by
      induction h with
      | refl => rfl
      | tail _ step ih => exact ih.trans (inv step)
    have no := const (all (root,false) (root,true))
    cases hh : f root <;> simp [hh] at no
  · intro unbal
    let reach (v : V) (b : Bool) := ReflTransGen (Link s d z) (root,false) (v,b)
    choose f hf using (existsSheet (z:=z) root conn)
    by_cases multiple : ∃v, reach v false ∧ reach v true
    · obtain ⟨v,a,b⟩:=multiple
      have path : reach root true := a.trans (revPath (flipPath b))
      have both (v : V) (b : Bool) : reach v b := by
        by_cases eq : f v=b
        · rw [←eq]; exact hf v
        · have opp : (!f v)=b := by revert eq; cases f v <;> cases b <;> decide
          rw [←opp]
          exact path.trans (flipPath (hf v))
      rintro ⟨v,a⟩ ⟨w,b⟩
      exact (revPath (both v a)).trans (both w b)
    · exfalso
      apply unbal
      refine ⟨f,?_⟩
      funext e
      have step : Link s d z (s e,f (s e)) (d e,f (s e) != z e) :=
        ⟨e,Or.inl ⟨rfl,rfl⟩,xorRight _ _⟩
      have one := (hf (s e)).tail step
      have two := hf (d e)
      have uniq {v a b} (aok : reach v a) (bok : reach v b) : a=b := by
        cases a <;> cases b
        · rfl
        · exact (multiple ⟨v,aok,bok⟩).elim
        · exact (multiple ⟨v,bok,aok⟩).elim
        · rfl
      have eq := uniq one two
      change (f (s e) != f (d e))=z e
      rw [←eq]
      exact xorRight _ _

end PEqualNP.Outside.L_lib_2380_aux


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
    walkMap (P:=I) (Q:=Whole I l r) id (fun {_ _} h=> Or.inl h) p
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


namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
attribute [local instance] Classical.propDecidable Classical.decEq
variable {I V U : Type}
abbrev Site (I V U : Type) := (V ⊕ U) × I × Bool
def embedL (i : I) (p : V×Bool) : Site I V U := (Sum.inl p.1,i,p.2)
def embedR (i : I) (p : U×Bool) : Site I V U := (Sum.inr p.1,i,p.2)

def Together (F : I → V × Bool → V × Bool → Prop) (G : I → U × Bool → U × Bool → Prop) :
    Site I V U → Site I V U → Prop :=
  fun x y=>x.2.1=y.2.1 ∧ match x.1,y.1 with
  | .inl v,.inl w => F x.2.1 (v,x.2.2) (w,y.2.2)
  | .inr v,.inr w => G x.2.1 (v,x.2.2) (w,y.2.2)
  | _,_ => False

theorem separatePaths (F : I → V × Bool → V × Bool → Prop) (G : I → U × Bool → U × Bool → Prop)
    (x y : Site I V U) : ReflTransGen (Together F G) x y ↔
    Together (fun i=>ReflTransGen (F i)) (fun i=>ReflTransGen (G i)) x y := by
  constructor
  · intro p
    induction p with
    | refl => rcases x with ⟨v|v,i,b⟩ <;> exact ⟨rfl,.refl⟩
    | @tail y z _ h ih =>
      obtain ⟨xv,xi,xb⟩:=x
      obtain ⟨yv,yi,yb⟩:=y
      obtain ⟨zv,zi,zb⟩:=z
      obtain ⟨e,step⟩:=h
      obtain ⟨d,pre⟩:=ih
      change yi=zi at e
      change xi=yi at d
      subst zi; subst yi
      cases xv <;> cases yv <;> cases zv <;> first | exact ⟨rfl,pre.tail step⟩ | contradiction
  · rintro ⟨e,h⟩
    obtain ⟨xv,xi,xb⟩:=x
    obtain ⟨yv,yi,yb⟩:=y
    change xi=yi at e
    subst yi
    cases xv with
    | inl x =>
      cases yv with
      | inl y => exact walkMap (embedL xi) (fun {_ _} st=>⟨rfl,st⟩) h
      | inr y => exact False.elim h
    | inr x =>
      cases yv with
      | inl y => exact False.elim h
      | inr y => exact walkMap (embedR xi) (fun {_ _} st=>⟨rfl,st⟩) h

private theorem rootMix {V E : Type} (s d : E → V) (z : E → Bool) (root : V)
    (con : ∀x y,ReflTransGen (Edge s d) x y) (a b : Bool) :
    ReflTransGen (Link s d z) (root,a) (root,b) ↔ a=b ∨ ¬ ∃f,boundary s d f=z := by
  by_cases e:a=b
  · subst b; exact ⟨fun _=>Or.inl rfl,fun _=>.refl⟩
  · constructor
    · intro p
      right
      apply (unbalancedIff root con).mp
      have step : ReflTransGen (Link s d z) (root,false) (root,true) := by
        cases a <;> cases b <;> first | exact p | exact revPath p | contradiction
      have all (v) (t : Bool) : ReflTransGen (Link s d z) (root,false) (v,t) := by
        obtain ⟨u,pu⟩:=existsSheet (z:=z) root con v
        by_cases eq:u=t
        · rwa [←eq]
        · have eq' : (!u)=t := by revert eq; cases u <;> cases t <;> decide
          rw [←eq']
          exact step.trans (flipPath pu)
      rintro ⟨x,c⟩ ⟨y,b⟩
      exact (revPath (all x c)).trans (all y b)
    · rintro (h|h)
      · contradiction
      · exact (unbalancedIff root con).mpr h _ _

private theorem rootPort {V E : Type} (s d : E → V) (z : E → Bool) (root : V)
    (con : ∀x y,ReflTransGen (Edge s d) x y) (v : V) (t : Bool) :
    ∃ b,ReflTransGen (Link s d z) (v,t) (root,b) := by
  obtain ⟨b,p⟩:=existsSheet (z:=z) root con v
  by_cases e:b=t
  · exact ⟨false,e ▸ revPath p⟩
  · have b' : (!b)=t := by revert e; cases b <;> cases t <;> decide
    exact ⟨true,b' ▸ revPath (flipPath p)⟩

end PEqualNP.Outside.L_lib_2380_aux
