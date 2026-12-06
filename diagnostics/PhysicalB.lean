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
variable {V E I : Type}

theorem edgesFloor [Fintype V] [Fintype E] (root : V) (s d : E → V)
    (conn : ∀x y, ReflTransGen (Edge s d) x y) : Fintype.card V - 1 ≤ Fintype.card E := by
  classical
  have le := Fintype.card_le_of_injective
    (fun t : {w : E → Bool // ∃ f : V → Bool, boundary s d f=w}=>t.val) Subtype.val_injective
  rw [balancedCount root conn,Fintype.card_fun,Fintype.card_bool] at le
  by_contra! lt
  exact (Nat.not_lt_of_ge le) (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)

def port (W : Equiv.Perm (I × Bool)) (e : I ⊕ I) (b : Bool) : I × Bool :=
  Sum.elim (fun i=>(i,b)) (fun j=> W.symm (j,b)) e

def ActiveAdj (W : Equiv.Perm (I × Bool)) (H : Finset (I ⊕ I)) :=
  Edge (fun e : ↥H=>port W e.val false) (fun e : ↥H=>port W e.val true)

private theorem cutConnectivity (s d : E → V) :
    (∀x y, ReflTransGen (Edge s d) x y) ↔
    ∀ f : V → Bool, (∀e,f (s e)=f (d e)) → ∀x y,f x=f y := by
  constructor
  · intro conn f ok x y
    have p:=conn x y
    induction p with
    | refl => rfl
    | tail _ e ih =>
      apply ih.trans
      rcases e with ⟨e,⟨u,v⟩|⟨u,v⟩⟩
      · rw [←u,←v]; exact ok e
      · rw [←u,←v]; exact (ok e).symm
  · intro h x y
    let f (v : V) := decide (ReflTransGen (Edge s d) x v)
    have eq : ∀e,f (s e)=f (d e) := by
      intro e
      apply Bool.eq_iff_iff.mpr
      simp only [f,decide_eq_true_eq]
      exact ⟨fun p=>p.tail ⟨e,Or.inl ⟨rfl,rfl⟩⟩,fun p=>p.tail ⟨e,Or.inr ⟨rfl,rfl⟩⟩⟩
    have atX : f x=true := by simpa only [f,decide_eq_true_eq] using (ReflTransGen.refl : ReflTransGen (Edge s d) x x)
    have atY : f y=true := (h f eq x y).symm.trans atX
    simpa only [f,decide_eq_true_eq] using atY

private def bit (v : Bool) : ZMod 2 := if v then 1 else 0
private theorem crossZero (a b : Bool) : bit a + bit b = 0 ↔ a=b := by
  cases a <;> cases b <;> decide

private theorem matchSum [Fintype I] (f : I × Bool → ZMod 2) :
    ∑i : I,(f (i,false)+f (i,true)) = ∑p : I × Bool,f p := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (Finset.univ : Finset Bool)={false,true} by decide]
  simp

private theorem evenSlots [Fintype I] (W : Equiv.Perm (I × Bool)) (f : I × Bool → Bool) :
    ∑e : I ⊕ I,(bit (f (port W e false))+bit (f (port W e true)))=0 := by
  rw [Fintype.sum_sum_type]
  change (∑i : I,(bit (f (i,false))+bit (f (i,true)))) +
    (∑i : I,(bit (f (W.symm (i,false)))+bit (f (W.symm (i,true)))))=0
  rw [matchSum (fun p=>bit (f p)),matchSum (fun p=>bit (f (W.symm p))),
    Equiv.sum_comp W.symm (fun p=>bit (f p)),←two_mul]
  rw [show (2 : ZMod 2)=0 by decide,zero_mul]

theorem slotCriterion [Fintype I] (W : Equiv.Perm (I × Bool)) (H : Finset (I ⊕ I))
    (root : I) : (∀x y, ReflTransGen (ActiveAdj W H) x y) ↔
    ((∀x y, ReflTransGen (ActiveAdj W Finset.univ) x y) ∧
       Hᶜ.card ≤ 1) := by
  classical
  constructor
  · intro h
    constructor
    · intro x y
      have tr := h x y
      induction tr with
      | refl => exact .refl
      | tail _ step ih =>
        obtain ⟨e,es⟩:=step
        exact ih.tail ⟨⟨e.val,Finset.mem_univ _⟩,es⟩
    · have le := edgesFloor (root,false) _ _ h
      simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at le
      rw [Finset.card_compl,Fintype.card_sum]
      omega
  · rintro ⟨full,atMost⟩
    apply (cutConnectivity _ _).mpr
    intro f clean
    apply (cutConnectivity _ _).mp full f
    intro e
    have active (j) (hj : j∈H) : f (port W j false)=f (port W j true) := clean ⟨j,hj⟩
    change f (port W e.val false)=f (port W e.val true)
    by_cases he : e.val∈H
    · exact active _ he
    · let val (j : I ⊕ I) := bit (f (port W j false))+bit (f (port W j true))
      have zero : ∑ j,val j=0 := evenSlots W f
      have last : ∑ j,val j=val e.val := by
        apply Finset.sum_eq_single e.val
        · intro j _ ne
          apply (crossZero _ _).mpr
          apply active
          by_contra hj
          exact ne (Finset.card_le_one.mp atMost _ (Finset.mem_compl.mpr hj) _ (Finset.mem_compl.mpr he))
        · simp
      exact (crossZero _ _).mp (last.symm.trans zero)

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
      | inl y => exact walkMap (P:=F xi) (Q:=Together F G) (embedL xi) (fun {_ _} st=>⟨rfl,st⟩) h
      | inr y => exact False.elim h
    | inr x =>
      cases yv with
      | inl y => exact False.elim h
      | inr y => exact walkMap (P:=G xi) (Q:=Together F G) (embedR xi) (fun {_ _} st=>⟨rfl,st⟩) h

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

namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
attribute [local instance] Classical.propDecidable Classical.decEq
variable {I V U E K : Type} [Fintype I]
def onSet (A B : I → Prop) := Finset.univ.filter (Sum.elim A B)
def kin (A : I → Prop) (a b : I×Bool) := a.1=b.1 ∧ (a.2=b.2 ∨ A a.1)

private theorem kinCases (A : I → Prop) (a b : I×Bool) :
    kin A a b ↔ a=b ∨ ∃i,A i ∧ ((a=(i,false) ∧ b=(i,true)) ∨ (a=(i,true) ∧ b=(i,false))) := by
  obtain ⟨i,s⟩:=a; obtain ⟨j,t⟩:=b
  constructor
  · rintro ⟨e,h⟩
    change i=j at e; subst j
    rcases h with h|h
    · exact Or.inl (Prod.ext rfl h)
    · cases s <;> cases t
      · exact Or.inl rfl
      · exact Or.inr ⟨i,h,Or.inl ⟨rfl,rfl⟩⟩
      · exact Or.inr ⟨i,h,Or.inr ⟨rfl,rfl⟩⟩
      · exact Or.inl rfl
  · rintro (h|⟨k,h,(⟨x,y⟩|⟨x,y⟩)⟩)
    · cases h; exact ⟨rfl,Or.inl rfl⟩
    · cases x; cases y; exact ⟨rfl,Or.inr h⟩
    · cases x; cases y; exact ⟨rfl,Or.inr h⟩

theorem kinSlots (w : Equiv.Perm (I×Bool)) (A B : I → Prop) (x y : I×Bool) :
    (kin A x y ∨ kin B (w x) (w y)) ↔ (x=y ∨ ActiveAdj w (onSet A B) x y) := by
  rw [kinCases,kinCases]
  constructor
  · rintro ((eq|⟨i,h,tr⟩)|(eq|⟨i,h,tr⟩))
    · exact Or.inl eq
    · refine Or.inr ⟨⟨.inl i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,?_⟩
      exact tr.imp (fun z=>⟨z.1.symm,z.2.symm⟩) (fun z=>⟨z.2.symm,z.1.symm⟩)
    · exact Or.inl (w.injective eq)
    · refine Or.inr ⟨⟨.inr i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,?_⟩
      exact tr.imp (fun z=>⟨w.symm_apply_eq.mpr z.1.symm,w.symm_apply_eq.mpr z.2.symm⟩)
        (fun z=>⟨w.symm_apply_eq.mpr z.2.symm,w.symm_apply_eq.mpr z.1.symm⟩)
  · rintro (h|⟨⟨i|j,mem⟩,tr⟩)
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr ⟨i,(Finset.mem_filter.mp mem).2,?_⟩)
      exact tr.imp (fun z=>⟨z.1.symm,z.2.symm⟩) (fun z=>⟨z.2.symm,z.1.symm⟩)
    · refine Or.inr (Or.inr ⟨j,(Finset.mem_filter.mp mem).2,?_⟩)
      exact tr.imp (fun z=>⟨(w.symm_apply_eq.mp z.1).symm,(w.symm_apply_eq.mp z.2).symm⟩)
        (fun z=>⟨(w.symm_apply_eq.mp z.2).symm,(w.symm_apply_eq.mp z.1).symm⟩)

theorem normalCover (sl dl : E → V) (sr dr : K → U) (L : V) (R : U)
    (cl : ∀x y,ReflTransGen (Edge sl dl) x y) (cr : ∀x y,ReflTransGen (Edge sr dr) x y)
    (zl : I → E → Bool) (zr : I → K → Bool) (w : Equiv.Perm (I×Bool))
    (A : I → Prop := fun i=>¬∃f,boundary sl dl f=zl i)
    (B : I → Prop := fun i=>¬∃f,boundary sr dr f=zr i)
    (aEq : ∀i, A i ↔ ¬∃f,boundary sl dl f=zl i := by intro; rfl)
    (bEq : ∀i, B i ↔ ¬∃f,boundary sr dr f=zr i := by intro; rfl) :
    let F := fun i=>Link sl dl (zl i)
    let G := fun i=>Link sr dr (zr i)
    let l : I×Bool → Site I V U := fun p=>(.inl L,p)
    let r : I×Bool → Site I V U := fun p=>(.inr R,w p)
    (∀x y,ReflTransGen (Whole (Together F G) l r) x y) ↔
    (∀x y,ReflTransGen (ActiveAdj w (onSet A B)) x y) := by
  intro F G l r
  have symm : Symmetric (Together F G) := by
    rintro ⟨v|u,i,s⟩ ⟨v'|u',j,t⟩ ⟨e,h⟩ <;> change i=j at e <;> subst j
    · exact ⟨rfl,revStep h⟩
    · contradiction
    · contradiction
    · exact ⟨rfl,revStep h⟩
  have hits : ∀x,∃p y,Socket l r p y ∧ ReflTransGen (Together F G) x y := by
    rintro ⟨v|u,i,b⟩
    · obtain ⟨c,h⟩:=rootPort sl dl (zl i) L cl v b
      exact ⟨(i,c),l (i,c),Or.inl rfl,(separatePaths _ _ _ _).mpr ⟨rfl,h⟩⟩
    · obtain ⟨c,h⟩:=rootPort sr dr (zr i) R cr u b
      let p:=w.symm (i,c)
      have e : w p=(i,c) := w.apply_symm_apply _
      refine ⟨p,(.inr R,i,c),Or.inr (congrArg (fun t : I×Bool => ((.inr R : V⊕U),t)) e),?_⟩
      exact (separatePaths _ _ _ _).mpr ⟨rfl,h⟩
  rw [contractBridge (Together F G) l r symm hits]
  have one (x y : I×Bool) : Reduced (Together F G) l r x y ↔ kin A x y ∨ kin B (w x) (w y) := by
    constructor
    · rintro ⟨p,q,(hp|hp),(hq|hq),h⟩ <;> subst p <;> subst q <;> have hh:=(separatePaths _ _ _ _).mp h
      · exact Or.inl ⟨hh.1,((rootMix sl dl (zl x.1) L cl _ _).mp hh.2).imp id (aEq _).mpr⟩
      · exact False.elim hh.2
      · exact False.elim hh.2
      · exact Or.inr ⟨hh.1,((rootMix sr dr (zr (w x).1) R cr _ _).mp hh.2).imp id (bEq _).mpr⟩
    · rintro (h|h)
      · exact ⟨l x,l y,Or.inl rfl,Or.inl rfl,(separatePaths _ _ _ _).mpr
          ⟨h.1,(rootMix _ _ _ _ cl _ _).mpr (h.2.imp id (aEq _).mp)⟩⟩
      · exact ⟨r x,r y,Or.inr rfl,Or.inr rfl,(separatePaths _ _ _ _).mpr
          ⟨h.1,(rootMix _ _ _ _ cr _ _).mpr (h.2.imp id (bEq _).mp)⟩⟩
  constructor
  · intro h x y
    have path := h x y
    induction path with
    | refl => exact .refl
    | tail _ st ih =>
      rcases (kinSlots w A B _ _).mp ((one _ _).mp st) with eq|adj
      · exact eq ▸ ih
      · exact ih.tail adj
  · intro h x y
    exact walkMap (P:=ActiveAdj w (onSet A B)) (Q:=Reduced (Together F G) l r) id (fun {_ _} st=>(one _ _).mpr ((kinSlots w A B _ _).mpr (Or.inr st))) (h x y)

end PEqualNP.Outside.L_lib_2380_aux
