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
  let to (h : Norm root) : {w : E → Bool // ∃ f : V → Bool, boundary s d f=w} :=
    ⟨boundary s d h.val,h.val,rfl⟩
  have inj : Function.Injective to := by
    intro a b eq
    exact Subtype.ext (determined s d root conn (congrArg Subtype.val eq) (a.property.trans b.property.symm))
  have surj : Function.Surjective to := by
    rintro ⟨w,f,rfl⟩
    obtain ⟨h,eq⟩ := normalized (s:=s) (d:=d) root f
    exact ⟨h,Subtype.ext eq⟩
  let bij := Equiv.ofBijective to ⟨inj,surj⟩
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
