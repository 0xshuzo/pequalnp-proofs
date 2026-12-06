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
    ∀ f : V → Bool, (∀e,f (s e)=f(d e)) → ∀x y,f x=f y := by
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
    have eq : ∀e,f (s e)=f(d e) := by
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
