import Mathlib
import PEqualNP.Defs





namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
open scoped Classical
variable {V E : Type} (s d : E → V)

def Edge (u v : V) : Prop :=
  ∃e, (s e=u ∧ d e=v) ∨ (s e=v ∧ d e=u)

def boundary (f : V → Bool) (e : E) := f (s e) != f (d e)

set_option maxHeartbeats 1000000 in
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
set_option maxHeartbeats 1000000 in
theorem normalized (root : V) (f : V → Bool) :
    ∃ h : Norm root, boundary s d h.val=boundary s d f := by
  refine ⟨⟨fun v=>f v != f root, by simp⟩,?_⟩
  funext e
  simp only [boundary]
  cases f (s e) <;> cases f (d e) <;> cases f root <;> decide

set_option maxHeartbeats 1000000 in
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
open scoped Classical
variable {V E I : Type}

set_option maxHeartbeats 1000000 in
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

set_option maxHeartbeats 1000000 in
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
set_option maxHeartbeats 1000000 in
private theorem crossZero (a b : Bool) : bit a + bit b = 0 ↔ a=b := by
  cases a <;> cases b <;> decide

set_option maxHeartbeats 1000000 in
private theorem matchSum [Fintype I] (f : I × Bool → ZMod 2) :
    ∑i : I,(f (i,false)+f (i,true)) = ∑p : I × Bool,f p := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (Finset.univ : Finset Bool)={false,true} by decide]
  simp

set_option maxHeartbeats 1000000 in
private theorem evenSlots [Fintype I] (W : Equiv.Perm (I × Bool)) (f : I × Bool → Bool) :
    ∑e : I ⊕ I,(bit (f (port W e false))+bit (f (port W e true)))=0 := by
  rw [Fintype.sum_sum_type]
  change (∑i : I,(bit (f (i,false))+bit (f (i,true)))) +
    (∑i : I,(bit (f (W.symm (i,false)))+bit (f (W.symm (i,true)))))=0
  rw [matchSum (fun p=>bit (f p)),matchSum (fun p=>bit (f (W.symm p))),
    Equiv.sum_comp W.symm (fun p=>bit (f p)),←two_mul]
  rw [show (2 : ZMod 2)=0 by decide,zero_mul]

set_option maxHeartbeats 1000000 in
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
open scoped Classical
variable {I : Type}

def twist (a : I → Bool) : Equiv.Perm (I × Bool) where
  toFun x := (x.1,x.2 != a x.1)
  invFun x := (x.1,x.2 != a x.1)
  left_inv := by rintro ⟨i,t⟩; cases t <;> cases h:a i <;> simp [h]
  right_inv := by rintro ⟨i,t⟩; cases t <;> cases h:a i <;> simp [h]

set_option maxHeartbeats 1000000 in
theorem twist_apply (a : I → Bool) (x : I × Bool) :
   twist a x=(x.1,x.2 != a x.1) := rfl

set_option maxHeartbeats 1000000 in
theorem twist_unique (a b : I → Bool) (h : twist a=twist b) : a=b := by
  funext i
  have z:=congrArg (fun w : Equiv.Perm (I×Bool)=>(w (i,false)).2) h
  simpa [twist_apply] using z

set_option maxHeartbeats 1000000 in
theorem allTwists (w : Equiv.Perm (I × Bool)) (fix : ∀x,(w x).1=x.1) :
    w=twist (fun i=>(w (i,false)).2) := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · exact fix x
  obtain ⟨i,t⟩:=x
  cases t
  · simp [twist_apply]
  · have d : (w (i,true)).2≠(w (i,false)).2 := by
      intro eq
      have c := w.injective (Prod.ext ((fix (i,true)).trans (fix (i,false)).symm) eq)
      exact Bool.noConfusion (congrArg Prod.snd c)
    change (w (i,true)).2=(true != (w (i,false)).2)
    revert d
    cases (w (i,true)).2 <;> cases (w (i,false)).2 <;> decide

noncomputable def twistsEquiv : (I → Bool) ≃ {w : Equiv.Perm (I×Bool) // ∀x,(w x).1=x.1} where
  toFun a := ⟨twist a,fun _=>rfl⟩
  invFun w i := (w.val (i,false)).2
  left_inv a := by funext i; simp [twist_apply]
  right_inv w := Subtype.ext (allTwists w.val w.property).symm

def observe (w : Equiv.Perm (I×Bool)) (i : I) (t : Bool) := (w (i,t)).1
def Graph (w : Equiv.Perm (I×Bool)) (i j : I) := ∃t, observe w i t=j
def Label (w : Equiv.Perm (I×Bool)) (a b : I → Bool) :=
  ((twist a).trans w).trans (twist b)

set_option maxHeartbeats 1000000 in
theorem obsLabel (w : Equiv.Perm (I×Bool)) (a b : I → Bool) (i : I) (t : Bool) :
    observe (Label w a b) i t=observe w i (t != a i) := rfl

set_option maxHeartbeats 1000000 in
private theorem graphLabel (w : Equiv.Perm (I×Bool)) (a b : I → Bool) :
    Graph (Label w a b)=Graph w := by
  funext i j
  apply propext
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t != a i,h⟩
  · rintro ⟨t,h⟩
    refine ⟨t != a i,?_⟩
    rw [obsLabel]
    have inv : ∀u v : Bool, ((u != v) != v)=u := by decide
    simpa [inv] using h

set_option maxHeartbeats 1000000 in
private theorem obsInj {w : Equiv.Perm (I×Bool)} (simple : ∀i,observe w i false ≠ observe w i true)
    (i : I) : Function.Injective (observe w i) := by
  intro a b eq
  cases a <;> cases b
  · rfl
  · exact (simple i eq).elim
  · exact (simple i eq.symm).elim
  · rfl

set_option maxHeartbeats 1000000 in
theorem uniqueLabels (w : Equiv.Perm (I×Bool)) (simple : ∀i,observe w i false ≠ observe w i true) :
    Function.Injective (fun p : (I → Bool) × (I → Bool)=>Label w p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have eqA : a=c := by
    funext i
    apply obsInj simple i
    have z := congrArg (fun v=>observe v i false) eq
    change observe (Label w a b) i false=observe (Label w c d) i false at z
    simpa [obsLabel] using z
  subst c
  apply Prod.ext
  · rfl
  apply twist_unique
  apply Equiv.ext
  intro x
  obtain ⟨y,hy⟩:=((twist a).trans w).surjective x
  exact hy ▸ Equiv.congr_fun eq y

set_option maxHeartbeats 1000000 in
private theorem allLabels (w v : Equiv.Perm (I×Bool)) (simple : ∀i,observe w i false ≠ observe w i true)
    (same : Graph v=Graph w) : ∃a b : I → Bool, Label w a b=v := by
  classical
  have equiv (i j : I) : Graph v i j ↔ Graph w i j := by rw [same]
  have chooseA (i : I) : ∃ t,observe w i t=observe v i false :=
    (equiv i _).mp ⟨false,rfl⟩
  choose a ha using chooseA
  have aligned (i : I) (t : Bool) : observe w i (t != a i)=observe v i t := by
    cases t
    · simpa using ha i
    · have old : observe w i (!a i)≠observe v i false := by
        rw [←ha]
        intro h
        have eq := obsInj simple i h
        revert eq
        cases a i <;> decide
      obtain ⟨b,h⟩ := (equiv i (observe w i (!a i))).mpr ⟨!a i,rfl⟩
      cases b
      · exact (old h.symm).elim
      · simpa using h.symm
  let u := (twist a).trans w
  let post := u.symm.trans v
  have fixes (x : I×Bool) : (post x).1=x.1 := by
    obtain ⟨⟨i,b⟩,rfl⟩:=u.surjective x
    change (v (u.symm (u (i,b)))).1=(u (i,b)).1
    rw [u.symm_apply_apply]
    exact (aligned i b).symm
  let b (i : I) := (post (i,false)).2
  have postEq : post=twist b := allTwists post fixes
  refine ⟨a,b,?_⟩
  apply Equiv.ext
  intro x
  change twist b (u x) = v x
  rw [←postEq]
  simp [post]

set_option maxHeartbeats 1000000 in
theorem bridgeCount [Fintype I] (w : Equiv.Perm (I×Bool)) (simple : ∀i,observe w i false ≠ observe w i true) :
    Fintype.card {v : Equiv.Perm (I×Bool) // Graph v=Graph w} = 2^(2*Fintype.card I) := by
  classical
  let F (p : (I → Bool) × (I → Bool)) : {v : Equiv.Perm (I×Bool) // Graph v=Graph w} :=
    ⟨Label w p.1 p.2,graphLabel w p.1 p.2⟩
  have inj : Function.Injective F := fun _ _ e=>uniqueLabels w simple (congrArg Subtype.val e)
  have onto : Function.Surjective F := by
    rintro ⟨v,same⟩
    obtain ⟨a,b,h⟩:=allLabels w v simple same
    exact ⟨(a,b),Subtype.ext h⟩
  rw [← Fintype.card_congr (Equiv.ofBijective F ⟨inj,onto⟩)]
  simp [Fintype.card_prod,Fintype.card_fun,two_mul,pow_add]

end PEqualNP.Outside.L_lib_2380_aux

namespace PEqualNP.Outside.L_lib_2380_aux
open scoped Classical
variable {I : Type} [Fintype I]

set_option maxHeartbeats 1000000 in
theorem twoPerms (w : Equiv.Perm (I×Bool)) :
    ∃ A B : Equiv.Perm I, ∀i j, Graph w i j ↔ A i=j ∨ B i=j := by
  classical
  let adj (i : I) := Finset.univ.image (observe w i)
  have hall (T : Finset I) : T.card ≤ (T.biUnion adj).card := by
    have sub : (T ×ˢ (Finset.univ : Finset Bool)).map w.toEmbedding ⊆
          (T.biUnion adj) ×ˢ Finset.univ := by
      intro x hx
      obtain ⟨⟨i,b⟩,h,rfl⟩:=Finset.mem_map.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨i,(Finset.mem_product.mp h).1,
        Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩,Finset.mem_univ _⟩
    have le := Finset.card_le_card sub
    simp only [Finset.card_map,Finset.card_product,Finset.card_univ,Fintype.card_bool] at le
    omega
  obtain ⟨f,inj,hit⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
  let A : Equiv.Perm I := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have get (i : I) : ∃ b,observe w i b=A i := by
    obtain ⟨b,_,ok⟩:=Finset.mem_image.mp (hit i)
    exact ⟨b,ok⟩
  choose a ha using get
  let b (j : I) := (w (A.symm j,a (A.symm j))).2
  let v := Label w a b
  have fst0 (i : I) : v (i,false)=(A i,false) := by
    have step : w (i,a i)=(A i,b (A i)) := Prod.ext (ha i) (by simp [b])
    change twist b (w (i,(false != a i)))=(A i,false)
    simpa [twist_apply,step]
  have snd1 (i : I) : (v (i,true)).2=true := by
    by_contra! h
    have zero : (v (i,true)).2=false := by cases z:(v (i,true)).2 <;> simp_all
    let j := A.symm (v (i,true)).1
    have eq : v (i,true)=v (j,false) := by rw [fst0]; exact Prod.ext (by simp [j]) zero
    exact Bool.noConfusion (congrArg Prod.snd (v.injective eq))
  let f' (i : I) := (v (i,true)).1
  have otherInj : Function.Injective f' := by
    intro i j he
    exact congrArg Prod.fst (v.injective (Prod.ext he ((snd1 i).trans (snd1 j).symm)))
  let B : Equiv.Perm I := Equiv.ofBijective f' ⟨otherInj,Finite.injective_iff_surjective.mp otherInj⟩
  have fst1 (i : I) : v (i,true)=(B i,true) := Prod.ext rfl (snd1 i)
  refine ⟨A,B,?_⟩
  intro i j
  have hgraph : Graph v=Graph w := graphLabel w a b
  rw [←hgraph]
  constructor
  · rintro ⟨t,h⟩; cases t
    · exact Or.inl (by simpa [observe,fst0] using h)
    · exact Or.inr (by simpa [observe,fst1] using h)
  · rintro (h|h)
    · exact ⟨false,by simpa [observe,fst0] using h⟩
    · exact ⟨true,by simpa [observe,fst1] using h⟩

end PEqualNP.Outside.L_lib_2380_aux


namespace PEqualNP.Outside.L_lib_2380_aux
open scoped Classical
def transColors {I : Type} (P : Equiv.Perm I) := ∀ f : I → Bool, (∀i,f (P i)=f i) → ∀i j,f i=f j
def next {q : Nat} (i : Fin q) : Fin q := ⟨(i.val+1)%q,Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

private def orbitEl {I : Type} (P : Equiv.Perm I) (x : I) : Nat → I
  | 0 => x
  | j+1 => P (orbitEl P x j)

set_option maxHeartbeats 1000000 in
theorem orderParam {q : Nat} (hq : 0 < q) (P : Equiv.Perm (Fin q)) (hc : transColors P) :
    ∃ L : Equiv.Perm (Fin q), ∀t, L (next t)=P (L t) := by
  classical
  let root : Fin q := ⟨0,hq⟩
  let o := orbitEl P root
  let T (k : Nat) := (Finset.range k).image o
  have noReplay (k) (hk : k<q) : o k ∉ T k := by
    intro rpt
    have forward (v) (hv : v∈T k) : P v∈T k := by
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hv
      have lt := Finset.mem_range.mp hj
      change o (j+1)∈T k
      by_cases e:j+1=k
      · rwa [e]
      · exact Finset.mem_image.mpr ⟨j+1,Finset.mem_range.mpr (by omega),rfl⟩
    have onto : (T k).map P.toEmbedding=T k :=
      Finset.eq_of_subset_of_card_le (by
        intro v hv
        obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp hv
        exact forward _ hu) (by simp)
    let f (v : Fin q) := decide (v∈T k)
    have inv (v) : f (P v)=f v := by
      apply Bool.eq_iff_iff.mpr
      simp only [f,decide_eq_true_eq]
      constructor
      · intro h
        rw [←onto] at h
        obtain ⟨u,hu,eq⟩:=Finset.mem_map.mp h
        exact P.injective eq ▸ hu
      · exact forward v
    have univ : T k=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      have atK : f (o k)=true := by simpa only [f,decide_eq_true_eq] using rpt
      have atV := (hc f inv (o k) v).symm.trans atK
      simpa only [f,decide_eq_true_eq] using atV
    have le : (T k).card≤k := by simpa only [T,Finset.card_range] using (Finset.card_image_le (f:=o) (s:=Finset.range k))
    rw [univ,Finset.card_univ,Fintype.card_fin] at le
    omega
  have distinct {i j : Nat} (lt:i<j) (b:j<q) : o i ≠ o j := by
    intro eq
    apply noReplay _ b
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr lt,eq⟩
  let f (i : Fin q) := o i.val
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (distinct h j.isLt eq).elim
    · exact h
    · exact (distinct h i.isLt eq.symm).elim
  let L : Equiv.Perm (Fin q) := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have close : o q=o 0 := by
    obtain ⟨k,hk⟩:=L.surjective (o q)
    change o k.val=o q at hk
    by_cases e:k.val=0
    · simpa [e] using hk.symm
    · have last : q=(q-1)+1 := by omega
      have pred : k.val=(k.val-1)+1 := by omega
      have eq : P (o (k.val-1))=P (o (q-1)) := by
        change o ((k.val-1)+1)=o ((q-1)+1)
        simpa only [←pred,←last] using hk
      exact (distinct (i:=k.val-1) (j:=q-1) (by have:=k.isLt;omega) (by omega) (P.injective eq)).elim
  refine ⟨L,?_⟩
  intro t
  change o ((t.val+1)%q)=o (t.val+1)
  by_cases e:t.val+1<q
  · rw [Nat.mod_eq_of_lt e]
  · have eq : t.val+1=q := by have:=t.isLt;omega
    rw [eq,Nat.mod_self,close]

set_option maxHeartbeats 1000000 in
theorem nextColors {q : Nat} (hq : 0 < q) : transColors (finRotate q) := by
  let zero : Fin q := ⟨0,hq⟩
  intro f inv
  have all (n : Nat) (hn:n<q) : f ⟨n,hn⟩=f zero := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let t : Fin q:=⟨n,by omega⟩
      haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
      have st : finRotate q t=⟨n+1,hn⟩ := by
        apply Fin.ext
        rw [finRotate_apply]
        simp [Fin.val_add,Fin.val_one',t,Nat.add_mod_mod,Nat.mod_eq_of_lt hn]
      rw [←st,inv]
      exact ih (by omega)
  exact fun i j=>(all i.val i.isLt).trans (all j.val j.isLt).symm

end PEqualNP.Outside.L_lib_2380_aux

namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
open scoped Classical
variable {I : Type} [Fintype I]

def LabelConnected (w : Equiv.Perm (I×Bool)) :=
    ∀ L R : I → Bool, (∀ i j,Graph w i j → L i=R j) → ∀i j,L i=L j

set_option maxHeartbeats 1000000 in
theorem fullSlots (w : Equiv.Perm (I×Bool)) :
    (∀x y, ReflTransGen (ActiveAdj w Finset.univ) x y) ↔ LabelConnected w := by
  classical
  unfold ActiveAdj
  rw [cutConnectivity]
  constructor
  · intro conn L R agree i j
    let f (p : I×Bool) := L p.1
    have ok (e : ↥(Finset.univ : Finset (I ⊕ I))) :
        f (port w e.val false)= f (port w e.val true) := by
      rcases e with ⟨i|j,_⟩
      · rfl
      · have col (b : Bool) : Graph w (w.symm (j,b)).1 j := by
          refine ⟨(w.symm (j,b)).2,?_⟩
          change (w ((w.symm (j,b)).1,(w.symm (j,b)).2)).1=j
          simp
        exact (agree _ _ (col false)).trans (agree _ _ (col true)).symm
    exact conn f ok (i,false) (j,false)
  · intro hc f ok x y
    let L (i : I) := f (i,false)
    let R (j : I) := f (w.symm (j,false))
    have left (p : I×Bool) : f p=L p.1 := by
      obtain ⟨i,b⟩:=p
      cases b
      · rfl
      · exact (ok ⟨Sum.inl i,Finset.mem_univ _⟩).symm
    have right (p : I×Bool) : f p=R (w p).1 := by
      obtain ⟨⟨j,b⟩,rfl⟩:=w.symm.surjective p
      rw [w.apply_symm_apply]; cases b
      · rfl
      · exact (ok ⟨Sum.inr j,Finset.mem_univ _⟩).symm
    have agree (i j) (h : Graph w i j) : L i=R j := by
      obtain ⟨b,h⟩:=h
      exact (left (i,b)).symm.trans (h ▸ right (i,b))
    exact (left x).trans ((hc L R agree x.1 y.1).trans (left y).symm)

def TransitiveColors (P : Equiv.Perm I) :=
    ∀ f : I → Bool, (∀i,f (P i)=f i) → ∀i j,f i=f j

set_option maxHeartbeats 1000000 in
theorem orbitCriteria (w : Equiv.Perm (I×Bool)) (A B : Equiv.Perm I)
    (cover : ∀i j,Graph w i j ↔ A i=j ∨ B i=j) :
    LabelConnected w ↔ TransitiveColors (A.trans B.symm) := by
  constructor
  · intro conn L inv
    apply conn L (fun j=>L (A.symm j))
    intro i j h
    rcases (cover _ _).mp h with rfl|rfl
    · simp
    · have z := inv (A.symm (B i))
      simpa using z
  · intro trans L R rel
    apply trans L
    intro i
    have a := rel i (A i) ((cover _ _).mpr (Or.inl rfl))
    have b := rel (B.symm (A i)) (A i) ((cover _ _).mpr (Or.inr (B.apply_symm_apply _)))
    exact b.trans a.symm

end PEqualNP.Outside.L_lib_2380_aux

namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
open scoped Classical
variable {q : Nat}
def Probe (L R : Equiv.Perm (Fin q)) (i j : Fin q) := ∃t,R t=j ∧ (L t=i ∨ L (next t)=i)
noncomputable def key (w : Equiv.Perm (Fin q×Bool)) := Finset.univ.filter (fun p : Fin q × Fin q => Graph w p.1 p.2)
def PermCycle (C : Finset (Fin q×Fin q)) :=
  ∃ L R : Equiv.Perm (Fin q), ∀i j,(i,j)∈C ↔ Probe L R i j

set_option maxHeartbeats 1000000 in
private theorem keyMem (w : Equiv.Perm (Fin q×Bool)) (i j : Fin q) : (i,j)∈key w ↔ Graph w i j := by simp [key]
set_option maxHeartbeats 1000000 in
private theorem nextRot (t : Fin q) : next t=finRotate q t := by
  haveI : NeZero q := ⟨by rintro rfl; exact Fin.elim0 t⟩
  apply Fin.ext
  rw [finRotate_apply]
  simp [next,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
set_option maxHeartbeats 1000000 in
private theorem nextNe (hq:2≤q) (t : Fin q) : next t≠t := by
  intro h
  have v:=congrArg Fin.val h
  change (t.val+1)%q=t.val at v
  by_cases e:t.val+1<q
  · rw [Nat.mod_eq_of_lt e] at v; omega
  · have eq : t.val+1=q := by have:=t.isLt;omega
    rw [eq,Nat.mod_self] at v
    omega

set_option maxHeartbeats 1000000 in
theorem keyCycle (hq : 2≤q) (w : Equiv.Perm (Fin q×Bool)) :
    LabelConnected w ↔ PermCycle (key w) := by
  constructor
  · intro conn
    obtain ⟨A,B,cov⟩:=twoPerms w
    have tr : transColors (A.trans B.symm) := (orbitCriteria w A B cov).mp conn
    obtain ⟨L,hL⟩:=orderParam (by omega) (A.trans B.symm) tr
    let R:=L.trans A
    refine ⟨L,R,?_⟩
    intro i j
    rw [keyMem,cov]
    constructor
    · rintro (h|h)
      · exact ⟨L.symm i,by simpa [R] using h,Or.inl (L.apply_symm_apply _)⟩
      · let t:=R.symm j
        have rt : R t=j := R.apply_symm_apply _
        refine ⟨t,rt,Or.inr ?_⟩
        rw [hL]
        change B.symm (R t)=i
        rw [rt,←h,B.symm_apply_apply]
    · rintro ⟨t,rt,li|li⟩
      · exact Or.inl (li ▸ rt)
      · right
        rw [←li,hL]
        simpa [R] using rt
  · rintro ⟨L,R,cy⟩ F H ok
    have same (t : Fin q) : F (L (next t))=F (L t) := by
      have h (i) (mem : Probe L R i (R t)) : F i=H (R t) :=
        ok i _ ((keyMem _ _ _).mp ((cy _ _).mpr mem))
      exact (h _ ⟨t,rfl,Or.inr rfl⟩).trans (h _ ⟨t,rfl,Or.inl rfl⟩).symm
    have all := nextColors (q:=q) (by omega) (fun t=>F (L t)) (fun i=>by simpa [nextRot] using same i)
    exact fun i j=>by simpa using all (L.symm i) (L.symm j)

def diagonal {I : Type} (A B : Equiv.Perm I) : Equiv.Perm (I×Bool) where
  toFun x := (if x.2 then B x.1 else A x.1,x.2)
  invFun x := (if x.2 then B.symm x.1 else A.symm x.1,x.2)
  left_inv := by rintro ⟨i,b⟩; cases b <;> simp
  right_inv := by rintro ⟨i,b⟩; cases b <;> simp

set_option maxHeartbeats 1000000 in
theorem cycleRepresentative (hq:2≤q) {C : Finset (Fin q×Fin q)} (hc : PermCycle C) :
    ∃w : Equiv.Perm (Fin q×Bool), key w=C ∧ ∀i,observe w i false ≠ observe w i true := by
  obtain ⟨L,R,cy⟩:=hc
  let A:=L.symm.trans R
  let B:=(L.symm.trans (finRotate q).symm).trans R
  let w:=diagonal A B
  have form (i j) : Graph w i j ↔ A i=j ∨ B i=j := by
    constructor
    · rintro ⟨t,h⟩
      cases t
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  refine ⟨w,?_,?_⟩
  · ext ⟨i,j⟩
    rw [keyMem,cy,form]
    constructor
    · rintro (h|h)
      · exact ⟨L.symm i,h,Or.inl (L.apply_symm_apply _)⟩
      · refine ⟨(finRotate q).symm (L.symm i),h,Or.inr ?_⟩
        rw [nextRot,Equiv.apply_symm_apply,L.apply_symm_apply]
    · rintro ⟨t,h,eq|eq⟩
      · left; simpa [A,←eq] using h
      · right
        change R ((finRotate q).symm (L.symm i))=j
        rw [←eq,L.symm_apply_apply,nextRot,Equiv.symm_apply_apply]
        exact h
  · intro i h
    change A i=B i at h
    have eq := R.injective h
    change L.symm i=(finRotate q).symm (L.symm i) at eq
    have s := congrArg (finRotate q) eq
    apply nextNe hq (L.symm i)
    rw [nextRot]
    exact s.trans ((finRotate q).apply_symm_apply _)

set_option maxHeartbeats 1000000 in
private theorem asNat {A : Type} {F : Fintype A} {n : Nat} (h : @Fintype.card A F=n) :
    Nat.card A=n := (@Nat.card_eq_fintype_card A F).trans h
set_option maxHeartbeats 1000000 in
private theorem fromNat {A : Type} {F : Fintype A} {n : Nat} (h : Nat.card A=n) :
    @Fintype.card A F=n := (@Nat.card_eq_fintype_card A F).symm.trans h

set_option maxHeartbeats 1000000 in
private theorem equalMass {A B : Type} [Fintype A] [Fintype B] (P : A → Prop) (K : A → B)
    (T : Finset B) (N : Nat) (img : ∀a,P a ↔ K a∈T)
    (fiber : ∀b∈T,Nat.card {a : A // K a=b}=N) :
    (Finset.univ.filter P).card=T.card*N := by
  classical
  let S := Finset.univ.filter P
  have valid : ∀a∈S,K a∈T := fun a ha=>(img a).mp (Finset.mem_filter.mp ha).2
  have calcF (b : B) (hb : b∈T) : (S.filter (fun a=>K a=b)).card=N := by
    have eq : S.filter (fun a=>K a=b)=Finset.univ.filter (fun a=>K a=b) := by
      ext a
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨And.right,fun h=>⟨(img a).mpr (h.symm ▸ hb),h⟩⟩
    rw [eq]
    have h : Fintype.card {a : A // K a=b}=N := fromNat (fiber b hb)
    simpa only [Fintype.card_subtype] using h
  calc
    S.card = ∑b∈T,(S.filter fun a=>K a=b).card := Finset.card_eq_sum_card_fiberwise valid
    _ = ∑_b∈T,N := Finset.sum_congr rfl calcF
    _ = T.card*N := by simp

set_option maxHeartbeats 1000000 in
theorem countedCycles (hq:2≤q) (R : Fin q → Fin q → Prop) :
    let good := fun w : Equiv.Perm (Fin q×Bool) => LabelConnected w ∧ (∀x,R x.1 (w x).1)
    let cycles := Finset.univ.filter (fun C : Finset (Fin q × Fin q) => (∀p∈C,R p.1 p.2) ∧ PermCycle C)
    (Finset.univ.filter good).card=cycles.card*2^(2*q) := by
  classical
  intro good cycles
  have image (w) : good w ↔ key w∈cycles := by
    simp only [cycles,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨c,h⟩
      refine ⟨?_,(keyCycle hq w).mp c⟩
      rintro ⟨i,j⟩ mem
      obtain ⟨b,hb⟩:=(keyMem _ _ _).mp mem
      exact hb ▸ h (i,b)
    · rintro ⟨h,cy⟩
      refine ⟨(keyCycle hq w).mpr cy,?_⟩
      rintro ⟨i,b⟩
      exact h _ ((keyMem _ _ _).mpr ⟨b,rfl⟩)
  have fiber (C) (hC : C∈cycles) : Nat.card {w : Equiv.Perm (Fin q×Bool) // key w=C}=2^(2*q) := by
    obtain ⟨w,e,simple⟩:=cycleRepresentative hq (Finset.mem_filter.mp hC).2.2
    subst C
    have eq (v) : key v=key w ↔ Graph v=Graph w := by
      constructor
      · intro h; funext i j; apply propext
        rw [←keyMem,←keyMem,h]
      · intro h; ext ⟨i,j⟩; rw [keyMem,keyMem,h]
    calc
      Nat.card {v : Equiv.Perm (Fin q×Bool) // key v=key w} =
          Nat.card {v : Equiv.Perm (Fin q×Bool) // Graph v=Graph w} :=
            Nat.card_congr (Equiv.subtypeEquivRight eq)
      _ = 2^(2*q) := by simpa only [Fintype.card_fin] using asNat (bridgeCount w simple)
  have eq := equalMass good key cycles _ image fiber
  refine Eq.trans ?_ eq
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter]

end PEqualNP.Outside.L_lib_2380_aux

namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
open scoped Classical
variable {V E : Type} {s d : E → V}

def Link (s d : E → V) (z : E → Bool) (x y : V × Bool) : Prop :=
  ∃ e, ((s e=x.1 ∧ d e=y.1) ∨ (s e=y.1 ∧ d e=x.1)) ∧ (x.2 != y.2)=z e

set_option maxHeartbeats 1000000 in
private theorem xorFlip (a b : Bool) : ((!a) != (!b))=(a != b) := by cases a <;> cases b <;> decide
set_option maxHeartbeats 1000000 in
private theorem xorComm (a b : Bool) : (a != b)=(b != a) := by cases a <;> cases b <;> decide
set_option maxHeartbeats 1000000 in
private theorem xorUnique (a b t : Bool) : (a != b)=t → b=(a != t) := by cases a <;> cases b <;> cases t <;> decide
set_option maxHeartbeats 1000000 in
private theorem xorRight (a t : Bool) : (a != (a != t))=t := by cases a <;> cases t <;> decide

variable {z : E → Bool}
set_option maxHeartbeats 1000000 in
private theorem revStep {x y : V × Bool} (h : Link s d z x y) : Link s d z y x := by
  obtain ⟨e,h,b⟩:=h
  exact ⟨e,h.symm, (xorComm _ _).trans b⟩

set_option maxHeartbeats 1000000 in
private theorem revPath {x y : V × Bool} (h : ReflTransGen (Link s d z) x y) :
    ReflTransGen (Link s d z) y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact (ReflTransGen.single (revStep step)).trans ih

private def swapSheet (x : V × Bool) : V × Bool := (x.1,!x.2)
set_option maxHeartbeats 1000000 in
private theorem flipPath {x y : V × Bool} (h : ReflTransGen (Link s d z) x y) :
    ReflTransGen (Link s d z) (swapSheet x) (swapSheet y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,h,b⟩:=step
    exact ih.tail ⟨e,h,(xorFlip _ _).trans b⟩

set_option maxHeartbeats 1000000 in
private theorem existsSheet (root : V) (conn : ∀x y, ReflTransGen (Edge s d) x y) (v : V) :
    ∃b, ReflTransGen (Link s d z) (root,false) (v,b) := by
  have path:=conn root v
  induction path with
  | refl => exact ⟨false,.refl⟩
  | tail _ step ih =>
    obtain ⟨b,h⟩:=ih
    obtain ⟨e,eok⟩:=step
    exact ⟨b != z e,h.tail ⟨e,eok,xorRight _ _⟩⟩

set_option maxHeartbeats 1000000 in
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

set_option maxHeartbeats 1000000 in
private theorem walkMap {A B : Type} {P : A → A → Prop} {Q : B → B → Prop}
    (f : A → B) (h : ∀ {a b},P a b → Q (f a) (f b)) {x y} (p : ReflTransGen P x y) :
    ReflTransGen Q (f x) (f y) := by
  induction p with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (h s)

set_option maxHeartbeats 1000000 in
private theorem reverseWalk {P : X → X → Prop} (s : Symmetric P) {x y : X}
    (p : ReflTransGen P x y) : ReflTransGen P y x := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact (ReflTransGen.single (s e)).trans ih

set_option maxHeartbeats 1000000 in
private theorem common {a : J} {x y : X} (h : Socket l r a x) (k : Socket l r a y) :
    ReflTransGen (Whole I l r) x y := by
  rcases h with h|h <;> rcases k with k|k <;> subst x <;> subst y
  · exact .refl
  · exact .single (Or.inr ⟨a,Or.inl ⟨rfl,rfl⟩⟩)
  · exact .single (Or.inr ⟨a,Or.inr ⟨rfl,rfl⟩⟩)
  · exact .refl

set_option maxHeartbeats 1000000 in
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
open scoped Classical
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

set_option maxHeartbeats 1000000 in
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

set_option maxHeartbeats 1000000 in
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

set_option maxHeartbeats 1000000 in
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
open scoped Classical
variable {I V U E K : Type} [Fintype I]
noncomputable def onSet (A B : I → Prop) := Finset.univ.filter (Sum.elim A B)
def kin (A : I → Prop) (a b : I×Bool) := a.1=b.1 ∧ (a.2=b.2 ∨ A a.1)

set_option maxHeartbeats 1000000 in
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

set_option maxHeartbeats 1000000 in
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

set_option maxHeartbeats 1000000 in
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


namespace PEqualNP.Outside.L_lib_2380_aux
open scoped Classical
universe u v
variable {I : Type u} {A : Type v} (P : A → Prop)
abbrev Clean (I : Type u) {A : Type v} (P : A → Prop) := I → {a : A // ¬ P a}
abbrev Point (I : Type u) {A : Type v} (P : A → Prop) :=
  Σ i : I, {a : A // P a} × Clean {j : I // j ≠ i} P

def cleanWord (f : Clean I P) (i : I) : A := (f i).val
noncomputable def pointWord (t : Point I P) (j : I) : A :=
  if h:j=t.1 then t.2.1.val else (t.2.2 ⟨j,h⟩).val

set_option maxHeartbeats 1000000 in
theorem pointFlag (t : Point I P) (i : I) : P (pointWord P t i) ↔ i=t.1 := by
  by_cases h:i=t.1
  · simp [pointWord,h,t.2.1.property]
  · simp [pointWord,h,(t.2.2 ⟨i,h⟩).property]

set_option maxHeartbeats 1000000 in
theorem point_inj : Function.Injective (pointWord (I:=I) P) := by
  rintro ⟨i,⟨a,f⟩⟩ ⟨j,⟨b,g⟩⟩ eq
  have atI := (pointFlag P (⟨i,a,f⟩ : Point I P) i).mpr rfl
  rw [eq] at atI
  have same := (pointFlag P (⟨j,b,g⟩ : Point I P) i).mp atI
  change i=j at same
  subst j
  have heads : a=b := Subtype.ext (by simpa [pointWord] using congrFun eq i)
  have tails : f=g := by
    funext q
    apply Subtype.ext
    simpa [pointWord,q.property] using congrFun eq q.val
  subst b; subst g; rfl

abbrev UniqueWord (I : Type u) {A : Type v} (P : A → Prop) := {f : I → A // ∃! i, P (f i)}

noncomputable def pointEquiv : Point I P ≃ UniqueWord I P := by
  classical
  let F (t : Point I P) : UniqueWord I P :=
    ⟨pointWord P t,t.1,(pointFlag P t t.1).mpr rfl,fun j h=>(pointFlag P t j).mp h⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y h; exact point_inj P (congrArg Subtype.val h)
  · rintro ⟨f,i,hi,hu⟩
    let t : Point I P := ⟨i,⟨f i,hi⟩,fun j=>⟨f j,fun h=>j.property (hu j h)⟩⟩
    refine ⟨t,Subtype.ext ?_⟩
    funext j
    by_cases h:j=i
    · subst j; simp [F,t,pointWord]
    · simp [F,t,pointWord,h]

set_option maxHeartbeats 1000000 in
theorem oneCount [Fintype I] [Fintype A] :
    Fintype.card (UniqueWord I P) = Fintype.card I * Fintype.card {a : A // P a} *
      Fintype.card {a : A // ¬ P a} ^ (Fintype.card I - 1) := by
  classical
  rw [←Fintype.card_congr (pointEquiv (I:=I) P)]
  simp only [Point,Fintype.card_sigma,Fintype.card_prod,Clean,Fintype.card_fun]
  have sub (i : I) : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    simpa only [Fintype.card_unique] using Fintype.card_subtype_compl (fun j : I => j=i)
  simp [sub,Nat.mul_assoc]

end PEqualNP.Outside.L_lib_2380_aux


namespace PEqualNP.Outside.L_lib_2380_aux
open scoped Classical
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

private noncomputable def zeroes (P : A → Prop) := Finset.univ.filter (fun f : I → A=>∀i,¬P (f i))
private noncomputable def ones (P : A → Prop) := Finset.univ.filter (fun f : I → A=>∃!i,P (f i))

set_option maxHeartbeats 1000000 in
private theorem zeroPrice (P : A → Prop) : (zeroes (I:=I) P).card=Fintype.card {a : A // ¬P a} ^ Fintype.card I := by
  classical
  let e : ↥(zeroes (I:=I) P) ≃ (I → {a : A // ¬P a}) :=
    { toFun := fun f i=>⟨f.val i,(Finset.mem_filter.mp f.property).2 i⟩
      invFun := fun g=>⟨fun i=>(g i).val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>(g i).property⟩⟩
      left_inv := by intro f; rfl
      right_inv := by intro g; rfl }
  simpa [Fintype.card_fun] using Fintype.card_congr e

set_option maxHeartbeats 1000000 in
private theorem onePrice (P : A → Prop) : (ones (I:=I) P).card=Fintype.card I * Fintype.card {a : A // P a} *
      Fintype.card {a : A // ¬P a} ^ (Fintype.card I-1) := by
  simpa [ones,UniqueWord,Fintype.card_subtype] using oneCount (I:=I) P

def atMostPair (P : A → Prop) (Q : B → Prop) (w : (I → A) × (I → B)) :=
  (Finset.univ.filter (fun e : I⊕I=>Sum.elim (fun i=>P (w.1 i)) (fun j=>Q (w.2 j)) e)).card≤1

set_option maxHeartbeats 1000000 in
theorem profilePrice (P : A → Prop) (Q : B → Prop) :
   let q := Fintype.card I
   let bl := Fintype.card {a : A // P a}
   let br := Fintype.card {a : B // Q a}
   let gl := Fintype.card {a : A // ¬P a}
   let gr := Fintype.card {a : B // ¬Q a}
   (Finset.univ.filter (atMostPair (I:=I) P Q)).card =
      gl^q*gr^q + q*bl*gl^(q-1)*gr^q + q*br*gl^q*gr^(q-1) := by
  classical
  intro q bl br gl gr
  let l0:=zeroes (I:=I) P
  let l1:=ones (I:=I) P
  let r0:=zeroes (I:=I) Q
  let r1:=ones (I:=I) Q
  have disjL : Disjoint l0 l1 := by
    apply Finset.disjoint_left.mpr
    intro f hf h
    obtain ⟨i,hi,_⟩:=(Finset.mem_filter.mp h).2
    exact (Finset.mem_filter.mp hf).2 i hi
  have disjR : Disjoint r0 r1 := by
    apply Finset.disjoint_left.mpr
    intro f hf h
    obtain ⟨i,hi,_⟩:=(Finset.mem_filter.mp h).2
    exact (Finset.mem_filter.mp hf).2 i hi
  have price : Finset.univ.filter (atMostPair (I:=I) P Q)=
      ((l0 ×ˢ r0) ∪ (l1 ×ˢ r0)) ∪ (l0 ×ˢ r1) := by
    ext ⟨f,g⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_product]
    let test : I⊕I → Prop := Sum.elim (fun i=>P (f i)) (fun j=>Q (g j))
    have c : atMostPair P Q (f,g) ↔ ∀j k,test j→test k→j=k := by
      simp only [atMostPair,Finset.card_le_one,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h j k hj hk; exact h j hj k hk
      · intro h j hj k hk; exact h j k hj hk
    rw [c]
    simp only [l0,r0,l1,r1,zeroes,ones,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      by_cases pl : ∃i,P (f i)
      · obtain ⟨i,hi⟩:=pl
        exact Or.inl (Or.inr ⟨⟨i,hi,fun j hj=>Sum.inl.inj (h (.inl j) (.inl i) hj hi)⟩,
          fun j hj=> by have z := h (.inl i) (.inr j) hi hj; cases z⟩)
      · have l : ∀i,¬P (f i) := fun i hi=>pl ⟨i,hi⟩
        by_cases pr : ∃j,Q (g j)
        · obtain ⟨j,hj⟩:=pr
          exact Or.inr ⟨l,j,hj,fun i hi=>Sum.inr.inj (h (.inr i) (.inr j) hi hj)⟩
        · exact Or.inl (Or.inl ⟨l,fun j hj=>pr ⟨j,hj⟩⟩)
    · rintro ((⟨l,r⟩|⟨⟨i,hi,hu⟩,r⟩)|⟨l,⟨j,hj,hu⟩⟩) (a|a) (b|b) ha hb <;>
        first | exact (l _ ha).elim | exact (l _ hb).elim | exact (r _ ha).elim | exact (r _ hb).elim |
              exact congrArg Sum.inl ((hu _ ha).trans (hu _ hb).symm) |
              exact congrArg Sum.inr ((hu _ ha).trans (hu _ hb).symm)
  have d1 : Disjoint (l0 ×ˢ r0) (l1 ×ˢ r0) := by
    apply Finset.disjoint_left.mpr
    exact fun _ a b=>Finset.disjoint_left.mp disjL (Finset.mem_product.mp a).1 (Finset.mem_product.mp b).1
  have d2 : Disjoint ((l0 ×ˢ r0) ∪ (l1 ×ˢ r0)) (l0 ×ˢ r1) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with h|h <;> exact Finset.disjoint_left.mp disjR (Finset.mem_product.mp h).2 (Finset.mem_product.mp hy).2
  rw [price,Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d1]
  simp only [Finset.card_product,l0,l1,r0,r1,zeroPrice,onePrice,q,bl,br,gl,gr]
  ring

end PEqualNP.Outside.L_lib_2380_aux

namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
open scoped Classical
variable {V U I E K : Type}
def bitEquiv : Fin 2 ≃ Bool where
  toFun b := decide (b=1)
  invFun b := if b then 1 else 0
  left_inv := by intro b; fin_cases b <;> decide
  right_inv := by intro b; cases b <;> decide

def sheetEquiv (I : Type) := Equiv.prodCongr (Equiv.refl I) bitEquiv
def denorm (w : Equiv.Perm (I×Bool)) : Equiv.Perm (I×Fin 2) :=
  ((sheetEquiv I).trans w).trans (sheetEquiv I).symm
def normMove (w : Equiv.Perm (I×Fin 2)) : Equiv.Perm (I×Bool) :=
  ((sheetEquiv I).symm.trans w).trans (sheetEquiv I)
set_option maxHeartbeats 1000000 in
theorem normDenorm (w : Equiv.Perm (I×Bool)) : normMove (denorm w)=w := by
  apply Equiv.ext;intro x;simp [normMove,denorm]
set_option maxHeartbeats 1000000 in
theorem denormNorm (w : Equiv.Perm (I×Fin 2)) : denorm (normMove w)=w := by
  apply Equiv.ext;intro x;simp [normMove,denorm]
set_option maxHeartbeats 1000000 in
theorem denorm_inj : Function.Injective (denorm (I:=I)) := by
  intro a b eq;simpa only [normDenorm] using congrArg normMove eq

abbrev Packed (I E K : Type) := ((I → E → Bool) × (I → K → Bool)) × Equiv.Perm (I×Bool)
abbrev Actual (I E K : Type) := (E → Equiv.Perm (I×Fin 2)) × (K → Equiv.Perm (I×Fin 2)) × Equiv.Perm (I×Fin 2)
def rawWord (p : Packed I E K) : Actual I E K :=
  (fun e=>denorm (twist (fun i=>p.1.1 i e)),fun e=>denorm (twist (fun i=>p.1.2 i e)),denorm p.2)
def proper (a : Actual I E K) :=
  (∀e t,(a.1 e t).1=t.1) ∧ (∀e t,(a.2.1 e t).1=t.1)

set_option maxHeartbeats 1000000 in
theorem raw_inj : Function.Injective (rawWord (I:=I) (E:=E) (K:=K)) := by
  intro a b eq
  apply Prod.ext
  · apply Prod.ext
    · funext i e
      exact congrFun (twist_unique _ _ (denorm_inj (congrArg (fun x : Actual I E K=>x.1 e) eq))) i
    · funext i e
      exact congrFun (twist_unique _ _ (denorm_inj (congrArg (fun x : Actual I E K=>x.2.1 e) eq))) i
  · exact denorm_inj (congrArg (fun x : Actual I E K=>x.2.2) eq)

set_option maxHeartbeats 1000000 in
theorem raw_image (a : Actual I E K) : proper a ↔ ∃p,rawWord p=a := by
  constructor
  · rintro ⟨l,r⟩
    let l' (e : E) (i : I) := (normMove (a.1 e) (i,false)).2
    let r' (e : K) (i : I) := (normMove (a.2.1 e) (i,false)).2
    refine ⟨((fun i e=>l' e i,fun i e=>r' e i),normMove a.2.2),?_⟩
    apply Prod.ext
    · funext e
      have h:=allTwists (normMove (a.1 e)) (fun x => l e ((sheetEquiv I).symm x))
      exact (congrArg denorm h.symm).trans (denormNorm _)
    · apply Prod.ext
      · funext e
        have h:=allTwists (normMove (a.2.1 e)) (fun x => r e ((sheetEquiv I).symm x))
        exact (congrArg denorm h.symm).trans (denormNorm _)
      · exact denormNorm _
  · rintro ⟨p,rfl⟩
    exact ⟨fun _ _=>rfl,fun _ _=>rfl⟩

def rawArc (sl dl : E → V) (sr dr : K → U) (L : V) (R : U) (w : Actual I E K)
    (x y : (V⊕U) × (I×Fin 2)) :=
    (∃e,x.1=.inl (sl e) ∧ y.1=.inl (dl e) ∧ w.1 e x.2=y.2) ∨
    (∃e,x.1=.inr (sr e) ∧ y.1=.inr (dr e) ∧ w.2.1 e x.2=y.2) ∨
    (x.1=.inl L ∧ y.1=.inr R ∧ w.2.2 x.2=y.2)

set_option maxHeartbeats 1000000 in
private theorem twistDiff (a : I → Bool) (x y : I×Bool) :
    twist a x=y ↔ x.1=y.1 ∧ (x.2 != y.2)=a x.1 := by
  obtain ⟨i,b⟩:=x;obtain ⟨j,c⟩:=y
  by_cases h:i=j
  · subst j
    cases b <;> cases c <;> cases h:a i <;> simp [twist_apply,h]
  · simp [twist_apply,h]

set_option maxHeartbeats 1000000 in
private theorem shuffleOr (a b c d : Prop) : (a ∨ b) ∨ (c ∨ d) ↔ (a ∨ c) ∨ (b ∨ d) := by tauto

set_option maxHeartbeats 1000000 in
private theorem localStep {V E : Type} (s d : E → V) (z : I → E → Bool) (v u : V) (a b : I×Bool) :
    ((∃e,v=s e ∧ u=d e ∧ twist (fun i=>z i e) a=b) ∨
     (∃e,u=s e ∧ v=d e ∧ twist (fun i=>z i e) b=a)) ↔
    a.1=b.1 ∧ Link s d (z a.1) (v,a.2) (u,b.2) := by
  obtain ⟨i,c⟩:=a;obtain ⟨j,t⟩:=b
  constructor
  · rintro (⟨e,vs,ud,h⟩|⟨e,us,vd,h⟩)
    · obtain ⟨eq,bit⟩:=(twistDiff _ _ _).mp h
      exact ⟨eq,e,Or.inl ⟨vs.symm,ud.symm⟩,bit⟩
    · obtain ⟨eq,bit⟩:=(twistDiff _ _ _).mp h
      change j=i at eq
      subst j
      exact ⟨rfl,e,Or.inr ⟨us.symm,vd.symm⟩,(xorComm _ _).trans bit⟩
  · rintro ⟨eq,e,(⟨vs,ud⟩|⟨us,vd⟩),bit⟩ <;> change i=j at eq <;> subst j
    · exact Or.inl ⟨e,vs.symm,ud.symm,(twistDiff _ _ _).mpr ⟨rfl,bit⟩⟩
    · exact Or.inr ⟨e,us.symm,vd.symm,(twistDiff _ _ _).mpr ⟨rfl,(xorComm _ _).trans bit⟩⟩

set_option maxHeartbeats 1000000 in
private theorem arcEq (sl dl : E → V) (sr dr : K → U) (L : V) (R : U) (p : Packed I E K)
    (x y : (V⊕U) × (I×Fin 2)) :
    let E0 := Equiv.prodCongr (Equiv.refl (V⊕U)) (sheetEquiv I)
    let A := rawArc sl dl sr dr L R (rawWord p)
    let F := fun i=>Link sl dl (p.1.1 i)
    let G := fun i=>Link sr dr (p.1.2 i)
    let l : I×Bool → Site I V U := fun a=>(.inl L,a)
    let r : I×Bool → Site I V U := fun a=>(.inr R,p.2 a)
    A x y ∨ A y x ↔ Whole (Together F G) l r (E0 x) (E0 y) := by
  intro E0 A F G l r
  have move (w : Equiv.Perm (I×Bool)) (a b : I×Fin 2) :
      denorm w a=b ↔ w (sheetEquiv I a)=sheetEquiv I b := (sheetEquiv I).symm_apply_eq
  let Dir (x y : (V⊕U) × (I×Fin 2)) :=
    (∃e,x.1=.inl (sl e) ∧ y.1=.inl (dl e) ∧ (rawWord p).1 e x.2=y.2) ∨
    (∃e,x.1=.inr (sr e) ∧ y.1=.inr (dr e) ∧ (rawWord p).2.1 e x.2=y.2)
  let Cross (x y : (V⊕U) × (I×Fin 2)) :=
    x.1=.inl L ∧ y.1=.inr R ∧ denorm p.2 x.2=y.2
  have dir : Dir x y ∨ Dir y x ↔ Together F G (E0 x) (E0 y) := by
    obtain ⟨v|u,a⟩:=x <;> obtain ⟨v'|u',b⟩:=y <;>
      simp only [Dir,F,G,Together,E0,rawWord,Equiv.prodCongr_apply,Equiv.refl_apply,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,false_and,and_false,
        true_and,and_true,exists_const_iff,false_or,or_false,move]
    · exact localStep sl dl p.1.1 _ _ _ _
    · change False ↔ _ ∧ False
      simp
    · change False ↔ _ ∧ False
      simp
    · exact localStep sr dr p.1.2 _ _ _ _
  have across : Across l r (E0 x) (E0 y) ↔ Cross x y ∨ Cross y x := by
    have go {a b : (V⊕U) × (I×Fin 2)} {t : I×Bool} (one : E0 a=l t) (two : E0 b=r t) : Cross a b := by
      have a1 : a.1=.inl L := congrArg Prod.fst one
      have b1 : b.1=.inr R := congrArg Prod.fst two
      have a2 : sheetEquiv I a.2=t := congrArg Prod.snd one
      have b2 : sheetEquiv I b.2=p.2 t := congrArg Prod.snd two
      exact ⟨a1,b1,(move _ _ _).mpr (by rw [a2,b2])⟩
    have back {a b : (V⊕U) × (I×Fin 2)} (h : Cross a b) : ∃t,E0 a=l t ∧ E0 b=r t :=
      ⟨sheetEquiv I a.2,Prod.ext h.1 rfl,Prod.ext h.2.1 ((move _ _ _).mp h.2.2).symm⟩
    constructor
    · rintro ⟨t,(⟨h,k⟩|⟨h,k⟩)⟩
      · exact Or.inl (go h k)
      · exact Or.inr (go k h)
    · rintro (h|h)
      · obtain ⟨t,a,b⟩:=back h;exact ⟨t,Or.inl ⟨a,b⟩⟩
      · obtain ⟨t,a,b⟩:=back h;exact ⟨t,Or.inr ⟨b,a⟩⟩
  have rearr (a b : (V⊕U) × (I×Fin 2)) : A a b ↔ Dir a b ∨ Cross a b := by
    exact or_assoc.symm
  calc
    (A x y ∨ A y x) ↔ (Dir x y ∨ Cross x y) ∨ (Dir y x ∨ Cross y x) :=
      or_congr (rearr x y) (rearr y x)
    _ ↔ (Dir x y ∨ Dir y x) ∨ (Cross x y ∨ Cross y x) := shuffleOr _ _ _ _
    _ ↔ Whole (Together F G) l r (E0 x) (E0 y) := or_congr dir across.symm

set_option maxHeartbeats 1000000 in
private theorem connVia {A B : Type} (e : A ≃ B) (r : A → A → Prop) (s : B → B → Prop)
   (h : ∀x y,r x y ↔ s (e x) (e y)) :
   (∀x y,ReflTransGen r x y) ↔ ∀x y,ReflTransGen s x y := by
  constructor
  · intro H x y
    obtain ⟨a,rfl⟩:=e.surjective x;obtain ⟨b,rfl⟩:=e.surjective y
    exact walkMap (P:=r) (Q:=s) e (fun {_ _} step=>(h _ _).mp step) (H a b)
  · intro H x y
    have back {a b} (k : s a b) : r (e.symm a) (e.symm b) := (h _ _).mpr (by simpa using k)
    simpa using walkMap (P:=s) (Q:=r) e.symm back (H (e x) (e y))

set_option maxHeartbeats 1000000 in
theorem physicalForm (sl dl : E → V) (sr dr : K → U) (L : V) (R : U)
    (cl : ∀x y,ReflTransGen (Edge sl dl) x y) (cr : ∀x y,ReflTransGen (Edge sr dr) x y)
    [Fintype I] (p : Packed I E K) :
    let A := rawArc sl dl sr dr L R (rawWord p)
    (∀ x y, ReflTransGen (fun x y=>A x y ∨ A y x) x y) ↔
    (∀x y,ReflTransGen (ActiveAdj p.2
      (onSet (fun i=>¬∃f,boundary sl dl f=p.1.1 i) (fun i=>¬∃f,boundary sr dr f=p.1.2 i))) x y) := by
  intro A
  have normal := normalCover sl dl sr dr L R cl cr p.1.1 p.1.2 p.2
    (fun i=>¬∃f,boundary sl dl f=p.1.1 i) (fun i=>¬∃f,boundary sr dr f=p.1.2 i)
    (fun _=>Iff.rfl) (fun _=>Iff.rfl)
  dsimp only at normal
  apply Iff.trans _ normal
  let E0 := Equiv.prodCongr (Equiv.refl (V⊕U)) (sheetEquiv I)
  exact connVia E0 _ _ (fun a b=>arcEq sl dl sr dr L R p a b)

end PEqualNP.Outside.L_lib_2380_aux

namespace PEqualNP.Outside.L_lib_2380_aux
open Relation
open scoped Classical

def Src {q m n : Nat} {V U : Type} (sl dl : Fin m → V) (sr dr : Fin n → U) (L : V) (R : U)
   (allow : Fin q → Fin q → Prop) (w : Actual (Fin q) (Fin m) (Fin n)) :=
   (∀e t,(w.1 e t).1=t.1) ∧ (∀e t,(w.2.1 e t).1=t.1) ∧ (∀t,allow t.1 (w.2.2 t).1) ∧
     ∀ x y,ReflTransGen (fun x y=>rawArc sl dl sr dr L R w x y ∨ rawArc sl dl sr dr L R w y x) x y

set_option maxHeartbeats 1000000 in
private theorem filterNat {A : Type} [Fintype A] (P : A → Prop) [DecidablePred P] :
    Nat.card {a : A // P a}=(Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

set_option maxHeartbeats 1000000 in
private theorem profileNat {I A B : Type} [Fintype I] [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
   let q := Nat.card I
   let bl := Nat.card {a : A // P a}
   let br := Nat.card {a : B // Q a}
   let gl := Nat.card {a : A // ¬P a}
   let gr := Nat.card {a : B // ¬Q a}
   Nat.card {p // atMostPair (I:=I) P Q p} =
      gl^q*gr^q + q*bl*gl^(q-1)*gr^q + q*br*gl^q*gr^(q-1) := by
  classical
  dsimp only
  rw [filterNat]
  simpa only [Nat.card_eq_fintype_card] using profilePrice (I:=I) P Q

set_option maxHeartbeats 1000000 in
private theorem compNat {A : Type} [Fintype A] (P : A → Prop) :
    Nat.card {a : A // ¬P a}=Nat.card A-Nat.card {a : A // P a} := by
  classical
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]

set_option maxHeartbeats 1000000 in
private theorem genericSlots {I A B : Type} [Fintype I] (root : I) (W : Equiv.Perm (I×Bool))
    (P : A → Prop) (Q : B → Prop) (f : I → A) (g : I → B) :
    (∀x y,ReflTransGen (ActiveAdj W (onSet (fun i=>¬P (f i)) (fun i=>¬Q (g i)))) x y) ↔
    LabelConnected W ∧ atMostPair P Q (f,g) := by
  classical
  rw [slotCriterion W _ root,fullSlots]
  apply and_congr_right
  intro _
  unfold atMostPair
  apply iff_of_eq
  apply congrArg (fun T : Finset (I⊕I)=>T.card≤1)
  ext x
  cases x <;> simp [onSet]

set_option maxHeartbeats 1000000 in
theorem calcCover (q l r m n : Nat) (hq : 2 ≤ q) (L : Fin l) (R : Fin r) (sl dl : Fin m → Fin l) (sr dr : Fin n → Fin r)
    (cl : ∀x y,ReflTransGen (Edge sl dl) x y) (cr : ∀x y,ReflTransGen (Edge sr dr) x y)
    (allow : Fin q → Fin q → Prop) :
   let C := (Finset.univ.filter (fun c : Finset (Fin q×Fin q) => (∀p∈c,allow p.1 p.2) ∧ PermCycle c)).card
   let bl:=2^(l-1)
   let br:=2^(r-1)
   let gl:=2^m-bl
   let gr:=2^n-br
   (Finset.univ.filter (Src sl dl sr dr L R allow)).card=
      C * 2^(2*q) * (gl^q*gr^q + q*bl*gl^(q-1)*gr^q + q*br*gl^q*gr^(q-1)) := by
  classical
  intro C bl br gl gr
  let P (w : Fin m → Bool) := ∃ f,boundary sl dl f=w
  let Q (w : Fin n → Bool) := ∃ f,boundary sr dr f=w
  let lse := Finset.univ.filter (atMostPair (I:=Fin q) P Q)
  let wse := Finset.univ.filter (fun w : Equiv.Perm (Fin q×Bool)=> LabelConnected w ∧ ∀x,allow x.1 (w x).1)
  have eqall (p : Packed (Fin q) (Fin m) (Fin n)) : Src sl dl sr dr L R allow (rawWord p) ↔ p.1∈lse ∧ p.2∈wse := by
    have ec := (physicalForm sl dl sr dr L R cl cr p).trans
      (genericSlots (⟨0,by omega⟩ : Fin q) p.2 P Q p.1.1 p.1.2)
    have perm : (∀x : Fin q×Fin 2,allow x.1 (denorm p.2 x).1) ↔ ∀x : Fin q×Bool,allow x.1 (p.2 x).1 := by
      constructor
      · intro h x
        obtain ⟨a,rfl⟩:=(sheetEquiv (Fin q)).surjective x
        exact h a
      · intro h x; exact h ((sheetEquiv (Fin q)) x)
    simp only [lse,wse,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,_,a,c⟩
      have z:=ec.mp c
      exact ⟨z.2,z.1,perm.mp a⟩
    · rintro ⟨cnt,c,a⟩
      exact ⟨fun _ _=>rfl,fun _ _=>rfl,perm.mpr a,ec.mpr ⟨c,cnt⟩⟩
  have pack : Finset.univ.filter (Src sl dl sr dr L R allow) = (lse ×ˢ wse).image rawWord := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_product]
    constructor
    · intro hw
      obtain ⟨p,rfl⟩:=(raw_image w).mp ⟨hw.1,hw.2.1⟩
      exact ⟨p,(eqall p).mp hw,rfl⟩
    · rintro ⟨p,h,rfl⟩; exact (eqall p).mpr h
  have priceW : wse.card=C*2^(2*q) := countedCycles hq allow
  have lb : Nat.card {a : Fin m → Bool // P a}=bl := by
    simpa only [bl,P,Fintype.card_fin] using asNat (balancedCount L cl)
  have rb : Nat.card {a : Fin n → Bool // Q a}=br := by
    simpa only [br,Q,Fintype.card_fin] using asNat (balancedCount R cr)
  have lg : Nat.card {a : Fin m → Bool // ¬P a}=gl := by
    rw [compNat P,lb,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have rg : Nat.card {a : Fin n → Bool // ¬Q a}=gr := by
    rw [compNat Q,rb,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have profile := profileNat (I:=Fin q) P Q
  dsimp only at profile
  rw [lb,rb,lg,rg,Nat.card_fin] at profile
  have priceL : lse.card=gl^q*gr^q + q*bl*gl^(q-1)*gr^q + q*br*gl^q*gr^(q-1) := by
    apply Eq.trans _ profile
    exact (filterNat (atMostPair (I:=Fin q) P Q)).symm
  calc
    (Finset.univ.filter (Src sl dl sr dr L R allow)).card = ((lse ×ˢ wse).image rawWord).card := congrArg Finset.card pack
    _ = (lse ×ˢ wse).card := Finset.card_image_of_injective _ raw_inj
    _ = lse.card*wse.card := Finset.card_product _ _
    _ = wse.card*lse.card := Nat.mul_comm _ _
    _ = _ := congrArg₂ Nat.mul priceW priceL

end PEqualNP.Outside.L_lib_2380_aux

open PEqualNP.Outside.L_lib_2380_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_2380 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q leftN rightN m n : Nat), 2 ≤ q →
  ∀ (leftRoot : Fin leftN) (rightRoot : Fin rightN) (ls ld : Fin m → Fin leftN) (rs rd : Fin n → Fin rightN),
  (∀ x y, Relation.ReflTransGen (fun i j => ∃ e, (ls e = i ∧ ld e = j) ∨ (ls e = j ∧ ld e = i)) x y) →
  (∀ x y, Relation.ReflTransGen (fun i j => ∃ e, (rs e = i ∧ rd e = j) ∨ (rs e = j ∧ rd e = i)) x y) →
  ∀ R : Fin q → Fin q → Prop,
  let probe := fun (lft rgt : Equiv.Perm (Fin q)) (i j : Fin q) =>
    ∃ t : Fin q, rgt t = j ∧ (lft t = i ∨
      ∃ u : Fin q, u.val = (t.val+1) % q ∧ lft u = i)
  let cycles := (Finset.univ.filter (fun C : Finset (Fin q × Fin q) =>
    (∀ p ∈ C, R p.1 p.2) ∧ ∃ lft rgt : Equiv.Perm (Fin q),
      ∀ i j, (i,j) ∈ C ↔ probe lft rgt i j)).card
  let S := Fin q × Fin 2
  let Move := Equiv.Perm S
  let lifts := (Finset.univ.filter (fun w : (Fin m → Move) × (Fin n → Move) × Move =>
    let arc := fun (x y : (Fin leftN ⊕ Fin rightN) × S) =>
      (∃ e, x.1 = Sum.inl (ls e) ∧ y.1 = Sum.inl (ld e) ∧ w.1 e x.2 = y.2) ∨
      (∃ e, x.1 = Sum.inr (rs e) ∧ y.1 = Sum.inr (rd e) ∧ w.2.1 e x.2 = y.2) ∨
      (x.1 = Sum.inl leftRoot ∧ y.1 = Sum.inr rightRoot ∧ w.2.2 x.2 = y.2)
    (∀ e t, (w.1 e t).1 = t.1) ∧ (∀ e t, (w.2.1 e t).1 = t.1) ∧
    (∀ t, R t.1 (w.2.2 t).1) ∧
    ∀ x y, Relation.ReflTransGen (fun i j => arc i j ∨ arc j i) x y)).card
  let bl := 2^(leftN-1)
  let br := 2^(rightN-1)
  let gl := 2^m - bl
  let gr := 2^n - br
  lifts = cycles * 2^(2*q) * (gl^q * gr^q +
    q*bl*gl^(q-1)*gr^q + q*br*gl^q*gr^(q-1)) := by
  classical
  dsimp only
  intro q l r m n hq L R sl dl sr dr cl cr allow
  let literal (c : Finset (Fin q×Fin q)) := ∃ F G : Equiv.Perm (Fin q),∀i j,(i,j)∈c ↔
    ∃t,G t=j ∧ (F t=i ∨ ∃u : Fin q,u.val=(t.val+1)%q ∧ F u=i)
  have trans (c : Finset (Fin q × Fin q)) : literal c ↔ PermCycle c := by
    have w (F G : Equiv.Perm (Fin q)) (i j : Fin q) : Probe F G i j ↔
        ∃t,G t=j ∧ (F t=i ∨ ∃u : Fin q,u.val=(t.val+1)%q ∧ F u=i) := by
      constructor
      · rintro ⟨t,a,h|h⟩
        · exact ⟨t,a,Or.inl h⟩
        · exact ⟨t,a,Or.inr ⟨next t,rfl,h⟩⟩
      · rintro ⟨t,a,h|⟨u,hu,h⟩⟩
        · exact ⟨t,a,Or.inl h⟩
        · have eq : u=next t := Fin.ext hu
          exact ⟨t,a,Or.inr (eq ▸ h)⟩
    constructor
    · rintro ⟨F,G,ok⟩; exact ⟨F,G,fun i j=>(ok i j).trans (w F G i j).symm⟩
    · rintro ⟨F,G,ok⟩; exact ⟨F,G,fun i j=>(ok i j).trans (w F G i j)⟩
  let bl := 2^(l-1)
  let br := 2^(r-1)
  let gl := 2^m-bl
  let gr := 2^n-br
  let modes := gl^q * gr^q + q*bl*gl^(q-1)*gr^q + q*br*gl^q*gr^(q-1)
  refine Eq.trans ?_ (Eq.trans (calcCover q l r m n hq L R sl dl sr dr cl cr allow) ?_)
  · apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  · apply congrArg (fun k : Nat=>k*2^(2*q)*modes)
    apply congrArg Finset.card
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    apply and_congr_right
    intro _
    exact (trans c).symm
