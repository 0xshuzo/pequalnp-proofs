import Mathlib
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
attribute [local instance] Classical.propDecidable Classical.decEq
variable {I : Type}

def twist (a : I → Bool) : Equiv.Perm (I × Bool) where
  toFun x := (x.1,x.2 != a x.1)
  invFun x := (x.1,x.2 != a x.1)
  left_inv := by rintro ⟨i,t⟩; cases t <;> cases h:a i <;> simp [h]
  right_inv := by rintro ⟨i,t⟩; cases t <;> cases h:a i <;> simp [h]

theorem twist_apply (a : I → Bool) (x : I × Bool) :
   twist a x=(x.1,x.2 != a x.1) := rfl

theorem twist_unique (a b : I → Bool) (h : twist a=twist b) : a=b := by
  funext i
  have z:=congrArg (fun w : Equiv.Perm (I×Bool)=>(w (i,false)).2) h
  simpa [twist_apply] using z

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

theorem obsLabel (w : Equiv.Perm (I×Bool)) (a b : I → Bool) (i : I) (t : Bool) :
    observe (Label w a b) i t=observe w i (t != a i) := rfl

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

private theorem obsInj {w : Equiv.Perm (I×Bool)} (simple : ∀i,observe w i false ≠ observe w i true)
    (i : I) : Function.Injective (observe w i) := by
  intro a b eq
  cases a <;> cases b
  · rfl
  · exact (simple i eq).elim
  · exact (simple i eq.symm).elim
  · rfl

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
attribute [local instance] Classical.propDecidable Classical.decEq
variable {I : Type} [Fintype I]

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
attribute [local instance] Classical.propDecidable Classical.decEq
def transColors {I : Type} (P : Equiv.Perm I) := ∀ f : I → Bool, (∀i,f (P i)=f i) → ∀i j,f i=f j
def next {q : Nat} (i : Fin q) : Fin q := ⟨(i.val+1)%q,Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

private def orbitEl {I : Type} (P : Equiv.Perm I) (x : I) : Nat → I
  | 0 => x
  | j+1 => P (orbitEl P x j)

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
attribute [local instance] Classical.propDecidable Classical.decEq
variable {I : Type} [Fintype I]

def LabelConnected (w : Equiv.Perm (I×Bool)) :=
    ∀ L R : I → Bool, (∀ i j,Graph w i j → L i=R j) → ∀i j,L i=L j

theorem fullSlots (w : Equiv.Perm (I×Bool)) :
    (∀x y, ReflTransGen (ActiveAdj w Finset.univ) x y) ↔ LabelConnected w := by
  classical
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
attribute [local instance] Classical.propDecidable Classical.decEq
variable {q : Nat}
def Probe (L R : Equiv.Perm (Fin q)) (i j : Fin q) := ∃t,R t=j ∧ (L t=i ∨ L (next t)=i)
def key (w : Equiv.Perm (Fin q×Bool)) := Finset.univ.filter (fun p : Fin q × Fin q => Graph w p.1 p.2)
def PermCycle (C : Finset (Fin q×Fin q)) :=
  ∃ L R : Equiv.Perm (Fin q), ∀i j,(i,j)∈C ↔ Probe L R i j

private theorem keyMem (w : Equiv.Perm (Fin q×Bool)) (i j : Fin q) : (i,j)∈key w ↔ Graph w i j := by simp [key]
private theorem nextRot (t : Fin q) : next t=finRotate q t := by
  haveI : NeZero q := ⟨by rintro rfl; exact Fin.elim0 t⟩
  apply Fin.ext
  rw [finRotate_apply]
  simp [next,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
private theorem nextNe (hq:2≤q) (t : Fin q) : next t≠t := by
  intro h
  have v:=congrArg Fin.val h
  change (t.val+1)%q=t.val at v
  by_cases e:t.val+1<q
  · rw [Nat.mod_eq_of_lt e] at v; omega
  · have eq : t.val+1=q := by have:=t.isLt;omega
    rw [eq,Nat.mod_self] at v
    omega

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
      · right; simpa [B,←eq,nextRot] using h
  · intro i h
    change A i=B i at h
    have eq := R.injective h
    change L.symm i=(finRotate q).symm (L.symm i) at eq
    have s := congrArg (finRotate q) eq
    exact nextNe hq (L.symm i) (by simpa [nextRot] using s)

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
  have fiber (C) (hC : C∈cycles) : Fintype.card {w : Equiv.Perm (Fin q×Bool) // key w=C}=2^(2*q) := by
    obtain ⟨w,e,simple⟩:=cycleRepresentative hq (Finset.mem_filter.mp hC).2.2
    subst C
    have eq (v) : key v=key w ↔ Graph v=Graph w := by
      constructor
      · intro h; funext i j; apply propext
        rw [←keyMem,←keyMem,h]
      · intro h; ext ⟨i,j⟩; rw [keyMem,keyMem,h]
    let E := Equiv.subtypeEquivRight eq
    simpa using (Fintype.card_congr E).trans (bridgeCount w simple)
  let eqv : {w : Equiv.Perm (Fin q×Bool) // good w} ≃ (Σ c : ↥cycles,{w : Equiv.Perm (Fin q×Bool) // key w=c.val}) :=
    { toFun := fun z=>⟨⟨key z.val,(image z.val).mp z.property⟩,z.val,rfl⟩
      invFun := fun ⟨c,z⟩=>⟨z.val,(image z.val).mpr (z.property.symm ▸ c.property)⟩
      left_inv := by intro z; rfl
      right_inv := by rintro ⟨⟨c,hc⟩,⟨z,rfl⟩⟩; rfl }
  have hc := Fintype.card_congr eqv
  simpa [Fintype.card_subtype,Fintype.card_sigma,fiber] using hc

end PEqualNP.Outside.L_lib_2380_aux
