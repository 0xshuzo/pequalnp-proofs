import PEqualNP.Defs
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
  apply Prod.ext (fix x)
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
  apply Prod.ext rfl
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
    simpa [post] using (aligned i b).symm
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
