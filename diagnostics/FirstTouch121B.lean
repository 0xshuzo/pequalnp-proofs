import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_121.FirstTouch
open PEqualNP.ProofComplexity
variable {V I : Type} [DecidableEq V] [Fintype I] [DecidableEq I]
abbrev L (V : Type) := LinClause V
noncomputable def touched (F : Set (L V)) (x : I→V→Bool) (t : List (L V)) : Finset I := by
  classical
  exact Finset.univ.filter fun i=>∃ c∈t,c∉F ∧ ¬LinClauseSat (x i) c
theorem mem_touched (F : Set (L V)) (x : I→V→Bool) (t : List (L V)) (i : I) :
    i∈touched F x t ↔ ∃c∈t,c∉F ∧ ¬LinClauseSat (x i) c := by classical simp [touched]
noncomputable def purchases (F : Set (L V)) (t : List (L V)) : Nat := by
  classical
  exact (t.filter fun c=>decide (c∉F)).length
theorem real_res {C D R : L V} {x : V → Bool} (step : IsLinResolvent C D R)
    (hc : LinClauseSat x C) (hd : LinClauseSat x D) : LinClauseSat x R := by
  obtain ⟨f,_,_,rfl⟩ := step
  obtain ⟨q,hq,sq⟩ := hc
  obtain ⟨t,ht,st⟩ := hd
  by_cases a : q=(f,false)
  · by_cases b : t=(f,true)
    · subst q; subst t
      have no : false=true := sq.mp (st.mpr rfl)
      contradiction
    · exact ⟨t,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨b,ht⟩),st⟩
  · exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨a,hq⟩),sq⟩

private theorem addBound (F : Set (L V)) (x : I→V→Bool) (c : L V) (t : List (L V))
    (fresh : ∀i∈touched F x (c::t) \ touched F x t,∀j∈touched F x (c::t) \ touched F x t,i=j)
    (ih : (touched F x t).card≤purchases F t) : (touched F x (c::t)).card≤purchases F (c::t) := by
  classical
  by_cases raw : c∈F
  · have sub : touched F x (c::t)⊆touched F x t := by
      intro i hi
      obtain ⟨q,hq,nq,miss⟩:=(mem_touched ..).mp hi
      rcases List.mem_cons.mp hq with rfl|qmem
      · exact False.elim (nq raw)
      · exact (mem_touched ..).mpr ⟨q,qmem,nq,miss⟩
    simpa [purchases,raw] using (Finset.card_le_card sub).trans ih
  · have sub : touched F x t⊆touched F x (c::t) := by
      intro i hi
      obtain ⟨q,hq,nq,miss⟩:=(mem_touched ..).mp hi
      exact (mem_touched ..).mpr ⟨q,List.mem_cons_of_mem _ hq,nq,miss⟩
    have old:=Finset.card_sdiff_add_card_eq_card sub
    have one : (touched F x (c::t) \ touched F x t).card≤1 := Finset.card_le_one.mpr fresh
    have price : purchases F (c::t)=purchases F t+1 := by simp [purchases,raw]
    omega
private theorem freshFail (F : Set (L V)) (x : I→V→Bool) {c : L V} {t : List (L V)} {i : I}
    (hi : i∈touched F x (c::t) \ touched F x t) : ¬LinClauseSat (x i) c := by
  obtain ⟨yes,no⟩:=Finset.mem_sdiff.mp hi
  obtain ⟨q,hq,nq,fail⟩:=(mem_touched ..).mp yes
  rcases List.mem_cons.mp hq with rfl|old
  · exact fail
  · exact False.elim (no ((mem_touched ..).mpr ⟨q,old,nq,fail⟩))
private theorem forcedRaw (F : Set (L V)) (x : I→V→Bool) {t : List (L V)} {c : L V} {i : I}
    (no : i∉touched F x t) (old : c∈t) (fail : ¬LinClauseSat (x i) c) : c∈F := by
  by_contra n
  exact no ((mem_touched ..).mpr ⟨c,old,n,fail⟩)
/-- Every genuinely derived physical line can introduce at most one new
collision-private board. All other axioms and arbitrary AFFINE weakenings
and resolutions are admitted in the same list. -/
theorem firstTouch (F : Set (L V)) (x : I→V→Bool) (bad : I→L V) (inj : Function.Injective bad)
    (onlyBad : ∀i,∀c∈F,¬LinClauseSat (x i) c → c=bad i)
    (negative : ∀i,∀q∈bad i,q.2=false) {t : List (L V)} (proof : IsLinDerivation F t) :
    (touched F x t).card ≤ purchases F t := by
  classical
  induction proof with
  | nil => simp [touched,purchases]
  | @ax t D prev raw ih =>
    refine addBound F x D t ?_ ih
    intro i hi
    have deny:=Finset.mem_sdiff.mp hi
    obtain ⟨q,hq,nq,miss⟩:=(mem_touched ..).mp deny.1
    rcases List.mem_cons.mp hq with rfl|old
    · contradiction
    · exact False.elim (deny.2 ((mem_touched ..).mpr ⟨q,old,nq,miss⟩))
  | @weak t C D prev old imp ih =>
    refine addBound F x D t ?_ ih
    intro i hi j hj
    have get (k : I) (hk : k∈touched F x (D::t) \ touched F x t) : C=bad k := by
      have fail:=freshFail F x hk
      have prevFail := fun sat=>fail (imp (x k) sat)
      exact onlyBad k _ (forcedRaw F x (Finset.mem_sdiff.mp hk).2 old prevFail) prevFail
    exact inj ((get i hi).symm.trans (get j hj))
  | @res t C D R prev lft rgt step ih =>
    refine addBound F x R t ?_ ih
    intro i hi j hj
    obtain ⟨f,hn,hp,eq⟩:=step
    have get (k : I) (hk : k∈touched F x (R::t) \ touched F x t) : C=bad k := by
      have fail:=freshFail F x hk
      have no:= (Finset.mem_sdiff.mp hk).2
      have rightOK : LinClauseSat (x k) D := by
        by_contra wrong
        have rb:=onlyBad k _ (forcedRaw F x no rgt wrong) wrong
        have nn:=negative k (f,true) (rb ▸ hp)
        contradiction
      have leftBad := fun sat=>fail (real_res ⟨f,hn,hp,eq⟩ sat rightOK)
      exact onlyBad k _ (forcedRaw F x no lft leftBad) leftBad
    exact inj ((get i hi).symm.trans (get j hj))
end PEqualNP.Outside.L_pcx_121.FirstTouch
namespace PEqualNP.Outside.L_pcx_121.FirstTouch
open PEqualNP.ProofComplexity
abbrev Cell := Fin 4×Fin 3
def row (p : Fin 4) := Finset.univ.image fun h : Fin 3=>((p,h),true)
def collision (p q : Fin 4) (h : Fin 3) : PEqualNP.ProofComplexity.Clause Cell := {((p,h),false),((q,h),false)}
def rawSet : Set (L Cell) := (fun c => linOfClause c) '' (PHP 4 3)
def hole (i : Fin 6) : Fin 3 := ⟨i.val%3,Nat.mod_lt _ (by decide)⟩
def mate (i : Fin 6) : Fin 4 := if i.val<3 then 1 else 3
def badRaw (i : Fin 6) : L Cell := linOfClause (collision 2 (mate i) (hole i))
def board (i : Fin 6) (v : Cell) : Bool := if v.1=2 ∨ v.1=mate i then decide (v.2=hole i)
  else if v.1=0 then decide (v.2.val=(i.val+1)%3) else decide (v.2.val=(i.val+2)%3)
def satB (i : Fin 6) (c : L Cell) : Bool :=
  decide (∃q∈c,decide (Odd (q.1.filter fun v=>board i v=true).card)=q.2)
theorem sat_ok (i : Fin 6) (c : L Cell) : satB i c=true ↔ LinClauseSat (board i) c := by
  simp only [satB,decide_eq_true_eq,LinClauseSat]
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  rcases q with ⟨q,b⟩
  cases b <;> simp [LinEqSat]
theorem onlyRaw (i : Fin 6) (c : L Cell) (hc : c∈rawSet) (fail : ¬LinClauseSat (board i) c) : c=badRaw i := by
  obtain ⟨r,raw,rfl⟩:=hc
  rcases raw with ⟨p,hp⟩|⟨p,q,h,ne,hpq⟩
  · have yes : ∀j : Fin 6,∀v : Fin 4,satB j (linOfClause (row v))=true := by decide +kernel
    subst r
    exact False.elim (fail ((sat_ok ..).mp (yes i p)))
  · subst r
    have find : ∀j : Fin 6,∀v w : Fin 4,∀a : Fin 3,v≠w → satB j (linOfClause (collision v w a))=false →
        linOfClause (collision v w a)=badRaw j := by decide +kernel
    exact find i p q h ne (Bool.eq_false_iff.mpr (fun z=>fail ((sat_ok ..).mp z)))
theorem bad_injective : Function.Injective badRaw := by
  exact (show ∀i j : Fin 6,badRaw i=badRaw j → i=j by decide +kernel)
theorem all_negative : ∀i : Fin 6,∀e∈badRaw i,e.2=false := by
  intro i e he
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp he
  simp only [collision,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl <;> rfl
/-- Deriving even arbitrary representatives for the three Res(2) compound
lines on their six private fault boards takes six nonraw physical lines.
All 22 PHP axioms and arbitrary DAG sharing are permitted. -/
theorem sixTouches {t : List (L Cell)} (proof : IsLinDerivation rawSet t)
    (reps : Fin 3→L Cell) (mem : ∀j,reps j∈t)
    (fails : ∀i : Fin 6,¬LinClauseSat (board i) (reps (hole i))) : 6≤purchases rawSet t := by
  classical
  have twins : ∀i : Fin 6,∃j : Fin 6,hole i=hole j ∧ i≠j := by decide +kernel
  have all : Finset.univ⊆touched rawSet board t := by
    intro i _
    obtain ⟨j,same,ne⟩:=twins i
    have nope : reps (hole i)∉rawSet := by
      intro raw
      have f1:=onlyRaw i _ raw (fails i)
      have f2:=onlyRaw j _ raw (same.symm ▸ fails j)
      exact ne (bad_injective (f1.symm.trans f2))
    exact (mem_touched ..).mpr ⟨reps (hole i),mem _,nope,fails _⟩
  exact (show 6≤(touched rawSet board t).card by simpa using Finset.card_le_card all).trans
    (firstTouch rawSet board badRaw bad_injective onlyRaw all_negative proof)
end PEqualNP.Outside.L_pcx_121.FirstTouch
