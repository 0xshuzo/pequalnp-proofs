import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_121_compile
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

private theorem twoCompatible {R : Clause V} (no : ∃a,¬ClauseSat a R)
    {l m : Literal V} (hl : l∉R) (hm : m∉R) (ok : l.1=m.1 → l.2=m.2) :
    ∃a,¬ClauseSat a R ∧ a l.1=l.2 ∧ a m.1=m.2 := by
  obtain ⟨z,hz⟩:=no
  let a (i : V) := if i=l.1 then l.2 else if i=m.1 then m.2 else z i
  have la : a l.1=l.2 := by simp [a]
  have ma : a m.1=m.2 := by
    by_cases h : m.1=l.1
    · simp [a,h,ok h.symm]
    · simp [a,h]
  refine ⟨a,?_,la,ma⟩
  rintro ⟨i,hi,h⟩
  by_cases e : i.1=l.1
  · have f : i=l := Prod.ext e (by rw [←h,e,la])
    exact hl (f ▸ hi)
  by_cases e' : i.1=m.1
  · have f : i=m := Prod.ext e' (by rw [←h,e',ma])
    exact hm (f ▸ hi)
  exact hz ⟨i,hi,by simpa [a,e,e'] using h⟩

private theorem ordinaryWeak {C R : Clause V} (nt : ∃a,¬ClauseSat a R)
    (wk : ∀a,ClauseSat a C → ClauseSat a R) : C⊆R := by
  intro l hl
  by_contra miss
  obtain ⟨a,no,on,_⟩:=twoCompatible nt miss miss (fun _=>rfl)
  exact no (wk a ⟨l,hl,on⟩)

private theorem ordinaryPair {C D R : Clause V} (nt : ∃a,¬ClauseSat a R)
    (hr : ∀a,ClauseSat a C → ClauseSat a D → ClauseSat a R) :
    C⊆R ∨ D⊆R ∨ ∃T,T⊆R ∧ (IsResolvent C D T ∨ IsResolvent D C T) := by
  classical
  by_cases cs : C⊆R
  · exact Or.inl cs
  by_cases ds : D⊆R
  · exact Or.inr (Or.inl ds)
  right;right
  obtain ⟨l,lc,lr⟩:=Finset.not_subset.mp cs
  obtain ⟨m,md,mr⟩:=Finset.not_subset.mp ds
  have cross {i j : Literal V} (ic : i∈C) (jd : j∈D) (ir : i∉R) (jr : j∉R) :
      i.1=j.1 ∧ i.2≠j.2 := by
    by_contra! fail
    obtain ⟨a,no,ia,ja⟩:=twoCompatible nt ir jr fail
    exact no (hr a ⟨i,ic,ia⟩ ⟨j,jd,ja⟩)
  have ex:=cross lc md lr mr
  have cpart : C.erase l ⊆ R := by
    intro i hi
    obtain ⟨ne,ic⟩:=Finset.mem_erase.mp hi
    by_contra ir
    have f:=cross ic md ir mr
    apply ne
    apply Prod.ext (f.1.trans ex.1.symm)
    cases a:i.2 <;> cases b:l.2 <;> cases c:m.2 <;> simp_all
  have dpart : D.erase m ⊆ R := by
    intro i hi
    obtain ⟨ne,di⟩:=Finset.mem_erase.mp hi
    by_contra ir
    have f:=cross lc di lr ir
    apply ne
    apply Prod.ext (f.1.symm.trans ex.1)
    cases a:i.2 <;> cases b:l.2 <;> cases c:m.2 <;> simp_all
  refine ⟨C.erase l ∪ D.erase m,Finset.union_subset cpart dpart,?_⟩
  rcases l with ⟨v,b⟩;rcases m with ⟨w,d⟩
  change v=w ∧ b≠d at ex
  obtain ⟨rfl,hn⟩:=ex
  cases b <;> cases d <;> simp at hn
  · exact Or.inr ⟨v,md,lc,Finset.union_comm _ _⟩
  · exact Or.inl ⟨v,lc,md,rfl⟩

inductive Log (F : Set (LinClause V)) :
    List (LinClause V × LinClause V) → List (LinClause V) → Prop where
| nil : Log F [] []
| ax {W π C} : Log F W π → C∈F → Log F W (C::π)
| res {W π C D R} : Log F W π → C∈π → D∈π → IsLinResolvent C D R → Log F W (R::π)
| weak {W π C D} : Log F W π → C∈π → (∀a,LinClauseSat a C → LinClauseSat a D) →
    Log F ((C,D)::W) (D::π)

theorem hasLog {F : Set (LinClause V)} {π} (h : IsLinDerivation F π) : ∃W,Log F W π := by
  induction h with
  | nil => exact ⟨[],.nil⟩
  | ax _ ax ih => obtain ⟨W,ih⟩:=ih;exact ⟨W,.ax ih ax⟩
  | res _ c d r ih => obtain ⟨W,ih⟩:=ih;exact ⟨W,.res ih c d r⟩
  | weak _ c w ih => obtain ⟨W,ih⟩:=ih;exact ⟨_,.weak ih c w⟩

private def SatAll (R : Clause V) := ∀a,ClauseSat a R
private def Track (ρ : List (Clause V)) (R : Clause V) := SatAll R ∨ ∃T∈ρ,T⊆R
private theorem up {C D : Clause V} {a : V→Bool} (cd : C⊆D) :
    ClauseSat a C → ClauseSat a D := fun ⟨l,hl,hit⟩=>⟨l,cd hl,hit⟩

theorem compile {F : Set (Clause V)} {W π} (h : Log (linOfClause '' F) W π)
    (m : LinClause V→Clause V) (axes : ∀A∈F,m (linOfClause A)=A)
    (res : ∀C D R,IsLinResolvent C D R → ∀a,ClauseSat a (m C) → ClauseSat a (m D) → ClauseSat a (m R))
    (weakens : ∀p∈W,∀a,ClauseSat a (m p.1) → ClauseSat a (m p.2)) :
    ∃ρ, IsDerivation F ρ ∧ ρ.length+W.length≤π.length ∧ ∀A∈π,Track ρ (m A) := by
  classical
  induction h with
  | nil => exact ⟨[],.nil,by simp,by simp⟩
  | @ax W π Q _ ax ih =>
    obtain ⟨ρ,der,len,tr⟩:=ih weakens
    obtain ⟨P,fp,rfl⟩:=ax
    refine ⟨P::ρ,.ax der fp,by simp <;> omega,?_⟩
    intro A hA
    rcases List.mem_cons.mp hA with rfl|old
    · exact Or.inr ⟨P,List.mem_cons_self,by rw [axes _ fp]⟩
    · rcases tr _ old with t|⟨T,mem,sub⟩
      · exact Or.inl t
      · exact Or.inr ⟨T,List.mem_cons_of_mem _ mem,sub⟩
  | @weak W π C D _ cm _ ih =>
    obtain ⟨ρ,der,len,tr⟩:=ih (fun p hp=>weakens p (List.mem_cons_of_mem _ hp))
    refine ⟨ρ,der,by simp <;> omega,?_⟩
    intro A hA
    rcases List.mem_cons.mp hA with eq|old
    · subst A
      by_cases t : SatAll (m D)
      · exact Or.inl t
      have nt : ∃a,¬ClauseSat a (m D) := by simpa [SatAll] using t
      have w:=weakens (C,D) List.mem_cons_self
      rcases tr C cm with full|⟨T,tm,ts⟩
      · exact (t (fun a=>w a (full a))).elim
      · exact Or.inr ⟨T,tm,ordinaryWeak nt (fun a h=>w a (up ts h))⟩
    · exact tr _ old
  | @res W π C D R _ cm dm step ih =>
    obtain ⟨ρ,der,len,tr⟩:=ih weakens
    have semantic:=res C D R step
    suffices work : ∃σ,IsDerivation F σ ∧ σ.length≤ρ.length+1 ∧
        (∀T∈ρ,T∈σ) ∧ Track σ (m R) by
      obtain ⟨σ,sd,sl,inc,src⟩:=work
      refine ⟨σ,sd,by simp <;> omega,?_⟩
      intro A hA
      rcases List.mem_cons.mp hA with rfl|old
      · exact src
      · rcases tr _ old with t|⟨T,mem,sub⟩
        · exact Or.inl t
        · exact Or.inr ⟨T,inc _ mem,sub⟩
    have keep (q : Track ρ (m R)) : ∃σ,IsDerivation F σ ∧ σ.length≤ρ.length+1 ∧
        (∀T∈ρ,T∈σ) ∧ Track σ (m R) := ⟨ρ,der,by omega,fun _ h=>h,q⟩
    by_cases t : SatAll (m R)
    · exact keep (Or.inl t)
    have nt : ∃a,¬ClauseSat a (m R) := by simpa [SatAll] using t
    rcases tr C cm with cfull|⟨A,am,asub⟩ <;> rcases tr D dm with dfull|⟨B,bm,bsub⟩
    · exact (t (fun a=>semantic a (cfull a) (dfull a))).elim
    · exact keep (Or.inr ⟨B,bm,ordinaryWeak nt (fun a h=>semantic a (cfull a) (up bsub h))⟩)
    · exact keep (Or.inr ⟨A,am,ordinaryWeak nt (fun a h=>semantic a (up asub h) (dfull a))⟩)
    · rcases ordinaryPair nt (fun a ha hb => semantic a (up asub ha) (up bsub hb)) with s|s|⟨T,sub,rr⟩
      · exact keep (Or.inr ⟨A,am,s⟩)
      · exact keep (Or.inr ⟨B,bm,s⟩)
      · have td : IsDerivation F (T::ρ) := by
          rcases rr with rr|rr
          · exact .res der am bm rr
          · exact .res der bm am rr
        exact ⟨T::ρ,td,by simp,fun a h=>List.mem_cons_of_mem _ h,Or.inr ⟨T,List.mem_cons_self,sub⟩⟩

end PEqualNP.Outside.L_pcx_121_compile
namespace PEqualNP.Outside.L_pcx_121_image
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_121_compile
variable {V : Type} [DecidableEq V]

def exotic (q : LinEq V) : Prop := q.1.card≠1
abbrev extras (C : LinClause V) := C.filter (fun q=>q.1.card≠1)
def atoms (q : LinEq V) : Clause V := q.1.image (fun v=>(v,q.2))
def plainPart (C : LinClause V) : Clause V := (C.filter (fun q=>q.1.card=1)).biUnion atoms
def imageC (M : LinEq V→Clause V) (C : LinClause V) :=
  plainPart C ∪ (extras C).biUnion M
def Real (x : V→Bool) (C : LinClause V) : Prop := ∃q∈extras C,LinEqSat x q

theorem realParts (x : V→Bool) (C : LinClause V) :
    LinClauseSat x C ↔ ClauseSat x (plainPart C) ∨ Real x C := by
  have atom (q : LinEq V) (single : q.1.card=1) : LinEqSat x q ↔ ClauseSat x (atoms q) := by
    rcases q with ⟨s,b⟩
    obtain ⟨v,eq⟩:=Finset.card_eq_one.mp single
    change s={v} at eq
    subst s
    cases hx:x v <;> cases b <;> simp [atoms,LinEqSat,ClauseSat,Finset.filter_singleton,hx]
  constructor
  · rintro ⟨q,hq,on⟩
    by_cases one : q.1.card=1
    · obtain ⟨l,hl,hit⟩:=(atom q one).1 on
      exact Or.inl ⟨l,Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,one⟩,hl⟩,hit⟩
    · exact Or.inr ⟨q,Finset.mem_filter.mpr ⟨hq,one⟩,on⟩
  · rintro (⟨l,hl,lit⟩|⟨q,hq,on⟩)
    · obtain ⟨q,hq,ll⟩:=Finset.mem_biUnion.mp hl
      obtain ⟨mem,one⟩:=Finset.mem_filter.mp hq
      exact ⟨q,mem,(atom q one).2 ⟨l,ll,lit⟩⟩
    · exact ⟨q,(Finset.mem_filter.mp hq).1,on⟩

theorem imageParts (M : LinEq V→Clause V) (x : V→Bool) (C : LinClause V) :
    ClauseSat x (imageC M C) ↔ ClauseSat x (plainPart C) ∨ ∃q∈extras C,ClauseSat x (M q) := by
  unfold ClauseSat imageC
  simp only [Finset.mem_union,Finset.mem_biUnion]
  grind

theorem plainLift (C : Clause V) (M : LinEq V→Clause V) : imageC M (linOfClause C)=C := by
  ext l
  simp only [imageC,plainPart,extras,atoms,linOfClause,Finset.mem_union,Finset.mem_biUnion,
    Finset.mem_filter,Finset.mem_image,Finset.card_singleton]
  constructor
  · rintro (⟨q,⟨⟨l',hl,rfl⟩,_⟩,v,hh,rfl⟩|⟨q,⟨⟨l',hl,rfl⟩,hn⟩,_⟩)
    · have eq : v=l'.1 := Finset.mem_singleton.mp hh
      subst v
      exact hl
    · simp at hn
  · intro hl
    exact Or.inl ⟨({l.1},l.2),⟨⟨l,hl,rfl⟩,by simp⟩,l.1,by simp,rfl⟩

theorem imageEmpty (M : LinEq V→Clause V) : imageC M ∅=∅ := by
  simp [imageC,plainPart]

def DisjointSigns (M : LinEq V→Clause V) := ∀ (f : Finset V) x,
  ClauseSat x (M (f,false)) → ¬ClauseSat x (M (f,true))

def atomImage (M : LinEq V→Clause V) (q : LinEq V) :=
  if q.1.card=1 then atoms q else M q

theorem imageAtom (M : LinEq V→Clause V) (x : V→Bool) (C : LinClause V) :
    ClauseSat x (imageC M C) ↔ ∃q∈C,ClauseSat x (atomImage M q) := by
  rw [imageParts]
  unfold plainPart ClauseSat
  simp only [Finset.mem_biUnion,Finset.mem_filter]
  constructor
  · rintro (⟨l,⟨q,⟨m,one⟩,hl⟩,hit⟩|⟨q,⟨m,one⟩,l,hl,hit⟩)
    · exact ⟨q,m,l,by simpa [atomImage,one] using hl,hit⟩
    · exact ⟨q,m,l,by simpa [atomImage,one] using hl,hit⟩
  · rintro ⟨q,m,l,hl,hit⟩
    by_cases one:q.1.card=1
    · exact Or.inl ⟨l,⟨q,⟨m,one⟩,by simpa [atomImage,one] using hl⟩,hit⟩
    · exact Or.inr ⟨q,⟨m,one⟩,l,by simpa [atomImage,one] using hl,hit⟩

theorem validRes (M : LinEq V→Clause V) (ok : DisjointSigns M)
    (C D R : LinClause V) (hr : IsLinResolvent C D R) (x : V→Bool)
    (sc : ClauseSat x (imageC M C)) (sd : ClauseSat x (imageC M D)) :
    ClauseSat x (imageC M R) := by
  obtain ⟨f,lf,rf,rfl⟩:=hr
  obtain ⟨q,hq,on⟩:=(imageAtom M x C).1 sc
  obtain ⟨r,hr,on'⟩:=(imageAtom M x D).1 sd
  apply (imageAtom M x _).2
  by_cases eq:q=(f,false)
  · by_cases eq':r=(f,true)
    · subst q;subst r
      by_cases one : f.card=1
      · obtain ⟨v,rfl⟩:=Finset.card_eq_one.mp one
        simp [atomImage,atoms,ClauseSat] at on on'
        grind
      · exact (ok f x (by simpa [atomImage,one] using on) (by simpa [atomImage,one] using on')).elim
    · exact ⟨r,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq',hr⟩),on'⟩
  · exact ⟨q,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hq⟩),on⟩

end PEqualNP.Outside.L_pcx_121_image

namespace PHPDemand
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def need (A B : Clause V) (a : V → Bool) : Prop := ClauseSat a A ∧ ¬ ClauseSat a B
def replaceAt (a b : V → Bool) (x : V) : V → Bool := fun i => if i=x then b x else a i

private theorem falseReplace {a b : V → Bool} {C : Clause V}
    (u : ¬ClauseSat a C) (v : ¬ClauseSat b C) (x : V) : ¬ClauseSat (replaceAt a b x) C := by
  rintro ⟨⟨i,s⟩,mem,eq⟩
  by_cases h : i=x
  · subst i
    exact v ⟨_,mem,by simpa [replaceAt] using eq⟩
  · exact u ⟨_,mem,by simpa [replaceAt,h] using eq⟩

private theorem someReplace {a b : V → Bool} {A B : Clause V}
    (u : need A B a) (v : need A B b) (x : V) :
    need A B (replaceAt a b x) ∨ need A B (replaceAt b a x) := by
  obtain ⟨⟨⟨i,s⟩,hi,si⟩,ua⟩ := u
  obtain ⟨⟨⟨j,t⟩,hj,tj⟩,vb⟩ := v
  by_cases h : i=x
  · by_cases k : j=x
    · subst j
      exact Or.inl ⟨⟨_,hj,by simpa [replaceAt] using tj⟩,falseReplace ua vb x⟩
    · exact Or.inr ⟨⟨_,hj,by simpa [replaceAt,k] using tj⟩,falseReplace vb ua x⟩
  · exact Or.inl ⟨⟨_,hi,by simpa [replaceAt,h] using si⟩,falseReplace ua vb x⟩

private theorem flip {q : Finset V} {x : V} (mem : x∈q) {a b : V → Bool}
    (diff : a x ≠ b x) (s : Bool) (ok : LinEqSat a (q,s)) :
    ¬LinEqSat (replaceAt a b x) (q,s) := by
  intro both
  let S := (q.erase x).filter (fun j => a j = true)
  have rm : ((q.erase x).filter (fun j => replaceAt a b x j = true)) = S := by
    ext j
    by_cases h : j=x
    · subst j
      simp [S]
    · simp [S,replaceAt,h]
  have card (c : V → Bool) :
      (q.filter (fun j => c j=true)).card =
      ((q.erase x).filter (fun j => c j=true)).card + (if c x then 1 else 0) := by
    have id := Finset.insert_erase mem
    calc
      _ = ((insert x (q.erase x)).filter (fun j => c j=true)).card := by rw [id]
      _ = _ := by
        have missing : x ∉ (q.erase x).filter (fun j => c j=true) := by
          intro h
          exact (Finset.notMem_erase x q) (Finset.mem_filter.mp h).1
        by_cases yes : c x=true
        · rw [Finset.filter_insert,if_pos yes,Finset.card_insert_of_notMem missing]
          simp [yes]
        · rw [Finset.filter_insert,if_neg yes]
          simp [yes]
  change (Odd (q.filter (fun v => a v=true)).card ↔ s=true) at ok
  change (Odd (q.filter (fun v => replaceAt a b x v=true)).card ↔ s=true) at both
  have congr := ok.trans both.symm
  rw [card a,card (replaceAt a b x),rm] at congr
  have rx : replaceAt a b x x=b x := by simp [replaceAt]
  rw [rx] at congr
  change (Odd (S.card+(if a x then 1 else 0)) ↔ Odd (S.card+(if b x then 1 else 0))) at congr
  simp only [Nat.odd_iff] at congr
  cases ha : a x <;> cases hb : b x <;> simp [ha,hb] at diff congr <;> omega

theorem fixed {A B : Clause V} {q : Finset V} {s : Bool}
    (introRule : ∀ a, need A B a → LinEqSat a (q,s))
    {a b : V → Bool} (u : need A B a) (v : need A B b) :
    ∀ x∈q, a x=b x := by
  intro x mem
  by_contra diff
  rcases someReplace u v x with h|h
  · exact flip mem diff s (introRule _ u) (introRule _ h)
  · exact flip mem (Ne.symm diff) s (introRule _ v) (introRule _ h)

theorem opposite {A B C D : Clause V} {q : Finset V}
    (left : ∀ a, need A B a → LinEqSat a (q,false))
    (right : ∀ a, need C D a → LinEqSat a (q,true))
    {a b : V → Bool} (u : need A B a) (v : need C D b) :
    ∃ x∈q, ∃ s : Bool,
        (∀ y, ClauseSat y A → ClauseSat y B ∨ y x=s) ∧
        (∀ y, ClauseSat y C → ClauseSat y D ∨ y x=(!s)) := by
  classical
  have existsDiff : ∃ x∈q, a x≠b x := by
    by_contra! eq
    have same : q.filter (fun j => a j=true) = q.filter (fun j => b j=true) := by
      ext j
      by_cases mem : j∈q
      · simp [mem,eq j mem]
      · simp [mem]
    have no := left a u
    have yes := right b v
    change (Odd (q.filter (fun j => a j=true)).card ↔ false=true) at no
    change (Odd (q.filter (fun j => b j=true)).card ↔ true=true) at yes
    have bad : Odd (q.filter (fun j => a j=true)).card := by rw [same]; exact yes.mpr rfl
    exact Bool.noConfusion (no.mp bad)
  obtain ⟨x,mem,ne⟩ := existsDiff
  refine ⟨x,mem,a x,?_,?_⟩
  · intro y h
    by_cases ok : ClauseSat y B
    · exact Or.inl ok
    · exact Or.inr (fixed left ⟨h,ok⟩ u x mem)
  · intro y h
    by_cases ok : ClauseSat y D
    · exact Or.inl ok
    · have val := fixed right ⟨h,ok⟩ v x mem
      have rev : b x=(!a x) := by cases ha : a x <;> cases hb : b x <;> simp_all
      exact Or.inr (val.trans rev)

end PHPDemand

namespace SignedPair
open PEqualNP.ProofComplexity PHPDemand
open PEqualNP.Outside.L_pcx_121_compile PEqualNP.Outside.L_pcx_121_image
variable {V : Type} [DecidableEq V]

theorem allValid {F : Set (LinClause V)} {W π} (h : Log F W π) :
    ∀ p∈W, ∀a, LinClauseSat a p.1 → LinClauseSat a p.2 := by
  induction h with
  | nil => simp
  | ax _ _ ih => exact ih
  | res _ _ _ _ ih => exact ih
  | @weak _ _ C D _ _ valid ih =>
    intro p mem a
    rcases List.mem_cons.mp mem with rfl|old
    · exact valid a
    · exact ih p old a

def out (q : Finset V) (s : Bool) (C : Clause V) := insert (q,s) (linOfClause C)

private theorem rawSat (a : V → Bool) (A : Clause V) :
    LinClauseSat a (linOfClause A) ↔ ClauseSat a A := by
  constructor
  · rintro ⟨_,hl,on⟩
    obtain ⟨⟨v,b⟩,mem,rfl⟩ := Finset.mem_image.mp hl
    refine ⟨_,mem,?_⟩
    cases eq : a v <;> cases b <;> simp_all [LinEqSat,Finset.filter_singleton]
  · rintro ⟨⟨v,b⟩,mem,yes⟩
    refine ⟨({v},b),Finset.mem_image_of_mem _ mem,?_⟩
    cases b <;> simp_all [LinEqSat,Finset.filter_singleton]

private theorem necessity (q : Finset V) (s : Bool) (A B : Clause V)
    (ok : ∀a, LinClauseSat a (linOfClause A) → LinClauseSat a (out q s B)) :
    ∀a, need A B a → LinEqSat a (q,s) := by
  intro a h
  obtain ⟨e,mem,sat⟩ := ok a ((rawSat a A).2 h.1)
  rcases Finset.mem_insert.mp mem with rfl|raw
  · exact sat
  · exact (h.2 ((rawSat a B).1 ⟨_,raw,sat⟩)).elim

private theorem selector {A B C D : Clause V} {q : Finset V} (nq : q.Nonempty)
    (L : ∀a, need A B a → LinEqSat a (q,false))
    (R : ∀a, need C D a → LinEqSat a (q,true)) :
    ∃x∈q, ∃s : Bool, (∀a, ClauseSat a A → ClauseSat a B ∨ a x=s) ∧
                      (∀a, ClauseSat a C → ClauseSat a D ∨ a x=(!s)) := by
  classical
  by_cases hl : ∃a,need A B a
  · obtain ⟨a,ha⟩ := hl
    by_cases hr : ∃b,need C D b
    · obtain ⟨b,hb⟩ := hr
      exact PHPDemand.opposite L R ha hb
    · obtain ⟨x,hx⟩ := nq
      refine ⟨x,hx,a x,?_,?_⟩
      · intro y ya
        by_cases yes : ClauseSat y B
        · exact Or.inl yes
        · exact Or.inr (fixed L ⟨ya,yes⟩ ha x hx)
      · intro y yc
        apply Or.inl
        by_contra no
        exact hr ⟨y,yc,no⟩
  · obtain ⟨x,hx⟩ := nq
    have vac (y : V → Bool) (ya : ClauseSat y A) : ClauseSat y B := by
      by_contra no
      exact hl ⟨y,ya,no⟩
    by_cases hr : ∃b,need C D b
    · obtain ⟨b,hb⟩ := hr
      refine ⟨x,hx,!b x,fun y ya => Or.inl (vac y ya),?_⟩
      intro y yc
      by_cases yes : ClauseSat y D
      · exact Or.inl yes
      · exact Or.inr (by simpa using fixed R ⟨yc,yes⟩ hb x hx)
    · refine ⟨x,hx,false,fun y ya => Or.inl (vac y ya),?_⟩
      intro y yc
      apply Or.inl
      by_contra no
      exact hr ⟨y,yc,no⟩

def img (q : Finset V) (x : V) (s : Bool) (e : LinEq V) : Clause V :=
  if e.1=q then {(x,if e.2 then !s else s)} else ∅

private theorem disj (q : Finset V) (x : V) (s : Bool) : DisjointSigns (img q x s) := by
  intro f a one two
  by_cases eq : f=q
  · simp [img,eq,ClauseSat] at one two
    cases s <;> simp_all
  · simpa [img,eq,ClauseSat] using one

private theorem lifted (q : Finset V) (nq : q.card≠1) (x : V) (s b : Bool) (C : Clause V) (a : V → Bool) :
    ClauseSat a (imageC (img q x s) (out q b C)) ↔ ClauseSat a C ∨ a x=(if b then !s else s) := by
  have orig := imageAtom (img q x s) a (linOfClause C)
  rw [plainLift] at orig
  rw [imageAtom]
  constructor
  · rintro ⟨e,h,hit⟩
    rcases Finset.mem_insert.mp h with rfl|old
    · exact Or.inr (by simpa [atomImage,nq,img,ClauseSat] using hit)
    · exact Or.inl (orig.2 ⟨_,old,hit⟩)
  · rintro (old|hit)
    · obtain ⟨e,mem,val⟩ := orig.1 old
      exact ⟨_,Finset.mem_insert_of_mem mem,val⟩
    · exact ⟨_,Finset.mem_insert_self _ _,by simpa [atomImage,nq,img,ClauseSat] using hit⟩

theorem refund {F : Set (Clause V)} {π : List (LinClause V)}
    (A B C D : Clause V) (q : Finset V) (nq : q.Nonempty) (wide : q.card≠1)
    (log : Log (linOfClause '' F) [(linOfClause C,out q true D),(linOfClause A,out q false B)] π)
    (empty : (∅ : LinClause V)∈π) : ∃ρ, IsRefutation F ρ ∧ ρ.length+2≤π.length := by
  classical
  have ll := necessity q false A B (allValid log (linOfClause A,out q false B) (by simp))
  have rr := necessity q true C D (allValid log (linOfClause C,out q true D) (by simp))
  obtain ⟨x,_,s,left,right⟩ := selector nq ll rr
  let M := img q x s
  have wk : ∀p∈[(linOfClause C,out q true D),(linOfClause A,out q false B)],
      ∀a, ClauseSat a (imageC M p.1) → ClauseSat a (imageC M p.2) := by
    intro p mem a h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · apply (lifted q wide x s true D a).2
      simpa using right a (by simpa [M,plainLift] using h)
    · apply (lifted q wide x s false B a).2
      simpa using left a (by simpa [M,plainLift] using h)
  obtain ⟨ρ,der,len,tr⟩ := compile log (imageC M) (fun K _ => plainLift K M)
    (validRes M (disj q x s)) wk
  refine ⟨ρ,⟨der,?_⟩,by simpa using len⟩
  have last := tr ∅ empty
  rw [imageEmpty] at last
  rcases last with taut|⟨K,mem,subset⟩
  · exact False.elim (by simpa [ClauseSat] using taut (fun _ => false))
  · have eq : K=∅ := Finset.Subset.antisymm subset (Finset.empty_subset _)
    exact eq ▸ mem

end SignedPair
