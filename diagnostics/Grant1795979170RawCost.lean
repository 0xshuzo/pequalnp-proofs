import PEqualNP.Outside.L_pcx_162

namespace PEqualNP.Outside.L_pcx_119_compile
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

end PEqualNP.Outside.L_pcx_119_compile
namespace PEqualNP.Outside.L_pcx_119_image
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_119_compile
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

def AllEarlier (W : List (LinClause V × LinClause V)) (C : LinClause V) :=
  ∀q∈extras C,∃a∈W,q∈extras a.2

inductive Ordered : List (LinClause V × LinClause V)→Prop where
| nil : Ordered []
| cons {P D W} : Ordered W → AllEarlier W P → Ordered ((P,D)::W)

theorem history {F : Set (Clause V)} {W π} (h : Log (linOfClause '' F) W π) :
    Ordered W ∧ ∀C∈π,AllEarlier W C := by
  induction h with
  | nil => exact ⟨.nil,by simp⟩
  | ax _ ax ih =>
    refine ⟨ih.1,?_⟩
    intro C hc
    rcases List.mem_cons.mp hc with rfl|old
    · obtain ⟨A,_,rfl⟩:=ax
      intro q hq
      obtain ⟨mem,non⟩:=Finset.mem_filter.mp hq
      obtain ⟨l,_,rfl⟩:=Finset.mem_image.mp mem
      simp at non
    · exact ih.2 _ old
  | res _ cm dm rr ih =>
    refine ⟨ih.1,?_⟩
    intro A ha
    rcases List.mem_cons.mp ha with rfl|old
    · obtain ⟨f,_,_,rfl⟩:=rr
      intro q hq
      obtain ⟨mem,non⟩:=Finset.mem_filter.mp hq
      rcases Finset.mem_union.mp mem with l|r
      · exact ih.2 _ cm q (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase l,non⟩)
      · exact ih.2 _ dm q (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase r,non⟩)
    · exact ih.2 _ old
  | weak _ cm _ ih =>
    refine ⟨.cons ih.1 (ih.2 _ cm),?_⟩
    intro A ha q hq
    rcases List.mem_cons.mp ha with rfl|old
    · exact ⟨_,List.mem_cons_self,hq⟩
    · obtain ⟨a,am,aq⟩:=ih.2 _ old q hq
      exact ⟨a,List.mem_cons_of_mem _ am,aq⟩

end PEqualNP.Outside.L_pcx_119_image

namespace PEqualNP.Outside.L_pcx_119_analysis
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def Exception (P A : Clause V) (x : V→Bool) := ClauseSat x P ∧ ¬ClauseSat x A

def flip (x : V→Bool) (v : V) (i : V) := if i=v then !(x i) else x i

theorem opposite {x : V→Bool} {f : Finset V} {v : V} (hv : v∈f) (b : Bool) :
    LinEqSat (flip x v) (f,b) ↔ ¬LinEqSat x (f,b) := by
  let S := (f.erase v).filter (fun i=>x i=true)
  have nv : v∉S := by simp [S]
  have h0 : f.filter (fun i=>x i=true) = (if x v then insert v S else S) := by
    ext i
    by_cases he : i=v
    · subst i
      cases hx : x v <;> simp [hx,hv,S]
    · cases hx : x v <;> simp [hx,S,he]
  have h1 : f.filter (fun i=>flip x v i=true) = (if x v then S else insert v S) := by
    ext i
    by_cases he : i=v
    · subst i
      cases hx : x v <;> simp [hx,hv,S,flip]
    · cases hx : x v <;> simp [hx,S,he,flip]
  unfold LinEqSat
  change (Odd (f.filter (fun i=>flip x v i=true)).card ↔ b=true) ↔
    ¬(Odd (f.filter (fun i=>x i=true)).card ↔ b=true)
  rw [h0,h1]
  cases xx : x v <;> cases b <;> simp [xx,Finset.card_insert_of_notMem nv,Nat.odd_iff] <;> omega

private theorem flippedValue {x y : V→Bool} {v : V} (ne : x v≠y v) : flip x v v=y v := by
  unfold flip
  cases hx:x v <;> cases hy:y v <;> simp_all

private theorem guard {A : Clause V} {x y : V→Bool} {v : V} (ne : x v≠y v)
    (hx : ¬ClauseSat x A) (hy : ¬ClauseSat y A) : ¬ClauseSat (flip x v) A := by
  rintro ⟨l,hl,lit⟩
  by_cases eq : l.1=v
  · have haveY : y l.1=l.2 := by rwa [eq,flippedValue ne,←eq] at lit
    exact hy ⟨l,hl,haveY⟩
  · exact hx ⟨l,hl,by simpa [flip,eq] using lit⟩

theorem exceptionCoordinate {P A : Clause V} {f : Finset V} {b : Bool}
    (side : ∀x,Exception P A x → LinEqSat x (f,b)) {v : V} (hv : v∈f)
    {x y : V→Bool} (hx : Exception P A x) (hy : Exception P A y) : x v=y v := by
  by_contra ne
  have failure {a d : V→Bool} (ha : Exception P A a) (hd : Exception P A d)
      (dif : a v≠d v) : ¬ClauseSat (flip a v) P := by
    intro wins
    exact ((opposite hv b).1 (side _ ⟨wins,guard dif ha.2 hd.2⟩)) (side _ ha)
  have fx := failure hx hy ne
  have fy := failure hy hx (Ne.symm ne)
  obtain ⟨l,hl,lit⟩ := hy.1
  have same : l.1=v := by
    by_contra nn
    exact fy ⟨l,hl,by simpa [flip,nn] using lit⟩
  exact fx ⟨l,hl,by rw [same,flippedValue ne,←same];exact lit⟩

def RawTest (t : (V→Bool)→Bool) :=
  (∃ b : Bool,t=fun _=>b) ∨ ∃(v : V)(b : Bool),t=fun x=>decide (x v=b)

theorem separator {P A Q B : Clause V} {f : Finset V}
    (left : ∀x,Exception P A x → LinEqSat x (f,false))
    (right : ∀x,Exception Q B x → LinEqSat x (f,true)) :
    ∃t : (V→Bool)→Bool, RawTest t ∧
      (∀x,Exception P A x → t x=false) ∧ ∀x,Exception Q B x → t x=true := by
  classical
  by_cases l : ∃x,Exception P A x
  · obtain ⟨a,ha⟩:=l
    by_cases r : ∃x,Exception Q B x
    · obtain ⟨d,hd⟩:=r
      have diff : ∃v∈f,a v≠d v := by
        by_contra! eq
        have fs : f.filter (fun i=>a i=true)=f.filter (fun i=>d i=true) := by
          ext i
          by_cases hi : i∈f
          · simp [hi,eq i hi]
          · simp [hi]
        have h0:=left a ha
        have h1:=right d hd
        unfold LinEqSat at h0 h1
        simp only [Bool.false_eq_true,iff_false,iff_true] at h0 h1
        exact h0 (fs ▸ h1)
      obtain ⟨v,hv,ne⟩:=diff
      refine ⟨fun x=>decide (x v=d v),Or.inr ⟨v,d v,rfl⟩,?_,?_⟩
      · intro x hx
        simp [exceptionCoordinate left hv hx ha,ne]
      · intro x hx
        simp [exceptionCoordinate right hv hx hd]
    · exact ⟨fun _=>false,Or.inl ⟨false,rfl⟩,fun _ _=>rfl,fun x hx=>False.elim (r ⟨x,hx⟩)⟩
  · exact ⟨fun _=>true,Or.inl ⟨true,rfl⟩,fun x hx=>False.elim (l ⟨x,hx⟩),fun _ _=>rfl⟩

end PEqualNP.Outside.L_pcx_119_analysis
namespace PEqualNP.Outside.L_pcx_178.EvenRaw
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

theorem pairWitness (u v : V) (f : Finset V) (hs : f.card≠1) :
    ∃ x : V→Bool, x u=true ∧ x v=true ∧ LinEqSat x (f,false) := by
  classical
  by_cases ho : Odd f.card
  · have large : 3 ≤ f.card := by
      rw [Nat.odd_iff] at ho
      omega
    obtain ⟨z,hz,zu,zv⟩ : ∃ z∈f, z≠u ∧ z≠v := by
      by_contra! no
      have sb : f ⊆ {u,v} := by
        intro i hi
        by_cases eq : i=u
        · simp [eq]
        · simp [no i hi eq]
      have hh := Finset.card_le_card sb
      have bound : ({u,v} : Finset V).card≤2 := (Finset.card_insert_le _ _).trans (by simp)
      omega
    let x : V→Bool := fun i => decide (i≠z)
    have eq : f.filter (fun i=>x i=true)=f.erase z := by
      ext i
      simp [x,Finset.mem_erase,and_comm]
    have he : ¬ Odd (f.erase z).card := by
      rw [Finset.card_erase_of_mem hz,Nat.odd_iff]
      rw [Nat.odd_iff] at ho
      omega
    exact ⟨x,by simp [x,Ne.symm zu],by simp [x,Ne.symm zv],by simp [LinEqSat,eq,he]⟩
  · exact ⟨fun _=>true,rfl,rfl,by simpa [LinEqSat] using ho⟩

theorem rawFault {m n : Nat} {A : Clause (Fin m×Fin n)} (hA : A∈PHP m n)
    {f : Finset (Fin m×Fin n)} (hs : f.card≠1) :
    ∃x, ¬ClauseSat x A ∧ LinEqSat x (f,false) := by
  rcases hA with ⟨r,rfl⟩|⟨r,s,h,_,rfl⟩
  · refine ⟨fun _=>false,?_,by simp [LinEqSat]⟩
    rintro ⟨l,hl,bit⟩
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hl
    cases bit
  · obtain ⟨x,hr,hs',eq⟩ := pairWitness (r,h) (s,h) f hs
    refine ⟨x,?_,eq⟩
    rintro ⟨l,hl,bit⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl
    · simp [hr] at bit
    · simp [hs'] at bit

theorem oriented {m n : Nat} {A : Clause (Fin m×Fin n)} (hA : A∈PHP m n)
    {D : LinClause (Fin m×Fin n)} (forces : ∀x,LinClauseSat x D → ClauseSat x A)
    {q : LinEq (Fin m×Fin n)} (hq : q∈D) (hs : q.1.card≠1) : q.2=true := by
  obtain ⟨f,b⟩ := q
  cases b with
  | true => rfl
  | false =>
    obtain ⟨x,bad,on⟩ := rawFault hA hs
    exact False.elim (bad (forces x ⟨_,hq,on⟩))
end PEqualNP.Outside.L_pcx_178.EvenRaw
namespace PEqualNP.Outside.L_pcx_178.Faith
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_119_compile PEqualNP.Outside.L_pcx_119_image
open PEqualNP.Outside.L_pcx_119_analysis PEqualNP.Outside.L_pcx_178.EvenRaw
abbrev V := Fin 5 × Fin 4
def vars (A : Clause V) := A.image Prod.fst

theorem contained {A : Clause V} {D : LinClause V}
    (raw : A∈PHP 5 4) (forces : ∀x,LinClauseSat x D → ClauseSat x A)
    {q : LinEq V} (mem : q∈D) (hs : q.1.card≠1) : q.1 ⊆ vars A := by
  classical
  obtain ⟨f,b⟩ := q
  obtain ⟨x,bad,_⟩ := rawFault raw hs
  intro i hi
  by_contra outside
  have bad' : ¬ClauseSat (flip x i) A := by
    rintro ⟨l,hl,on⟩
    have ne : l.1≠i := by
      rintro rfl
      exact outside (Finset.mem_image.mpr ⟨l,hl,rfl⟩)
    exact bad ⟨l,hl,by simpa [flip,ne] using on⟩
  have no : ¬LinEqSat x (f,b) := fun h=>bad (forces x ⟨_,mem,h⟩)
  exact bad' (forces _ ⟨_,mem,(opposite hi b).2 no⟩)

def M (pick : Finset V→Clause V) (q : LinEq V) : Clause V :=
  if 2≤q.1.card ∧ q.2=true then pick q.1 else ∅

theorem good (pick : Finset V→Clause V) : DisjointSigns (M pick) := by
  intro f x hf
  simp [M,ClauseSat] at hf

theorem rawImage (pick : Finset V→Clause V)
    (pickOk : ∀ A∈PHP 5 4, ∀ f, 2≤f.card → f⊆vars A → pick f=A)
    {A : Clause V} (raw : A∈PHP 5 4) {D : LinClause V}
    (same : ∀x, LinClauseSat x D ↔ ClauseSat x A) (x : V→Bool) :
    ClauseSat x (imageC (M pick) D) ↔ LinClauseSat x D := by
  classical
  have forces := fun z => (same z).mp
  have collect (q : LinEq V) (mem : q∈extras D) :
      q.2=true ∧ q.1 ⊆ vars A := by
    obtain ⟨hd,hm⟩ := Finset.mem_filter.mp mem
    exact ⟨oriented raw forces hd hm,contained raw forces hd hm⟩
  rw [imageParts]
  constructor
  · rintro (hp|⟨q,hq,hv⟩)
    · exact (realParts _ _).mpr (Or.inl hp)
    · obtain ⟨sign,sub⟩ := collect q hq
      by_cases many : 2≤q.1.card
      · apply (same _).mpr
        simpa [M,sign,many,pickOk _ raw _ many sub] using hv
      · exact False.elim (by simpa [M,many,ClauseSat] using hv)
  · intro h
    rcases (realParts _ _).mp h with plain|⟨q,hq,on⟩
    · exact Or.inl plain
    · obtain ⟨sign,sub⟩ := collect q hq
      have many : 2≤q.1.card := by
        have ne : q.1.card≠1 := (Finset.mem_filter.mp hq).2
        by_contra! small
        have zero : q.1.card=0 := by omega
        have eq : q.1=∅ := Finset.card_eq_zero.mp zero
        simpa [LinEqSat,eq,sign] using on
      exact Or.inr ⟨q,hq,by simpa [M,sign,many,pickOk _ raw _ many sub] using (same _).mp h⟩
end PEqualNP.Outside.L_pcx_178.Faith
namespace PEqualNP.Outside.L_pcx_178.Faith
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_119_compile PEqualNP.Outside.L_pcx_119_image
def row (i : Fin 5) : Clause V :=
  Finset.univ.image (fun j : Fin 4=>((i,j),true))
def value (u v : V) : Clause V :=
  if u.1=v.1 then row u.1 else {(u,false),(v,false)}

theorem rowVar {i : Fin 5} {z : V} (h : z∈vars (row i)) : z.1=i := by
  obtain ⟨l,mem,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
  rfl

theorem pairDetermines {A : Clause V} (raw : A∈PHP 5 4) {u v : V}
    (ne : u≠v) (hu : u∈vars A) (hv : v∈vars A) : value u v = A := by
  rcases raw with ⟨i,rfl⟩|⟨i,j,h,ij,rfl⟩
  · have a := rowVar hu
    have b := rowVar hv
    simp [value,a,b,row]
  · simp only [vars,Finset.image_insert,Finset.image_singleton,Finset.mem_insert,
       Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact False.elim (ne rfl)
    · simp [value,ij]
    · simp [value,Ne.symm ij,Finset.pair_comm]
    · exact False.elim (ne rfl)

theorem uniqueRaw {A B : Clause V} (ha : A∈PHP 5 4) (hb : B∈PHP 5 4)
    {f : Finset V} (many : 2≤f.card) (sa : f⊆vars A) (sb : f⊆vars B) : A=B := by
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<f.card by omega)
  obtain ⟨v,hv,ne⟩ : ∃v∈f,v≠u := by
    by_contra! no
    have sub : f⊆{u} := fun v hv=>Finset.mem_singleton.mpr (no v hv)
    have small := Finset.card_le_card sub
    simp only [Finset.card_singleton] at small
    omega
  exact (pairDetermines ha ne (sa hv) (sa hu)).symm.trans (pairDetermines hb ne (sb hv) (sb hu))

noncomputable def owner (f : Finset V) : Clause V := by
  classical
  exact if h : ∃A∈PHP 5 4,f⊆vars A then h.choose else ∅

theorem ownerOk (A : Clause V) (ha : A∈PHP 5 4) (f : Finset V)
    (many : 2≤f.card) (sub : f⊆vars A) : owner f=A := by
  classical
  have h : ∃B∈PHP 5 4,f⊆vars B := ⟨A,ha,sub⟩
  rw [owner,dif_pos h]
  exact uniqueRaw h.choose_spec.1 ha many h.choose_spec.2 sub

def endpoint (C : LinClause V) : Prop :=
  extras C=∅ ∨ ∃A∈PHP 5 4,∀x,LinClauseSat x C ↔ ClauseSat x A

theorem faithful {C : LinClause V} (ep : endpoint C) (x : V→Bool) :
    ClauseSat x (imageC (M owner) C) ↔ LinClauseSat x C := by
  rcases ep with ez|⟨A,ha,same⟩
  · rw [imageParts,realParts]
    simp [Real,ez]
  · exact rawImage _ ownerOk ha same _

theorem realW {F : Set (LinClause V)} {W π} (h : Log F W π) :
    ∀p∈W,RealWeak p.1 p.2 := by
  induction h with
  | nil => simp
  | ax _ _ ih => exact ih
  | res _ _ _ _ ih => exact ih
  | weak _ _ wk ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|old
    · exact wk
    · exact ih _ old

theorem physical {W π} (h : Log (linOfClause '' PHP 5 4) W π)
    (terminal : (∅ : LinClause V)∈π) (all : ∀w∈W,endpoint w.1 ∧ endpoint w.2) :
    110+W.length≤π.length := by
  have valid : ∀w∈W,ImageWeak (M owner) w.1 w.2 := by
    intro w hw x hx
    exact (faithful (all w hw).2 x).mpr (realW h w hw x ((faithful (all w hw).1 x).mp hx))
  obtain ⟨ρ,der,len,track⟩ := compile h (imageC (M owner)) (fun A _=>plainLift A _)
    (validRes _ (good owner)) valid
  have ref : IsRefutation (PHP 5 4) ρ := by
    refine ⟨der,?_⟩
    have tr:=track ∅ terminal
    rw [imageEmpty] at tr
    rcases tr with t|⟨C,mem,sub⟩
    · exact False.elim (by simpa [ClauseSat] using t (fun _=>false))
    · have eq : C=∅ := Finset.Subset.antisymm sub (Finset.empty_subset _)
      exact eq ▸ mem
  have min : 110≤ρ.length := by
    by_contra! bad
    exact PEqualNP.Outside.L_pcx_162 ⟨ρ,ref,by omega⟩
  omega
end PEqualNP.Outside.L_pcx_178.Faith
