import PEqualNP.Defs

namespace Grant1796044499.Price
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

def SatAll (R : Clause V) := ∀a,ClauseSat a R
def Track (ρ : List (Clause V)) (R : Clause V) := SatAll R ∨ ∃T∈ρ,T⊆R
private theorem up {C D : Clause V} {a : V→Bool} (cd : C⊆D) :
    ClauseSat a C → ClauseSat a D := fun ⟨l,hl,hit⟩=>⟨l,cd hl,hit⟩


private theorem credit {F : Set (Clause V)} {rho : List (Clause V)} (der : IsDerivation F rho)
    {C D R : Clause V} (left : Track rho C) (right : Track rho D)
    (semantic : ∀ a, ClauseSat a C → ClauseSat a D → ClauseSat a R) :
    ∃ σ, IsDerivation F σ ∧ σ.length≤rho.length+1 ∧ (∀T∈rho,T∈σ) ∧ Track σ R := by
  classical
  have keep (q : Track rho R) : ∃σ,IsDerivation F σ ∧ σ.length≤rho.length+1 ∧
      (∀T∈rho,T∈σ) ∧ Track σ R := ⟨rho,der,by omega,fun _ h=>h,q⟩
  by_cases t : SatAll R
  · exact keep (Or.inl t)
  have nt : ∃a,¬ClauseSat a R := by simpa [SatAll] using t
  rcases left with cfull|⟨A,am,asub⟩ <;> rcases right with dfull|⟨B,bm,bsub⟩
  · exact (t (fun a=>semantic a (cfull a) (dfull a))).elim
  · exact keep (Or.inr ⟨B,bm,ordinaryWeak nt (fun a h=>semantic a (cfull a) (up bsub h))⟩)
  · exact keep (Or.inr ⟨A,am,ordinaryWeak nt (fun a h=>semantic a (up asub h) (dfull a))⟩)
  · rcases ordinaryPair nt (fun a ha hb => semantic a (up asub ha) (up bsub hb)) with s|s|⟨T,sub,rr⟩
    · exact keep (Or.inr ⟨A,am,s⟩)
    · exact keep (Or.inr ⟨B,bm,s⟩)
    · have td : IsDerivation F (T::rho) := by
        rcases rr with rr|rr
        · exact .res der am bm rr
        · exact .res der bm am rr
      exact ⟨T::rho,td,by simp,fun a h=>List.mem_cons_of_mem _ h,Or.inr ⟨T,List.mem_cons_self,sub⟩⟩

def expand (R : Clause V) : List V → Clause V
  | [] => R
  | p::ps => insert (p,true) (expand R ps)

theorem plusSat (R : Clause V) (p : V) (s : Bool) (a : V → Bool) :
    ClauseSat a (insert (p,s) R) ↔ a p=s ∨ ClauseSat a R := by
  unfold ClauseSat
  constructor
  · rintro ⟨l,hl,hit⟩
    rcases Finset.mem_insert.mp hl with eq|old
    · subst l; exact Or.inl hit
    · exact Or.inr ⟨l,old,hit⟩
  · rintro (hit|⟨l,hl,hit⟩)
    · exact ⟨(p,s),Finset.mem_insert_self _ _,hit⟩
    · exact ⟨l,Finset.mem_insert_of_mem hl,hit⟩

theorem expandSat (R : Clause V) (ps : List V) (a : V → Bool) :
    ClauseSat a (expand R ps) ↔ ClauseSat a R ∨ ∃ p∈ps, a p=true := by
  induction ps with
  | nil => simp [expand]
  | cons p ps ih => rw [expand,plusSat,ih]; simp only [List.mem_cons]; grind

private theorem liftTrack {rho sigma : List (Clause V)} (inc : ∀T∈rho,T∈sigma)
    {C : Clause V} (src : Track rho C) : Track sigma C := by
  rcases src with h|⟨T,m,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨T,inc _ m,h⟩

private theorem weakenTrack {rho : List (Clause V)} {C R : Clause V}
    (ok : ∀ a, ClauseSat a C → ClauseSat a R) (source : Track rho C) : Track rho R := by
  classical
  by_cases t : SatAll R
  · exact Or.inl t
  have nt : ∃a,¬ClauseSat a R := by simpa [SatAll] using t
  rcases source with full|⟨T,m,sub⟩
  · exact False.elim (t (fun a => ok a (full a)))
  · exact Or.inr ⟨T,m,ordinaryWeak nt (fun a h => ok a (up sub h))⟩

theorem clearSites {F : Set (Clause V)} (R : Clause V) (ps : List V)
    {rho : List (Clause V)} (der : IsDerivation F rho)
    (head : Track rho (expand R ps))
    (guards : ∀ p∈ps, Track rho (insert (p,false) R)) :
    ∃ σ, IsDerivation F σ ∧ σ.length≤rho.length+ps.length ∧ (∀T∈rho,T∈σ) ∧ Track σ R := by
  induction ps generalizing rho with
  | nil => exact ⟨rho,der,by simp,fun _ h=>h,head⟩
  | cons p ps ih =>
    have g := guards p List.mem_cons_self
    have sem : ∀ a, ClauseSat a (expand R (p::ps)) → ClauseSat a (insert (p,false) R) →
        ClauseSat a (expand R ps) := by
      intro a a1 a2
      rcases (plusSat _ _ _ _).mp a1 with on|rest
      · rcases (plusSat _ _ _ _).mp a2 with off|sat
        · simp_all
        · exact (expandSat _ _ _).mpr (Or.inl sat)
      · exact rest
    obtain ⟨tau,td,tl,ti,th⟩ := credit der head g sem
    obtain ⟨sig,sd,sl,si,sh⟩ := ih td th (fun q hq => liftTrack ti (guards q (List.mem_cons_of_mem _ hq)))
    exact ⟨sig,sd,by simp; omega,fun a ha => si a (ti a ha),sh⟩


def signedExpand (R : Clause V) : List (Literal V) → Clause V
  | [] => R
  | p::ps => insert p (signedExpand R ps)

theorem signedSat (R : Clause V) (ps : List (Literal V)) (a : V → Bool) :
    ClauseSat a (signedExpand R ps) ↔ ClauseSat a R ∨ ∃ p∈ps, a p.1=p.2 := by
  induction ps with
  | nil => simp [signedExpand]
  | cons p ps ih => obtain ⟨p,b⟩ := p; rw [signedExpand,plusSat,ih]; simp only [List.mem_cons]; grind

theorem clearSigns {F : Set (Clause V)} (R : Clause V) (ps : List (Literal V))
    {rho : List (Clause V)} (der : IsDerivation F rho)
    (head : Track rho (signedExpand R ps))
    (guards : ∀ p∈ps, Track rho (insert (p.1,!p.2) R)) :
    ∃ σ, IsDerivation F σ ∧ σ.length≤rho.length+ps.length ∧ (∀T∈rho,T∈σ) ∧ Track σ R := by
  induction ps generalizing rho with
  | nil => exact ⟨rho,der,by simp,fun _ h=>h,head⟩
  | cons p ps ih =>
    obtain ⟨v,b⟩ := p
    have g : Track rho (insert (v,!b) R) := guards (v,b) List.mem_cons_self
    have sem : ∀ a, ClauseSat a (signedExpand R ((v,b)::ps)) → ClauseSat a (insert (v,!b) R) →
        ClauseSat a (signedExpand R ps) := by
      intro a a1 a2
      rcases (plusSat _ _ _ _).mp a1 with on|rest
      · rcases (plusSat _ _ _ _).mp a2 with off|sat
        · cases b <;> simp_all
        · exact (signedSat _ _ _).mpr (Or.inl sat)
      · exact rest
    obtain ⟨tau,td,tl,ti,th⟩ := credit der head g sem
    obtain ⟨sig,sd,sl,si,sh⟩ := ih td th (fun q hq => liftTrack ti (guards q (List.mem_cons_of_mem _ hq)))
    exact ⟨sig,sd,by simp; omega,fun a ha => si a (ti a ha),sh⟩



def negLit (a : Literal V) : Literal V := (a.1,!a.2)

theorem billAll {F : Set (Clause V)} (R : Clause V) (ps qs : List (Literal V))
    {rho : List (Clause V)} (der : IsDerivation F rho)
    (a : Track rho (signedExpand R ps)) (b : Track rho (signedExpand R qs))
    (conflict : ∀ p∈ps, ∀ q∈qs, Track rho ({negLit p,negLit q} : Clause V)) :
    ∃ σ, IsDerivation F σ ∧ σ.length ≤ rho.length + (ps.length+1)*qs.length ∧
      (∀ T∈rho,T∈σ) ∧ Track σ R := by
  classical
  have todo (ls : List (Literal V)) (sub : ∀ q∈ls,q∈qs) :
      ∃ σ, IsDerivation F σ ∧ σ.length ≤ rho.length + ps.length*ls.length ∧
        (∀ T∈rho,T∈σ) ∧ ∀ q∈ls, Track σ (insert (negLit q) R) := by
    induction ls with
    | nil => exact ⟨rho,der,by simp,fun _ h => h,by simp⟩
    | cons q ls ih =>
      obtain ⟨tau,td,tl,ti,done⟩ := ih (fun w hw => sub w (List.mem_cons_of_mem _ hw))
      let T := insert (negLit q) R
      have enlarge : Track tau (signedExpand T ps) := by
        refine weakenTrack ?_ (liftTrack ti a)
        intro board sat
        rw [signedSat] at sat ⊢
        rcases sat with rs|h
        · exact Or.inl ((plusSat R q.1 (!q.2) board).mpr (Or.inr rs))
        · exact Or.inr h
      have localFees (p : Literal V) (hp : p∈ps) : Track tau (insert (negLit p) T) := by
        refine weakenTrack ?_ (liftTrack ti (conflict p hp q (sub q List.mem_cons_self)))
        rintro board ⟨w,hw,on⟩
        exact ⟨w, by simpa [T,Finset.mem_insert,Finset.mem_singleton] using
          (show w=negLit p ∨ w=negLit q ∨ w∈R by
            rcases Finset.mem_insert.mp hw with e | z
            · exact Or.inl e
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp z))),on⟩
      obtain ⟨sig,sd,sl,si,ready⟩ := clearSigns T ps td enlarge localFees
      refine ⟨sig,sd,?_,fun k hk => si k (ti k hk),?_⟩
      · simp only [List.length_cons,Nat.mul_succ]
        omega
      · intro u hu
        rcases List.mem_cons.mp hu with eq|old
        · exact eq.symm ▸ ready
        · exact liftTrack si (done u old)
  obtain ⟨tau,td,tl,ti,ready⟩ := todo qs (fun _ h => h)
  obtain ⟨sig,sd,sl,si,fin⟩ := clearSigns R qs td (liftTrack ti b) ready
  refine ⟨sig,sd,?_,fun k hk => si k (ti k hk),fin⟩
  rw [Nat.add_mul, Nat.one_mul]
  omega


def billedStep {V : Type} [DecidableEq V] (F : Set (Clause V))
    (bank : List (Clause V)) (m : LinClause V → Clause V) (A B C : LinClause V) (k : Nat) :=
    ∀ {rho : List (Clause V)}, IsDerivation F rho → (∀ u∈bank, u∈rho) →
      Track rho (m A) → Track rho (m B) →
      ∃ sig, IsDerivation F sig ∧ sig.length≤rho.length+k ∧ (∀ u∈rho,u∈sig) ∧ Track sig (m C)

inductive Ledger (F : Set (Clause V)) (bank : List (Clause V)) (m : LinClause V → Clause V) :
    Nat → Nat → Nat → List (LinClause V) → Prop where
  | nil : Ledger F bank m 0 0 0 []
  | raw {r w c π A} : Ledger F bank m r w c π → A∈F → m (linOfClause A)=A →
      A∈bank → Ledger F bank m (r+1) w c (linOfClause A::π)
  | weak {r w c π A B} : Ledger F bank m r w c π → A∈π →
      (∀ t, LinClauseSat t A → LinClauseSat t B) →
      (∀ t, ClauseSat t (m A) → ClauseSat t (m B)) →
      Ledger F bank m r (w+1) c (B::π)
  | res {r w c π A B C k} : Ledger F bank m r w c π → A∈π → B∈π →
      IsLinResolvent A B C → billedStep F bank m A B C k →
      Ledger F bank m r w (c+k) (C::π)

theorem physical {F : Set (Clause V)} {bank m r w c π}
    (h : Ledger F bank m r w c π) (ready : IsDerivation F bank) :
    ∃ sig, IsDerivation F sig ∧ sig.length≤bank.length+c ∧ (∀u∈bank,u∈sig) ∧
      ∀A∈π,Track sig (m A) := by
  induction h with
  | nil => exact ⟨bank,ready,by simp,fun _ h=>h,by simp⟩
  | @raw r w c π A _ ax eq mem ih =>
    obtain ⟨sig,sd,sz,inc,all⟩ := ih
    refine ⟨sig,sd,sz,inc,?_⟩
    intro P hP
    rcases List.mem_cons.mp hP with e|old
    · subst P
      rw [eq]
      exact Or.inr ⟨A,inc A mem,fun _ h => h⟩
    · exact all _ old
  | @weak r w c π A B _ source _ weak ih =>
    obtain ⟨sig,sd,sz,inc,all⟩ := ih
    refine ⟨sig,sd,sz,inc,?_⟩
    intro P hP
    rcases List.mem_cons.mp hP with eq|old
    · exact eq.symm ▸ weakenTrack weak (all A source)
    · exact all _ old
  | @res r w c π A B C k _ ax bx _ paid ih =>
    obtain ⟨tau,td,tl,ti,all⟩ := ih
    obtain ⟨sig,sd,sl,si,on⟩ := paid td ti (all A ax) (all B bx)
    refine ⟨sig,sd,by omega,fun u hu => si u (ti u hu),?_⟩
    intro P hP
    rcases List.mem_cons.mp hP with eq|old
    · exact eq.symm ▸ on
    · exact liftTrack si (all _ old)

theorem direct {F : Set (Clause V)} {bank m A B C}
    (sat : ∀ t, ClauseSat t (m A) → ClauseSat t (m B) → ClauseSat t (m C)) :
    billedStep F bank m A B C 1 := by
  intro rho der inc a b
  exact credit der a b sat

theorem cross {F : Set (Clause V)} {bank m A B C} (ps qs : List (Literal V))
    (left : ∀ t, ClauseSat t (m A) → ClauseSat t (signedExpand (m C) ps))
    (right : ∀ t, ClauseSat t (m B) → ClauseSat t (signedExpand (m C) qs))
    (conflict : ∀ p∈ps,∀ q∈qs,Track bank ({negLit p,negLit q} : Clause V)) :
    billedStep F bank m A B C ((ps.length+1)*qs.length) := by
  intro rho der inc a b
  exact billAll _ ps qs der (weakenTrack left a) (weakenTrack right b)
    (fun p hp q hq => liftTrack inc (conflict p hp q hq))

theorem terminal {F : Set (Clause V)} {bank m r w c π floor}
    (walk : Ledger F bank m r w c π) (pre : IsDerivation F bank)
    (finish : (∅ : LinClause V)∈π) (zero : m ∅=∅)
    (lower : ∀ ls,IsRefutation F ls → floor≤ls.length) :
    floor≤bank.length+c := by
  obtain ⟨sig,sd,sl,_,all⟩ := physical walk pre
  have tr := all _ finish
  rw [zero] at tr
  have emp : (∅ : Clause V)∈sig := by
    rcases tr with t|⟨D,hd,sub⟩
    · exact False.elim (by simpa [ClauseSat] using t (fun _=>false))
    · have eq : D=∅ := Finset.Subset.antisymm sub (Finset.empty_subset _)
      exact eq ▸ hd
  exact (lower sig ⟨sd,emp⟩).trans sl

theorem targetBill (weak both binaries size : Nat) (total : size=45+weak+binaries)
    (bound : 110≤45+binaries+2*both) (cap : size≤106) : weak+4≤2*both := by omega
end Grant1796044499.Price
