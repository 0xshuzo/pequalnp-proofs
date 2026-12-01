import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_subsumption
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

/-- At each marked line a syntactically stronger clause is already available. -/
inductive Marked (F : Set (LinClause V)) : List (LinClause V) → ℕ → Prop
  | start : Marked F [] 0
  | ax {pi n C} : Marked F pi n → C∈F → Marked F (C::pi) n
  | res {pi n C D R} : Marked F pi n → C∈pi → D∈pi →
      IsLinResolvent C D R → Marked F (R::pi) n
  | weak {pi n C D} : Marked F pi n → C∈pi →
      (∀ a, LinClauseSat a C → LinClauseSat a D) → Marked F (D::pi) n
  | sub {pi n C D} : Marked F pi n → C∈pi → C⊆D → Marked F (D::pi) (n+1)

theorem shrink_res {C D R C' D' : LinClause V} (hr : IsLinResolvent C D R)
    (hc : C'⊆C) (hd : D'⊆D) :
    C'⊆R ∨ D'⊆R ∨ ∃ T, IsLinResolvent C' D' T ∧ T⊆R := by
  obtain ⟨f,_,_,rfl⟩ := hr
  by_cases a : (f,false)∈C'
  · by_cases b : (f,true)∈D'
    · right;right
      refine ⟨_,⟨f,a,b,rfl⟩,?_⟩
      intro q m
      rcases Finset.mem_union.mp m with ml | mr
      · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ml
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hc mem⟩)
      · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp mr
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hd mem⟩)
    · right;left;intro q mq
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun eq => b (eq ▸ mq),hd mq⟩)
  · left;intro q mq
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun eq => a (eq ▸ mq),hc mq⟩)

structure Reduced (F : Set (LinClause V)) (pi rho : List (LinClause V)) (n : ℕ) : Prop where
  deriv : IsLinDerivation F rho
  bound : rho.length+n≤pi.length
  cover : ∀ C∈pi, ∃ t∈rho, t⊆C

theorem retain {F : Set (LinClause V)} {pi rho n C T} (r : Reduced F pi rho n)
    (newLine : IsLinDerivation F (T::rho)) (sub : T⊆C) : Reduced F (C::pi) (T::rho) n := by
  refine ⟨newLine,by have := r.bound;simp only [List.length_cons];omega,?_⟩
  intro u m
  rcases List.mem_cons.mp m with rfl | inOld
  · exact ⟨_,List.mem_cons_self,sub⟩
  · obtain ⟨v,mv,sv⟩ := r.cover _ inOld
    exact ⟨_,List.mem_cons_of_mem _ mv,sv⟩

theorem skipLine {F : Set (LinClause V)} {pi rho n C T n'} (r : Reduced F pi rho n)
    (mem : T∈rho) (sub : T⊆C) (bound : rho.length+n'≤(C::pi).length) :
    Reduced F (C::pi) rho n' := by
  refine ⟨r.deriv,bound,?_⟩
  intro u m
  rcases List.mem_cons.mp m with rfl | inOld
  · exact ⟨_,mem,sub⟩
  · exact r.cover _ inOld

theorem reduce {F : Set (LinClause V)} {pi n} (d : Marked F pi n) :
    ∃ rho, Reduced F pi rho n := by
  induction d with
  | start => exact ⟨[],.mk .nil (by simp) (by simp)⟩
  | ax _ rule ih =>
    obtain ⟨rho,r⟩ := ih
    exact ⟨_,retain r (.ax r.deriv rule) (Finset.Subset.refl _)⟩
  | weak _ m w ih =>
    obtain ⟨rho,r⟩ := ih
    obtain ⟨t,mt,sub⟩ := r.cover _ m
    exact ⟨_,retain r (.weak r.deriv mt (fun a ⟨v,mv,sv⟩ => w a ⟨v,sub mv,sv⟩)) (Finset.Subset.refl _)⟩
  | sub _ m incl ih =>
    obtain ⟨rho,r⟩ := ih
    obtain ⟨t,mt,sub⟩ := r.cover _ m
    exact ⟨_,skipLine r mt (sub.trans incl) (by have := r.bound;simp only [List.length_cons];omega)⟩
  | res _ a b hr ih =>
    obtain ⟨rho,r⟩ := ih
    obtain ⟨x,mx,hx⟩ := r.cover _ a
    obtain ⟨y,my,hy⟩ := r.cover _ b
    rcases shrink_res hr hx hy with sx | sy | ⟨t,rt,st⟩
    · exact ⟨_,skipLine r mx sx (by have := r.bound;simp only [List.length_cons];omega)⟩
    · exact ⟨_,skipLine r my sy (by have := r.bound;simp only [List.length_cons];omega)⟩
    · exact ⟨_,retain r (.res r.deriv mx my rt) st⟩

theorem shortest_has_no_redundant_line (F : Set (LinClause V)) {pi n} (d : Marked F pi n)
    (root : (∅ : LinClause V)∈pi)
    (shortest : ∀ rho, IsLinDerivation F rho → (∅ : LinClause V)∈rho → pi.length≤rho.length) :
    n=0 := by
  obtain ⟨rho,r⟩ := reduce d
  obtain ⟨t,mt,sub⟩ := r.cover _ root
  have eq : t=∅ := Finset.Subset.antisymm sub (Finset.empty_subset _)
  have := shortest rho r.deriv (eq ▸ mt)
  have := r.bound
  omega


def singletonForms (C : LinClause V) : Prop :=
  ∀ e∈C, ∃ v : V, e.1={v}

theorem singleton_sat (a : V → Bool) (v : V) (s : Bool) :
    LinEqSat a ({v},s) ↔ a v=s := by
  cases h : a v <;> cases s <;> simp [LinEqSat,Finset.filter_singleton,h]

theorem ordinary_weak_subset {C D : LinClause V}
    (sc : singletonForms C) (sd : singletonForms D)
    (useful : ∃ a : V → Bool, ¬LinClauseSat a D)
    (imp : ∀ a, LinClauseSat a C → LinClauseSat a D) : C⊆D := by
  classical
  obtain ⟨a,miss⟩ := useful
  intro e he
  obtain ⟨f,s⟩ := e
  obtain ⟨v,hv⟩ := sc (f,s) he
  change f={v} at hv
  subst f
  let a' : V → Bool := fun u => if u=v then s else a u
  have hc : LinClauseSat a' C :=
    ⟨({v},s),he,(singleton_sat a' v s).mpr (by simp [a'])⟩
  obtain ⟨⟨g,b⟩,mem,sat⟩ := imp a' hc
  obtain ⟨u,hu⟩ := sd (g,b) mem
  change g={u} at hu
  subst g
  have val := (singleton_sat a' u b).mp sat
  by_cases eq : u=v
  · subst u
    have sb : s=b := by simpa [a'] using val
    rw [← sb] at mem
    exact mem
  · have ab : a u=b := by simpa [a',eq] using val
    exact (miss ⟨({u},b),mem,(singleton_sat a u b).mpr ab⟩).elim

/-- Count the useful semantic weakenings whose premise and conclusion contain
only ordinary literals. All other well-formed inferences remain available. -/
inductive CountOrdinaryWeak (F : Set (LinClause V)) : List (LinClause V) → ℕ → Prop
  | start : CountOrdinaryWeak F [] 0
  | ax {pi n C} : CountOrdinaryWeak F pi n → C∈F → CountOrdinaryWeak F (C::pi) n
  | res {pi n C D R} : CountOrdinaryWeak F pi n → C∈pi → D∈pi →
      IsLinResolvent C D R → CountOrdinaryWeak F (R::pi) n
  | weak {pi n C D} : CountOrdinaryWeak F pi n → C∈pi →
      (∀ a, LinClauseSat a C → LinClauseSat a D) → CountOrdinaryWeak F (D::pi) n
  | counted {pi n C D} : CountOrdinaryWeak F pi n → C∈pi →
      (∀ a, LinClauseSat a C → LinClauseSat a D) →
      singletonForms C → singletonForms D → (∃ a : V → Bool, ¬LinClauseSat a D) →
      CountOrdinaryWeak F (D::pi) (n+1)

theorem CountOrdinaryWeak.toMarked {F : Set (LinClause V)} {pi n} (d : CountOrdinaryWeak F pi n) :
    Marked F pi n := by
  induction d with
  | start => exact .start
  | ax _ rule ih => exact .ax ih rule
  | res _ a b r ih => exact .res ih a b r
  | weak _ m w ih => exact .weak ih m w
  | counted _ m w sc sd useful ih => exact .sub ih m (ordinary_weak_subset sc sd useful w)

theorem shortest_has_no_ordinary_weakening (F : Set (LinClause V)) {pi n}
    (d : CountOrdinaryWeak F pi n) (root : (∅ : LinClause V)∈pi)
    (shortest : ∀ rho, IsLinDerivation F rho → (∅ : LinClause V)∈rho → pi.length≤rho.length) :
    n=0 := shortest_has_no_redundant_line F d.toMarked root shortest

/-- A projected trace of ordinary clauses. Each projected binary step may
produce a superset of an exact resolvent; semantic weakenings are counted. -/
inductive Projected (F : Set (LinClause V)) : List (LinClause V) → ℕ → Prop
  | start : Projected F [] 0
  | ax {pi n C} : Projected F pi n → C∈F → Projected F (C::pi) n
  | res {pi n C D T R} : Projected F pi n → C∈pi → D∈pi →
      IsLinResolvent C D T → T⊆R → Projected F (R::pi) n
  | weak {pi n C D} : Projected F pi n → C∈pi →
      (∀ a,LinClauseSat a C → LinClauseSat a D) → Projected F (D::pi) (n+1)

def falsifiable (C : LinClause V) : Prop := ∃ a : V → Bool, ¬LinClauseSat a C

theorem sat_mono {C D : LinClause V} (sub : C⊆D) (a : V → Bool) :
    LinClauseSat a C → LinClauseSat a D :=
  fun ⟨q,m,s⟩ => ⟨q,sub m,s⟩

theorem resolve_sound {C D T : LinClause V} (r : IsLinResolvent C D T)
    (a : V → Bool) (hc : LinClauseSat a C) (hd : LinClauseSat a D) : LinClauseSat a T := by
  obtain ⟨f,_,_,rfl⟩ := r
  obtain ⟨x,mx,sx⟩ := hc
  obtain ⟨y,my,sy⟩ := hd
  by_cases ex : x=(f,false)
  · by_cases ey : y=(f,true)
    · subst x;subst y
      by_cases h : Odd (f.filter (fun v => a v=true)).card <;> simp_all [LinEqSat]
    · exact ⟨y,Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ey,my⟩),sy⟩
  · exact ⟨x,Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ex,mx⟩),sx⟩

structure ProjectionResult (F : Set (LinClause V)) (pi rho : List (LinClause V)) (n : ℕ) : Prop where
  deriv : IsLinDerivation F rho
  bound : rho.length+n≤pi.length
  cover : ∀ C∈pi, falsifiable C → ∃ t∈rho,t⊆C

theorem projection_skip {F : Set (LinClause V)} {pi rho n m C}
    (r : ProjectionResult F pi rho n)
    (bound : rho.length+m≤(C::pi).length)
    (old : falsifiable C → ∃ t∈rho,t⊆C) : ProjectionResult F (C::pi) rho m := by
  refine ⟨r.deriv,bound,?_⟩
  intro u mem use
  rcases List.mem_cons.mp mem with rfl | inOld
  · exact old use
  · exact r.cover _ inOld use

theorem projection_keep {F : Set (LinClause V)} {pi rho n C T}
    (r : ProjectionResult F pi rho n) (der : IsLinDerivation F (T::rho))
    (sub : T⊆C) : ProjectionResult F (C::pi) (T::rho) n := by
  refine ⟨der,by have := r.bound;simp only [List.length_cons];omega,?_⟩
  intro u m use
  rcases List.mem_cons.mp m with rfl | inOld
  · exact ⟨_,List.mem_cons_self,sub⟩
  · obtain ⟨s,ms,ss⟩ := r.cover _ inOld use
    exact ⟨s,List.mem_cons_of_mem _ ms,ss⟩

theorem falsifiable_of_subset {C R : LinClause V} (sub : C⊆R) (use : falsifiable R) :
    falsifiable C := by
  obtain ⟨a,no⟩ := use
  exact ⟨a,fun hc => no (sat_mono sub a hc)⟩

theorem ordinary_projected_reduce {F : Set (LinClause V)} {pi n}
    (p : Projected F pi n) (ord : ∀ C∈pi,singletonForms C) :
    ∃ rho, ProjectionResult F pi rho n := by
  classical
  induction p with
  | start => exact ⟨[],.mk .nil (by simp) (by simp)⟩
  | ax h min ih =>
    obtain ⟨rho,r⟩ := ih (fun C m => ord C (List.mem_cons_of_mem _ m))
    exact ⟨_,projection_keep r (.ax r.deriv min) (Finset.Subset.refl _)⟩
  | @weak pi n C D _ m w ih =>
    obtain ⟨rho,r⟩ := ih (fun u hit => ord u (List.mem_cons_of_mem _ hit))
    refine ⟨_,projection_skip r (by have := r.bound;simp only [List.length_cons];omega) ?_⟩
    intro use
    have sub := ordinary_weak_subset (ord C (List.mem_cons_of_mem _ m)) (ord D List.mem_cons_self) use w
    obtain ⟨t,mt,st⟩ := r.cover _ m (falsifiable_of_subset sub use)
    exact ⟨t,mt,st.trans sub⟩
  | @res pi n C D T R _ mc md res sub ih =>
    obtain ⟨rho,r⟩ := ih (fun u hit => ord u (List.mem_cons_of_mem _ hit))
    have cap : rho.length+n≤(R::pi).length := by have := r.bound;simp only [List.length_cons];omega
    by_cases use : falsifiable R
    · have ordinaryC := ord C (List.mem_cons_of_mem _ mc)
      have ordinaryD := ord D (List.mem_cons_of_mem _ md)
      have ordinaryR := ord R List.mem_cons_self
      have semantic (a : V → Bool) (c : LinClauseSat a C) (d : LinClauseSat a D) :
          LinClauseSat a R := sat_mono sub a (resolve_sound res a c d)
      by_cases cgood : falsifiable C
      · by_cases dgood : falsifiable D
        · obtain ⟨x,mx,sx⟩ := r.cover C mc cgood
          obtain ⟨y,my,sy⟩ := r.cover D md dgood
          rcases shrink_res res sx sy with a | b | ⟨s,step,le⟩
          · exact ⟨_,projection_skip r cap (fun _ => ⟨x,mx,a.trans sub⟩)⟩
          · exact ⟨_,projection_skip r cap (fun _ => ⟨y,my,b.trans sub⟩)⟩
          · exact ⟨_,projection_keep r (.res r.deriv mx my step) (le.trans sub)⟩
        · have allD (a : V → Bool) : LinClauseSat a D := by
            by_contra no
            exact dgood ⟨a,no⟩
          have inc := ordinary_weak_subset ordinaryC ordinaryR use (fun a c => semantic a c (allD a))
          obtain ⟨x,mx,sx⟩ := r.cover C mc cgood
          exact ⟨_,projection_skip r cap (fun _ => ⟨x,mx,sx.trans inc⟩)⟩
      · have allC (a : V → Bool) : LinClauseSat a C := by
          by_contra no
          exact cgood ⟨a,no⟩
        have inc := ordinary_weak_subset ordinaryD ordinaryR use (fun a v => semantic a (allC a) v)
        obtain ⟨y,my,sy⟩ := r.cover D md (falsifiable_of_subset inc use)
        exact ⟨_,projection_skip r cap (fun _ => ⟨y,my,sy.trans inc⟩)⟩
    · exact ⟨_,projection_skip r cap (fun h => (use h).elim)⟩

theorem ordinary_projected_refutation {F : Set (LinClause V)} {pi n}
    (p : Projected F pi n) (ord : ∀ C∈pi,singletonForms C) (root : (∅ : LinClause V)∈pi) :
    ∃ rho, IsLinDerivation F rho ∧ (∅ : LinClause V)∈rho ∧ rho.length+n≤pi.length := by
  obtain ⟨rho,r⟩ := ordinary_projected_reduce p ord
  have empty : falsifiable (∅ : LinClause V) := ⟨fun _ => false,by simp [LinClauseSat]⟩
  obtain ⟨t,mt,st⟩ := r.cover _ root empty
  have eq : t=∅ := Finset.Subset.antisymm st (Finset.empty_subset _)
  exact ⟨rho,r.deriv,eq ▸ mt,r.bound⟩

def translate (M : LinEq V → LinClause V) (C : LinClause V) : LinClause V := C.biUnion M

theorem translated_erase_subset (M : LinEq V → LinClause V) (C : LinClause V)
    (e q : LinEq V) (single : M e={q}) :
    (translate M C).erase q ⊆ translate M (C.erase e) := by
  intro t hit
  obtain ⟨tq,inT⟩ := Finset.mem_erase.mp hit
  obtain ⟨s,sm,tm⟩ := Finset.mem_biUnion.mp inT
  have diff : s≠e := by
    intro eq
    subst s
    rw [single] at tm
    exact tq (Finset.mem_singleton.mp tm)
  exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr ⟨diff,sm⟩,tm⟩

theorem translated_union (M : LinEq V → LinClause V) (C D : LinClause V) :
    translate M (C∪D)=translate M C ∪ translate M D := by
  ext t
  simp only [translate,Finset.mem_biUnion,Finset.mem_union]
  aesop

theorem translated_resolve (M : LinEq V → LinClause V) {C D : LinClause V}
    (f g : Finset V) (s : Bool) (mc : (f,false)∈C) (md : (f,true)∈D)
    (m0 : M (f,false)={(g,s)}) (m1 : M (f,true)={(g,!s)}) :
    ∃ T, (IsLinResolvent (translate M C) (translate M D) T ∨
      IsLinResolvent (translate M D) (translate M C) T) ∧
      T⊆translate M (C.erase (f,false) ∪ D.erase (f,true)) := by
  have c : (g,s)∈translate M C :=
    Finset.mem_biUnion.mpr ⟨_,mc,by simp [m0]⟩
  have d : (g,!s)∈translate M D :=
    Finset.mem_biUnion.mpr ⟨_,md,by simp [m1]⟩
  have l := translated_erase_subset M C (f,false) (g,s) m0
  have r := translated_erase_subset M D (f,true) (g,!s) m1
  rw [translated_union]
  cases s
  · exact ⟨_,Or.inl ⟨g,c,d,rfl⟩,Finset.union_subset_union l r⟩
  · refine ⟨_,Or.inr ⟨g,d,c,rfl⟩,?_⟩
    rw [Finset.union_comm]
    exact Finset.union_subset_union l r

inductive Translatable (F : Set (LinClause V)) (M : LinEq V → LinClause V) :
    List (LinClause V) → ℕ → Prop
  | start : Translatable F M [] 0
  | ax {pi n C} : Translatable F M pi n → translate M C∈F → Translatable F M (C::pi) n
  | res {pi n C D f g s} : Translatable F M pi n → C∈pi → D∈pi →
      (f,false)∈C → (f,true)∈D → M (f,false)={(g,s)} → M (f,true)={(g,!s)} →
      Translatable F M ((C.erase (f,false)∪D.erase (f,true))::pi) n
  | weak {pi n C D} : Translatable F M pi n → C∈pi →
      (∀ a,LinClauseSat a (translate M C) → LinClauseSat a (translate M D)) →
      Translatable F M (D::pi) (n+1)

theorem Translatable.project {F : Set (LinClause V)} {M : LinEq V → LinClause V} {pi n}
    (proof : Translatable F M pi n) : Projected F (pi.map (translate M)) n := by
  induction proof with
  | start => exact .start
  | ax _ h ih => exact .ax ih h
  | @res pi n C D f g s _ mc md a b ma mb ih =>
    have u := List.mem_map_of_mem (f:=translate M) mc
    have v := List.mem_map_of_mem (f:=translate M) md
    obtain ⟨T,step,sub⟩ := translated_resolve M f g s a b ma mb
    rcases step with st | st
    · exact .res ih u v st sub
    · exact .res ih v u st sub
  | weak _ m w ih => exact .weak ih (List.mem_map_of_mem (f:=translate M) m) w

theorem translatable_refutation {F : Set (LinClause V)} {M : LinEq V → LinClause V} {pi n}
    (proof : Translatable F M pi n) (ord : ∀ C∈pi,singletonForms (translate M C))
    (empty : (∅ : LinClause V)∈pi) :
    ∃ rho,IsLinDerivation F rho ∧ (∅ : LinClause V)∈rho ∧ rho.length+n≤pi.length := by
  have base : translate M (∅ : LinClause V)=∅ := by simp [translate]
  have rt : (∅ : LinClause V)∈pi.map (translate M) := by
    exact base ▸ (List.mem_map_of_mem (f:=translate M) empty)
  have every (C : LinClause V) (m : C∈pi.map (translate M)) : singletonForms C := by
    obtain ⟨D,md,rfl⟩ := List.mem_map.mp m
    exact ord _ md
  simpa only [List.length_map] using ordinary_projected_refutation proof.project every rt

end PEqualNP.Outside.L_pcx_134_subsumption

namespace PEqualNP.Outside.L_pcx_134_subsumption
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def signedBitMap (f : Finset V) (v : V) (b : Bool) (e : LinEq V) : LinClause V :=
  if e.1=f then {({v},if e.2 then !b else b)} else {e}

theorem bitMap_fixed (f : Finset V) (v : V) (b : Bool) {C : LinClause V}
    (foreign : ∀ u : V, f≠{u}) (sc : singletonForms C) :
    translate (signedBitMap f v b) C=C := by
  ext t
  simp only [translate,Finset.mem_biUnion]
  constructor
  · intro ⟨q,m,h⟩
    obtain ⟨u,eu⟩ := sc q m
    have ne : q.1≠f := fun near => foreign u (near.symm.trans eu)
    have eq : t=q := by simpa [signedBitMap,ne] using h
    exact eq.symm ▸ m
  · intro h
    obtain ⟨u,eu⟩ := sc t h
    have ne : t.1≠f := fun near => foreign u (near.symm.trans eu)
    exact ⟨t,h,by simp [signedBitMap,ne]⟩

theorem bitMap_ordinary (f : Finset V) (v : V) (b : Bool) {C : LinClause V}
    (only : ∀ q∈C, q.1=f ∨ ∃ u : V, q.1={u}) :
    singletonForms (translate (signedBitMap f v b) C) := by
  intro t hit
  obtain ⟨q,m,h⟩ := Finset.mem_biUnion.mp hit
  by_cases eq : q.1=f
  · have same : t=({v},if q.2 then !b else b) := by simpa [signedBitMap,eq] using h
    exact ⟨v,congrArg Prod.fst same⟩
  · have same : t=q := by simpa [signedBitMap,eq] using h
    exact same.symm ▸ ((only q m).resolve_left eq)

theorem translated_insert (M : LinEq V → LinClause V) (q : LinEq V) (O : LinClause V) :
    translate M (insert q O)=M q ∪ translate M O := by
  ext t
  simp only [translate,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_union]
  constructor
  · rintro ⟨u,eq|mem,s⟩
    · exact Or.inl (eq ▸ s)
    · exact Or.inr ⟨u,mem,s⟩
  · rintro (s|⟨u,m,s⟩)
    · exact ⟨q,Or.inl rfl,s⟩
    · exact ⟨u,Or.inr m,s⟩

theorem bitMap_guard (f : Finset V) (v : V) (b s : Bool) (O : LinClause V)
    (foreign : ∀ u : V, f≠{u}) (ordinaryO : singletonForms O) :
    translate (signedBitMap f v b) (insert (f,s) O)=insert ({v},if s then !b else b) O := by
  rw [translated_insert,bitMap_fixed f v b foreign ordinaryO]
  simp [signedBitMap]

theorem bitMap_pivot (f : Finset V) (v : V) (b : Bool) (g : Finset V) :
    ∃ h s, signedBitMap f v b (g,false)={(h,s)} ∧
      signedBitMap f v b (g,true)={(h,!s)} := by
  by_cases eq : g=f
  · exact ⟨{v},b,by simp [signedBitMap,eq],by simp [signedBitMap,eq]⟩
  · exact ⟨g,false,by simp [signedBitMap,eq],by simp [signedBitMap,eq]⟩

end PEqualNP.Outside.L_pcx_134_subsumption
