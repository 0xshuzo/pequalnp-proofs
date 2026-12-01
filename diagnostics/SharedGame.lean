import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_134_Saturated
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

inductive Trace (F : Set (LinClause V)) : LinClause V → Type where
  | ax {C} (src : C ∈ F) : Trace F C
  | weak {C D} (t : Trace F C) (ok : ∀ a, LinClauseSat a C → LinClauseSat a D) : Trace F D
  | res {C D R} (l : Trace F C) (r : Trace F D) (ok : IsLinResolvent C D R) : Trace F R

def Trace.cost {F : Set (LinClause V)} {C} : Trace F C → Nat
  | .ax _ => 0
  | .weak t _ => t.cost+1
  | .res l r _ => l.cost+r.cost+1

theorem unroll {F : Set (LinClause V)} {p} (der : IsLinDerivation F p) :
    ∀ C∈p, Nonempty (Trace F C) := by
  induction der with
  | nil => simp
  | ax d src ih =>
    intro D mem; rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨.ax src⟩
    · exact ih _ m
  | res d la ra ok ih =>
    intro D mem; rcases List.mem_cons.mp mem with rfl | m
    · obtain ⟨l⟩ := ih _ la
      obtain ⟨r⟩ := ih _ ra
      exact ⟨.res l r ok⟩
    · exact ih _ m
  | weak d a ok ih =>
    intro D mem; rcases List.mem_cons.mp mem with rfl | m
    · obtain ⟨t⟩ := ih _ a
      exact ⟨.weak t ok⟩
    · exact ih _ m

variable [Fintype V]
noncomputable section
open Classical

def hull (T : LinClause V) : LinClause V :=
  Finset.univ.filter fun e => ∀ a, LinEqSat a e → LinClauseSat a T

theorem subHull {C T : LinClause V} :
    C ⊆ hull T ↔ ∀ a, LinClauseSat a C → LinClauseSat a T := by
  constructor
  · intro h a sat
    obtain ⟨e,he,se⟩ := sat
    exact (Finset.mem_filter.mp (h he)).2 a se
  · intro h e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a se => h a ⟨e,he,se⟩⟩

theorem satMono {C T : LinClause V} (h : C⊆T) (a : V → Bool) : LinClauseSat a C → LinClauseSat a T := by
  rintro ⟨e,p,s⟩
  exact ⟨e,h p,s⟩

inductive Game (F : Set (LinClause V)) : LinClause V → Type where
  | ax {C T} (src : C∈F) (fits : C⊆T) : Game F T
  | close {T} (t : Game F (hull T)) : Game F T
  | query {T} (f : Finset V) (l : Game F (insert (f,false) T)) (r : Game F (insert (f,true) T)) : Game F T

def Game.cost {F : Set (LinClause V)} {T} : Game F T → Nat
  | .ax _ _ => 0
  | .close t => t.cost+1
  | .query _ l r => l.cost+r.cost+1

theorem leftFits {C D T : LinClause V} {f : Finset V}
    (h : C.erase (f,false) ∪ D.erase (f,true) ⊆ T) : C ⊆ insert (f,false) T := by
  intro e he
  by_cases eq : e=(f,false)
  · simp [eq]
  · exact Finset.mem_insert_of_mem (h (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,he⟩)))

theorem rightFits {C D T : LinClause V} {f : Finset V}
    (h : C.erase (f,false) ∪ D.erase (f,true) ⊆ T) : D ⊆ insert (f,true) T := by
  intro e he
  by_cases eq : e=(f,true)
  · simp [eq]
  · exact Finset.mem_insert_of_mem (h (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq,he⟩)))

theorem traceGame {F : Set (LinClause V)} {C} (t : Trace F C) :
    ∀ T, C⊆T → ∃ q : Game F T, q.cost=t.cost := by
  induction t with
  | ax src => exact fun _ sub => ⟨.ax src sub,rfl⟩
  | weak t sem ih =>
    intro T ht
    obtain ⟨q,hq⟩ := ih (hull T) (subHull.mpr (fun a h => satMono ht a (sem a h)))
    exact ⟨.close q,by simp [Game.cost,Trace.cost,hq]⟩
  | res l r ok il ir =>
    intro T ht
    obtain ⟨f,lc,rc,rfl⟩ := ok
    obtain ⟨ql,el⟩ := il _ (leftFits ht)
    obtain ⟨qr,er⟩ := ir _ (rightFits ht)
    exact ⟨.query f ql qr,by simp [Game.cost,Trace.cost,el,er]⟩

theorem eraseFits {C T : LinClause V} {e : LinEq V} (h : C⊆insert e T) : C.erase e⊆T := by
  intro a ha
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ha
  exact (Finset.mem_insert.mp (h mem)).resolve_left ne

theorem gameTrace {F : Set (LinClause V)} {T} (q : Game F T) :
    ∃ C, C⊆T ∧ ∃ t : Trace F C, t.cost≤q.cost := by
  induction q with
  | ax src sub => exact ⟨_,sub,.ax src,by rfl⟩
  | close q ih =>
    obtain ⟨C,h,t,ct⟩ := ih
    exact ⟨_,Finset.Subset.rfl,.weak t (subHull.mp h),by simpa [Game.cost,Trace.cost] using Nat.add_le_add_right ct 1⟩
  | @query T f l r il ir =>
    obtain ⟨C,hc,x,cx⟩ := il
    obtain ⟨D,hd,y,dy⟩ := ir
    by_cases lc : (f,false)∈C
    · by_cases rd : (f,true)∈D
      · let R := C.erase (f,false) ∪ D.erase (f,true)
        have valid : IsLinResolvent C D R := ⟨f,lc,rd,rfl⟩
        exact ⟨R, Finset.union_subset (eraseFits hc) (eraseFits hd),.res x y valid,by
          simp only [Trace.cost,Game.cost]; omega⟩
      · have d : D⊆T := by simpa [Finset.erase_eq_of_notMem rd] using eraseFits hd
        exact ⟨D,d,y,by simp only [Game.cost];omega⟩
    · have c : C⊆T := by simpa [Finset.erase_eq_of_notMem lc] using eraseFits hc
      exact ⟨C,c,x,by simp only [Game.cost];omega⟩

inductive Allowed (F : Set (LinClause V)) : List (LinClause V) → Prop where
  | nil : Allowed F []
  | ax {L C T} : Allowed F L → C∈F → C⊆T → Allowed F (T::L)
  | weak {L D T} : Allowed F L → D∈L → D⊆hull T → Allowed F (T::L)
  | res {L D E T} (f : Finset V) : Allowed F L → D∈L → E∈L →
      D⊆insert (f,false) T → E⊆insert (f,true) T → Allowed F (T::L)

def covers (p L : List (LinClause V)) : Prop := ∀ T∈L, ∃ C∈p, C⊆T

theorem extendCover {p L : List (LinClause V)} {C T} (h : covers p L) (sub : C⊆T) :
    covers (C::p) (T::L) := by
  intro X hx
  rcases List.mem_cons.mp hx with rfl | m
  · exact ⟨C,List.mem_cons_self,sub⟩
  · obtain ⟨Y,y,s⟩ := h X m
    exact ⟨Y,List.mem_cons_of_mem _ y,s⟩

theorem reuseCover {p L : List (LinClause V)} {C T} (h : covers p L) (hc : C∈p) (sub : C⊆T) :
    covers p (T::L) := by
  intro X hx
  rcases List.mem_cons.mp hx with rfl | m
  · exact ⟨C,hc,sub⟩
  · exact h X m

theorem shareReplay {F : Set (LinClause V)} {L} (ok : Allowed F L) :
    ∃ p, IsLinDerivation F p ∧ p.length≤L.length ∧ covers p L := by
  induction ok with
  | nil => exact ⟨[],.nil,by simp,by simp [covers]⟩
  | ax prev src sub ih =>
    obtain ⟨p,h,sz,all⟩ := ih
    exact ⟨_,.ax h src,by simpa using sz,extendCover all sub⟩
  | @weak L D T prev d sub ih =>
    obtain ⟨p,h,sz,all⟩ := ih
    obtain ⟨C,c,cs⟩ := all D d
    have sem := subHull.mp (cs.trans sub)
    exact ⟨T::p,.weak h c sem,by simpa using sz,extendCover all Finset.Subset.rfl⟩
  | @res L D E T f prev d e sd se ih =>
    obtain ⟨p,h,sz,all⟩ := ih
    obtain ⟨C,c,cs⟩ := all D d
    obtain ⟨G,g,gs⟩ := all E e
    have left := eraseFits (cs.trans sd)
    have right := eraseFits (gs.trans se)
    by_cases lc : (f,false)∈C
    · by_cases rg : (f,true)∈G
      · let R := C.erase (f,false) ∪ G.erase (f,true)
        have eq : IsLinResolvent C G R := ⟨f,lc,rg,rfl⟩
        exact ⟨R::p,.res h c g eq,by simpa using sz,extendCover all (Finset.union_subset left right)⟩
      · have gst : G⊆T := by simpa [Finset.erase_eq_of_notMem rg] using right
        exact ⟨p,h,by simp only [List.length_cons]; omega,reuseCover all g gst⟩
    · have cst : C⊆T := by simpa [Finset.erase_eq_of_notMem lc] using left
      exact ⟨p,h,by simp only [List.length_cons]; omega,reuseCover all c cst⟩

theorem derivAllowed {F : Set (LinClause V)} {p} (d : IsLinDerivation F p) : Allowed F p := by
  induction d with
  | nil => exact .nil
  | ax _ src ih => exact .ax ih src Finset.Subset.rfl
  | weak _ m sem ih => exact .weak ih m (subHull.mpr sem)
  | res _ c e hr ih =>
    obtain ⟨f,lc,rg,rfl⟩ := hr
    exact .res f ih c e (leftFits Finset.Subset.rfl) (rightFits Finset.Subset.rfl)

theorem boundedShared (F : Set (Clause V)) (n : Nat) :
    (∃ p, IsLinRefutation F p ∧ p.length≤n) ↔
    ∃ L, Allowed (linOfClause '' F) L ∧ L.length≤n ∧ (∅ : LinClause V)∈L := by
  constructor
  · rintro ⟨p,⟨d,m⟩,s⟩
    exact ⟨p,derivAllowed d,s,m⟩
  · rintro ⟨L,h,s,m⟩
    obtain ⟨p,d,len,all⟩ := shareReplay h
    obtain ⟨C,c,cs⟩ := all ∅ m
    have eq : C=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => Finset.notMem_empty x (cs hx))
    exact ⟨p,⟨d,eq ▸ c⟩,len.trans s⟩

end
end PEqualNP.Outside.L_pcx_134_Saturated
