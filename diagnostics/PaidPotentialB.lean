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

def compatible (S : Set (V → Bool)) (K : Finset V) (T : LinClause V) : Prop :=
  (∀ a∈S, ¬LinClauseSat a T) ∧ (∀ v b, ({v},b)∈T → v∈K)

def fixed (S : Set (V → Bool)) : Finset V :=
  Finset.univ.filter fun v => ∀ a∈S, ∀ b∈S, a v=b v

def touched (f : Finset V) : Finset V := Finset.univ.filter fun v => f={v}
def half (S : Set (V → Bool)) (f : Finset V) (s : Bool) : Set (V → Bool) :=
  {a | a∈S ∧ ¬LinEqSat a (f,s)}

theorem singleSat (a : V → Bool) (v : V) (s : Bool) :
    LinEqSat a ({v},s) ↔ a v=s := by
  cases h : a v <;> cases s <;> simp [LinEqSat,Finset.filter_singleton,h]

theorem afterClose {S : Set (V → Bool)} {K : Finset V} {T : LinClause V}
    (ok : compatible S K T) : compatible S (fixed S) (hull T) := by
  have miss (a : V → Bool) (ha : a∈S) : ¬LinClauseSat a (hull T) :=
    fun h => ok.1 a ha ((subHull (C:=hull T) (T:=T)).mp Finset.Subset.rfl a h)
  refine ⟨miss,?_⟩
  intro v b hb
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro a ha c hc
  have x : a v≠b := fun eq => miss a ha ⟨_,hb,(singleSat a v b).mpr eq⟩
  have y : c v≠b := fun eq => miss c hc ⟨_,hb,(singleSat c v b).mpr eq⟩
  cases hbval : b <;> cases haVal : a v <;> cases hcVal : c v <;> simp_all

theorem afterQuery {S : Set (V → Bool)} {K : Finset V} {T : LinClause V}
    (ok : compatible S K T) (f : Finset V) (s : Bool) :
    compatible (half S f s) (K ∪ touched f) (insert (f,s) T) := by
  constructor
  · intro a ha
    obtain ⟨aS,no⟩ := ha
    rintro ⟨e,he,se⟩
    rcases Finset.mem_insert.mp he with rfl | m
    · exact no se
    · exact ok.1 a aS ⟨e,m,se⟩
  · intro v b z
    rcases Finset.mem_insert.mp z with e | m
    · have h : f={v} := (congrArg Prod.fst e).symm
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_left _ (ok.2 v b m)

structure Prices (F : Set (LinClause V)) where
  value : Set (V → Bool) → Finset V → Nat
  terminal : ∀ S K C, C∈F → compatible S K C → value S K ≤ 1
  saturation : ∀ S K, value S K ≤ value S (fixed S)+1
  branch : ∀ S K f, value S K ≤ value (half S f false) (K ∪ touched f) +
      value (half S f true) (K ∪ touched f)

theorem gamePrice {F : Set (LinClause V)} (p : Prices F) {T} (q : Game F T) :
    ∀ S K, compatible S K T → p.value S K ≤ q.cost+1 := by
  induction q with
  | @ax C T src sub =>
    intro S K ok
    apply p.terminal S K C src
    exact ⟨fun a ha sat => ok.1 a ha (satMono sub a sat),fun v b h => ok.2 v b (sub h)⟩
  | close t ih =>
    intro S K ok
    have a := p.saturation S K
    have b := ih S (fixed S) (afterClose ok)
    simp only [Game.cost]; omega
  | query f l r il ir =>
    intro S K ok
    have a := p.branch S K f
    have b := il _ _ (afterQuery ok f false)
    have c := ir _ _ (afterQuery ok f true)
    simp only [Game.cost]; omega

theorem emptyTracePrice {F : Set (LinClause V)} (p : Prices F)
    (t : Trace F ∅) (S : Set (V → Bool)) : p.value S ∅ ≤ t.cost+1 := by
  obtain ⟨q,h⟩ := traceGame t ∅ Finset.Subset.rfl
  have admissible : compatible S ∅ (∅ : LinClause V) := by
    refine ⟨?_,?_⟩
    · rintro a _ ⟨e,he,_⟩
      exact Finset.notMem_empty e he
    · simp
  simpa [h] using gamePrice p q S ∅ admissible

end
end PEqualNP.Outside.L_pcx_134_Saturated
