import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_clean
open PEqualNP.ProofComplexity
variable {V : Type} [DecidableEq V]

def never : LinEq V := (∅, true)
def clean (C : LinClause V) := C.erase never
def useful (C : LinClause V) := ∃ a : V → Bool, ¬LinClauseSat a C

theorem never_false (a : V → Bool) : ¬LinEqSat a (never : LinEq V) := by
  simp [LinEqSat,never]

theorem clean_sat (a : V → Bool) (C : LinClause V) :
    LinClauseSat a (clean C) ↔ LinClauseSat a C := by
  constructor
  · rintro ⟨t,m,s⟩
    exact ⟨t,(Finset.mem_erase.mp m).2,s⟩
  · rintro ⟨t,m,s⟩
    exact ⟨t,Finset.mem_erase.mpr ⟨fun eq => never_false a (eq ▸ s),m⟩,s⟩

theorem clean_res {C D R : LinClause V} (hc : useful C) (h : IsLinResolvent C D R) :
    IsLinResolvent (clean C) (clean D) (clean R) := by
  obtain ⟨f,lc,rd,rfl⟩ := h
  have nonempty : f≠∅ := by
    rintro rfl
    obtain ⟨a,no⟩ := hc
    exact no ⟨_,lc,by simp [LinEqSat]⟩
  have nl : (f,false) ≠ (never : LinEq V) := by simp [never]
  have nr : (f,true) ≠ (never : LinEq V) := fun eq => nonempty (congrArg Prod.fst eq)
  refine ⟨f,Finset.mem_erase.mpr ⟨nl,lc⟩,Finset.mem_erase.mpr ⟨nr,rd⟩,?_⟩
  ext t
  simp only [clean, Finset.mem_erase, Finset.mem_union]
  tauto

theorem clean_weak {C D : LinClause V} (w : ∀ a, LinClauseSat a C → LinClauseSat a D) :
    ∀ a, LinClauseSat a (clean C) → LinClauseSat a (clean D) :=
  fun a h => (clean_sat a D).mpr (w a ((clean_sat a C).mp h))

theorem clean_deriv {F : Set (LinClause V)} (base : ∀ C∈F, clean C=C)
    {pi} (d : IsLinDerivation F pi) : (∀ C∈pi, useful C) → IsLinDerivation F (pi.map clean) := by
  induction d with
  | nil => intro _;exact .nil
  | ax prev h ih =>
    intro all
    exact .ax (ih (fun _ m => all _ (List.mem_cons_of_mem _ m))) ((base _ h).symm ▸ h)
  | weak prev m w ih =>
    intro all
    exact .weak (ih (fun _ v => all _ (List.mem_cons_of_mem _ v))) (List.mem_map_of_mem m) (clean_weak w)
  | res prev l r h ih =>
    intro all
    have hu := all _ (List.mem_cons_of_mem _ l)
    exact .res (ih (fun _ v => all _ (List.mem_cons_of_mem _ v))) (List.mem_map_of_mem l)
      (List.mem_map_of_mem r) (clean_res hu h)

theorem clean_unit {C : LinClause V} {q : LinEq V} (qmem : q∈C) (qne : q≠never)
    (only : ∀ t∈C, t=q ∨ t=never) : clean C={q} := by
  ext t
  constructor
  · intro m
    obtain ⟨ne,mc⟩ := Finset.mem_erase.mp m
    exact Finset.mem_singleton.mpr ((only _ mc).resolve_right ne)
  · intro m
    have eq := Finset.mem_singleton.mp m
    subst t
    exact Finset.mem_erase.mpr ⟨qne,qmem⟩

def parity (f : Finset V) (a : V → Bool) : Bool :=
  decide (Odd (f.filter (fun v => a v = true)).card)

theorem parity_insert (a : V → Bool) (f : Finset V) (v : V)
    (fresh : v ∉ f) : parity (insert v f) a = (a v ^^ parity f a) := by
  cases hv : a v
  · simp [parity, Finset.filter_insert, hv]
  · simp [parity, Finset.filter_insert, hv, Finset.card_insert_of_notMem,
      (show v ∉ f.filter (fun v => a v = true) from fun hm => fresh (Finset.mem_of_mem_filter v hm)),
      Nat.odd_add_one]
    let n := (f.filter (fun v => a v = true)).card
    change decide (Even n) = !decide (Odd n)
    by_cases ho : Odd n
    · have he : ¬ Even n := fun h => (Nat.not_odd_iff_even.mpr h) ho
      simp [ho, he]
    · have he : Even n := Nat.not_odd_iff_even.mp ho
      simp [ho, he]

theorem parity_xor (f : Finset V) (a b : V → Bool) :
    parity f (fun v => a v ^^ b v) = (parity f a ^^ parity f b) := by
  classical
  induction f using Finset.induction_on with
  | empty => simp [parity]
  | insert v f fresh ih =>
    rw [parity_insert _ _ _ fresh, parity_insert _ _ _ fresh, parity_insert _ _ _ fresh, ih]
    cases a v <;> cases b v <;> cases parity f a <;> cases parity f b <;> rfl

def point (v : V) (x : V) : Bool := decide (x=v)

theorem parity_point (f : Finset V) (v : V) : parity f (point v)=decide (v∈f) := by
  by_cases hv : v∈f
  · have eq : f.filter (fun x => point v x=true) = {v} := by
      ext x
      simp only [point, Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      aesop
    simp [parity,eq,hv]
  · have eq : f.filter (fun x => point v x=true) = ∅ := by
      ext x
      simp only [point, Finset.mem_filter, decide_eq_true_eq, Finset.notMem_empty, iff_false]
      aesop
    simp [parity,eq,hv]

theorem parity_zero (f : Finset V) : parity f (fun _ => false)=false := by simp [parity]

theorem sat_parity (a : V → Bool) (f : Finset V) (b : Bool) :
    LinEqSat a (f,b) ↔ parity f a=b := by
  by_cases h : Odd (f.filter (fun v => a v=true)).card <;> cases b <;> simp [LinEqSat,parity,h]

theorem hit_both {f g : Finset V} (hf : f.Nonempty) (hg : g.Nonempty) :
    ∃ a : V → Bool, parity f a=true ∧ parity g a=true := by
  by_cases common : ∃ v, v∈f ∧ v∈g
  · obtain ⟨v,u,w⟩ := common
    exact ⟨point v,by simp [parity_point,u],by simp [parity_point,w]⟩
  · obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    have nu : u∉g := fun w => common ⟨u,hu,w⟩
    have nv : v∉f := fun w => common ⟨v,w,hv⟩
    refine ⟨fun x => point u x ^^ point v x,?_,?_⟩ <;>
      rw [parity_xor] <;> simp [parity_point,hu,hv,nu,nv]

theorem implication_atom {f g : Finset V} {b c : Bool} (ng : g.Nonempty)
    (imp : ∀ a : V → Bool, LinEqSat a (f,b) → LinEqSat a (g,c)) :
    (f,b)=(g,c) ∨ (f,b)=(never : LinEq V) := by
  have use (a : V → Bool) : parity f a=b → parity g a=c :=
    fun h => (sat_parity a g c).mp (imp a ((sat_parity a f b).mpr h))
  by_cases nf : f.Nonempty
  · obtain ⟨w,wf,wg⟩ := hit_both nf ng
    have eqv (a : V → Bool) : parity f a=b ↔ parity g a=c := by
      refine ⟨use a,?_⟩
      intro ga
      by_contra no
      have flipF : parity f (fun x => a x ^^ w x)=b := by
        rw [parity_xor,wf]
        cases k : parity f a <;> cases b <;> simp_all
      have bad := use _ flipF
      rw [parity_xor,wg,ga] at bad
      cases c <;> contradiction
    have bc : b=c := by
      have h := eqv (fun _ => false)
      rw [parity_zero,parity_zero] at h
      cases b <;> cases c <;> simp_all
    subst c
    have eq : f=g := by
      ext v
      have h := eqv (point v)
      rw [parity_point,parity_point] at h
      by_cases a : v∈f <;> by_cases d : v∈g <;> cases b <;> simp_all
    subst g
    exact Or.inl rfl
  · have z : f=∅ := by
      by_contra ne
      exact nf (Finset.nonempty_iff_ne_empty.mpr ne)
    subst f
    cases b
    · obtain ⟨v,mv⟩ := ng
      have hz := use (fun _ => false) (by simp [parity])
      have ho := use (point v) (by simp [parity])
      rw [parity_zero] at hz
      rw [parity_point] at ho
      simp [mv] at ho
      cases c <;> contradiction
    · exact Or.inr rfl

theorem hyperplane_clean_unit (C : LinClause V) (f : Finset V) (b : Bool)
    (nf : f.Nonempty) (eq : ∀ a, LinClauseSat a C ↔ LinEqSat a (f,b)) :
    clean C={(f,b)} := by
  have only (q : LinEq V) (m : q∈C) : q=(f,b) ∨ q=never := by
    obtain ⟨g,c⟩ := q
    exact implication_atom nf (fun a h => (eq a).mp ⟨_,m,h⟩)
  have ex : ∃ a, LinEqSat a (f,b) := by
    obtain ⟨v,mem⟩ := nf
    cases b
    · exact ⟨fun _ => false,(sat_parity _ _ _).mpr (parity_zero _)⟩
    · exact ⟨point v,(sat_parity _ _ _).mpr (by simp [parity_point,mem])⟩
  obtain ⟨a,sat⟩ := ex
  obtain ⟨q,m,s⟩ := (eq a).mpr sat
  have inF : (f,b)∈C := by
    rcases only _ m with h | h
    · exact h ▸ m
    · exact (never_false a (h ▸ s)).elim
  refine clean_unit inF ?_ only
  intro h
  exact nf.ne_empty (congrArg Prod.fst h)
end PEqualNP.Outside.L_pcx_134_clean
