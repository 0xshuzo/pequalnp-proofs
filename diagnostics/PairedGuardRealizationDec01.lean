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
def ordinary (C : LinClause V) : Prop := ∀ q∈C, ∃ v : V,q.1={v}
def exceptional (C O : LinClause V) (x : V → Bool) : Prop :=
  LinClauseSat x C ∧ ¬LinClauseSat x O

theorem bit_sat (a : V → Bool) (v : V) (s : Bool) :
    LinEqSat a ({v},s) ↔ a v=s := by
  cases h : a v <;> cases s <;> simp [LinEqSat,Finset.filter_singleton,h]

def flipAt (u : V) (a : V → Bool) : V → Bool := fun v => a v ^^ point u v

theorem flip_diff {u v : V} (ne : v≠u) (x : V → Bool) : flipAt u x v=x v := by
  simp [flipAt,point,ne]

theorem flip_same (u : V) (x : V → Bool) : flipAt u x u=(!x u) := by
  simp [flipAt,point]

theorem flip_parity {f : Finset V} {u : V} (mem : u∈f) (x : V → Bool) :
    parity f (flipAt u x)=(!parity f x) := by
  change parity f (fun v => x v ^^ point u v)=(!parity f x)
  rw [parity_xor,parity_point]
  simp [mem]

theorem false_after_flip {O : LinClause V} (o : ordinary O) {x y : V → Bool}
    (nx : ¬LinClauseSat x O) (ny : ¬LinClauseSat y O) {u : V} (diff : x u≠y u) :
    ¬LinClauseSat (flipAt u x) O := by
  intro hit
  obtain ⟨⟨g,b⟩,m,sat⟩ := hit
  obtain ⟨v,hv⟩ := o (g,b) m
  change g={v} at hv
  subst g
  have val := (bit_sat _ v b).mp sat
  by_cases eq : v=u
  · subst v
    rw [flip_same] at val
    have same : y u=b := by cases hx : x u <;> cases hy : y u <;> simp_all
    exact ny ⟨_,m,(bit_sat _ _ _).mpr same⟩
  · rw [flip_diff eq] at val
    exact nx ⟨_,m,(bit_sat _ _ _).mpr val⟩

/-- An ordinary clause whose exceptional inputs have fixed parity fixes every
bit of this support separately on those exceptional inputs. -/
theorem exception_constant {C O : LinClause V} (oc : ordinary C) (oo : ordinary O)
    {f : Finset V} {s : Bool} (guard : ∀ a,exceptional C O a → parity f a=s)
    {x y : V → Bool} (ex : exceptional C O x) (ey : exceptional C O y)
    {u : V} (hu : u∈f) : x u=y u := by
  by_contra diff
  have no_flip (a : V → Bool) (ha : exceptional C O a) (hn : ¬LinClauseSat (flipAt u a) O) :
      ¬LinClauseSat (flipAt u a) C := by
    intro hit
    have h := guard _ ⟨hit,hn⟩
    rw [flip_parity hu,guard a ha] at h
    cases s <;> contradiction
  have nx := no_flip x ex (false_after_flip oo ex.2 ey.2 diff)
  have ny := no_flip y ey (false_after_flip oo ey.2 ex.2 (Ne.symm diff))
  obtain ⟨⟨g,b⟩,mem,sat⟩ := ex.1
  obtain ⟨v,hv⟩ := oc (g,b) mem
  change g={v} at hv
  subst g
  have xb := (bit_sat x v b).mp sat
  by_cases eq : v=u
  · subst v
    apply ny
    refine ⟨_,mem,(bit_sat _ _ _).mpr ?_⟩
    rw [flip_same]
    cases hx : x u <;> cases hy : y u <;> simp_all
  · exact nx ⟨_,mem,(bit_sat _ _ _).mpr ((flip_diff eq x).trans xb)⟩

theorem opposite_guards_separate {C D O P : LinClause V}
    (oc : ordinary C) (od : ordinary D) (oo : ordinary O) (op : ordinary P)
    {f : Finset V} (g0 : ∀ a,exceptional C O a → parity f a=false)
    (g1 : ∀ a,exceptional D P a → parity f a=true)
    (e0 : ∃ a,exceptional C O a) (e1 : ∃ a,exceptional D P a) :
    ∃ u∈f, ∃ b : Bool, (∀ a,exceptional C O a → a u=b) ∧
      (∀ a,exceptional D P a → a u=(!b)) := by
  classical
  obtain ⟨x,hx⟩ := e0
  obtain ⟨y,hy⟩ := e1
  have differs : ∃ u∈f,x u≠y u := by
    by_contra hn
    push Not at hn
    have eq : f.filter (fun v => x v=true)=f.filter (fun v => y v=true) := by
      ext v
      simp only [Finset.mem_filter]
      constructor
      · intro h
        exact ⟨h.1,(hn v h.1) ▸ h.2⟩
      · intro h
        exact ⟨h.1,(hn v h.1).symm ▸ h.2⟩
    have a := g0 x hx
    have b := g1 y hy
    unfold parity at a b
    rw [eq,b] at a
    contradiction
  obtain ⟨u,mem,ne⟩ := differs
  refine ⟨u,mem,x u,fun a ha => exception_constant oc oo g0 ha hx mem,?_⟩
  intro a ha
  have same := exception_constant od op g1 ha hy mem
  have opp : y u=(!x u) := by cases h : x u <;> cases k : y u <;> simp_all
  exact same.trans opp

theorem optional_separating_bit {C D O P : LinClause V}
    (oc : ordinary C) (od : ordinary D) (oo : ordinary O) (op : ordinary P)
    {f : Finset V} (nonempty : f.Nonempty)
    (g0 : ∀ a,exceptional C O a → parity f a=false)
    (g1 : ∀ a,exceptional D P a → parity f a=true) :
    ∃ u∈f, ∃ b : Bool, (∀ a,exceptional C O a → a u=b) ∧
      (∀ a,exceptional D P a → a u=(!b)) := by
  classical
  by_cases l : ∃ a,exceptional C O a
  · by_cases r : ∃ a,exceptional D P a
    · exact opposite_guards_separate oc od oo op g0 g1 l r
    · obtain ⟨x,hx⟩ := l
      obtain ⟨u,hu⟩ := nonempty
      exact ⟨u,hu,x u,fun a h => exception_constant oc oo g0 h hx hu,
        fun a h => (r ⟨a,h⟩).elim⟩
  · obtain ⟨u,hu⟩ := nonempty
    by_cases r : ∃ a,exceptional D P a
    · obtain ⟨x,hx⟩ := r
      refine ⟨u,hu,!x u,fun a h => (l ⟨a,h⟩).elim,?_⟩
      intro a h
      simpa only [Bool.not_not] using exception_constant od op g1 h hx hu
    · exact ⟨u,hu,false,fun a h => (l ⟨a,h⟩).elim,fun a h => (r ⟨a,h⟩).elim⟩

theorem inserted_guard {C O : LinClause V} (f : Finset V) (s : Bool)
    (rule : ∀ a,LinClauseSat a C → LinClauseSat a (insert (f,s) O))
    (a : V → Bool) (x : exceptional C O a) : parity f a=s := by
  obtain ⟨q,m,sat⟩ := rule a x.1
  rcases Finset.mem_insert.mp m with rfl | hit
  · exact (sat_parity a f s).mp sat
  · exact (x.2 ⟨q,hit,sat⟩).elim

theorem realize_ordinary_guard {C O : LinClause V} (v : V) (b : Bool)
    (good : ∀ a,exceptional C O a → a v=b) :
    ∀ a,LinClauseSat a C → LinClauseSat a (insert ({v},b) O) := by
  classical
  intro a hit
  by_cases present : LinClauseSat a O
  · obtain ⟨q,m,s⟩ := present
    exact ⟨q,Finset.mem_insert_of_mem m,s⟩
  · exact ⟨({v},b),Finset.mem_insert_self _ _,(bit_sat _ _ _).mpr (good a ⟨hit,present⟩)⟩

theorem replace_paired_weak_rules {C D O P : LinClause V}
    (oc : ordinary C) (od : ordinary D) (oo : ordinary O) (op : ordinary P)
    (f : Finset V) (nonempty : f.Nonempty)
    (w0 : ∀ a,LinClauseSat a C → LinClauseSat a (insert (f,false) O))
    (w1 : ∀ a,LinClauseSat a D → LinClauseSat a (insert (f,true) P)) :
    ∃ u∈f, ∃ b : Bool, (∀ a,LinClauseSat a C → LinClauseSat a (insert ({u},b) O)) ∧
      (∀ a,LinClauseSat a D → LinClauseSat a (insert ({u},!b) P)) := by
  obtain ⟨u,hu,b,g0,g1⟩ := optional_separating_bit oc od oo op nonempty
    (inserted_guard f false w0) (inserted_guard f true w1)
  exact ⟨u,hu,b,realize_ordinary_guard u b g0,realize_ordinary_guard u (!b) g1⟩

end PEqualNP.Outside.L_pcx_134_clean
