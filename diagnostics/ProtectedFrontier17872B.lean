import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17872.Frontier
open PEqualNP.CircuitLowerBounds

structure Plan where
  pending : Finset Nat
  ands : List Nat
  removed : List Nat

def valid (n : Nat) (g : Gate) := g.inputs.toFinset.filter (· < n)

noncomputable def peel (n : Nat) (g : Gate) (s : Plan) : Plan := by
  classical
  exact if n ∉ s.pending then s else
  if g.op = .or then ⟨s.pending.erase n ∪ valid n g,s.ands,n :: s.removed⟩ else
  ⟨s.pending.erase n,n :: s.ands,n :: s.removed⟩

noncomputable def plan (n : Nat) : List Gate → Finset Nat → Plan
  | [],t => ⟨t,[],[]⟩
  | g :: gs,t => peel n g (plan (n+1) gs t)

def priced (s : Plan) (k : Nat) :=
  2*s.ands.length + s.pending.card ≤ s.removed.length + k

theorem peel_cost (n : Nat) (g : Gate) (h : g.inputs.length≤2) (s : Plan) (k : Nat)
    (hs : priced s k) : priced (peel n g s) k := by
  classical
  by_cases mem : n ∈ s.pending
  · have ce := Finset.card_erase_add_one mem
    have d : (valid n g).card ≤ 2 := (Finset.card_filter_le _ _).trans (g.inputs.toFinset_card_le.trans h)
    by_cases gate : g.op=.or
    · have hu := Finset.card_union_le (s.pending.erase n) (valid n g)
      simp only [peel,not_not,mem,not_true_eq_false,if_false,gate,if_true,priced,List.length_cons] at hs ⊢
      omega
    · simp only [peel,mem,not_true_eq_false,if_false,gate,priced,List.length_cons] at hs ⊢
      omega
  · simpa [peel,mem] using hs

theorem priced_plan (n : Nat) (gs : List Gate) (t : Finset Nat)
    (legal : ∀ g∈gs, g.inputs.length≤2) : priced (plan n gs t) t.card := by
  induction gs generalizing n with
  | nil => simp [plan,priced]
  | cons g gs ih =>
    exact peel_cost n g (legal g (by simp)) _ _ (ih (n+1) (fun q h => legal q (by simp [h])))

def lowerThan (s : Finset Nat) (k : Nat) := ∀ i∈s, i<k

theorem peel_range (n : Nat) (g : Gate) (s : Plan) (hs : lowerThan s.pending (n+1)) :
    lowerThan (peel n g s).pending n := by
  classical
  intro i hi
  by_cases mem : n∈s.pending
  · by_cases gate : g.op=.or
    · simp only [peel,mem,not_true_eq_false,if_false,gate,if_true,Finset.mem_union,
        Finset.mem_erase,valid,Finset.mem_filter] at hi
      rcases hi with ⟨ne,hm⟩ | ⟨_,hlt⟩
      · have := hs _ hm
        omega
      · exact hlt
    · simp only [peel,mem,not_true_eq_false,if_false,gate,Finset.mem_erase] at hi
      have := hs i hi.2
      omega
  · have hm : i ∈ s.pending := by simpa [peel,mem] using hi
    have ne : i ≠ n := fun h => mem (h ▸ hm)
    have := hs _ hm
    omega

theorem plan_range (n : Nat) (gs : List Gate) (t : Finset Nat)
    (h : lowerThan t (n+gs.length)) : lowerThan (plan n gs t).pending n := by
  induction gs generalizing n with
  | nil => simpa [plan] using h
  | cons g gs ih =>
    apply peel_range
    apply ih
    simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

def hit (w : Nat → Bool) (s : Plan) : Prop :=
  (∃ j∈s.pending, w j=true) ∨ ∃ j∈s.ands, w j=true

def orValue (w : Nat → Bool) (n : Nat) (g : Gate) :=
  g.op=.or → (w n = true ↔ ∃ j∈valid n g, w j=true)

theorem hit_peel (w : Nat → Bool) (n : Nat) (g : Gate) (s : Plan)
    (law : orValue w n g) : hit w (peel n g s) ↔ hit w s := by
  classical
  by_cases mem : n∈s.pending
  · have he : (∃ j∈s.pending, w j=true) ↔ (∃ j∈s.pending.erase n, w j=true) ∨ w n=true := by
      constructor
      · rintro ⟨j,hj,hon⟩
        by_cases eq : j=n
        · exact Or.inr (eq ▸ hon)
        · exact Or.inl ⟨j,Finset.mem_erase.mpr ⟨eq,hj⟩,hon⟩
      · rintro (⟨j,hj,hon⟩|hon)
        · exact ⟨j,Finset.mem_of_mem_erase hj,hon⟩
        · exact ⟨n,mem,hon⟩
    by_cases op : g.op=.or
    · simp only [peel,mem,not_true_eq_false,if_false,op,if_true,hit,Finset.mem_union]
      rw [he,law op]
      grind
    · simp only [peel,mem,not_true_eq_false,if_false,op,hit,List.mem_cons]
      rw [he]
      grind
  · simp [peel,mem]

def Laws (w : Nat → Bool) (n : Nat) : List Gate → Prop
  | [] => True
  | g::gs => orValue w n g ∧ Laws w (n+1) gs

theorem hit_plan (w : Nat → Bool) (n : Nat) (gs : List Gate) (t : Finset Nat)
    (h : Laws w n gs) : hit w (plan n gs t) ↔ ∃j∈t, w j=true := by
  induction gs generalizing n with
  | nil => simp [plan,hit]
  | cons g gs ih =>
    exact (hit_peel w n g _ h.1).trans (ih (n+1) h.2)

theorem noRaw (n : Nat) (gs : List Gate) (o : Nat) (bound : o<n+gs.length)
    (probes : ∀ i<n, ∃ w : Nat → Bool, Laws w n gs ∧ w i=true ∧ w o=false) :
    (plan n gs {o}).pending = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have range := plan_range n gs {o} (by simpa [lowerThan] using bound)
  obtain ⟨w,law,hon,hoff⟩ := probes i (range i hi)
  obtain ⟨j,hj,hy⟩ := (hit_plan w n gs {o} law).mp (Or.inl ⟨i,hi,hon⟩)
  simp only [Finset.mem_singleton] at hj
  subst j
  simp_all

theorem exposed (n : Nat) (gs : List Gate) (o : Nat) (bound : o<n+gs.length)
    (probes : ∀ i<n, ∃ w : Nat → Bool, Laws w n gs ∧ w i=true ∧ w o=false)
    (legal : ∀g∈gs,g.inputs.length≤2) :
    let p := plan n gs {o}
    2*p.ands.length≤p.removed.length+1 ∧
    ∀ w : Nat → Bool, Laws w n gs → (w o=true ↔ ∃ j∈p.ands,w j=true) := by
  have none := noRaw n gs o bound probes
  have price := priced_plan n gs {o} legal
  constructor
  · simpa [priced,none] using price
  · intro w law
    have h := hit_plan w n gs {o} law
    simpa [hit,none] using h.symm

def fire (w : List Bool) (g : Gate) :=
  g.op.eval (g.inputs.map fun i => w.getD i false)
def stage (w : List Bool) (g : Gate) := w ++ [fire w g]
def execute (gs : List Gate) (w : List Bool) := gs.foldl stage w

theorem length_exec (gs : List Gate) (w : List Bool) : (execute gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [execute]
  | cons g gs ih =>
    change (execute gs (stage w g)).length = _
    rw [ih]
    simp [stage,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem kept (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j<w.length) :
    (execute gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (stage w g)).getD j false = _
    rw [ih _ (by simp [stage]; omega)]
    exact List.getD_append _ _ _ _ hj

theorem transition (gs : List Gate) (g : Gate) (w : List Bool) :
    orValue (fun j => (execute (g::gs) w).getD j false) w.length g := by
  intro op
  have value : (execute (g::gs) w).getD w.length false = fire w g := by
    change (execute gs (stage w g)).getD w.length false = _
    rw [kept _ _ _ (by simp [stage])]
    change (w++[fire w g]).getD w.length false = _
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.sub_self]
    rfl
  change (execute (g::gs) w).getD w.length false = true ↔ _
  rw [value]
  change (g.op.eval (g.inputs.map fun i => w.getD i false) = true) ↔ _
  rw [op]
  simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq,valid,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨b,⟨i,hi,rfl⟩,hon⟩
    have lt : i<w.length := by
      by_contra! bad
      rw [List.getD_eq_default _ _ bad] at hon
      contradiction
    exact ⟨i,⟨hi,lt⟩,(kept _ _ i lt).trans hon⟩
  · rintro ⟨i,⟨hi,lt⟩,hon⟩
    exact ⟨w.getD i false,⟨i,hi,rfl⟩,(kept _ _ i lt).symm.trans hon⟩

theorem eval_laws (gs : List Gate) (w : List Bool) : Laws (fun j => (execute gs w).getD j false) w.length gs := by
  induction gs generalizing w with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨transition gs g w,?_⟩
    have eq : w.length+1 = (stage w g).length := by simp [stage]
    rw [eq]
    exact ih (stage w g)

def singleton (n j : Nat) := List.ofFn fun i : Fin n => decide (i.val=j)
theorem physical_frontier {n : Nat} (D : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 D)
    (ho : D.output<n+D.size) (hs : ∀ i<n,D.eval (singleton n i)=false) :
    let p := plan n D.gates {D.output}
    2*p.ands.length≤p.removed.length+1 ∧
    ∀x : Fin n → Bool, D.eval (List.ofFn x)=true ↔
      ∃i∈p.ands, PEqualNP.BlindGate.wireValue D n x i=true := by
  have hprobe (i : Nat) (hi : i<n) : ∃w : Nat→Bool,Laws w n D.gates ∧ w i=true ∧ w D.output=false := by
    let z := singleton n i
    have eq : z.length=n := by simp [z,singleton]
    refine ⟨fun j => (execute D.gates z).getD j false,eq ▸ eval_laws D.gates z,?_,hs i hi⟩
    change (execute D.gates z).getD i false = true
    rw [kept D.gates z i (by omega)]
    simp [z,singleton,List.getD_eq_getElem?_getD,hi]
  obtain ⟨px,sem⟩ := exposed n D.gates D.output ho hprobe (fun g hg => (hm g hg).2)
  refine ⟨px,fun x=>?_⟩
  have hl := eval_laws D.gates (List.ofFn x)
  rw [List.length_ofFn] at hl
  exact sem _ hl


def inPlan (s : Plan) (j : Nat) : Prop := j∈s.pending ∨ j∈s.removed

theorem carry (n : Nat) (g : Gate) (s : Plan) (j : Nat) (h : inPlan s j) :
    inPlan (peel n g s) j := by
  classical
  by_cases sel : n∈s.pending
  · by_cases op : g.op=.or <;> by_cases same : j=n <;>
      simp only [inPlan,peel,sel,not_true_eq_false,if_false,op,if_true,Finset.mem_union,
        Finset.mem_erase,List.mem_cons] at * <;> tauto
  · simpa [peel,sel] using h

def off (w : Nat→Bool) (s : Plan) : Prop := (¬ hit w s) ∧ ∀ j∈s.removed, w j=false

theorem off_peel (w : Nat→Bool) (n : Nat) (g : Gate) (s : Plan)
    (law : orValue w n g) (base : off w s) : off w (peel n g s) := by
  classical
  refine ⟨fun h => base.1 ((hit_peel w n g s law).mp h),?_⟩
  intro j hj
  by_cases sel : n∈s.pending
  · have zero : w n=false := Bool.eq_false_iff.mpr fun on => base.1 (Or.inl ⟨n,sel,on⟩)
    by_cases op : g.op=.or <;>
      simp only [peel,sel,not_true_eq_false,if_false,op,if_true,List.mem_cons] at hj <;>
      rcases hj with rfl|inOld <;> first | exact zero | exact base.2 _ inOld
  · exact base.2 _ (by simpa [peel,sel] using hj)

theorem all_off (w : Nat→Bool) (n : Nat) (gs : List Gate) (t : Finset Nat)
    (law : Laws w n gs) (reject : ∀i∈t,w i=false) : off w (plan n gs t) := by
  induction gs generalizing n with
  | nil =>
    constructor
    · intro hh
      obtain ⟨j,hj,hon⟩ := (hit_plan w n [] t trivial).mp hh
      exact Bool.noConfusion (hon.symm.trans (reject j hj))
    · simp [plan]
  | cons g gs ih => exact off_peel _ _ _ _ law.1 (ih _ law.2)

theorem tip_range (n : Nat) (gs : List Gate) (t : Finset Nat) :
    ∀ j∈(plan n gs t).removed, n≤j ∧ j<n+gs.length := by
  induction gs generalizing n with
  | nil => simp [plan]
  | cons g gs ih =>
    let s := plan (n+1) gs t
    intro j hj
    change j∈(peel n g s).removed at hj
    have later (h : j∈s.removed) := ih (n+1) j h
    by_cases sel : n∈s.pending
    · by_cases op : g.op=.or <;>
        simp only [peel,sel,not_true_eq_false,if_false,op,if_true,List.mem_cons] at hj <;>
        rcases hj with rfl|hm <;> simp only [List.length_cons] <;> first | omega | have := later hm; omega
    · have := later (by simpa [peel,sel] using hj)
      simp only [List.length_cons]
      omega

theorem closed (n : Nat) (gs : List Gate) (t : Finset Nat) (d : Nat) (g : Gate)
    (hg : gs[d]?=some g) (op : g.op=.or) (hv : n+d∈(plan n gs t).removed) :
    ∀j∈valid (n+d) g, inPlan (plan n gs t) j := by
  classical
  induction gs generalizing n d with
  | nil => simp at hg
  | cons a gs ih =>
    let s := plan (n+1) gs t
    change n+d∈(peel n a s).removed at hv
    cases d with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hg
      subst a
      simp only [Nat.add_zero] at hv ⊢
      by_cases sel : n∈s.pending
      · intro j hj
        change inPlan (peel n g s) j
        exact Or.inl (by simp [peel,sel,op,hj])
      · have later : n∈s.removed := by simpa [peel,sel] using hv
        have bad := (tip_range (n+1) gs t n later).1
        omega
    | succ d =>
      have eq : n+(d+1)=n+1+d := by omega
      have ne : n+1+d≠n := by omega
      rw [eq] at hv ⊢
      have later : n+1+d∈s.removed := by
        by_cases sel : n∈s.pending
        · by_cases op0 : a.op=.or <;> simpa [peel,sel,op0,ne] using hv
        · simpa [peel,sel] using hv
      intro j hj
      exact carry n a s j (ih (n+1) d (by simpa using hg) later j hj)
end PEqualNP.Outside.L_meta_17872.Frontier
