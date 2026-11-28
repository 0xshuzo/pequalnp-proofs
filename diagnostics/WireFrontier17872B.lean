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
    rw [kept _ _ _ (by omega)]
    simp [z,singleton,List.getD_eq_getElem?_getD,hi]
  obtain ⟨px,sem⟩ := exposed n D.gates D.output ho hprobe (fun g hg => (hm g hg).2)
  refine ⟨px,fun x=>?_⟩
  have hl := eval_laws D.gates (List.ofFn x)
  rw [List.length_ofFn] at hl
  exact sem _ hl

end PEqualNP.Outside.L_meta_17872.Frontier
