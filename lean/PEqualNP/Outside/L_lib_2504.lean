import PEqualNP.Defs

/- Cut the circuit at each shared gate, replacing its uses by the fixed
   diagonal signature. The sum of the raw reads in the cut blocks and
   output block equals the original raw read count. Every exceptional
   shared gate contributes at least one raw read to that sum. Discarding
   the true shared-gate blocks pays for these reads; the remaining blocks
   detect exactly when at least two selected variables are true. -/

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds

def wireFold (step : List α → Gate → α) (gates : List Gate) (inputs : List α) : List α :=
  gates.foldl (fun wires gate => wires ++ [step wires gate]) inputs

theorem wireFold_length (step : List α → Gate → α) (gates : List Gate) (inputs : List α) :
    (wireFold step gates inputs).length = inputs.length+gates.length := by
  induction gates generalizing inputs with
  | nil => simp [wireFold]
  | cons g rest ih =>
    change (wireFold step rest (inputs ++ [step inputs g])).length = inputs.length+(g::rest).length
    rw [ih]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem wireFold_input (step : List α → Gate → α) (gates : List Gate) (inputs : List α) (i : Nat)
    (before : i < inputs.length) (fallback : α) :
    (wireFold step gates inputs).getD i fallback = inputs.getD i fallback := by
  induction gates generalizing inputs with
  | nil => rfl
  | cons g rest ih =>
    change (wireFold step rest (inputs ++ [step inputs g])).getD i fallback = _
    rw [ih _ (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left before]

theorem wireFold_gate (step : List α → Gate → α) (gates : List Gate) (inputs : List α) (j : Nat)
    (present : j < gates.length) (fallback : α) :
    (wireFold step gates inputs).getD (inputs.length+j) fallback =
      step (wireFold step (gates.take j) inputs) gates[j] := by
  induction j generalizing gates inputs with
  | zero =>
    cases gates with
    | nil => simp at present
    | cons first rest =>
      change (wireFold step rest (inputs ++ [step inputs first])).getD inputs.length fallback = step inputs first
      rw [wireFold_input _ _ _ _ (by simp)]
      simp [List.getD_eq_getElem?_getD]
  | succ j ih =>
    cases gates with
    | nil => simp at present
    | cons first rest =>
      have earlier : j < rest.length := by simpa using present
      change (wireFold step rest (inputs ++ [step inputs first])).getD (inputs.length+(j+1)) fallback =
        step (wireFold step (rest.take j) (inputs ++ [step inputs first])) rest[j]
      have length : inputs.length+(j+1) = (inputs ++ [step inputs first]).length+j := by simp; omega
      rw [length]
      exact ih rest (inputs ++ [step inputs first]) (by simpa using present)


theorem wireFold_append (step : List α → Gate → α) (left right : List Gate) (inputs : List α) :
    wireFold step (left ++ right) inputs = wireFold step right (wireFold step left inputs) := by
  simp [wireFold,List.foldl_append]

theorem wireFold_take_read (step : List α → Gate → α) (gates : List Gate) (inputs : List α)
    (k a : Nat) (before : a < (wireFold step (gates.take k) inputs).length) (fallback : α) :
    (wireFold step (gates.take k) inputs).getD a fallback =
      (wireFold step gates inputs).getD a fallback := by
  nth_rw 2 [← List.take_append_drop k gates]
  rw [wireFold_append,wireFold_input _ _ _ _ before]

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm
open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

def pins (C : Circuit) : List Nat := C.gates.flatMap (fun gate => gate.inputs) ++ [C.output]

def forks (N : Nat) (C : Circuit) : Finset Nat :=
  (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (N+j))

def gateBody (read : Nat → Bool) (gate : Gate) : Bool :=
  gate.op.eval (gate.inputs.map read)

def rewriteStep (N : Nat) (select : Nat → Option Bool) (w : List Bool) (gate : Gate) : Bool :=
  (select (w.length-N)).getD (gateBody (fun a => w.getD a false) gate)

def replay (N : Nat) (C : Circuit) (select : Nat → Option Bool) (inputs : List Bool) : List Bool :=
  wireFold (rewriteStep N select) C.gates inputs

theorem deterministic_wires (N : Nat) (C : Circuit) (inputs : List Bool) :
    replay N C (fun _ => none) inputs = C.wires inputs := rfl

theorem replay_raw {N : Nat} {C : Circuit} {select : Nat → Option Bool} {inputs : List Bool}
    {i : Nat} (input : i < inputs.length) :
    (replay N C select inputs).getD i false = inputs.getD i false :=
  wireFold_input _ _ _ _ input _

theorem eval_gate_map_congr {x y : Nat → Bool} {gate : Gate}
    (same : ∀ a ∈ gate.inputs, x a = y a) : gateBody x gate = gateBody y gate := by
  unfold gateBody
  rw [List.map_congr_left same]

theorem body_increase {gate : Gate} (op : gate.op = GateOp.and ∨ gate.op = GateOp.or)
    {x y : Nat → Bool} (increase : ∀ a ∈ gate.inputs, x a = true → y a = true) :
    gateBody x gate = true → gateBody y gate = true := by
  rcases op with h | h
  · simp only [gateBody,h,GateOp.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp]
    intro all b a mem equal
    exact equal ▸ increase a mem (all (x a) a mem rfl)
  · simp only [gateBody,h,GateOp.eval,List.any_eq_true,List.mem_map]
    rintro ⟨_,⟨a,mem,rfl⟩,on⟩
    exact ⟨y a,⟨a,mem,rfl⟩,increase a mem on⟩

theorem replay_gate {N : Nat} {C : Circuit} (back : ReadsBack N C)
    {select : Nat → Option Bool} {inputs : List Bool} (len : inputs.length = N)
    (j : Nat) (present : j < C.gates.length) :
    (replay N C select inputs).getD (N+j) false =
      (select j).getD (gateBody (fun a => (replay N C select inputs).getD a false) C.gates[j]) := by
  let step := rewriteStep N select
  let prefixValues := wireFold step (C.gates.take j) inputs
  have length : prefixValues.length = N+j := by
    simp [prefixValues,wireFold_length,len,Nat.min_eq_left (Nat.le_of_lt present)]
  have atGate := wireFold_gate step C.gates inputs j present false
  rw [len] at atGate
  change (replay N C select inputs).getD (N+j) false = _ at atGate
  rw [atGate]
  change (select (prefixValues.length-N)).getD
    (gateBody (fun a => prefixValues.getD a false) C.gates[j]) = _
  rw [length, Nat.add_sub_cancel_left]
  congr 1
  apply eval_gate_map_congr
  intro a slot
  have reads : a < N+j := back j present a (by simpa [gateAt,List.getElem?_eq_getElem present] using slot)
  have before : a < prefixValues.length := by rwa [length]
  exact wireFold_take_read step _ _ _ _ before false

theorem gate_op {C : Circuit} (ops : AndOrOnly C) (j : Nat) (present : j < C.gates.length) :
    C.gates[j].op = GateOp.and ∨ C.gates[j].op = GateOp.or :=
  ops _ (List.getElem_mem present)

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover

def signature {n : Nat} (C : Circuit) (i : Fin n) : Finset Nat :=
  (forks (n+n) C).filter (fun j => (C.wires (oneEach i i)).getD (n+n+j) false = true)

def freezeSelect (N : Nat) (C : Circuit) (S : Finset Nat) (j : Nat) : Option Bool :=
  if j ∈ forks N C then some (decide (j ∈ S)) else none

def frozen (N : Nat) (C : Circuit) (S : Finset Nat) : List Bool :=
  C.gates.foldl (fun w g =>
    let j := w.length - N
    let b := if j ∈ forks N C then decide (j ∈ S)
             else g.op.eval (g.inputs.map (fun a => w.getD a false))
    w ++ [b]) (List.replicate N false)

theorem frozen_eq_replay (N : Nat) (C : Circuit) (S : Finset Nat) :
    frozen N C S = replay N C (freezeSelect N C S) (List.replicate N false) := by
  unfold frozen replay wireFold
  congr 1
  funext w g
  simp only [rewriteStep,freezeSelect]
  split <;> rfl

def exceptional {n : Nat} (C : Circuit) (i : Fin n) : Finset Nat :=
  (signature C i).filter (fun j =>
    gateBody (fun a => (frozen (n+n) C (signature C i)).getD a false) (gateAt C j) = false)

theorem oneEach_length {n : Nat} (i j : Fin n) : (oneEach i j).length = n+n := by
  simp [oneEach]

theorem natural_gate {N : Nat} {C : Circuit} (back : ReadsBack N C)
    {inputs : List Bool} (len : inputs.length = N) (j : Nat) (present : j < C.gates.length) :
    (C.wires inputs).getD (N+j) false =
      gateBody (fun a => (C.wires inputs).getD a false) C.gates[j] := by
  simpa only [deterministic_wires,Option.getD_none] using
    replay_gate back (select := fun _ => none) len j present

theorem frozen_gate {N : Nat} {C : Circuit} (back : ReadsBack N C)
    (S : Finset Nat) (j : Nat) (present : j < C.gates.length) :
    (frozen N C S).getD (N+j) false =
      (freezeSelect N C S j).getD
        (gateBody (fun a => (frozen N C S).getD a false) C.gates[j]) := by
  simp only [frozen_eq_replay]
  exact replay_gate back (List.length_replicate ..) j present

theorem frozen_zero {N : Nat} {C : Circuit} {S : Finset Nat} {i : Nat} (raw : i < N) :
    (frozen N C S).getD i false = false := by
  have existsRaw : i < (List.replicate N false).length := by simpa using raw
  rw [frozen_eq_replay,replay_raw existsRaw]
  simp [List.getD_eq_getElem _ _ existsRaw]

theorem frozen_le_diagonal {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (i : Fin n) (a : Nat) (inRange : a < n+n+C.size) :
    (frozen (n+n) C (signature C i)).getD a false = true →
      (C.wires (oneEach i i)).getD a false = true := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases raw : a < n+n
    · rw [frozen_zero raw]
      simp
    · let j := a-(n+n)
      have wire : n+n+j = a := by dsimp [j]; omega
      have present : j < C.gates.length := by dsimp [Circuit.size,j] at *; omega
      rw [← wire,frozen_gate well.2.1 _ j present]
      by_cases aFork : j ∈ forks (n+n) C
      · simp only [freezeSelect,ite_eq_left aFork,Option.getD_some]
        intro on
        exact (Finset.mem_filter.mp (of_decide_eq_true on : j ∈ signature C i)).2
      · simp only [freezeSelect,ite_eq_right aFork,Option.getD_none]
        rw [natural_gate well.2.1 (oneEach_length i i) j present]
        apply body_increase (gate_op well.1 _ present)
        intro w read
        have prior : w < n+n+j :=
          well.2.1 j present w (by simpa [gateAt,List.getElem?_eq_getElem present] using read)
        rw [wire] at prior
        exact ih w prior (by omega)

theorem frozen_body_le_diagonal {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (i : Fin n) (j : Nat) (present : j < C.gates.length) :
    gateBody (fun a => (frozen (n+n) C (signature C i)).getD a false) C.gates[j] = true →
      (C.wires (oneEach i i)).getD (n+n+j) false = true := by
  rw [natural_gate well.2.1 (oneEach_length i i) j present]
  apply body_increase (gate_op well.1 j present)
  intro a member
  apply frozen_le_diagonal well i a
  have before : a < n+n+j :=
    well.2.1 j present a (by simpa [gateAt,List.getElem?_eq_getElem present] using member)
  have total : C.size = C.gates.length := rfl
  omega

theorem frozen_step_exception {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (i : Fin n) (j : Nat) (present : j < C.gates.length) :
    (frozen (n+n) C (signature C i)).getD (n+n+j) false =
      (gateBody (fun a => (frozen (n+n) C (signature C i)).getD a false) C.gates[j] ||
       decide (j ∈ exceptional C i)) := by
  rw [frozen_gate well.2.1 _ j present]
  by_cases fork : j ∈ forks (n+n) C
  · rw [freezeSelect,ite_eq_left fork,Option.getD_some]
    have atGate : gateAt C j = C.gates[j] := by simp [gateAt,List.getElem?_eq_getElem present]
    cases body : gateBody (fun a => (frozen (n+n) C (signature C i)).getD a false) C.gates[j]
    · have condition : j ∈ exceptional C i ↔ j ∈ signature C i := by
        constructor
        · exact fun h => (Finset.mem_filter.mp h).1
        · intro member
          exact Finset.mem_filter.mpr ⟨member,by rwa [atGate]⟩
      simp [condition]
    · have mark : j ∈ signature C i :=
        Finset.mem_filter.mpr ⟨fork,frozen_body_le_diagonal well i j present body⟩
      simp [mark]
  · have omitted : j ∉ exceptional C i := fun m =>
      fork (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
    simp [freezeSelect,fork,omitted]

theorem frozen_eq_at_of_exceptions_eq {n : Nat} {C : Circuit}
    (well : IsAO2 (n+n) C) {i j : Fin n} (same : exceptional C i = exceptional C j)
    (a : Nat) (inRange : a < n+n+C.size) :
    (frozen (n+n) C (signature C i)).getD a false =
      (frozen (n+n) C (signature C j)).getD a false := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases raw : a < n+n
    · rw [frozen_zero raw,frozen_zero raw]
    · let k := a-(n+n)
      have wire : n+n+k = a := by dsimp [k]; omega
      have present : k < C.gates.length := by dsimp [Circuit.size,k] at *; omega
      rw [← wire,frozen_step_exception well i k present,frozen_step_exception well j k present,same]
      congr 1
      apply eval_gate_map_congr
      intro w read
      have earlier : w < n+n+k :=
        well.2.1 k present w (by simpa [gateAt,List.getElem?_eq_getElem present] using read)
      rw [wire] at earlier
      exact ih w earlier (by omega)

theorem signature_eq_iff_exceptional_eq {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (i j : Fin n) : exceptional C i = exceptional C j ↔ signature C i = signature C j := by
  constructor
  · intro same
    ext k
    by_cases fork : k ∈ forks (n+n) C
    · have before : k < C.gates.length :=
        Finset.mem_range.mp (Finset.mem_filter.mp fork).1
      have eq := frozen_eq_at_of_exceptions_eq well same (n+n+k) (by
        change n+n+k < n+n+C.gates.length
        omega)
      rw [frozen_gate well.2.1 _ k before,frozen_gate well.2.1 _ k before] at eq
      simp only [freezeSelect,ite_eq_left fork,Option.getD_some] at eq
      constructor
      · intro left
        exact of_decide_eq_true (eq ▸ decide_eq_true left)
      · intro right
        exact of_decide_eq_true (eq.symm ▸ decide_eq_true right)
    · simp [signature,fork]
  · intro equal
    unfold exceptional
    rw [equal]

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds

inductive Term (n : Nat) where
  | const : Bool → Term n
  | var : Fin n → Term n
  | and : Term n → Term n → Term n
  | or : Term n → Term n → Term n

def Term.eval {n : Nat} : Term n → (Fin n → Bool) → Bool
  | .const bit, _ => bit
  | .var i, x => x i
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x

def Term.reads {n : Nat} (i : Fin n) : Term n → Nat
  | .const _ => 0
  | .var j => if j = i then 1 else 0
  | .and a b | .or a b => a.reads i + b.reads i

theorem Term.same_if_unread {n : Nat} (term : Term n) {x y : Fin n → Bool}
    (same : ∀ i, 0 < term.reads i → x i = y i) : term.eval x = term.eval y := by
  induction term with
  | const => rfl
  | var i => exact same i (by simp [reads])
  | and a b ihA ihB =>
    change (a.eval x && b.eval x) = (a.eval y && b.eval y)
    rw [ihA (fun i h => same i (by simp only [reads]; omega)),
      ihB (fun i h => same i (by simp only [reads]; omega))]
  | or a b ihA ihB =>
    change (a.eval x || b.eval x) = (a.eval y || b.eval y)
    rw [ihA (fun i h => same i (by simp only [reads]; omega)),
      ihB (fun i h => same i (by simp only [reads]; omega))]

def termBody {n : Nat} (read : Nat → Term n) (g : Gate) : Term n :=
  let left := read (g.inputs.getD 0 0)
  let right := read (g.inputs.getD 1 0)
  match g.op with
  | .and => .and left right
  | .or => .or left right
  | _ => .const false

private theorem gate_pair (g : Gate) (two : g.inputs.length = 2) :
    ∃ left right : Nat, g.inputs = [left,right] := by
  cases eq : g.inputs with
  | nil => simp [eq] at two
  | cons left remaining =>
    cases remaining with
    | nil => simp [eq] at two
    | cons right remaining =>
      cases remaining with
      | nil => exact ⟨left,right,rfl⟩
      | cons later rest => simp [eq] at two

theorem termBody_eval {n : Nat} (x : Fin n → Bool) (read : Nat → Term n) (g : Gate)
    (valid : g.op = .and ∨ g.op = .or) (two : g.inputs.length = 2) :
    (termBody read g).eval x = gateBody (fun a => (read a).eval x) g := by
  obtain ⟨left,right,eq⟩ := gate_pair g two
  rcases valid with op | op <;> simp [termBody,gateBody,eq,op,Term.eval,GateOp.eval]

theorem termBody_reads {n : Nat} (i : Fin n) (read : Nat → Term n) (g : Gate)
    (valid : g.op = .and ∨ g.op = .or) (two : g.inputs.length = 2) :
    (termBody read g).reads i = (g.inputs.map (fun a => (read a).reads i)).sum := by
  obtain ⟨left,right,eq⟩ := gate_pair g two
  rcases valid with op | op <;> simp [termBody,eq,op,Term.reads]

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.Represents

def rawTerms {n : Nat} (B : Finset (Fin n)) : List (Term n) :=
  let bank := List.ofFn (fun i : Fin n => if i ∈ B then Term.var i else Term.const false)
  bank ++ bank

def rawValues {n : Nat} (B : Finset (Fin n)) (x : Fin n → Bool) : List Bool :=
  let bank := List.ofFn (fun i : Fin n => if i ∈ B then x i else false)
  bank ++ bank

@[simp] theorem rawTerms_length {n : Nat} (B : Finset (Fin n)) :
    (rawTerms B).length = n+n := by simp [rawTerms]

@[simp] theorem rawValues_length {n : Nat} (B : Finset (Fin n)) (x : Fin n → Bool) :
    (rawValues B x).length = n+n := by simp [rawValues]

theorem rawTerms_eval {n : Nat} (B : Finset (Fin n)) (x : Fin n → Bool) :
    (rawTerms B).map (fun a => a.eval x) = rawValues B x := by
  have bank : ((fun a : Term n => a.eval x) ∘
      fun i : Fin n => if i ∈ B then Term.var i else Term.const false) =
      (fun i : Fin n => if i ∈ B then x i else false) := by
    funext i
    by_cases hi : i ∈ B <;> simp [hi,Term.eval]
  simp only [rawTerms,rawValues,List.map_append,List.map_ofFn,bank]

theorem rawValues_zero {n : Nat} (B : Finset (Fin n)) :
    rawValues B (fun _ => false) = List.replicate (n+n) false := by
  have bank : List.ofFn (fun i : Fin n => if i ∈ B then false else false) =
      List.replicate n false := by simp
  unfold rawValues
  dsimp only
  rw [bank,← List.replicate_add]

theorem rawValues_single {n : Nat} (B : Finset (Fin n)) (i : Fin n) (inside : i ∈ B) :
    rawValues B (fun j => decide (j = i)) = oneEach i i := by
  have bank : List.ofFn (fun j : Fin n => if j ∈ B then decide (j = i) else false) =
      List.ofFn (fun j : Fin n => decide (j = i)) := by
    congr 1
    funext j
    by_cases same : j = i
    · simp [same,inside]
    · simp [same]
  unfold rawValues oneEach
  dsimp only
  rw [bank]

def termStep {n : Nat} (C : Circuit) (S : Finset Nat) (w : List (Term n)) (g : Gate) : Term n :=
  let j := w.length-(n+n)
  if j ∈ forks (n+n) C then .const (decide (j ∈ S))
  else termBody (fun a => w.getD a (.const false)) g

def termTable {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) : List (Term n) :=
  wireFold (termStep C S) C.gates (rawTerms B)

def signal {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) (a : Nat) : Term n :=
  (termTable C B S).getD a (.const false)

def block {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) (j : Nat) : Term n :=
  termBody (signal C B S) (PEqualNP.MetaComplexity.NestedCover.gateAt C j)

private theorem termStep_eval {n : Nat} (C : Circuit) (S : Finset Nat) (w : List (Term n))
    (g : Gate) (op : g.op = .and ∨ g.op = .or) (binary : g.inputs.length = 2)
    (x : Fin n → Bool) :
    (termStep C S w g).eval x =
      rewriteStep (n+n) (freezeSelect (n+n) C S) (w.map (fun t => t.eval x)) g := by
  simp only [termStep,rewriteStep,freezeSelect,List.length_map]
  split
  · rfl
  · rw [Option.getD_none,termBody_eval _ _ _ op binary]
    apply eval_gate_map_congr
    intro a _
    exact (List.getD_map _ (.const false) (fun t : Term n => t.eval x)).symm

theorem eval_termTable {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (x : Fin n → Bool) :
    (termTable C B S).map (fun t => t.eval x) =
      replay (n+n) C (freezeSelect (n+n) C S) (rawValues B x) := by
  let times := rewriteStep (n+n) (freezeSelect (n+n) C S)
  have maps (gates : List Gate) (inputs : List (Term n))
      (valid : ∀ g ∈ gates, g.op = .and ∨ g.op = .or)
      (arity : ∀ g ∈ gates, g.inputs.length = 2) :
      (wireFold (termStep C S) gates inputs).map (fun t => t.eval x) =
        wireFold times gates (inputs.map (fun t => t.eval x)) := by
    induction gates generalizing inputs with
    | nil => rfl
    | cons g more ih =>
      change (wireFold (termStep C S) more (inputs ++ [termStep C S inputs g])).map
        (fun t => t.eval x) = _
      rw [ih _ (fun h mem => valid h (List.mem_cons_of_mem _ mem))
        (fun h mem => arity h (List.mem_cons_of_mem _ mem))]
      simp only [List.map_append,List.map_cons,List.map_nil]
      rw [termStep_eval C S inputs g (valid g (List.mem_cons_self ..)) (arity g (List.mem_cons_self ..)) x]
      rfl
  unfold termTable replay
  rw [← rawTerms_eval B x]
  exact maps _ _ well.1 well.2.2

theorem signal_eval {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (x : Fin n → Bool) (a : Nat) :
    (signal C B S a).eval x = (replay (n+n) C (freezeSelect (n+n) C S) (rawValues B x)).getD a false := by
  rw [← eval_termTable well B S x]
  exact (List.getD_map _ (.const false) (fun t : Term n => t.eval x)).symm

theorem block_eval {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (x : Fin n → Bool) (j : Nat) (real : j < C.size) :
    (block C B S j).eval x =
      gateBody (fun a => (replay (n+n) C (freezeSelect (n+n) C S) (rawValues B x)).getD a false)
        (PEqualNP.MetaComplexity.NestedCover.gateAt C j) := by
  have actual : PEqualNP.MetaComplexity.NestedCover.gateAt C j = C.gates[j] := by
    simp [PEqualNP.MetaComplexity.NestedCover.gateAt,List.getElem?_eq_getElem real]
  rw [block,actual,termBody_eval _ _ _ (gate_op well.1 j real)
    (well.2.2 _ (List.getElem_mem real))]
  apply eval_gate_map_congr
  intro a _
  exact signal_eval well _ _ _ _

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

theorem weighted_count (slots : List Nat) (weight : Nat → Nat) (bound : Nat)
    (inRange : ∀ a ∈ slots, a < bound) :
    (slots.map weight).sum = ∑ a ∈ Finset.range bound, slots.count a * weight a := by
  classical
  induction slots with
  | nil => simp
  | cons a rest ih =>
    have here : a ∈ Finset.range bound := Finset.mem_range.mpr (inRange a (List.mem_cons_self ..))
    have restBound (b) (seen : b ∈ rest) : b < bound :=
      inRange b (List.mem_cons_of_mem a seen)
    simp only [List.map_cons,List.sum_cons,List.count_cons,Nat.add_mul,
      Finset.sum_add_distrib,ih restBound]
    have single : (∑ b ∈ Finset.range bound, (if a == b then 1 else 0) * weight b) = weight a := by
      simp [beq_iff_eq,eq_comm (a := a),ite_mul,here]
    omega

theorem all_pins_bounded {N : Nat} {C : Circuit} (back : ReadsBack N C)
    (output : C.output < N+C.size) : ∀ a ∈ pins C, a < N+C.size := by
  intro a inPins
  rw [pins,List.mem_append] at inPins
  rcases inPins with gateRead | result
  · obtain ⟨g,member,reads⟩ := List.mem_flatMap.mp gateRead
    obtain ⟨j,bound,atGate⟩ := List.mem_iff_getElem.mp member
    have exactGate : gateAt C j = g := by
      simpa [gateAt,List.getElem?_eq_getElem bound] using atGate
    have before := back j bound a (exactGate.symm ▸ reads)
    change a < N+C.gates.length
    omega
  · simpa using (List.mem_singleton.mp result).symm ▸ output

theorem gateWeights_range (C : Circuit) (weight : Nat → Nat) :
    ((C.gates.flatMap (fun g => g.inputs)).map weight).sum =
      ∑ j ∈ Finset.range C.size, (((gateAt C j).inputs).map weight).sum := by
  generalize eq : C.gates = gates
  have sumRange (gs : List Gate) :
      ((gs.flatMap (fun g => g.inputs)).map weight).sum =
        ∑ j ∈ Finset.range gs.length,
          ((((gs.getD j ⟨GateOp.or,[]⟩).inputs).map weight).sum) := by
    induction gs with
    | nil => simp
    | cons g tail ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,
        Finset.sum_range_succ',List.getD_cons_zero,List.getD_cons_succ,ih]
      omega
  unfold Circuit.size
  simp only [gateAt,eq]
  exact sumRange gates

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm
open PEqualNP.MetaComplexity.NestedCover

def rawAtom {n : Nat} (B : Finset (Fin n)) (i : Fin n) : Term n :=
  if i ∈ B then Term.var i else Term.const false

theorem signal_left {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) (i : Fin n) :
    signal C B S i.val = rawAtom B i := by
  have input : i.val < (rawTerms B).length := by rw [rawTerms_length]; have := i.isLt; omega
  rw [signal,termTable,wireFold_input _ _ _ _ input]
  have bankLen : (List.ofFn (rawAtom B)).length = n := by simp
  change (List.ofFn (rawAtom B) ++ List.ofFn (rawAtom B)).getD i.val (.const false) = _
  rw [List.getD_append _ _ _ _ (by rw [bankLen]; exact i.isLt),List.getD_eq_getElem _ _ (by rw [bankLen]; exact i.isLt)]
  simp

theorem signal_right {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) (i : Fin n) :
    signal C B S (n+i.val) = rawAtom B i := by
  have input : n+i.val < (rawTerms B).length := by rw [rawTerms_length]; have := i.isLt; omega
  rw [signal,termTable,wireFold_input _ _ _ _ input]
  have bankLen : (List.ofFn (rawAtom B)).length = n := by simp
  change (List.ofFn (rawAtom B) ++ List.ofFn (rawAtom B)).getD (n+i.val) (.const false) = _
  rw [List.getD_append_right _ _ _ _ (by rw [bankLen]; omega),bankLen,Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by rw [bankLen]; exact i.isLt)]
  simp

theorem signal_gate {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (j : Nat) (before : j < C.size) :
    signal C B S (n+n+j) =
      if j ∈ forks (n+n) C then .const (decide (j ∈ S)) else block C B S j := by
  change j < C.gates.length at before
  have read := wireFold_gate (termStep C S) C.gates (rawTerms B) j before (.const false)
  rw [rawTerms_length] at read
  change signal C B S (n+n+j) = _ at read
  rw [read]
  let prior := wireFold (termStep C S) (C.gates.take j) (rawTerms B)
  have length : prior.length = n+n+j := by
    simp [prior,wireFold_length,Nat.min_eq_left (Nat.le_of_lt before)]
  change termStep C S prior C.gates[j] = _
  simp only [termStep,length,Nat.add_sub_cancel_left]
  by_cases fork : j ∈ forks (n+n) C
  · simp only [ite_eq_left fork]
  · simp only [ite_eq_right fork]
    have real : gateAt C j = C.gates[j] := by simp [gateAt,List.getElem?_eq_getElem before]
    have terms (a : Nat) (reads : a ∈ C.gates[j].inputs) : prior.getD a (.const false) = signal C B S a := by
      have smaller : a < n+n+j := well.2.1 j before a (by rwa [real])
      have earlier : a < prior.length := by rwa [length]
      exact wireFold_take_read _ _ _ _ _ earlier _
    rw [block,real]
    have two := well.2.2 C.gates[j] (List.getElem_mem before)
    have first : C.gates[j].inputs.getD 0 0 ∈ C.gates[j].inputs := by
      have before : 0 < C.gates[j].inputs.length := by omega
      rw [List.getD_eq_getElem _ _ before]
      exact List.getElem_mem before
    have second : C.gates[j].inputs.getD 1 0 ∈ C.gates[j].inputs := by
      have before : 1 < C.gates[j].inputs.length := by omega
      rw [List.getD_eq_getElem _ _ before]
      exact List.getElem_mem before
    simp only [termBody,terms _ first,terms _ second]

theorem block_weight {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (i : Fin n) (j : Nat) (before : j < C.size) :
    (block C B S j).reads i = ((gateAt C j).inputs.map (fun a => (signal C B S a).reads i)).sum := by
  have real : gateAt C j = C.gates[j] := by simp [gateAt,List.getElem?_eq_getElem before]
  rw [block,real]
  exact termBody_reads i _ _ (gate_op well.1 j before) (well.2.2 _ (List.getElem_mem before))

private theorem rawAtom_reads {n : Nat} (B : Finset (Fin n)) (i j : Fin n) :
    (rawAtom B j).reads i = if j.val = i.val ∧ i ∈ B then 1 else 0 := by
  by_cases equal : j = i
  · subst j
    by_cases inside : i ∈ B <;> simp [rawAtom,inside,Term.reads]
  · have distinct : j.val ≠ i.val := fun eq => equal (Fin.ext eq)
    by_cases inside : j ∈ B <;> simp [rawAtom,inside,Term.reads,distinct,equal]

private theorem raw_weight {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) (i : Fin n) :
    (∑ a ∈ Finset.range (n+n), (pins C).count a * (signal C B S a).reads i) =
      if i ∈ B then (pins C).count i.val+(pins C).count (n+i.val) else 0 := by
  classical
  rw [Finset.sum_range_add]
  let raw (j : Nat) := if j = i.val ∧ i ∈ B then 1 else 0
  have first : (∑ a ∈ Finset.range n, (pins C).count a * (signal C B S a).reads i) =
      ∑ a ∈ Finset.range n, (pins C).count a * raw a := by
    apply Finset.sum_congr rfl
    intro a ha
    let j : Fin n := ⟨a,Finset.mem_range.mp ha⟩
    change _ * (signal C B S j.val).reads i = _
    rw [signal_left C B S j]
    exact congrArg ((pins C).count a * ·) (rawAtom_reads B i j)
  have second : (∑ a ∈ Finset.range n, (pins C).count (n+a) * (signal C B S (n+a)).reads i) =
      ∑ a ∈ Finset.range n, (pins C).count (n+a) * raw a := by
    apply Finset.sum_congr rfl
    intro a ha
    let j : Fin n := ⟨a,Finset.mem_range.mp ha⟩
    change _ * (signal C B S (n+j.val)).reads i = _
    rw [signal_right C B S j]
    exact congrArg ((pins C).count (n+a) * ·) (rawAtom_reads B i j)
  rw [first,second]
  have mem : i.val ∈ Finset.range n := Finset.mem_range.mpr i.isLt
  by_cases yes : i ∈ B <;> simp [raw,yes,mul_ite,mem]

theorem fork_blocks_conserve_reads {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (outputBound : C.output < n+n+C.size)
    (validPins : ∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val))
    (B : Finset (Fin n)) (S : Finset Nat) (i : Fin n) :
    (∑ j ∈ forks (n+n) C, (block C B S j).reads i) + (signal C B S C.output).reads i =
      if i ∈ B then (pins C).count i.val+(pins C).count (n+i.val) else 0 := by
  classical
  let weight (a : Nat) := (signal C B S a).reads i
  let rootCost (j : Nat) := (block C B S j).reads i
  let total := if i ∈ B then (pins C).count i.val+(pins C).count (n+i.val) else 0
  let unshared := (Finset.range C.size).filter (fun j => j ∉ forks (n+n) C)
  have pinScore :=
    weighted_count (pins C) weight (n+n+C.size) (all_pins_bounded well.2.1 outputBound)
  have scoreA :
      ((pins C).map weight).sum = (∑ j ∈ Finset.range C.size, rootCost j) + weight C.output := by
    rw [pins,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      gateWeights_range]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact (block_weight well B S i j (Finset.mem_range.mp hj)).symm
  have scoreB :
      (∑ a ∈ Finset.range (n+n+C.size), (pins C).count a * weight a) =
        total+(∑ j ∈ unshared, rootCost j) := by
    rw [Finset.sum_range_add]
    have raw : ∑ a ∈ Finset.range (n+n), (pins C).count a * weight a = total :=
      raw_weight C B S i
    rw [raw]
    unfold unshared
    rw [Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have before : j < C.size := Finset.mem_range.mp hj
    have signalEq := signal_gate well B S j before
    by_cases fork : j ∈ forks (n+n) C
    · simp [weight,signalEq,fork,Term.reads]
    · have notTwo : ¬ 2 ≤ (pins C).count (n+n+j) := by
        intro many
        exact fork (Finset.mem_filter.mpr ⟨hj,many⟩)
      have present := validPins ⟨j,before⟩
      have once : (pins C).count (n+n+j) = 1 := by
        change 0 < (pins C).count (n+n+j) at present
        omega
      simp [weight,rootCost,signalEq,fork,once]
  rw [scoreA,scoreB] at pinScore
  have split : (∑ j ∈ forks (n+n) C, rootCost j) + (∑ j ∈ unshared, rootCost j) =
      ∑ j ∈ Finset.range C.size, rootCost j := by
    have index : (Finset.range C.size).filter (fun j => j ∈ forks (n+n) C) =
        forks (n+n) C := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨(Finset.mem_filter.mp h).1,h⟩⟩
    have summed := Finset.sum_filter_add_sum_filter_not (s := Finset.range C.size)
      (fun j => j ∈ forks (n+n) C) rootCost
    rwa [index] at summed
  rw [← split] at pinScore
  change (∑ j ∈ forks (n+n) C, rootCost j) + weight C.output = total
  omega

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover

private theorem reads_before {N : Nat} {C : Circuit} (back : ReadsBack N C)
    {j a : Nat} (real : j < C.size) (member : a ∈ C.gates[j].inputs) : a < N+j :=
  back j real a (by simpa [gateAt,List.getElem?_eq_getElem real] using member)

theorem replay_mono {N : Nat} {C : Circuit} {u v : List Bool}
    (well : IsAO2 N C) (uLen : u.length = N) (vLen : v.length = N)
    (select : Nat → Option Bool)
    (increasing : ∀ a < N, u.getD a false = true → v.getD a false = true)
    (a : Nat) (valid : a < N+C.size) :
    (replay N C select u).getD a false = true → (replay N C select v).getD a false = true := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases raw : a < N
    · rw [replay_raw (by rwa [uLen]),replay_raw (by rwa [vLen])]
      exact increasing a raw
    · let j := a-N
      have wire : N+j=a := by dsimp [j]; omega
      have real : j < C.size := by dsimp [j]; omega
      rw [← wire,replay_gate well.2.1 uLen j real,replay_gate well.2.1 vLen j real]
      cases choice : select j with
      | some b => simp
      | none =>
        simp only [Option.getD_none]
        apply body_increase (gate_op well.1 _ real)
        intro i member
        have below := reads_before well.2.1 real member
        rw [wire] at below
        exact ih i below (by omega)

theorem replay_agrees {N : Nat} {C : Circuit} {inputs : List Bool}
    (back : ReadsBack N C) (len : inputs.length = N) (select : Nat → Option Bool)
    (overrides : ∀ j < C.size, ∀ b, select j = some b →
      b = (C.wires inputs).getD (N+j) false)
    (a : Nat) (valid : a < N+C.size) :
    (replay N C select inputs).getD a false = (C.wires inputs).getD a false := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases raw : a < N
    · rw [← deterministic_wires N C inputs,replay_raw (by rwa [len]),replay_raw (by rwa [len])]
    · let j := a-N
      have wire : N+j=a := by dsimp [j]; omega
      have real : j < C.size := by dsimp [j]; omega
      rw [← wire,replay_gate back len j real]
      cases selected : select j with
      | some b => exact overrides j real b selected
      | none =>
        simp only [Option.getD_none]
        rw [natural_gate back len j real]
        apply eval_gate_map_congr
        intro i member
        have below := reads_before back real member
        rw [wire] at below
        exact ih i below (by omega)

theorem diag_replay_agrees {n : Nat} {C : Circuit} (back : ReadsBack (n+n) C)
    (i : Fin n) (a : Nat) (valid : a < n+n+C.size) :
    (replay (n+n) C (freezeSelect (n+n) C (signature C i)) (oneEach i i)).getD a false =
      (C.wires (oneEach i i)).getD a false := by
  apply replay_agrees back (oneEach_length i i) _ ?_ a valid
  intro j _ b selected
  by_cases fork : j ∈ forks (n+n) C
  · simp only [freezeSelect,ite_eq_left fork,Option.some.injEq] at selected
    rw [← selected]
    by_cases bit : (C.wires (oneEach i i)).getD (n+n+j) false = true
    · simp [signature,fork,bit]
    · have off : (C.wires (oneEach i i)).getD (n+n+j) false = false :=
        Bool.eq_false_iff.mpr bit
      simp [signature,fork,off]
  · simp [freezeSelect,fork] at selected

theorem natural_le_closed {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (B : Finset (Fin n)) (S : Finset Nat) (x : Fin n → Bool)
    (closed : ∀ j ∈ forks (n+n) C, j ∉ S → (block C B S j).eval x = false)
    (a : Nat) (valid : a < n+n+C.size) :
    (C.wires (rawValues B x)).getD a false = true → (signal C B S a).eval x = true := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [signal_eval well]
    by_cases raw : a < n+n
    · have input : a < (rawValues B x).length := by simpa using raw
      rw [← deterministic_wires (n+n) C (rawValues B x),replay_raw input,replay_raw input]
      exact id
    · let j := a-(n+n)
      have wire : n+n+j=a := by dsimp [j]; omega
      have real : j < C.size := by dsimp [j]; omega
      rw [← wire,replay_gate well.2.1 (rawValues_length B x) j real,
        natural_gate well.2.1 (rawValues_length B x) j real]
      have greater :
          gateBody (fun i => (C.wires (rawValues B x)).getD i false) C.gates[j] = true →
          gateBody (fun i => (replay (n+n) C (freezeSelect (n+n) C S) (rawValues B x)).getD i false)
            C.gates[j] = true := by
        apply body_increase (gate_op well.1 j real)
        intro i read yes
        have below := reads_before well.2.1 real read
        rw [wire] at below
        rw [← signal_eval well B S x i]
        exact ih i below (by omega) yes
      by_cases fork : j ∈ forks (n+n) C
      · simp only [freezeSelect,ite_eq_left fork,Option.getD_some]
        by_cases pinned : j ∈ S
        · simp [pinned]
        · intro actual
          have Body := greater actual
          have equalGate : gateAt C j = C.gates[j] := by simp [gateAt,List.getElem?_eq_getElem real]
          have h := closed j fork pinned
          rw [block_eval well B S x j real,equalGate,Body] at h
          contradiction
      · simp only [freezeSelect,ite_eq_right fork,Option.getD_none]
        exact greater

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover

def bankValues {n : Nat} (x y : Fin n → Bool) : List Bool := List.ofFn x ++ List.ofFn y

private theorem bank_left {n : Nat} (x y : Fin n → Bool) (i : Fin n) :
    (bankValues x y).getD i.val false = x i := by
  unfold bankValues
  have before : i.val < (List.ofFn x).length := by simpa using i.isLt
  rw [List.getD_append _ _ _ _ before,List.getD_eq_getElem _ _ before]
  simp

private theorem bank_right {n : Nat} (x y : Fin n → Bool) (i : Fin n) :
    (bankValues x y).getD (n+i.val) false = y i := by
  unfold bankValues
  have before : i.val < (List.ofFn y).length := by simpa using i.isLt
  rw [List.getD_append_right _ _ _ _ (by simp),List.length_ofFn,Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ before]
  simp

private theorem bank_compare {n : Nat} {x y x' y' : Fin n → Bool}
    (left : ∀ i, x i = true → x' i = true) (right : ∀ i, y i = true → y' i = true)
    (a : Nat) (raw : a < n+n) :
    (bankValues x y).getD a false = true → (bankValues x' y').getD a false = true := by
  by_cases isLeft : a < n
  · let i : Fin n := ⟨a,isLeft⟩
    change (bankValues x y).getD i.val false = true →
      (bankValues x' y').getD i.val false = true
    rw [bank_left,bank_left]
    exact left i
  · let i : Fin n := ⟨a-n,by omega⟩
    have loc : n+i.val = a := by dsimp [i]; omega
    rw [← loc,bank_right,bank_right]
    exact right i

private theorem rawValues_increase {n : Nat} {B : Finset (Fin n)} {x y : Fin n → Bool}
    (compare : ∀ i ∈ B, x i = true → y i = true) (a : Nat) (range : a < n+n) :
    (rawValues B x).getD a false = true → (rawValues B y).getD a false = true := by
  have each (i : Fin n) : (if i ∈ B then x i else false) = true →
      (if i ∈ B then y i else false) = true := by
    by_cases h : i ∈ B
    · simpa [h] using compare i h
    · simp [h]
  exact bank_compare each each a range

private theorem oneEach_below {n : Nat} {B : Finset (Fin n)} {x : Fin n → Bool}
    (i j : Fin n) (hi : i ∈ B) (hj : j ∈ B) (xi : x i = true) (xj : x j = true)
    (a : Nat) (range : a < n+n) :
    (oneEach i j).getD a false = true → (rawValues B x).getD a false = true := by
  apply bank_compare (fun k h => ?_) (fun k h => ?_) a range
  · have equal : k = i := of_decide_eq_true h
    simpa [equal,hi] using xi
  · have equal : k = j := of_decide_eq_true h
    simpa [equal,hj] using xj

def Term.orBlocks {n : Nat} (piece : Nat → Term n) : List Nat → Term n → Term n
  | [], output => output
  | first::rest, output => .or (piece first) (orBlocks piece rest output)

theorem Term.orBlocks_false {n : Nat} (piece : Nat → Term n) (roots : List Nat) (output : Term n)
    (x : Fin n → Bool) :
    (Term.orBlocks piece roots output).eval x = false ↔
      output.eval x = false ∧ ∀ j ∈ roots, (piece j).eval x = false := by
  induction roots with
  | nil => simp [orBlocks]
  | cons j rest ih =>
    simp only [orBlocks,eval,Bool.or_eq_false_iff,ih,List.mem_cons,forall_eq_or_imp]
    tauto

theorem Term.orBlocks_reads {n : Nat} (piece : Nat → Term n) (roots : List Nat) (output : Term n)
    (i : Fin n) :
    (Term.orBlocks piece roots output).reads i = (roots.map (fun j => (piece j).reads i)).sum +
      output.reads i := by
  induction roots with
  | nil => simp [orBlocks]
  | cons j rest ih => simp [orBlocks,reads,ih,Nat.add_assoc]

def keptForks (N : Nat) (C : Circuit) (S : Finset Nat) : Finset Nat := forks N C \ S

noncomputable def thresholdTerm {n : Nat} (C : Circuit) (B : Finset (Fin n)) (S : Finset Nat) : Term n :=
  Term.orBlocks (block C B S) (keptForks (n+n) C S).toList (signal C B S C.output)

private theorem signal_single {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (B : Finset (Fin n)) (i : Fin n) (hi : i ∈ B) (a : Nat) (valid : a < n+n+C.size) :
    (signal C B (signature C i) a).eval (fun j => decide (j = i)) =
      (C.wires (oneEach i i)).getD a false := by
  rw [signal_eval well,rawValues_single B i hi]
  exact diag_replay_agrees well.2.1 i a valid

theorem block_single {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (B : Finset (Fin n)) (i : Fin n) (hi : i ∈ B) (j : Nat) (real : j < C.size) :
    (block C B (signature C i) j).eval (fun k => decide (k = i)) =
      (C.wires (oneEach i i)).getD (n+n+j) false := by
  rw [block_eval well _ _ _ j real,rawValues_single B i hi,
    natural_gate well.2.1 (oneEach_length i i) j real]
  have exactGate : gateAt C j = C.gates[j] := by simp [gateAt,List.getElem?_eq_getElem real]
  rw [exactGate]
  apply eval_gate_map_congr
  intro a member
  have reads : a < n+n+j := well.2.1 j real a (by rwa [exactGate])
  exact diag_replay_agrees well.2.1 i a (by omega)

private theorem low_input_has_reference {n : Nat} (B : Finset (Fin n)) (size : 2 ≤ B.card)
    (x : Fin n → Bool) (small : (B.filter (fun j => x j = true)).card ≤ 1) :
    ∃ i ∈ B, ∀ j ∈ B, x j = true → decide (j = i) = true := by
  classical
  let here := B.filter (fun j => x j = true)
  by_cases nonempty : here.Nonempty
  · obtain ⟨i,member⟩ := nonempty
    refine ⟨i,(Finset.mem_filter.mp member).1,?_⟩
    intro j hj on
    exact decide_eq_true (Finset.card_le_one.mp small j (Finset.mem_filter.mpr ⟨hj,on⟩) i member)
  · obtain ⟨i,member⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    refine ⟨i,member,?_⟩
    intro j hj on
    exact False.elim (nonempty ⟨j,Finset.mem_filter.mpr ⟨hj,on⟩⟩)

theorem threshold_correct {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (outputBound : C.output < n+n+C.size)
    (rep : Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (B : Finset (Fin n)) (size : 2 ≤ B.card) (S : Finset Nat)
    (shared : ∀ i ∈ B, signature C i = S) (x : Fin n → Bool) :
    (thresholdTerm C B S).eval x = decide (2 ≤ (B.filter (fun i => x i = true)).card) := by
  classical
  by_cases enough : 2 ≤ (B.filter (fun i => x i = true)).card
  · rw [decide_eq_true enough]
    by_contra notTrue
    have saysFalse := Bool.eq_false_iff.mpr notTrue
    have closed := (Term.orBlocks_false _ _ _ _).mp saysFalse
    obtain ⟨i,hi,j,hj,different⟩ := Finset.one_lt_card.mp enough
    have iB := (Finset.mem_filter.mp hi).1
    have jB := (Finset.mem_filter.mp hj).1
    have onI := (Finset.mem_filter.mp hi).2
    have onJ := (Finset.mem_filter.mp hj).2
    have original : (C.wires (oneEach i j)).getD C.output false = true := by
      change C.eval (oneEach i j) = true
      rw [rep i j]
      exact decide_eq_true different
    have elevated :=
      replay_mono well (oneEach_length i j) (rawValues_length B x) (fun _ => none)
        (fun a small => oneEach_below i j iB jB onI onJ a small) C.output outputBound
    simp only [deterministic_wires] at elevated
    have cutClosed (k) (kFork : k ∈ forks (n+n) C) (off : k ∉ S) :
        (block C B S k).eval x = false :=
      closed.2 k (by simpa [keptForks] using Finset.mem_sdiff.mpr ⟨kFork,off⟩)
    have opened := natural_le_closed well B S x cutClosed C.output outputBound (elevated original)
    rw [closed.1] at opened
    contradiction
  · rw [decide_eq_false enough]
    apply (Term.orBlocks_false _ _ _ _).mpr
    obtain ⟨i,iB,below⟩ := low_input_has_reference B size x (by omega)
    let single : Fin n → Bool := fun j => decide (j = i)
    have grows := replay_mono well (rawValues_length B x) (rawValues_length B single)
      (freezeSelect (n+n) C S) (fun w valid => rawValues_increase below w valid)
    have strong (a : Nat) (valid : a < n+n+C.size) :
        (signal C B S a).eval x = true → (signal C B S a).eval single = true := by
      simp only [signal_eval well]
      exact grows a valid
    constructor
    · apply Bool.eq_false_iff.mpr
      intro proposed
      have onSingle := strong C.output outputBound proposed
      rw [← shared i iB,signal_single well B i iB C.output outputBound] at onSingle
      change C.eval (oneEach i i) = true at onSingle
      rw [rep i i] at onSingle
      simp at onSingle
    · intro j mem
      have realMem : j ∈ keptForks (n+n) C S := by simpa using mem
      have real : j < C.size :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp realMem).1).1
      have outside : j ∉ S := (Finset.mem_sdiff.mp realMem).2
      apply Bool.eq_false_iff.mpr
      intro proposed
      have lifted : (block C B S j).eval single = true := by
        unfold block at proposed ⊢
        have gEq : gateAt C j = C.gates[j] := by simp [gateAt,List.getElem?_eq_getElem real]
        rw [gEq,termBody_eval _ _ _ (gate_op well.1 j real) (well.2.2 _ (List.getElem_mem real))] at proposed ⊢
        apply body_increase (gate_op well.1 j real) ?_ proposed
        intro a read
        apply strong a
        have bound := well.2.1 j real a (by rwa [gEq])
        omega
      rw [← shared i iB,block_single well B i iB j real] at lifted
      have marked : j ∈ signature C i :=
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp realMem).1,lifted⟩
      exact outside (shared i iB ▸ marked)

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm

def rawBill {n : Nat} (C : Circuit) (i : Fin n) : Nat :=
  (pins C).count i.val + (pins C).count (n+i.val)

theorem exceptional_reads_positive {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (B : Finset (Fin n)) (i : Fin n) (inside : i ∈ B) (j : Nat) (hit : j ∈ exceptional C i) :
    0 < (block C B (signature C i) j).reads i := by
  have sig := (Finset.mem_filter.mp hit).1
  have fork := (Finset.mem_filter.mp sig).1
  have real : j < C.size := Finset.mem_range.mp (Finset.mem_filter.mp fork).1
  have on : (block C B (signature C i) j).eval (fun k => decide (k = i)) = true := by
    rw [block_single well B i inside j real]
    exact (Finset.mem_filter.mp sig).2
  have off : (block C B (signature C i) j).eval (fun _ => false) = false := by
    rw [block_eval well _ _ _ j real,rawValues_zero,← frozen_eq_replay]
    exact (Finset.mem_filter.mp hit).2
  by_contra missing
  have equal := (block C B (signature C i) j).same_if_unread
    (x := fun k => decide (k = i)) (y := fun _ => false) (by
      intro k used
      have distinct : k ≠ i := fun eq => missing (eq ▸ used)
      exact decide_eq_false distinct)
  rw [on,off] at equal
  contradiction

theorem exceptional_bounded {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (outputBound : C.output < n+n+C.size)
    (validPins : ∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val))
    (i : Fin n) : (exceptional C i).card ≤ rawBill C i := by
  let B : Finset (Fin n) := Finset.univ
  have inside : i ∈ B := Finset.mem_univ i
  let score (j : Nat) := (block C B (signature C i) j).reads i
  have accounted := fork_blocks_conserve_reads well outputBound validPins B (signature C i) i
  rw [ite_eq_left inside] at accounted
  have included : exceptional C i ⊆ forks (n+n) C := by
    intro j seen
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp seen).1).1
  calc
    _ = ∑ j ∈ exceptional C i, 1 := by simp
    _ ≤ ∑ j ∈ exceptional C i, score j :=
      Finset.sum_le_sum (fun j hj => exceptional_reads_positive well B i inside j hj)
    _ ≤ ∑ j ∈ forks (n+n) C, score j := Finset.sum_le_sum_of_subset included
    _ ≤ _ := by unfold rawBill; dsimp [score]; omega

theorem threshold_reads {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (outputBound : C.output < n+n+C.size)
    (validPins : ∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val))
    (B : Finset (Fin n)) (S : Finset Nat)
    (shared : ∀ i ∈ B, signature C i = S) (i : Fin n) :
    (thresholdTerm C B S).reads i ≤
      (if i ∈ B then rawBill C i - (exceptional C i).card else 0) := by
  classical
  let roots := forks (n+n) C
  let kept := keptForks (n+n) C S
  let cost (j : Nat) := (block C B S j).reads i
  let output := (signal C B S C.output).reads i
  have measured : (thresholdTerm C B S).reads i = (∑ j ∈ kept, cost j)+output := by
    unfold thresholdTerm
    rw [Term.orBlocks_reads]
    congr 1
    simp [kept,cost]
  have total := fork_blocks_conserve_reads well outputBound validPins B S i
  change (∑ j ∈ roots, cost j)+output = if i ∈ B then rawBill C i else 0 at total
  have split : (∑ j ∈ roots ∩ S,cost j)+(∑ j ∈ kept,cost j) = ∑ j ∈ roots,cost j := by
    have positive : roots.filter (fun j => j ∈ S) = roots ∩ S := by ext; simp
    have negative : roots.filter (fun j => j ∉ S) = kept := by
      ext
      simp [roots,kept,keptForks]
    have balance := Finset.sum_filter_add_sum_filter_not roots (fun j => j ∈ S) cost
    rwa [positive,negative] at balance
  rw [measured]
  rw [← split] at total
  by_cases inside : i ∈ B
  · have included : exceptional C i ⊆ roots ∩ S := by
      intro j seen
      have signatureHere := (Finset.mem_filter.mp seen).1
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp signatureHere).1,shared i inside ▸ signatureHere⟩
    have waste : (exceptional C i).card ≤ ∑ j ∈ roots ∩ S,cost j := calc
      _ = ∑ j ∈ exceptional C i, 1 := by simp
      _ ≤ ∑ j ∈ exceptional C i,cost j := by
        apply Finset.sum_le_sum
        intro j hit
        have positive := exceptional_reads_positive well B i inside j hit
        change 1 ≤ (block C B S j).reads i
        rwa [← shared i inside]
      _ ≤ _ := Finset.sum_le_sum_of_subset included
    rw [ite_eq_left inside] at total ⊢
    omega
  · rw [ite_eq_right inside] at total ⊢
    omega

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

inductive Pure (n : Nat) where
  | var : Fin n → Pure n
  | and : Pure n → Pure n → Pure n
  | or : Pure n → Pure n → Pure n

def Pure.eval {n : Nat} : Pure n → (Fin n → Bool) → Bool
  | .var i, x => x i
  | .and a b, x => a.eval x && b.eval x
  | .or a b, x => a.eval x || b.eval x

def Pure.reads {n : Nat} (i : Fin n) : Pure n → Nat
  | .var j => if j = i then 1 else 0
  | .and a b | .or a b => a.reads i + b.reads i

abbrev Normal (n : Nat) := Sum Bool (Pure n)

def Normal.eval {n : Nat} : Normal n → (Fin n → Bool) → Bool
  | .inl b, _ => b
  | .inr t, x => t.eval x

def Normal.reads {n : Nat} (i : Fin n) : Normal n → Nat
  | .inl _ => 0
  | .inr t => t.reads i

def Normal.and {n : Nat} : Normal n → Normal n → Normal n
  | .inl false, _ => .inl false
  | .inl true, b => b
  | _, .inl false => .inl false
  | a, .inl true => a
  | .inr a, .inr b => .inr (.and a b)

def Normal.or {n : Nat} : Normal n → Normal n → Normal n
  | .inl false, b => b
  | .inl true, _ => .inl true
  | a, .inl false => a
  | _, .inl true => .inl true
  | .inr a, .inr b => .inr (.or a b)

private theorem Normal.and_eval {n : Nat} (a b : Normal n) (x : Fin n → Bool) :
    (a.and b).eval x = (a.eval x && b.eval x) := by
  cases a with
  | inl i => cases i <;> simp [Normal.and,Normal.eval]
  | inr a =>
    cases b with
    | inl j => cases j <;> simp [Normal.and,Normal.eval]
    | inr b => rfl

private theorem Normal.or_eval {n : Nat} (a b : Normal n) (x : Fin n → Bool) :
    (a.or b).eval x = (a.eval x || b.eval x) := by
  cases a with
  | inl i => cases i <;> simp [Normal.or,Normal.eval]
  | inr a =>
    cases b with
    | inl j => cases j <;> simp [Normal.or,Normal.eval]
    | inr b => rfl

private theorem Normal.and_reads {n : Nat} (a b : Normal n) (i : Fin n) :
    (a.and b).reads i ≤ a.reads i + b.reads i := by
  cases a with
  | inl a => cases a <;> simp [Normal.and,Normal.reads]
  | inr a =>
    cases b with
    | inl b => cases b <;> simp [Normal.and,Normal.reads]
    | inr b => exact Nat.le_refl _

private theorem Normal.or_reads {n : Nat} (a b : Normal n) (i : Fin n) :
    (a.or b).reads i ≤ a.reads i + b.reads i := by
  cases a with
  | inl a => cases a <;> simp [Normal.or,Normal.reads]
  | inr a =>
    cases b with
    | inl b => cases b <;> simp [Normal.or,Normal.reads]
    | inr b => exact Nat.le_refl _

def normalize {n : Nat} : Term n → Normal n
  | .const b => .inl b
  | .var i => .inr (.var i)
  | .and a b => (normalize a).and (normalize b)
  | .or a b => (normalize a).or (normalize b)

theorem normalize_eval {n : Nat} (a : Term n) (x : Fin n → Bool) :
    (normalize a).eval x = a.eval x := by
  induction a with
  | const bit => rfl
  | var i => rfl
  | and left right ihL ihR => simp [normalize,Term.eval,Normal.and_eval,ihL,ihR]
  | or left right ihL ihR => simp [normalize,Term.eval,Normal.or_eval,ihL,ihR]

theorem normalize_reads {n : Nat} (a : Term n) (i : Fin n) :
    (normalize a).reads i ≤ a.reads i := by
  induction a with
  | const bit => simp [normalize,Term.reads,Normal.reads]
  | var j => exact Nat.le_refl _
  | and a b iha ihb => exact ((normalize a).and_reads (normalize b) i).trans (Nat.add_le_add iha ihb)
  | or a b iha ihb => exact ((normalize a).or_reads (normalize b) i).trans (Nat.add_le_add iha ihb)

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm
open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

def joinCircuit (base : Nat) (op : GateOp) (left right : Circuit) : Circuit :=
  ⟨left.gates ++ right.gates ++ [⟨op,[left.output,right.output]⟩],
    base+left.size+right.size⟩

def Pure.compile {n : Nat} : Pure n → Nat → Circuit
  | .var i, _ => ⟨[],i.val⟩
  | .and a b, base =>
    let left := a.compile base
    joinCircuit base .and left (b.compile (base+left.size))
  | .or a b, base =>
    let left := a.compile base
    joinCircuit base .or left (b.compile (base+left.size))

@[simp] theorem join_size (base : Nat) (op : GateOp) (left right : Circuit) :
    (joinCircuit base op left right).size = left.size+right.size+1 := by
  simp [joinCircuit,Circuit.size,Nat.add_assoc]

theorem compile_out_bound {n : Nat} (t : Pure n) {base : Nat} (enough : n ≤ base) :
    (t.compile base).output < base+(t.compile base).size := by
  cases t with
  | var i => exact i.isLt.trans_le (by simpa [Pure.compile,Circuit.size] using enough)
  | and a b => simp [Pure.compile,joinCircuit,Circuit.size]; omega
  | or a b => simp [Pure.compile,joinCircuit,Circuit.size]; omega

theorem join_pin_count (base : Nat) (op : GateOp) (left right : Circuit) (w : Nat) :
    (pins (joinCircuit base op left right)).count w =
      (pins left).count w + (pins right).count w +
        (if base+left.size+right.size = w then 1 else 0) := by
  simp only [pins,joinCircuit,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.count_append,List.count_cons,List.count_nil,beq_iff_eq]
  omega

theorem compile_pin_nonraw {n : Nat} (t : Pure n) (base : Nat) (enough : n ≤ base)
    (w : Nat) (nonraw : n ≤ w) :
    (pins (t.compile base)).count w =
      if base ≤ w ∧ w < base+(t.compile base).size then 1 else 0 := by
  induction t generalizing base with
  | var i =>
    have not : ¬ i.val = w := by have := i.isLt; omega
    simp [Pure.compile,pins,Circuit.size,not]
  | and a b ihA ihB =>
    change (pins (joinCircuit base .and (a.compile base)
      (b.compile (base+(a.compile base).size)))).count w = _
    simp only [Pure.compile,join_pin_count,join_size,ihA base enough,
      ihB _ (by omega : n ≤ base+(a.compile base).size)]
    split_ifs <;> omega
  | or a b ihA ihB =>
    change (pins (joinCircuit base .or (a.compile base)
      (b.compile (base+(a.compile base).size)))).count w = _
    simp only [Pure.compile,join_pin_count,join_size,ihA base enough,
      ihB _ (by omega : n ≤ base+(a.compile base).size)]
    split_ifs <;> omega

theorem compile_pin_raw {n : Nat} (t : Pure n) (base : Nat) (enough : n ≤ base)
    (i : Fin n) : (pins (t.compile base)).count i.val = t.reads i := by
  induction t generalizing base with
  | var j => simp [Pure.compile,pins,Pure.reads,Fin.ext_iff,List.count_cons,beq_iff_eq]
  | and a b ihA ihB =>
    have not : base+(a.compile base).size+(b.compile (base+(a.compile base).size)).size ≠ i.val := by
      have := i.isLt
      omega
    simp [Pure.compile,join_pin_count,Pure.reads,not,ihA base enough,ihB _
      (by omega : n ≤ base+(a.compile base).size)]
  | or a b ihA ihB =>
    have not : base+(a.compile base).size+(b.compile (base+(a.compile base).size)).size ≠ i.val := by
      have := i.isLt
      omega
    simp [Pure.compile,join_pin_count,Pure.reads,not,ihA base enough,ihB _
      (by omega : n ≤ base+(a.compile base).size)]

private theorem readsBack_append {base out : Nat} {left right : List Gate}
    (l : ReadsBack base ⟨left,out⟩) (r : ReadsBack (base+left.length) ⟨right,out⟩) :
    ReadsBack base ⟨left++right,out⟩ := by
  intro j bound a read
  by_cases earlier : j < left.length
  · have inside : a ∈ (gateAt ⟨left,out⟩ j).inputs := by
      simpa [gateAt,List.getElem?_append_left earlier] using read
    exact l j earlier a inside
  · have rightIndex : j-left.length < right.length := by
      change j < (left++right).length at bound
      rw [List.length_append] at bound
      omega
    have inside : a ∈ (gateAt ⟨right,out⟩ (j-left.length)).inputs := by
      simpa [gateAt,List.getElem?_append_right (by omega : left.length ≤ j)] using read
    have result := r (j-left.length) rightIndex a inside
    omega

private theorem join_well {base : Nat} {op : GateOp} {left right : Circuit}
    (opOK : op = .and ∨ op = .or) (leftOK : IsAO2 base left)
    (rightOK : IsAO2 (base+left.size) right)
    (leftOut : left.output < base+left.size)
    (rightOut : right.output < base+left.size+right.size) :
    IsAO2 base (joinCircuit base op left right) := by
  have onGates (g : Gate) (hit : g ∈ (joinCircuit base op left right).gates) :
      (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 := by
    simp only [joinCircuit,List.mem_append,List.mem_singleton] at hit
    rcases hit with (a | b) | last
    · exact ⟨leftOK.1 g a,leftOK.2.2 g a⟩
    · exact ⟨rightOK.1 g b,rightOK.2.2 g b⟩
    · subst g; exact ⟨opOK,rfl⟩
  refine ⟨fun g hit => (onGates g hit).1,?_,fun g hit => (onGates g hit).2⟩
  have firstTwo : ReadsBack base ⟨left.gates ++ right.gates, (joinCircuit base op left right).output⟩ :=
    readsBack_append leftOK.2.1 rightOK.2.1
  apply readsBack_append firstTwo
  intro j valid a member
  have jZero : j = 0 := by
    change j < 1 at valid
    omega
  subst j
  change a ∈ [left.output,right.output] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  obtain rfl | rfl := member
  · change left.output < base+(left.gates++right.gates).length+0
    rw [List.length_append]
    change left.output < base+(left.size+right.size)+0
    omega
  · change right.output < base+(left.gates++right.gates).length+0
    rw [List.length_append]
    change right.output < base+(left.size+right.size)+0
    omega

theorem compile_well {n : Nat} (t : Pure n) (base : Nat) (enough : n ≤ base) :
    IsAO2 base (t.compile base) := by
  induction t generalizing base with
  | var i => simp [Pure.compile,IsAO2,AndOrOnly,ReadsBack]
  | and a b ihA ihB =>
    exact join_well (Or.inl rfl) (ihA base enough) (ihB _ (by omega))
      (compile_out_bound a enough) (compile_out_bound b (by omega))
  | or a b ihA ihB =>
    exact join_well (Or.inr rfl) (ihA base enough) (ihB _ (by omega))
      (compile_out_bound a enough) (compile_out_bound b (by omega))

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds

private def gateStep (wires : List Bool) (g : Gate) : Bool :=
  gateBody (fun i => wires.getD i false) g

theorem compiled_wires_length (C : Circuit) (inputs : List Bool) :
    (C.wires inputs).length = inputs.length+C.size :=
  wireFold_length gateStep C.gates inputs

theorem compiled_raw_value (C : Circuit) (inputs : List Bool) (i : Nat) (raw : i < inputs.length) :
    (C.wires inputs).getD i false = inputs.getD i false :=
  wireFold_input gateStep C.gates inputs i raw false

private theorem join_eval {base : Nat} {op : GateOp} {left right : Circuit}
    (inputs : List Bool) (length : inputs.length = base)
    (useLeft : left.output < base+left.size) :
    (joinCircuit base op left right).eval inputs =
      op.eval [left.eval inputs,right.eval (left.wires inputs)] := by
  let wires := right.wires (left.wires inputs)
  let root : Gate := ⟨op,[left.output,right.output]⟩
  have atRoot : wires.length = base+left.size+right.size := by
    simp only [wires,compiled_wires_length,length]
  have leftValue : wires.getD left.output false = left.eval inputs := by
    have before : left.output < (left.wires inputs).length := by
      simpa only [compiled_wires_length,length] using useLeft
    exact compiled_raw_value right (left.wires inputs) left.output before
  change (wireFold gateStep (left.gates++right.gates++[root]) inputs).getD
    (base+left.size+right.size) false = _
  rw [wireFold_append,wireFold_append]
  change (wires ++ [gateStep wires root]).getD (base+left.size+right.size) false = _
  rw [← atRoot]
  have lookup : (wires ++ [gateStep wires root]).getD wires.length false = gateStep wires root := by
    simp [List.getD_eq_getElem?_getD]
  rw [lookup]
  simp only [gateStep,gateBody,root,List.map_cons,List.map_nil]
  rw [leftValue]
  rfl

theorem compile_eval {n : Nat} (t : Pure n) (base : Nat) (enough : n ≤ base)
    (inputs : List Bool) (length : inputs.length = base)
    (x : Fin n → Bool) (reads : ∀ i : Fin n, inputs.getD i.val false = x i) :
    (t.compile base).eval inputs = t.eval x := by
  induction t generalizing base inputs with
  | var i => exact reads i
  | and a b ihA ihB =>
    let left := a.compile base
    have expanded : (left.wires inputs).length = base+left.size := by
      simp only [compiled_wires_length,length]
    have arrived (i : Fin n) : (left.wires inputs).getD i.val false = x i := by
      rw [compiled_raw_value _ _ _ (by rw [length]; have := i.isLt; omega),reads]
    change (joinCircuit base .and left (b.compile (base+left.size))).eval inputs = _
    rw [join_eval inputs length (compile_out_bound a enough),ihA base enough inputs length reads,
      ihB (base+left.size) (by omega) _ expanded arrived]
    simp [Pure.eval,GateOp.eval]
  | or a b ihA ihB =>
    let left := a.compile base
    have expanded : (left.wires inputs).length = base+left.size := by
      simp only [compiled_wires_length,length]
    have arrived (i : Fin n) : (left.wires inputs).getD i.val false = x i := by
      rw [compiled_raw_value _ _ _ (by rw [length]; have := i.isLt; omega),reads]
    change (joinCircuit base .or left (b.compile (base+left.size))).eval inputs = _
    rw [join_eval inputs length (compile_out_bound a enough),ihA base enough inputs length reads,
      ihB (base+left.size) (by omega) _ expanded arrived]
    simp [Pure.eval,GateOp.eval]

theorem compile_eval_ofFn {n : Nat} (t : Pure n) (x : Fin n → Bool) :
    (t.compile n).eval (List.ofFn x) = t.eval x := by
  apply compile_eval _ _ (Nat.le_refl _) _ (List.length_ofFn ..)
  intro i
  have known : i.val < (List.ofFn x).length := by simpa using i.isLt
  rw [List.getD_eq_getElem _ _ known]
  simp

end PEqualNP.Outside.L_lib_2504

namespace PEqualNP.Outside.L_lib_2504

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.Represents

theorem extract_circuit_with_budget {n : Nat} {C : Circuit} (well : IsAO2 (n+n) C)
    (outputBound : C.output < n+n+C.size)
    (validPins : ∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val))
    (rep : Represents (fun i j : Fin n => decide (i ≠ j)) C)
    (B : Finset (Fin n)) (size : 2 ≤ B.card)
    (same : ∀ i ∈ B, ∀ j ∈ B, exceptional C i = exceptional C j) :
    ∃ D : Circuit, IsAO2 n D ∧ D.output < n+D.size ∧
      (∀ j : Fin D.size, (pins D).count (n+j.val) = 1) ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) =
        decide (2 ≤ (B.filter (fun i => x i = true)).card)) ∧
      ∀ i : Fin n, (pins D).count i.val ≤
        (if i ∈ B then rawBill C i - (exceptional C i).card else 0) := by
  classical
  obtain ⟨a,member⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  let S := signature C a
  have shared (i : Fin n) (hi : i ∈ B) : signature C i = S :=
    (signature_eq_iff_exceptional_eq well i a).mp (same i hi a member)
  let expression := thresholdTerm C B S
  have correct (x : Fin n → Bool) :
      expression.eval x = decide (2 ≤ (B.filter (fun i => x i = true)).card) :=
    threshold_correct well outputBound rep B size S shared x
  cases compiled : normalize expression with
  | inl bit =>
    cases bit
    · have neither := normalize_eval expression (fun _ => true)
      rw [compiled] at neither
      have trueOn := correct (fun _ => true)
      simp [Normal.eval, size] at neither trueOn
      rw [trueOn] at neither
      contradiction
    · have neither := normalize_eval expression (fun _ => false)
      rw [compiled] at neither
      have off := correct (fun _ => false)
      simp [Normal.eval] at neither off
      rw [off] at neither
      contradiction
  | inr pure =>
    let D := pure.compile n
    refine ⟨D,compile_well pure n (Nat.le_refl _),compile_out_bound pure (Nat.le_refl _),?_,?_,?_⟩
    · intro j
      have ge : n ≤ n+j.val := by omega
      have before : n+j.val < n+(pure.compile n).size := by
        have bound := j.isLt
        dsimp [D] at bound
        omega
      rw [compile_pin_nonraw pure n (Nat.le_refl _) (n+j.val) ge,ite_eq_left ⟨ge,before⟩]
    · intro x
      rw [compile_eval_ofFn pure]
      have sameEval := normalize_eval expression x
      rw [compiled] at sameEval
      exact sameEval.trans (correct x)
    · intro i
      rw [compile_pin_raw pure n (Nat.le_refl _) i]
      have enough := normalize_reads expression i
      rw [compiled] at enough
      exact enough.trans (threshold_reads well outputBound validPins B S shared i)

end PEqualNP.Outside.L_lib_2504

open PEqualNP.Outside.L_lib_2504 in
theorem PEqualNP.Outside.L_lib_2504 :
  (
    let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      C.gates.flatMap (fun g => g.inputs) ++ [C.output]
    ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
      PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
      (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
      PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
      let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
      let q := fun (i : Fin n) => (pins C).count i.val + (pins C).count (n+i.val)
      let sig := fun (i : Fin n) => forks.filter (fun j =>
        (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true)
      let frozen := fun (S : Finset ℕ) =>
        C.gates.foldl (fun (w : List Bool) g =>
          let j := w.length - (n+n)
          let b := if j ∈ forks then decide (j ∈ S)
                   else g.op.eval (g.inputs.map (fun a => w.getD a false))
          w ++ [b]) (List.replicate (n+n) false)
      let exc := fun (i : Fin n) => (sig i).filter (fun j =>
        let g := C.gates.getD j ⟨PEqualNP.CircuitLowerBounds.GateOp.or, []⟩
        g.op.eval (g.inputs.map (fun a => (frozen (sig i)).getD a false)) = false)
      (∀ i, (exc i).card ≤ q i) ∧
      (∀ i j, exc i = exc j ↔ sig i = sig j) ∧
      ∀ B : Finset (Fin n), 2 ≤ B.card →
        (∀ i ∈ B, ∀ j ∈ B, exc i = exc j) →
        ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.TopForm.IsAO2 n D ∧ D.output < n+D.size ∧
          (∀ j : Fin D.size, (pins D).count (n+j.val) = 1) ∧
          (∀ x : Fin n → Bool, D.eval (List.ofFn x) =
            decide (2 ≤ (B.filter (fun i => x i = true)).card)) ∧
          ∀ i : Fin n, (pins D).count i.val ≤
            (if i ∈ B then q i - (exc i).card else 0)
  ) := by
  dsimp only
  intro n C _ well outputBound validPins rep
  refine ⟨fun i => exceptional_bounded well outputBound validPins i,
    fun i j => signature_eq_iff_exceptional_eq well i j,?_⟩
  intro B size same
  exact extract_circuit_with_budget well outputBound validPins rep B size same
