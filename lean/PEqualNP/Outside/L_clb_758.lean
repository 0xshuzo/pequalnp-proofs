import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_758

open PEqualNP.CircuitLowerBounds

-- The desk orders edges by successive triangular rows.
def edgeIndex {n : Nat} (i j : Fin n) : Nat := j.val*(j.val-1)/2+i.val

theorem edgeIndex_eq {n : Nat} (i j : Fin n) : edgeIndex i j = j.val.choose 2+i.val := by
  simp [edgeIndex,Nat.choose_two_right]

theorem chooseTwo_succ (j : Nat) : (j+1).choose 2 = j.choose 2+j := by
  simp only [Nat.choose_succ_succ' j 1,Nat.choose_one_right,Nat.add_comm]

theorem edgeIndex_lt {n : Nat} (i j : Fin n) (order : i < j) : edgeIndex i j < n.choose 2 := by
  rw [edgeIndex_eq]
  have below : j.val.choose 2+i.val < (j.val+1).choose 2 := by rw [chooseTwo_succ]; omega
  exact below.trans_le (Nat.choose_le_choose 2 (by have := j.isLt; omega))

theorem edgeIndex_injective {n : Nat} {i j u v : Fin n} (left : i < j) (right : u < v)
    (equal : edgeIndex i j = edgeIndex u v) : i = u ∧ j = v := by
  have jEq : j = v := by
    rcases lt_trichotomy j v with small|same|big
    · have near : edgeIndex i j < (j.val+1).choose 2 := by rw [edgeIndex_eq,chooseTwo_succ]; omega
      have next : (j.val+1).choose 2 ≤ v.val.choose 2 := Nat.choose_le_choose 2 (by omega)
      simp only [edgeIndex_eq] at near equal
      omega
    · exact same
    · have near : edgeIndex u v < (v.val+1).choose 2 := by rw [edgeIndex_eq,chooseTwo_succ]; omega
      have next : (v.val+1).choose 2 ≤ j.val.choose 2 := Nat.choose_le_choose 2 (by omega)
      simp only [edgeIndex_eq] at near equal
      omega
  subst v
  rw [edgeIndex_eq,edgeIndex_eq] at equal
  exact ⟨Fin.ext (by omega),rfl⟩

theorem edgeIndex_exists {n q : Nat} (valid : q < n.choose 2) :
    ∃ i j : Fin n, i < j ∧ edgeIndex i j = q := by
  induction n with
  | zero => simp at valid
  | succ n ih =>
    by_cases early : q < n.choose 2
    · obtain ⟨i,j,ordered,right⟩ := ih early
      exact ⟨i.castSucc,j.castSucc,ordered,right⟩
    · have rowLength : q-n.choose 2 < n := by rw [chooseTwo_succ] at valid; omega
      let i : Fin (n+1) := ⟨q-n.choose 2,by omega⟩
      refine ⟨i,Fin.last n,?_,?_⟩
      · exact rowLength
      · rw [edgeIndex_eq]
        change n.choose 2+(q-n.choose 2) = q
        omega

noncomputable def graphBits {n : Nat} (adj : Fin n → Fin n → Prop) : List Bool := by
  classical
  exact List.ofFn (fun k : Fin (n.choose 2) => decide (∃ i j : Fin n, i < j ∧ edgeIndex i j = k.val ∧ adj i j))

@[simp] theorem graphBits_length {n : Nat} (adj : Fin n → Fin n → Prop) :
    (graphBits adj).length = n.choose 2 := by simp [graphBits]

theorem graphBits_read {n : Nat} (adj : Fin n → Fin n → Prop) {i j : Fin n} (order : i < j) :
    (graphBits adj).getD (edgeIndex i j) false = true ↔ adj i j := by
  classical
  have inRange := edgeIndex_lt i j order
  simp only [graphBits,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left inRange,
    Option.getD_some,decide_eq_true_eq]
  constructor
  · rintro ⟨u,v,uv,key,good⟩
    obtain ⟨rfl,rfl⟩ := edgeIndex_injective uv order key
    exact good
  · intro good
    exact ⟨i,j,order,rfl,good⟩

def containsClique {n : Nat} (k : Nat) (x : List Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : Nat) < (j : Nat) → x.getD (edgeIndex i j) false = true

theorem graphBits_clique {n k : Nat} (adj : Fin n → Fin n → Prop) :
    containsClique (n := n) k (graphBits adj) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → adj i j := by
  constructor <;> rintro ⟨S,card,edges⟩ <;> refine ⟨S,card,?_⟩ <;> intro i hi j hj order
  · exact (graphBits_read adj order).mp (edges i hi j hj order)
  · exact (graphBits_read adj order).mpr (edges i hi j hj order)

noncomputable def minGraph {n : Nat} (S : Finset (Fin n)) : List Bool := graphBits (fun i j => i ∈ S ∧ j ∈ S)

theorem minGraph_true {n k : Nat} {S : Finset (Fin n)} (card : S.card = k) :
    containsClique (n := n) k (minGraph S) := by
  apply (graphBits_clique _).mpr
  exact ⟨S,card,fun _ hi _ hj _ => ⟨hi,hj⟩⟩

theorem minGraph_inter_false {n k : Nat} (large : 2 ≤ k) {S T : Finset (Fin n)}
    (sCard : S.card = k) (tCard : T.card = k) (different : S ≠ T) :
    ¬ containsClique (n := n) k (minGraph (S ∩ T)) := by
  classical
  intro existsClique
  obtain ⟨U,count,edges⟩ := (graphBits_clique _).mp existsClique
  have inBoth : U ⊆ S ∩ T := by
    intro i hi
    have other : ∃ j ∈ U, j ≠ i := by
      by_contra! all
      have atMost : U.card ≤ ({i} : Finset (Fin n)).card := by
        apply Finset.card_le_card
        intro j hj
        simp [all j hj]
      simp only [Finset.card_singleton,count] at atMost
      omega
    obtain ⟨j,hj,neq⟩ := other
    rcases lt_or_gt_of_ne neq with first|second
    · exact (edges j hj i hi first).2
    · exact (edges i hi j hj second).1
  have subS : U ⊆ S := inBoth.trans Finset.inter_subset_left
  have subT : U ⊆ T := inBoth.trans Finset.inter_subset_right
  have uS : U = S := Finset.eq_of_subset_of_card_le subS (by omega)
  have uT : U = T := Finset.eq_of_subset_of_card_le subT (by omega)
  exact different (uS.symm.trans uT)

theorem minGraph_small {n k : Nat} {S : Finset (Fin n)} (large : 2 ≤ k) (small : S.card < k) :
    ¬ containsClique (n := n) k (minGraph S) := by
  classical
  intro yes
  obtain ⟨U,card,edge⟩ := (graphBits_clique _).mp yes
  have inside : U ⊆ S := by
    intro i hi
    have neighbor : ∃ j ∈ U, j ≠ i := by
      by_contra! alone
      have count : U.card ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card (by
        intro j hj
        exact Finset.mem_singleton.mpr (alone j hj))
      simp only [Finset.card_singleton,card] at count
      omega
    obtain ⟨j,hj,neq⟩ := neighbor
    rcases lt_or_gt_of_ne neq with before|after
    · exact (edge j hj i hi before).2
    · exact (edge i hi j hj after).1
  have le := Finset.card_le_card inside
  omega

theorem makeEdgeTrue {n k : Nat} (lower : 2 ≤ k) (upper : k ≤ n) {i j : Fin n} (ordered : i < j) :
    ∃ S : Finset (Fin n), S.card = k ∧ (minGraph S).getD (edgeIndex i j) false = true := by
  classical
  let pair : Finset (Fin n) := {i,j}
  let free := Finset.univ \ pair
  have two : pair.card = 2 := by simp [pair,ne_of_lt ordered]
  have many : k-2 ≤ free.card := by
    unfold free
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ pair),Finset.card_univ,Fintype.card_fin,two]
    omega
  obtain ⟨tail,inside,card⟩ := Finset.exists_subset_card_eq many
  have disjoint : Disjoint pair tail := Finset.disjoint_left.mpr (fun v hpair htail => (Finset.mem_sdiff.mp (inside htail)).2 hpair)
  refine ⟨pair ∪ tail,?_,?_⟩
  · rw [Finset.card_union_of_disjoint disjoint,two,card]
    omega
  · exact (graphBits_read _ ordered).mpr (by simp [pair])

theorem makeEdgeFalse {n k : Nat} (upper : k < n) {i j : Fin n} (ordered : i < j) :
    ∃ S : Finset (Fin n), S.card = k ∧ (minGraph S).getD (edgeIndex i j) false = false := by
  classical
  have enough : k ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨S,inside,card⟩ := Finset.exists_subset_card_eq enough
  refine ⟨S,card,Bool.eq_false_iff.mpr ?_⟩
  intro on
  exact Finset.notMem_erase _ _ (inside ((graphBits_read _ ordered).mp on).1)

-- Expose the semantics of a circuit cut at a given output wire.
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

def evalStep (wires : List Bool) (gate : Gate) : Bool := gate.op.eval (gate.inputs.map fun i => wires.getD i false)

def depthStep (depths : List Nat) (gate : Gate) : Nat := (gate.inputs.map fun i => depths.getD i 0).foldr max 0+1

def evalPrefix (gates : List Gate) (inputs : List Bool) : List Bool := wireFold evalStep gates inputs

def depthPrefix (gates : List Gate) (n : Nat) : List Nat := wireFold depthStep gates (List.replicate n 0)

theorem depth_of_gate (gates : List Gate) (n j : Nat) (present : j < gates.length) :
    (depthPrefix gates n).getD (n+j) 0 = depthStep (depthPrefix (gates.take j) n) gates[j] := by
  simpa only [depthPrefix,List.length_replicate] using wireFold_gate depthStep gates (List.replicate n 0) j present 0

theorem eval_of_gate (gates : List Gate) (inputs : List Bool) (j : Nat) (present : j < gates.length) :
    (evalPrefix gates inputs).getD (inputs.length+j) false = evalStep (evalPrefix (gates.take j) inputs) gates[j] :=
  wireFold_gate evalStep gates inputs j present false

theorem evalPrefix_length (gates : List Gate) (inputs : List Bool) :
    (evalPrefix gates inputs).length = inputs.length+gates.length := wireFold_length _ gates inputs

theorem depthPrefix_length (gates : List Gate) (n : Nat) : (depthPrefix gates n).length = n+gates.length := by
  simpa only [depthPrefix,List.length_replicate] using wireFold_length depthStep gates (List.replicate n 0)

theorem foldr_max_has (values : List Nat) (value : Nat) (appears : value ∈ values) :
    value ≤ values.foldr max 0 := by
  induction values with
  | nil => simp at appears
  | cons head tail ih =>
    rcases List.mem_cons.mp appears with rfl|later
    · exact le_max_left _ _
    · exact (ih later).trans (le_max_right _ _)

theorem input_depth_lt (gates : List Gate) (gate : Gate) (n i : Nat) (read : i ∈ gate.inputs) :
    (depthPrefix gates n).getD i 0 < depthStep (depthPrefix gates n) gate := by
  exact Nat.lt_succ_of_le (foldr_max_has _ _ (List.mem_map.mpr ⟨i,read,rfl⟩))

theorem depthGate_pos (gates : List Gate) (n i : Nat) (after : n ≤ i) (before : i < n+gates.length) :
    0 < (depthPrefix gates n).getD i 0 := by
  have j : i-n < gates.length := by omega
  rw [← show n+(i-n)=i by omega,depth_of_gate gates n (i-n) j]
  simp [depthStep]

theorem depthOne_reads_inputs (gates : List Gate) (n : Nat) (gate : Gate)
    (depth : depthStep (depthPrefix gates n) gate ≤ 1) (inputs : List Bool) (length : inputs.length = n) :
    evalStep (evalPrefix gates inputs) gate = evalStep inputs gate := by
  unfold evalStep
  congr 1
  apply List.map_congr_left
  intro i read
  by_cases raw : i < n
  · exact wireFold_input _ _ _ _ (by rwa [length]) _
  have outside : n+gates.length ≤ i := by
    by_contra! before
    have pos := depthGate_pos gates n i (by omega) before
    have below := input_depth_lt gates gate n i read
    omega
  have outsideInputs : inputs.length ≤ i := by omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none outsideInputs,Option.getD_none]
  rw [List.getElem?_eq_none (by rwa [evalPrefix_length,length])]
  rfl

theorem depthTwoChild (gates : List Gate) (root : Gate) (n i : Nat) (read : i ∈ root.inputs)
    (depth : depthStep (depthPrefix gates n) root ≤ 2) :
    (∀ inputs : List Bool, inputs.length = n → (evalPrefix gates inputs).getD i false = inputs.getD i false) ∨
    ∃ j : Fin gates.length, i = n+j.val ∧ ∀ inputs : List Bool, inputs.length = n →
      (evalPrefix gates inputs).getD i false = evalStep inputs gates[j.val] := by
  by_cases raw : i < n
  · exact Or.inl (fun inputs length => wireFold_input _ _ _ _ (by rwa [length]) _)
  by_cases actual : i < n+gates.length
  · let j : Fin gates.length := ⟨i-n,by omega⟩
    have wire : i = n+j.val := by dsimp [j]; omega
    have child : depthStep (depthPrefix (gates.take j.val) n) gates[j.val] ≤ 1 := by
      have below := input_depth_lt gates root n i read
      rw [wire,depth_of_gate gates n j.val j.isLt] at below
      omega
    refine Or.inr ⟨j,wire,fun inputs length => ?_⟩
    have eq := eval_of_gate gates inputs j.val j.isLt
    rw [length,← wire] at eq
    exact eq.trans (depthOne_reads_inputs _ _ _ child _ length)
  · apply Or.inl
    intro inputs length
    have tooFar : (evalPrefix gates inputs).length ≤ i := by rw [evalPrefix_length,length]; omega
    have tooFarInput : inputs.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none tooFar,List.getElem?_eq_none tooFarInput]

-- Use one AND for each candidate clique and one final OR.
noncomputable def cliqueWires {n : Nat} (S : Finset (Fin n)) : List Nat :=
  S.toList.flatMap (fun i => ((S.filter fun j => i < j).toList).map (edgeIndex i))

theorem mem_cliqueWires {n : Nat} {S : Finset (Fin n)} {a : Nat} :
    a ∈ cliqueWires S ↔ ∃ i ∈ S, ∃ j ∈ S, i < j ∧ edgeIndex i j = a := by
  simp only [cliqueWires,List.mem_flatMap,Finset.mem_toList,List.mem_map,Finset.mem_filter]
  tauto

noncomputable def cliqueGate {n : Nat} (S : Finset (Fin n)) : Gate := ⟨.and,cliqueWires S⟩

def allCandidates (n k : Nat) : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k

@[simp] theorem mem_allCandidates {n k : Nat} {S : Finset (Fin n)} : S ∈ allCandidates n k ↔ S.card=k := by
  simp [allCandidates]

@[simp] theorem card_allCandidates (n k : Nat) : (allCandidates n k).card = n.choose k := by
  simp [allCandidates]

theorem foldr_max_upper (values : List Nat) (bound : Nat) (all : ∀ i ∈ values, i ≤ bound) :
    values.foldr max 0 ≤ bound := by
  induction values with
  | nil => exact Nat.zero_le _
  | cons first rest ih =>
    exact max_le (all _ (by simp)) (ih (fun i h => all i (List.mem_cons_of_mem _ h)))

theorem cliqueUpper (n k : Nat) :
    ∃ C : Circuit,
      (∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
      C.depth (n.choose 2) ≤ 2 ∧
      (∀ x : List Bool, x.length = n.choose 2 → (C.eval x = true ↔ containsClique (n := n) k x)) ∧
      C.size = n.choose k+1 := by
  let m := n.choose 2
  let candidates := (allCandidates n k).toList
  let rows := candidates.map cliqueGate
  let root : Gate := ⟨.or,(List.range rows.length).map (m+·)⟩
  let gates := rows ++ [root]
  have rowsLength : rows.length = n.choose k := by simp [rows,candidates]
  have rootPresent : rows.length < gates.length := by simp [gates]
  have takeRows : gates.take rows.length = rows := by simp [gates]
  have atRoot : gates[rows.length] = root := by simp [gates]
  have rowsInputs (S : Finset (Fin n)) (wire : Nat) (inRow : wire ∈ (cliqueGate S).inputs) : wire < m := by
    obtain ⟨i,_,j,_,order,rfl⟩ := mem_cliqueWires.mp inRow
    exact edgeIndex_lt i j order
  have evalRow (x : List Bool) (length : x.length=m) (j : Nat) (present : j < rows.length) :
      (evalPrefix rows x).getD (m+j) false = true ↔
        ∀ i ∈ candidates.getD j ∅,
          ∀ u ∈ candidates.getD j ∅, i < u → x.getD (edgeIndex i u) false = true := by
    have val := eval_of_gate rows x j present
    rw [length] at val
    have inside : j < candidates.length := by simpa [rows] using present
    have form : rows[j] = cliqueGate candidates[j] := by simp [rows]
    rw [val,form]
    have words : ((cliqueGate candidates[j]).inputs.map fun i => (evalPrefix (rows.take j) x).getD i false) =
        (cliqueGate candidates[j]).inputs.map fun i => x.getD i false := by
      apply List.map_congr_left
      intro i onRow
      exact wireFold_input _ _ _ _ (by rw [length]; exact rowsInputs _ _ onRow) _
    change ((cliqueGate candidates[j]).inputs.map (fun i => (evalPrefix (rows.take j) x).getD i false)).all id = true ↔ _
    rw [words]
    simp only [cliqueGate,List.all_eq_true,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inside,Option.getD_some]
    constructor
    · intro all i hi u hu order
      exact all _ (List.mem_map.mpr ⟨_,mem_cliqueWires.mpr ⟨i,hi,u,hu,order,rfl⟩,rfl⟩)
    · intro all v included
      obtain ⟨index,wanted,rfl⟩ := List.mem_map.mp included
      obtain ⟨i,hi,u,hu,order,rfl⟩ := mem_cliqueWires.mp wanted
      exact all i hi u hu order
  have depthRow (j : Nat) (present : j < rows.length) : (depthPrefix rows m).getD (m+j) 0 ≤ 1 := by
    have inside : j < candidates.length := by simpa [rows] using present
    have form : rows[j] = cliqueGate candidates[j] := by simp [rows]
    rw [depth_of_gate rows m j present,form,depthStep]
    suffices (List.map (fun i => (depthPrefix (rows.take j) m).getD i 0) (cliqueGate candidates[j]).inputs).foldr max 0 ≤ 0 by omega
    apply foldr_max_upper
    rintro _ contained
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp contained
    have raw := rowsInputs _ _ hi
    change (wireFold depthStep (rows.take j) (List.replicate m 0)).getD i 0 ≤ 0
    rw [wireFold_input _ _ _ _ (by simpa using raw)]
    simp [List.getD_eq_getElem?_getD,raw]
  refine ⟨⟨gates,m+rows.length⟩,?_,?_,?_,?_⟩
  · intro g inGates
    rcases List.mem_append.mp inGates with child|last
    · obtain ⟨S,_,rfl⟩ := List.mem_map.mp child
      exact Or.inl rfl
    · obtain rfl := List.mem_singleton.mp last
      exact Or.inr (Or.inl rfl)
  · change (depthPrefix gates m).getD (m+rows.length) 0 ≤ 2
    rw [depth_of_gate _ _ _ rootPresent,takeRows,atRoot,depthStep]
    suffices (root.inputs.map fun i => (depthPrefix rows m).getD i 0).foldr max 0 ≤ 1 by omega
    apply foldr_max_upper
    intro v appears
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp appears
    obtain ⟨j,inRange,rfl⟩ := List.mem_map.mp hi
    exact depthRow j (List.mem_range.mp inRange)
  · intro x length
    change (evalPrefix gates x).getD (m+rows.length) false = true ↔ _
    have eval := eval_of_gate gates x rows.length rootPresent
    rw [length,takeRows,atRoot] at eval
    rw [eval]
    simp only [evalStep,root,GateOp.eval,List.any_eq_true,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨value,⟨i,⟨j,inRange,rfl⟩,rfl⟩,yes⟩
      have inside : j < candidates.length := by simpa [rows] using inRange
      have card : candidates[j].card = k := mem_allCandidates.mp (Finset.mem_toList.mp (List.getElem_mem inside))
      refine ⟨candidates[j],card,?_⟩
      intro i hi u hu order
      have selected : candidates.getD j ∅ = candidates[j] := by simp [List.getD_eq_getElem?_getD,inside]
      exact (evalRow x length j inRange).mp yes i (selected.symm ▸ hi) u (selected.symm ▸ hu) order
    · rintro ⟨S,card,edges⟩
      have occurs : S ∈ candidates := Finset.mem_toList.mpr (mem_allCandidates.mpr card)
      obtain ⟨j,inside,eq⟩ := List.mem_iff_getElem.mp occurs
      have inRange : j < rows.length := by simpa [rows] using inside
      have selected : candidates.getD j ∅ = S := by simp [List.getD_eq_getElem?_getD,inside,eq]
      have yes := (evalRow x length j inRange).mpr (fun i hi u hu order =>
        edges i (selected ▸ hi) u (selected ▸ hu) order)
      exact ⟨true,⟨m+j,⟨j,inRange,rfl⟩,yes⟩,rfl⟩
  · simp [Circuit.size,gates,rowsLength]

-- Complete multipartite graphs give maximal negative inputs.
structure ValidPartition {n : Nat} (P : Finset (Finset (Fin n))) : Prop where
  cover : ∀ v, ∃ B ∈ P, v ∈ B
  disjoint : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  nonempty : ∀ B ∈ P, B.Nonempty

noncomputable def classOf {n : Nat} {P : Finset (Finset (Fin n))} (valid : ValidPartition P) (v : Fin n) :
    Finset (Fin n) := Classical.choose (valid.cover v)

theorem classOf_mem {n : Nat} {P : Finset (Finset (Fin n))} (valid : ValidPartition P) (v : Fin n) :
    classOf valid v ∈ P := (Classical.choose_spec (valid.cover v)).1

theorem mem_classOf {n : Nat} {P : Finset (Finset (Fin n))} (valid : ValidPartition P) (v : Fin n) :
    v ∈ classOf valid v := (Classical.choose_spec (valid.cover v)).2

theorem classOf_eq {n : Nat} {P : Finset (Finset (Fin n))} (valid : ValidPartition P)
    {v : Fin n} {B : Finset (Fin n)} (inP : B ∈ P) (inB : v ∈ B) : classOf valid v = B := by
  by_contra different
  exact Finset.disjoint_left.mp (valid.disjoint _ (classOf_mem valid v) _ inP different) (mem_classOf valid v) inB

theorem mem_block_iff {n : Nat} {P : Finset (Finset (Fin n))} (valid : ValidPartition P)
    {v : Fin n} {B : Finset (Fin n)} (inP : B ∈ P) : v ∈ B ↔ classOf valid v = B := by
  refine ⟨classOf_eq valid inP,?_⟩
  intro same
  rw [← same]
  exact mem_classOf valid v

noncomputable def partitionBits {n : Nat} {P : Finset (Finset (Fin n))} (valid : ValidPartition P) :
    List Bool := graphBits (fun i j => classOf valid i ≠ classOf valid j)

@[simp] theorem partitionBits_length {n : Nat} {P : Finset (Finset (Fin n))} (valid : ValidPartition P) :
    (partitionBits valid).length = n.choose 2 := graphBits_length _

theorem partition_false {n k : Nat} {P : Finset (Finset (Fin n))} (valid : ValidPartition P)
    (count : P.card = k-1) (large : 1 ≤ k) : ¬ containsClique (n := n) k (partitionBits valid) := by
  classical
  intro yes
  obtain ⟨S,card,edges⟩ := (graphBits_clique _).mp yes
  have inP : S.image (classOf valid) ⊆ P := by
    intro B belongs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp belongs
    exact classOf_mem valid i
  have inj : Set.InjOn (classOf valid) S := by
    intro i hi j hj same
    by_contra different
    rcases lt_or_gt_of_ne different with ordered|ordered
    · exact edges i hi j hj ordered same
    · exact edges j hj i hi ordered same.symm
  have le := Finset.card_le_card inP
  rw [Finset.card_image_of_injOn inj,card,count] at le
  omega

theorem partition_maximal {n k : Nat} {P : Finset (Finset (Fin n))} (valid : ValidPartition P)
    (count : P.card = k-1) (large : 2 ≤ k) {x : List Bool}
    (includes : ∀ i j : Fin n, i < j → classOf valid i ≠ classOf valid j →
      x.getD (edgeIndex i j) false = true)
    {u v : Fin n} (ordered : u < v) (same : classOf valid u = classOf valid v)
    (added : x.getD (edgeIndex u v) false = true) : containsClique (n := n) k x := by
  classical
  let B := classOf valid u
  let other := P.erase B
  let rep : Finset (Fin n) → Fin n := fun C => if h : C.Nonempty then Classical.choose h else u
  have rep_in (C : Finset (Fin n)) (hC : C ∈ other) : rep C ∈ C := by
    have h := valid.nonempty C (Finset.mem_of_mem_erase hC)
    simpa only [rep,dite_eq_left h] using Classical.choose_spec h
  have rep_class (C : Finset (Fin n)) (hC : C ∈ other) : classOf valid (rep C) = C :=
    classOf_eq valid (Finset.mem_of_mem_erase hC) (rep_in C hC)
  let reps := other.image rep
  have class_inj : Set.InjOn (classOf valid) reps := by
    intro i hi j hj equal
    change i ∈ other.image rep at hi
    change j ∈ other.image rep at hj
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hj
    rw [rep_class C hC,rep_class D hD] at equal
    rw [equal]
  have class_away {i : Fin n} (hi : i ∈ reps) : classOf valid i ≠ B := by
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hi
    rw [rep_class C hC]
    exact Finset.ne_of_mem_erase hC
  have u_out : u ∉ reps := fun h => class_away h rfl
  have v_out : v ∉ reps := fun h => class_away h same.symm
  have reps_card : reps.card = k-2 := by
    have inj : Set.InjOn rep other := by
      intro C hC D hD equal
      rw [← rep_class C hC,← rep_class D hD,equal]
    change (other.image rep).card = k-2
    rw [Finset.card_image_of_injOn inj]
    change (P.erase B).card = k-2
    rw [Finset.card_erase_of_mem (classOf_mem valid u),count]
    omega
  have u_not_tail : u ∉ insert v reps := by
    simp [ne_of_lt ordered,u_out]
  refine ⟨insert u (insert v reps),?_,?_⟩
  · rw [Finset.card_insert_of_notMem u_not_tail,Finset.card_insert_of_notMem v_out,reps_card]
    omega
  intro i hi j hj ij
  by_cases split : classOf valid i ≠ classOf valid j
  · exact includes i j ij split
  have eqClass : classOf valid i = classOf valid j := Classical.not_not.mp split
  simp only [Finset.mem_insert] at hi hj
  rcases hi with rfl|rfl|hi
  · rcases hj with rfl|rfl|hj
    · exact (lt_irrefl _ ij).elim
    · exact added
    · exact (class_away hj eqClass.symm).elim
  · rcases hj with rfl|rfl|hj
    · exact (not_lt_of_ge ordered.le ij).elim
    · exact (lt_irrefl _ ij).elim
    · exact (class_away hj (eqClass.symm.trans same.symm)).elim
  · rcases hj with rfl|rfl|hj
    · exact (class_away hi eqClass).elim
    · exact (class_away hi (eqClass.trans same.symm)).elim
    · exact (ne_of_lt (show i < j from ij) (class_inj hi hj eqClass)).elim

theorem partition_eq_of_classes {n : Nat} {P Q : Finset (Finset (Fin n))}
    (vp : ValidPartition P) (vq : ValidPartition Q)
    (same : ∀ i j : Fin n, classOf vp i = classOf vp j ↔ classOf vq i = classOf vq j) : P = Q := by
  classical
  have contained (A B : Finset (Finset (Fin n))) (va : ValidPartition A) (vb : ValidPartition B)
      (equiv : ∀ i j : Fin n, classOf va i = classOf va j ↔ classOf vb i = classOf vb j) : A ⊆ B := by
    intro C hC
    obtain ⟨i,hi⟩ := va.nonempty C hC
    have eqC : classOf vb i = C := by
      ext j
      rw [mem_block_iff vb (classOf_mem vb i),← equiv j i,classOf_eq va hC hi,← mem_block_iff va hC]
    rw [← eqC]
    exact classOf_mem vb i
  exact Finset.Subset.antisymm (contained P Q vp vq same) (contained Q P vq vp (fun i j => (same i j).symm))

theorem partition_join_true {n k : Nat} {P Q : Finset (Finset (Fin n))}
    (vp : ValidPartition P) (vq : ValidPartition Q) (pCount : P.card = k-1) (qCount : Q.card = k-1)
    (large : 2 ≤ k) (different : P ≠ Q) :
    containsClique (n := n) k (graphBits (fun i j => classOf vp i ≠ classOf vp j ∨ classOf vq i ≠ classOf vq j)) := by
  classical
  have notEquiv : ¬ ∀ i j : Fin n, classOf vp i = classOf vp j ↔ classOf vq i = classOf vq j :=
    fun h => different (partition_eq_of_classes vp vq h)
  obtain ⟨i,hi⟩ := not_forall.mp notEquiv
  obtain ⟨j,unequal⟩ := not_forall.mp hi
  have both (u v : Fin n) (ordered : u < v)
      (unequal : ¬ (classOf vp u = classOf vp v ↔ classOf vq u = classOf vq v)) :
      containsClique (n := n) k
        (graphBits (fun i j => classOf vp i ≠ classOf vp j ∨ classOf vq i ≠ classOf vq j)) := by
    by_cases p : classOf vp u = classOf vp v
    · have q : classOf vq u ≠ classOf vq v := by
        intro q
        exact unequal ⟨fun _ => q,fun _ => p⟩
      apply partition_maximal vp pCount large (fun _ _ order h => (graphBits_read _ order).mpr (Or.inl h)) ordered p
      exact (graphBits_read _ ordered).mpr (Or.inr q)
    · have q : classOf vq u = classOf vq v := by
        by_contra q
        exact unequal ⟨fun h => (p h).elim,fun h => (q h).elim⟩
      apply partition_maximal vq qCount large (fun _ _ order h => (graphBits_read _ order).mpr (Or.inr h)) ordered q
      exact (graphBits_read _ ordered).mpr (Or.inl p)
  rcases lt_trichotomy i j with ordered|equal|ordered
  · exact both i j ordered unequal
  · subst j
    exact (unequal ⟨fun _ => rfl,fun _ => rfl⟩).elim
  · exact both j i ordered (fun h => unequal ⟨fun eq => (h.mp eq.symm).symm,fun eq => (h.mpr eq.symm).symm⟩)

-- Count enough maximal negative inputs. In the interior case the singleton blocks encode the remainder of the chosen set, and a fixed vertex distinguishes the two other blocks.
def singleBlocks {n : Nat} (U : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  U.image (fun v => ({v} : Finset (Fin n)))

@[simp] theorem singleton_in_blocks {n : Nat} {U : Finset (Fin n)} {v : Fin n} :
    {v} ∈ singleBlocks U ↔ v ∈ U := by simp [singleBlocks]

theorem singleBlocks_card {n : Nat} (U : Finset (Fin n)) : (singleBlocks U).card = U.card :=
  Finset.card_image_of_injective _ Finset.singleton_injective

theorem extend_partition {n : Nat} (R : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (away : ∀ B ∈ R, Disjoint B U)
    (split : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → Disjoint A B)
    (sizes : ∀ B ∈ R, 2 ≤ B.card)
    (cover : ∀ v ∉ U, ∃ B ∈ R, v ∈ B) :
    ValidPartition (R ∪ singleBlocks U) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases inU : v ∈ U
    · exact ⟨{v},Finset.mem_union_right _ (singleton_in_blocks.mpr inU),Finset.mem_singleton_self v⟩
    · obtain ⟨B,hB,hv⟩ := cover v inU
      exact ⟨B,Finset.mem_union_left _ hB,hv⟩
  · intro A hA B hB different
    rcases Finset.mem_union.mp hA with hA|hA <;> rcases Finset.mem_union.mp hB with hB|hB
    · exact split A hA B hB different
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hB
      exact Finset.disjoint_left.mpr (fun a ha hb => Finset.disjoint_left.mp (away A hA) ha ((Finset.mem_singleton.mp hb).symm ▸ hv))
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA
      exact Finset.disjoint_left.mpr (fun a ha hb => Finset.disjoint_left.mp (away B hB) hb ((Finset.mem_singleton.mp ha).symm ▸ hv))
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hB
      exact Finset.disjoint_left.mpr (fun a ha hb => different (by simp [← Finset.mem_singleton.mp ha,← Finset.mem_singleton.mp hb]))
  · intro B hB
    rcases Finset.mem_union.mp hB with hB|hB
    · exact Finset.card_pos.mp (by have := sizes B hB; omega)
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hB
      exact ⟨v,Finset.mem_singleton_self v⟩

theorem extended_count {n : Nat} (R : Finset (Finset (Fin n))) (U : Finset (Fin n))
    (sizes : ∀ B ∈ R, 2 ≤ B.card) : (R ∪ singleBlocks U).card = R.card+U.card := by
  classical
  have apart : Disjoint R (singleBlocks U) := Finset.disjoint_left.mpr (fun B hB hsingle => by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hsingle
    have := sizes {v} hB
    simp at this)
  rw [Finset.card_union_of_disjoint apart,singleBlocks_card]

theorem singleton_in_extended {n : Nat} {R : Finset (Finset (Fin n))} {U : Finset (Fin n)}
    (sizes : ∀ B ∈ R, 2 ≤ B.card) (v : Fin n) : {v} ∈ R ∪ singleBlocks U ↔ v ∈ U := by
  classical
  have absent : {v} ∉ R := fun h => by have := sizes {v} h; simp at this
  simp [absent]

theorem big_in_extended {n : Nat} {R : Finset (Finset (Fin n))} {U B : Finset (Fin n)}
    (large : 2 ≤ B.card) : B ∈ R ∪ singleBlocks U ↔ B ∈ R := by
  classical
  have absent : B ∉ singleBlocks U := by
    intro h
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    simp at large
  simp [absent]

noncomputable def partitions (n k : Nat) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact Finset.univ.filter (fun P => ValidPartition P ∧ P.card = k-1)

theorem mem_partitions {n k : Nat} {P : Finset (Finset (Fin n))} :
    P ∈ partitions n k ↔ ValidPartition P ∧ P.card = k-1 := by
  classical
  simp [partitions]

theorem choose_three_large (n : Nat) (enough : 4 ≤ n) : n ≤ n.choose 3 := by
  induction n with
  | zero => omega
  | succ a ih =>
    by_cases base : a < 4
    · have : a = 3 := by omega
      subst a
      decide
    · have old := ih (by omega)
      have two : 0 < a.choose 2 := Nat.choose_pos (by omega)
      rw [Nat.choose_succ_succ']
      change a+1 ≤ a.choose 2+a.choose 3
      omega

theorem partitions_boundary (n k : Nat) (lower : 3 ≤ k) (edge : n = k+1) :
    n.choose k ≤ (partitions n k).card := by
  classical
  let f : allCandidates n 3 → partitions n k := fun T => by
    let A := T.val
    let U := Finset.univ \ A
    have aCard : A.card = 3 := mem_allCandidates.mp T.property
    have sizes : ∀ B ∈ ({A} : Finset (Finset (Fin n))), 2 ≤ B.card := by
      intro B hB
      rw [Finset.mem_singleton.mp hB,aCard]
      omega
    refine ⟨{A} ∪ singleBlocks U,mem_partitions.mpr ⟨?_,?_⟩⟩
    · refine extend_partition {A} U ?_ ?_ sizes ?_
      · intro B hB
        rw [Finset.mem_singleton.mp hB]
        exact Finset.disjoint_left.mpr (fun _ hv hu => (Finset.mem_sdiff.mp hu).2 hv)
      · intro A' ha B hb diff
        exact (diff ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
      · intro v hv
        exact ⟨A,Finset.mem_singleton_self A,by simpa [U] using hv⟩
    · rw [extended_count _ _ sizes,Finset.card_singleton,Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_univ,Fintype.card_fin,aCard]
      omega
  have inject : Function.Injective f := by
    intro T V h
    apply Subtype.ext
    have equal : {T.val} ∪ singleBlocks (Finset.univ \ T.val) =
        {V.val} ∪ singleBlocks (Finset.univ \ V.val) := congrArg Subtype.val h
    have present : T.val ∈ ({V.val} : Finset (Finset (Fin n))) ∪ singleBlocks (Finset.univ \ V.val) := by
      rw [← equal]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    have card : T.val.card = 3 := mem_allCandidates.mp T.property
    exact Finset.mem_singleton.mp ((big_in_extended (by omega)).mp present)
  have count := Fintype.card_le_of_injective f inject
  simp only [Fintype.card_coe,card_allCandidates] at count
  have symmetric := Nat.choose_symm (n := n) (k := k) (by omega)
  have one : n-k = 1 := by omega
  rw [one,Nat.choose_one_right] at symmetric
  exact symmetric ▸ (choose_three_large n (by omega)).trans count

noncomputable def partitionPivot {n : Nat} (W : Finset (Fin n)) (fallback : Fin n) : Fin n :=
  if h : W.Nonempty then Classical.choose h else fallback

theorem partitionPivot_mem {n : Nat} {W : Finset (Fin n)} (fallback : Fin n) (h : W.Nonempty) :
    partitionPivot W fallback ∈ W := by simpa only [partitionPivot,dite_eq_left h] using Classical.choose_spec h

noncomputable def partitionTriple {n : Nat} (S : Finset (Fin n)) (enough : 3 ≤ S.card) :
    Finset (Fin n) := Classical.choose (Finset.exists_subset_card_eq enough)

theorem triple_subset {n : Nat} (S : Finset (Fin n)) (enough : 3 ≤ S.card) :
    partitionTriple S enough ⊆ S := (Classical.choose_spec (Finset.exists_subset_card_eq enough)).1

theorem triple_card {n : Nat} (S : Finset (Fin n)) (enough : 3 ≤ S.card) :
    (partitionTriple S enough).card = 3 := (Classical.choose_spec (Finset.exists_subset_card_eq enough)).2

noncomputable def partitionCore {n : Nat} (S : Finset (Fin n)) (enough : 3 ≤ S.card) (fallback : Fin n) :
    Finset (Finset (Fin n)) :=
  let T := partitionTriple S enough
  let U := S \ T
  let W := Finset.univ \ U
  let A := T.erase (partitionPivot W fallback)
  {A,W \ A} ∪ singleBlocks U

theorem partitionCore_data {n k : Nat} (S : Finset (Fin n)) (card : S.card = k)
    (enough : 3 ≤ S.card) (room : k+2 ≤ n) (fallback : Fin n) :
    let T := partitionTriple S enough
    let U := S \ T
    let W := Finset.univ \ U
    let v := partitionPivot W fallback
    let A := T.erase v
    v ∈ W ∧ v ∉ A ∧ (2 ≤ A.card ∧ A.card ≤ 3) ∧ 2 ≤ (W \ A).card ∧ A ⊆ W ∧ U.card = k-3 := by
  classical
  dsimp only
  let T := partitionTriple S enough
  let U := S \ T
  let W := Finset.univ \ U
  let v := partitionPivot W fallback
  let A := T.erase v
  have tCard := triple_card S enough
  have uCard : U.card = k-3 := by
    rw [Finset.card_sdiff_of_subset (triple_subset S enough),card,tCard]
  have wCard : W.card = n-(k-3) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ,Fintype.card_fin,uCard]
  have vIn : v ∈ W := partitionPivot_mem _ (Finset.card_pos.mp (by omega))
  have subset : A ⊆ W := by
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hu => (Finset.mem_sdiff.mp hu).2 (Finset.mem_of_mem_erase ha)⟩
  have aCard : 2 ≤ A.card ∧ A.card ≤ 3 := by
    by_cases inside : v ∈ T
    · change 2 ≤ (T.erase v).card ∧ (T.erase v).card ≤ 3
      rw [Finset.card_erase_of_mem inside,tCard]
      decide
    · change 2 ≤ (T.erase v).card ∧ (T.erase v).card ≤ 3
      rw [Finset.erase_eq_of_notMem inside,tCard]
      decide
  have bCard : 2 ≤ (W \ A).card := by
    rw [Finset.card_sdiff_of_subset subset,wCard]
    omega
  exact ⟨vIn,Finset.notMem_erase _ _,aCard,bCard,subset,uCard⟩

theorem partitionCore_valid {n k : Nat} (S : Finset (Fin n)) (card : S.card = k)
    (enough : 3 ≤ S.card) (room : k+2 ≤ n) (fallback : Fin n) :
    partitionCore S enough fallback ∈ partitions n k := by
  classical
  let T := partitionTriple S enough
  let U := S \ T
  let W := Finset.univ \ U
  let v := partitionPivot W fallback
  let A := T.erase v
  let B := W \ A
  obtain ⟨vIn,vOut,aCard,bCard,aSub,uCard⟩ := partitionCore_data S card enough room fallback
  have bSub : B ⊆ W := Finset.sdiff_subset
  have aAway : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb => (Finset.mem_sdiff.mp xb).2 xa)
  have vInB : v ∈ B := Finset.mem_sdiff.mpr ⟨vIn,vOut⟩
  have different : A ≠ B := by
    intro equal
    have vNotA : v ∉ A := vOut
    exact vNotA (equal.symm ▸ vInB)
  have sizes : ∀ C ∈ ({A,B} : Finset (Finset (Fin n))), 2 ≤ C.card := by
    intro C hC
    simp only [Finset.mem_insert,Finset.mem_singleton] at hC
    rcases hC with rfl|rfl
    · exact aCard.1
    · exact bCard
  apply mem_partitions.mpr
  refine ⟨extend_partition {A,B} U ?_ ?_ sizes ?_,?_⟩
  · intro C hC
    have contained : C ⊆ W := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hC
      rcases hC with rfl|rfl
      · exact aSub
      · exact bSub
    exact Finset.disjoint_left.mpr (fun x xc xu => (Finset.mem_sdiff.mp (contained xc)).2 xu)
  · intro C hC D hD neq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hC hD
    rcases hC with rfl|rfl <;> rcases hD with rfl|rfl
    · exact (neq rfl).elim
    · exact aAway
    · exact aAway.symm
    · exact (neq rfl).elim
  · intro x h
    by_cases xa : x ∈ A
    · exact ⟨A,Finset.mem_insert_self _ _,xa⟩
    · exact ⟨B,by simp,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩,xa⟩⟩
  · change ( {A,B} ∪ singleBlocks U ).card = k-1
    rw [extended_count _ _ sizes,Finset.card_pair_eq_two_iff.mpr different,uCard]
    omega

theorem partitionCore_injective {n k : Nat} (room : k+2 ≤ n) (fallback : Fin n)
    {S S' : Finset (Fin n)} (card : S.card = k) (card' : S'.card = k)
    (enough : 3 ≤ S.card) (enough' : 3 ≤ S'.card)
    (equal : partitionCore S enough fallback = partitionCore S' enough' fallback) : S = S' := by
  classical
  let T := partitionTriple S enough
  let T' := partitionTriple S' enough'
  let U := S \ T
  let U' := S' \ T'
  let W := Finset.univ \ U
  let W' := Finset.univ \ U'
  let v := partitionPivot W fallback
  let v' := partitionPivot W' fallback
  let A := T.erase v
  let A' := T'.erase v'
  let B := W \ A
  let B' := W' \ A'
  obtain ⟨vIn,vOut,aCard,bCard,_,_⟩ := partitionCore_data S card enough room fallback
  obtain ⟨vIn',vOut',aCard',bCard',_,_⟩ := partitionCore_data S' card' enough' room fallback
  change {A,B} ∪ singleBlocks U = {A',B'} ∪ singleBlocks U' at equal
  have sizes : ∀ C ∈ ({A,B} : Finset (Finset (Fin n))), 2 ≤ C.card := by
    intro C h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact aCard.1
    · rw [Finset.mem_singleton.mp h]
      exact bCard
  have sizes' : ∀ C ∈ ({A',B'} : Finset (Finset (Fin n))), 2 ≤ C.card := by
    intro C h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact aCard'.1
    · rw [Finset.mem_singleton.mp h]
      exact bCard'
  have uEq : U = U' := by
    ext x
    rw [← singleton_in_extended sizes,← singleton_in_extended sizes',equal]
  have vEq : v = v' := congrArg (fun C => partitionPivot (Finset.univ \ C) fallback) uEq
  have aMem : A ∈ ({A',B'} : Finset (Finset (Fin n))) := by
    apply (big_in_extended aCard.1).mp
    rw [← equal]
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have aEq : A = A' := by
    rcases Finset.mem_insert.mp aMem with h|h
    · exact h
    · have aB := Finset.mem_singleton.mp h
      have present : v' ∈ B' := Finset.mem_sdiff.mpr ⟨vIn',vOut'⟩
      have vNotA : v ∉ A := vOut
      exact (vNotA (by rwa [vEq,aB])).elim
  have recover (D : Finset (Fin n)) (dCard : D.card = 3) (x : Fin n) :
      D = if (D.erase x).card = 3 then D.erase x else insert x (D.erase x) := by
    by_cases present : x ∈ D
    · rw [Finset.card_erase_of_mem present,dCard,ite_eq_right (by decide),Finset.insert_erase present]
    · rw [Finset.erase_eq_of_notMem present,dCard,ite_eq_left rfl]
  have tEq : T = T' := by
    rw [recover T (triple_card S enough) v,recover T' (triple_card S' enough') v']
    change (if A.card = 3 then A else insert v A) = (if A'.card = 3 then A' else insert v' A')
    rw [aEq,vEq]
  have left : U ∪ T = S := Finset.sdiff_union_of_subset (triple_subset S enough)
  have right : U' ∪ T' = S' := Finset.sdiff_union_of_subset (triple_subset S' enough')
  rw [← left,← right,uEq,tEq]

theorem enough_partitions (n k : Nat) (lower : 3 ≤ k) (upper : k < n) :
    n.choose k ≤ (partitions n k).card := by
  classical
  by_cases edge : n = k+1
  · exact partitions_boundary n k lower edge
  have room : k+2 ≤ n := by omega
  let fallback : Fin n := ⟨0,by omega⟩
  have enough (S : allCandidates n k) : 3 ≤ S.val.card := by rw [mem_allCandidates.mp S.property]; exact lower
  let f : allCandidates n k → partitions n k := fun S =>
    ⟨partitionCore S.val (enough S) fallback,
      partitionCore_valid S.val (mem_allCandidates.mp S.property) (enough S) room fallback⟩
  have inj : Function.Injective f := by
    intro S S' eq
    apply Subtype.ext
    exact partitionCore_injective room fallback (mem_allCandidates.mp S.property)
      (mem_allCandidates.mp S'.property) (enough S) (enough S') (congrArg Subtype.val eq)
  simpa only [Fintype.card_coe,card_allCandidates] using Fintype.card_le_of_injective f inj

-- Single-edge and empty graphs constrain the bottom gates.
def AllowedGate (g : Gate) : Prop := g.op = .and ∨ g.op = .or ∨ g.op = .not

theorem and_true_iff {g : Gate} (op : g.op = .and) (w : List Bool) :
    evalStep w g = true ↔ ∀ i ∈ g.inputs, w.getD i false = true := by
  simp [evalStep,op,GateOp.eval,List.all_eq_true]

theorem or_true_iff {g : Gate} (op : g.op = .or) (w : List Bool) :
    evalStep w g = true ↔ ∃ i ∈ g.inputs, w.getD i false = true := by
  simp [evalStep,op,GateOp.eval,List.any_eq_true]

theorem not_empty {g : Gate} (op : g.op = .not) (noRead : g.inputs = []) (w : List Bool) :
    evalStep w g = true := by simp [evalStep,op,GateOp.eval,noRead]

theorem not_first {g : Gate} (op : g.op = .not) {i : Nat} {rest : List Nat}
    (reads : g.inputs = i::rest) (w : List Bool) :
    evalStep w g = !(w.getD i false) := by simp [evalStep,op,GateOp.eval,reads]

theorem raw_outside (w : List Bool) (i : Nat) (outside : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none outside]

theorem emptyGraph_read (n q : Nat) : (minGraph (∅ : Finset (Fin n))).getD q false = false := by
  by_cases valid : q < n.choose 2
  · obtain ⟨i,j,order,rfl⟩ := edgeIndex_exists valid
    apply Bool.eq_false_iff.mpr
    intro on
    exact Finset.notMem_empty i ((graphBits_read _ order).mp on).1
  · exact raw_outside _ _ (by simpa [minGraph] using Nat.le_of_not_gt valid)

theorem emptyGraph_false {n k : Nat} (large : 2 ≤ k) :
    ¬ containsClique (n := n) k (minGraph (∅ : Finset (Fin n))) := minGraph_small large (by simp; omega)

theorem choose_positive {n k : Nat} (upper : k ≤ n) :
    ∃ x : List Bool, x.length = n.choose 2 ∧ containsClique (n := n) k x := by
  obtain ⟨S,_,card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using upper)
  exact ⟨minGraph S,graphBits_length _,minGraph_true card⟩

theorem positive_bit_false {n k : Nat} (upper : k < n) (q : Nat) :
    ∃ x : List Bool, x.length = n.choose 2 ∧ containsClique (n := n) k x ∧ x.getD q false = false := by
  by_cases valid : q < n.choose 2
  · obtain ⟨i,j,order,rfl⟩ := edgeIndex_exists valid
    obtain ⟨S,card,off⟩ := makeEdgeFalse upper order
    exact ⟨minGraph S,graphBits_length _,minGraph_true card,off⟩
  · obtain ⟨x,length,yes⟩ := choose_positive upper.le
    exact ⟨x,length,yes,raw_outside _ _ (by omega)⟩

theorem positive_bit_true {n k : Nat} (lower : 2 ≤ k) (upper : k ≤ n) {q : Nat} (valid : q < n.choose 2) :
    ∃ x : List Bool, x.length = n.choose 2 ∧ containsClique (n := n) k x ∧ x.getD q false = true := by
  obtain ⟨i,j,order,rfl⟩ := edgeIndex_exists valid
  obtain ⟨S,card,on⟩ := makeEdgeTrue lower upper order
  exact ⟨minGraph S,graphBits_length _,minGraph_true card,on⟩

theorem negative_bit_true {n k : Nat} (lower : 3 ≤ k) {q : Nat} (valid : q < n.choose 2) :
    ∃ x : List Bool, x.length = n.choose 2 ∧ ¬ containsClique (n := n) k x ∧ x.getD q false = true := by
  obtain ⟨i,j,order,rfl⟩ := edgeIndex_exists valid
  let S : Finset (Fin n) := {i,j}
  have card : S.card = 2 := Finset.card_pair_eq_two_iff.mpr (ne_of_lt order)
  refine ⟨minGraph S,graphBits_length _,minGraph_small (by omega) (by omega),?_⟩
  exact (graphBits_read _ order).mpr (by simp [S])

theorem orWitness_gate {n k : Nat} (lower : 3 ≤ k) {g : Gate} (basis : AllowedGate g)
    {x : List Bool} (length : x.length = n.choose 2) (yes : evalStep x g = true)
    (implies : ∀ w : List Bool, w.length = n.choose 2 → evalStep w g = true → containsClique (n := n) k w) :
    g.op = .and := by
  rcases basis with op|op|op
  · exact op
  · obtain ⟨i,present,on⟩ := (or_true_iff op x).mp yes
    have valid : i < n.choose 2 := by
      by_contra! tooFar
      rw [raw_outside _ _ (by omega)] at on
      contradiction
    obtain ⟨w,wl,negative,inside⟩ := negative_bit_true lower valid
    exact (negative (implies w wl ((or_true_iff op w).mpr ⟨i,present,inside⟩))).elim
  · let w := minGraph (∅ : Finset (Fin n))
    have on : evalStep w g = true := by
      cases h : g.inputs with
      | nil => exact not_empty op h w
      | cons i rest => rw [not_first op h,emptyGraph_read]; rfl
    exact (emptyGraph_false (by omega : 2 ≤ k) (implies w (graphBits_length _) on)).elim

theorem andWitness_gate {n k : Nat} (lower : 3 ≤ k) (upper : k < n) {g : Gate} (basis : AllowedGate g)
    {x : List Bool} (length : x.length = n.choose 2) (no : evalStep x g = false)
    (implied : ∀ w : List Bool, w.length = n.choose 2 → containsClique (n := n) k w → evalStep w g = true) :
    g.op = .or := by
  classical
  rcases basis with op|op|op
  · have bad : ¬ ∀ i ∈ g.inputs, x.getD i false = true := by
      intro good
      rw [(and_true_iff op x).mpr good] at no
      contradiction
    obtain ⟨i,hi⟩ := not_forall.mp bad
    obtain ⟨reads,_⟩ := not_imp.mp hi
    obtain ⟨w,wl,yes,off⟩ := positive_bit_false upper i
    have on := (and_true_iff op w).mp (implied w wl yes) i reads
    rw [off] at on
    contradiction
  · exact op
  · cases reads : g.inputs with
    | nil =>
      rw [not_empty op reads] at no
      contradiction
    | cons i rest =>
      rw [not_first op reads] at no
      have on : x.getD i false = true := by simpa using no
      have valid : i < n.choose 2 := by
        by_contra! far
        rw [raw_outside _ _ (by omega)] at on
        contradiction
      obtain ⟨w,wl,yes,inside⟩ := positive_bit_true (n := n) (k := k) (by omega) upper.le valid
      have result := implied w wl yes
      rw [not_first op reads,inside] at result
      contradiction

theorem and_inter {n : Nat} {g : Gate} (op : g.op = .and) (S T : Finset (Fin n))
    (onS : evalStep (minGraph S) g = true) (onT : evalStep (minGraph T) g = true) :
    evalStep (minGraph (S ∩ T)) g = true := by
  classical
  apply (and_true_iff op _).mpr
  intro q hq
  have s := (and_true_iff op _).mp onS q hq
  have t := (and_true_iff op _).mp onT q hq
  have valid : q < n.choose 2 := by
    by_contra! far
    rw [raw_outside _ _ (by simpa [minGraph] using far)] at s
    contradiction
  obtain ⟨i,j,order,rfl⟩ := edgeIndex_exists valid
  have hs : i ∈ S ∧ j ∈ S := (graphBits_read _ order).mp s
  have ht : i ∈ T ∧ j ∈ T := (graphBits_read _ order).mp t
  exact (graphBits_read _ order).mpr ⟨Finset.mem_inter.mpr ⟨hs.1,ht.1⟩,Finset.mem_inter.mpr ⟨hs.2,ht.2⟩⟩

theorem or_join {n : Nat} {g : Gate} (op : g.op = .or) (A B : Fin n → Fin n → Prop)
    (offA : evalStep (graphBits A) g = false) (offB : evalStep (graphBits B) g = false) :
    evalStep (graphBits (fun i j => A i j ∨ B i j)) g = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨q,hq,value⟩ := (or_true_iff op _).mp on
  have valid : q < n.choose 2 := by
    by_contra! far
    rw [raw_outside _ _ (by simpa using far)] at value
    contradiction
  obtain ⟨i,j,order,rfl⟩ := edgeIndex_exists valid
  rcases (graphBits_read _ order).mp value with a|b
  · have hit := (or_true_iff op _).mpr ⟨_,hq,(graphBits_read A order).mpr a⟩
    rw [offA] at hit
    contradiction
  · have hit := (or_true_iff op _).mpr ⟨_,hq,(graphBits_read B order).mpr b⟩
    rw [offB] at hit
    contradiction

-- Distinct witnesses require distinct children of the output gate.
def RootComputes (n k : Nat) (gates : List Gate) (root : Gate) : Prop :=
  ∀ x : List Bool, x.length = n.choose 2 →
    (evalStep (evalPrefix gates x) root = true ↔ containsClique (n := n) k x)

theorem root_or_lower {n k : Nat} (lower : 3 ≤ k) (gates : List Gate) (root : Gate)
    (op : root.op = .or) (basis : ∀ g ∈ gates, AllowedGate g)
    (depth : depthStep (depthPrefix gates (n.choose 2)) root ≤ 2) (computes : RootComputes n k gates root) :
    n.choose k ≤ gates.length := by
  classical
  have existsChild (S : allCandidates n k) :
      ∃ j : Fin gates.length, gates[j.val].op = .and ∧ evalStep (minGraph S.val) gates[j.val] = true ∧
        ∀ x : List Bool, x.length = n.choose 2 → evalStep x gates[j.val] = true → containsClique (n := n) k x := by
    let w := minGraph S.val
    have length : w.length = n.choose 2 := graphBits_length _
    have yes := minGraph_true (mem_allCandidates.mp S.property)
    have top := (computes w length).mpr yes
    obtain ⟨i,reads,on⟩ := (or_true_iff op _).mp top
    have implies (x : List Bool) (len : x.length = n.choose 2) (value : (evalPrefix gates x).getD i false = true) :
        containsClique (n := n) k x :=
      (computes x len).mp ((or_true_iff op _).mpr ⟨i,reads,value⟩)
    rcases depthTwoChild gates root (n.choose 2) i reads depth with raw|⟨j,_,bottom⟩
    · rw [raw w length] at on
      have valid : i < n.choose 2 := by
        by_contra! far
        rw [raw_outside _ _ (by omega)] at on
        contradiction
      obtain ⟨x,len,negative,hit⟩ := negative_bit_true lower valid
      exact (negative (implies x len ((raw x len).trans hit))).elim
    · rw [bottom w length] at on
      have entail (x : List Bool) (len : x.length = n.choose 2) (value : evalStep x gates[j.val] = true) :
          containsClique (n := n) k x := implies x len ((bottom x len).trans value)
      exact ⟨j,orWitness_gate lower (basis _ (List.getElem_mem _)) length on entail,on,entail⟩
  let child (S : allCandidates n k) : Fin gates.length := Classical.choose (existsChild S)
  have inject : Function.Injective child := by
    intro S T equal
    by_contra distinct
    have different : S.val ≠ T.val := fun h => distinct (Subtype.ext h)
    obtain ⟨opS,yesS,entail⟩ := Classical.choose_spec (existsChild S)
    obtain ⟨_,yesT,_⟩ := Classical.choose_spec (existsChild T)
    change evalStep (minGraph T.val) gates[(child T).val] = true at yesT
    have sameGate := congrArg (fun j : Fin gates.length => gates[j.val]'j.isLt) equal
    rw [← sameGate] at yesT
    have on := and_inter opS S.val T.val yesS yesT
    have falseOn := minGraph_inter_false (by omega : 2 ≤ k)
      (mem_allCandidates.mp S.property) (mem_allCandidates.mp T.property) different
    exact falseOn (entail _ (graphBits_length _) on)
  simpa only [Fintype.card_coe,card_allCandidates,Fintype.card_fin] using Fintype.card_le_of_injective child inject

theorem root_and_lower {n k : Nat} (lower : 3 ≤ k) (upper : k < n) (gates : List Gate) (root : Gate)
    (op : root.op = .and) (basis : ∀ g ∈ gates, AllowedGate g)
    (depth : depthStep (depthPrefix gates (n.choose 2)) root ≤ 2) (computes : RootComputes n k gates root) :
    n.choose k ≤ gates.length := by
  classical
  have valid (P : partitions n k) : ValidPartition P.val := (mem_partitions.mp P.property).1
  have count (P : partitions n k) : P.val.card = k-1 := (mem_partitions.mp P.property).2
  have existsChild (P : partitions n k) :
      ∃ j : Fin gates.length, gates[j.val].op = .or ∧ evalStep (partitionBits (valid P)) gates[j.val] = false ∧
        ∀ x : List Bool, x.length = n.choose 2 → containsClique (n := n) k x → evalStep x gates[j.val] = true := by
    let w := partitionBits (valid P)
    have length : w.length = n.choose 2 := partitionBits_length _
    have no := partition_false (valid P) (count P) (by omega)
    have absent : ¬ ∀ i ∈ root.inputs, (evalPrefix gates w).getD i false = true := by
      intro all
      exact no ((computes w length).mp ((and_true_iff op _).mpr all))
    obtain ⟨i,hi⟩ := not_forall.mp absent
    obtain ⟨reads,off⟩ := not_imp.mp hi
    have rejects : (evalPrefix gates w).getD i false = false := Bool.eq_false_iff.mpr off
    have implied (x : List Bool) (len : x.length = n.choose 2) (positive : containsClique (n := n) k x) :
        (evalPrefix gates x).getD i false = true :=
      (and_true_iff op _).mp ((computes x len).mpr positive) i reads
    rcases depthTwoChild gates root (n.choose 2) i reads depth with raw|⟨j,_,bottom⟩
    · obtain ⟨x,len,positive,offInput⟩ := positive_bit_false upper i
      have on := implied x len positive
      rw [raw x len,offInput] at on
      contradiction
    · rw [bottom w length] at rejects
      have entail (x : List Bool) (len : x.length = n.choose 2) (positive : containsClique (n := n) k x) :
          evalStep x gates[j.val] = true := (bottom x len).symm.trans (implied x len positive)
      exact ⟨j,andWitness_gate lower upper (basis _ (List.getElem_mem _)) length rejects entail,rejects,entail⟩
  let child (P : partitions n k) : Fin gates.length := Classical.choose (existsChild P)
  have inject : Function.Injective child := by
    intro P Q equal
    by_contra distinct
    have different : P.val ≠ Q.val := fun h => distinct (Subtype.ext h)
    obtain ⟨opP,noP,entail⟩ := Classical.choose_spec (existsChild P)
    obtain ⟨_,noQ,_⟩ := Classical.choose_spec (existsChild Q)
    change evalStep (partitionBits (valid Q)) gates[(child Q).val] = false at noQ
    have sameGate := congrArg (fun j : Fin gates.length => gates[j.val]'j.isLt) equal
    rw [← sameGate] at noQ
    let A : Fin n → Fin n → Prop := fun i j => classOf (valid P) i ≠ classOf (valid P) j
    let B : Fin n → Fin n → Prop := fun i j => classOf (valid Q) i ≠ classOf (valid Q) j
    have off := or_join opP A B noP noQ
    have positive := partition_join_true (valid P) (valid Q) (count P) (count Q) (by omega) different
    have on := entail _ (graphBits_length _) positive
    rw [off] at on
    contradiction
  have le : (partitions n k).card ≤ gates.length := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective child inject
  exact (enough_partitions n k lower upper).trans le

theorem root_not_impossible {n k : Nat} (lower : 3 ≤ k) (upper : k < n) (gates : List Gate) (root : Gate)
    (op : root.op = .not) (basis : ∀ g ∈ gates, AllowedGate g)
    (depth : depthStep (depthPrefix gates (n.choose 2)) root ≤ 2) (computes : RootComputes n k gates root) :
    False := by
  let empty := minGraph (∅ : Finset (Fin n))
  have negative : ¬ containsClique (n := n) k empty := emptyGraph_false (by omega)
  have emptyLength : empty.length = n.choose 2 := graphBits_length _
  have onPositive (x : List Bool) (len : x.length = n.choose 2) (yes : containsClique (n := n) k x) :
      evalStep (evalPrefix gates x) root = true := (computes x len).mpr yes
  cases reads : root.inputs with
  | nil =>
    exact negative ((computes _ emptyLength).mp (not_empty op reads _))
  | cons i rest =>
    have mem : i ∈ root.inputs := by simp [reads]
    have needs (x : List Bool) : evalStep (evalPrefix gates x) root =
        !((evalPrefix gates x).getD i false) := not_first op reads _
    rcases depthTwoChild gates root (n.choose 2) i mem depth with raw|⟨j,_,bottom⟩
    · apply negative
      apply (computes empty emptyLength).mp
      rw [needs,raw empty emptyLength,emptyGraph_read]
      rfl
    · have function (x : List Bool) (len : x.length = n.choose 2) :
          evalStep (evalPrefix gates x) root = !(evalStep x gates[j.val]) := by rw [needs,bottom x len]
      rcases basis _ (List.getElem_mem j.isLt) with andOp|orOp|notOp
      · cases h : gates[j.val].inputs with
        | nil =>
          obtain ⟨x,len,on⟩ := choose_positive upper.le
          have child := (and_true_iff andOp x).mpr (by simp [h])
          have parent := onPositive x len on
          rw [function x len,child] at parent
          contradiction
        | cons q qs =>
          have child : evalStep empty gates[j.val] = false := by
            apply Bool.eq_false_iff.mpr
            intro on
            have value := (and_true_iff andOp empty).mp on q (by simp [h])
            rw [emptyGraph_read] at value
            contradiction
          exact negative ((computes empty emptyLength).mp (by rw [function empty emptyLength,child]; rfl))
      · have child : evalStep empty gates[j.val] = false := by
          apply Bool.eq_false_iff.mpr
          intro on
          obtain ⟨q,_,value⟩ := (or_true_iff orOp empty).mp on
          rw [emptyGraph_read] at value
          contradiction
        exact negative ((computes empty emptyLength).mp (by rw [function empty emptyLength,child]; rfl))
      · cases h : gates[j.val].inputs with
        | nil =>
          obtain ⟨x,len,on⟩ := choose_positive upper.le
          have parent := onPositive x len on
          rw [function x len,not_empty notOp h] at parent
          contradiction
        | cons q qs =>
          obtain ⟨x,len,on,off⟩ := positive_bit_false upper q
          have parent := onPositive x len on
          rw [function x len,not_first notOp h,off] at parent
          contradiction

theorem cliqueLower (n k : Nat) (lower : 3 ≤ k) (upper : k < n) (C : Circuit)
    (basis : ∀ g ∈ C.gates, AllowedGate g) (depth : C.depth (n.choose 2) ≤ 2)
    (computes : ∀ x : List Bool, x.length = n.choose 2 → (C.eval x = true ↔ containsClique (n := n) k x)) :
    n.choose k+1 ≤ C.size := by
  let m := n.choose 2
  change (depthPrefix C.gates m).getD C.output 0 ≤ 2 at depth
  change ∀ x : List Bool, x.length = m →
    ((evalPrefix C.gates x).getD C.output false = true ↔ containsClique (n := n) k x) at computes
  have notRaw : m ≤ C.output := by
    by_contra! raw
    obtain ⟨x,len,on,off⟩ := positive_bit_false upper C.output
    have yes := (computes x len).mpr on
    rw [show (evalPrefix C.gates x).getD C.output false = x.getD C.output false from
      wireFold_input _ _ _ _ (by omega) _,off] at yes
    contradiction
  have present : C.output < m+C.gates.length := by
    by_contra! far
    obtain ⟨x,len,on⟩ := choose_positive upper.le
    have yes := (computes x len).mpr on
    have outside : (evalPrefix C.gates x).length ≤ C.output := by rw [evalPrefix_length,len]; exact far
    rw [raw_outside _ _ outside] at yes
    contradiction
  let j := C.output-m
  have index : j < C.gates.length := by dsimp [j]; omega
  have output : C.output = m+j := by dsimp [j]; omega
  let gates := C.gates.take j
  let root := C.gates[j]
  have rootBasis : AllowedGate root := basis _ (List.getElem_mem index)
  have earlierBasis : ∀ g ∈ gates, AllowedGate g := fun g mem => basis g (List.mem_of_mem_take mem)
  have rootDepth : depthStep (depthPrefix gates m) root ≤ 2 := by
    simpa only [output,depth_of_gate C.gates m j index] using depth
  have rootComputes : RootComputes n k gates root := by
    intro x len
    have yes := computes x len
    have ev := eval_of_gate C.gates x j index
    rw [len,← output] at ev
    rwa [ev] at yes
  have enough : n.choose k ≤ gates.length := by
    rcases rootBasis with andOp|orOp|notOp
    · exact root_and_lower lower upper gates root andOp earlierBasis rootDepth rootComputes
    · exact root_or_lower lower gates root orOp earlierBasis rootDepth rootComputes
    · exact (root_not_impossible lower upper gates root notOp earlierBasis rootDepth rootComputes).elim
  have count : gates.length = j := by simp [gates,List.length_take,Nat.min_eq_left index.le]
  change n.choose k+1 ≤ C.gates.length
  omega

end PEqualNP.Outside.L_clb_758

theorem PEqualNP.Outside.L_clb_758 :
  ∀ (n k : ℕ), 3 ≤ k → k < n →
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧
      C.depth (n.choose 2) ≤ 2 ∧
      (∀ x : List Bool, x.length = n.choose 2 →
        (C.eval x = true ↔
          ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
            x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) ∧
      C.size = n.choose k + 1) ∧
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) →
      C.depth (n.choose 2) ≤ 2 →
      (∀ x : List Bool, x.length = n.choose 2 →
        (C.eval x = true ↔
          ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
            x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
      n.choose k + 1 ≤ C.size := by
  intro n k lower upper
  exact ⟨PEqualNP.Outside.L_clb_758.cliqueUpper n k,PEqualNP.Outside.L_clb_758.cliqueLower n k lower upper⟩
