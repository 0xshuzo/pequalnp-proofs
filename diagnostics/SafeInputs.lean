import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.SafeInputs
open CircuitLowerBounds MetaComplexity
def shift (n i : Nat) := if i < n then i else i+2
def addr (n j i : Nat) := if i < n+j then shift n i else n
def gate (n j : Nat) (g : Gate) : Gate := ⟨g.op,g.inputs.map (addr n j)⟩
def gs (n : Nat) : Nat → List Gate → List Gate
  | _, [] => []
  | j, g::rest => gate n j g :: gs n (j+1) rest
def pad (n : Nat) (c : Circuit) : Circuit :=
  ⟨gs n 0 c.gates, addr n c.gates.length c.output⟩
theorem addr_lt (n j i : Nat) : addr n j i < n+2+j := by
  unfold addr shift
  split <;> first | split <;> omega | omega
theorem length_gs (n j : Nat) (l : List Gate) : (gs n j l).length = l.length := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih => simp [gs,ih]
theorem fan_gs (n j : Nat) (l : List Gate) (h : FanInTwo ⟨l,0⟩) :
    FanInTwo ⟨gs n j l,0⟩ := by
  induction l generalizing j with
  | nil => simpa [gs] using h
  | cons a l ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa [gate] using h a (by simp)
    · exact ih (j+1) (fun g hg => h g (by simp [hg])) x hx
theorem back_gs (n j : Nat) (l : List Gate) :
    ∀ t, (h : t < (gs n j l).length) →
      ∀ i ∈ (gs n j l)[t].inputs, i < n+2+j+t := by
  induction l generalizing j with
  | nil => simp [gs]
  | cons a l ih =>
    intro t ht i hi
    cases t with
    | zero =>
      change i ∈ a.inputs.map (addr n j) at hi
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      simpa using addr_lt n j u
    | succ t =>
      have lt : t < (gs n (j+1) l).length := by simpa [gs] using ht
      have b := ih (j+1) t lt i hi
      omega
theorem back (n : Nat) (c : Circuit) : NestedCover.ReadsBack (n+2) (pad n c) := by
  intro j hj i hi
  exact back_gs n 0 c.gates j hj i (by
    simpa [NestedCover.gateAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,pad] using hi)
theorem fan (n : Nat) (c : Circuit) (hc : FanInTwo c) : FanInTwo (pad n c) :=
  fan_gs n 0 c.gates hc
theorem size (n : Nat) (c : Circuit) : (pad n c).size = c.size := length_gs n 0 c.gates
theorem filter_gs (n j : Nat) (l : List Gate) :
    ((gs n j l).filter (fun g => decide (g.op = GateOp.not))).length =
    (l.filter (fun g => decide (g.op = GateOp.not))).length := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih => by_cases h : a.op = GateOp.not <;> simp [gs,gate,h,ih]
theorem neg (n : Nat) (c : Circuit) : PEqualNP.NotBracket.notCount (pad n c) =
    PEqualNP.NotBracket.notCount c := filter_gs n 0 c.gates
def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (l : List Gate) (w : List Bool) := l.foldl step w
structure Sim (n j : Nat) (w v : List Bool) : Prop where
  wl : w.length = n+j
  vl : v.length = n+2+j
  blank : v.getD n false = false
  same : ∀ i, i < n+j → v.getD (shift n i) false = w.getD i false
theorem read {n j : Nat} {w v} (s : Sim n j w v) (i : Nat) :
    v.getD (addr n j i) false = w.getD i false := by
  by_cases h : i < n+j
  · simpa [addr,h] using s.same i h
  · have le : w.length ≤ i := by rw [s.wl]; omega
    simp [addr,h,s.blank,List.getD_eq_getElem?_getD,List.getElem?_eq_none le]
theorem save (w : List Bool) (i : Nat) (v : Bool) (h : i < w.length) :
    (w++[v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem advance {n j : Nat} {w v} (s : Sim n j w v) (g : Gate) :
    Sim n (j+1) (step w g) (step v (gate n j g)) := by
  let a := g.op.eval (g.inputs.map fun i => w.getD i false)
  have u : step v (gate n j g) = v++[a] := by simp [step,gate,List.map_map,Function.comp_def,a,read s]
  change Sim n (j+1) (w++[a]) _
  rw [u]
  constructor
  · simp [s.wl,Nat.add_assoc]
  · simp [s.vl,Nat.add_assoc]
  · exact (save v n a (by rw [s.vl]; omega)).trans s.blank
  · intro i hi
    by_cases old : i < n+j
    · have k : shift n i < v.length := by rw [s.vl]; unfold shift; split <;> omega
      rw [save v _ a k,save w i a (by rw [s.wl]; exact old)]
      exact s.same i old
    · have eq : i = n+j := by omega
      have lv : shift n i = v.length := by rw [s.vl]; unfold shift; split <;> omega
      have lw : i = w.length := eq.trans s.wl.symm
      rw [lv,lw]
      simp
theorem start (x : List Bool) : Sim x.length 0 x (x++[false,true]) := by
  constructor
  · simp
  · simp
  · simp
  · intro i h
    have hi : i < x.length := by omega
    simp [shift,hi,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
theorem run_sim (n j : Nat) (l : List Gate) {w v} (s : Sim n j w v) :
    Sim n (j+l.length) (run l w) (run (gs n j l) v) := by
  induction l generalizing j w v with
  | nil => simpa [run,gs] using s
  | cons a l ih =>
    have h := ih (j+1) (advance s a)
    simpa [gs,run,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
theorem eval (c : Circuit) (x : List Bool) :
    (pad x.length c).eval (x++[false,true]) = c.eval x := by
  have h := run_sim x.length 0 c.gates (start x)
  simpa [pad,Circuit.eval,Circuit.wires,run,step] using read h c.output
theorem output_bound (n : Nat) (c : Circuit) : (pad n c).output < n+2+(pad n c).size := by
  rw [size]
  exact addr_lt n c.gates.length c.output
end PEqualNP.Outside.L_meta_9755.SafeInputs
