import PEqualNP.Defs
import PEqualNP.Outside.L_meta_53180
namespace PEqualNP.Outside.L_meta_9755.SafeInputs
open CircuitLowerBounds MetaComplexity
open Classical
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
  have hj' : j < (gs n 0 c.gates).length := hj
  change i ∈ ((gs n 0 c.gates).getD j ⟨.or,[]⟩).inputs at hi
  exact back_gs n 0 c.gates j hj' i (by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',Option.getD_some] using hi)
theorem fan (n : Nat) (c : Circuit) (hc : FanInTwo c) : FanInTwo (pad n c) :=
  fan_gs n 0 c.gates hc
theorem size (n : Nat) (c : Circuit) : (pad n c).size = c.size := length_gs n 0 c.gates
theorem nots_gs (n j : Nat) (l : List Gate) :
    PEqualNP.NotBracket.notCount ⟨gs n j l,0⟩ =
      PEqualNP.NotBracket.notCount ⟨l,0⟩ := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
    have t := ih (j+1)
    unfold PEqualNP.NotBracket.notCount at t ⊢
    by_cases h : a.op = GateOp.not <;> simpa [gs,gate,h] using t
theorem neg (n : Nat) (c : Circuit) : PEqualNP.NotBracket.notCount (pad n c) =
    PEqualNP.NotBracket.notCount c := nots_gs n 0 c.gates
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
    have no : w.getD i false = false := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none le]
    simpa only [addr,if_neg h,no] using s.blank
theorem save (w : List Bool) (i : Nat) (v : Bool) (h : i < w.length) :
    (w++[v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem advance {n j : Nat} {w v} (s : Sim n j w v) (g : Gate) :
    Sim n (j+1) (step w g) (step v (gate n j g)) := by
  let a := g.op.eval (g.inputs.map fun i => w.getD i false)
  have u : step v (gate n j g) = v++[a] := by simp only [step,gate,List.map_map,Function.comp_def,a,read s]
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
  change (run (gs x.length 0 c.gates) (x++[false,true])).getD
    (addr x.length c.gates.length c.output) false = (run c.gates x).getD c.output false
  simpa only [Nat.zero_add] using read h c.output
theorem output_bound (n : Nat) (c : Circuit) : (pad n c).output < n+2+(pad n c).size := by
  rw [size]
  exact addr_lt n c.gates.length c.output
end PEqualNP.Outside.L_meta_9755.SafeInputs


namespace PEqualNP.Outside.L_meta_9755.Charged
open CircuitLowerBounds MetaComplexity
open PEqualNP.Outside.L_meta_9755.SafeInputs

theorem sample_bound {n m s : Nat} (target : (Fin n → Bool) → Bool)
    (h : HasCircuitSize n target s) (rows : Fin (m+1) → Fin n → Bool) :
    PEqualNP.Outside.L_meta_53180.Program (PEqualNP.Outside.L_meta_53180.given rows) (fun (_ : Fin 1) t => target (rows t)) s 1 1 s := by
  obtain ⟨C,fan0,lim,ok⟩ := h
  let B := pad n C
  have hb := output_bound n C
  apply PEqualNP.Outside.L_meta_53180.forward rows _ (by decide)
  refine ⟨B,fun _ => B.output,fan n C fan0,back n C,hb,fun _ => hb,?_,?_,?_⟩
  · intro j r
    change B.eval (List.ofFn (rows r) ++ [false,true]) = _
    have v := eval C (List.ofFn (rows r))
    rw [List.length_ofFn] at v
    exact v.trans (ok (rows r))
  · change (pad n C).size - _ ≤ s
    rw [size]
    omega
  · have bn : NotBracket.notCount B ≤ B.size := by
      exact List.length_filter_le _ _
    have bl : B.size ≤ s := (size n C).le.trans lim
    simp only [one_mul]
    omega

def graph (x : Fin 10 → Bool) : Bool :=
  (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) ||
  (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) ||
  (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) ||
  (x 6 && x 9) || (x 7 && x 9)

theorem posted_of_obstruction {m : Nat} (rows : Fin (m+1) → Fin 10 → Bool)
    (obstruction : ¬ PEqualNP.Outside.L_meta_53180.Program (PEqualNP.Outside.L_meta_53180.given rows) (fun (_ : Fin 1) t => graph (rows t)) 18 1 1 18) :
    ¬ HasCircuitSize 10 graph 18 :=
  fun h => obstruction (sample_bound graph h rows)
end PEqualNP.Outside.L_meta_9755.Charged
