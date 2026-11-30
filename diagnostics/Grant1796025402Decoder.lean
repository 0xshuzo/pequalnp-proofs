import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25454.Atlas
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

structure Rec where
  mask : Nat
  cost : Nat
  output : Nat
  ops : List Nat

def gate (g : Nat) : Gate :=
  if g=2048 then ⟨.and,[]⟩ else ⟨if g%2=1 then .or else .and,[g/2%32,g/64]⟩
def circ (r : Rec) : Circuit := ⟨r.ops.map gate,r.output⟩
def raw : List Nat := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def nstep (w : List Nat) (g : Nat) : List Nat := w ++ [if g=2048 then 33554431 else
  if g%2=1 then (w.getD (g/2%32) 0) ||| (w.getD (g/64) 0) else
    (w.getD (g/2%32) 0) &&& (w.getD (g/64) 0)]
def bits (k : Nat) (w : List Nat) := w.map (fun a => a.testBit k)
def back (n : Nat) : List Nat → Bool
  | [] => true
  | g::gs => ((g=2048) || ((g/2%32<n) && (g/64<n))) && back (n+1) gs
def valid (r : Rec) : Bool := back 10 r.ops && decide (r.ops.length≤r.cost) &&
  ((r.ops.foldl nstep raw).getD r.output 0 == r.mask)
def board (m : Nat) (u v : Fin 5) := m.testBit (5*u.val+v.val)

theorem fetch (k i : Nat) (w : List Nat) : (bits k w).getD i false=(w.getD i 0).testBit k := by
  induction w generalizing i with
  | nil => simp [bits]
  | cons a xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem same (k : Fin 25) (gs : List Nat) (w : List Nat) :
    (gs.map gate).foldl (fun l (g : Gate) => l ++ [g.op.eval (g.inputs.map (fun i => l.getD i false))]) (bits k.val w)
      = bits k.val (gs.foldl nstep w) := by
  induction gs generalizing w with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.foldl_cons]
    let st := fun (l : List Bool) (g : Gate) => l ++ [g.op.eval (g.inputs.map (fun i => l.getD i false))]
    have unit : st (bits k.val w) (gate a) = bits k.val (nstep w a) := by
      have ones : (33554431:Nat).testBit k.val=true := (show ∀ j : Fin 25, (33554431:Nat).testBit j.val=true by decide) k
      by_cases z : a=2048
      · simp [st,gate,nstep,z,bits,GateOp.eval,ones]
      · by_cases o : a%2=1
        · simp only [st,gate,nstep,z,o,if_false,if_true,GateOp.eval,List.map_cons,List.map_nil,
            List.any_cons,List.any_nil,id_eq,Bool.or_false,fetch]
          simp [bits,Nat.testBit_or]
        · simp only [st,gate,nstep,z,o,if_false,if_true,GateOp.eval,List.map_cons,List.map_nil,
            List.all_cons,List.all_nil,id_eq,Bool.and_true,fetch]
          simp [bits,Nat.testBit_and]
    exact (congrArg (List.foldl st · (xs.map gate)) unit).trans (ih _)

theorem norm (g : Nat) : ((gate g).op ∈ ({GateOp.and,GateOp.or} : Set GateOp)) ∧ (gate g).inputs.length≤2 := by
  by_cases z : g=2048 <;> by_cases o : g%2=1 <;> simp [gate,z,o]
theorem earlier (n : Nat) (gs : List Nat) (h : back n gs=true) :
    ∀ j, (hj : j<gs.length) → ∀ a∈(gate gs[j]).inputs, a<n+j := by
  induction gs generalizing n with
  | nil => simp
  | cons g xs ih =>
    simp only [back,Bool.and_eq_true] at h
    intro j hj a ha
    cases j with
    | zero =>
      change a ∈ (gate g).inputs at ha
      by_cases z : g=2048
      · simp [gate,z] at ha
      · have hp : g/2%32<n ∧ g/64<n := by simpa [z] using h.1
        simp only [gate,z,if_false,List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl|rfl <;> omega
    | succ j =>
      have hj' : j<xs.length := by simpa using hj
      have h' := ih (n+1) h.2 j hj' a ha
      omega

theorem evidence (r : Rec) (h : valid r=true) :
    Monotone2 (circ r) ∧ ReadsBack 10 (circ r) ∧ (circ r).size≤r.cost ∧ Represents (board r.mask) (circ r) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨?_,?_,?_,?_⟩
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    exact norm a
  · intro j hj i hi
    have hj' : j<r.ops.length := by simpa [circ] using hj
    have eqg : gateAt (circ r) j = gate r.ops[j] := by simp [gateAt,circ,List.getD_eq_getElem?_getD,hj']
    rw [eqg] at hi
    exact earlier 10 r.ops h.1.1 j hj' i hi
  · simpa [circ,Circuit.size] using h.1.2
  · intro u v
    let k : Fin 25 := ⟨5*u.val+v.val,by have h1:=u.isLt; have h2:=v.isLt; omega⟩
    have base : oneEach u v = bits k.val raw := (show ∀ a b : Fin 5, oneEach a b = bits (5*a.val+b.val) raw by decide +kernel) u v
    change ((r.ops.map gate).foldl _ (oneEach u v)).getD r.output false = r.mask.testBit k.val
    rw [base,same,fetch,h.2]

def p0 : List Rec := [
  ⟨0,6,100,[]⟩,
  ⟨33554431,6,10,[2048]⟩,
  ⟨33485159,14,23,[395,527,723,655,657,779,832,898,1121,772,1253,966,1385,301]⟩,
  ⟨32978976,14,16,[197,461,721,322,788,923,287]⟩,
  ⟨26880193,15,23,[461,525,591,523,851,320,642,1055,708,1187,774,1319,904,1451]⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem p0ok : p0.all valid = true := by decide +kernel

end PEqualNP.Outside.L_meta_25454.Atlas
