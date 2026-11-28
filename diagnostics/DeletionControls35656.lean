import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_35656
def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 3, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 3, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 3, 6, 5, 6, 0, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

def minor0 : Circuit := ⟨[⟨.or,[1,3]⟩,⟨.or,[5,6]⟩,⟨.and,[8,9]⟩,⟨.or,[1,2]⟩,⟨.and,[11,4]⟩,⟨.and,[5,6]⟩,⟨.or,[3,2]⟩,⟨.or,[14,4]⟩,⟨.and,[15,7]⟩,⟨.or,[10,12]⟩,⟨.or,[17,13]⟩,⟨.or,[18,16]⟩],19⟩

def minor1 : Circuit := ⟨[⟨.or,[7,4]⟩,⟨.and,[8,2]⟩,⟨.and,[5,6]⟩,⟨.or,[4,3]⟩,⟨.or,[7,0]⟩,⟨.and,[11,12]⟩,⟨.or,[5,7]⟩,⟨.or,[14,6]⟩,⟨.or,[3,0]⟩,⟨.and,[15,16]⟩,⟨.or,[9,10]⟩,⟨.or,[18,13]⟩,⟨.or,[19,17]⟩],20⟩

def minor2 : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.or,[5,6]⟩,⟨.or,[0,4]⟩,⟨.or,[9,4]⟩,⟨.or,[9,0]⟩,⟨.or,[12,7]⟩,⟨.and,[13,3]⟩,⟨.and,[8,11]⟩,⟨.and,[5,6]⟩,⟨.and,[10,7]⟩,⟨.or,[14,15]⟩,⟨.or,[18,16]⟩,⟨.or,[19,17]⟩],20⟩

def minor3 : Circuit := ⟨[⟨.or,[2,0]⟩,⟨.or,[4,8]⟩,⟨.or,[4,6]⟩,⟨.or,[5,10]⟩,⟨.or,[1,0]⟩,⟨.and,[2,4]⟩,⟨.and,[5,6]⟩,⟨.and,[7,9]⟩,⟨.and,[11,12]⟩,⟨.or,[15,16]⟩,⟨.or,[14,17]⟩,⟨.or,[13,18]⟩],19⟩

def minor4 : Circuit := ⟨[⟨.or,[0,3]⟩,⟨.or,[1,8]⟩,⟨.or,[5,6]⟩,⟨.or,[2,8]⟩,⟨.and,[9,10]⟩,⟨.and,[7,11]⟩,⟨.and,[6,5]⟩,⟨.and,[0,3]⟩,⟨.or,[14,15]⟩,⟨.or,[13,16]⟩,⟨.or,[12,17]⟩],18⟩

def minor5 : Circuit := ⟨[⟨.or,[6,7]⟩,⟨.or,[4,7]⟩,⟨.or,[0,7]⟩,⟨.or,[3,4]⟩,⟨.or,[0,3]⟩,⟨.or,[4,6]⟩,⟨.and,[1,13]⟩,⟨.and,[12,8]⟩,⟨.and,[2,9]⟩,⟨.and,[11,10]⟩,⟨.or,[14,15]⟩,⟨.or,[18,16]⟩,⟨.or,[19,17]⟩],20⟩

def minor6 : Circuit := ⟨[⟨.or,[5,7]⟩,⟨.or,[4,7]⟩,⟨.or,[0,7]⟩,⟨.or,[3,4]⟩,⟨.or,[0,3]⟩,⟨.or,[4,5]⟩,⟨.and,[1,13]⟩,⟨.and,[12,8]⟩,⟨.and,[2,9]⟩,⟨.and,[11,10]⟩,⟨.or,[14,15]⟩,⟨.or,[18,16]⟩,⟨.or,[19,17]⟩],20⟩

def minor7 : Circuit := ⟨[⟨.or,[1,0]⟩,⟨.or,[3,8]⟩,⟨.or,[6,9]⟩,⟨.or,[2,8]⟩,⟨.and,[3,0]⟩,⟨.and,[4,11]⟩,⟨.and,[6,9]⟩,⟨.and,[5,10]⟩,⟨.or,[12,13]⟩,⟨.or,[16,14]⟩,⟨.or,[17,15]⟩],18⟩

def minors : Fin 8 → Circuit := ![minor0,minor1,minor2,minor3,minor4,minor5,minor6,minor7]
def prices : Fin 8 → Nat := ![12,13,13,12,11,13,13,11]
def good (g : Gate) : Bool :=
  (match g.op with | .or | .and => true | _ => false) && decide (g.inputs.length ≤ 2)
def clamp (i : Fin 8) (x : Fin 8 → Bool) (j : Fin 8) := if i = j then false else x j

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem checkedShape : ∀ i, (minors i).size = prices i ∧ (minors i).gates.all good = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check0 : ∀ x : Fin 8 → Bool, (minors 0).eval (List.ofFn x) = target (clamp 0 x) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check1 : ∀ x : Fin 8 → Bool, (minors 1).eval (List.ofFn x) = target (clamp 1 x) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check2 : ∀ x : Fin 8 → Bool, (minors 2).eval (List.ofFn x) = target (clamp 2 x) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check3 : ∀ x : Fin 8 → Bool, (minors 3).eval (List.ofFn x) = target (clamp 3 x) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check4 : ∀ x : Fin 8 → Bool, (minors 4).eval (List.ofFn x) = target (clamp 4 x) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check5 : ∀ x : Fin 8 → Bool, (minors 5).eval (List.ofFn x) = target (clamp 5 x) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check6 : ∀ x : Fin 8 → Bool, (minors 6).eval (List.ofFn x) = target (clamp 6 x) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check7 : ∀ x : Fin 8 → Bool, (minors 7).eval (List.ofFn x) = target (clamp 7 x) := by decide +kernel
theorem correct (i : Fin 8) (x : Fin 8 → Bool) :
    (minors i).eval (List.ofFn x) = target (clamp i x) := by
  fin_cases i <;> first | exact check0 x | exact check1 x | exact check2 x | exact check3 x | exact check4 x | exact check5 x | exact check6 x | exact check7 x
end PEqualNP.Outside.L_meta_35656

open PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_meta_35656 in
theorem PEqualNP.Outside.L_meta_35656 : ∀ i : Fin 8, ∃ C : Circuit, C.size = prices i ∧
    (∀ g ∈ C.gates, (g.op = GateOp.or ∨ g.op = GateOp.and) ∧ g.inputs.length ≤ 2) ∧
    ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target (clamp i x) := by
  intro i
  refine ⟨minors i, (checkedShape i).1, ?_, correct i⟩
  intro g hg
  have h := List.all_eq_true.mp (checkedShape i).2 g hg
  unfold good at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨op,arity⟩ := h
  refine ⟨?_,arity⟩
  cases eq : g.op <;> simp_all [good]
