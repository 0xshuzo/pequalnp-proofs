import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_59403

def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 2, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

def bank (i : Fin 8) (b : Bool) : Circuit :=
  match i.val, b with
  | 0, false => ⟨[⟨.or,[7,6]⟩,⟨.or,[6,4]⟩,⟨.or,[5,1]⟩,⟨.or,[3,2]⟩,⟨.or,[2,1]⟩,⟨.or,[8,5]⟩,⟨.or,[8,3]⟩,⟨.or,[7,12]⟩,⟨.and,[15,9]⟩,⟨.and,[14,10]⟩,⟨.and,[13,11]⟩,⟨.or,[16,17]⟩,⟨.or,[19,18]⟩], 20⟩
  | 0, true => ⟨[⟨.and,[1,6]⟩,⟨.and,[2,6]⟩,⟨.or,[3,4]⟩,⟨.or,[10,5]⟩,⟨.or,[11,7]⟩,⟨.or,[12,8]⟩,⟨.or,[13,9]⟩], 14⟩
  | 1, false => ⟨[⟨.or,[7,5]⟩,⟨.or,[6,0]⟩,⟨.or,[5,4]⟩,⟨.or,[3,2]⟩,⟨.or,[2,0]⟩,⟨.or,[8,6]⟩,⟨.or,[8,3]⟩,⟨.or,[7,12]⟩,⟨.and,[15,10]⟩,⟨.and,[14,9]⟩,⟨.and,[13,11]⟩,⟨.or,[16,17]⟩,⟨.or,[19,18]⟩], 20⟩
  | 1, true => ⟨[⟨.and,[0,5]⟩,⟨.and,[2,5]⟩,⟨.or,[3,4]⟩,⟨.or,[10,6]⟩,⟨.or,[11,7]⟩,⟨.or,[12,8]⟩,⟨.or,[13,9]⟩], 14⟩
  | 2, false => ⟨[⟨.or,[7,3]⟩,⟨.or,[6,0]⟩,⟨.or,[5,1]⟩,⟨.or,[4,3]⟩,⟨.or,[1,0]⟩,⟨.or,[8,6]⟩,⟨.or,[8,5]⟩,⟨.or,[7,12]⟩,⟨.and,[15,11]⟩,⟨.and,[14,9]⟩,⟨.and,[13,10]⟩,⟨.or,[16,17]⟩,⟨.or,[19,18]⟩], 20⟩
  | 2, true => ⟨[⟨.and,[0,3]⟩,⟨.and,[1,3]⟩,⟨.or,[4,5]⟩,⟨.or,[10,6]⟩,⟨.or,[11,7]⟩,⟨.or,[12,8]⟩,⟨.or,[13,9]⟩], 14⟩
  | 3, false => ⟨[⟨.or,[7,6]⟩,⟨.or,[6,4]⟩,⟨.or,[5,4]⟩,⟨.or,[2,1]⟩,⟨.or,[2,0]⟩,⟨.or,[7,10]⟩,⟨.or,[7,11]⟩,⟨.or,[5,11]⟩,⟨.and,[13,12]⟩,⟨.and,[14,9]⟩,⟨.and,[8,15]⟩,⟨.or,[16,17]⟩,⟨.or,[19,18]⟩], 20⟩
  | 3, true => ⟨[⟨.and,[2,4]⟩,⟨.or,[0,1]⟩,⟨.or,[9,5]⟩,⟨.or,[10,6]⟩,⟨.or,[11,7]⟩,⟨.or,[12,8]⟩], 13⟩
  | 4, false => ⟨[⟨.or,[7,5]⟩,⟨.or,[7,3]⟩,⟨.or,[6,0]⟩,⟨.or,[5,1]⟩,⟨.or,[3,2]⟩,⟨.or,[10,11]⟩,⟨.or,[10,12]⟩,⟨.or,[11,12]⟩,⟨.and,[9,13]⟩,⟨.and,[8,14]⟩,⟨.and,[6,15]⟩,⟨.or,[16,17]⟩,⟨.or,[19,18]⟩], 20⟩
  | 4, true => ⟨[⟨.and,[3,5]⟩,⟨.and,[3,6]⟩,⟨.and,[5,6]⟩,⟨.or,[0,1]⟩,⟨.or,[11,2]⟩,⟨.or,[12,7]⟩,⟨.or,[13,8]⟩,⟨.or,[14,9]⟩,⟨.or,[15,10]⟩], 16⟩
  | 5, false => ⟨[⟨.or,[7,6]⟩,⟨.or,[6,4]⟩,⟨.or,[4,3]⟩,⟨.or,[2,1]⟩,⟨.or,[1,0]⟩,⟨.or,[7,10]⟩,⟨.or,[7,11]⟩,⟨.or,[3,11]⟩,⟨.and,[13,12]⟩,⟨.and,[14,9]⟩,⟨.and,[8,15]⟩,⟨.or,[16,17]⟩,⟨.or,[19,18]⟩], 20⟩
  | 5, true => ⟨[⟨.and,[1,4]⟩,⟨.or,[0,2]⟩,⟨.or,[9,3]⟩,⟨.or,[10,6]⟩,⟨.or,[11,7]⟩,⟨.or,[12,8]⟩], 13⟩
  | 6, false => ⟨[⟨.or,[7,5]⟩,⟨.or,[5,4]⟩,⟨.or,[4,3]⟩,⟨.or,[2,0]⟩,⟨.or,[1,0]⟩,⟨.or,[7,10]⟩,⟨.or,[7,11]⟩,⟨.or,[3,11]⟩,⟨.and,[13,12]⟩,⟨.and,[14,9]⟩,⟨.and,[8,15]⟩,⟨.or,[16,17]⟩,⟨.or,[19,18]⟩], 20⟩
  | 6, true => ⟨[⟨.and,[0,4]⟩,⟨.or,[1,2]⟩,⟨.or,[9,3]⟩,⟨.or,[10,5]⟩,⟨.or,[11,7]⟩,⟨.or,[12,8]⟩], 13⟩
  | 7, false => ⟨[⟨.or,[4,3]⟩,⟨.or,[3,2]⟩,⟨.or,[1,0]⟩,⟨.or,[9,1]⟩,⟨.or,[9,0]⟩,⟨.or,[6,12]⟩,⟨.and,[8,10]⟩,⟨.and,[4,2]⟩,⟨.and,[13,5]⟩,⟨.and,[6,11]⟩,⟨.or,[14,15]⟩,⟨.or,[18,16]⟩,⟨.or,[19,17]⟩], 20⟩
  | 7, true => ⟨[⟨.or,[0,1]⟩,⟨.or,[8,2]⟩,⟨.or,[9,3]⟩,⟨.or,[10,4]⟩,⟨.or,[11,5]⟩,⟨.or,[12,6]⟩], 13⟩
  | _, _ => ⟨[],0⟩

def pin (i : Fin 8) (b : Bool) (x : Fin 8 → Bool) (j : Fin 8) : Bool := if j=i then b else x j
def monoWire (g : Gate) : Bool :=
  match g.op with
  | .and | .or => decide (g.inputs.length ≤ 2)
  | _ => false

theorem sizeBank : ∀ i b, (bank i b).gates.length ≤ 13 := by decide +kernel
theorem legalBank : ∀ i b, (bank i b).gates.all monoWire := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case0false : ∀ x : Fin 8 → Bool, (bank 0 false).eval (List.ofFn x) = target (pin 0 false x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case0true : ∀ x : Fin 8 → Bool, (bank 0 true).eval (List.ofFn x) = target (pin 0 true x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case1false : ∀ x : Fin 8 → Bool, (bank 1 false).eval (List.ofFn x) = target (pin 1 false x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case1true : ∀ x : Fin 8 → Bool, (bank 1 true).eval (List.ofFn x) = target (pin 1 true x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case2false : ∀ x : Fin 8 → Bool, (bank 2 false).eval (List.ofFn x) = target (pin 2 false x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case2true : ∀ x : Fin 8 → Bool, (bank 2 true).eval (List.ofFn x) = target (pin 2 true x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case3false : ∀ x : Fin 8 → Bool, (bank 3 false).eval (List.ofFn x) = target (pin 3 false x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case3true : ∀ x : Fin 8 → Bool, (bank 3 true).eval (List.ofFn x) = target (pin 3 true x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case4false : ∀ x : Fin 8 → Bool, (bank 4 false).eval (List.ofFn x) = target (pin 4 false x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case4true : ∀ x : Fin 8 → Bool, (bank 4 true).eval (List.ofFn x) = target (pin 4 true x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case5false : ∀ x : Fin 8 → Bool, (bank 5 false).eval (List.ofFn x) = target (pin 5 false x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case5true : ∀ x : Fin 8 → Bool, (bank 5 true).eval (List.ofFn x) = target (pin 5 true x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case6false : ∀ x : Fin 8 → Bool, (bank 6 false).eval (List.ofFn x) = target (pin 6 false x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case6true : ∀ x : Fin 8 → Bool, (bank 6 true).eval (List.ofFn x) = target (pin 6 true x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case7false : ∀ x : Fin 8 → Bool, (bank 7 false).eval (List.ofFn x) = target (pin 7 false x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma case7true : ∀ x : Fin 8 → Bool, (bank 7 true).eval (List.ofFn x) = target (pin 7 true x) := by decide +kernel

theorem allConstantMinors (i : Fin 8) (b : Bool) : ∃ C : Circuit, C.gates.length ≤ 13 ∧
    (∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
    ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target (pin i b x) := by
  refine ⟨bank i b,sizeBank i b,?_,?_⟩
  · intro g hg
    have hh := List.all_eq_true.mp (legalBank i b) g hg
    cases h : g.op <;> simp [monoWire,h] at hh ⊢ <;> assumption
  · fin_cases i <;> cases b <;> first
    | exact case0false
    | exact case0true
    | exact case1false
    | exact case1true
    | exact case2false
    | exact case2true
    | exact case3false
    | exact case3true
    | exact case4false
    | exact case4true
    | exact case5false
    | exact case5true
    | exact case6false
    | exact case6true
    | exact case7false
    | exact case7true

end PEqualNP.Outside.L_meta_59403
