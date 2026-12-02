import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.Nearest
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev V := Fin 10
abbrev I := Fin 14
def f (x : V→Bool) := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9)
def more : Array (V × V) := #[(0,2),(0,6),(1,4),(1,5),(2,6),(2,8),(2,9),(3,5),(3,6),(4,5),(4,7),(4,8),(5,9),(6,7)]
def nets : Array Circuit := #[
⟨[⟨.or,[4,6]⟩,⟨.or,[10,7]⟩,⟨.and,[11,9]⟩,⟨.or,[3,5]⟩,⟨.or,[13,6]⟩,⟨.and,[14,8]⟩,⟨.or,[2,6]⟩,⟨.and,[1,16]⟩,⟨.or,[2,5]⟩,⟨.or,[0,7]⟩,⟨.and,[18,19]⟩,⟨.or,[0,3]⟩,⟨.or,[2,4]⟩,⟨.and,[21,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,17]⟩,⟨.or,[25,20]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[2,5]⟩,⟨.or,[10,9]⟩,⟨.and,[7,11]⟩,⟨.or,[2,4]⟩,⟨.or,[13,8]⟩,⟨.and,[3,14]⟩,⟨.or,[2,6]⟩,⟨.and,[1,16]⟩,⟨.or,[5,6]⟩,⟨.or,[0,8]⟩,⟨.and,[18,19]⟩,⟨.or,[4,6]⟩,⟨.or,[0,9]⟩,⟨.and,[21,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,17]⟩,⟨.or,[25,20]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[3,5]⟩,⟨.or,[10,6]⟩,⟨.and,[11,8]⟩,⟨.or,[2,5]⟩,⟨.or,[13,9]⟩,⟨.and,[7,14]⟩,⟨.or,[4,6]⟩,⟨.or,[1,9]⟩,⟨.and,[16,17]⟩,⟨.or,[1,3]⟩,⟨.or,[2,4]⟩,⟨.and,[19,20]⟩,⟨.or,[4,5]⟩,⟨.and,[0,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,21]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[4,6]⟩,⟨.or,[10,7]⟩,⟨.and,[11,9]⟩,⟨.or,[2,4]⟩,⟨.or,[13,8]⟩,⟨.and,[3,14]⟩,⟨.or,[5,6]⟩,⟨.or,[1,8]⟩,⟨.and,[16,17]⟩,⟨.or,[2,5]⟩,⟨.or,[1,7]⟩,⟨.and,[19,20]⟩,⟨.or,[4,5]⟩,⟨.and,[0,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,21]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[6,7]⟩,⟨.or,[2,9]⟩,⟨.and,[10,11]⟩,⟨.or,[3,6]⟩,⟨.or,[2,8]⟩,⟨.and,[13,14]⟩,⟨.or,[2,6]⟩,⟨.and,[1,16]⟩,⟨.or,[0,7]⟩,⟨.or,[18,8]⟩,⟨.and,[5,19]⟩,⟨.or,[0,3]⟩,⟨.or,[21,9]⟩,⟨.and,[4,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,17]⟩,⟨.or,[25,20]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[4,6]⟩,⟨.or,[10,7]⟩,⟨.and,[11,9]⟩,⟨.or,[2,5]⟩,⟨.or,[7,8]⟩,⟨.and,[13,14]⟩,⟨.or,[2,4]⟩,⟨.or,[16,8]⟩,⟨.and,[3,17]⟩,⟨.or,[2,6]⟩,⟨.or,[1,8]⟩,⟨.and,[19,20]⟩,⟨.or,[4,5]⟩,⟨.and,[0,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,21]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[3,5]⟩,⟨.or,[10,6]⟩,⟨.and,[11,8]⟩,⟨.or,[2,5]⟩,⟨.or,[13,9]⟩,⟨.and,[7,14]⟩,⟨.or,[2,4]⟩,⟨.or,[3,9]⟩,⟨.and,[16,17]⟩,⟨.or,[2,6]⟩,⟨.or,[1,9]⟩,⟨.and,[19,20]⟩,⟨.or,[4,5]⟩,⟨.and,[0,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,21]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[4,6]⟩,⟨.or,[10,7]⟩,⟨.and,[11,9]⟩,⟨.or,[3,5]⟩,⟨.or,[13,6]⟩,⟨.and,[14,8]⟩,⟨.or,[2,5]⟩,⟨.or,[3,7]⟩,⟨.and,[16,17]⟩,⟨.or,[2,6]⟩,⟨.and,[1,19]⟩,⟨.or,[0,3]⟩,⟨.or,[4,5]⟩,⟨.and,[21,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,20]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[3,5]⟩,⟨.or,[10,6]⟩,⟨.and,[11,8]⟩,⟨.or,[4,6]⟩,⟨.or,[3,9]⟩,⟨.and,[13,14]⟩,⟨.or,[2,5]⟩,⟨.or,[16,9]⟩,⟨.and,[7,17]⟩,⟨.or,[1,3]⟩,⟨.or,[2,6]⟩,⟨.and,[19,20]⟩,⟨.or,[4,5]⟩,⟨.and,[0,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,21]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[4,7]⟩,⟨.or,[5,9]⟩,⟨.and,[10,11]⟩,⟨.or,[3,5]⟩,⟨.or,[4,8]⟩,⟨.and,[13,14]⟩,⟨.or,[1,8]⟩,⟨.or,[16,9]⟩,⟨.and,[6,17]⟩,⟨.or,[1,3]⟩,⟨.or,[19,7]⟩,⟨.and,[2,20]⟩,⟨.or,[4,5]⟩,⟨.and,[0,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,21]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[4,6]⟩,⟨.or,[10,7]⟩,⟨.and,[11,9]⟩,⟨.or,[3,5]⟩,⟨.or,[13,6]⟩,⟨.and,[14,8]⟩,⟨.or,[2,4]⟩,⟨.or,[3,7]⟩,⟨.and,[16,17]⟩,⟨.or,[2,6]⟩,⟨.and,[1,19]⟩,⟨.or,[4,5]⟩,⟨.or,[0,7]⟩,⟨.and,[21,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,20]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[4,6]⟩,⟨.or,[8,9]⟩,⟨.and,[10,11]⟩,⟨.or,[2,5]⟩,⟨.or,[13,9]⟩,⟨.and,[7,14]⟩,⟨.or,[2,4]⟩,⟨.or,[16,8]⟩,⟨.and,[3,17]⟩,⟨.or,[2,6]⟩,⟨.and,[1,19]⟩,⟨.or,[4,5]⟩,⟨.or,[0,8]⟩,⟨.and,[21,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,20]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[5,6]⟩,⟨.or,[8,9]⟩,⟨.and,[10,11]⟩,⟨.or,[2,5]⟩,⟨.or,[13,9]⟩,⟨.and,[7,14]⟩,⟨.or,[2,4]⟩,⟨.or,[16,8]⟩,⟨.and,[3,17]⟩,⟨.or,[2,6]⟩,⟨.and,[1,19]⟩,⟨.or,[4,5]⟩,⟨.or,[0,9]⟩,⟨.and,[21,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,20]⟩,⟨.or,[26,23]⟩],27⟩,
⟨[⟨.or,[5,6]⟩,⟨.or,[7,8]⟩,⟨.and,[10,11]⟩,⟨.or,[4,6]⟩,⟨.or,[13,7]⟩,⟨.and,[14,9]⟩,⟨.or,[2,4]⟩,⟨.or,[16,8]⟩,⟨.and,[3,17]⟩,⟨.or,[2,6]⟩,⟨.or,[1,7]⟩,⟨.and,[19,20]⟩,⟨.or,[4,5]⟩,⟨.and,[0,22]⟩,⟨.or,[12,15]⟩,⟨.or,[24,18]⟩,⟨.or,[25,21]⟩,⟨.or,[26,23]⟩],27⟩]

def C (i : I) := (nets[i.val]?).getD ⟨[],0⟩
def augmented (i : I) (x : V→Bool) := let p := more[i.val]!; f x || (x p.1 && x p.2)
theorem row0 : ∀ x : V→Bool,(C 0).eval (List.ofFn x)=augmented 0 x := by decide +kernel
theorem row1 : ∀ x : V→Bool,(C 1).eval (List.ofFn x)=augmented 1 x := by decide +kernel
theorem row2 : ∀ x : V→Bool,(C 2).eval (List.ofFn x)=augmented 2 x := by decide +kernel
theorem row3 : ∀ x : V→Bool,(C 3).eval (List.ofFn x)=augmented 3 x := by decide +kernel
theorem row4 : ∀ x : V→Bool,(C 4).eval (List.ofFn x)=augmented 4 x := by decide +kernel
theorem row5 : ∀ x : V→Bool,(C 5).eval (List.ofFn x)=augmented 5 x := by decide +kernel
theorem row6 : ∀ x : V→Bool,(C 6).eval (List.ofFn x)=augmented 6 x := by decide +kernel
theorem row7 : ∀ x : V→Bool,(C 7).eval (List.ofFn x)=augmented 7 x := by decide +kernel
theorem row8 : ∀ x : V→Bool,(C 8).eval (List.ofFn x)=augmented 8 x := by decide +kernel
theorem row9 : ∀ x : V→Bool,(C 9).eval (List.ofFn x)=augmented 9 x := by decide +kernel
theorem row10 : ∀ x : V→Bool,(C 10).eval (List.ofFn x)=augmented 10 x := by decide +kernel
theorem row11 : ∀ x : V→Bool,(C 11).eval (List.ofFn x)=augmented 11 x := by decide +kernel
theorem row12 : ∀ x : V→Bool,(C 12).eval (List.ofFn x)=augmented 12 x := by decide +kernel
theorem row13 : ∀ x : V→Bool,(C 13).eval (List.ofFn x)=augmented 13 x := by decide +kernel
theorem boards (i : I) : ∀ x : V→Bool,(C i).eval (List.ofFn x)=augmented i x := by
  fin_cases i <;> first
  | exact row0
  | exact row1
  | exact row2
  | exact row3
  | exact row4
  | exact row5
  | exact row6
  | exact row7
  | exact row8
  | exact row9
  | exact row10
  | exact row11
  | exact row12
  | exact row13
theorem card : ∀ i : I,(C i).size=18 := by decide +kernel
def binary : GateOp → Bool
  | .and | .or => true
  | _ => false
def allowed (g : Gate) := binary g.op && decide (g.inputs.length≤2)
theorem allowedAll : ∀ i : I,(C i).gates.all allowed =true := by decide +kernel
theorem upper (i : I) : HasCircuitSize 10 (augmented i) 18 := by
  refine ⟨C i,?_,(card i).le,boards i⟩
  intro g hg
  have ok := List.all_eq_true.mp (allowedAll i) g hg
  have hh := Bool.and_eq_true_iff.mp ok
  have typ := hh.1
  refine ⟨?_,of_decide_eq_true hh.2⟩
  cases h : g.op <;> simp [h,binary] at typ ⊢
def bad (i : I) : Finset (Fin 1024) := Finset.univ.filter fun r =>
  let x := fun v : V => r.val.testBit v.val
  f x != augmented i x
theorem five : ∀ i : I,(bad i).card=5 := by decide +kernel
end PEqualNP.Outside.L_meta_9755.Nearest
