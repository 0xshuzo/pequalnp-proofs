import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153352_aux

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[ ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 0]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 6]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 3]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 2]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩,
     ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 6]⟩ ], 12⟩

lemma fan : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma sz : wit.size ≤ 7 := by decide

lemma vecEq (x : Fin 6 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 100000 in
lemma evAll : ∀ (v0 v1 v2 v3 v4 v5 : Bool),
    wit.eval (List.ofFn ![v0, v1, v2, v3, v4, v5]) =
      (17926799081435875528 : ℕ).testBit
        (PEqualNP.MetaComplexity.tableIndex ![v0, v1, v2, v3, v4, v5]) := by
  decide +kernel

theorem main : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17926799081435875528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨wit, fan, sz, fun x => ?_⟩
  rw [vecEq x]
  exact evAll (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside.L_meta_153352_aux

theorem PEqualNP.Outside.L_meta_153352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17926799081435875528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  PEqualNP.Outside.L_meta_153352_aux.main
