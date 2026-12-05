import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_166064

def cL_meta_166064 : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [2, 1] }, { op := GateOp.or, inputs := [4, 2] }, { op := GateOp.and, inputs := [6, 4] }, { op := GateOp.or, inputs := [4, 3] }, { op := GateOp.not, inputs := [8] }, { op := GateOp.or, inputs := [9, 7] }, { op := GateOp.and, inputs := [11, 10] }],
    output := 12 }

theorem cL_meta_166064_fan : FanInTwo cL_meta_166064 := by
  intro g hg
  simp only [cL_meta_166064, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cL_meta_166064_rep : ∀ x : Fin 6 → Bool,
    cL_meta_166064.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (217298613351743472 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_166064

theorem PEqualNP.Outside.L_meta_166064 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217298613351743472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_166064.cL_meta_166064, PEqualNP.Outside.L_meta_166064.cL_meta_166064_fan, ?_,
    PEqualNP.Outside.L_meta_166064.cL_meta_166064_rep⟩
  decide
