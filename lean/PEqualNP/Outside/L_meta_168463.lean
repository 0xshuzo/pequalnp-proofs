import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_168463

def cL_meta_168463 : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [2, 4] }, { op := GateOp.not, inputs := [6] }, { op := GateOp.not, inputs := [5] }, { op := GateOp.and, inputs := [7, 3] }, { op := GateOp.or, inputs := [8, 9] }, { op := GateOp.and, inputs := [10, 0] }],
    output := 11 }

theorem cL_meta_168463_fan : FanInTwo cL_meta_168463 := by
  intro g hg
  simp only [cL_meta_168463, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cL_meta_168463_rep : ∀ x : Fin 6 → Bool,
    cL_meta_168463.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (10997979589290 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_168463

theorem PEqualNP.Outside.L_meta_168463 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10997979589290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_168463.cL_meta_168463, PEqualNP.Outside.L_meta_168463.cL_meta_168463_fan, ?_,
    PEqualNP.Outside.L_meta_168463.cL_meta_168463_rep⟩
  decide
