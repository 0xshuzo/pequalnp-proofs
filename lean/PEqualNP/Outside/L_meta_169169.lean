import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_169169

def cL_meta_169169 : Circuit :=
  { gates := [{ op := GateOp.not, inputs := [1] }, { op := GateOp.or, inputs := [0, 4] }, { op := GateOp.and, inputs := [2, 7] }, { op := GateOp.or, inputs := [8, 6] }, { op := GateOp.or, inputs := [9, 5] }],
    output := 10 }

theorem cL_meta_169169_fan : FanInTwo cL_meta_169169 := by
  intro g hg
  simp only [cL_meta_169169, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem cL_meta_169169_rep : ∀ x : Fin 6 → Bool,
    cL_meta_169169.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18446744073507419059 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_169169

theorem PEqualNP.Outside.L_meta_169169 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073507419059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_169169.cL_meta_169169, PEqualNP.Outside.L_meta_169169.cL_meta_169169_fan, ?_,
    PEqualNP.Outside.L_meta_169169.cL_meta_169169_rep⟩
  decide
