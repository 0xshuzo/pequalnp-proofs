import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_158493

def cL_meta_158493 : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [0, 5] }, { op := GateOp.or, inputs := [5, 1] }, { op := GateOp.or, inputs := [6, 3] }, { op := GateOp.not, inputs := [7] }, { op := GateOp.and, inputs := [9, 8] }, { op := GateOp.or, inputs := [10, 6] }],
    output := 11 }

theorem cL_meta_158493_fan : FanInTwo cL_meta_158493 := by
  intro g hg
  simp only [cL_meta_158493, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cL_meta_158493_rep : ∀ x : Fin 6 → Bool,
    cL_meta_158493.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (12297829380465373952 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_158493

theorem PEqualNP.Outside.L_meta_158493 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829380465373952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_158493.cL_meta_158493, PEqualNP.Outside.L_meta_158493.cL_meta_158493_fan, ?_,
    PEqualNP.Outside.L_meta_158493.cL_meta_158493_rep⟩
  decide
