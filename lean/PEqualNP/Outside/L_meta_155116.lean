import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_155116

def c155116 : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 3] }, { op := GateOp.not, inputs := [6] },
      { op := GateOp.and, inputs := [7, 1] }, { op := GateOp.not, inputs := [4] },
      { op := GateOp.and, inputs := [8, 7] }, { op := GateOp.or, inputs := [10, 9] }],
    output := 11 }

theorem c155116_fan : FanInTwo c155116 := by
  intro g hg
  simp only [c155116, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem c155116_rep : ∀ x : Fin 6 → Bool,
    c155116.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (19421769102589951 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_155116

theorem PEqualNP.Outside.L_meta_155116 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19421769102589951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_155116.c155116, PEqualNP.Outside.L_meta_155116.c155116_fan, ?_,
    PEqualNP.Outside.L_meta_155116.c155116_rep⟩
  decide
