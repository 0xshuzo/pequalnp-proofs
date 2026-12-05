import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_153153

def c153153 : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [1, 2] }, { op := GateOp.and, inputs := [0, 1] },
      { op := GateOp.and, inputs := [6, 0] }, { op := GateOp.and, inputs := [7, 3] },
      { op := GateOp.not, inputs := [5] }, { op := GateOp.not, inputs := [8] },
      { op := GateOp.or, inputs := [10, 11] }, { op := GateOp.and, inputs := [9, 12] }],
    output := 13 }

theorem c153153_fan : FanInTwo c153153 := by
  intro g hg
  simp only [c153153, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem c153153_rep : ∀ x : Fin 6 → Bool,
    c153153.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (576469550678181888 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_153153

theorem PEqualNP.Outside.L_meta_153153 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (576469550678181888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_153153.c153153, PEqualNP.Outside.L_meta_153153.c153153_fan, ?_,
    PEqualNP.Outside.L_meta_153153.c153153_rep⟩
  decide
