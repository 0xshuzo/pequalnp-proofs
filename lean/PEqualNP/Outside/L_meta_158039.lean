import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_158039

def c158039 : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [0, 1] }, { op := GateOp.not, inputs := [6] },
      { op := GateOp.and, inputs := [7, 5] }, { op := GateOp.not, inputs := [3] },
      { op := GateOp.or, inputs := [9, 8] }],
    output := 10 }

theorem c158039_fan : FanInTwo c158039 := by
  intro g hg
  simp only [c158039, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

theorem c158039_rep : ∀ x : Fin 6 → Bool,
    c158039.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (8646761746691719423 : ℕ).testBit (tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_158039

theorem PEqualNP.Outside.L_meta_158039 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646761746691719423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_158039.c158039, PEqualNP.Outside.L_meta_158039.c158039_fan, ?_,
    PEqualNP.Outside.L_meta_158039.c158039_rep⟩
  decide
