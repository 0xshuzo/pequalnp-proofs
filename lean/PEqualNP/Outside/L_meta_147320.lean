import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147320_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [3, 0]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [11, 10]⟩], 12⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem s0 : C0.size ≤ 7 := by decide

theorem e0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17578661999786849267 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_147320_aux

open PEqualNP.Outside.L_meta_147320_aux in
theorem PEqualNP.Outside.L_meta_147320 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661999786849267 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨C0, m0, s0, e0⟩
