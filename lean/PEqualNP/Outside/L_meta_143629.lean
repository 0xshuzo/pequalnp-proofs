import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143629_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.not, [8]⟩], 9⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem s0 : C0.size ≤ 4 := by decide

theorem e0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18446518897164156927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_143629_aux

open PEqualNP.Outside.L_meta_143629_aux in
theorem PEqualNP.Outside.L_meta_143629 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518897164156927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) :=
  ⟨C0, m0, s0, e0⟩
