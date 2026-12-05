import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146736_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.not, [3]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.not, [10]⟩], 11⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem s0 : C0.size ≤ 6 := by decide

theorem e0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (16505559322371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_146736_aux

open PEqualNP.Outside.L_meta_146736_aux in
theorem PEqualNP.Outside.L_meta_146736 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16505559322371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨C0, m0, s0, e0⟩
