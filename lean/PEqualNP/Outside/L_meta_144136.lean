import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144136_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.or, [8, 0]⟩], 9⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem s0 : C0.size ≤ 4 := by decide

theorem e0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (12297923206033615530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_144136_aux

open PEqualNP.Outside.L_meta_144136_aux in
theorem PEqualNP.Outside.L_meta_144136 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297923206033615530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) :=
  ⟨C0, m0, s0, e0⟩
