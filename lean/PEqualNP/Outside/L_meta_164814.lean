import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164814_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.and, [3, 1]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [8, 10]⟩], 11⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem s0 : C0.size ≤ 6 := by decide

theorem e0 : ∀ x : Fin 6 → Bool,
    C0.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (6124895495220363264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  decide +kernel

end PEqualNP.Outside.L_meta_164814_aux

open PEqualNP.Outside.L_meta_164814_aux in
theorem PEqualNP.Outside.L_meta_164814 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124895495220363264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨C0, m0, s0, e0⟩
