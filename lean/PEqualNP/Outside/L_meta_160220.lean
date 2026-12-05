import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160220_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def theCircuit : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [9, 1]⟩,
    ⟨GateOp.not, [10]⟩], 11⟩

theorem fanInTwo : FanInTwo theCircuit := by
  intro g hg
  simp only [theCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [GateOp.and, GateOp.or, GateOp.not]

theorem sizeLe : theCircuit.size ≤ 6 := by
  simp [theCircuit, Circuit.size]

theorem evalEq : ∀ x : Fin 6 → Bool,
    theCircuit.eval (List.ofFn x) = (3689348818177884091 : ℕ).testBit (tableIndex x) := by
  decide

end PEqualNP.Outside.L_meta_160220_aux

theorem PEqualNP.Outside.L_meta_160220 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348818177884091 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_160220_aux.theCircuit,
    PEqualNP.Outside.L_meta_160220_aux.fanInTwo,
    PEqualNP.Outside.L_meta_160220_aux.sizeLe,
    PEqualNP.Outside.L_meta_160220_aux.evalEq⟩
