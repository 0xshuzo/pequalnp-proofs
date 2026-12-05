import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141960

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [8, 7]⟩], 9⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (14738241439989809280 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_141960

theorem PEqualNP.Outside.L_meta_141960 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738241439989809280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_141960.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_141960.witness], by decide, PEqualNP.Outside.L_meta_141960.witness_eval⟩
