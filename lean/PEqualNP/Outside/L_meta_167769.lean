import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167769

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (14762180406587280604 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167769

theorem PEqualNP.Outside.L_meta_167769 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762180406587280604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_167769.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167769.witness],
    by decide,
    PEqualNP.Outside.L_meta_167769.witness_eval⟩
