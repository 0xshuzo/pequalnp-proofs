import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155680

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (14974415777481871104 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155680

theorem PEqualNP.Outside.L_meta_155680 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415777481871104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_155680.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155680.witness],
    by decide,
    PEqualNP.Outside.L_meta_155680.witness_eval⟩
