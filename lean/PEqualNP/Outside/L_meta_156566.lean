import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156566

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 1]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (16927619208114664435 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156566

theorem PEqualNP.Outside.L_meta_156566 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927619208114664435 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_156566.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156566.witness],
    by decide,
    PEqualNP.Outside.L_meta_156566.witness_eval⟩
