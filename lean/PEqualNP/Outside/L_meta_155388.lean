import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155388

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (12294826987016421375 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155388

theorem PEqualNP.Outside.L_meta_155388 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12294826987016421375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_155388.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155388.witness],
    by decide,
    PEqualNP.Outside.L_meta_155388.witness_eval⟩
