import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168933

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (65399 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168933

theorem PEqualNP.Outside.L_meta_168933 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (65399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_168933.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168933.witness],
    by decide,
    PEqualNP.Outside.L_meta_168933.witness_eval⟩
