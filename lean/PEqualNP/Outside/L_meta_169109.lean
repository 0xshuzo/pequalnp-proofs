import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169109

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 7]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (17361640450347233535 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169109

theorem PEqualNP.Outside.L_meta_169109 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361640450347233535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_169109.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169109.witness],
    by decide,
    PEqualNP.Outside.L_meta_169109.witness_eval⟩
