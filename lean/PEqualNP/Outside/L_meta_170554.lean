import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170554

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 2]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (67818908003922160 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170554

theorem PEqualNP.Outside.L_meta_170554 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67818908003922160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_170554.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170554.witness],
    by decide,
    PEqualNP.Outside.L_meta_170554.witness_eval⟩
