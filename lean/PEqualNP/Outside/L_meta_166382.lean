import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166382

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (3727348516427281338 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166382

theorem PEqualNP.Outside.L_meta_166382 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3727348516427281338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_166382.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166382.witness],
    by decide,
    PEqualNP.Outside.L_meta_166382.witness_eval⟩
