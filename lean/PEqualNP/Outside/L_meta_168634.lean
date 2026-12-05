import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168634

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 8]⟩], 11⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (14771666730920935584 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168634

theorem PEqualNP.Outside.L_meta_168634 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771666730920935584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_168634.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168634.witness],
    by decide,
    PEqualNP.Outside.L_meta_168634.witness_eval⟩
