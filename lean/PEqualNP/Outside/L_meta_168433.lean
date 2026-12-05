import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168433

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 2]⟩], 13⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (17361922960411062527 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168433

theorem PEqualNP.Outside.L_meta_168433 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361922960411062527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_168433.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168433.witness],
    by decide,
    PEqualNP.Outside.L_meta_168433.witness_eval⟩
