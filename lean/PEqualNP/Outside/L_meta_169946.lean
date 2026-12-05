import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169946

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [4, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (3689573991236828412 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169946

theorem PEqualNP.Outside.L_meta_169946 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573991236828412 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_169946.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169946.witness],
    by decide,
    PEqualNP.Outside.L_meta_169946.witness_eval⟩
