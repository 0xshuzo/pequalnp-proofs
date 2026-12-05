import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169648

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (17216960843404472046 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169648

theorem PEqualNP.Outside.L_meta_169648 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960843404472046 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_169648.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169648.witness],
    by decide,
    PEqualNP.Outside.L_meta_169648.witness_eval⟩
