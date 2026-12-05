import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168906

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (11574448623722705715 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168906

theorem PEqualNP.Outside.L_meta_168906 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574448623722705715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_168906.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168906.witness],
    by decide,
    PEqualNP.Outside.L_meta_168906.witness_eval⟩
