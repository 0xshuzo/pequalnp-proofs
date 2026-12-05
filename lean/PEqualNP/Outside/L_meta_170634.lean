import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170634

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩], 10⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (3903 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170634

theorem PEqualNP.Outside.L_meta_170634 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_170634.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170634.witness],
    by decide,
    PEqualNP.Outside.L_meta_170634.witness_eval⟩
