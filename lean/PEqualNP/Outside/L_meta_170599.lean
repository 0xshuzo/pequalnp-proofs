import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170599

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (1239615793142169599 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170599

theorem PEqualNP.Outside.L_meta_170599 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1239615793142169599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_170599.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170599.witness],
    by decide,
    PEqualNP.Outside.L_meta_170599.witness_eval⟩
