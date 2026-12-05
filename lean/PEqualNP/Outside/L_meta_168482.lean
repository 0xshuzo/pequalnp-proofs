import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168482

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (18441958926006024942 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168482

theorem PEqualNP.Outside.L_meta_168482 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926006024942 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_168482.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168482.witness],
    by decide,
    PEqualNP.Outside.L_meta_168482.witness_eval⟩
