import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168770

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (85263637 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168770

theorem PEqualNP.Outside.L_meta_168770 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (85263637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_168770.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_168770.witness],
    by decide,
    PEqualNP.Outside.L_meta_168770.witness_eval⟩
