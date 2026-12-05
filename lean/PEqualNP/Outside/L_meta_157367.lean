import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157367

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (17908837184602425480 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_157367

theorem PEqualNP.Outside.L_meta_157367 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908837184602425480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_157367.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157367.witness],
    by decide,
    PEqualNP.Outside.L_meta_157367.witness_eval⟩
