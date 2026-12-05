import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151841

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18157327087361902792 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_151841

theorem PEqualNP.Outside.L_meta_151841 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157327087361902792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_151841.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_151841.witness],
    by decide,
    PEqualNP.Outside.L_meta_151841.witness_eval⟩
