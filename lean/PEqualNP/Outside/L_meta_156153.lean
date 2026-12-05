import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156153

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 2]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (17339123482996306080 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156153

theorem PEqualNP.Outside.L_meta_156153 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17339123482996306080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_156153.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156153.witness],
    by decide,
    PEqualNP.Outside.L_meta_156153.witness_eval⟩
