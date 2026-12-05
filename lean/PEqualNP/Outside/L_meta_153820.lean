import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153820

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (14757958217514339583 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153820

theorem PEqualNP.Outside.L_meta_153820 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757958217514339583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_153820.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_153820.witness],
    by decide,
    PEqualNP.Outside.L_meta_153820.witness_eval⟩
