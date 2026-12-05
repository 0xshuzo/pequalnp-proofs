import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155632

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 2]⟩], 13⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (1157442766481936384 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155632

theorem PEqualNP.Outside.L_meta_155632 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442766481936384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_155632.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155632.witness],
    by decide,
    PEqualNP.Outside.L_meta_155632.witness_eval⟩
