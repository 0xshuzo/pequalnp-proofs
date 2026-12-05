import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156314

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (1103789883136 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156314

theorem PEqualNP.Outside.L_meta_156314 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1103789883136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_156314.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156314.witness],
    by decide,
    PEqualNP.Outside.L_meta_156314.witness_eval⟩
