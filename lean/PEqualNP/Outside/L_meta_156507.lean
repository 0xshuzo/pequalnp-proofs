import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156507

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 10]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18379470523753041936 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_156507

theorem PEqualNP.Outside.L_meta_156507 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379470523753041936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_156507.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156507.witness],
    by decide,
    PEqualNP.Outside.L_meta_156507.witness_eval⟩
