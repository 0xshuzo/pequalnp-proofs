import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152505

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (26740531067293535 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_152505

theorem PEqualNP.Outside.L_meta_152505 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (26740531067293535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_152505.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_152505.witness],
    by decide,
    PEqualNP.Outside.L_meta_152505.witness_eval⟩
