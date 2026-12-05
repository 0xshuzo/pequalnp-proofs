import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166614

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18445896337359424716 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166614

theorem PEqualNP.Outside.L_meta_166614 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445896337359424716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_166614.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166614.witness],
    by decide,
    PEqualNP.Outside.L_meta_166614.witness_eval⟩
