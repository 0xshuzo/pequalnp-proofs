import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157436

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [12, 0]⟩], 13⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (12297848147471477418 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_157436

theorem PEqualNP.Outside.L_meta_157436 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297848147471477418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_157436.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157436.witness],
    by decide,
    PEqualNP.Outside.L_meta_157436.witness_eval⟩
