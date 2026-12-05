import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155706

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (71776123356119295 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155706

theorem PEqualNP.Outside.L_meta_155706 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776123356119295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_155706.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155706.witness],
    by decide,
    PEqualNP.Outside.L_meta_155706.witness_eval⟩
