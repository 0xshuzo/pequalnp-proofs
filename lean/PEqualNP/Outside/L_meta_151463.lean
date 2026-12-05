import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151463_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18374966855136707328 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_151463_aux

theorem PEqualNP.Outside.L_meta_151463 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966855136707328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_151463_aux.witness, PEqualNP.Outside.L_meta_151463_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_151463_aux.witness_eval⟩
