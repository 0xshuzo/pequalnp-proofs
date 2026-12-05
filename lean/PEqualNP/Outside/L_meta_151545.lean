import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151545_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.not, [10]⟩], 13⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (3727629999126085631 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_151545_aux

theorem PEqualNP.Outside.L_meta_151545 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3727629999126085631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_151545_aux.witness, PEqualNP.Outside.L_meta_151545_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_151545_aux.witness_eval⟩
