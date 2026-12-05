import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150479_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 4]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [7, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18446744073524999423 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_150479_aux

theorem PEqualNP.Outside.L_meta_150479 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073524999423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_150479_aux.witness, PEqualNP.Outside.L_meta_150479_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_150479_aux.witness_eval⟩
