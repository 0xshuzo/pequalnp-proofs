import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166000_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [9]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (281471490260991 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166000_aux

theorem PEqualNP.Outside.L_meta_166000 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281471490260991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_166000_aux.witness, PEqualNP.Outside.L_meta_166000_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_166000_aux.witness_eval⟩
