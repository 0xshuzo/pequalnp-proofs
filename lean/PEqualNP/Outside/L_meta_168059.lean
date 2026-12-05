import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168059_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (17207315780804053128 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168059_aux

theorem PEqualNP.Outside.L_meta_168059 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207315780804053128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_168059_aux.witness, PEqualNP.Outside.L_meta_168059_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_168059_aux.witness_eval⟩
