import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168857_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [9, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (15987178194840080464 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168857_aux

theorem PEqualNP.Outside.L_meta_168857 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178194840080464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_168857_aux.witness, PEqualNP.Outside.L_meta_168857_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_168857_aux.witness_eval⟩
