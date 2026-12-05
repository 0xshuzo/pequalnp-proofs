import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152579_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [9]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (4222189076153615 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_152579_aux

theorem PEqualNP.Outside.L_meta_152579 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222189076153615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_152579_aux.witness, PEqualNP.Outside.L_meta_152579_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_152579_aux.witness_eval⟩
