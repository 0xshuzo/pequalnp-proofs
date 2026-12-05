import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157848_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (14580620260016127 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_157848_aux

theorem PEqualNP.Outside.L_meta_157848 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14580620260016127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_157848_aux.witness, PEqualNP.Outside.L_meta_157848_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_157848_aux.witness_eval⟩
