import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155539_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [5, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18446744069414592544 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155539_aux

theorem PEqualNP.Outside.L_meta_155539 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414592544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_155539_aux.witness, PEqualNP.Outside.L_meta_155539_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_155539_aux.witness_eval⟩
