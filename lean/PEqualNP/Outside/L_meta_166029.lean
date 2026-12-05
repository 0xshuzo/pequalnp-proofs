import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166029_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [6, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18446462602960371712 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166029_aux

theorem PEqualNP.Outside.L_meta_166029 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602960371712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_166029_aux.witness, PEqualNP.Outside.L_meta_166029_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_166029_aux.witness_eval⟩
