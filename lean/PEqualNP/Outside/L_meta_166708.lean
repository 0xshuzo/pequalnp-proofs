import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166708_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (9946762729317072896 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166708_aux

theorem PEqualNP.Outside.L_meta_166708 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9946762729317072896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_166708_aux.witness, PEqualNP.Outside.L_meta_166708_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_166708_aux.witness_eval⟩
