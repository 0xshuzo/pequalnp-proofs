import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170135_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [2, 12]⟩], 13⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (17437937756943679487 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170135_aux

theorem PEqualNP.Outside.L_meta_170135 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17437937756943679487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_170135_aux.witness, PEqualNP.Outside.L_meta_170135_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_170135_aux.witness_eval⟩
