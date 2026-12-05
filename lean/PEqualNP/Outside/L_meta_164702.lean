import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164702_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (3684775323110667170 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_164702_aux

theorem PEqualNP.Outside.L_meta_164702 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684775323110667170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_164702_aux.witness, PEqualNP.Outside.L_meta_164702_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_164702_aux.witness_eval⟩
