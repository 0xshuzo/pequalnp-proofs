import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170246_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (1229782865802179328 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170246_aux

theorem PEqualNP.Outside.L_meta_170246 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782865802179328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_170246_aux.witness, PEqualNP.Outside.L_meta_170246_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_170246_aux.witness_eval⟩
