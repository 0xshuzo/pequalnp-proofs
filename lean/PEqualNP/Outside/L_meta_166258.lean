import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166258

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 5]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (18446744069414585356 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166258

theorem PEqualNP.Outside.L_meta_166258 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414585356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_166258.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166258.witness],
    by decide,
    PEqualNP.Outside.L_meta_166258.witness_eval⟩
