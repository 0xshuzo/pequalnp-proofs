import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170718

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (18446731983376613120 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170718

theorem PEqualNP.Outside.L_meta_170718 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446731983376613120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_170718.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170718.witness],
    by decide,
    PEqualNP.Outside.L_meta_170718.witness_eval⟩
