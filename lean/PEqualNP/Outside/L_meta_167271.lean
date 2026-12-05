import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167271

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (1085367506069814010 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167271

theorem PEqualNP.Outside.L_meta_167271 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085367506069814010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_167271.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167271.witness],
    by decide,
    PEqualNP.Outside.L_meta_167271.witness_eval⟩
