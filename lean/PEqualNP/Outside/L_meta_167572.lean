import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167572

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [12, 8]⟩], 13⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (3746713418431463424 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167572

theorem PEqualNP.Outside.L_meta_167572 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746713418431463424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_167572.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167572.witness],
    by decide,
    PEqualNP.Outside.L_meta_167572.witness_eval⟩
