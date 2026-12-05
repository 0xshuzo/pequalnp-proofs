import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169958

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [5, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (3689292524041470207 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_169958

theorem PEqualNP.Outside.L_meta_169958 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689292524041470207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_169958.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_169958.witness],
    by decide,
    PEqualNP.Outside.L_meta_169958.witness_eval⟩
