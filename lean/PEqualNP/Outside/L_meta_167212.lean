import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167212

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 11]⟩], 13⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (18374966858275207953 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167212

theorem PEqualNP.Outside.L_meta_167212 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966858275207953 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_167212.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_167212.witness],
    by decide,
    PEqualNP.Outside.L_meta_167212.witness_eval⟩
