import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166522

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (12153148898818951304 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166522

theorem PEqualNP.Outside.L_meta_166522 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153148898818951304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_166522.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166522.witness],
    by decide,
    PEqualNP.Outside.L_meta_166522.witness_eval⟩
