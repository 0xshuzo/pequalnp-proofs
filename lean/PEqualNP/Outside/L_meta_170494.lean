import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170494

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (18229726647571775436 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170494

theorem PEqualNP.Outside.L_meta_170494 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229726647571775436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_170494.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170494.witness],
    by decide,
    PEqualNP.Outside.L_meta_170494.witness_eval⟩
