import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170466

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [5, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem witness_eval :
    ∀ x : Fin 6 → Bool,
      witness.eval (List.ofFn x) =
        (18378925161589639690 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170466

theorem PEqualNP.Outside.L_meta_170466 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378925161589639690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_170466.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_170466.witness],
    by decide,
    PEqualNP.Outside.L_meta_170466.witness_eval⟩
