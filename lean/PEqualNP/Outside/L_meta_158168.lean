import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158168

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (18392981532802350848 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_158168

theorem PEqualNP.Outside.L_meta_158168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392981532802350848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_158168.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_158168.witness],
    by decide,
    PEqualNP.Outside.L_meta_158168.witness_eval⟩
