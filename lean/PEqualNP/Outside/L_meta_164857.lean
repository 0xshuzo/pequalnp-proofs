import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164857

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 8]⟩], 13⟩

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (17169109659265811524 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_164857

theorem PEqualNP.Outside.L_meta_164857 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17169109659265811524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_164857.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164857.witness],
    by decide,
    PEqualNP.Outside.L_meta_164857.witness_eval⟩
