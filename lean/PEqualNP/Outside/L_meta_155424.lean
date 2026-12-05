import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155424_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155424_aux

theorem PEqualNP.Outside.L_meta_155424 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93823560585489 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155424_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155424_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
