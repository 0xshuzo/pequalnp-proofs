import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152191_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152191_aux

theorem PEqualNP.Outside.L_meta_152191 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766965262149143722 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_152191_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152191_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
