import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155275_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [3, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155275_aux

theorem PEqualNP.Outside.L_meta_155275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958195945471812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155275_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155275_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
