import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155270_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155270_aux

theorem PEqualNP.Outside.L_meta_155270 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070930455130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155270_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155270_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
