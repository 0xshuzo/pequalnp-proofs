import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170264_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170264_aux

theorem PEqualNP.Outside.L_meta_170264 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (704643072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170264_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170264_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
