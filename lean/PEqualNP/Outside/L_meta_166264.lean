import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166264_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166264_aux

theorem PEqualNP.Outside.L_meta_166264 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085048707077307130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166264_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166264_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
