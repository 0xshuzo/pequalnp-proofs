import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166886_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [2, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166886_aux

theorem PEqualNP.Outside.L_meta_166886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152974282507218944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166886_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166886_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
