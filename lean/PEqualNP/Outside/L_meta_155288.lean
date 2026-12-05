import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155288_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155288_aux

theorem PEqualNP.Outside.L_meta_155288 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948877957206179840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155288_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155288_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
