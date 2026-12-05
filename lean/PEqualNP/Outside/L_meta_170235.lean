import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170235_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_170235_aux

theorem PEqualNP.Outside.L_meta_170235 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678130470133782015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_170235_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170235_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
