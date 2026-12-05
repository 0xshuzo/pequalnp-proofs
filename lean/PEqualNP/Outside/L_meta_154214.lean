import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154214_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [9, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_154214_aux

theorem PEqualNP.Outside.L_meta_154214 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574521477642384885 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_154214_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154214_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
