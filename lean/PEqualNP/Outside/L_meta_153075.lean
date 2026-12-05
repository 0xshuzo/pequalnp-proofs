import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153075_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_153075_aux

theorem PEqualNP.Outside.L_meta_153075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818334185291775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_153075_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153075_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
