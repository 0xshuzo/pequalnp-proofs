import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168958_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_168958_aux

theorem PEqualNP.Outside.L_meta_168958 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4973512442765473591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_168958_aux.witness,
   by simp [PEqualNP.Outside.L_meta_168958_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
