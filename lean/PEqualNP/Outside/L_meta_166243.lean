import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166243_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_166243_aux

theorem PEqualNP.Outside.L_meta_166243 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062513141677867008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_166243_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166243_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
