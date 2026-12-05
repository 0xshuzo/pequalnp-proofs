import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170870_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [1, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_170870_aux

theorem PEqualNP.Outside.L_meta_170870 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131858542890967005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170870_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170870_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
