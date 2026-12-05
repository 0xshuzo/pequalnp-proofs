import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170840_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_170840_aux

theorem PEqualNP.Outside.L_meta_170840 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5911065061692735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_170840_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170840_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
