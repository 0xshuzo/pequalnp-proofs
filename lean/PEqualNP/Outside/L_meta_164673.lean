import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164673_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164673_aux

theorem PEqualNP.Outside.L_meta_164673 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216193672885048064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164673_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164673_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
