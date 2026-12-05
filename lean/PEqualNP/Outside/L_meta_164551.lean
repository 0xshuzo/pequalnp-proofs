import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164551_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164551_aux

theorem PEqualNP.Outside.L_meta_164551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (118427407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164551_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164551_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
