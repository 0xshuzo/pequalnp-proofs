import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155410_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155410_aux

theorem PEqualNP.Outside.L_meta_155410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424225044763836160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_155410_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155410_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
