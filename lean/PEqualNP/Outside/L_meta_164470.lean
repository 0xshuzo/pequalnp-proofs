import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164470_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [0, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164470_aux

theorem PEqualNP.Outside.L_meta_164470 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659524727613336234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164470_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164470_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
