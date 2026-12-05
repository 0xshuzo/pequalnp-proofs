import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154866_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154866_aux

theorem PEqualNP.Outside.L_meta_154866 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899275111563176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154866_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154866_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
