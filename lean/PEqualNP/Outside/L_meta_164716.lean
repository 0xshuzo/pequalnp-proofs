import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164716_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164716_aux

theorem PEqualNP.Outside.L_meta_164716 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556134530569489 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164716_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164716_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
