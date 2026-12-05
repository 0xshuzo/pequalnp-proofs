import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163702_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_163702_aux

theorem PEqualNP.Outside.L_meta_163702 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38281183809284744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_163702_aux.witness,
   by simp [PEqualNP.Outside.L_meta_163702_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
