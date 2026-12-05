import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164736_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164736_aux

theorem PEqualNP.Outside.L_meta_164736 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3362762489701527210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164736_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164736_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
