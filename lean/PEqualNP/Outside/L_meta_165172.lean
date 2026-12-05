import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165172_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165172_aux

theorem PEqualNP.Outside.L_meta_165172 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043208663910400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165172_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165172_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
