import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153971_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153971_aux

theorem PEqualNP.Outside.L_meta_153971 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13492708891024145215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153971_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153971_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
