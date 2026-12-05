import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170993_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170993_aux

theorem PEqualNP.Outside.L_meta_170993 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187651163486970 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170993_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170993_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
