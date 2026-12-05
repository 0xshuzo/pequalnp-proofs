import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169033_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_169033_aux

theorem PEqualNP.Outside.L_meta_169033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17938111029787492351 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_169033_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169033_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
