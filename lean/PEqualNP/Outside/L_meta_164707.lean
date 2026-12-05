import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164707_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [9, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_164707_aux

theorem PEqualNP.Outside.L_meta_164707 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738553250491050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_164707_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164707_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
