import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169830_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_169830_aux

theorem PEqualNP.Outside.L_meta_169830 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446465913015894530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_169830_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169830_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
