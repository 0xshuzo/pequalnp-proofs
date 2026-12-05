import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169855_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_169855_aux

theorem PEqualNP.Outside.L_meta_169855 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12610271373571428096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_169855_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169855_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
