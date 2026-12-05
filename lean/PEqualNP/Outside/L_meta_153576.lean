import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153576_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153576_aux

theorem PEqualNP.Outside.L_meta_153576 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229445395966984192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153576_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153576_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
