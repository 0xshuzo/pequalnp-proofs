import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166279_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166279_aux

theorem PEqualNP.Outside.L_meta_166279 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225219749408472268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166279_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166279_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
