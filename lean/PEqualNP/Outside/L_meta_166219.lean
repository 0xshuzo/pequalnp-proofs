import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166219_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166219_aux

theorem PEqualNP.Outside.L_meta_166219 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069415829523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166219_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166219_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
