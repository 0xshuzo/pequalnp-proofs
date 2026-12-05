import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166214_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_166214_aux

theorem PEqualNP.Outside.L_meta_166214 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3422604492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_166214_aux.witness,
   by simp [PEqualNP.Outside.L_meta_166214_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
