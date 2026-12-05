import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170767_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170767_aux

theorem PEqualNP.Outside.L_meta_170767 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308711086762 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170767_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170767_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
