import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152685_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152685_aux

theorem PEqualNP.Outside.L_meta_152685 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070857390079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_152685_aux.witness,
   by simp [PEqualNP.Outside.L_meta_152685_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
