import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154890_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154890_aux

theorem PEqualNP.Outside.L_meta_154890 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250053549240676044 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154890_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154890_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
