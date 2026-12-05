import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154870_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154870_aux

theorem PEqualNP.Outside.L_meta_154870 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348813882921233 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_154870_aux.witness,
   by simp [PEqualNP.Outside.L_meta_154870_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
