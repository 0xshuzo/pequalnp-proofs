import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170693_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170693_aux

theorem PEqualNP.Outside.L_meta_170693 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413248549476696063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_170693_aux.witness,
   by simp [PEqualNP.Outside.L_meta_170693_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
