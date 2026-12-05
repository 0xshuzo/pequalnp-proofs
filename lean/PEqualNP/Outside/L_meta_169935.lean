import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169935_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_169935_aux

theorem PEqualNP.Outside.L_meta_169935 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446668941846590208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_169935_aux.witness,
   by simp [PEqualNP.Outside.L_meta_169935_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
