import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156222_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156222_aux

theorem PEqualNP.Outside.L_meta_156222 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446668430745482035 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156222_aux.witness,
   by simp [PEqualNP.Outside.L_meta_156222_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
