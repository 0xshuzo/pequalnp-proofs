import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143010_aux
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩], 10⟩
end PEqualNP.Outside.L_meta_143010_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_143010 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289372833224855311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_143010_aux.wit, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_143010_aux.wit], by decide, by decide +kernel⟩
