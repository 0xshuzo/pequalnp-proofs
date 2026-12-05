import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155589_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_155589_aux

open PEqualNP.Outside.L_meta_155589_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_155589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158777584626761472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
