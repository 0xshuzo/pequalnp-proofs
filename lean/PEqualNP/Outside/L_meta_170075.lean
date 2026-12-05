import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170075_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_170075_aux

open PEqualNP.Outside.L_meta_170075_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_170075 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432064089250856960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
