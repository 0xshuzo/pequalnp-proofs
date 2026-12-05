import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147698_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 0]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147698_aux

theorem PEqualNP.Outside.L_meta_147698 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12252792698994035210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147698_aux.C0, PEqualNP.Outside.L_meta_147698_aux.fan, by decide, by decide +kernel⟩
