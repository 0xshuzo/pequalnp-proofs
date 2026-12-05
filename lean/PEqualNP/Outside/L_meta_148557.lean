import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148557_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148557_aux

theorem PEqualNP.Outside.L_meta_148557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6849798421475188575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148557_aux.C0, PEqualNP.Outside.L_meta_148557_aux.fan, by decide, by decide +kernel⟩
