import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145549_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145549_aux

theorem PEqualNP.Outside.L_meta_145549 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578662051394355199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_145549_aux.C0, PEqualNP.Outside.L_meta_145549_aux.fan, by decide, by decide +kernel⟩
