import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167092_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167092_aux

theorem PEqualNP.Outside.L_meta_167092 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230475633832468735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167092_aux.C0, PEqualNP.Outside.L_meta_167092_aux.fan, by decide, by decide +kernel⟩
