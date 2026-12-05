import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167767_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167767_aux

theorem PEqualNP.Outside.L_meta_167767 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084820240586961136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167767_aux.C0, PEqualNP.Outside.L_meta_167767_aux.fan, by decide, by decide +kernel⟩
