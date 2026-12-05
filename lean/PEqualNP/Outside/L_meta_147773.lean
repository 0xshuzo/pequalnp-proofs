import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147773_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [10, 6]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147773_aux

theorem PEqualNP.Outside.L_meta_147773 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743343548399445 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147773_aux.C0, PEqualNP.Outside.L_meta_147773_aux.fan, by decide, by decide +kernel⟩
