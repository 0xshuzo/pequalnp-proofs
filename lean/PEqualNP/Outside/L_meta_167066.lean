import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167066_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167066_aux

theorem PEqualNP.Outside.L_meta_167066 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481137291264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167066_aux.C0, PEqualNP.Outside.L_meta_167066_aux.fan, by decide, by decide +kernel⟩
