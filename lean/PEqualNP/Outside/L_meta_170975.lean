import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170975_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 7]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170975_aux

theorem PEqualNP.Outside.L_meta_170975 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063273451944978568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_170975_aux.C0, PEqualNP.Outside.L_meta_170975_aux.fan, by decide, by decide +kernel⟩
