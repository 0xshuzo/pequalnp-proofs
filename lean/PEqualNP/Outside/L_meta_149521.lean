import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149521_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149521_aux

theorem PEqualNP.Outside.L_meta_149521 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433232179610779392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_149521_aux.C0, PEqualNP.Outside.L_meta_149521_aux.fan, by decide, by decide +kernel⟩
