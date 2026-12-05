import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145480_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145480_aux

theorem PEqualNP.Outside.L_meta_145480 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927598236496750824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_145480_aux.C0, PEqualNP.Outside.L_meta_145480_aux.fan, by decide, by decide +kernel⟩
