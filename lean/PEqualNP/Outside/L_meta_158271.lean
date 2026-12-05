import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158271_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158271_aux

theorem PEqualNP.Outside.L_meta_158271 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403243339520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_158271_aux.C0, PEqualNP.Outside.L_meta_158271_aux.fan, by decide, by decide +kernel⟩
