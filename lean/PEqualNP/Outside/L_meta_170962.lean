import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170962_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170962_aux

theorem PEqualNP.Outside.L_meta_170962 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723077431745926485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_170962_aux.C0, PEqualNP.Outside.L_meta_170962_aux.fan, by decide, by decide +kernel⟩
