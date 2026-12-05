import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155289_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155289_aux

theorem PEqualNP.Outside.L_meta_155289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700865537802240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_155289_aux.C0, PEqualNP.Outside.L_meta_155289_aux.fan, by decide, by decide +kernel⟩
