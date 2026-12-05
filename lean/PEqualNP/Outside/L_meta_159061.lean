import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159061_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159061_aux

theorem PEqualNP.Outside.L_meta_159061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072205695432042656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_159061_aux.C0, PEqualNP.Outside.L_meta_159061_aux.fan, by decide, by decide +kernel⟩
