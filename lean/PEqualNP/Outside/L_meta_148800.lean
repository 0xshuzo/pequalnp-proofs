import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148800_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148800_aux

theorem PEqualNP.Outside.L_meta_148800 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489331139629003571 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_148800_aux.C0, PEqualNP.Outside.L_meta_148800_aux.fan, by decide, by decide +kernel⟩
