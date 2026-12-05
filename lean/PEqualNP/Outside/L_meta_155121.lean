import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155121_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155121_aux

theorem PEqualNP.Outside.L_meta_155121 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592572198687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_155121_aux.C0, PEqualNP.Outside.L_meta_155121_aux.fan, by decide, by decide +kernel⟩
