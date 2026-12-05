import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148236_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148236_aux

theorem PEqualNP.Outside.L_meta_148236 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829674530810606 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148236_aux.C0, PEqualNP.Outside.L_meta_148236_aux.fan, by decide, by decide +kernel⟩
