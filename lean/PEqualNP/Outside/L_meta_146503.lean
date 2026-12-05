import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146503_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [5]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [10, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146503_aux

theorem PEqualNP.Outside.L_meta_146503 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13871298511720991880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_146503_aux.C0, PEqualNP.Outside.L_meta_146503_aux.fan, by decide, by decide +kernel⟩
