import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165324_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [8, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165324_aux

theorem PEqualNP.Outside.L_meta_165324 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2458965399406903296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_165324_aux.C0, PEqualNP.Outside.L_meta_165324_aux.fan, by decide, by decide +kernel⟩
