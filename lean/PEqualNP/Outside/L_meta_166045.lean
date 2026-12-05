import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166045_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [12, 4]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166045_aux

theorem PEqualNP.Outside.L_meta_166045 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567622893568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_166045_aux.C0, PEqualNP.Outside.L_meta_166045_aux.fan, by decide, by decide +kernel⟩
