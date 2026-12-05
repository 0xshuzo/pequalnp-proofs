import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152744_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [11, 2]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152744_aux

theorem PEqualNP.Outside.L_meta_152744 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102661290626847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_152744_aux.C0, PEqualNP.Outside.L_meta_152744_aux.fan, by decide, by decide +kernel⟩
