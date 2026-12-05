import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148770_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [11, 1]⟩, ⟨.or, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148770_aux

theorem PEqualNP.Outside.L_meta_148770 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9839537320264273679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148770_aux.C0, PEqualNP.Outside.L_meta_148770_aux.fan, by decide, by decide +kernel⟩
