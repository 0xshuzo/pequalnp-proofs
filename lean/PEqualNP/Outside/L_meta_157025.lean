import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157025_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157025_aux

theorem PEqualNP.Outside.L_meta_157025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927483440610836608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_157025_aux.C0, PEqualNP.Outside.L_meta_157025_aux.fan, by decide, by decide +kernel⟩
