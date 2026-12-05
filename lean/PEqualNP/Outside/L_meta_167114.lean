import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167114_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [4]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167114_aux

theorem PEqualNP.Outside.L_meta_167114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681804492 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_167114_aux.C0, PEqualNP.Outside.L_meta_167114_aux.fan, by decide, by decide +kernel⟩
