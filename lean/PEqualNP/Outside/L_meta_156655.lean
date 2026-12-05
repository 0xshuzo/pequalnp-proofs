import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156655_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 7]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156655_aux

theorem PEqualNP.Outside.L_meta_156655 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17164324292602883584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_156655_aux.C0, PEqualNP.Outside.L_meta_156655_aux.fan, by decide, by decide +kernel⟩
