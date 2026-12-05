import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149477_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149477_aux

theorem PEqualNP.Outside.L_meta_149477 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735183442080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_149477_aux.C0, PEqualNP.Outside.L_meta_149477_aux.fan, by decide, by decide +kernel⟩
