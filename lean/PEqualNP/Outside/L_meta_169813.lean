import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169813_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169813_aux

theorem PEqualNP.Outside.L_meta_169813 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987028080090633557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_169813_aux.C0, PEqualNP.Outside.L_meta_169813_aux.fan, by decide, by decide +kernel⟩
