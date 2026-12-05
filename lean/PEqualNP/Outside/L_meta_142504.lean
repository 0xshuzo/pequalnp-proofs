import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142504_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142504_aux

theorem PEqualNP.Outside.L_meta_142504 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413248040376532940 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_142504_aux.C0, PEqualNP.Outside.L_meta_142504_aux.fan, by decide, by decide +kernel⟩
