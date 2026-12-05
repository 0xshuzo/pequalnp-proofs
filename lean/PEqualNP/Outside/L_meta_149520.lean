import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149520_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149520_aux

theorem PEqualNP.Outside.L_meta_149520 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427602680059854592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149520_aux.C0, PEqualNP.Outside.L_meta_149520_aux.fan, by decide, by decide +kernel⟩
