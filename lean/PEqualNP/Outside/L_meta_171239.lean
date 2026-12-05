import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171239_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171239_aux

theorem PEqualNP.Outside.L_meta_171239 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11578649840473538575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_171239_aux.C0, PEqualNP.Outside.L_meta_171239_aux.fan, by decide, by decide +kernel⟩
