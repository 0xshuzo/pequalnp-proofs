import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146902_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146902_aux

theorem PEqualNP.Outside.L_meta_146902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700867053694895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_146902_aux.C0, PEqualNP.Outside.L_meta_146902_aux.fan, by decide, by decide +kernel⟩
