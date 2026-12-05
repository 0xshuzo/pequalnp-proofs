import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170983_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170983_aux

theorem PEqualNP.Outside.L_meta_170983 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361650277231425776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_170983_aux.C0, PEqualNP.Outside.L_meta_170983_aux.fan, by decide, by decide +kernel⟩

