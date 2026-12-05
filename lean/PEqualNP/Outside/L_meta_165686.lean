import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165686_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165686_aux

theorem PEqualNP.Outside.L_meta_165686 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17564094625927410432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165686_aux.C0, PEqualNP.Outside.L_meta_165686_aux.fan, by decide, by decide +kernel⟩

