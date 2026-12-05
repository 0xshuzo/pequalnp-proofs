import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148457_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148457_aux

theorem PEqualNP.Outside.L_meta_148457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71495735021797614 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148457_aux.C0, PEqualNP.Outside.L_meta_148457_aux.fan, by decide, by decide +kernel⟩
