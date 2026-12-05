import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148752_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148752_aux

theorem PEqualNP.Outside.L_meta_148752 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757394966909865164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_148752_aux.C0, PEqualNP.Outside.L_meta_148752_aux.fan, by decide, by decide +kernel⟩
