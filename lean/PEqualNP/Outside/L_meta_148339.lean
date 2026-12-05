import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148339_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 0]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148339_aux

theorem PEqualNP.Outside.L_meta_148339 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446725308997430954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨PEqualNP.Outside.L_meta_148339_aux.C0, PEqualNP.Outside.L_meta_148339_aux.fan, by decide, by decide +kernel⟩
