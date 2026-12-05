import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152116_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152116_aux

theorem PEqualNP.Outside.L_meta_152116 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641412403195904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_152116_aux.C0, PEqualNP.Outside.L_meta_152116_aux.fan, by decide, by decide +kernel⟩
