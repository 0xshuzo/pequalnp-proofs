import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159059_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 0]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159059_aux

theorem PEqualNP.Outside.L_meta_159059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297830503459498927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_159059_aux.C0, PEqualNP.Outside.L_meta_159059_aux.fan, by decide, by decide +kernel⟩
