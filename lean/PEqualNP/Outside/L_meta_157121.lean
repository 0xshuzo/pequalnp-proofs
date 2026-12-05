import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157121_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157121_aux

theorem PEqualNP.Outside.L_meta_157121 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451549668068556 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_157121_aux.C0, PEqualNP.Outside.L_meta_157121_aux.fan, by decide, by decide +kernel⟩
