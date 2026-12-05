import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164502_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164502_aux

theorem PEqualNP.Outside.L_meta_164502 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940354097814761727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164502_aux.C0, PEqualNP.Outside.L_meta_164502_aux.fan, by decide, by decide +kernel⟩
