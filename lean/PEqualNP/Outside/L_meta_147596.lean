import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147596_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [8, 0]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147596_aux

theorem PEqualNP.Outside.L_meta_147596 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209519168170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_147596_aux.C0, PEqualNP.Outside.L_meta_147596_aux.fan, by decide, by decide +kernel⟩
