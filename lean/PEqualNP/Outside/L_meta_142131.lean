import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142131_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142131_aux

theorem PEqualNP.Outside.L_meta_142131 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16203951459279044608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_142131_aux.C0, PEqualNP.Outside.L_meta_142131_aux.fan, by decide, by decide +kernel⟩
