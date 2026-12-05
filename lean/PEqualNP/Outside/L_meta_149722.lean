import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149722_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 7]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149722_aux

theorem PEqualNP.Outside.L_meta_149722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17207353456591945920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149722_aux.C0, PEqualNP.Outside.L_meta_149722_aux.fan, by decide, by decide +kernel⟩
