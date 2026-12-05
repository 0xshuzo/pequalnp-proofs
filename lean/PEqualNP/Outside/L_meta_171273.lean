import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171273_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171273_aux

theorem PEqualNP.Outside.L_meta_171273 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (273748212644088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_171273_aux.C0, PEqualNP.Outside.L_meta_171273_aux.fan, by decide, by decide +kernel⟩
