import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164656_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164656_aux

theorem PEqualNP.Outside.L_meta_164656 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13525360486546389811 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_164656_aux.C0, PEqualNP.Outside.L_meta_164656_aux.fan, by decide, by decide +kernel⟩
