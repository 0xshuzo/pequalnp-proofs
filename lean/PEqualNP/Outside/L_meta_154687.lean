import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154687_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154687_aux

theorem PEqualNP.Outside.L_meta_154687 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15986957435895878933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_154687_aux.C0, PEqualNP.Outside.L_meta_154687_aux.fan, by decide, by decide +kernel⟩
