import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148451_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148451_aux

theorem PEqualNP.Outside.L_meta_148451 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641478443528304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_148451_aux.C0, PEqualNP.Outside.L_meta_148451_aux.fan, by decide, by decide +kernel⟩
