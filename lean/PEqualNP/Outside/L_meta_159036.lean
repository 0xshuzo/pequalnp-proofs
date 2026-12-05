import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159036_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [12, 1]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159036_aux

theorem PEqualNP.Outside.L_meta_159036 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757958208921062604 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_159036_aux.C0, PEqualNP.Outside.L_meta_159036_aux.fan, by decide, by decide +kernel⟩
