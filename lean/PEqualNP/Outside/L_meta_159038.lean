import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159038_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159038_aux

theorem PEqualNP.Outside.L_meta_159038 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518944695390485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_159038_aux.C0, PEqualNP.Outside.L_meta_159038_aux.fan, by decide, by decide +kernel⟩
