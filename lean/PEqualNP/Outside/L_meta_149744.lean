import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149744_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149744_aux

theorem PEqualNP.Outside.L_meta_149744 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739675663039487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_149744_aux.C0, PEqualNP.Outside.L_meta_149744_aux.fan, by decide, by decide +kernel⟩
