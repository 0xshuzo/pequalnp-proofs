import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171174_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171174_aux

theorem PEqualNP.Outside.L_meta_171174 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264947942555784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_171174_aux.C0, PEqualNP.Outside.L_meta_171174_aux.fan, by decide, by decide +kernel⟩
