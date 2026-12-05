import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171167_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_171167_aux

theorem PEqualNP.Outside.L_meta_171167 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (58493808157904847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_171167_aux.C0, PEqualNP.Outside.L_meta_171167_aux.fan, by decide, by decide +kernel⟩
