import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165722_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165722_aux

theorem PEqualNP.Outside.L_meta_165722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818699246370815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_165722_aux.C0, PEqualNP.Outside.L_meta_165722_aux.fan, by decide, by decide +kernel⟩
