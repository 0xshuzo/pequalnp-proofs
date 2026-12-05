import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150792_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150792_aux

theorem PEqualNP.Outside.L_meta_150792 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432670110109269765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_150792_aux.C0, PEqualNP.Outside.L_meta_150792_aux.fan, by decide, by decide +kernel⟩
