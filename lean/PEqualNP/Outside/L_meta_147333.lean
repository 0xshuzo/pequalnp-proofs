import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147333_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147333_aux

theorem PEqualNP.Outside.L_meta_147333 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085097095013011215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_147333_aux.C0, PEqualNP.Outside.L_meta_147333_aux.fan, by decide, by decide +kernel⟩
