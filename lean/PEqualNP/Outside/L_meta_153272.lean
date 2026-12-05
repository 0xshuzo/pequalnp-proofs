import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153272_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153272_aux

theorem PEqualNP.Outside.L_meta_153272 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281473545054720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_153272_aux.C0, PEqualNP.Outside.L_meta_153272_aux.fan, by decide, by decide +kernel⟩
