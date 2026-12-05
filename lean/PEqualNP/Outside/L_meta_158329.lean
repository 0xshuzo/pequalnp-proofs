import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158329_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158329_aux

theorem PEqualNP.Outside.L_meta_158329 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770585630217055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_158329_aux.C0, PEqualNP.Outside.L_meta_158329_aux.fan, by decide, by decide +kernel⟩
