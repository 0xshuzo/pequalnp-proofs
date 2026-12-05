import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149735_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149735_aux

theorem PEqualNP.Outside.L_meta_149735 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10344503426444889871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149735_aux.C0, PEqualNP.Outside.L_meta_149735_aux.fan, by decide, by decide +kernel⟩
