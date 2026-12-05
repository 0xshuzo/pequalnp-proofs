import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170677_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [4]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170677_aux

theorem PEqualNP.Outside.L_meta_170677 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868293180087336960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170677_aux.C0, PEqualNP.Outside.L_meta_170677_aux.fan, by decide, by decide +kernel⟩
