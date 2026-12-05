import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157087_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 8]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157087_aux

theorem PEqualNP.Outside.L_meta_157087 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2694873216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_157087_aux.C0, PEqualNP.Outside.L_meta_157087_aux.fan, by decide, by decide +kernel⟩
