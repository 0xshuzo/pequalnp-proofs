import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164938_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164938_aux

theorem PEqualNP.Outside.L_meta_164938 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573115114025779 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164938_aux.C0, PEqualNP.Outside.L_meta_164938_aux.fan, by decide, by decide +kernel⟩
