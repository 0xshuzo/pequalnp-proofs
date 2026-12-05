import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143087_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143087_aux

theorem PEqualNP.Outside.L_meta_143087 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443365278771576576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_143087_aux.C0, PEqualNP.Outside.L_meta_143087_aux.fan, by decide, by decide +kernel⟩
