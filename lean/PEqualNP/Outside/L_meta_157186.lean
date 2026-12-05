import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157186_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157186_aux

theorem PEqualNP.Outside.L_meta_157186 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13898320521604415680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_157186_aux.C0, PEqualNP.Outside.L_meta_157186_aux.fan, by decide, by decide +kernel⟩
