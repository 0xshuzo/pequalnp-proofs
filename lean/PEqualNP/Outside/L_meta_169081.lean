import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169081_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169081_aux

theorem PEqualNP.Outside.L_meta_169081 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556424297731413 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_169081_aux.C0, PEqualNP.Outside.L_meta_169081_aux.fan, by decide, by decide +kernel⟩
