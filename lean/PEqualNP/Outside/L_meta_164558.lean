import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164558_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164558_aux

theorem PEqualNP.Outside.L_meta_164558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18414373407703236364 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164558_aux.C0, PEqualNP.Outside.L_meta_164558_aux.fan, by decide, by decide +kernel⟩
