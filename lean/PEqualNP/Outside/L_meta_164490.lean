import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164490_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164490_aux

theorem PEqualNP.Outside.L_meta_164490 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446665978319190264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164490_aux.C0, PEqualNP.Outside.L_meta_164490_aux.fan, by decide, by decide +kernel⟩
