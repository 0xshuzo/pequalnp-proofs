import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156155_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 10]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156155_aux

theorem PEqualNP.Outside.L_meta_156155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445618122262839283 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_156155_aux.C0, PEqualNP.Outside.L_meta_156155_aux.fan, by decide, by decide +kernel⟩
