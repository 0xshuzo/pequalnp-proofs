import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168361_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168361_aux

theorem PEqualNP.Outside.L_meta_168361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691090992957576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_168361_aux.C0, PEqualNP.Outside.L_meta_168361_aux.fan, by decide, by decide +kernel⟩
