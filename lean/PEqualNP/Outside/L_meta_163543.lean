import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_163543_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_163543_aux

theorem PEqualNP.Outside.L_meta_163543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158738002157799424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_163543_aux.C0, PEqualNP.Outside.L_meta_163543_aux.fan, by decide, by decide +kernel⟩
