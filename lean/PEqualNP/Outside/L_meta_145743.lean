import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145743_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 0]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145743_aux

theorem PEqualNP.Outside.L_meta_145743 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658122850287922858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_145743_aux.C0, PEqualNP.Outside.L_meta_145743_aux.fan, by decide, by decide +kernel⟩
