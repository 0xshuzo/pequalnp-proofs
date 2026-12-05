import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154035_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [4, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154035_aux

theorem PEqualNP.Outside.L_meta_154035 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446691090992922624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154035_aux.C0, PEqualNP.Outside.L_meta_154035_aux.fan, by decide, by decide +kernel⟩
