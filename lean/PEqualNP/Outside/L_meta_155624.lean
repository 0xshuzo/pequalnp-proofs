import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155624_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155624_aux

theorem PEqualNP.Outside.L_meta_155624 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (7799039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_155624_aux.C0, PEqualNP.Outside.L_meta_155624_aux.fan, by decide, by decide +kernel⟩
