import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156301_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [3, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156301_aux

theorem PEqualNP.Outside.L_meta_156301 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014678887799237120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_156301_aux.C0, PEqualNP.Outside.L_meta_156301_aux.fan, by decide, by decide +kernel⟩
