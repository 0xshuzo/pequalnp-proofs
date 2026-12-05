import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155122_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155122_aux

theorem PEqualNP.Outside.L_meta_155122 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726262480170956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_155122_aux.C0, PEqualNP.Outside.L_meta_155122_aux.fan, by decide, by decide +kernel⟩
