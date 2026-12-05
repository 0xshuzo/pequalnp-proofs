import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155214_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155214_aux

theorem PEqualNP.Outside.L_meta_155214 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374686483966529535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_155214_aux.C0, PEqualNP.Outside.L_meta_155214_aux.fan, by decide, by decide +kernel⟩
