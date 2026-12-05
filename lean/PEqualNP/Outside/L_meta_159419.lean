import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159419_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159419_aux

theorem PEqualNP.Outside.L_meta_159419 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374405004442271743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159419_aux.C0, PEqualNP.Outside.L_meta_159419_aux.fan, by decide, by decide +kernel⟩
