import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148792_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 5]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148792_aux

theorem PEqualNP.Outside.L_meta_148792 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070488260608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148792_aux.C0, PEqualNP.Outside.L_meta_148792_aux.fan, by decide, by decide +kernel⟩
