import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_17751.HighTags
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.EdgeOwnership
abbrev board := edgeGraph 11 [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),
  (4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
abbrev high (i : Fin 7) : Fin 11 := ⟨i.val+4,by have:=i.isLt; omega⟩
abbrev Shape (r : Finset (Sym2 (Fin 11))) : Prop := ∀ t : Fin 7, ∃ z : Fin 11,
  z.val < 4 ∧ s(z,high t)∈r
theorem lowDisjoint : ∀ a b : Fin 11, a.val < 4 → b.val < 4 → ¬ board.Adj a b := by decide +kernel
theorem hasLow : ∀ t : Fin 7, ∃ l : Fin 11, l.val<4 ∧
    graphFun board ∅ (pairInput l (high t))=true := by decide +kernel
theorem highPorts (r : Finset (Sym2 (Fin 11))) (tags : (Fin 11 → Bool) → Fin 11 → Bool)
    (highRaw : ∀ x i, 4 ≤ i.val → tags x i = x i)
    (complete : ∀ x, graphFun board ∅ x = true → ∃ a b : Fin 11,
      s(a,b) ∈ r ∧ board.Adj a b ∧ tags x a = true ∧ tags x b = true) : Shape r := by
  intro t
  obtain ⟨l,lo,pos⟩ := hasLow t
  obtain ⟨a,b,mem,adj,actA,actB⟩ := complete _ pos
  have ident (i : Fin 11) (hi : 4≤i.val) (act : tags (pairInput l (high t)) i=true) : i=high t := by
    rw [highRaw _ _ hi] at act
    have alt : i=l ∨ i=high t := by simpa [pairInput] using act
    rcases alt with rfl|eq
    · omega
    · exact eq
  by_cases ha : a.val<4
  · by_cases hb : b.val<4
    · exact False.elim (lowDisjoint a b ha hb adj)
    · exact ⟨a,ha,(ident b (by omega) actB) ▸ mem⟩
  · have ea := ident a (by omega) actA
    by_cases hb : b.val<4
    · refine ⟨b,hb,?_⟩
      rw [←ea,Sym2.eq_swap]
      exact mem
    · have eb := ident b (by omega) actB
      have e : a=b := ea.trans eb.symm
      exact False.elim (board.loopless.irrefl a (e.symm ▸ adj))
end PEqualNP.Outside.L_meta_17751.HighTags
