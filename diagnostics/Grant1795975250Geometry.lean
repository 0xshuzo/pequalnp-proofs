import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_4123
open PEqualNP.MetaComplexity
noncomputable section

theorem geometry {n : Nat} (H : SimpleGraph (Fin n))
    (girth : ∀ u (w : H.Walk u u), w.IsCycle → 5 ≤ w.length)
    (D : Finset (Fin n))
    (apart : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∀ w : H.Walk u v, 3 < w.length) :
    let bad (v w i : Fin n) := (H.Adj v i ∨ H.Adj w i) ∧ i ≠ v ∧ i ≠ w
    (∀ a b v w, H.Adj a b → v = w ∨ H.Adj v w → ¬(bad v w a ∧ bad v w b)) ∧
    (∀ v w, v = w ∨ H.Adj v w → ∀ u∈D, ∀ t∈D, bad v w u → bad v w t → u=t) := by
  dsimp only
  have legal {a b v w : Fin n} (ab : H.Adj a b) (vw : v = w ∨ H.Adj v w) :
      ¬ ((H.Adj v a ∨ H.Adj w a) ∧ a ≠ v ∧ a ≠ w) ∨
      ¬ ((H.Adj v b ∨ H.Adj w b) ∧ b ≠ v ∧ b ≠ w) := by
    have triangle {p z u : Fin n} (pz : H.Adj p z) (pu : H.Adj p u) (zu : H.Adj z u) : False := by
      let t : H.Walk p p := .cons pz (.cons zu (.cons pu.symm .nil))
      have cycle : t.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
        constructor
        · rw [SimpleGraph.Walk.isPath_def]
          simp [t, zu.ne, pz.ne.symm, pu.ne.symm]
        · simp [t]
      have h := girth p t cycle
      simp [t] at h
    have square {p z i j : Fin n} (pz : p ≠ z) (ij : i ≠ j)
        (pi : H.Adj p i) (zi : H.Adj z i) (pj : H.Adj p j) (zj : H.Adj z j) : False := by
      let t : H.Walk p p := .cons pi (.cons zi.symm (.cons zj (.cons pj.symm .nil)))
      have cycle : t.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
        constructor
        · rw [SimpleGraph.Walk.isPath_def]
          simp [t, pz.symm, ij, zi.ne.symm, pi.ne.symm, zj.ne, pj.ne.symm]
        · simp [t]
      have h := girth p t cycle
      simp [t] at h
    by_cases badA : (H.Adj v a ∨ H.Adj w a) ∧ a ≠ v ∧ a ≠ w
    · right
      obtain ⟨ha,av,aw⟩ := badA
      rintro ⟨hb,bv,bw⟩
      rcases vw with rfl | vw
      · exact triangle ((ha.elim id id)) ((hb.elim id id)) ab
      · rcases ha with va | wa <;> rcases hb with vb | wb
        · exact triangle va vb ab
        · exact square bv.symm aw va ab.symm vw wb.symm
        · exact square bw.symm av wa ab.symm vw.symm vb.symm
        · exact triangle wa wb ab
    · exact Or.inl badA

  refine ⟨?_,?_⟩
  · intro a b v w ab vw h
    exact (legal ab vw).elim (fun q => q h.1) (fun q => q h.2)
  · rintro v w vw u hu t ht ⟨ua, _⟩ ⟨ta, _⟩
    by_contra ne
    have bad (p : H.Walk u t) (l : p.length ≤ 3) : False := (Nat.not_lt_of_ge l) (apart u hu t ht ne p)
    rcases vw with rfl | vw
    · have vu := ua.elim id id
      have vt := ta.elim id id
      exact bad (.cons vu.symm (.cons vt .nil)) (by simp)
    · rcases ua with vu|wu <;> rcases ta with vt|wt
      · exact bad (.cons vu.symm (.cons vt .nil)) (by simp)
      · exact bad (.cons vu.symm (.cons vw (.cons wt .nil))) (by simp)
      · exact bad (.cons wu.symm (.cons vw.symm (.cons vt .nil))) (by simp)
      · exact bad (.cons wu.symm (.cons wt .nil)) (by simp)

end
end PEqualNP.Outside.L_meta_4123
