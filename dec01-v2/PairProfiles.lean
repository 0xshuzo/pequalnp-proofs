import Mathlib

namespace MatchingRectangleFloor.PairProfiles

/-- Two profiles suffice for an injection if equalities on opposite sides cannot
emanate from the same vertex towards two different neighbors. Use the first
member of each left fiber on the left and send its remaining members right. -/
theorem count {V A B : Type} [LinearOrder V] [Fintype V] [Fintype A] [Fintype B]
    (left : V → A) (right : V → B)
    (fork : ∀ v w z, v≠w → v≠z → left v=left w → right v=right z → w=z) :
    Fintype.card V ≤ Fintype.card A + Fintype.card B := by
  classical
  let later := fun v : V => ∃ u, u<v ∧ left u=left v
  let key := fun v : V => if later v then Sum.inr (right v) else Sum.inl (left v)
  have uniq : Function.Injective key := by
    intro v w same
    by_cases sv : later v
    · by_cases sw : later w
      · have rb : right v=right w := by simpa [key,sv,sw] using same
        by_contra vne
        obtain ⟨u,uv,ua⟩ := sv
        obtain ⟨z,zw,za⟩ := sw
        have uw := fork v u w (ne_of_gt uv) vne ua.symm rb
        have zv := fork w z v (ne_of_gt zw) (Ne.symm vne) za.symm rb.symm
        exact (lt_asymm (uw ▸ uv)) (zv ▸ zw)
      · simp [key,sv,sw] at same
    · by_cases sw : later w
      · simp [key,sv,sw] at same
      · have la : left v=left w := by simpa [key,sv,sw] using same
        rcases lt_trichotomy v w with vw | eq | wv
        · exact False.elim (sw ⟨v,vw,la⟩)
        · exact eq
        · exact False.elim (sv ⟨w,wv,la.symm⟩)
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective key uniq

/-- Each pair of prescribed distinct vertices may be sent to arbitrary distinct images. -/
theorem perm_two {V : Type} [DecidableEq V] {a b x y : V} (hab : a≠b) (hxy : x≠y) :
    ∃ π : Equiv.Perm V, π a=x ∧ π b=y := by
  let σ := Equiv.swap a x
  have sax : σ a=x := Equiv.swap_apply_left a x
  have bs : x≠σ b := fun eq => hab (σ.injective (sax.trans eq))
  refine ⟨σ.trans (Equiv.swap (σ b) y),?_,?_⟩
  · change Equiv.swap (σ b) y (σ a)=x
    rw [sax,Equiv.swap_apply_of_ne_of_ne bs hxy]
  · exact Equiv.swap_apply_left _ _

end MatchingRectangleFloor.PairProfiles
