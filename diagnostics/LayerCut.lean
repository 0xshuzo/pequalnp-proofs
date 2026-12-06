import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26063_aux

theorem separator {X W J P : Type} [Fintype X] [Fintype W] [Fintype J]
    (f : W → X) (sur : Function.Surjective f) (tag : P → J → X)
    (separate : ∀ p q j k, tag p j=tag q k → j=k)
    (bound : Fintype.card W < Fintype.card X + Fintype.card J) :
    ∃ j, ∀ p u v, f u=tag p j → f v=tag p j → u=v := by
  classical
  choose s hs using sur
  by_contra! no
  have extra (j : J) : ∃ p w, f w=tag p j ∧ w≠s (tag p j) := by
    obtain ⟨p,u,v,hu,hv,hne⟩ := no j
    by_cases h : u=s (tag p j)
    · exact ⟨p,v,hv,fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨p,u,hu,h⟩
  choose p w hw hn using extra
  let both : X ⊕ J → W := Sum.elim s w
  have inj : Function.Injective both := by
    intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (by simpa only [both,Sum.elim_inl,hs] using congrArg f h)
      | inr j =>
        change s x=w j at h
        have e : x=tag (p j) j := by simpa only [hs,hw] using congrArg f h
        exact (hn j (h.symm.trans (congrArg s e))).elim
    | inr j =>
      cases b with
      | inl x =>
        change w j=s x at h
        have e : tag (p j) j=x := by simpa only [hs,hw] using congrArg f h
        exact (hn j (h.trans (congrArg s e.symm))).elim
      | inr k =>
        change w j=w k at h
        exact congrArg Sum.inr (separate _ _ _ _ (by simpa only [hw] using congrArg f h))
  have lower := Fintype.card_le_of_injective both inj
  rw [Fintype.card_sum] at lower
  omega

end PEqualNP.Outside.L_lib_26063_aux
