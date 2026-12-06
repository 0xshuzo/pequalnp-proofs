import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_706_aux.Endpoint

abbrev Layer (n : ℕ) := Finset (Fin n)
abbrev Flag (n : ℕ) := Layer n × Layer n

theorem count_on_coordinates {n g : ℕ} (S : Finset (Flag n)) (T : Layer n)
    (side : Bool) (nested : ∀ p ∈ S, p.1 ⊆ p.2)
    (width : ∀ p ∈ S, (p.2 \ p.1).card = g)
    (determines : ∀ p ∈ S, ∀ q ∈ S,
      (if side then p.1 else p.2) ∩ T = (if side then q.1 else q.2) ∩ T →
      (if side then p.1 else p.2) = (if side then q.1 else q.2)) :
    S.card ≤ n.choose g * 2 ^ T.card := by
  classical
  let tag (p : Flag n) := (if side then p.1 else p.2) ∩ T
  let key (p : Flag n) := (p.2 \ p.1, tag p)
  let G := (Finset.univ : Layer n).powersetCard g
  have hc : S.card ≤ (G ×ˢ T.powerset).card := by
    apply Finset.card_le_card_of_injOn key
    · intro p hp
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, width p hp⟩, ?_⟩
      exact Finset.mem_powerset.mpr (Finset.inter_subset_right)
    · intro p hp q hq heq
      have gap : p.2 \ p.1 = q.2 \ q.1 := congrArg Prod.fst heq
      have sideEq := determines p hp q hq (congrArg Prod.snd heq)
      have pn := nested p hp
      have qn := nested q hq
      cases side with
      | true =>
        simp at sideEq
        apply Prod.ext sideEq
        ext a
        have hg := Finset.ext_iff.mp gap a
        have hr := Finset.ext_iff.mp sideEq a
        simp only [Finset.mem_sdiff] at hg
        by_cases h : a ∈ p.1
        · exact iff_of_true (pn h) (qn (hr.mp h))
        · have hq' : a ∉ q.1 := fun e => h (hr.mpr e)
          simpa [h,hq'] using hg
      | false =>
        simp at sideEq
        apply Prod.ext _ sideEq
        ext a
        have hg := Finset.ext_iff.mp gap a
        have hr := Finset.ext_iff.mp sideEq a
        simp only [Finset.mem_sdiff] at hg
        by_cases h : a ∈ p.2
        · have hq' := hr.mp h
          exact not_iff_not.mp (by simpa [h,hq'] using hg)
        · have hq' : a ∉ q.2 := fun e => h (hr.mpr e)
          exact iff_of_false (fun e => h (pn e)) (fun e => hq' (qn e))
  simpa [G,Finset.card_powersetCard,Finset.card_powerset] using hc

/-- A single marked swap identifies the same forced coordinate in every compatible
upper endpoint. This assertion uses the original no-singleton constraint. -/
theorem neighbor_forced {n : ℕ} {S : Finset (Flag n)} (U : Layer n)
    (valid : ∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1)
    {p q : Flag n} (hp : p ∈ S) (hq : q ∈ S) (fit : U ⊆ q.2)
    {i : Fin n} (fresh : p.1 \ U = {i}) : i ∈ q.2 := by
  by_contra hi
  apply valid p hp q hq
  have h : p.1 \ q.2 = {i} := by
    apply Finset.Subset.antisymm
    · intro a ha
      rw [← fresh]
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1,
        fun e => (Finset.mem_sdiff.mp ha).2 (fit e)⟩
    · intro a ha
      have eqai : a = i := Finset.mem_singleton.mp ha
      subst a
      have hxi : i ∈ p.1 \ U := by rw [fresh]; exact Finset.mem_singleton_self _
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxi).1, hi⟩
  rw [h,Finset.card_singleton]

end PEqualNP.Outside.L_clb_706_aux.Endpoint
