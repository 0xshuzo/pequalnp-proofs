import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9753_aux.Adaptive

/-- A shared straight-line bank with an arbitrary set of legal binary inferences. -/
inductive Builds {A : Type} [DecidableEq A] (op : A → A → A → Prop) (roots : Finset A) :
    Nat → Finset A → Prop where
  | start : Builds op roots 0 roots
  | step {n S a b c} (pre : Builds op roots n S) (ha : a ∈ S) (hb : b ∈ S)
      (gate : op a b c) : Builds op roots (n+1) (insert c S)

variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem paid_card {op : A → A → A → Prop} {roots n S}
    (h : Builds op roots n S) : (S \ roots).card ≤ n := by
  induction h with
  | start => simp
  | @step n S a b c pre ha hb gate ih =>
    have sub : insert c S \ roots ⊆ insert c (S \ roots) := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨oin,nr⟩
      rcases Finset.mem_insert.mp oin with rfl | old
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨old,nr⟩)
    have h1 := Finset.card_le_card sub
    have h2 := Finset.card_insert_le (a:=c) (s:=S \ roots)
    omega

/-- Collapse all gate outputs identified by the restriction or provided for free. -/
theorem project {op : A → A → A → Prop} {small : B → B → B → Prop}
    (π : A → B) (roots : Finset A) (free : Finset B)
    (raw : roots.image π ⊆ free)
    (mapGate : ∀ {a b c}, op a b c → small (π a) (π b) (π c))
    {n S} (h : Builds op roots n S) :
    Builds small free ((S.image π) \ free).card (free ∪ S.image π) := by
  induction h with
  | start =>
    have e : roots.image π \ free = ∅ := by
      ext w
      simp only [Finset.mem_sdiff,Finset.notMem_empty,iff_false]
      exact fun q => q.2 (raw q.1)
    rw [e,Finset.card_empty,Finset.union_eq_left.mpr raw]
    exact Builds.start
  | @step n S a b c pre ha hb gate ih =>
    by_cases already : π c ∈ free ∪ S.image π
    · have eq : free ∪ (insert c S).image π = free ∪ S.image π := by
        ext w
        simp only [Finset.mem_union,Finset.image_insert,Finset.mem_insert]
        rcases Finset.mem_union.mp already with h | h <;> aesop
      have drop : (insert c S).image π \ free = S.image π \ free := by
        ext w
        simp only [Finset.image_insert,Finset.mem_sdiff,Finset.mem_insert]
        rcases Finset.mem_union.mp already with h | h <;> aesop
      rw [eq,drop]
      exact ih
    · have cf : π c ∉ free := fun h => already (Finset.mem_union_left _ h)
      have cs : π c ∉ S.image π := fun h => already (Finset.mem_union_right _ h)
      have fresh : π c ∉ S.image π \ free := fun h => cs (Finset.mem_sdiff.mp h).1
      have drop : (insert c S).image π \ free = insert (π c) (S.image π \ free) := by
        ext w
        simp only [Finset.image_insert,Finset.mem_sdiff,Finset.mem_insert]
        aesop
      have eq : free ∪ (insert c S).image π = insert (π c) (free ∪ S.image π) := by
        ext w
        simp only [Finset.image_insert,Finset.mem_union,Finset.mem_insert]
        tauto
      rw [eq,drop,Finset.card_insert_of_notMem fresh]
      exact Builds.step ih (Finset.mem_union_right _ (Finset.mem_image_of_mem π ha))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem π hb)) (mapGate gate)

/-- Marked distinct original values can be charged simultaneously against a hard cofactor. -/
theorem marked_price {op : A → A → A → Prop} {small : B → B → B → Prop}
    (π : A → B) (roots : Finset A) (free : Finset B)
    (raw : roots.image π ⊆ free)
    (mapGate : ∀ {a b c}, op a b c → small (π a) (π b) (π c))
    {n S} (h : Builds op roots n S) (W : Finset A) (paid : W ⊆ S \ roots)
    (t : B) (ht : t ∈ free ∪ S.image π) (L : Nat)
    (lb : ∀ {k V}, Builds small free k V → t ∈ V → L ≤ k) :
    L + W.card ≤ n + (W.image π \ free).card := by
  have bound := lb (project π roots free raw mapGate h) ht
  have s : S.image π \ free ⊆ ((S \ roots) \ W).image π ∪ (W.image π \ free) := by
    intro w hw
    obtain ⟨iw,nf⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp iw
    have nr : v ∉ roots := fun hr => nf (raw (Finset.mem_image_of_mem π hr))
    by_cases inW : v ∈ W
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem π inW,nf⟩)
    · apply Finset.mem_union_left
      exact Finset.mem_image_of_mem π (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv,nr⟩,inW⟩)
  have c1 := Finset.card_le_card s
  have c2 := Finset.card_union_le (((S \ roots) \ W).image π) (W.image π \ free)
  have c3 := Finset.card_image_le (s:=((S \ roots) \ W)) (f:=π)
  have c4 := Finset.card_sdiff_add_card_eq_card paid
  have c5 := paid_card h
  omega
end PEqualNP.Outside.L_meta_9753_aux.Adaptive
