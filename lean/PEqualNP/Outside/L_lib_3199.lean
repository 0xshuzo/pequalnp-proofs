import PEqualNP.Defs

open PEqualNP.Search

namespace PEqualNP.Outside.L_lib_3199

private def region {V I : Type} (cell : I → Set (V → Bool)) (s : Finset I) :
    Set (V → Bool) := {z | ∃ i ∈ s, z ∈ cell i}

private theorem assemble {V I : Type} {side : V → Bool}
    {F : Set (PEqualNP.ProofComplexity.Clause V)} {base : List (Set (V → Bool))}
    (hb : IsRectDag side F base) (cell : I → Set (V → Bool))
    (rect : ∀ s, IsRect side (region cell s))
    (leaf : ∀ i, ∃ R ∈ base, ∃ S ∈ base, cell i ⊆ R ∪ S)
    (s : Finset I) (hne : s.Nonempty) :
    ∃ e : List (Set (V → Bool)), e.length ≤ 2*s.card-1 ∧
      IsRectDag side F (e ++ base) ∧ region cell s ∈ e ++ base := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert i s hi ih =>
    obtain ⟨R, hR, S, hS, hsub⟩ := leaf i
    have heq : region cell {i} = cell i := by ext z; simp [region]
    have hc : IsRect side (cell i) := heq ▸ rect {i}
    by_cases hs : s.Nonempty
    · obtain ⟨e, hlen, hd, hr⟩ := ih hs
      have hd' : IsRectDag side F (cell i :: (e ++ base)) :=
        .split hd hc (List.mem_append_right _ hR) (List.mem_append_right _ hS) hsub
      refine ⟨region cell (insert i s) :: cell i :: e, ?_, ?_, by simp⟩
      · have := Finset.card_pos.mpr hs
        simp only [List.length_cons, Finset.card_insert_of_notMem hi]
        omega
      · apply IsRectDag.split hd' (rect _) List.mem_cons_self (List.mem_cons_of_mem _ hr)
        rintro z ⟨j, hj, hz⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl hz
        · exact Or.inr ⟨j, hj, hz⟩
    · have hem := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      refine ⟨[cell i], by simp, .split hb hc hR hS hsub, ?_⟩
      have hsingle : insert i (∅ : Finset I) = {i} := by ext; simp
      rw [hsingle, heq]
      exact List.mem_cons_self

end PEqualNP.Outside.L_lib_3199

theorem PEqualNP.Outside.L_lib_3199 : (∀ (V : Type) (side : V → Bool) (F : Set (PEqualNP.ProofComplexity.Clause V))
  (n k : ℕ) (yes no : (V → Bool) → Fin n × Fin n),
  (∀ x y, yes (PEqualNP.Search.mix side x y) = yes x ∧
    no (PEqualNP.Search.mix side x y) = no y) →
  ∀ (rows cols : Fin k → Finset (Fin n)),
    (∀ z, ∃ i, (yes z).1 ∈ rows i ∧ (yes z).2 ∈ cols i) →
    (∀ z i, ¬ ((no z).1 ∈ rows i ∧ (no z).2 ∈ cols i)) →
    ∀ base : List (Set (V → Bool)), PEqualNP.Search.IsRectDag side F base →
      (∀ i, (∃ R ∈ base, ∀ z, (yes z).1 ∈ rows i → (no z).1 ∉ rows i → z ∈ R) ∧
        (∃ S ∈ base, ∀ z, (yes z).2 ∈ cols i → (no z).2 ∉ cols i → z ∈ S)) →
      ∃ extra : List (Set (V → Bool)), extra.length ≤ 2*k-1 ∧
        PEqualNP.Search.IsRectDagFor side F (extra ++ base)) := by
  classical
  intro V side F n k yes no hmix rows cols hcover hno base hb hdec
  let cell (i : Fin k) : Set (V → Bool) :=
    {z | (yes z).1 ∈ rows i ∧ (yes z).2 ∈ cols i}
  have rect : ∀ s, IsRect side (L_lib_3199.region cell s) := by
    rintro s a ⟨i, hi, ha⟩ b _
    refine ⟨i, hi, ?_⟩
    simpa only [cell, Set.mem_ofPred_eq, (hmix a b).1] using ha
  have leaf : ∀ i, ∃ R ∈ base, ∃ S ∈ base, cell i ⊆ R ∪ S := by
    intro i
    obtain ⟨⟨R, hR, row⟩, ⟨S, hS, col⟩⟩ := hdec i
    refine ⟨R, hR, S, hS, ?_⟩
    rintro z ⟨hr, hc⟩
    by_cases h : (no z).1 ∈ rows i
    · exact Or.inr (col z hc (fun h' => hno z i ⟨h, h'⟩))
    · exact Or.inl (row z hr h)
  obtain ⟨j, _⟩ := hcover (fun _ => false)
  obtain ⟨e, hl, hd, hr⟩ := L_lib_3199.assemble hb cell rect leaf Finset.univ
    ⟨j, Finset.mem_univ _⟩
  have hu : L_lib_3199.region cell Finset.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i, hi⟩ := hcover z
    exact ⟨i, Finset.mem_univ _, hi⟩
  exact ⟨e, by simpa using hl, hd, hu ▸ hr⟩
