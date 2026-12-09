import Mathlib

namespace SharedCut197

abbrev Site := Fin 5 × Fin 4
abbrev Board := Site → Bool
abbrev Term := Finset (Site × Bool)
abbrev Line := Finset Term

abbrev Hits (a : Board) (T : Term) := ∀ l ∈ T, a l.1 = l.2
abbrev Accepts (a : Board) (L : Line) := ∃ T ∈ L, Hits a T

abbrev Common (a : Board) :=
  (∀ p : Fin 5, p ≠ 0 → ∃ h : Fin 4, a (p,h) = true) ∧
  ∀ p q : Fin 5, ∀ h : Fin 4, p ≠ 0 → q ≠ 0 → p ≠ q → h ≠ 0 →
    ¬ (a (p,h) = true ∧ a (q,h) = true)

abbrev YesOnly (a : Board) :=
  ∀ p : Fin 5, p ≠ 0 → ¬ (a (0,0) = true ∧ a (p,0) = true)

abbrev NoOnly (a : Board) :=
  (∃ h : Fin 4, a (0,h) = true) ∧
  (∀ p : Fin 5, ∀ h : Fin 4, p ≠ 0 → h ≠ 0 →
     ¬ (a (0,h) = true ∧ a (p,h) = true)) ∧
  ∀ p q : Fin 5, p ≠ 0 → q ≠ 0 → p ≠ q →
    ¬ (a (p,0) = true ∧ a (q,0) = true)

abbrev Bad (a : Board) :=
  (a (0,0) = true ∧ YesOnly a) ∨ (a (0,0) = false ∧ NoOnly a)

private def matched (v : Site) : Bool := decide (v.1 ≠ 0 ∧ v.1.val + v.2.val = 4)
private def move (h : Fin 4) (v : Site) : Bool :=
  if v.2 = h then decide (v.1 = 0) else matched v

private theorem matched_common : Common matched := by decide +kernel
private theorem moves_bad : ∀ h : Fin 4, Bad (move h) := by decide +kernel

/-- A single line inferred from the 22 shared axioms and sufficient for both exclusive
tails at the pivot (0,0) must have a term with at least four literals. -/
theorem one_summary_needs_four (L : Line)
    (derived : ∀ a, Common a → Accepts a L)
    (sufficient : ∀ a, Bad a → ¬ Accepts a L) :
    ∃ T ∈ L, 4 ≤ T.card := by
  obtain ⟨T, hT, hit⟩ := derived matched matched_common
  refine ⟨T, hT, ?_⟩
  let holes := T.image (fun l => l.1.2)
  have covers : (Finset.univ : Finset (Fin 4)) ⊆ holes := by
    intro h _
    by_contra absent
    apply sufficient (move h) (moves_bad h)
    refine ⟨T, hT, ?_⟩
    intro l hl
    have away : l.1.2 ≠ h := fun eq => absent (Finset.mem_image.mpr ⟨l, hl, eq⟩)
    simpa [move, away] using hit l hl
  calc
    4 = (Finset.univ : Finset (Fin 4)).card := by decide
    _ ≤ holes.card := Finset.card_le_card covers
    _ ≤ T.card := Finset.card_image_le

end SharedCut197

namespace SharedCut197

abbrev HasHole (a : Board) (h : Fin 4) := ∃ i : Fin 4, a (i.succ, h) = true
abbrev DoubleZero (a : Board) :=
  ∃ i j : Fin 4, i ≠ j ∧ a (i.succ, 0) = true ∧ a (j.succ, 0) = true

private def pairs (h k : Fin 4) : Line :=
  let V := (Finset.univ : Finset (Fin 4 × Fin 4))
  ((V.filter (fun ij => ij.1 ≠ ij.2)).image
      (fun ij => ({((ij.1.succ, 0), true), ((ij.2.succ, 0), true)} : Term))) ∪
    (V.image (fun ij => ({((ij.1.succ, h), true), ((ij.2.succ, k), true)} : Term)))

private theorem accepts_pairs (a : Board) (h k : Fin 4) :
    Accepts a (pairs h k) ↔ DoubleZero a ∨ (HasHole a h ∧ HasHole a k) := by
  constructor
  · rintro ⟨T, ht, hs⟩
    rcases Finset.mem_union.mp ht with t | t
    · obtain ⟨⟨i,j⟩, ij, rfl⟩ := Finset.mem_image.mp t
      exact Or.inl ⟨i, j, (Finset.mem_filter.mp ij).2,
        hs ((i.succ, 0), true) (by simp), hs ((j.succ, 0), true) (by simp)⟩
    · obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp t
      exact Or.inr ⟨⟨i, hs ((i.succ, h), true) (by simp)⟩,
        ⟨j, hs ((j.succ, k), true) (by simp)⟩⟩
  · rintro (⟨i,j,ne,hi,hj⟩ | ⟨⟨i,hi⟩,j,hj⟩)
    · refine ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩,rfl⟩), ?_⟩
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption
    · refine ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i,j), Finset.mem_univ _,rfl⟩), ?_⟩
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption

private lemma common_dichotomy (a : Board) (H : Common a) :
    DoubleZero a ∨ ∀ h, HasHole a h := by
  by_cases d : DoubleZero a
  · exact Or.inl d
  right
  have pick : ∀ i : Fin 4, ∃ h, a (i.succ, h) = true := fun i =>
    H.1 i.succ (Fin.succ_ne_zero i)
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j e
    by_contra n
    have hj : a (j.succ, f i) = true := e ▸ hf j
    by_cases zero : f i = 0
    · exact d ⟨i,j,n,zero ▸ hf i,zero ▸ hj⟩
    · exact H.2 i.succ j.succ (f i) (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
        (fun eq => n (Fin.succ_inj.mp eq)) zero ⟨hf i,hj⟩
  intro h
  obtain ⟨i,rfl⟩ := (Finite.injective_iff_surjective.mp inj) h
  exact ⟨i,hf i⟩

private lemma excludes_both (a : Board) (B : Bad a)
    (left : Accepts a (pairs 0 1)) (right : Accepts a (pairs 2 3)) : False := by
  have L := (accepts_pairs a 0 1).mp left
  have R := (accepts_pairs a 2 3).mp right
  rcases B with ⟨hx,hy⟩ | ⟨hx,hz⟩
  · have empty : ¬ HasHole a 0 := by
      rintro ⟨i,hi⟩
      exact hy i.succ (Fin.succ_ne_zero i) ⟨hx,hi⟩
    rcases L with ⟨i,j,_,hi,_⟩ | ⟨h0,_⟩
    · exact empty ⟨i,hi⟩
    · exact empty h0
  · have nd : ¬ DoubleZero a := by
      rintro ⟨i,j,ne,hi,hj⟩
      exact hz.2.2 i.succ j.succ (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
        (fun eq => ne (Fin.succ_inj.mp eq)) ⟨hi,hj⟩
    obtain ⟨h,hh⟩ := hz.1
    have nz : h ≠ 0 := by rintro rfl; simp [hx] at hh
    have all : ∀ k : Fin 4, HasHole a k := by
      obtain ⟨h0,h1⟩ := L.resolve_left nd
      obtain ⟨h2,h3⟩ := R.resolve_left nd
      intro k
      fin_cases k <;> assumption
    obtain ⟨i,hi⟩ := all h
    exact hz.2.1 i.succ h (Fin.succ_ne_zero i) nz ⟨hh,hi⟩

private theorem pairs_width {h k : Fin 4} {T : Term} (member : T ∈ pairs h k) :
    T.card ≤ 2 := by
  rcases Finset.mem_union.mp member with left | right
  · obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp left
    exact Finset.card_le_two
  · obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp right
    exact Finset.card_le_two

/-- Two concrete width-two K-lines transmit exactly the information needed on the two tails. -/
theorem two_summaries_suffice : ∃ L R : Line,
    (∀ T ∈ L ∪ R, T.card ≤ 2) ∧
    (∀ a, Common a → Accepts a L ∧ Accepts a R) ∧
    (∀ a, Bad a → ¬(Accepts a L ∧ Accepts a R)) := by
  refine ⟨pairs 0 1, pairs 2 3, ?_, ?_, ?_⟩
  · intro T ht
    rcases Finset.mem_union.mp ht with h | h
    · exact pairs_width (h := 0) (k := 1) h
    · exact pairs_width (h := 2) (k := 3) h
  · intro a h
    rcases common_dichotomy a h with d | every
    · exact ⟨(accepts_pairs a 0 1).mpr (Or.inl d),
        (accepts_pairs a 2 3).mpr (Or.inl d)⟩
    · exact ⟨(accepts_pairs a 0 1).mpr (Or.inr ⟨every 0,every 1⟩),
        (accepts_pairs a 2 3).mpr (Or.inr ⟨every 2,every 3⟩)⟩
  · exact fun a b lr => excludes_both a b lr.1 lr.2

end SharedCut197
