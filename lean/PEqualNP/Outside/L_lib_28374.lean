import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28374

abbrev Cl := Finset (ℕ × Bool)

def Res (R : Cl → Prop) : Prop :=
  ∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 3 →
      R (C1.erase (x, true) ∪ C2.erase (x, false))

theorem resolve {R : Cl → Prop} (hR : Res R) {C1 C2 D : Cl} {x : ℕ}
    (h1 : R C1) (h2 : R C2) (hx1 : (x, true) ∈ C1) (hx2 : (x, false) ∈ C2)
    (hD : C1.erase (x, true) ∪ C2.erase (x, false) = D)
    (hnt : ∀ y, (y, true) ∈ D → (y, false) ∈ D → False) (hc : D.card ≤ 3) : R D := by
  subst hD
  exact hR C1 C2 x h1 h2 hx1 hx2 (fun ⟨y, hy1, hy2⟩ => hnt y hy1 hy2) hc

def Good (R : Cl → Prop) (a b : ℕ) : Prop :=
  a = b ∨ R ∅ ∨ R {(a, false)} ∨ R {(b, true)} ∨ R {(a, false), (b, true)}

theorem good_of_sub {R : Cl → Prop} {a b : ℕ} {C : Cl} (hC : R C)
    (hs : C ⊆ {(a, false), (b, true)}) : Good R a b := by
  by_cases h1 : (a, false) ∈ C <;> by_cases h2 : (b, true) ∈ C
  · have : C = {(a, false), (b, true)} := by
      apply Finset.Subset.antisymm hs
      intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption
    subst this; exact Or.inr (Or.inr (Or.inr (Or.inr hC)))
  · have : C = {(a, false)} := by
      ext l; constructor
      · intro hl; have := hs hl; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · rfl
        · exact absurd hl h2
      · intro hl; simp only [Finset.mem_singleton] at hl; subst hl; exact h1
    subst this; exact Or.inr (Or.inr (Or.inl hC))
  · have : C = {(b, true)} := by
      ext l; constructor
      · intro hl; have := hs hl; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl
        · exact absurd hl h1
        · rfl
      · intro hl; simp only [Finset.mem_singleton] at hl; subst hl; exact h2
    subst this; exact Or.inr (Or.inr (Or.inr (Or.inl hC)))
  · have : C = ∅ := by
      ext l; constructor
      · intro hl; have := hs hl; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact absurd hl h1
        · exact absurd hl h2
      · intro hl; simp at hl
    subst this; exact Or.inr (Or.inl hC)

theorem subP_ok {a b : ℕ} {Y : Finset ℕ} (hab : a ≠ b) (haY : a ∉ Y) (hYc : Y.card ≤ 1) {D : Cl}
    (hD : D ⊆ insert (a, false) (insert (b, true) (Y.image fun u => (u, true)))) :
    (∀ z, (z, true) ∈ D → (z, false) ∈ D → False) ∧ D.card ≤ 3 := by
  constructor
  · intro z h1 h2
    have h1' := hD h1; have h2' := hD h2
    simp only [Finset.mem_insert, Finset.mem_image, Prod.mk.injEq] at h1' h2'
    rcases h2' with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨u, -, -, h⟩
    · rcases h1' with ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨u, hu, rfl, -⟩
      · exact absurd h (by decide)
      · exact hab rfl
      · exact haY hu
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · calc D.card ≤ (insert (a, false) (insert (b, true) (Y.image fun u => (u, true)))).card :=
          Finset.card_le_card hD
      _ ≤ (insert (b, true) (Y.image fun u => (u, true))).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Y.image fun u => (u, true)).card + 1 + 1 := by
          have := Finset.card_insert_le (b, true) (Y.image fun u => (u, true)); omega
      _ ≤ Y.card + 1 + 1 := by have := Finset.card_image_le (s := Y) (f := fun u => (u, true)); omega
      _ ≤ 3 := by omega

theorem stepP {R : Cl → Prop} (hR : Res R) {a b y : ℕ} {Y : Finset ℕ} {C : Cl}
    (hab : a ≠ b) (haY : a ∉ insert y Y) (hYc : Y.card ≤ 1) (hC : R C)
    (hsub : C ⊆ insert (a, false) (insert (b, true) ((insert y Y).image fun u => (u, true))))
    (hg : Good R y b) :
    Good R a b ∨ ∃ C', R C' ∧ C' ⊆ insert (a, false) (insert (b, true) (Y.image fun u => (u, true))) := by
  have haY' : a ∉ Y := fun h => haY (Finset.mem_insert_of_mem h)
  have hrest : ∀ l ∈ C, l ≠ (y, true) →
      l ∈ insert (a, false) (insert (b, true) (Y.image fun u => (u, true))) := by
    intro l hl hne
    have := hsub hl
    simp only [Finset.mem_insert, Finset.mem_image] at this ⊢
    rcases this with h | h | ⟨u, hu, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases hu with rfl | hu
      · exact absurd rfl hne
      · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
  have hEr : C.erase (y, true) ⊆ insert (a, false) (insert (b, true) (Y.image fun u => (u, true))) := by
    intro l hl
    rw [Finset.mem_erase] at hl
    exact hrest l hl.2 hl.1
  rcases hg with hyb | h0 | hy | hb | hyb2
  · subst hyb
    right; refine ⟨C, hC, ?_⟩
    intro l hl
    by_cases hne : l = (y, true)
    · subst hne; simp
    · exact hrest l hl hne
  · left; exact Or.inr (Or.inl h0)
  · by_cases hyC : (y, true) ∈ C
    · right
      have hD : C.erase (y, true) ∪ ({(y, false)} : Cl).erase (y, false) = C.erase (y, true) := by simp
      obtain ⟨hnt, hc⟩ := subP_ok hab haY' hYc hEr
      exact ⟨_, resolve hR hC hy hyC (by simp) hD hnt hc, hEr⟩
    · right; refine ⟨C, hC, fun l hl => hrest l hl (fun h => hyC (h ▸ hl))⟩
  · left; exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
  · by_cases hyC : (y, true) ∈ C
    · right
      have hD : C.erase (y, true) ∪ ({(y, false), (b, true)} : Cl).erase (y, false) =
          insert (b, true) (C.erase (y, true)) := by
        rw [Finset.erase_insert (by simp)]
        ext l; simp
      have hS : insert (b, true) (C.erase (y, true)) ⊆
          insert (a, false) (insert (b, true) (Y.image fun u => (u, true))) := by
        intro l hl
        rw [Finset.mem_insert] at hl
        rcases hl with rfl | hl
        · simp
        · exact hEr hl
      obtain ⟨hnt, hc⟩ := subP_ok hab haY' hYc hS
      exact ⟨_, resolve hR hC hyb2 hyC (by simp) hD hnt hc, hS⟩
    · right; refine ⟨C, hC, fun l hl => hrest l hl (fun h => hyC (h ▸ hl))⟩

theorem iterP {R : Cl → Prop} (hR : Res R) {a b : ℕ} (hab : a ≠ b) :
    ∀ (Y : Finset ℕ), Y.card ≤ 2 → a ∉ Y → (∀ y ∈ Y, Good R y b) → ∀ C : Cl, R C →
      C ⊆ insert (a, false) (insert (b, true) (Y.image fun u => (u, true))) → Good R a b := by
  intro Y
  induction Y using Finset.induction_on with
  | empty =>
    intro _ _ _ C hC hs
    apply good_of_sub hC
    simpa using hs
  | insert y Y hyY ih =>
    intro hc ha hg C hC hs
    rw [Finset.card_insert_of_notMem hyY] at hc
    rcases stepP hR hab ha (by omega) hC hs (hg _ (Finset.mem_insert_self _ _)) with h | ⟨C', hC', hs'⟩
    · exact h
    · exact ih (by omega) (fun h => ha (Finset.mem_insert_of_mem h))
        (fun z hz => hg z (Finset.mem_insert_of_mem hz)) C' hC' hs'

theorem ruleP {R : Cl → Prop} (hR : Res R) (L : List ℕ) {a b : ℕ}
    (hA : R (insert (a, false) (L.toFinset.image fun y => (y, true))))
    (hlen : L.length ≤ 2) (h : ∀ y ∈ L, Good R y b) : Good R a b := by
  by_cases hab : a = b
  · exact Or.inl hab
  by_cases haa : a ∈ L
  · exact h a haa
  exact iterP hR hab L.toFinset (le_trans (List.toFinset_card_le _) hlen) (by simpa using haa)
    (by simpa using h) _ hA (Finset.insert_subset_insert _ (Finset.subset_insert _ _))

theorem subQ_ok {a b : ℕ} {Z : Finset ℕ} (hab : a ≠ b) (hbZ : b ∉ Z) (hZc : Z.card ≤ 1) {D : Cl}
    (hD : D ⊆ insert (a, false) (insert (b, true) (Z.image fun u => (u, false)))) :
    (∀ z, (z, true) ∈ D → (z, false) ∈ D → False) ∧ D.card ≤ 3 := by
  constructor
  · intro z h1 h2
    have h1' := hD h1; have h2' := hD h2
    simp only [Finset.mem_insert, Finset.mem_image, Prod.mk.injEq] at h1' h2'
    rcases h1' with ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨u, -, -, h⟩
    · exact absurd h (by decide)
    · rcases h2' with ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨u, hu, rfl, -⟩
      · exact hab rfl
      · exact absurd h (by decide)
      · exact hbZ hu
    · exact absurd h (by decide)
  · calc D.card ≤ (insert (a, false) (insert (b, true) (Z.image fun u => (u, false)))).card :=
          Finset.card_le_card hD
      _ ≤ (insert (b, true) (Z.image fun u => (u, false))).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Z.image fun u => (u, false)).card + 1 + 1 := by
          have := Finset.card_insert_le (b, true) (Z.image fun u => (u, false)); omega
      _ ≤ Z.card + 1 + 1 := by have := Finset.card_image_le (s := Z) (f := fun u => (u, false)); omega
      _ ≤ 3 := by omega

theorem stepQ {R : Cl → Prop} (hR : Res R) {a b z : ℕ} {Z : Finset ℕ} {C : Cl}
    (hab : a ≠ b) (hbZ : b ∉ insert z Z) (hZc : Z.card ≤ 1) (hC : R C)
    (hsub : C ⊆ insert (a, false) (insert (b, true) ((insert z Z).image fun u => (u, false))))
    (hg : Good R a z) :
    Good R a b ∨ ∃ C', R C' ∧ C' ⊆ insert (a, false) (insert (b, true) (Z.image fun u => (u, false))) := by
  have hbZ' : b ∉ Z := fun h => hbZ (Finset.mem_insert_of_mem h)
  have hrest : ∀ l ∈ C, l ≠ (z, false) →
      l ∈ insert (a, false) (insert (b, true) (Z.image fun u => (u, false))) := by
    intro l hl hne
    have := hsub hl
    simp only [Finset.mem_insert, Finset.mem_image] at this ⊢
    rcases this with h | h | ⟨u, hu, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases hu with rfl | hu
      · exact absurd rfl hne
      · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
  have hEr : C.erase (z, false) ⊆ insert (a, false) (insert (b, true) (Z.image fun u => (u, false))) := by
    intro l hl
    rw [Finset.mem_erase] at hl
    exact hrest l hl.2 hl.1
  rcases hg with haz | h0 | ha | hz | haz2
  · subst haz
    right; refine ⟨C, hC, ?_⟩
    intro l hl
    by_cases hne : l = (a, false)
    · subst hne; simp
    · exact hrest l hl hne
  · left; exact Or.inr (Or.inl h0)
  · left; exact Or.inr (Or.inr (Or.inl ha))
  · by_cases hzC : (z, false) ∈ C
    · right
      have hD : ({(z, true)} : Cl).erase (z, true) ∪ C.erase (z, false) = C.erase (z, false) := by simp
      obtain ⟨hnt, hc⟩ := subQ_ok hab hbZ' hZc hEr
      exact ⟨_, resolve hR hz hC (by simp) hzC hD hnt hc, hEr⟩
    · right; refine ⟨C, hC, fun l hl => hrest l hl (fun h => hzC (h ▸ hl))⟩
  · by_cases hzC : (z, false) ∈ C
    · right
      have hD : ({(a, false), (z, true)} : Cl).erase (z, true) ∪ C.erase (z, false) =
          insert (a, false) (C.erase (z, false)) := by
        rw [Finset.erase_insert_of_ne (by simp), Finset.erase_singleton]
        ext l; simp
      have hS : insert (a, false) (C.erase (z, false)) ⊆
          insert (a, false) (insert (b, true) (Z.image fun u => (u, false))) := by
        intro l hl
        rw [Finset.mem_insert] at hl
        rcases hl with rfl | hl
        · simp
        · exact hEr hl
      obtain ⟨hnt, hc⟩ := subQ_ok hab hbZ' hZc hS
      exact ⟨_, resolve hR haz2 hC (by simp) hzC hD hnt hc, hS⟩
    · right; refine ⟨C, hC, fun l hl => hrest l hl (fun h => hzC (h ▸ hl))⟩

theorem iterQ {R : Cl → Prop} (hR : Res R) {a b : ℕ} (hab : a ≠ b) :
    ∀ (Z : Finset ℕ), Z.card ≤ 2 → b ∉ Z → (∀ z ∈ Z, Good R a z) → ∀ C : Cl, R C →
      C ⊆ insert (a, false) (insert (b, true) (Z.image fun u => (u, false))) → Good R a b := by
  intro Z
  induction Z using Finset.induction_on with
  | empty =>
    intro _ _ _ C hC hs
    apply good_of_sub hC
    simpa using hs
  | insert z Z hzZ ih =>
    intro hc hb hg C hC hs
    rw [Finset.card_insert_of_notMem hzZ] at hc
    rcases stepQ hR hab hb (by omega) hC hs (hg _ (Finset.mem_insert_self _ _)) with h | ⟨C', hC', hs'⟩
    · exact h
    · exact ih (by omega) (fun h => hb (Finset.mem_insert_of_mem h))
        (fun y hy => hg y (Finset.mem_insert_of_mem hy)) C' hC' hs'

theorem ruleQ {R : Cl → Prop} (hR : Res R) (L : List ℕ) {a b : ℕ}
    (hB : R (insert (b, true) (L.toFinset.image fun y => (y, false))))
    (hlen : L.length ≤ 2) (h : ∀ z ∈ L, Good R a z) : Good R a b := by
  by_cases hab : a = b
  · exact Or.inl hab
  by_cases hbb : b ∈ L
  · exact h b hbb
  exact iterQ hR hab L.toFinset (le_trans (List.toFinset_card_le _) hlen) (by simpa using hbb)
    (by simpa using h) _ hB (Finset.subset_insert _ _)

theorem final {R : Cl → Prop} (hR : Res R) {s t : ℕ} (hs : R {(s, true)}) (ht : R {(t, false)})
    (hg : Good R s t) : R ∅ := by
  have nt : ∀ y : ℕ, (y, true) ∈ (∅ : Cl) → (y, false) ∈ (∅ : Cl) → False := by simp
  rcases hg with rfl | h0 | h1 | h2 | h3
  · exact resolve hR (x := s) hs ht (by simp) (by simp) (by simp) nt (by simp)
  · exact h0
  · exact resolve hR (x := s) hs h1 (by simp) (by simp) (by simp) nt (by simp)
  · exact resolve hR (x := t) h2 ht (by simp) (by simp) (by simp) nt (by simp)
  · have h4 : R {(t, true)} :=
      resolve hR (x := s) hs h3 (by simp) (by simp)
        (by rw [Finset.erase_singleton, Finset.erase_insert (by simp)]; simp) (by simp) (by simp)
    exact resolve hR (x := t) h4 ht (by simp) (by simp) (by simp) nt (by simp)

def phi (n s t : ℕ) (rk : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v = s ∨ v = t then 0 else 1 + ((Finset.range n).filter (fun u => u ≠ s ∧ u ≠ t ∧ rk v < rk u)).card

theorem phi_lt {n s t : ℕ} {rk : ℕ → ℕ} {a y : ℕ} (ha : ¬(a = s ∨ a = t)) (hy : y < n)
    (hlt : (y = s ∨ y = t) ∨ (¬(y = s ∨ y = t) ∧ rk a < rk y)) : phi n s t rk y < phi n s t rk a := by
  unfold phi
  rw [if_neg ha]
  rcases hlt with h | ⟨h1, h2⟩
  · rw [if_pos h]; omega
  · rw [if_neg h1]
    have hsub : ((Finset.range n).filter (fun u => u ≠ s ∧ u ≠ t ∧ rk y < rk u)) ⊂
        ((Finset.range n).filter (fun u => u ≠ s ∧ u ≠ t ∧ rk a < rk u)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨y, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]; push_neg at h1; exact ⟨hy, h1.1, h1.2, h2⟩
        · simp
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
        exact ⟨hu.1, hu.2.1, hu.2.2.1, lt_trans h2 hu.2.2.2⟩
    have := Finset.card_lt_card hsub
    omega

theorem claim (N : List (List ℕ)) (s t : ℕ) (rk : ℕ → ℕ)
    (hN : ∀ w, w < N.length → ∀ y, y ∈ N.getD w [] → y < N.length)
    (hrk : ∀ w y : ℕ, y ∈ N.getD w [] → w ≠ s → w ≠ t → y ≠ s → y ≠ t → rk w < rk y)
    (Bad : ℕ → ℕ → Prop)
    (hB : ∀ a b, Bad a b → a ≠ b ∧ a ≠ t ∧ b ≠ s)
    (hBp : ∀ a b, Bad a b → a < N.length → ∃ y ∈ N.getD a [], Bad y b)
    (hBq : ∀ a b, Bad a b → b < N.length → ∃ z ∈ N.getD b [], Bad a z) :
    ∀ m a b, phi N.length s t rk a + phi N.length s t rk b = m → a < N.length → b < N.length →
      Bad a b →
      ∃ T U : Set ℕ, a ∈ T ∧ b ∈ U ∧ s ∈ T ∧ t ∈ U ∧ (∀ v ∈ T, v ∉ U) ∧
        (∀ v ∈ T, v ≠ s → ∃ y ∈ N.getD v [], y ∈ T) ∧
        (∀ v ∈ U, v ≠ t → ∃ z ∈ N.getD v [], z ∈ U) ∧
        (∀ v ∈ T, v = s ∨ v = a ∨ (a ≠ s ∧ a ≠ t ∧ v ≠ t ∧ rk a < rk v)) ∧
        (∀ v ∈ U, v = t ∨ v = b ∨ (b ≠ s ∧ b ≠ t ∧ v ≠ s ∧ rk b < rk v)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a b hm ha hb hab
  obtain ⟨hne, hat, hbs⟩ := hB a b hab
  by_cases h1 : a = s ∧ b = t
  · obtain ⟨rfl, rfl⟩ := h1
    refine ⟨{a}, {b}, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hv'
      rw [Set.mem_singleton_iff] at hv hv'
      exact hne (hv ▸ hv')
    · intro v hv hvs; exact absurd hv hvs
    · intro v hv hvs; exact absurd hv hvs
    · intro v hv; exact Or.inl hv
    · intro v hv; exact Or.inl hv
  by_cases hp : a ≠ s ∧ (b = t ∨ rk a ≤ rk b)
  ·
    obtain ⟨y, hyN, hyb⟩ := hBp a b hab ha
    have hyl : y < N.length := hN a ha y hyN
    obtain ⟨-, hyt, -⟩ := hB y b hyb
    have hlt : phi N.length s t rk y < phi N.length s t rk a := by
      apply phi_lt (by tauto) hyl
      by_cases hys : y = s
      · exact Or.inl (Or.inl hys)
      · exact Or.inr ⟨by tauto, hrk a y hyN hp.1 hat hys hyt⟩
    obtain ⟨T, U, hyT, hbU, hsT, htU, hdis, hTc, hUc, hTi, hUi⟩ :=
      ih _ (by omega) y b rfl hyl hb hyb
    refine ⟨insert a T, U, Set.mem_insert _ _, hbU, Set.mem_insert_of_mem _ hsT, htU, ?_, ?_, hUc, ?_, hUi⟩
    · intro v hv hvU
      rcases hv with hv | hv
      · subst hv
        rcases hUi v hvU with h | h | ⟨-, h3, -, h5⟩
        · exact hat h
        · exact hne h
        · rcases hp.2 with h6 | h6
          · exact h3 h6
          · omega
      · exact hdis v hv hvU
    · intro v hv hvs
      rcases hv with hv | hv
      · subst hv; exact ⟨y, hyN, Set.mem_insert_of_mem _ hyT⟩
      · obtain ⟨z, hz, hzT⟩ := hTc v hv hvs; exact ⟨z, hz, Set.mem_insert_of_mem _ hzT⟩
    · intro v hv
      rcases hv with hv | hv
      · exact Or.inr (Or.inl hv)
      · rcases hTi v hv with h | h | ⟨h2, h3, h4, h5⟩
        · exact Or.inl h
        · subst h
          by_cases hys : v = s
          · exact Or.inl hys
          · exact Or.inr (Or.inr ⟨hp.1, hat, hyt, hrk a v hyN hp.1 hat hys hyt⟩)
        · exact Or.inr (Or.inr ⟨hp.1, hat, h4, lt_trans (hrk a y hyN hp.1 hat h2 h3) h5⟩)
  ·
    have hbt : b ≠ t := by
      intro hbt; apply h1; refine ⟨?_, hbt⟩; by_contra has; exact hp ⟨has, Or.inl hbt⟩
    have hq : a = s ∨ rk b < rk a := by
      by_cases has : a = s
      · exact Or.inl has
      · right; by_contra hc; exact hp ⟨has, Or.inr (by omega)⟩
    obtain ⟨z, hzN, haz⟩ := hBq a b hab hb
    have hzl : z < N.length := hN b hb z hzN
    obtain ⟨-, -, hzs⟩ := hB a z haz
    have hlt : phi N.length s t rk z < phi N.length s t rk b := by
      apply phi_lt (by tauto) hzl
      by_cases hzt : z = t
      · exact Or.inl (Or.inr hzt)
      · exact Or.inr ⟨by tauto, hrk b z hzN hbs hbt hzs hzt⟩
    obtain ⟨T, U, haT, hzU, hsT, htU, hdis, hTc, hUc, hTi, hUi⟩ :=
      ih _ (by omega) a z rfl ha hzl haz
    refine ⟨T, insert b U, haT, Set.mem_insert _ _, hsT, Set.mem_insert_of_mem _ htU, ?_, hTc, ?_, hTi, ?_⟩
    · intro v hv hvU
      rcases hvU with hvU | hvU
      · subst hvU
        rcases hTi v hv with h | h | ⟨h2, -, -, h5⟩
        · exact hbs h
        · exact hne h.symm
        · rcases hq with h6 | h6
          · exact h2 h6
          · omega
      · exact hdis v hv hvU
    · intro v hv hvt
      rcases hv with hv | hv
      · subst hv; exact ⟨z, hzN, Set.mem_insert_of_mem _ hzU⟩
      · obtain ⟨w, hw, hwU⟩ := hUc v hv hvt; exact ⟨w, hw, Set.mem_insert_of_mem _ hwU⟩
    · intro v hv
      rcases hv with hv | hv
      · exact Or.inr (Or.inl hv)
      · rcases hUi v hv with h | h | ⟨h2, h3, h4, h5⟩
        · exact Or.inl h
        · subst h
          by_cases hzt : v = t
          · exact Or.inl hzt
          · exact Or.inr (Or.inr ⟨hbs, hbt, hzs, hrk b v hzN hbs hbt hzs hzt⟩)
        · exact Or.inr (Or.inr ⟨hbs, hbt, h4, lt_trans (hrk b z hzN hbs hbt h2 h3) h5⟩)

theorem walk_of_closed (N : List (List ℕ)) (T : Set ℕ) (hT : ∀ v ∈ T, ∃ y ∈ N.getD v [], y ∈ T)
    (v0 : ℕ) (h0 : v0 ∈ T) :
    ∃ p : ℕ → ℕ, p 0 = v0 ∧ ∀ i, p (i + 1) ∈ N.getD (p i) [] ∧ p i ∈ T := by
  classical
  let f : ℕ → ℕ := fun v => if h : v ∈ T then Classical.choose (hT v h) else v
  have hf : ∀ v ∈ T, f v ∈ N.getD v [] ∧ f v ∈ T := by
    intro v hv
    simp only [f, dif_pos hv]
    exact Classical.choose_spec (hT v hv)
  have hp : ∀ i, f^[i] v0 ∈ T := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).2
  refine ⟨fun i => f^[i] v0, rfl, fun i => ⟨?_, hp i⟩⟩
  show f^[i + 1] v0 ∈ _
  rw [Function.iterate_succ_apply']
  exact (hf _ (hp i)).1

end PEqualNP.Outside.L_lib_28374

theorem PEqualNP.Outside.L_lib_28374 : let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := (fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C)
let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := (fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool))))
(∀ (N : List (List ℕ)) (s t : ℕ) (rk : ℕ → ℕ),
  (∀ w : ℕ, w < N.length →
     (N.getD w [] ≠ [] ∧ (N.getD w []).length ≤ 2 ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length)) →
  s < N.length → t < N.length →
  (∀ w y : ℕ, y ∈ N.getD w [] → w ≠ s → w ≠ t → y ≠ s → y ≠ t → rk w < rk y) →
  ((¬ (∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) ↔
   Der (Cls N s t) 3 ∅)) := by
  intro Der Cls N s t rk hN hs ht hrk
  have hNl : ∀ w, w < N.length → ∀ y, y ∈ N.getD w [] → y < N.length := fun w hw => (hN w hw).2.2
  constructor
  · intro hno
    dsimp only [Der]
    intro R hF hres
    have hR : PEqualNP.Outside.L_lib_28374.Res R := hres
    have hsU : R {(s, true)} := hF _ (by simp [Cls])
    have htU : R {(t, false)} := hF _ (by simp [Cls])
    have hA : ∀ w, w < N.length →
        R (insert (w, false) ((N.getD w []).toFinset.image fun y => (y, true))) := by
      intro w hw; apply hF
      simp only [Cls, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
    have hB : ∀ w, w < N.length →
        R (insert (w, true) ((N.getD w []).toFinset.image fun y => (y, false))) := by
      intro w hw; apply hF
      simp only [Cls, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨w, hw, rfl⟩
    by_contra h0
    have hgood : ¬ PEqualNP.Outside.L_lib_28374.Good R s t := fun hg => h0 (PEqualNP.Outside.L_lib_28374.final hR hsU htU hg)
    have hB1 : ∀ a b, ¬ PEqualNP.Outside.L_lib_28374.Good R a b → a ≠ b ∧ a ≠ t ∧ b ≠ s := by
      intro a b h
      refine ⟨fun e => h (Or.inl e), fun e => h ?_, fun e => h ?_⟩
      · subst e; exact Or.inr (Or.inr (Or.inl htU))
      · subst e; exact Or.inr (Or.inr (Or.inr (Or.inl hsU)))
    have hBp : ∀ a b, ¬ PEqualNP.Outside.L_lib_28374.Good R a b → a < N.length → ∃ y ∈ N.getD a [], ¬ PEqualNP.Outside.L_lib_28374.Good R y b := by
      intro a b h ha
      by_contra hc
      apply h
      exact PEqualNP.Outside.L_lib_28374.ruleP hR _ (hA a ha) (hN a ha).2.1 (fun y hy => by
        by_contra hy'; exact hc ⟨y, hy, hy'⟩)
    have hBq : ∀ a b, ¬ PEqualNP.Outside.L_lib_28374.Good R a b → b < N.length → ∃ z ∈ N.getD b [], ¬ PEqualNP.Outside.L_lib_28374.Good R a z := by
      intro a b h hb
      by_contra hc
      apply h
      exact PEqualNP.Outside.L_lib_28374.ruleQ hR _ (hB b hb) (hN b hb).2.1 (fun z hz => by
        by_contra hz'; exact hc ⟨z, hz, hz'⟩)
    obtain ⟨y, hyN, hyt⟩ := hBp s t hgood hs
    obtain ⟨z, hzN, hyz⟩ := hBq y t hyt ht
    obtain ⟨T, U, hyT, hzU, hsT, htU', hdis, hTc, hUc, hTi, hUi⟩ :=
      PEqualNP.Outside.L_lib_28374.claim N s t rk hNl hrk (fun a b => ¬ PEqualNP.Outside.L_lib_28374.Good R a b) hB1 hBp hBq _ y z rfl
        (hNl s hs y hyN) (hNl t ht z hzN) hyz
    have hst : s ≠ t := (hB1 s t hgood).1
    have hyt' : y ≠ t := (hB1 y z hyz).2.1
    have hzs : z ≠ s := (hB1 y z hyz).2.2
    have hTc' : ∀ v ∈ insert s T, ∃ w ∈ N.getD v [], w ∈ insert s T := by
      intro v hv
      by_cases hvs : v = s
      · subst hvs; exact ⟨y, hyN, Set.mem_insert_of_mem _ hyT⟩
      · rcases hv with hv | hv
        · exact absurd hv hvs
        · obtain ⟨w, hw, hwT⟩ := hTc v hv hvs; exact ⟨w, hw, Set.mem_insert_of_mem _ hwT⟩
    have hUc' : ∀ v ∈ insert t U, ∃ w ∈ N.getD v [], w ∈ insert t U := by
      intro v hv
      by_cases hvt : v = t
      · subst hvt; exact ⟨z, hzN, Set.mem_insert_of_mem _ hzU⟩
      · rcases hv with hv | hv
        · exact absurd hv hvt
        · obtain ⟨w, hw, hwU⟩ := hUc v hv hvt; exact ⟨w, hw, Set.mem_insert_of_mem _ hwU⟩
    have hdis' : ∀ v ∈ insert s T, v ∉ insert t U := by
      intro v hv hvU
      rcases hv with hv | hv
      · subst hv
        rcases hvU with hvU | hvU
        · exact hst hvU
        · rcases hUi v hvU with h | h | ⟨-, -, h, -⟩
          · exact hst h
          · exact hzs h.symm
          · exact h rfl
      · rcases hvU with hvU | hvU
        · subst hvU
          rcases hTi v hv with h | h | ⟨-, -, h, -⟩
          · exact hst h.symm
          · exact hyt' h.symm
          · exact h rfl
        · exact hdis v hv hvU
    obtain ⟨p, hp0, hp⟩ := PEqualNP.Outside.L_lib_28374.walk_of_closed N (insert s T) hTc' s (Set.mem_insert _ _)
    obtain ⟨q, hq0, hq⟩ := PEqualNP.Outside.L_lib_28374.walk_of_closed N (insert t U) hUc' t (Set.mem_insert _ _)
    exact hno ⟨p, q, hp0, hq0, fun i => ⟨(hp i).1, (hq i).1⟩,
      fun i j e => hdis' (p i) (hp i).2 (e ▸ (hq j).2)⟩
  · rintro hDer ⟨p, q, hp0, hq0, hstep, hdisj⟩
    classical
    let T : Set ℕ := {v | ∃ f : ℕ → ℕ, f 0 = v ∧ (∀ i, f (i + 1) ∈ N.getD (f i) []) ∧ ∀ i j, f i ≠ q j}
    let sat : Finset (ℕ × Bool) → Prop := fun C => ∃ l ∈ C, (l.1 ∈ T ↔ l.2 = true)
    dsimp only [Der] at hDer
    have key := hDer sat ?_ ?_
    · obtain ⟨l, hl, -⟩ := key; simp at hl
    · intro D hD
      simp only [Cls, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at hD
      rcases hD with ((rfl | rfl) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
      · refine ⟨(s, true), by simp, ?_⟩
        simp only [iff_true]
        exact ⟨p, hp0, fun i => (hstep i).1, hdisj⟩
      · refine ⟨(t, false), by simp, ?_⟩
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨f, hf0, -, hfq⟩
        exact hfq 0 0 (by rw [hf0, hq0])
      · by_cases hwT : w ∈ T
        · obtain ⟨f, hf0, hfs, hfq⟩ := hwT
          refine ⟨(f 1, true), ?_, ?_⟩
          · apply Finset.mem_insert_of_mem
            apply Finset.mem_image_of_mem
            rw [List.mem_toFinset, ← hf0]; exact hfs 0
          · simp only [iff_true]
            exact ⟨fun i => f (i + 1), rfl, fun i => hfs (i + 1), fun i j => hfq (i + 1) j⟩
        · exact ⟨(w, false), by simp, by simpa using hwT⟩
      · by_cases hwT : w ∈ T
        · exact ⟨(w, true), by simp, by simpa using hwT⟩
        · by_cases hqw : ∃ j, q j = w
          · obtain ⟨j, hj⟩ := hqw
            refine ⟨(q (j + 1), false), ?_, ?_⟩
            · apply Finset.mem_insert_of_mem
              apply Finset.mem_image_of_mem
              rw [List.mem_toFinset, ← hj]; exact (hstep j).2
            · simp only [Bool.false_eq_true, iff_false]
              rintro ⟨f, hf0, -, hfq⟩
              exact hfq 0 (j + 1) hf0
          · have hex : ∃ y ∈ N.getD w [], y ∉ T := by
              by_contra hc
              push_neg at hc
              obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hN w hw).1
              obtain ⟨f, hf0, hfs, hfq⟩ := hc y hy
              apply hwT
              refine ⟨fun i => Nat.casesOn i w (fun k => f k), rfl, ?_, ?_⟩
              · intro i
                cases i with
                | zero => show f 0 ∈ N.getD w []; rw [hf0]; exact hy
                | succ k => exact hfs k
              · intro i j
                cases i with
                | zero => exact fun e => hqw ⟨j, e.symm⟩
                | succ k => exact hfq k j
            obtain ⟨y, hy, hyT⟩ := hex
            refine ⟨(y, false), ?_, by simpa using hyT⟩
            apply Finset.mem_insert_of_mem
            apply Finset.mem_image_of_mem
            rw [List.mem_toFinset]; exact hy
    · intro C1 C2 x h1 h2 hx1 hx2 _ _
      obtain ⟨l1, hl1, s1⟩ := h1
      obtain ⟨l2, hl2, s2⟩ := h2
      by_cases hxT : x ∈ T
      · have hne : l2 ≠ (x, false) := by
          rintro rfl; simp at s2; exact s2 hxT
        exact ⟨l2, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hl2⟩), s2⟩
      · have hne : l1 ≠ (x, true) := by
          rintro rfl; simp at s1; exact hxT s1
        exact ⟨l1, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hl1⟩), s1⟩
