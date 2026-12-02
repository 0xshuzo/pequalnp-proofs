import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_167.InputBank

open PEqualNP.ProofComplexity

abbrev Row := Fin 5
abbrev Hole := Fin 4
abbrev V := Row × Hole
abbrev C := Clause V
abbrev LiteralSat (a : V → Bool) (l : Literal V) : Prop := a l.1 = l.2

def rowAx (i : Row) (J : Finset Hole) : C := J.image (fun j => ((i, j), true))

def colAx (i k : Row) (j : Hole) : C := {((i, j), false), ((k, j), false)}

theorem colAx_comm (i k : Row) (j : Hole) : colAx i k j = colAx k i j :=
  Finset.pair_comm ((i, j), false) ((k, j), false)

def Collision (I : Finset Row) (J : Finset Hole) (N : C) : Prop :=
  ∃ i ∈ I, ∃ k ∈ I, ∃ j ∈ J, i ≠ k ∧ N = colAx i k j

abbrev Coll (N : C) : Prop := Collision Finset.univ Finset.univ N

def SatOn (a : V → Bool) (A : Finset C) : Prop :=
  ∀ R ∈ A, R ∈ PHP 5 4 → ClauseSat a R

def Absorbs (π : List C) (A : Finset C) : Prop :=
  ∀ a : V → Bool, SatOn a A → ∀ R ∈ π, ClauseSat a R

theorem satResolve {a : V → Bool} {P N R : C} {v : V}
    (hR : R = P.erase (v, true) ∪ N.erase (v, false))
    (hP : ClauseSat a P) (hN : ClauseSat a N) : ClauseSat a R := by
  obtain ⟨p, hp, hpa⟩ := hP
  by_cases h : p = (v, true)
  · subst p
    obtain ⟨n, hn, hna⟩ := hN
    have hn' : n ≠ (v, false) := by
      intro e
      subst n
      change a v = false at hna
      change a v = true at hpa
      simp [hpa] at hna
    refine ⟨n, ?_, hna⟩
    rw [hR]
    exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hn', hn⟩)
  · refine ⟨p, ?_, hpa⟩
    rw [hR]
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hp⟩)

theorem collisionNoPos {N : C} (hN : Coll N) (v : V) : (v, true) ∉ N := by
  obtain ⟨i, _, k, _, j, _, _, rfl⟩ := hN
  simp [colAx]

theorem collisionOther {N : C} {v : V} (hN : Coll N) (hv : (v, false) ∈ N) :
    ∃ u : V, u ≠ v ∧ (u, false) ∈ N := by
  obtain ⟨i, _, k, _, j, _, hik, rfl⟩ := hN
  have hv' : v = (i, j) ∨ v = (k, j) := by simpa [colAx] using hv
  rcases hv' with rfl | rfl
  · exact ⟨(k, j), fun e => hik (congrArg Prod.fst e).symm, by simp [colAx]⟩
  · exact ⟨(i, j), fun e => hik (congrArg Prod.fst e), by simp [colAx]⟩

theorem collisionNonempty {N : C} (hN : Coll N) : N ≠ ∅ := by
  obtain ⟨i, _, k, _, j, _, _, rfl⟩ := hN
  simp [colAx]

theorem col_same_hole {N : C} {v u : V} (hN : Coll N)
    (hv : (v, false) ∈ N) (hu : (u, false) ∈ N) : v.2 = u.2 := by
  obtain ⟨i, _, k, _, j, _, _, rfl⟩ := hN
  have hv' : v = (i, j) ∨ v = (k, j) := by simpa [colAx] using hv
  have hu' : u = (i, j) ∨ u = (k, j) := by simpa [colAx] using hu
  rcases hv' with rfl | rfl <;> rcases hu' with rfl | rfl <;> rfl

theorem col_eq_colAx {N : C} {v u : V} (hN : Coll N)
    (hv : (v, false) ∈ N) (hu : (u, false) ∈ N) (huv : u ≠ v) :
    v.1 ≠ u.1 ∧ v.2 = u.2 ∧ N = colAx v.1 u.1 u.2 := by
  obtain ⟨i, _, k, _, j, _, hik, rfl⟩ := hN
  have hv' : v = (i, j) ∨ v = (k, j) := by simpa [colAx] using hv
  have hu' : u = (i, j) ∨ u = (k, j) := by simpa [colAx] using hu
  rcases hv' with rfl | rfl <;> rcases hu' with rfl | rfl
  · exact (huv rfl).elim
  · exact ⟨hik, rfl, rfl⟩
  · exact ⟨hik.symm, rfl, colAx_comm i k j⟩
  · exact (huv rfl).elim

theorem negLeft {v : V} {P N R : C}
    (hR : R = P.erase (v, true) ∪ N.erase (v, false)) {u : V} (hu : (u, false) ∈ P) :
    (u, false) ∈ R := by
  rw [hR]
  exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, hu⟩)

theorem negRight {v : V} {P N R : C}
    (hR : R = P.erase (v, true) ∪ N.erase (v, false)) {u : V} (hu : (u, false) ∈ N)
    (hne : u ≠ v) : (u, false) ∈ R := by
  rw [hR]
  exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simpa using hne, hu⟩)

theorem collisionPHP {B : C} (hB : Coll B) : B ∈ PHP 5 4 := by
  obtain ⟨i, _, k, _, j, _, hik, rfl⟩ := hB
  exact Or.inr ⟨i, k, j, hik, rfl⟩

theorem emptyUnsat (a : V → Bool) : ¬ ClauseSat a (∅ : C) := by
  rintro ⟨l, hl, _⟩
  simp at hl

theorem indispensablePHP {B : C} : B ∈ PHP 5 4 ↔
    (∃ r : Row, B = rowAx r Finset.univ) ∨ Collision Finset.univ Finset.univ B := by
  change ((∃ r : Row, B = rowAx r Finset.univ) ∨
    (∃ i k : Row, ∃ j : Hole, i ≠ k ∧ B = colAx i k j)) ↔ _
  constructor
  · rintro (hr | ⟨i, k, j, hik, he⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨i, Finset.mem_univ _, k, Finset.mem_univ _, j, Finset.mem_univ _, hik, he⟩
  · rintro (hr | ⟨i, _, k, _, j, _, hik, he⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨i, k, j, hik, he⟩

theorem indispensableSatRow {a : V → Bool} {J : Finset Hole} {r : Row} {j : Hole}
    (hj : j ∈ J) (h : a (r, j) = true) : ClauseSat a (rowAx r J) :=
  ⟨((r, j), true), Finset.mem_image.mpr ⟨j, hj, rfl⟩, h⟩

theorem indispensableSatCol {a : V → Bool} {r s : Row} {j : Hole}
    (h : ¬ (a (r, j) = true ∧ a (s, j) = true)) : ClauseSat a (colAx r s j) := by
  by_cases hr : a (r, j) = true
  · by_cases hs : a (s, j) = true
    · exact (h ⟨hr, hs⟩).elim
    · exact ⟨((s, j), false), by simp [colAx], Bool.eq_false_iff.mpr hs⟩
  · exact ⟨((r, j), false), by simp [colAx], Bool.eq_false_iff.mpr hr⟩

def ValidMatch (i k : Row) (j : Hole) (f : Row → Hole) : Prop :=
  (∀ r, r ≠ i → r ≠ k → f r ≠ j) ∧
  (∀ r₁ r₂, r₁ ≠ i → r₁ ≠ k → r₂ ≠ i → r₂ ≠ k → f r₁ = f r₂ → r₁ = r₂)

def validMatchB (i k : Row) (j : Hole) (f : Row → Hole) : Bool :=
  ((List.finRange 5).all fun r => decide (r = i) || decide (r = k) || decide (f r ≠ j)) &&
  ((List.finRange 5).all fun r₁ => (List.finRange 5).all fun r₂ =>
    decide (r₁ = i) || decide (r₁ = k) || decide (r₂ = i) || decide (r₂ = k) ||
    decide (f r₁ ≠ f r₂) || decide (r₁ = r₂))

theorem validMatch_of_bool {i k : Row} {j : Hole} {f : Row → Hole}
    (h : validMatchB i k j f = true) : ValidMatch i k j f := by
  unfold validMatchB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · intro r hri hrk
    rcases h.1 r with (h1 | h2) | h3
    · exact (hri h1).elim
    · exact (hrk h2).elim
    · exact h3
  · intro r₁ r₂ h1i h1k h2i h2k heq
    rcases h.2 r₁ r₂ with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · exact (h1i h1).elim
    · exact (h1k h2).elim
    · exact (h2i h3).elim
    · exact (h2k h4).elim
    · exact (h5 heq).elim
    · exact h6

def colModel (i k : Row) (j : Hole) (f : Row → Hole) : V → Bool :=
  fun w => if w.1 = i ∨ w.1 = k then decide (w.2 = j) else decide (f w.1 = w.2)

theorem colModel_unsat {i k : Row} {j : Hole} {f : Row → Hole} :
    ¬ ClauseSat (colModel i k j f) (colAx i k j) := by
  rintro ⟨l, hl, hal⟩
  simp only [colAx, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl <;> simp [colModel] at hal

theorem colModel_sat_other {i k : Row} {j : Hole} {f : Row → Hole}
    (hf : ValidMatch i k j f) :
    ∀ D ∈ PHP 5 4, D ≠ colAx i k j → ClauseSat (colModel i k j f) D := by
  intro D hD hne
  rcases indispensablePHP.mp hD with ⟨r, rfl⟩ | ⟨r, _, s, _, q, _, hrs, rfl⟩
  · by_cases h : r = i ∨ r = k
    · exact indispensableSatRow (Finset.mem_univ j) (by simp [colModel, h])
    · exact indispensableSatRow (Finset.mem_univ (f r)) (by simp [colModel, h])
  · apply indispensableSatCol
    rintro ⟨hr, hs⟩
    by_cases hri : r = i ∨ r = k <;> by_cases hsi : s = i ∨ s = k
    · simp only [colModel, hri, hsi, ↓reduceIte, decide_eq_true_eq] at hr hs
      subst hr
      apply hne
      rcases hri with hri' | hri' <;> rcases hsi with hsi' | hsi'
      · exact (hrs (hri'.trans hsi'.symm)).elim
      · rw [hri', hsi']
      · rw [hri', hsi']; exact colAx_comm k i q
      · exact (hrs (hri'.trans hsi'.symm)).elim
    · simp only [colModel, hri, hsi, ↓reduceIte, decide_eq_true_eq] at hr hs
      push Not at hsi
      exact hf.1 s hsi.1 hsi.2 (hs.trans hr)
    · simp only [colModel, hri, hsi, ↓reduceIte, decide_eq_true_eq] at hr hs
      push Not at hri
      exact hf.1 r hri.1 hri.2 (hr.trans hs)
    · simp only [colModel, hri, hsi, ↓reduceIte, decide_eq_true_eq] at hr hs
      push Not at hri hsi
      exact hrs (hf.2 r s hri.1 hri.2 hsi.1 hsi.2 (hr.trans hs.symm))

theorem colModel_sat_rows {i k : Row} {j : Hole} {f : Row → Hole}
    (_hf : ValidMatch i k j f) :
    ∀ D ∈ PHP 5 4, ¬ Coll D → ClauseSat (colModel i k j f) D := by
  intro D hD hnc
  rcases indispensablePHP.mp hD with ⟨r, rfl⟩ | hc
  · by_cases h : r = i ∨ r = k
    · exact indispensableSatRow (Finset.mem_univ j) (by simp [colModel, h])
    · exact indispensableSatRow (Finset.mem_univ (f r)) (by simp [colModel, h])
  · exact (hnc hc).elim

theorem colModel_sat_cols {i k : Row} {j : Hole} {f : Row → Hole}
    (hf : ValidMatch i k j f) :
    ∀ D, Coll D → D ≠ colAx i k j → ClauseSat (colModel i k j f) D :=
  fun D hD hne => colModel_sat_other hf D (collisionPHP hD) hne

theorem exists_validMatch (i k : Row) (hik : i ≠ k) (j : Hole) :
    ∃ f : Row → Hole, ValidMatch i k j f := by
  have hkm : k ∈ (Finset.univ : Finset Row).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ _⟩
  have hc : (((Finset.univ : Finset Row).erase i).erase k).card =
      ((Finset.univ : Finset Hole).erase j).card := by
    rw [Finset.card_erase_of_mem hkm, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_erase_of_mem (Finset.mem_univ j)]; decide +kernel
  let e : ↥(((Finset.univ : Finset Row).erase i).erase k) ≃
      ↥((Finset.univ : Finset Hole).erase j) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc)
  refine ⟨fun r => if hr : r ∈ ((Finset.univ : Finset Row).erase i).erase k
      then (e ⟨r, hr⟩).1 else 0, ?_, ?_⟩
  · intro r hri hrk
    have hr : r ∈ ((Finset.univ : Finset Row).erase i).erase k :=
      Finset.mem_erase.mpr ⟨hrk, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ _⟩⟩
    simp only [hr, ↓reduceDIte]
    exact (Finset.mem_erase.mp (e ⟨r, hr⟩).2).1
  · intro r₁ r₂ hr₁i hr₁k hr₂i hr₂k heq
    have hr₁ : r₁ ∈ ((Finset.univ : Finset Row).erase i).erase k :=
      Finset.mem_erase.mpr ⟨hr₁k, Finset.mem_erase.mpr ⟨hr₁i, Finset.mem_univ _⟩⟩
    have hr₂ : r₂ ∈ ((Finset.univ : Finset Row).erase i).erase k :=
      Finset.mem_erase.mpr ⟨hr₂k, Finset.mem_erase.mpr ⟨hr₂i, Finset.mem_univ _⟩⟩
    simp only [hr₁, hr₂, ↓reduceDIte] at heq
    exact congrArg Subtype.val (e.injective (Subtype.ext heq))

theorem exists_validMatch_map (i k r₀ : Row) (hik : i ≠ k) (hri : r₀ ≠ i) (hrk : r₀ ≠ k)
    (j q₀ : Hole) (hqj : q₀ ≠ j) :
    ∃ f : Row → Hole, ValidMatch i k j f ∧ f r₀ = q₀ := by
  let A : Finset Row := (((Finset.univ : Finset Row).erase i).erase k).erase r₀
  let B : Finset Hole := ((Finset.univ : Finset Hole).erase j).erase q₀
  have hkm : k ∈ (Finset.univ : Finset Row).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ _⟩
  have hrm : r₀ ∈ ((Finset.univ : Finset Row).erase i).erase k :=
    Finset.mem_erase.mpr ⟨hrk, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ _⟩⟩
  have hqm : q₀ ∈ (Finset.univ : Finset Hole).erase j :=
    Finset.mem_erase.mpr ⟨hqj, Finset.mem_univ _⟩
  have hc : A.card = B.card := by
    dsimp only [A, B]
    rw [Finset.card_erase_of_mem hrm, Finset.card_erase_of_mem hkm,
      Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_erase_of_mem hqm, Finset.card_erase_of_mem (Finset.mem_univ j)]
    decide +kernel
  let e : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc)
  let f : Row → Hole := fun r =>
    if r = r₀ then q₀ else if hr : r ∈ A then (e ⟨r, hr⟩).1 else 0
  refine ⟨f, ⟨?_, ?_⟩, by simp [f]⟩
  · intro r hri' hrk'
    by_cases hr0 : r = r₀
    · simp [f, hr0, hqj]
    · have hrA : r ∈ A := Finset.mem_erase.mpr
        ⟨hr0, Finset.mem_erase.mpr ⟨hrk', Finset.mem_erase.mpr ⟨hri', Finset.mem_univ _⟩⟩⟩
      simp only [f, hr0, hrA, ↓reduceIte, ↓reduceDIte]
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (e ⟨r, hrA⟩).2).2).1
  · intro r₁ r₂ hr₁i hr₁k hr₂i hr₂k heq
    by_cases h1 : r₁ = r₀ <;> by_cases h2 : r₂ = r₀
    · exact h1.trans h2.symm
    · have hr₂A : r₂ ∈ A := Finset.mem_erase.mpr
        ⟨h2, Finset.mem_erase.mpr ⟨hr₂k, Finset.mem_erase.mpr ⟨hr₂i, Finset.mem_univ _⟩⟩⟩
      simp only [f, h1, h2, hr₂A, ↓reduceIte, ↓reduceDIte] at heq
      exact ((Finset.mem_erase.mp (e ⟨r₂, hr₂A⟩).2).1 heq.symm).elim
    · have hr₁A : r₁ ∈ A := Finset.mem_erase.mpr
        ⟨h1, Finset.mem_erase.mpr ⟨hr₁k, Finset.mem_erase.mpr ⟨hr₁i, Finset.mem_univ _⟩⟩⟩
      simp only [f, h1, h2, hr₁A, ↓reduceIte, ↓reduceDIte] at heq
      exact ((Finset.mem_erase.mp (e ⟨r₁, hr₁A⟩).2).1 heq).elim
    · have hr₁A : r₁ ∈ A := Finset.mem_erase.mpr
        ⟨h1, Finset.mem_erase.mpr ⟨hr₁k, Finset.mem_erase.mpr ⟨hr₁i, Finset.mem_univ _⟩⟩⟩
      have hr₂A : r₂ ∈ A := Finset.mem_erase.mpr
        ⟨h2, Finset.mem_erase.mpr ⟨hr₂k, Finset.mem_erase.mpr ⟨hr₂i, Finset.mem_univ _⟩⟩⟩
      simp only [f, h1, h2, hr₁A, hr₂A, ↓reduceIte, ↓reduceDIte] at heq
      exact congrArg Subtype.val (e.injective (Subtype.ext heq))

theorem exists_validMatch_avoid (i k r₀ : Row) (hik : i ≠ k) (hri : r₀ ≠ i) (hrk : r₀ ≠ k)
    (j q₀ : Hole) : ∃ f : Row → Hole, ValidMatch i k j f ∧ f r₀ ≠ q₀ := by
  have hne : (((Finset.univ : Finset Hole).erase j).erase q₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hc : (((Finset.univ : Finset Hole).erase j).erase q₀).card = 0 := by simp [he]
    have h1 : ((Finset.univ : Finset Hole).erase j).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; decide +kernel
    have h2 : (((Finset.univ : Finset Hole).erase j).erase q₀).card ≥ 2 := by
      have := Finset.card_erase_le (a := q₀) (s := (Finset.univ : Finset Hole).erase j)
      by_cases hqm : q₀ ∈ (Finset.univ : Finset Hole).erase j
      · rw [Finset.card_erase_of_mem hqm, h1]
      · rw [Finset.erase_eq_of_notMem hqm, h1]; omega
    omega
  obtain ⟨q₁, hq₁⟩ := hne
  have hq₁q₀ : q₁ ≠ q₀ := (Finset.mem_erase.mp hq₁).1
  have hq₁j : q₁ ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₁).2).1
  obtain ⟨f, hf, hfr⟩ := exists_validMatch_map i k r₀ hik hri hrk j q₁ hq₁j
  exact ⟨f, hf, hfr.symm ▸ hq₁q₀⟩

theorem indispensableRowModel (i : Row) :
    ∃ a : V → Bool, ¬ ClauseSat a (rowAx i Finset.univ) ∧
      ∀ R ∈ PHP 5 4, R ≠ rowAx i Finset.univ → ClauseSat a R := by
  have hc : ((Finset.univ : Finset Row).erase i).card = (Finset.univ : Finset Hole).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; decide +kernel
  let e : ↥((Finset.univ : Finset Row).erase i) ≃ ↥(Finset.univ : Finset Hole) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hc)
  let a : V → Bool := fun w =>
    if hr : w.1 ∈ (Finset.univ : Finset Row).erase i then decide ((e ⟨w.1, hr⟩ : Hole) = w.2)
    else false
  refine ⟨a, ?_, ?_⟩
  · rintro ⟨l, hl, hal⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
    have hnot : i ∉ (Finset.univ : Finset Row).erase i := Finset.notMem_erase i Finset.univ
    simp only [a, hnot, ↓reduceDIte] at hal
    cases hal
  · intro R hR hne
    rcases indispensablePHP.mp hR with ⟨r, rfl⟩ | ⟨r, _, s, _, j, _, hrs, rfl⟩
    · have hri : r ≠ i := fun he => hne (congrArg (fun r => rowAx r Finset.univ) he)
      have hr : r ∈ (Finset.univ : Finset Row).erase i := Finset.mem_erase.mpr ⟨hri, Finset.mem_univ _⟩
      exact indispensableSatRow (Finset.mem_univ (e ⟨r, hr⟩).1) (by simp only [a, hr, ↓reduceDIte, decide_true])
    · apply indispensableSatCol
      rintro ⟨hr, hs⟩
      by_cases hri : r ∈ (Finset.univ : Finset Row).erase i <;>
        by_cases hsi : s ∈ (Finset.univ : Finset Row).erase i
      · simp only [a, hri, hsi, ↓reduceDIte, decide_eq_true_eq] at hr hs
        exact hrs (congrArg Subtype.val (e.injective (Subtype.ext (hr.trans hs.symm))))
      · simp only [a, hsi, ↓reduceDIte] at hs; cases hs
      · simp only [a, hri, ↓reduceDIte] at hr; cases hr
      · simp only [a, hri, ↓reduceDIte] at hr; cases hr

theorem critical {B : C} (hB : B ∈ PHP 5 4) :
    ∃ a : V → Bool, ¬ ClauseSat a B ∧ ∀ D ∈ PHP 5 4, D ≠ B → ClauseSat a D := by
  rcases indispensablePHP.mp hB with ⟨i, rfl⟩ | ⟨i, _, k, _, j, _, hik, rfl⟩
  · exact indispensableRowModel i
  · obtain ⟨f, hf⟩ := exists_validMatch i k hik j
    exact ⟨colModel i k j f, colModel_unsat, colModel_sat_other hf⟩

def holeColBank (j : Hole) : Finset C :=
  ((Finset.univ : Finset (Row × Row)).filter (fun p => p.1 < p.2)).image
    (fun p => colAx p.1 p.2 j)

theorem mem_holeColBank {j : Hole} {B : C} :
    B ∈ holeColBank j ↔ ∃ i k : Row, i ≠ k ∧ B = colAx i k j := by
  unfold holeColBank
  constructor
  · intro hB
    obtain ⟨⟨i, k⟩, hp, he⟩ := Finset.mem_image.mp hB
    exact ⟨i, k, ne_of_lt (Finset.mem_filter.mp hp).2, he.symm⟩
  · rintro ⟨i, k, hik, rfl⟩
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact Finset.mem_image.mpr ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(k, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        colAx_comm k i j⟩

theorem holeColBank_card (j : Hole) : (holeColBank j).card = 10 := by
  have hinj : Set.InjOn (fun p : Row × Row => colAx p.1 p.2 j)
      (((Finset.univ : Finset (Row × Row)).filter (fun p => p.1 < p.2)) : Set _) := by
    intro ⟨i1, k1⟩ h1 ⟨i2, k2⟩ h2 heq
    dsimp only at heq
    have hlt1 : i1 < k1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
    have hlt2 : i2 < k2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
    have m1 : ((i1, j), false) ∈ colAx i2 k2 j := heq ▸ by simp [colAx]
    have m2 : ((k1, j), false) ∈ colAx i2 k2 j := heq ▸ by simp [colAx]
    simp only [colAx, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true] at m1 m2
    rcases m1 with rfl | rfl <;> rcases m2 with h3 | h3
    · exact (ne_of_lt hlt1 h3.symm).elim
    · rw [h3]
    · rw [h3] at hlt1; exact (lt_asymm hlt1 hlt2).elim
    · exact (ne_of_lt hlt1 h3.symm).elim
  unfold holeColBank
  rw [Finset.card_image_of_injOn hinj]
  decide +kernel

def collisionBank : Finset C :=
  ((Finset.univ : Finset (Row × Row × Hole)).filter (fun p => p.1 < p.2.1)).image
    (fun p => colAx p.1 p.2.1 p.2.2)

theorem mem_collisionBank (B : C) : B ∈ collisionBank ↔ Coll B := by
  unfold collisionBank
  constructor
  · intro hB
    obtain ⟨⟨i, k, j⟩, hp, he⟩ := Finset.mem_image.mp hB
    exact ⟨i, Finset.mem_univ _, k, Finset.mem_univ _, j, Finset.mem_univ _,
      ne_of_lt (Finset.mem_filter.mp hp).2, he.symm⟩
  · rintro ⟨i, _, k, _, j, _, hik, rfl⟩
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact Finset.mem_image.mpr ⟨(i, k, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(k, i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        colAx_comm k i j⟩

theorem collisionBank_card : collisionBank.card = 40 := by
  have hinj : Set.InjOn (fun p : Row × Row × Hole => colAx p.1 p.2.1 p.2.2)
      (((Finset.univ : Finset (Row × Row × Hole)).filter (fun p => p.1 < p.2.1)) : Set _) := by
    intro ⟨i1, k1, j1⟩ h1 ⟨i2, k2, j2⟩ h2 heq
    dsimp only at heq
    have hlt1 : i1 < k1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
    have hlt2 : i2 < k2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
    have m1 : ((i1, j1), false) ∈ colAx i2 k2 j2 := heq ▸ by simp [colAx]
    have m2 : ((k1, j1), false) ∈ colAx i2 k2 j2 := heq ▸ by simp [colAx]
    simp only [colAx, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true] at m1 m2
    rcases m1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases m2 with ⟨h3, _⟩ | ⟨h3, _⟩
    · exact (ne_of_lt hlt1 h3.symm).elim
    · rw [h3]
    · rw [h3] at hlt1; exact (lt_asymm hlt1 hlt2).elim
    · exact (ne_of_lt hlt1 h3.symm).elim
  unfold collisionBank
  rw [Finset.card_image_of_injOn hinj]
  decide +kernel

def axiomBank : Finset C :=
  (Finset.univ.image (fun r : Row => rowAx r Finset.univ)) ∪ collisionBank

theorem mem_axiomBank (B : C) : B ∈ axiomBank ↔ B ∈ PHP 5 4 := by
  rw [indispensablePHP]
  simp only [axiomBank, Finset.mem_union, mem_collisionBank, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro (⟨r, he⟩ | h)
    · exact Or.inl ⟨r, he.symm⟩
    · exact Or.inr h
  · rintro (⟨r, he⟩ | h)
    · exact Or.inl ⟨r, he.symm⟩
    · exact Or.inr h

theorem axiomBank_card : axiomBank.card = 45 := by
  have hdisj : Disjoint (Finset.univ.image (fun r : Row => rowAx r Finset.univ)) collisionBank := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB1
    have hc : Coll (rowAx r Finset.univ) := (mem_collisionBank _).mp hB2
    exact collisionNoPos hc (r, 0) (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  have hrow : (Finset.univ.image (fun r : Row => rowAx r Finset.univ)).card = 5 := by
    have hinj : Function.Injective (fun r : Row => rowAx r Finset.univ) := by
      intro r1 r2 heq
      dsimp only at heq
      have hm : ((r1, (0 : Hole)), true) ∈ rowAx r2 Finset.univ :=
        heq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp hm
      exact (Prod.mk.inj (Prod.mk.inj he).1).1.symm
    rw [Finset.card_image_of_injective _ hinj]
    decide +kernel
  unfold axiomBank
  rw [Finset.card_union_of_disjoint hdisj, hrow, collisionBank_card]

theorem requiredAxioms {π : List C} {A : Finset C} (hs : Absorbs π A)
    (he : (∅ : C) ∈ π) : axiomBank ⊆ A := by
  classical
  intro B hB
  by_contra hm
  obtain ⟨a, _, hrest⟩ := critical ((mem_axiomBank B).mp hB)
  apply emptyUnsat a (hs a ?_ ∅ he)
  intro D hDA hDP
  exact hrest D hDP (fun e => hm (e ▸ hDA))

end PEqualNP.Outside.L_pcx_167.InputBank
-- The input-bank proof above is from the checked L_pcx_162 module at this grant pin.

namespace PEqualNP.Outside.L_pcx_167.FacePacking
open PEqualNP.ProofComplexity

variable {V I : Type} [DecidableEq V] [Fintype I]

def Between (a b z : V → Bool) : Prop := ∀ v, a v = b v → z v = a v

theorem falsifies {a b z : V → Bool} {C : Clause V} (hz : Between a b z)
    (ha : ¬ClauseSat a C) (hb : ¬ClauseSat b C) : ¬ClauseSat z C := by
  rintro ⟨⟨v,s⟩,hv,ev⟩
  change z v = s at ev
  have h1 : a v ≠ s := fun e => ha ⟨(v,s),hv,e⟩
  have h2 : b v ≠ s := fun e => hb ⟨(v,s),hv,e⟩
  have eq : a v = b v := by cases ea : a v <;> cases eb : b v <;> cases s <;> simp_all
  exact h1 ((hz v eq).symm.trans ev)

theorem price {F : Set (Clause V)} (π : List (Clause V))
    (live : (V → Bool) → Prop) (test : I → (V → Bool) → Prop) (board : I → V → Bool)
    (cover : ∀ i, ∃ C ∈ π, ¬ClauseSat (board i) C ∧
       (∀ a, live a → test i a → ClauseSat a C))
    (raw : ∀ i C, C ∈ F → ¬ClauseSat (board i) C →
       ∃ a, live a ∧ test i a ∧ ¬ClauseSat a C)
    (sep : ∀ i j, i ≠ j → ∃ a, live a ∧ Between (board i) (board j) a ∧
       (test i a ∨ test j a)) :
    ∃ bank : Finset (Clause V), bank ⊆ π.toFinset ∧ (∀ C ∈ bank, C ∉ F) ∧
      Fintype.card I ≤ bank.card := by
  classical
  choose pick mem dead sound using cover
  have noRaw (i : I) : pick i ∉ F := by
    intro h
    obtain ⟨a,hl,ht,hn⟩ := raw i _ h (dead i)
    exact hn (sound i a hl ht)
  have inj : Function.Injective pick := by
    intro i j same
    by_contra ne
    obtain ⟨a,hl,hb,ht⟩ := sep i j ne
    have dj : ¬ClauseSat (board j) (pick i) := by simpa only [same] using dead j
    have closed := falsifies hb (dead i) dj
    rcases ht with l|r
    · exact closed (sound i a hl l)
    · exact closed (by simpa only [same] using sound j a hl r)
  refine ⟨Finset.univ.image pick,?_,?_,?_⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact List.mem_toFinset.mpr (mem i)
  · intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact noRaw i
  · simp [Finset.card_image_of_injective _ inj]

end PEqualNP.Outside.L_pcx_167.FacePacking
namespace PEqualNP.Outside.L_pcx_167.FoldPorts
set_option maxRecDepth 32768
set_option maxHeartbeats 0
structure Obs where
  pos : Nat
  neg : Nat
  board : Nat
  deriving Inhabited
def obs : Array Obs := #[⟨2304,32,426048⟩,⟨390,0,26688⟩,⟨0,72,84096⟩,⟨260,512,58112⟩,⟨0,130,131657⟩,⟨0,520,13441⟩,⟨0,288,263299⟩,⟨0,260,264203⟩,⟨0,130,138248⟩,⟨3,256,267272⟩,⟨131,512,659716⟩,⟨325,0,657424⟩,⟨324,512,12312⟩,⟨0,1152,161792⟩,⟨2560,128,134209⟩,⟨0,2052,294923⟩,⟨320,2,131228⟩,⟨386,2048,18452⟩,⟨2627,0,425988⟩,⟨2822,0,297⟩,⟨386,2048,147844⟩,⟨0,520,98948⟩,⟨0,9,66248⟩,⟨0,144,131713⟩,⟨0,2080,352384⟩,⟨3,256,660608⟩,⟨195,0,397440⟩,⟨2627,0,73936⟩,⟨2820,0,26⟩,⟨0,144,149792⟩,⟨0,1040,165152⟩,⟨0,2052,279304⟩,⟨0,2052,299014⟩,⟨0,1152,430592⟩,⟨0,18,147848⟩,⟨0,72,394⟩,⟨321,2048,147592⟩,⟨65,2048,17538⟩,⟨130,2048,31744⟩,⟨577,0,295938⟩,⟨1154,0,280592⟩,⟨0,2304,296962⟩,⟨0,1152,166928⟩,⟨0,2304,289024⟩,⟨0,1040,140417⟩,⟨0,65,3082⟩,⟨3,256,272644⟩,⟨65,2048,150528⟩,⟨2304,32,791168⟩,⟨386,2048,295184⟩,⟨2560,2,10262⟩,⟨2560,128,164432⟩,⟨324,512,565313⟩,⟨2308,0,4354⟩,⟨513,8,8322⟩,⟨130,16,737312⟩,⟨0,36,262298⟩,⟨0,65,3107⟩,⟨0,9,66584⟩,⟨0,9,8325⟩,⟨0,576,34054⟩,⟨0,65,13576⟩,⟨65,2048,281088⟩,⟨0,513,34328⟩,⟨2820,0,786722⟩,⟨321,2048,282664⟩,⟨384,1,124⟩,⟨384,1,83971⟩,⟨2308,0,403712⟩,⟨325,0,528960⟩,⟨256,32,33602⟩,⟨130,16,327724⟩,⟨16,0,34368⟩,⟨321,2048,24720⟩,⟨3202,0,262169⟩,⟨130,2048,214016⟩,⟨513,8,526096⟩,⟨2822,0,787201⟩,⟨1,8,268306⟩,⟨0,260,263209⟩,⟨0,260,329734⟩,⟨0,36,327814⟩,⟨0,36,327752⟩,⟨0,1040,165248⟩,⟨0,18,393256⟩,⟨0,2080,294979⟩,⟨0,2304,296449⟩,⟨0,513,12302⟩,⟨65,2048,300034⟩,⟨321,2048,885248⟩,⟨2560,2,393480⟩,⟨48,0,1160⟩,⟨131,512,123904⟩,⟨130,16,393345⟩,⟨2560,2,164867⟩]
def selector : Array Nat := #[1,1,2,2,4,4,2,2]
def target (w : Nat) : Nat :=
  let t := selector[(w >>> 16) &&& 7]!
  let row (r : Nat) := ((w >>> (4*r)) &&& 7) ||| (if w.testBit (4*r+3) then t else 0)
  row 0 ||| (row 1 <<< 3) ||| (row 2 <<< 6) ||| (row 3 <<< 9)
def sat (p n w : Nat) : Bool := (p &&& w != 0) || (n &&& w != n)
def evaluate (o : Obs) (w : Nat) : Bool := sat o.pos o.neg (target w)
def narrow (w : Nat) : Bool :=
  let row (r : Nat) := (w >>> (4*r)) &&& 15
  let z := ((row 0 &&& row 1) <<< 0) ||| ((row 0 &&& row 2) <<< 4) ||| ((row 0 &&& row 3) <<< 8) ||| ((row 0 &&& row 4) <<< 12) ||| ((row 1 &&& row 2) <<< 16) ||| ((row 1 &&& row 3) <<< 20) ||| ((row 1 &&& row 4) <<< 24) ||| ((row 2 &&& row 3) <<< 28) ||| ((row 2 &&& row 4) <<< 32) ||| ((row 3 &&& row 4) <<< 36)
  (w < 1048576) && (z &&& (z-1) == 0)
def raw : Array (Nat × Nat) := #[(15,0),(240,0),(3840,0),(61440,0),(983040,0),(0,17),(0,257),(0,4097),(0,65537),(0,272),(0,4112),(0,65552),(0,4352),(0,65792),(0,69632),(0,34),(0,514),(0,8194),(0,131074),(0,544),(0,8224),(0,131104),(0,8704),(0,131584),(0,139264),(0,68),(0,1028),(0,16388),(0,262148),(0,1088),(0,16448),(0,262208),(0,17408),(0,263168),(0,278528),(0,136),(0,2056),(0,32776),(0,524296),(0,2176),(0,32896),(0,524416),(0,34816),(0,526336),(0,557056)]
def line (i : Nat) (pairs base : Array Nat) : Bool :=
  let o := obs[i]!
  narrow o.board && !evaluate o o.board &&
    ((List.range i).all fun j =>
      let t := obs[j]!
      let w := pairs[j]!
      narrow w && (((w ^^^ t.board) &&& (w ^^^ o.board)) == 0) &&
        (evaluate t w || evaluate o w)) &&
    ((List.range 45).all fun j =>
      let q := raw[j]!
      let w := base[j]!
      sat q.1 q.2 o.board || (narrow w && evaluate o w && !sat q.1 q.2 w))
def w0 : Array Nat := #[]
def r0 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,264256,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check0 : line 0 w0 r0 = true := by decide +kernel
def w1 : Array Nat := #[16448]
def r1 : Array Nat := #[512,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16450,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check1 : line 1 w1 r1 = true := by decide +kernel
def w2 : Array Nat := #[0,18432]
def r2 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,133248,0,0,0,0,0]
theorem check2 : line 2 w2 r2 = true := by decide +kernel
def w3 : Array Nat := #[32768,24576,16384]
def r3 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8704,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check3 : line 3 w3 r3 = true := by decide +kernel
def w4 : Array Nat := #[131136,64,0,512]
def r4 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131584,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check4 : line 4 w4 r4 = true := by decide +kernel
def w5 : Array Nat := #[0,8192,128,8192,1]
def r5 : Array Nat := #[0,0,0,0,0,0,0,4097,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check5 : line 5 w5 r5 = true := by decide +kernel
def w6 : Array Nat := #[262144,0,128,0,1,1153]
def r6 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,263168,0,0,0,0,0,0,0,0,0,0,0]
theorem check6 : line 6 w6 r6 = true := by decide +kernel
def w7 : Array Nat := #[262144,2048,2048,0,9,1,262147]
def r7 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2056,0,0,0,0,0,0,0,0]
theorem check7 : line 7 w7 r7 = true := by decide +kernel
def w8 : Array Nat := #[131072,2048,2048,0,131080,5120,1024,2056]
def r8 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2056,0,0,0,0,0,0,0,0]
theorem check8 : line 8 w8 r8 = true := by decide +kernel
def w9 : Array Nat := #[262144,0,0,0,8,5120,263168,262152,5128]
def r9 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,263169,0,0,0,0,0,0,0,0,0,0,0]
theorem check9 : line 9 w9 r9 = true := by decide +kernel
def w10 : Array Nat := #[131072,0,0,256,131072,4096,0,0,135168,4096]
def r10 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,4360,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check10 : line 10 w10 r10 = true := by decide +kernel
def w11 : Array Nat := #[131072,2048,2048,0,131072,0,0,2048,133120,0,655360]
def r11 : Array Nat := #[256,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,526336,0]
theorem check11 : line 11 w11 r11 = true := by decide +kernel
def w12 : Array Nat := #[0,8192,0,8192,8,12288,0,8,4104,4104,4104,16]
def r12 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,4116,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check12 : line 12 w12 r12 = true := by decide +kernel
def w13 : Array Nat := #[131072,26624,18432,24576,131072,12288,0,2048,137216,4096,135168,133120,12288]
def r13 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,139264,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check13 : line 13 w13 r13 = true := by decide +kernel
def w14 : Array Nat := #[131136,2112,2048,0,131137,1025,1025,2049,134144,1024,131072,133121,0,133120]
def r14 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1088,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check14 : line 14 w14 r14 = true := by decide +kernel
def w15 : Array Nat := #[294912,0,0,32768,9,1,262147,262155,8,262152,0,0,8,0,1]
def r15 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32776,0,0,0,0,0,0,0]
theorem check15 : line 15 w15 r15 = true := by decide +kernel
def w16 : Array Nat := #[131072,0,128,0,131080,128,128,8,131080,8,131076,131088,24,131072,131072,8]
def r16 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,136,0,0,0,0,0,0,0,0,0]
theorem check16 : line 16 w16 r16 = true := by decide +kernel
def w17 : Array Nat := #[0,18436,18432,16384,0,0,0,2048,2048,0,4,2064,16,18432,2048,0,20]
def r17 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16390,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check17 : line 17 w17 r17 = true := by decide +kernel
def w18 : Array Nat := #[425984,4,0,32768,131072,0,262144,262144,131072,262144,131076,131076,0,131072,131072,294912,131076,4]
def r18 : Array Nat := #[0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,262149,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check18 : line 18 w18 r18 = true := by decide +kernel
def w19 : Array Nat := #[0,16384,0,256,9,1,1,9,8,8,256,1,8,0,1,9,8,0,1]
def r19 : Array Nat := #[0,0,0,2,2,0,259,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check19 : line 19 w19 r19 = true := by decide +kernel
def w20 : Array Nat := #[131072,16388,16512,16640,131072,128,128,0,131072,0,131332,131072,0,147456,131072,0,131204,149508,131076,256]
def r20 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16390,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check20 : line 20 w20 r20 = true := by decide +kernel
def w21 : Array Nat := #[32768,0,65664,33280,512,128,128,0,0,0,4,0,0,0,0,32768,132,4,32772,0,132]
def r21 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,163968,0,0,0,0]
theorem check21 : line 21 w21 r21 = true := by decide +kernel
def w22 : Array Nat := #[64,64,65664,512,584,128,128,8,8,8,0,0,8,0,64,8,136,0,0,8,128,66176]
def r22 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131208,0,0,0,0,0,0,0,0,0]
theorem check22 : line 22 w22 r22 = true := by decide +kernel
def w23 : Array Nat := #[131072,0,128,512,131585,129,129,1,131072,0,131072,131072,0,131072,131073,1,131200,0,131072,1,131200,640,640]
def r23 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131584,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check23 : line 23 w23 r23 = true := by decide +kernel
def w24 : Array Nat := #[262144,24576,82048,24576,0,8320,262272,262144,0,262144,0,0,8192,24576,0,262144,128,16384,262144,0,16512,65664,65664,128]
def r24 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,278528,0,0,0,0,0,0,0,0,0,0]
theorem check24 : line 24 w24 r24 = true := by decide +kernel
def w25 : Array Nat := #[131072,0,128,0,131072,5249,1152,0,136192,5128,659456,655360,4096,135168,132096,0,131200,0,131072,0,131200,128,128,131200,128]
def r25 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,524416,0,0,0]
theorem check25 : line 25 w25 r25 = true := by decide +kernel
def w26 : Array Nat := #[393216,2048,128,0,131072,4225,262272,262144,135168,266240,135424,133120,4104,135168,131072,262144,131200,0,397312,1,131200,128,128,131200,262272,135296]
def r26 : Array Nat := #[256,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check26 : line 26 w26 r26 = true := by decide +kernel
def w27 : Array Nat := #[32832,10304,65664,8192,64,8320,128,0,0,0,0,2064,8208,8192,64,0,144,16,32768,1,128,65664,65728,128,73856,128,4224]
def r27 : Array Nat := #[256,0,1,0,0,0,0,0,0,0,0,65560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check27 : line 27 w27 r27 = true := by decide +kernel
def w28 : Array Nat := #[0,2,0,0,8,0,2,10,8,8,0,24,24,0,0,10,24,16,8,10,0,0,8,0,0,0,8,24]
def r28 : Array Nat := #[0,0,4,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check28 : line 28 w28 r28 = true := by decide +kernel
def w29 : Array Nat := #[131072,18432,18432,16640,131072,0,0,2048,133120,0,131328,133120,0,149504,133120,0,131072,18432,131072,288,147712,0,0,131072,16384,131072,131072,0,0]
def r29 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131104,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check29 : line 29 w29 r29 = true := by decide +kernel
def w30 : Array Nat := #[163840,0,0,33024,131072,1024,1024,0,132096,1024,131328,131072,0,131072,132096,32768,131072,0,163840,288,131328,32768,0,131072,0,132096,131072,0,0,131360]
def r30 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131104,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check30 : line 30 w30 r30 = true := by decide +kernel
def w31 : Array Nat := #[262144,16384,16384,17152,520,0,262144,262152,8,262152,256,0,8,16384,0,262152,8,16384,262144,264,16640,512,520,512,278528,0,262144,0,8,16640,256]
def r31 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,278528,0,0,0,0,0,0,0,0,0,0]
theorem check31 : line 31 w31 r31 = true := by decide +kernel
def w32 : Array Nat := #[294912,0,0,32768,0,4096,262146,262146,4096,266240,4100,0,4096,4096,0,294914,4,4,294916,0,4,32772,0,0,262144,4096,266240,0,2,0,32768,262144]
def r32 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,262148,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check32 : line 32 w32 r32 = true := by decide +kernel
def w33 : Array Nat := #[425984,0,0,33280,131584,4096,262144,262144,135168,266240,135168,131072,4096,135168,131072,294912,131072,0,425984,0,131072,33280,512,131584,262144,135168,397312,0,0,131072,163840,262656,299008]
def r33 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131584,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check33 : line 33 w33 r33 = true := by decide +kernel
def w34 : Array Nat := #[131072,16384,16512,16640,131080,128,128,8,131080,8,131328,131072,8,147456,131072,8,131464,16384,131072,264,147840,128,136,131200,16512,131200,131200,128,8,147712,131328,16648,0,131072]
def r34 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,136,0,0,0,0,0,0,0,0,0]
theorem check34 : line 34 w34 r34 = true := by decide +kernel
def w35 : Array Nat := #[0,0,128,256,8,128,130,10,8,8,256,0,8,0,0,10,136,0,0,264,384,128,136,128,128,128,128,128,10,256,256,264,2,0,392]
def r35 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,136,0,0,0,0,0,0,0,0,0]
theorem check35 : line 35 w35 r35 = true := by decide +kernel
def w36 : Array Nat := #[131072,16392,16512,16384,131080,128,128,8,131080,8,131072,131072,8,147456,131072,8,131208,16392,131072,8,147592,128,136,131200,16512,131200,131200,128,8,147456,131072,16392,0,131072,147848,136]
def r36 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,136,0,0,0,0,0,0,0,0,0]
theorem check36 : line 36 w36 r36 = true := by decide +kernel
def w37 : Array Nat := #[0,16386,16512,16384,0,1152,1154,2,1024,1024,0,0,0,16384,1024,2,128,16386,0,0,16514,128,128,128,16512,1152,128,128,2,16384,1024,16384,2,0,16512,130,16520]
def r37 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17409,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check37 : line 37 w37 r37 = true := by decide +kernel
def w38 : Array Nat := #[0,27648,18432,24576,0,13312,1024,2048,7168,5120,4096,2048,12288,30720,3072,0,0,19456,0,0,17408,0,0,0,24576,5120,4096,8192,0,18432,1024,16384,4096,4096,16384,0,16392,17410]
def r38 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17410,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check38 : line 38 w38 r38 = true := by decide +kernel
def w39 : Array Nat := #[294912,2,0,32768,0,1024,263170,262146,1024,263170,0,2048,0,0,1024,294914,0,0,294912,1,0,32768,0,0,262144,1026,262146,2,10,0,33792,262144,294914,294912,0,2,0,1026,1024]
def r39 : Array Nat := #[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,263169,0,0,0,0,0,0,0,0,0,0,0]
theorem check39 : line 39 w39 r39 = true := by decide +kernel
def w40 : Array Nat := #[262144,26624,18432,16384,0,0,262144,264192,2048,262144,0,2064,16,18432,2048,262144,16,280592,294912,16384,149504,0,0,0,278528,0,395264,2064,18,18432,0,278528,262144,262144,16384,0,16392,16386,26624,262146]
def r40 : Array Nat := #[512,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,278530,0,0,0,0,0,0,0,0,0,0]
theorem check40 : line 40 w40 r40 = true := by decide +kernel
def w41 : Array Nat := #[294912,2048,2048,32768,0,0,262146,264194,2048,262144,0,2048,0,2048,2048,294914,0,2048,294912,0,0,32768,0,0,262144,0,262144,0,2,2048,32768,262144,294914,294912,0,2,0,2,2048,294914,264192]
def r41 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34816,0,0]
theorem check41 : line 41 w41 r41 = true := by decide +kernel
def w42 : Array Nat := #[163840,2048,2048,32768,131072,1024,1024,2048,134144,1024,131072,133136,16,133120,134144,32768,131088,2064,163840,0,131072,32768,0,131072,0,132096,131072,16,16,133120,164864,0,32768,163840,131072,0,131072,1024,3072,33792,2064,34816]
def r42 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34816,0,0]
theorem check42 : line 42 w42 r42 = true := by decide +kernel
def w43 : Array Nat := #[262144,26624,18432,24832,0,8192,262144,264192,2048,262144,256,2048,8192,26624,2048,262144,0,18432,262144,256,16640,0,0,0,286720,0,262144,8192,0,18688,256,278784,262144,262144,16640,256,16384,16384,26624,262144,288768,264192,2048]
def r43 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,278528,0,0,0,0,0,0,0,0,0,0]
theorem check43 : line 43 w43 r43 = true := by decide +kernel
def w44 : Array Nat := #[131072,8192,128,8192,131073,9345,1153,1,132096,1024,131072,131072,8192,139264,132097,1,131200,0,131072,1,131200,128,128,131201,8320,132224,131200,8320,0,131072,132096,0,0,131072,131200,128,131200,1152,9216,1024,0,0,132096,8192]
def r44 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,139264,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check44 : line 44 w44 r44 = true := by decide +kernel
def w45 : Array Nat := #[0,2048,2048,0,8,1024,1026,2058,3080,1032,0,2048,8,2048,3072,10,8,2048,0,8,0,0,8,0,0,1024,0,0,10,2048,1024,8,2,0,8,10,8,1026,3072,1026,2048,2050,3072,2048,1024]
def r45 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,133128,0,0,0,0,0,0,0,0]
theorem check45 : line 45 w45 r45 = true := by decide +kernel
def w46 : Array Nat := #[262144,10240,2048,8448,0,8192,262144,264192,2048,262144,260,2048,8192,10240,2048,262144,4,2052,262148,256,260,4,0,0,270336,0,262144,8192,0,2304,256,262400,262148,262144,256,256,0,0,10240,262144,272384,264192,2048,272640,8192,2048]
def r46 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,262148,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check46 : line 46 w46 r46 = true := by decide +kernel
def w47 : Array Nat := #[131072,18432,18432,16384,131072,1024,1024,2048,134144,1024,131072,133120,0,149504,134144,0,131072,18432,131072,0,147712,0,0,131072,16384,132096,131072,0,0,149504,132096,16384,0,131072,147456,0,148480,19456,19456,1024,18432,2048,134144,18432,132096,3072,2048]
def r47 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17409,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check47 : line 47 w47 r47 = true := by decide +kernel
def w48 : Array Nat := #[262144,0,128,512,512,4224,262272,262144,4096,266240,528384,524288,4096,4096,0,262144,128,0,262144,0,128,640,640,640,262272,528512,266880,128,0,0,0,262656,266240,266752,128,128,128,128,4096,262144,262144,262144,0,262144,128,0,262144,0]
def r48 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,524416,0,0,0]
theorem check48 : line 48 w48 r48 = true := by decide +kernel
def w49 : Array Nat := #[294912,0,0,33024,0,0,262144,262144,0,262144,256,16,16,0,0,294912,16,16,294912,256,256,32768,0,0,262144,0,262144,16,16,256,33024,262400,294912,294912,256,256,0,0,0,294914,262160,294912,32784,262400,0,0,262400,0,262144]
def r49 : Array Nat := #[0,0,0,0,0,0,0,0,0,272,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check49 : line 49 w49 r49 = true := by decide +kernel
def w50 : Array Nat := #[0,10240,2048,8192,0,8192,2,2050,2048,0,4,2064,8208,10240,2048,2,20,2068,4,0,4,4,0,0,8192,0,0,8208,22,2048,0,0,6,0,0,2,0,2,10240,2050,2064,2050,2064,10240,8192,2050,10244,2048,0,16]
def r50 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12290,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check50 : line 50 w50 r50 = true := by decide +kernel
def w51 : Array Nat := #[163904,64,0,33280,131648,0,0,0,131072,0,131072,131088,16,131072,131136,32768,131088,16,163840,0,131072,33280,576,131584,0,131072,131072,80,16,131072,163840,512,32768,168448,131072,0,131072,0,0,32768,16,32768,163856,0,131072,0,0,131072,512,32784,16]
def r51 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,135680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check51 : line 51 w51 r51 = true := by decide +kernel
def w52 : Array Nat := #[163904,8256,0,41216,65,8193,1,1,0,0,524288,524288,8192,8192,65,32769,0,0,32768,1,0,32768,64,1,8192,524288,0,8256,0,0,32768,0,32768,32768,0,0,0,0,8192,32768,0,32768,32768,8192,8193,0,8192,0,524288,32768,8192,32832]
def r52 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,557060]
theorem check52 : line 52 w52 r52 = true := by decide +kernel
def w53 : Array Nat := #[0,2,0,256,0,4096,2,2,4096,4096,4354,256,4352,4096,0,2,0,0,2,258,256,0,0,0,0,4096,4098,2,4098,256,256,256,4098,4096,256,258,0,2,4096,258,2,2,0,256,0,2,256,0,4096,256,6,0,0]
def r53 : Array Nat := #[0,4,0,0,4,0,0,0,0,0,0,0,4356,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check53 : line 53 w53 r53 = true := by decide +kernel
def w54 : Array Nat := #[0,8192,128,8192,0,8320,130,2,0,0,0,0,8192,8192,0,2,128,0,0,0,128,128,128,128,8320,128,130,8322,2,0,0,0,2,0,128,130,128,130,8192,2,0,2,0,8192,8320,2,8192,0,128,0,8194,0,8192,2]
def r54 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8194,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check54 : line 54 w54 r54 = true := by decide +kernel
def w55 : Array Nat := #[131072,16384,81920,16384,131072,0,0,0,131072,0,655360,655360,0,147456,131072,0,131072,16384,131072,16416,147456,65536,65536,131072,81920,655360,131072,65536,0,147488,131104,16384,0,131072,147456,0,147456,16384,16384,0,16384,0,131072,16384,131072,0,0,147456,524288,0,0,131072,524288,0,0]
def r55 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check55 : line 55 w55 r55 = true := by decide +kernel
def w56 : Array Nat := #[262144,0,128,0,8,128,262274,262154,8,262152,0,16,24,0,0,262154,152,16,262144,8,128,128,136,128,262272,128,262272,144,26,0,0,262152,262146,262144,136,138,136,130,0,262146,262160,262146,16,262144,128,10,262144,0,262272,262160,18,16,0,2,130,0]
def r56 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,136,0,0,0,0,0,0,0,0,0]
theorem check56 : line 56 w56 r56 = true := by decide +kernel
def w57 : Array Nat := #[0,2048,2048,0,1,1025,1027,2051,3072,1024,0,2048,0,2048,3073,3,0,2048,0,33,0,0,0,1,0,1024,0,0,2,2080,1056,0,2,0,0,2,0,1026,3072,1026,2048,2050,3072,2048,1025,3074,2048,3072,0,0,2050,0,1,2,2,32,2]
def r57 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check57 : line 57 w57 r57 = true := by decide +kernel
def w58 : Array Nat := #[0,0,65536,0,8,1024,1024,8,1032,1032,0,16,24,0,1024,8,24,16,0,8,0,65536,65544,0,65536,1024,0,65552,1048,0,1024,8,0,0,8,8,8,1024,1024,1024,16,0,1040,0,1024,1032,0,1024,0,16,16,16,0,0,0,65536,24,1024]
def r58 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,65552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check58 : line 58 w58 r58 = true := by decide +kernel
def w59 : Array Nat := #[0,8192,128,8192,1,8321,129,1,0,0,4,0,8192,8192,1,1,132,4,4,1,132,132,128,129,8320,128,128,8320,0,0,0,0,4,0,128,128,128,128,8192,0,0,0,0,8192,8321,0,8196,0,128,0,8196,0,8193,0,8320,0,128,1,0]
def r59 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check59 : line 59 w59 r59 = true := by decide +kernel
def w60 : Array Nat := #[32768,0,0,33028,0,1024,1026,2,1024,1024,260,0,0,0,1024,32770,4,4,32772,256,260,32772,0,0,0,1024,0,0,2,256,34048,256,32774,32768,256,258,0,1026,1024,33794,0,32770,33792,256,1024,1026,260,1024,0,33024,6,32768,32768,258,2,0,2,1026,1024,4]
def r60 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1028,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check60 : line 60 w60 r60 = true := by decide +kernel
def w61 : Array Nat := #[0,8192,0,8448,8,13312,1024,8,5128,5128,4352,0,12296,12288,1024,8,8,0,0,1288,256,0,8,0,8192,5120,4096,8192,8,256,1280,264,4096,4096,264,264,8,1024,13312,1024,0,0,1024,8448,9216,1032,8448,1024,4096,256,8192,0,8192,4352,8192,0,8,1024,1032,8192,1280]
def r61 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,4352,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check61 : line 61 w61 r61 = true := by decide +kernel
def w62 : Array Nat := #[262144,18432,18432,16896,512,0,262144,264192,2048,262144,0,2048,0,18432,2048,262144,0,18432,262144,0,16640,512,512,512,278528,0,262144,0,0,18432,0,279040,262144,262656,16384,0,16392,18432,18432,262144,281088,264192,2048,280832,0,2048,264192,18432,262656,262144,2048,512,0,0,0,16384,262144,2048,0,0,0,0]
def r62 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,278529,0,0,0,0,0,0,0,0,0,0]
theorem check62 : line 62 w62 r62 = true := by decide +kernel
def w63 : Array Nat := #[32768,0,0,33280,520,1024,1024,8,1032,1032,0,16,24,0,1024,32776,24,16,32768,8,0,33280,520,512,0,1024,0,16,24,0,33792,520,32768,33280,8,8,8,1024,1024,33792,16,32768,33808,0,1024,1032,0,1024,512,32784,16,33296,32768,0,0,0,24,1024,1048,0,33792,1032,512]
def r63 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,163848,0,0,0,0,0,0,0]
theorem check63 : line 63 w63 r63 = true := by decide +kernel
def w64 : Array Nat := #[262144,2,0,256,0,0,262146,262146,0,262144,524544,524544,0,0,0,262146,0,0,262146,290,256,0,0,0,262144,524288,262146,2,262154,288,288,262400,262146,262144,256,258,0,2,0,262402,262146,262146,0,262400,0,2,262400,0,786432,262400,6,0,524288,4354,2,524322,262146,34,0,0,258,256,262144,0]
def r64 : Array Nat := #[0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check64 : line 64 w64 r64 = true := by decide +kernel
def w65 : Array Nat := #[262144,16392,16384,16384,8,4096,262144,262152,4104,266248,4096,0,4104,20480,0,262152,8,16392,262144,40,16392,0,8,0,278528,4096,266240,0,8,16416,32,278792,266240,266240,16392,8,16392,16392,20488,262144,280576,262144,0,278528,0,8,262144,16392,266240,262144,0,0,0,4096,0,16424,262152,32,8,0,0,4104,280576,8,262176]
def r65 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,278529,0,0,0,0,0,0,0,0,0,0]
theorem check65 : line 65 w65 r65 = true := by decide +kernel
def w66 : Array Nat := #[64,64,0,0,72,0,0,8,8,8,4,16,24,0,64,8,28,20,4,44,4,4,72,0,0,0,0,80,28,32,32,8,4,0,8,8,8,0,0,0,16,0,16,0,0,8,4,0,0,16,20,80,64,0,0,32,24,32,1048,4,4,8,0,24,32,40]
def r66 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,68,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check66 : line 66 w66 r66 = true := by decide +kernel
def w67 : Array Nat := #[0,18432,83968,16384,1,1,3,2051,2048,0,0,2048,0,18432,2049,3,0,18432,0,3,16384,65536,65536,1,81920,0,0,65536,2,18432,0,16384,2,0,16384,2,16384,16386,18432,2,18432,2050,2048,18432,1,2050,2048,18432,0,0,2050,0,1,2,2,81920,2,3075,65536,1,2,0,18432,0,2,16384,0]
def r67 : Array Nat := #[0,0,0,0,0,0,0,0,66049,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check67 : line 67 w67 r67 = true := by decide +kernel
def w68 : Array Nat := #[393216,26624,2048,8448,131072,8192,262144,264192,133120,262144,131328,133376,8192,157696,134144,262144,131072,2048,393220,131336,131328,0,0,131072,270336,131072,393472,8448,262152,133376,131328,262400,262144,393216,131328,256,131072,0,10240,262400,264192,264192,133120,272640,139264,2048,272640,133120,262144,262400,10240,131072,8192,264448,8192,131072,262144,2048,0,8192,256,8448,264192,0,264448,262144,0,2048]
def r68 : Array Nat := #[1024,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,139268,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check68 : line 68 w68 r68 = true := by decide +kernel
def w69 : Array Nat := #[294976,2112,0,512,576,4096,0,0,4096,4096,528388,526336,4104,4096,64,0,0,0,4,1,0,512,576,512,0,528384,4608,4160,8,0,0,512,4096,4608,0,0,0,0,4096,1024,2048,0,0,0,0,0,0,0,528896,0,0,4672,524352,4352,0,524288,0,0,0,0,0,4096,512,512,524544,4096,64,0,256]
def r69 : Array Nat := #[256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check69 : line 69 w69 r69 = true := by decide +kernel
def w70 : Array Nat := #[294976,66,0,33536,576,0,2,2,0,0,256,0,0,0,64,32770,0,0,32768,256,256,33280,576,512,0,0,0,66,2,256,33024,768,32770,33280,256,258,0,2,0,32770,0,32770,32768,256,0,2,256,0,512,33024,2,33344,33088,258,2,0,2,2,0,0,33026,256,512,33280,258,0,64,2,256,832]
def r70 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,514,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check70 : line 70 w70 r70 = true := by decide +kernel
def w71 : Array Nat := #[262144,0,65536,0,8,0,262144,262152,8,262152,4,0,8,0,0,262152,12,4,262148,44,4,65540,65544,0,327680,0,262144,65536,8,32,32,262152,262148,262144,8,8,8,0,0,262144,262144,262144,0,262144,0,8,262148,0,262144,262144,4,0,0,0,0,196648,262152,32,65544,4,4,8,262144,8,262178,262184,262188,65536,262144,0,0]
def r71 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,262148,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check71 : line 71 w71 r71 = true := by decide +kernel
def w72 : Array Nat := #[33856,576,0,34304,576,1024,1024,0,1024,1032,0,2048,0,0,1088,32768,0,0,32768,32,0,33280,576,512,0,132224,512,32832,1024,0,33792,512,32768,33280,0,0,0,1024,1024,33792,512,32768,33792,0,1024,1024,0,1024,512,32768,0,33344,33856,1024,0,0,0,1024,1024,0,33792,1024,512,34304,32,0,64,0,1024,1600,34368,0]
def r72 : Array Nat := #[32,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check72 : line 72 w72 r72 = true := by decide +kernel
def w73 : Array Nat := #[0,26624,16512,24576,0,8320,128,0,0,0,0,16,8208,24576,0,0,144,18448,0,0,16768,128,128,128,24704,128,128,8336,16,16384,0,16384,0,0,16512,128,16520,17536,26624,0,18448,0,16,24576,8320,0,8192,18432,128,16,8208,16,8192,0,8320,16384,144,0,16,8320,0,8192,18432,16,0,16392,16,16384,8192,0,0,0,0]
def r73 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check73 : line 73 w73 r73 = true := by decide +kernel
def w74 : Array Nat := #[262144,8192,0,0,9,1,262145,262153,8,262152,0,17,24,0,1,262153,24,16,262145,262153,0,0,8,1,262144,0,262145,17,26,0,0,262152,262144,262144,8,8,8,0,0,262145,278544,262144,16,262144,1,8,262144,0,262144,262160,16,16,1,2,0,0,262168,1,262168,1,0,8,262144,24,262146,262152,262168,3,262152,1,0,262152,512,16]
def r74 : Array Nat := #[0,0,2,2,0,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check74 : line 74 w74 r74 = true := by decide +kernel
def w75 : Array Nat := #[131072,17408,81920,16384,131072,1024,1024,0,132096,1024,131072,131072,0,147456,132096,0,131072,17408,131072,0,148480,65536,65536,131072,81920,132096,131072,65536,0,147456,132096,16384,0,131072,147456,0,147464,17410,150528,1024,149504,0,132096,16384,132096,1024,0,150528,0,0,0,131072,0,0,0,212992,0,1024,66560,0,1024,1024,18432,1024,0,16392,0,81920,131072,0,0,65536,1024,17408,0]
def r75 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17410,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check75 : line 75 w75 r75 = true := by decide +kernel
def w76 : Array Nat := #[0,0,0,768,512,1024,1024,0,1024,1024,524544,524560,16,0,1024,0,16,16,0,256,256,512,512,512,0,525312,0,272,24,256,1280,768,0,512,256,256,0,1024,1024,1024,528,0,1040,256,1024,1024,256,1024,524800,272,16,33296,524288,256,0,524288,16,1024,1040,0,1280,1280,512,1552,524544,0,16,0,256,524800,768,0,1536,16,17,1024]
def r76 : Array Nat := #[0,0,0,0,0,0,0,0,0,280,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check76 : line 76 w76 r76 = true := by decide +kernel
def w77 : Array Nat := #[262144,512,0,768,513,1,262145,262145,0,262144,524544,524289,0,0,1,262145,0,0,262145,262409,256,512,512,513,262144,524288,262145,1,2,256,256,262912,262144,262656,256,256,0,0,0,262145,262656,262144,0,262400,1,0,262400,0,786944,262400,0,33280,524289,258,0,524288,262144,1,0,1,256,256,262656,512,786690,262144,0,3,264448,524801,768,262144,1536,0,262153,0,525056]
def r77 : Array Nat := #[0,2,0,2,0,0,259,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check77 : line 77 w77 r77 = true := by decide +kernel
def w78 : Array Nat := #[262144,2048,2048,0,0,4096,262146,264194,6144,266240,4096,2064,4120,6144,2048,262146,16,2064,262144,0,0,0,0,0,262144,4096,266240,18,26,2048,0,262144,266242,266240,0,2,0,2,6144,262146,264210,264194,2064,264192,0,2050,264192,2048,266240,262160,6162,16,0,4098,2,0,262162,2050,16,0,2,4096,264192,16,262146,266240,16,2050,264192,4096,2,262144,0,16,262161,0,4112,262144]
def r78 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,4120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check78 : line 78 w78 r78 = true := by decide +kernel
def w79 : Array Nat := #[262144,0,0,0,9,1025,263169,262153,1032,263177,0,0,8,0,1025,262153,8,0,262144,41,0,0,8,1,262144,1024,262144,0,8,32,1056,262152,262144,262144,8,8,8,1024,1024,263168,262144,262144,1024,262144,1025,1032,262144,1024,262144,262144,0,0,1,0,0,32,262152,1057,1032,1,1024,1032,262144,1032,262176,262184,40,1,262144,0,0,262184,1024,0,262153,1024,1024,262145,262144]
def r79 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,263168,0,0,0,0,0,0,0,0,0,0,0]
theorem check79 : line 79 w79 r79 = true := by decide +kernel
def w80 : Array Nat := #[262144,2048,67584,0,0,0,262146,264194,2048,262144,4,2048,0,2048,2048,262146,4,2052,262148,0,4,65540,65536,0,327680,0,262144,65536,2,2048,0,262144,262150,262144,0,2,0,2,2048,262146,264192,264194,2048,264192,0,2050,264198,2048,262144,262144,2054,0,0,2,2,65536,262146,2050,65536,4,6,0,264192,0,262146,262144,4,67586,264192,0,2,327684,0,0,262144,65536,0,262144,264194,262144]
def r80 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,262148,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check80 : line 80 w80 r80 = true := by decide +kernel
def w81 : Array Nat := #[262144,0,65664,0,0,128,262274,262146,0,262144,4,0,0,0,0,262146,132,4,262148,0,132,65668,65664,128,327808,128,262272,65664,2,0,0,262144,262150,262144,128,130,128,130,0,262146,262144,262146,0,262144,128,2,262148,0,262272,262144,6,0,0,2,130,65536,262274,2,65536,132,6,0,262144,0,262146,262144,4,65538,262144,0,2,327684,0,128,262144,65536,0,262144,262146,262144,327686]
def r81 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,262148,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check81 : line 81 w81 r81 = true := by decide +kernel
def w82 : Array Nat := #[262208,64,65536,0,72,0,262144,262152,8,262152,0,0,8,0,64,262152,8,0,262144,8,0,65536,65608,0,327680,0,262144,65600,8,0,0,262152,262144,262144,8,8,8,0,0,262144,262144,262144,0,262144,0,8,262144,0,262144,262144,0,64,64,0,0,65536,262152,0,65544,0,0,8,262144,8,262144,262152,72,65536,262144,64,64,327688,64,0,262152,65536,0,262144,262144,262152,327680,327680]
def r82 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,262208,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check82 : line 82 w82 r82 = true := by decide +kernel
def w83 : Array Nat := #[163840,0,128,33024,131072,1152,1152,0,132096,1024,131328,131072,0,131072,132096,32768,131200,0,163840,256,131456,32896,128,131200,128,132224,131200,128,0,131328,165120,256,32768,163840,131456,384,131200,1152,1024,33792,0,32768,164864,256,132224,1024,256,132096,128,33024,0,163840,32768,256,128,131072,128,1024,1024,128,34048,1280,0,33792,256,0,0,0,131328,0,33024,0,33792,128,0,132096,1280,256,0,1024,0,128,0]
def r83 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32896,0,0,0,0]
theorem check83 : line 83 w83 r83 = true := by decide +kernel
def w84 : Array Nat := #[393216,0,0,0,131080,0,262144,262152,131080,262152,131072,131072,8,131072,131072,262152,131080,0,393216,40,131072,0,8,131072,262144,131072,393216,0,8,131104,131104,262152,262144,393216,131080,8,131080,0,0,262144,262144,262144,131072,262144,131072,8,262144,131072,262144,262144,0,131072,0,0,0,131104,262152,32,8,0,0,8,262144,8,262176,262184,40,0,393216,0,0,262184,0,0,262152,131072,0,262144,262144,262184,262144,262144,262152,131072]
def r84 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,131104,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check84 : line 84 w84 r84 = true := by decide +kernel
def w85 : Array Nat := #[294976,64,0,32768,65,1,262147,262147,0,262144,0,0,0,0,65,294915,0,0,294912,1,0,32768,64,1,262144,0,262144,64,2,0,32768,262144,294914,294912,0,2,0,2,0,294914,262144,294914,32768,262144,1,2,262144,0,262144,294912,2,32832,32833,2,2,0,262146,3,0,1,32770,0,262144,32768,262146,262144,64,3,262144,64,32834,262144,32832,0,262145,0,0,262145,262146,262145,262146,262146,262208,32768,262144]
def r85 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,262208,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check85 : line 85 w85 r85 = true := by decide +kernel
def w86 : Array Nat := #[294912,0,0,33280,513,1025,263169,262145,1024,263168,0,0,0,0,1025,294913,0,0,294912,1,0,33280,512,513,262144,1024,262144,0,0,0,33792,262656,294912,295424,0,0,0,1024,1024,295937,262144,294912,33792,262144,1025,1024,262144,1024,262656,294912,0,33280,32769,0,0,0,262144,1025,1024,1,33792,1024,262656,34304,262144,262144,0,1,262144,512,33280,262144,34304,0,262145,1024,1536,262657,262144,263169,262144,262144,262144,33792,262144,294913]
def r86 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,263168,0,0,0,0,0,0,0,0,0,0,0]
theorem check86 : line 86 w86 r86 = true := by decide +kernel
def w87 : Array Nat := #[0,8192,0,8192,8,12288,2,10,4104,4104,4100,0,12300,12288,0,10,12,4,4,8,4,4,8,0,8192,4096,4096,8192,10,0,0,8,4102,4096,8,10,8,2,12288,2,0,2,0,8192,8192,10,8196,0,4096,0,8198,0,8192,4098,8194,0,10,2,8,8196,6,12296,0,8,2,4104,12,2,8192,4096,2,12,0,8192,8,0,0,0,4098,8,6,6,8,0,8,2,0]
def r87 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8194,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check87 : line 87 w87 r87 = true := by decide +kernel
def w88 : Array Nat := #[294912,0,0,32768,0,5120,263170,262146,5120,267264,4096,0,4096,4096,1024,294914,0,0,294912,0,0,32768,0,0,262144,5120,266240,0,2,0,33792,262144,299010,299008,0,2,0,1026,5120,300034,262144,294914,33792,262144,1024,1026,262144,1024,266240,294914,2,32768,32768,4098,2,0,262146,1026,1024,0,33794,5120,262144,33792,262146,266240,0,2,262144,4096,32770,262144,33792,0,262144,1024,1024,262144,266242,263168,262146,262146,262144,33792,262144,294914,295937,4098]
def r88 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,263168,0,0,0,0,0,0,0,0,0,0,0]
theorem check88 : line 88 w88 r88 = true := by decide +kernel
def w89 : Array Nat := #[294912,0,65536,33280,512,0,262144,262144,0,262144,524288,524288,0,0,0,294912,0,0,294912,0,0,98816,66048,512,327680,524288,262144,65536,0,0,32768,262656,294912,295424,0,0,0,0,0,295936,262144,294912,32768,262144,0,0,262144,0,786944,295168,0,33280,557056,0,0,589824,262144,0,65536,0,32768,0,262656,33280,786432,262144,0,65536,262144,524800,33280,327680,33280,0,262144,65536,524800,786944,262144,262144,327680,327680,327680,32768,262144,294912,295424,0,295936]
def r89 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,557056]
theorem check89 : line 89 w89 r89 = true := by decide +kernel
def w90 : Array Nat := #[393216,0,0,256,131080,0,262144,262152,131080,262152,131328,131072,8,131072,131072,262152,131336,0,393216,264,131328,0,8,131072,262144,131072,393216,0,8,131328,131328,262408,262144,393216,131336,264,131080,0,0,262144,262144,262144,131072,262400,131072,8,262400,131072,262144,262400,0,131072,0,256,0,131072,262152,0,8,0,256,264,262144,8,262400,262152,8,0,393472,0,256,262152,0,0,262152,131072,256,262400,262144,262152,262144,262144,262152,131328,393224,262144,262144,8,262144,262144]
def r90 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check90 : line 90 w90 r90 = true := by decide +kernel
def w91 : Array Nat := #[0,64,128,0,8,1152,1152,8,1032,1032,0,8,8,0,1024,8,136,0,8,40,128,128,200,128,128,1160,136,136,1032,0,1024,8,0,0,136,136,136,1152,1024,1032,262272,0,1024,0,1152,1032,0,1024,128,0,0,0,0,1024,136,0,136,1024,1032,128,1024,1032,0,1032,32,8,40,0,1024,8,0,8,1088,128,262280,1024,1024,1024,0,1032,0,128,8,1152,8,0,1024,8,1024,0,8]
def r91 : Array Nat := #[0,0,0,32,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,168,0,0,0,0,0,0,0,0,0]
theorem check91 : line 91 w91 r91 = true := by decide +kernel
def w92 : Array Nat := #[32768,24576,81920,57856,0,9216,1024,0,1024,1024,0,0,8192,24576,1024,32768,0,16384,32768,0,16384,98304,65536,0,90112,1024,0,73728,0,16384,33792,16384,32768,32768,16384,0,16384,17408,25600,33792,16384,32768,33792,24576,9216,1024,8192,17408,0,32768,8192,32768,40961,0,8192,81920,0,1024,66560,8192,33792,9216,16384,33792,0,16384,0,81920,8192,0,32768,65536,34304,24576,0,82944,1024,0,0,1024,65536,65536,65536,33792,0,32768,33792,8192,33792,98304,0,1024]
def r92 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17408,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check92 : line 92 w92 r92 = true := by decide +kernel
def w93 : Array Nat := #[393216,0,128,0,131073,129,262273,262145,131072,262144,131072,131072,0,131072,131073,262145,131200,0,393216,1,131200,128,128,131201,262272,131200,393345,128,0,131072,131072,262144,262144,393216,131200,128,131200,128,0,262144,262144,262144,131072,262144,131201,0,262144,131072,262272,262144,0,131072,1,0,128,131072,262272,1,0,129,0,0,262144,0,262144,262144,0,1,393216,0,0,262144,0,128,262145,131072,0,262145,262144,262145,262144,262272,262144,131200,393216,262145,262145,0,262144,262144,393216,128,0]
def r93 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check93 : line 93 w93 r93 = true := by decide +kernel
def w94 : Array Nat := #[163840,0,0,32768,131073,1025,1027,3,132096,1024,131072,131072,0,131072,132097,32771,131072,0,163840,1,131072,32768,0,131073,0,132096,131072,0,1026,131072,164864,0,32770,163840,131072,2,131072,1026,1024,33794,0,32770,164864,0,132097,1026,0,132096,0,32768,32770,163840,32769,1026,2,131072,2,1027,1024,1,33794,1024,0,33792,1026,0,0,1027,131072,0,32770,0,33792,0,1,132096,1024,1,2,1025,2,2,0,164864,131072,32771,33793,2,33794,32768,131072,1024,33792,131073]
def r94 : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,135170,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem check94 : line 94 w94 r94 = true := by decide +kernel
def verified : Nat → Bool
  | 0 => line 0 w0 r0
  | 1 => line 1 w1 r1
  | 2 => line 2 w2 r2
  | 3 => line 3 w3 r3
  | 4 => line 4 w4 r4
  | 5 => line 5 w5 r5
  | 6 => line 6 w6 r6
  | 7 => line 7 w7 r7
  | 8 => line 8 w8 r8
  | 9 => line 9 w9 r9
  | 10 => line 10 w10 r10
  | 11 => line 11 w11 r11
  | 12 => line 12 w12 r12
  | 13 => line 13 w13 r13
  | 14 => line 14 w14 r14
  | 15 => line 15 w15 r15
  | 16 => line 16 w16 r16
  | 17 => line 17 w17 r17
  | 18 => line 18 w18 r18
  | 19 => line 19 w19 r19
  | 20 => line 20 w20 r20
  | 21 => line 21 w21 r21
  | 22 => line 22 w22 r22
  | 23 => line 23 w23 r23
  | 24 => line 24 w24 r24
  | 25 => line 25 w25 r25
  | 26 => line 26 w26 r26
  | 27 => line 27 w27 r27
  | 28 => line 28 w28 r28
  | 29 => line 29 w29 r29
  | 30 => line 30 w30 r30
  | 31 => line 31 w31 r31
  | 32 => line 32 w32 r32
  | 33 => line 33 w33 r33
  | 34 => line 34 w34 r34
  | 35 => line 35 w35 r35
  | 36 => line 36 w36 r36
  | 37 => line 37 w37 r37
  | 38 => line 38 w38 r38
  | 39 => line 39 w39 r39
  | 40 => line 40 w40 r40
  | 41 => line 41 w41 r41
  | 42 => line 42 w42 r42
  | 43 => line 43 w43 r43
  | 44 => line 44 w44 r44
  | 45 => line 45 w45 r45
  | 46 => line 46 w46 r46
  | 47 => line 47 w47 r47
  | 48 => line 48 w48 r48
  | 49 => line 49 w49 r49
  | 50 => line 50 w50 r50
  | 51 => line 51 w51 r51
  | 52 => line 52 w52 r52
  | 53 => line 53 w53 r53
  | 54 => line 54 w54 r54
  | 55 => line 55 w55 r55
  | 56 => line 56 w56 r56
  | 57 => line 57 w57 r57
  | 58 => line 58 w58 r58
  | 59 => line 59 w59 r59
  | 60 => line 60 w60 r60
  | 61 => line 61 w61 r61
  | 62 => line 62 w62 r62
  | 63 => line 63 w63 r63
  | 64 => line 64 w64 r64
  | 65 => line 65 w65 r65
  | 66 => line 66 w66 r66
  | 67 => line 67 w67 r67
  | 68 => line 68 w68 r68
  | 69 => line 69 w69 r69
  | 70 => line 70 w70 r70
  | 71 => line 71 w71 r71
  | 72 => line 72 w72 r72
  | 73 => line 73 w73 r73
  | 74 => line 74 w74 r74
  | 75 => line 75 w75 r75
  | 76 => line 76 w76 r76
  | 77 => line 77 w77 r77
  | 78 => line 78 w78 r78
  | 79 => line 79 w79 r79
  | 80 => line 80 w80 r80
  | 81 => line 81 w81 r81
  | 82 => line 82 w82 r82
  | 83 => line 83 w83 r83
  | 84 => line 84 w84 r84
  | 85 => line 85 w85 r85
  | 86 => line 86 w86 r86
  | 87 => line 87 w87 r87
  | 88 => line 88 w88 r88
  | 89 => line 89 w89 r89
  | 90 => line 90 w90 r90
  | 91 => line 91 w91 r91
  | 92 => line 92 w92 r92
  | 93 => line 93 w93 r93
  | 94 => line 94 w94 r94
  | _ => false
theorem all95 (i : Fin 95) : verified i.val = true := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87
  · exact check88
  · exact check89
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
end PEqualNP.Outside.L_pcx_167.FoldPorts
namespace PEqualNP.Outside.L_pcx_167.FoldPhysical
open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_167
open InputBank FoldPorts
def assign (w : Nat) (v : V) : Bool := w.testBit (4*v.1.val+v.2.val)
def judged (w : Nat) (c : C) : Bool :=
  decide (∃ l ∈ c, assign w l.1 = l.2)
theorem judged_iff {w : Nat} {c : C} : judged w c = true ↔ ClauseSat (assign w) c := by
  simp [judged,ClauseSat]
def bank : Array C := #[rowAx 0 Finset.univ,rowAx 1 Finset.univ,rowAx 2 Finset.univ,rowAx 3 Finset.univ,rowAx 4 Finset.univ,colAx 0 1 0,colAx 0 2 0,colAx 0 3 0,colAx 0 4 0,colAx 1 2 0,colAx 1 3 0,colAx 1 4 0,colAx 2 3 0,colAx 2 4 0,colAx 3 4 0,colAx 0 1 1,colAx 0 2 1,colAx 0 3 1,colAx 0 4 1,colAx 1 2 1,colAx 1 3 1,colAx 1 4 1,colAx 2 3 1,colAx 2 4 1,colAx 3 4 1,colAx 0 1 2,colAx 0 2 2,colAx 0 3 2,colAx 0 4 2,colAx 1 2 2,colAx 1 3 2,colAx 1 4 2,colAx 2 3 2,colAx 2 4 2,colAx 3 4 2,colAx 0 1 3,colAx 0 2 3,colAx 0 3 3,colAx 0 4 3,colAx 1 2 3,colAx 1 3 3,colAx 1 4 3,colAx 2 3 3,colAx 2 4 3,colAx 3 4 3]
private theorem rows : ∀ i : Row, ∃ j : Fin 45, bank[j.val]! = rowAx i Finset.univ := by decide +kernel
private theorem pairs : ∀ (i k : Row) (h : Hole), i ≠ k → ∃ j : Fin 45, bank[j.val]! = colAx i k h := by decide +kernel
theorem listed {B : C} (h : B ∈ PHP 5 4) : ∃ j : Fin 45, bank[j.val]! = B := by
  rcases h with ⟨i,rfl⟩ | ⟨i,k,col,ne,rfl⟩
  · exact rows i
  · exact pairs i k col ne
def realRaw (i : Nat) (rs : Array Nat) : Bool :=
  (List.range 45).all fun j =>
    judged (obs[i]!).board bank[j]! || (narrow rs[j]! && evaluate obs[i]! rs[j]! && !judged rs[j]! bank[j]!)
def pairWitness : Nat → Array Nat
  | 0 => w0
  | 1 => w1
  | 2 => w2
  | 3 => w3
  | 4 => w4
  | 5 => w5
  | 6 => w6
  | 7 => w7
  | 8 => w8
  | 9 => w9
  | 10 => w10
  | 11 => w11
  | 12 => w12
  | 13 => w13
  | 14 => w14
  | 15 => w15
  | 16 => w16
  | 17 => w17
  | 18 => w18
  | 19 => w19
  | 20 => w20
  | 21 => w21
  | 22 => w22
  | 23 => w23
  | 24 => w24
  | 25 => w25
  | 26 => w26
  | 27 => w27
  | 28 => w28
  | 29 => w29
  | 30 => w30
  | 31 => w31
  | 32 => w32
  | 33 => w33
  | 34 => w34
  | 35 => w35
  | 36 => w36
  | 37 => w37
  | 38 => w38
  | 39 => w39
  | 40 => w40
  | 41 => w41
  | 42 => w42
  | 43 => w43
  | 44 => w44
  | 45 => w45
  | 46 => w46
  | 47 => w47
  | 48 => w48
  | 49 => w49
  | 50 => w50
  | 51 => w51
  | 52 => w52
  | 53 => w53
  | 54 => w54
  | 55 => w55
  | 56 => w56
  | 57 => w57
  | 58 => w58
  | 59 => w59
  | 60 => w60
  | 61 => w61
  | 62 => w62
  | 63 => w63
  | 64 => w64
  | 65 => w65
  | 66 => w66
  | 67 => w67
  | 68 => w68
  | 69 => w69
  | 70 => w70
  | 71 => w71
  | 72 => w72
  | 73 => w73
  | 74 => w74
  | 75 => w75
  | 76 => w76
  | 77 => w77
  | 78 => w78
  | 79 => w79
  | 80 => w80
  | 81 => w81
  | 82 => w82
  | 83 => w83
  | 84 => w84
  | 85 => w85
  | 86 => w86
  | 87 => w87
  | 88 => w88
  | 89 => w89
  | 90 => w90
  | 91 => w91
  | 92 => w92
  | 93 => w93
  | 94 => w94
  | _ => #[]
def rawWitness : Nat → Array Nat
  | 0 => r0
  | 1 => r1
  | 2 => r2
  | 3 => r3
  | 4 => r4
  | 5 => r5
  | 6 => r6
  | 7 => r7
  | 8 => r8
  | 9 => r9
  | 10 => r10
  | 11 => r11
  | 12 => r12
  | 13 => r13
  | 14 => r14
  | 15 => r15
  | 16 => r16
  | 17 => r17
  | 18 => r18
  | 19 => r19
  | 20 => r20
  | 21 => r21
  | 22 => r22
  | 23 => r23
  | 24 => r24
  | 25 => r25
  | 26 => r26
  | 27 => r27
  | 28 => r28
  | 29 => r29
  | 30 => r30
  | 31 => r31
  | 32 => r32
  | 33 => r33
  | 34 => r34
  | 35 => r35
  | 36 => r36
  | 37 => r37
  | 38 => r38
  | 39 => r39
  | 40 => r40
  | 41 => r41
  | 42 => r42
  | 43 => r43
  | 44 => r44
  | 45 => r45
  | 46 => r46
  | 47 => r47
  | 48 => r48
  | 49 => r49
  | 50 => r50
  | 51 => r51
  | 52 => r52
  | 53 => r53
  | 54 => r54
  | 55 => r55
  | 56 => r56
  | 57 => r57
  | 58 => r58
  | 59 => r59
  | 60 => r60
  | 61 => r61
  | 62 => r62
  | 63 => r63
  | 64 => r64
  | 65 => r65
  | 66 => r66
  | 67 => r67
  | 68 => r68
  | 69 => r69
  | 70 => r70
  | 71 => r71
  | 72 => r72
  | 73 => r73
  | 74 => r74
  | 75 => r75
  | 76 => r76
  | 77 => r77
  | 78 => r78
  | 79 => r79
  | 80 => r80
  | 81 => r81
  | 82 => r82
  | 83 => r83
  | 84 => r84
  | 85 => r85
  | 86 => r86
  | 87 => r87
  | 88 => r88
  | 89 => r89
  | 90 => r90
  | 91 => r91
  | 92 => r92
  | 93 => r93
  | 94 => r94
  | _ => #[]
private theorem raw0 : realRaw 0 r0 = true := by decide +kernel
private theorem raw1 : realRaw 1 r1 = true := by decide +kernel
private theorem raw2 : realRaw 2 r2 = true := by decide +kernel
private theorem raw3 : realRaw 3 r3 = true := by decide +kernel
private theorem raw4 : realRaw 4 r4 = true := by decide +kernel
private theorem raw5 : realRaw 5 r5 = true := by decide +kernel
private theorem raw6 : realRaw 6 r6 = true := by decide +kernel
private theorem raw7 : realRaw 7 r7 = true := by decide +kernel
private theorem raw8 : realRaw 8 r8 = true := by decide +kernel
private theorem raw9 : realRaw 9 r9 = true := by decide +kernel
private theorem raw10 : realRaw 10 r10 = true := by decide +kernel
private theorem raw11 : realRaw 11 r11 = true := by decide +kernel
private theorem raw12 : realRaw 12 r12 = true := by decide +kernel
private theorem raw13 : realRaw 13 r13 = true := by decide +kernel
private theorem raw14 : realRaw 14 r14 = true := by decide +kernel
private theorem raw15 : realRaw 15 r15 = true := by decide +kernel
private theorem raw16 : realRaw 16 r16 = true := by decide +kernel
private theorem raw17 : realRaw 17 r17 = true := by decide +kernel
private theorem raw18 : realRaw 18 r18 = true := by decide +kernel
private theorem raw19 : realRaw 19 r19 = true := by decide +kernel
private theorem raw20 : realRaw 20 r20 = true := by decide +kernel
private theorem raw21 : realRaw 21 r21 = true := by decide +kernel
private theorem raw22 : realRaw 22 r22 = true := by decide +kernel
private theorem raw23 : realRaw 23 r23 = true := by decide +kernel
private theorem raw24 : realRaw 24 r24 = true := by decide +kernel
private theorem raw25 : realRaw 25 r25 = true := by decide +kernel
private theorem raw26 : realRaw 26 r26 = true := by decide +kernel
private theorem raw27 : realRaw 27 r27 = true := by decide +kernel
private theorem raw28 : realRaw 28 r28 = true := by decide +kernel
private theorem raw29 : realRaw 29 r29 = true := by decide +kernel
private theorem raw30 : realRaw 30 r30 = true := by decide +kernel
private theorem raw31 : realRaw 31 r31 = true := by decide +kernel
private theorem raw32 : realRaw 32 r32 = true := by decide +kernel
private theorem raw33 : realRaw 33 r33 = true := by decide +kernel
private theorem raw34 : realRaw 34 r34 = true := by decide +kernel
private theorem raw35 : realRaw 35 r35 = true := by decide +kernel
private theorem raw36 : realRaw 36 r36 = true := by decide +kernel
private theorem raw37 : realRaw 37 r37 = true := by decide +kernel
private theorem raw38 : realRaw 38 r38 = true := by decide +kernel
private theorem raw39 : realRaw 39 r39 = true := by decide +kernel
private theorem raw40 : realRaw 40 r40 = true := by decide +kernel
private theorem raw41 : realRaw 41 r41 = true := by decide +kernel
private theorem raw42 : realRaw 42 r42 = true := by decide +kernel
private theorem raw43 : realRaw 43 r43 = true := by decide +kernel
private theorem raw44 : realRaw 44 r44 = true := by decide +kernel
private theorem raw45 : realRaw 45 r45 = true := by decide +kernel
private theorem raw46 : realRaw 46 r46 = true := by decide +kernel
private theorem raw47 : realRaw 47 r47 = true := by decide +kernel
private theorem raw48 : realRaw 48 r48 = true := by decide +kernel
private theorem raw49 : realRaw 49 r49 = true := by decide +kernel
private theorem raw50 : realRaw 50 r50 = true := by decide +kernel
private theorem raw51 : realRaw 51 r51 = true := by decide +kernel
private theorem raw52 : realRaw 52 r52 = true := by decide +kernel
private theorem raw53 : realRaw 53 r53 = true := by decide +kernel
private theorem raw54 : realRaw 54 r54 = true := by decide +kernel
private theorem raw55 : realRaw 55 r55 = true := by decide +kernel
private theorem raw56 : realRaw 56 r56 = true := by decide +kernel
private theorem raw57 : realRaw 57 r57 = true := by decide +kernel
private theorem raw58 : realRaw 58 r58 = true := by decide +kernel
private theorem raw59 : realRaw 59 r59 = true := by decide +kernel
private theorem raw60 : realRaw 60 r60 = true := by decide +kernel
private theorem raw61 : realRaw 61 r61 = true := by decide +kernel
private theorem raw62 : realRaw 62 r62 = true := by decide +kernel
private theorem raw63 : realRaw 63 r63 = true := by decide +kernel
private theorem raw64 : realRaw 64 r64 = true := by decide +kernel
private theorem raw65 : realRaw 65 r65 = true := by decide +kernel
private theorem raw66 : realRaw 66 r66 = true := by decide +kernel
private theorem raw67 : realRaw 67 r67 = true := by decide +kernel
private theorem raw68 : realRaw 68 r68 = true := by decide +kernel
private theorem raw69 : realRaw 69 r69 = true := by decide +kernel
private theorem raw70 : realRaw 70 r70 = true := by decide +kernel
private theorem raw71 : realRaw 71 r71 = true := by decide +kernel
private theorem raw72 : realRaw 72 r72 = true := by decide +kernel
private theorem raw73 : realRaw 73 r73 = true := by decide +kernel
private theorem raw74 : realRaw 74 r74 = true := by decide +kernel
private theorem raw75 : realRaw 75 r75 = true := by decide +kernel
private theorem raw76 : realRaw 76 r76 = true := by decide +kernel
private theorem raw77 : realRaw 77 r77 = true := by decide +kernel
private theorem raw78 : realRaw 78 r78 = true := by decide +kernel
private theorem raw79 : realRaw 79 r79 = true := by decide +kernel
private theorem raw80 : realRaw 80 r80 = true := by decide +kernel
private theorem raw81 : realRaw 81 r81 = true := by decide +kernel
private theorem raw82 : realRaw 82 r82 = true := by decide +kernel
private theorem raw83 : realRaw 83 r83 = true := by decide +kernel
private theorem raw84 : realRaw 84 r84 = true := by decide +kernel
private theorem raw85 : realRaw 85 r85 = true := by decide +kernel
private theorem raw86 : realRaw 86 r86 = true := by decide +kernel
private theorem raw87 : realRaw 87 r87 = true := by decide +kernel
private theorem raw88 : realRaw 88 r88 = true := by decide +kernel
private theorem raw89 : realRaw 89 r89 = true := by decide +kernel
private theorem raw90 : realRaw 90 r90 = true := by decide +kernel
private theorem raw91 : realRaw 91 r91 = true := by decide +kernel
private theorem raw92 : realRaw 92 r92 = true := by decide +kernel
private theorem raw93 : realRaw 93 r93 = true := by decide +kernel
private theorem raw94 : realRaw 94 r94 = true := by decide +kernel
private theorem physicalRows (i : Fin 95) : realRaw i.val (rawWitness i.val) = true := by
  fin_cases i
  · exact raw0
  · exact raw1
  · exact raw2
  · exact raw3
  · exact raw4
  · exact raw5
  · exact raw6
  · exact raw7
  · exact raw8
  · exact raw9
  · exact raw10
  · exact raw11
  · exact raw12
  · exact raw13
  · exact raw14
  · exact raw15
  · exact raw16
  · exact raw17
  · exact raw18
  · exact raw19
  · exact raw20
  · exact raw21
  · exact raw22
  · exact raw23
  · exact raw24
  · exact raw25
  · exact raw26
  · exact raw27
  · exact raw28
  · exact raw29
  · exact raw30
  · exact raw31
  · exact raw32
  · exact raw33
  · exact raw34
  · exact raw35
  · exact raw36
  · exact raw37
  · exact raw38
  · exact raw39
  · exact raw40
  · exact raw41
  · exact raw42
  · exact raw43
  · exact raw44
  · exact raw45
  · exact raw46
  · exact raw47
  · exact raw48
  · exact raw49
  · exact raw50
  · exact raw51
  · exact raw52
  · exact raw53
  · exact raw54
  · exact raw55
  · exact raw56
  · exact raw57
  · exact raw58
  · exact raw59
  · exact raw60
  · exact raw61
  · exact raw62
  · exact raw63
  · exact raw64
  · exact raw65
  · exact raw66
  · exact raw67
  · exact raw68
  · exact raw69
  · exact raw70
  · exact raw71
  · exact raw72
  · exact raw73
  · exact raw74
  · exact raw75
  · exact raw76
  · exact raw77
  · exact raw78
  · exact raw79
  · exact raw80
  · exact raw81
  · exact raw82
  · exact raw83
  · exact raw84
  · exact raw85
  · exact raw86
  · exact raw87
  · exact raw88
  · exact raw89
  · exact raw90
  · exact raw91
  · exact raw92
  · exact raw93
  · exact raw94
private theorem numericRows (i : Fin 95) : line i.val (pairWitness i.val) (rawWitness i.val) = true := by
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87
  · exact check88
  · exact check89
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
def port (i : Fin 95) : Obs := obs[i.val]!
private theorem pairWitnessValid {i j : Fin 95} (lt : j.val < i.val) :
    ∃ z : Nat, narrow z = true ∧
      ((z ^^^ (port j).board) &&& (z ^^^ (port i).board)) = 0 ∧
      (evaluate (port j) z = true ∨ evaluate (port i) z = true) := by
  have h := numericRows i
  simp only [line,Bool.and_eq_true,and_assoc] at h
  have pairs := h.2.2.1
  have z := List.all_eq_true.mp pairs j.val (List.mem_range.mpr lt)
  refine ⟨(pairWitness i.val)[j.val]!,?_⟩
  simpa only [port,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc] using z
private theorem span {a b z : Nat} (h : ((z ^^^ a) &&& (z ^^^ b)) = 0) :
    FacePacking.Between (assign a) (assign b) (assign z) := by
  intro v eq
  let k := 4*v.1.val+v.2.val
  change a.testBit k = b.testBit k at eq
  change z.testBit k = a.testBit k
  have ht := congrArg (fun x : Nat => x.testBit k) h
  simp only [Nat.testBit_and,Nat.testBit_xor] at ht
  cases ea : a.testBit k <;> cases eb : b.testBit k <;> cases ez : z.testBit k <;> simp_all
private theorem absorbed {π : List C} (h : IsDerivation (PHP 5 4) π) :
    ∀ a : V → Bool, (∀ c ∈ π, c ∈ PHP 5 4 → ClauseSat a c) →
      ∀ c ∈ π, ClauseSat a c := by
  induction h with
  | nil => simp
  | @ax π c hp hc ih =>
    intro a base d mem
    have tail (e) (he : e ∈ π) := base e (List.mem_cons_of_mem _ he)
    rcases List.mem_cons.mp mem with rfl|h
    · exact base d mem hc
    · exact ih a tail _ h
  | @res π p n c hp cp cn res ih =>
    intro a base d mem
    have tail (e) (he : e ∈ π) := base e (List.mem_cons_of_mem _ he)
    rcases List.mem_cons.mp mem with rfl|h
    · obtain ⟨v,_,_,r⟩ := res
      exact satResolve r (ih a tail p cp) (ih a tail n cn)
    · exact ih a tail _ h

theorem lower {π : List C} (refute : IsRefutation (PHP 5 4) π)
    (rep : ∀ i : Fin 95, ∃ c ∈ π, ¬ClauseSat (assign (port i).board) c ∧
       ∀ w, narrow w = true → evaluate (port i) w = true → ClauseSat (assign w) c) :
    140 ≤ π.length := by
  classical
  let test (i : Fin 95) (a : V → Bool) : Prop :=
    ∃ w, narrow w = true ∧ assign w = a ∧ evaluate (port i) w = true
  have cover (i) : ∃ c ∈ π, ¬ClauseSat (assign (port i).board) c ∧
      ∀ a, True → test i a → ClauseSat a c := by
    obtain ⟨c,mem,dead,sound⟩ := rep i
    refine ⟨c,mem,dead,?_⟩
    rintro a _ ⟨w,ok,rfl,h⟩
    exact sound w ok h
  have free (i : Fin 95) (c : C) (hc : c ∈ PHP 5 4)
      (dead : ¬ClauseSat (assign (port i).board) c) :
      ∃ a, True ∧ test i a ∧ ¬ClauseSat a c := by
    obtain ⟨j,rfl⟩ := listed hc
    have h := List.all_eq_true.mp (physicalRows i) j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',and_assoc] at h
    rcases h with bad|⟨ok,eval,fails⟩
    · exact False.elim (dead (judged_iff.mp bad))
    · let w := (rawWitness i.val)[j.val]!
      refine ⟨assign w,True.intro,⟨w,ok,rfl,eval⟩,?_⟩
      intro sat
      have con := judged_iff.mpr sat
      change judged w bank[j.val]! = false at fails
      rw [fails] at con
      contradiction
  have split (i j : Fin 95) (ne : i ≠ j) :
      ∃ a, True ∧ FacePacking.Between (assign (port i).board) (assign (port j).board) a ∧
        (test i a ∨ test j a) := by
    rcases lt_or_gt_of_ne ne with l|r
    · obtain ⟨z,hz,grid,st⟩ := pairWitnessValid (i:=j) (j:=i) l
      refine ⟨assign z,True.intro,span grid,?_⟩
      exact st.elim (fun e => Or.inl ⟨z,hz,rfl,e⟩) (fun e => Or.inr ⟨z,hz,rfl,e⟩)
    · obtain ⟨z,hz,grid,st⟩ := pairWitnessValid (i:=i) (j:=j) r
      have flip := span grid
      refine ⟨assign z,True.intro,?_,?_⟩
      · intro v vv
        exact (flip v vv.symm).trans vv.symm
      · exact st.elim (fun e => Or.inr ⟨z,hz,rfl,e⟩) (fun e => Or.inl ⟨z,hz,rfl,e⟩)
  obtain ⟨b,sub,nonraw,card⟩ := FacePacking.price (F:=PHP 5 4) π (fun _ => True) test
    (fun i => assign (port i).board) cover free split
  have axsub : axiomBank ⊆ π.toFinset := requiredAxioms (A:=π.toFinset) (π:=π) (by
    intro a ha
    exact absorbed refute.1 a (fun c h => ha c (List.mem_toFinset.mpr h))) refute.2
  have dis : Disjoint axiomBank b := Finset.disjoint_left.mpr (by
    intro c hc hb
    exact nonraw c hb ((mem_axiomBank _).mp hc))
  have hu : axiomBank ∪ b ⊆ π.toFinset := by
    intro c hc
    exact (Finset.mem_union.mp hc).elim (fun q => axsub q) (fun q => sub q)
  have n := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint dis,axiomBank_card] at n
  have m := List.toFinset_card_le (l:=π)
  have lo : 95 ≤ b.card := by simpa using card
  omega
end PEqualNP.Outside.L_pcx_167.FoldPhysical
