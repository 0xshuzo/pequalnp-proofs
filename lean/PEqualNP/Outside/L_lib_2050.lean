import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2050
open Classical

abbrev Site (a b : ℕ) := Fin a ⊕ Fin b
abbrev Pin (a b : ℕ) := Site a b → Option Bool
abbrev Reply (a b : ℕ) := Option (Finset (Site a b) × Finset (Site a b))

noncomputable def fam {a b : ℕ} (D : Finset (Fin a × Fin b)) (u : Pin a b) : Finset (Finset (Site a b)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Finset (Site a b))).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W)

noncomputable def ans {a b : ℕ} (D : Finset (Fin a × Fin b)) (u : Pin a b) : Reply a b :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if (fam D u).Nonempty then some (
    (Finset.univ : Finset (Site a b)).filter (fun v => ∀ W ∈ fam D u, v ∈ W),
    (Finset.univ : Finset (Site a b)).filter (fun v => ∃ W ∈ fam D u, v ∈ W))
  else none

noncomputable def width {a b : ℕ} (u : Pin a b) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Finset (Site a b)).filter (fun v => (u v).isSome)).card

noncomputable def mval {a b : ℕ} (H : Finset (Fin a × Fin b)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  H.powerset.sup (fun s =>
    if (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card then s.card else 0)

def Solve {a b : ℕ} (w p q e z : ℕ) (H : Finset (Fin a × Fin b)) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (f : Fin (p+q) → (Fin (p+q) → Option (Reply a b)) → Pin a b)
    (g : (Fin (p+q) → Option (Reply a b)) → Finset (Fin a × Fin b)), (∀ i t, width (f i t) ≤ w) ∧
  (∀ (i : Fin (p+q)) (s t : Fin (p+q) → Option (Reply a b)), (∀ j : Fin (p+q), j.val < p ∧ p ≤ i.val → s j = t j) → f i s = f i t) ∧
  ∀ D ⊆ H, ∀ t : Fin (p+q) → Option (Reply a b),
    ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isNone)).card ≤ z →
    ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isSome ∧ t i ≠ some (ans D (f i t)))).card ≤ e → g t = D

def Cond (w p q e z m : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  0 < w ∧ ∃ r : Fin m → Nat, Finset.univ.sum r = p ∧
  ∀ l v : Fin m → Nat, (∀ i, l i + 2*v i ≤ r i) →
  Finset.univ.sum l ≤ z → Finset.univ.sum v ≤ e →
  Finset.univ.sum (fun i : Fin m => if r i - l i - 2 * v i ≤ e - Finset.univ.sum v then
     2 * (e - Finset.univ.sum v) + (z - Finset.univ.sum l) + 1 - (r i - l i - 2 * v i) else 0) ≤ q
variable {a b : ℕ}

def Cons (D : Finset (Fin a × Fin b)) (u : Pin a b) : Prop :=
  ∀ i j, u (Sum.inl i) = some true → u (Sum.inr j) = some false → (i,j) ∈ D

noncomputable def lo (D : Finset (Fin a × Fin b)) (u : Pin a b) : Finset (Site a b) :=
  Finset.univ.filter (fun v => u v = some true ∨
    ∃ i j, v = Sum.inr j ∧ u (Sum.inl i) = some true ∧ (i,j) ∉ D)

noncomputable def hi (D : Finset (Fin a × Fin b)) (u : Pin a b) : Finset (Site a b) :=
  Finset.univ.filter (fun v => u v ≠ some false ∧
    ∀ i j, v = Sum.inl i → u (Sum.inr j) = some false → (i,j) ∈ D)

lemma mem_lo {D : Finset (Fin a × Fin b)} {u : Pin a b} {v : Site a b} :
    v ∈ lo D u ↔ (u v = some true ∨ ∃ i j, v = Sum.inr j ∧ u (Sum.inl i) = some true ∧ (i,j) ∉ D) := by
  unfold lo; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

lemma mem_hi {D : Finset (Fin a × Fin b)} {u : Pin a b} {v : Site a b} :
    v ∈ hi D u ↔ (u v ≠ some false ∧ ∀ i j, v = Sum.inl i → u (Sum.inr j) = some false → (i,j) ∈ D) := by
  unfold hi; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

lemma mem_fam {D : Finset (Fin a × Fin b)} {u : Pin a b} {W : Finset (Site a b)} :
    W ∈ fam D u ↔ ((∀ v, u v = some true → v ∈ W) ∧ (∀ v, u v = some false → v ∉ W)) ∧
      ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W := by
  simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_left' ⟨fun h => ⟨fun v hv => ?_, fun v hv => ?_⟩, fun h v => ?_⟩
  · rcases h v with h1 | h1 <;> rw [hv] at h1
    · cases h1
    · simpa using (Option.some.inj h1).symm
  · rcases h v with h1 | h1 <;> rw [hv] at h1
    · cases h1
    · simpa using (Option.some.inj h1).symm
  · rcases hv : u v with _ | c
    · exact Or.inl rfl
    · right
      cases c
      · simp [h.2 v hv]
      · simp [h.1 v hv]

lemma pin_true {D : Finset (Fin a × Fin b)} {u : Pin a b} {W : Finset (Site a b)}
    (h : W ∈ fam D u) {v : Site a b} (hv : u v = some true) : v ∈ W :=
  (mem_fam.1 h).1.1 v hv

lemma pin_false {D : Finset (Fin a × Fin b)} {u : Pin a b} {W : Finset (Site a b)}
    (h : W ∈ fam D u) {v : Site a b} (hv : u v = some false) : v ∉ W :=
  (mem_fam.1 h).1.2 v hv

lemma cons_of {D : Finset (Fin a × Fin b)} {u : Pin a b} {W : Finset (Site a b)}
    (h : W ∈ fam D u) : Cons D u := by
  intro i j hi hj
  by_contra hij
  exact pin_false h hj ((mem_fam.1 h).2 i j hij (pin_true h hi))

lemma lo_mem {D : Finset (Fin a × Fin b)} {u : Pin a b} (hc : Cons D u) : lo D u ∈ fam D u := by
  rw [mem_fam]
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun i j hij hi => ?_⟩
  · simp [lo, hv]
  · simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and, hv, not_or, not_exists, not_and]
    refine ⟨by simp, ?_⟩
    rintro i j rfl h1 h2
    exact h2 (hc i j h1 hv)
  · simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with h1 | ⟨i', j', h1, _, _⟩
    · exact Or.inr ⟨i, j, rfl, h1, hij⟩
    · cases h1

lemma hi_mem {D : Finset (Fin a × Fin b)} {u : Pin a b} (hc : Cons D u) : hi D u ∈ fam D u := by
  rw [mem_fam]
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, fun i j hij hi' => ?_⟩
  · simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and, hv]
    refine ⟨by simp, ?_⟩
    rintro i j rfl h2
    exact hc i j hv h2
  · simp [hi, hv]
  · simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    refine ⟨fun h => hij (hi'.2 i j rfl h), fun i' j' h => ?_⟩
    cases h

lemma lo_sub {D : Finset (Fin a × Fin b)} {u : Pin a b} {W : Finset (Site a b)}
    (h : W ∈ fam D u) : lo D u ⊆ W := by
  intro v hv
  simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases hv with h1 | ⟨i, j, rfl, h1, h2⟩
  · exact pin_true h h1
  · exact (mem_fam.1 h).2 i j h2 (pin_true h h1)

lemma sub_hi {D : Finset (Fin a × Fin b)} {u : Pin a b} {W : Finset (Site a b)}
    (h : W ∈ fam D u) : W ⊆ hi D u := by
  intro v hv
  simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h1 => pin_false h h1 hv, ?_⟩
  rintro i j rfl h2
  by_contra h3
  exact pin_false h h2 ((mem_fam.1 h).2 i j h3 hv)

theorem ans_eq (D : Finset (Fin a × Fin b)) (u : Pin a b) :
    ans D u = if Cons D u then some (lo D u, hi D u) else none := by
  by_cases hc : Cons D u
  · have hne : (fam D u).Nonempty := ⟨_, lo_mem hc⟩
    unfold ans
    rw [if_pos hne, if_pos hc]
    congr 2
    · ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h _ (lo_mem hc), fun h W hW => lo_sub hW h⟩
    · ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨W, hW, h⟩ => sub_hi hW h, fun h => ⟨_, hi_mem hc, h⟩⟩
  · have hne : ¬ (fam D u).Nonempty := fun ⟨W, hW⟩ => hc (cons_of hW)
    unfold ans
    rw [if_neg hne, if_neg hc]

def rowPin (i : Fin a) : Pin a b := fun v => if v = Sum.inl i then some true else none
def colPin (j : Fin b) : Pin a b := fun v => if v = Sum.inr j then some false else none

lemma width_le_one_of {u : Pin a b} (x : Site a b) (h : ∀ v, v ≠ x → u v = none) : width u ≤ 1 := by
  unfold width
  calc _ ≤ ({x} : Finset (Site a b)).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        by_contra hvx
        rw [h v (by simpa using hvx)] at hv
        simp at hv
    _ = 1 := by simp

lemma width_rowPin (i : Fin a) : width (rowPin (b := b) i) ≤ 1 :=
  width_le_one_of (Sum.inl i) (fun v hv => by simp [rowPin, hv])

lemma width_colPin' (j : Fin b) : width (colPin (a := a) j) ≤ 1 :=
  width_le_one_of (Sum.inr j) (fun v hv => by simp [colPin, hv])

lemma lo_row (D : Finset (Fin a × Fin b)) (i : Fin a) (j : Fin b) :
    Sum.inr j ∈ lo D (rowPin i) ↔ (i,j) ∉ D := by
  simp only [mem_lo, rowPin]
  constructor
  · rintro (h | ⟨i', j', h1, h2, h3⟩)
    · simp at h
    · have : i' = i := by by_contra hne; simp [hne] at h2
      subst this; cases h1; exact h3
  · intro h; exact Or.inr ⟨i, j, rfl, by simp, h⟩

lemma hi_col (D : Finset (Fin a × Fin b)) (i : Fin a) (j : Fin b) :
    Sum.inl i ∈ hi D (colPin j) ↔ (i,j) ∈ D := by
  simp only [mem_hi, colPin]
  constructor
  · rintro ⟨_, h⟩; exact h i j rfl (by simp)
  · intro h
    refine ⟨by simp, ?_⟩
    intro i' j' h3 h4
    have h3' : i' = i := (Sum.inl.inj h3).symm
    have h4' : j' = j := by by_contra hne; simp [hne] at h4
    subst h3' h4'; exact h

lemma reveal_row {D D' : Finset (Fin a × Fin b)} (i : Fin a) (h : ans D (rowPin i) = ans D' (rowPin i))
    (j : Fin b) : (i,j) ∈ D ↔ (i,j) ∈ D' := by
  have hc : ∀ E : Finset (Fin a × Fin b), Cons E (rowPin i) := by
    intro E i' j' _ h2; simp [rowPin] at h2
  rw [ans_eq, ans_eq, if_pos (hc D), if_pos (hc D')] at h
  have h2 := Finset.ext_iff.1 (Prod.mk.inj (Option.some.inj h)).1 (Sum.inr j)
  rw [lo_row, lo_row] at h2
  exact not_iff_not.1 h2

lemma reveal_col {D D' : Finset (Fin a × Fin b)} (j : Fin b) (h : ans D (colPin j) = ans D' (colPin j))
    (i : Fin a) : (i,j) ∈ D ↔ (i,j) ∈ D' := by
  have hc : ∀ E : Finset (Fin a × Fin b), Cons E (colPin j) := by
    intro E i' j' h1 _; simp [colPin] at h1
  rw [ans_eq, ans_eq, if_pos (hc D), if_pos (hc D')] at h
  have h2 := Finset.ext_iff.1 (Prod.mk.inj (Option.some.inj h)).2 (Sum.inl i)
  rw [hi_col, hi_col] at h2
  exact h2

def OnlyL (u : Pin a b) (i0 : Fin a) : Prop := ∀ i, u (Sum.inl i) = some true ↔ i = i0
def OnlyR (u : Pin a b) (j0 : Fin b) : Prop := ∀ j, u (Sum.inr j) = some false ↔ j = j0

lemma lo_single_eq (u : Pin a b) (i0 : Fin a) (j0 : Fin b) (h : ¬ OnlyL u i0) :
    lo {(i0,j0)} u = lo ∅ u := by
  ext v; simp only [mem_lo]
  constructor
  · rintro (h1 | ⟨i, j, h1, h2, _⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨i, j, h1, h2, by simp⟩
  · rintro (h1 | ⟨i, j, h1, h2, _⟩)
    · exact Or.inl h1
    · right
      by_cases hi : i = i0
      · subst hi
        unfold OnlyL at h; push Not at h
        obtain ⟨i', hi'⟩ := h
        rcases hi' with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact ⟨i', j, h1, h3, by simp [h4]⟩
        · subst h4; exact absurd h2 h3
      · exact ⟨i, j, h1, h2, by simp [hi]⟩

lemma hi_single_eq (u : Pin a b) (i0 : Fin a) (j0 : Fin b) (h : ¬ OnlyR u j0) :
    hi {(i0,j0)} u = hi ∅ u := by
  ext v; simp only [mem_hi]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i j hv hj => ?_⟩
    exfalso
    have hj0 : j = j0 := by have := h2 i j hv hj; simp at this; exact this.2
    subst hj0
    unfold OnlyR at h; push Not at h
    obtain ⟨j', hj'⟩ := h
    rcases hj' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have := h2 i j' hv h3; simp at this; exact h4 this.2
    · subst h4; exact h3 hj
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i j hv hj => ?_⟩
    have := h2 i j hv hj; simp at this

lemma sens (u : Pin a b) (i0 : Fin a) (j0 : Fin b) (h : ans {(i0,j0)} u ≠ ans ∅ u) :
    (OnlyL u i0 ∨ OnlyR u j0) ∧
    (((∃ i, u (Sum.inl i) = some true) ∧ ∃ j, u (Sum.inr j) = some false) → OnlyL u i0 ∧ OnlyR u j0) := by
  rw [ans_eq, ans_eq] at h
  by_cases hA : (∃ i, u (Sum.inl i) = some true) ∧ ∃ j, u (Sum.inr j) = some false
  · have h0 : ¬ Cons ∅ u := by
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hA
      intro hc; have := hc i j hi hj; simp at this
    have h1 : Cons {(i0,j0)} u := by
      by_contra h1; rw [if_neg h0, if_neg h1] at h; exact h rfl
    have hL : OnlyL u i0 := by
      obtain ⟨⟨i1, hi1⟩, ⟨j1, hj1⟩⟩ := hA
      intro i; constructor
      · intro hi; have := h1 i j1 hi hj1; simp at this; exact this.1
      · intro hi; subst hi; have := h1 i1 j1 hi1 hj1; simp at this; rw [← this.1]; exact hi1
    have hR : OnlyR u j0 := by
      obtain ⟨⟨i1, hi1⟩, ⟨j1, hj1⟩⟩ := hA
      intro j; constructor
      · intro hj; have := h1 i1 j hi1 hj; simp at this; exact this.2
      · intro hj; subst hj; have := h1 i1 j1 hi1 hj1; simp at this; rw [← this.2]; exact hj1
    exact ⟨Or.inl hL, fun _ => ⟨hL, hR⟩⟩
  · refine ⟨?_, fun h' => absurd h' hA⟩
    have h0 : Cons ∅ u := by
      intro i j hi hj; exact absurd ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hA
    have h1 : Cons {(i0,j0)} u := by
      intro i j hi hj; exact absurd ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hA
    by_contra hn; push Not at hn
    rw [if_pos h0, if_pos h1, lo_single_eq u i0 j0 hn.1, hi_single_eq u i0 j0 hn.2] at h
    exact h rfl

lemma sens_unique (u : Pin a b) (e1 e2 : Fin a × Fin b) (h1 : e1.1 ≠ e2.1) (h2 : e1.2 ≠ e2.2)
    (s1 : ans {e1} u ≠ ans ∅ u) (s2 : ans {e2} u ≠ ans ∅ u) : False := by
  obtain ⟨i1, j1⟩ := e1; obtain ⟨i2, j2⟩ := e2
  simp only at h1 h2
  obtain ⟨c1, d1⟩ := sens u i1 j1 s1
  obtain ⟨c2, d2⟩ := sens u i2 j2 s2
  have LL : OnlyL u i1 → OnlyL u i2 → False := fun x y => h1 ((y i1).1 ((x i1).2 rfl))
  have RR : OnlyR u j1 → OnlyR u j2 → False := fun x y => h2 ((y j1).1 ((x j1).2 rfl))
  rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
  · exact LL c1 c2
  · exact LL c1 (d2 ⟨⟨i1, (c1 i1).2 rfl⟩, ⟨j2, (c2 j2).2 rfl⟩⟩).1
  · exact LL (d1 ⟨⟨i2, (c2 i2).2 rfl⟩, ⟨j1, (c1 j1).2 rfl⟩⟩).1 c2
  · exact RR c1 c2

lemma ans_nopin (D D' : Finset (Fin a × Fin b)) :
    ans D (fun _ => none) = ans D' (fun _ => none) := by
  have hc : ∀ E : Finset (Fin a × Fin b), Cons E (fun _ => none) := by
    intro E i j hi; simp at hi
  rw [ans_eq, ans_eq, if_pos (hc D), if_pos (hc D')]
  congr 2
  · ext v; simp [mem_lo]
  · ext v; simp [mem_hi]

lemma nopin_of_width {u : Pin a b} (h : width u = 0) : u = fun _ => none := by
  unfold width at h
  rw [Finset.card_eq_zero] at h
  funext v
  have := congrArg (fun s => v ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, eq_iff_iff, iff_false] at this
  simpa using this

lemma width_nopin : width (fun _ : Site a b => (none : Option Bool)) = 0 := by
  unfold width; simp

section Arith
variable {m : ℕ}

noncomputable def req (g E Z : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if g ≤ E then 2*E+Z+1-g else 0

def Good (r : Fin m → ℕ) (q e z : ℕ) : Prop :=
  ∀ l v : Fin m → ℕ, (∀ i, l i + 2*v i ≤ r i) → Finset.univ.sum l ≤ z → Finset.univ.sum v ≤ e →
    Finset.univ.sum (fun i => req (r i - l i - 2*v i) (e - Finset.univ.sum v) (z - Finset.univ.sum l)) ≤ q

lemma cond_iff (w p q e z : ℕ) : Cond w p q e z m ↔ 0 < w ∧ ∃ r : Fin m → ℕ, Finset.univ.sum r = p ∧ Good r q e z :=
  Iff.rfl

lemma req_anti {g g' E Z : ℕ} (h : g ≤ g') : req g' E Z ≤ req g E Z := by
  unfold req
  split_ifs <;> omega

lemma req_monoZ {g E Z Z' : ℕ} (h : Z ≤ Z') : req g E Z ≤ req g E Z' := by
  unfold req
  split_ifs <;> omega

lemma req_monoE {g E E' Z : ℕ} (h : E ≤ E') : req g E Z ≤ req g E' Z := by
  unfold req
  split_ifs <;> omega

lemma req_pos {g E Z : ℕ} (h : 0 < req g E Z) : g ≤ E ∧ req g E Z = 2*E+Z+1-g := by
  unfold req at *
  split_ifs at * <;> omega

lemma req_zero (E Z : ℕ) : req 0 E Z = 2*E+Z+1 := by
  unfold req; rw [if_pos (Nat.zero_le _)]; omega

lemma req_one (E Z : ℕ) : req 1 (E+1) Z = 2*E+Z+2 := by
  unfold req; rw [if_pos (by omega)]; omega

lemma sum_pred (f : Fin m → ℕ) (k : Fin m) (hk : 1 ≤ f k) :
    Finset.univ.sum (fun i => if i = k then f k - 1 else f i) + 1 = Finset.univ.sum f := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add _ f (Finset.mem_univ k)]
  have h2 : ∑ i ∈ Finset.univ.erase k, (if i = k then f k - 1 else f i) = ∑ i ∈ Finset.univ.erase k, f i :=
    Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))
  rw [h2, if_pos rfl]; omega

lemma sum_add_at (f : Fin m → ℕ) (k : Fin m) (d : ℕ) :
    Finset.univ.sum (fun i => if i = k then f i + d else f i) = Finset.univ.sum f + d := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add _ f (Finset.mem_univ k)]
  have h2 : ∑ i ∈ Finset.univ.erase k, (if i = k then f i + d else f i) = ∑ i ∈ Finset.univ.erase k, f i :=
    Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))
  rw [h2, if_pos rfl]; omega

lemma good_succ {r : Fin m → ℕ} {q e z : ℕ} (k0 : Fin m) (h : Good r q e z) :
    Good (fun i => if i = k0 then r i + 1 else r i) q e z := by
  intro l v hadm hl hv
  by_cases hA : l k0 + 2 * v k0 ≤ r k0
  · have hadm' : ∀ i, l i + 2*v i ≤ r i := by
      intro i; by_cases hi : i = k0
      · subst hi; exact hA
      · have := hadm i; simp only [hi, if_false] at this; exact this
    refine le_trans (Finset.sum_le_sum fun i _ => req_anti ?_) (h l v hadm' hl hv)
    simp only []; split_ifs <;> omega
  · have hk := hadm k0
    simp only [↓reduceIte] at hk
    by_cases hB : 1 ≤ l k0
    · set l' : Fin m → ℕ := fun i => if i = k0 then l k0 - 1 else l i with hl'
      have hs : Finset.univ.sum l' + 1 = Finset.univ.sum l := sum_pred l k0 hB
      have hadm' : ∀ i, l' i + 2*v i ≤ r i := by
        intro i; by_cases hi : i = k0
        · subst hi; simp only [hl', if_pos rfl]; omega
        · have := hadm i; simp only [hl', hi, if_false] at this ⊢; exact this
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h l' v hadm' (by omega) hv)
      by_cases hi : i = k0
      · subst hi
        rw [show l' i = l i - 1 by simp [hl'], show (fun j => if j = i then r j + 1 else r j) i = r i + 1 by simp]
        exact le_trans (req_anti (by omega)) (req_monoZ (by omega))
      · rw [show l' i = l i by simp [hl', hi], show (fun j => if j = k0 then r j + 1 else r j) i = r i by simp [hi]]
        exact req_monoZ (by omega)
    · set v' : Fin m → ℕ := fun i => if i = k0 then v k0 - 1 else v i with hv'
      have hB1 : 1 ≤ v k0 := by omega
      have hs : Finset.univ.sum v' + 1 = Finset.univ.sum v := sum_pred v k0 hB1
      have hadm' : ∀ i, l i + 2*v' i ≤ r i := by
        intro i; by_cases hi : i = k0
        · subst hi; simp only [hv', ↓reduceIte]; omega
        · have := hadm i; simp only [hv', hi, if_false] at this ⊢; exact this
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h l v' hadm' hl (by omega))
      by_cases hi : i = k0
      · subst hi
        rw [show v' i = v i - 1 by simp [hv'], show (fun j => if j = i then r j + 1 else r j) i = r i + 1 by simp]
        have e1 : r i + 1 - l i - 2 * v i = 0 := by omega
        have e2 : r i - l i - 2 * (v i - 1) = 1 := by omega
        have e3 : e - Finset.univ.sum v' = (e - Finset.univ.sum v) + 1 := by omega
        rw [e1, e2, e3, req_zero, req_one]; omega
      · rw [show v' i = v i by simp [hv', hi], show (fun j => if j = k0 then r j + 1 else r j) i = r i by simp [hi]]
        exact req_monoE (by omega)

lemma good_pad {r : Fin m → ℕ} {q e z : ℕ} (k0 : Fin m) (h : Good r q e z) (d : ℕ) :
    Good (fun i => if i = k0 then r i + d else r i) q e z := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have := good_succ k0 ih
    convert this using 2 with i
    split_ifs <;> omega

end Arith

section Lower

lemma sum_card_le_of_disj {ι β : Type*} [Fintype ι] [DecidableEq β] (S : ι → Finset β) (U : Finset β)
    (hsub : ∀ k, S k ⊆ U) (hd : ∀ k1 k2 x, x ∈ S k1 → x ∈ S k2 → k1 = k2) :
    ∑ k, (S k).card ≤ U.card := by
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 fun k _ => hsub k)
  · intro k1 _ k2 _ hne
    exact Finset.disjoint_left.2 fun x h1 h2 => hne (hd k1 k2 x h1 h2)

lemma card_batch1 (p q : ℕ) : (Finset.univ.filter (fun i : Fin (p+q) => i.val < p)).card ≤ p := by
  calc _ ≤ (Finset.range p).card :=
        Finset.card_le_card_of_injOn (fun i => i.val) (fun i hi => by simp at hi ⊢; exact hi)
          (fun i _ j _ h => Fin.ext h)
    _ = p := Finset.card_range p

lemma card_batch2 (p q : ℕ) : (Finset.univ.filter (fun i : Fin (p+q) => p ≤ i.val)).card ≤ q := by
  calc _ ≤ (Finset.range q).card :=
        Finset.card_le_card_of_injOn (fun i => i.val - p) (fun i hi => by simp at hi ⊢; omega)
          (fun i hi j hj h => by simp at hi hj h; exact Fin.ext (by omega))
    _ = q := Finset.card_range q

lemma matching_exists (H : Finset (Fin a × Fin b)) (hH : H ≠ ∅) :
    0 < mval H ∧ ∃ E : Fin (mval H) → Fin a × Fin b, (∀ k, E k ∈ H) ∧
      ∀ k1 k2, k1 ≠ k2 → (E k1).1 ≠ (E k2).1 ∧ (E k1).2 ≠ (E k2).2 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hH
  have hpos : 1 ≤ mval H := by
    unfold mval
    refine le_trans ?_ (Finset.le_sup (Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hx)))
    simp
  refine ⟨hpos, ?_⟩
  unfold mval at hpos ⊢
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup H.powerset ⟨∅, Finset.empty_mem_powerset _⟩
    (fun s : Finset (Fin a × Fin b) =>
      if (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card then s.card else 0)
  rw [hsup] at hpos ⊢
  have hcond : (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card := by
    by_contra hn; rw [if_neg hn] at hpos; exact absurd hpos (Nat.not_succ_le_zero 0)
  rw [if_pos hcond]
  have hinj1 := Finset.card_image_iff.1 hcond.1
  have hinj2 := Finset.card_image_iff.1 hcond.2
  refine ⟨fun k => (s.equivFin.symm k).1, fun k => Finset.mem_powerset.1 hs (s.equivFin.symm k).2, ?_⟩
  intro k1 k2 hne
  have hne' : (s.equivFin.symm k1).1 ≠ (s.equivFin.symm k2).1 := by
    intro h; exact hne (s.equivFin.symm.injective (Subtype.ext h))
  exact ⟨fun h => hne' (hinj1 (s.equivFin.symm k1).2 (s.equivFin.symm k2).2 h),
    fun h => hne' (hinj2 (s.equivFin.symm k1).2 (s.equivFin.symm k2).2 h)⟩

theorem lower {w p q e z : ℕ} {H : Finset (Fin a × Fin b)} (hS : Solve w p q e z H) (hH : H ≠ ∅) :
    Cond w p q e z (mval H) := by
  obtain ⟨hm, E, hEH, hEd⟩ := matching_exists H hH
  obtain ⟨f, g, hw, had, hc⟩ := hS
  have hwpos : 0 < w := by
    by_contra hw0
    have h0 : ∀ i t, f i t = fun _ => none := fun i t => nopin_of_width (by have := hw i t; omega)
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hH
    set t : Fin (p+q) → Option (Reply a b) := fun _ => some (ans ∅ (fun _ => none)) with ht
    have key : ∀ D ⊆ H, g t = D := by
      intro D hD
      apply hc D hD t
      · refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
        intro i hi; simp [ht] at hi
      · refine le_trans (Finset.card_le_card (t := ∅) ?_) (by simp)
        intro i hi
        simp only [Finset.mem_filter] at hi
        exact absurd (by rw [h0, ht]; exact congrArg some (ans_nopin ∅ D)) hi.2.2
    have h1 := key ∅ (Finset.empty_subset _)
    have h2 := key {x} (Finset.singleton_subset_iff.2 hx)
    rw [h1] at h2; exact Finset.singleton_ne_empty x h2.symm
  set t0 : Fin (p+q) → Option (Reply a b) := fun _ => none with ht0
  have hf1 : ∀ i t, i.val < p → f i t = f i t0 := fun i t hi => had i t t0 (fun j hj => absurd hj.2 (by omega))
  have hfix2 : ∀ i (s t : Fin (p+q) → Option (Reply a b)), (∀ j : Fin (p+q), j.val < p → s j = t j) →
      f i s = f i t := fun i s t h => had i s t (fun j hj => h j hj.1)
  have huniq : ∀ u k1 k2, ans {E k1} u ≠ ans ∅ u → ans {E k2} u ≠ ans ∅ u → k1 = k2 := by
    intro u k1 k2 h1 h2; by_contra hne
    exact sens_unique u (E k1) (E k2) (hEd k1 k2 hne).1 (hEd k1 k2 hne).2 h1 h2
  set S : Fin (mval H) → Finset (Fin (p+q)) :=
    fun k => Finset.univ.filter (fun i => i.val < p ∧ ans {E k} (f i t0) ≠ ans ∅ (f i t0)) with hSdef
  have hSd : ∀ k1 k2 i, i ∈ S k1 → i ∈ S k2 → k1 = k2 := by
    intro k1 k2 i h1 h2
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact huniq _ k1 k2 h1.2 h2.2
  have hr'sum : ∑ k, (S k).card ≤ p :=
    le_trans (sum_card_le_of_disj S (Finset.univ.filter (fun i : Fin (p+q) => i.val < p))
      (fun k i hi => by simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1) hSd)
      (card_batch1 p q)
  have hgood : Good (fun k => (S k).card) q e z := by
    intro l v hadm hl hv
    by_contra hlt
    rw [not_le] at hlt
    choose Ls hLsub hLcard using fun k => Finset.exists_subset_card_eq (s := S k) (n := l k)
      (by have := hadm k; simp only at this; omega)
    choose Vs hVsub hVcard using fun k => Finset.exists_subset_card_eq (s := S k \ Ls k) (n := v k)
      (by rw [Finset.card_sdiff_of_subset (hLsub k), hLcard k]; have := hadm k; simp only at this; omega)
    set t1 : Fin (p+q) → Option (Reply a b) := fun i =>
      if ∃ k, i ∈ Ls k then none else
      if h : ∃ k, i ∈ Vs k then some (ans {E h.choose} (f i t0)) else some (ans ∅ (f i t0)) with ht1
    set Q : Fin (mval H) → Finset (Fin (p+q)) :=
      fun k => Finset.univ.filter (fun i => p ≤ i.val ∧ ans {E k} (f i t1) ≠ ans ∅ (f i t1)) with hQdef
    have hQsum : ∑ k, (Q k).card ≤ q :=
      le_trans (sum_card_le_of_disj Q (Finset.univ.filter (fun i : Fin (p+q) => p ≤ i.val))
        (fun k i hi => by simp only [hQdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1)
        (fun k1 k2 i h1 h2 => by
          simp only [hQdef, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact huniq _ k1 k2 h1.2 h2.2))
        (card_batch2 p q)
    obtain ⟨ks, -, hks⟩ := Finset.exists_lt_of_sum_lt (lt_of_le_of_lt hQsum hlt)
    obtain ⟨hgap, hreq⟩ := req_pos (lt_of_le_of_lt (Nat.zero_le _) hks)
    rw [hreq] at hks
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq (s := Q ks)
      (n := min (z - Finset.univ.sum l) (Q ks).card) (min_le_right _ _)
    obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq (s := Q ks \ Y)
      (n := min (e - Finset.univ.sum v) ((Q ks).card - min (z - Finset.univ.sum l) (Q ks).card))
      (by rw [Finset.card_sdiff_of_subset hYsub, hYcard]; exact min_le_right _ _)
    set t : Fin (p+q) → Option (Reply a b) := fun i =>
      if i.val < p then t1 i else if i ∈ Y then none else
      if i ∈ X then some (ans {E ks} (f i t1)) else some (ans ∅ (f i t1)) with ht
    have hft : ∀ i, f i t = f i t1 := by
      intro i; apply hfix2; intro j hj; simp [ht, hj]
    have hA : g t = ∅ := by
      apply hc ∅ (Finset.empty_subset _) t
      · refine le_trans (Finset.card_le_card (t := (Finset.univ.biUnion Ls) ∪ Y) ?_) ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          by_cases hip : i.val < p
          · left; by_contra hn
            simp only [ht, hip, if_true, ht1, hn, if_false] at hi
            split_ifs at hi <;> simp at hi
          · right; by_contra hn
            simp only [ht, hip, hn, if_false] at hi
            split_ifs at hi <;> simp at hi
        · calc _ ≤ (Finset.univ.biUnion Ls).card + Y.card := Finset.card_union_le _ _
            _ ≤ ∑ k, (Ls k).card + Y.card := by gcongr; exact Finset.card_biUnion_le
            _ ≤ z := by
              rw [Finset.sum_congr rfl (fun k _ => hLcard k), hYcard]
              have : ∑ k, l k = Finset.univ.sum l := rfl
              omega
      · refine le_trans (Finset.card_le_card (t := (Finset.univ.biUnion Vs) ∪ X) ?_) ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hft i] at hi
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          by_cases hip : i.val < p
          · left; by_contra hn
            rw [hf1 i t1 hip] at hi
            simp only [ht, hip, if_true, ht1] at hi
            split_ifs at hi
            all_goals first | (simp at hi; done) | exact hn ‹∃ k, i ∈ Vs k› | exact hi.2 rfl
          · right; by_contra hn
            simp only [ht, hip, if_false, hn] at hi
            split_ifs at hi with h1
            · simp at hi
            · exact hi.2 rfl
        · calc _ ≤ (Finset.univ.biUnion Vs).card + X.card := Finset.card_union_le _ _
            _ ≤ ∑ k, (Vs k).card + X.card := by gcongr; exact Finset.card_biUnion_le
            _ ≤ e := by
              rw [Finset.sum_congr rfl (fun k _ => hVcard k), hXcard]
              have : ∑ k, v k = Finset.univ.sum v := rfl
              omega
    have hB : g t = {E ks} := by
      apply hc {E ks} (Finset.singleton_subset_iff.2 (hEH ks)) t
      · refine le_trans (Finset.card_le_card (t := (Finset.univ.biUnion Ls) ∪ Y) ?_) ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          by_cases hip : i.val < p
          · left; by_contra hn
            simp only [ht, hip, if_true, ht1, hn, if_false] at hi
            split_ifs at hi <;> simp at hi
          · right; by_contra hn
            simp only [ht, hip, hn, if_false] at hi
            split_ifs at hi <;> simp at hi
        · calc _ ≤ (Finset.univ.biUnion Ls).card + Y.card := Finset.card_union_le _ _
            _ ≤ ∑ k, (Ls k).card + Y.card := by gcongr; exact Finset.card_biUnion_le
            _ ≤ z := by
              rw [Finset.sum_congr rfl (fun k _ => hLcard k), hYcard]
              have : ∑ k, l k = Finset.univ.sum l := rfl
              omega
      · refine le_trans (Finset.card_le_card (t := ((Finset.univ.erase ks).biUnion Vs ∪
            ((S ks \ Ls ks) \ Vs ks)) ∪ ((Q ks \ Y) \ X)) ?_) ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hft i] at hi
          by_cases hip : i.val < p
          · rw [hf1 i t1 hip] at hi
            simp only [ht, hip, if_true, ht1] at hi
            split_ifs at hi with h1 h2
            · simp at hi
            · have hk := h2.choose_spec
              by_cases hks' : h2.choose = ks
              · exact absurd (by rw [hks']) hi.2
              · apply Finset.mem_union_left; apply Finset.mem_union_left
                exact Finset.mem_biUnion.2 ⟨h2.choose, Finset.mem_erase.2 ⟨hks', Finset.mem_univ _⟩, hk⟩
            · by_cases hiS : i ∈ S ks
              · apply Finset.mem_union_left; apply Finset.mem_union_right
                exact Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hiS, fun h => h1 ⟨ks, h⟩⟩, fun h => h2 ⟨ks, h⟩⟩
              · exfalso; apply hi.2
                have hns : ¬ (ans {E ks} (f i t0) ≠ ans ∅ (f i t0)) := fun hs => hiS (by
                  simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hip, hs⟩)
                exact congrArg some (not_not.1 hns).symm
          · simp only [ht, hip, if_false] at hi
            split_ifs at hi with h1 h2
            · simp at hi
            · exact absurd rfl hi.2
            · apply Finset.mem_union_right
              by_cases hiQ : i ∈ Q ks
              · exact Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hiQ, h1⟩, h2⟩
              · exfalso; apply hi.2
                have hns : ¬ (ans {E ks} (f i t1) ≠ ans ∅ (f i t1)) := fun hs => hiQ (by
                  simp only [hQdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, hs⟩)
                exact congrArg some (not_not.1 hns).symm
        · have hak := hadm ks
          simp only at hak
          calc _ ≤ ((Finset.univ.erase ks).biUnion Vs ∪ ((S ks \ Ls ks) \ Vs ks)).card
                + ((Q ks \ Y) \ X).card := Finset.card_union_le _ _
            _ ≤ ((Finset.univ.erase ks).biUnion Vs).card + ((S ks \ Ls ks) \ Vs ks).card
                + ((Q ks \ Y) \ X).card := by gcongr; exact Finset.card_union_le _ _
            _ ≤ ∑ k ∈ Finset.univ.erase ks, (Vs k).card + ((S ks).card - l ks - v ks)
                + ((Q ks).card - min (z - Finset.univ.sum l) (Q ks).card
                  - min (e - Finset.univ.sum v) ((Q ks).card - min (z - Finset.univ.sum l) (Q ks).card)) := by
                gcongr
                · exact Finset.card_biUnion_le
                · rw [Finset.card_sdiff_of_subset (hVsub ks), Finset.card_sdiff_of_subset (hLsub ks),
                    hLcard, hVcard]
                · rw [Finset.card_sdiff_of_subset hXsub, Finset.card_sdiff_of_subset hYsub, hYcard, hXcard]
            _ ≤ e := by
                have e2 : ∑ k ∈ Finset.univ.erase ks, (Vs k).card + v ks = Finset.univ.sum v := by
                  rw [Finset.sum_congr rfl (fun k _ => hVcard k)]; exact Finset.sum_erase_add _ _ (Finset.mem_univ ks)
                beta_reduce at hgap hks
                omega
    rw [hA] at hB
    exact Finset.singleton_ne_empty _ hB.symm
  rw [cond_iff]
  refine ⟨hwpos, fun k => if k = ⟨0, hm⟩ then (S k).card + (p - ∑ k, (S k).card) else (S k).card, ?_,
    good_pad _ hgood _⟩
  rw [sum_add_at]; omega

end Lower

section Upper

lemma card_sigma_fst {m : ℕ} (n : Fin m → ℕ) (k : Fin m) :
    ((Finset.univ : Finset ((k : Fin m) × Fin (n k))).filter (fun x => x.1 = k)).card = n k := by
  have : (Finset.univ : Finset ((k : Fin m) × Fin (n k))).filter (fun x => x.1 = k) =
      (Finset.univ : Finset (Fin (n k))).map ⟨Sigma.mk k, sigma_mk_injective⟩ := by
    ext ⟨k', y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨y, rfl⟩
    · rintro ⟨y', h⟩; exact (Sigma.mk.inj_iff.1 h).1.symm
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma assign {m : ℕ} (n : Fin m → ℕ) (T o N : ℕ) (hN : ∑ k, n k ≤ N) (hT : o + N ≤ T) :
    ∃ u : Fin T → Option (Fin m), (∀ i k, u i = some k → o ≤ i.val ∧ i.val < o + N) ∧
      ∀ k, (Finset.univ.filter (fun i => u i = some k)).card = n k := by
  let e := (finSigmaFinEquiv (n := n))
  refine ⟨fun i => if h : o ≤ i.val ∧ i.val - o < ∑ k, n k then some (e.symm ⟨i.val - o, h.2⟩).1 else none,
    ?_, ?_⟩
  · intro i k h
    by_cases hc : o ≤ i.val ∧ i.val - o < ∑ k, n k
    · omega
    · simp [hc] at h
  · intro k
    rw [← card_sigma_fst n k]
    apply Finset.card_bij (fun i hi => e.symm ⟨i.val - o, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        split_ifs at hi with hc
        exact hc.2⟩)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      split_ifs at hi with hc
      · exact Option.some.inj hi
    · intro i1 h1 i2 h2 h
      have h' := congrArg (fun x => (e x).val) h
      simp only [Equiv.apply_symm_apply] at h'
      have g1 : o ≤ i1.val := by
        have h1' := (Finset.mem_filter.1 h1).2
        simp only at h1'
        split_ifs at h1' with hc
        · exact hc.1
      have g2 : o ≤ i2.val := by
        have h2' := (Finset.mem_filter.1 h2).2
        simp only at h2'
        split_ifs at h2' with hc
        · exact hc.1
      exact Fin.ext (by omega)
    · intro x hx
      have hlt : o + (e x).val < T := by have := (e x).isLt; omega
      refine ⟨⟨o + (e x).val, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hc : o ≤ o + (e x).val ∧ o + (e x).val - o < ∑ k, n k := ⟨by omega, by simp⟩
        rw [dif_pos hc]
        simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
        rw [hx]
      · simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]

lemma mval_ge {H Mt : Finset (Fin a × Fin b)} (hsub : Mt ⊆ H) (h1 : Set.InjOn Prod.fst (Mt : Set (Fin a × Fin b)))
    (h2 : Set.InjOn Prod.snd (Mt : Set (Fin a × Fin b))) : Mt.card ≤ mval H := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold mval
  refine le_trans ?_ (Finset.le_sup (Finset.mem_powerset.2 hsub))
  rw [if_pos ⟨Finset.card_image_of_injOn h1, Finset.card_image_of_injOn h2⟩]

lemma konig (H : Finset (Fin a × Fin b)) :
    ∃ C : Finset (Site a b), C.card ≤ mval H ∧ ∀ x ∈ H, Sum.inl x.1 ∈ C ∨ Sum.inr x.2 ∈ C := by
  let nb : Finset (Fin a) → Finset (Fin b) := fun S => Finset.univ.filter (fun j => ∃ i ∈ S, (i,j) ∈ H)
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset (Fin a)))
    (fun S => (S.card : ℤ) - (nb S).card) Finset.univ_nonempty
  have hnb0 : nb ∅ = ∅ := by ext j; simp [nb]
  have h0 := hS ∅ (Finset.mem_univ _)
  rw [hnb0] at h0
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at h0
  have hSle : (nb S).card ≤ S.card := by omega
  set δ := S.card - (nb S).card with hδdef
  have hδ : ∀ s, s.card ≤ (nb s).card + δ := by
    intro s; have := hS s (Finset.mem_univ _); omega
  have hSa : S.card ≤ a := by
    calc S.card ≤ (Finset.univ : Finset (Fin a)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = a := by simp
  let t : Fin a → Finset (Fin b ⊕ Fin δ) := fun i =>
    (Finset.univ.filter (fun j => (i,j) ∈ H)).image Sum.inl ∪ Finset.univ.image Sum.inr
  have hall : ∀ s : Finset (Fin a), s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s = ∅
    · simp [hs]
    obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.2 hs
    have hsub : (nb s).image Sum.inl ∪ (Finset.univ : Finset (Fin δ)).image Sum.inr ⊆ s.biUnion t := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, nb, Finset.mem_filter] at hy
      rcases hy with ⟨j, ⟨i, hi, hij⟩, rfl⟩ | ⟨d, rfl⟩
      · exact Finset.mem_biUnion.2 ⟨i, hi, by simp [t, hij]⟩
      · exact Finset.mem_biUnion.2 ⟨i0, hi0, by simp [t]⟩
    have hcard : ((nb s).image Sum.inl ∪ (Finset.univ : Finset (Fin δ)).image Sum.inr).card = (nb s).card + δ := by
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
      · simp
      · rw [Finset.disjoint_left]; intro y h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
    have := Finset.card_le_card hsub
    have := hδ s
    omega
  obtain ⟨φ, hφinj, hφt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let Mt := (Finset.univ : Finset (Fin a × Fin b)).filter (fun x => φ x.1 = Sum.inl x.2)
  have hMtH : Mt ⊆ H := by
    intro x hx
    simp only [Mt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have := hφt x.1
    rw [hx] at this
    simp [t] at this
    exact this
  have hinj1 : Set.InjOn Prod.fst (Mt : Set (Fin a × Fin b)) := by
    intro x hx y hy h
    simp only [Mt, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    have : (Sum.inl x.2 : Fin b ⊕ Fin δ) = Sum.inl y.2 := by rw [← hx, ← hy, h]
    exact Prod.ext h (Sum.inl_injective this)
  have hinj2 : Set.InjOn Prod.snd (Mt : Set (Fin a × Fin b)) := by
    intro x hx y hy h
    simp only [Mt, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    have : φ x.1 = φ y.1 := by rw [hx, hy, h]
    exact Prod.ext (hφinj this) h
  let R := (Finset.univ : Finset (Fin a)).filter (fun i => ∃ d, φ i = Sum.inr d)
  have hR : R.card ≤ δ := by
    calc R.card ≤ ((Finset.univ : Finset (Fin δ)).image Sum.inr : Finset (Fin b ⊕ Fin δ)).card :=
          Finset.card_le_card_of_injOn φ (fun i hi => by
            simp only [R, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
            obtain ⟨d, hd⟩ := hi
            simp [hd]) hφinj.injOn
      _ ≤ (Finset.univ : Finset (Fin δ)).card := Finset.card_image_le
      _ = δ := by simp
  have hcov : (Finset.univ : Finset (Fin a)) ⊆ Mt.image Prod.fst ∪ R := by
    intro i _
    rcases hφ : φ i with j | d
    · apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨(i, j), by simp [Mt, hφ], rfl⟩
    · apply Finset.mem_union_right
      simp [R, hφ]
  have hMt : a ≤ Mt.card + δ := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le (Mt.image Prod.fst) R
    have h3 : (Mt.image Prod.fst).card ≤ Mt.card := Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hm := mval_ge hMtH hinj1 hinj2
  refine ⟨(Finset.univ \ S).image Sum.inl ∪ (nb S).image Sum.inr, ?_, ?_⟩
  · calc _ ≤ ((Finset.univ \ S).image Sum.inl : Finset (Site a b)).card
          + ((nb S).image Sum.inr : Finset (Site a b)).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ \ S).card + (nb S).card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ mval H := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          omega
  · intro x hx
    by_cases hxS : x.1 ∈ S
    · right
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨x.2, by simp [nb]; exact ⟨x.1, hxS, hx⟩, rfl⟩)
    · left
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨x.1, by simp [hxS], rfl⟩)

lemma cover_pins (H : Finset (Fin a × Fin b)) :
    ∃ P : Fin (mval H) → Pin a b, (∀ k, width (P k) ≤ 1) ∧
      ∀ D D' : Finset (Fin a × Fin b), D ⊆ H → D' ⊆ H → (∀ k, ans D (P k) = ans D' (P k)) → D = D' := by
  obtain ⟨C, hC, hcov⟩ := konig H
  let pinOf : Site a b → Pin a b := fun c => Sum.elim (fun i => rowPin i) (fun j => colPin j) c
  let P : Fin (mval H) → Pin a b := fun k =>
    if h : k.val < C.card then pinOf (C.equivFin.symm ⟨k.val, h⟩) else fun _ => none
  have hP : ∀ c ∈ C, ∃ k, P k = pinOf c := by
    intro c hc
    have hlt : (C.equivFin ⟨c, hc⟩).val < mval H := lt_of_lt_of_le (C.equivFin ⟨c, hc⟩).isLt hC
    refine ⟨⟨(C.equivFin ⟨c, hc⟩).val, hlt⟩, ?_⟩
    simp only [P, Fin.is_lt, dif_pos, Fin.eta, Equiv.symm_apply_apply]
  refine ⟨P, fun k => ?_, fun D D' hD hD' heq => ?_⟩
  · simp only [P]
    split_ifs
    · rcases C.equivFin.symm ⟨k.val, _⟩ with ⟨c, _⟩
      rcases c with i | j
      · exact width_rowPin i
      · exact width_colPin' j
    · rw [width_nopin]; exact Nat.zero_le _
  · have key : ∀ x ∈ H, x ∈ D ↔ x ∈ D' := by
      intro x hx
      rcases hcov x hx with h | h
      · obtain ⟨k, hk⟩ := hP _ h
        have := heq k
        rw [hk] at this
        exact reveal_row x.1 this x.2
      · obtain ⟨k, hk⟩ := hP _ h
        have := heq k
        rw [hk] at this
        exact reveal_col x.2 this x.1
    ext x
    exact ⟨fun h => (key x (hD h)).1 h, fun h => (key x (hD' h)).2 h⟩

lemma card_split {ι V : Type*} [DecidableEq V] (B : Finset ι) (t : ι → Option V) (c : V) :
    B.card ≤ (B.filter (fun i => t i = none)).card + (B.filter (fun i => t i = some c)).card +
      (B.filter (fun i => (t i).isSome ∧ t i ≠ some c)).card := by
  have hsub : B ⊆ (B.filter (fun i => t i = none) ∪ B.filter (fun i => t i = some c)) ∪
      B.filter (fun i => (t i).isSome ∧ t i ≠ some c) := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases h : t i with _ | x
    · left; left; exact ⟨hi, rfl⟩
    · by_cases hx : x = c
      · subst hx; left; right; exact ⟨hi, rfl⟩
      · right; exact ⟨hi, by simp, by simp [hx]⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
  gcongr
  exact Finset.card_union_le _ _

lemma card_three {ι V : Type*} [DecidableEq V] (B : Finset ι) (t : ι → V) (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    (B.filter (fun i => t i = x)).card + (B.filter (fun i => t i = y)).card +
      (B.filter (fun i => t i = z)).card ≤ B.card := by
  have d1 : Disjoint (B.filter (fun i => t i = x)) (B.filter (fun i => t i = y)) :=
    Finset.disjoint_filter.2 (fun i _ h1 h2 => hxy (h1 ▸ h2))
  have d2 : Disjoint (B.filter (fun i => t i = x) ∪ B.filter (fun i => t i = y)) (B.filter (fun i => t i = z)) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_filter.2 (fun i _ h1 h2 => hxz (h1 ▸ h2)),
      Finset.disjoint_filter.2 (fun i _ h1 h2 => hyz (h1 ▸ h2))⟩
  rw [← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint d2]
  exact Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)) (Finset.filter_subset _ _))

theorem upper {w p q e z : ℕ} {H : Finset (Fin a × Fin b)} (hC : Cond w p q e z (mval H)) :
    Solve w p q e z H := by
  rw [cond_iff] at hC
  obtain ⟨hw, r, hr, hgood⟩ := hC
  obtain ⟨P, hPw, hPd⟩ := cover_pins H
  obtain ⟨u1, hu1s, hu1c⟩ := assign r (p+q) 0 p (by rw [hr]) (by omega)
  obtain ⟨B1, hB1⟩ : ∃ B1 : Fin (mval H) → Finset (Fin (p+q)),
      B1 = fun k => Finset.univ.filter (fun i => u1 i = some k) := ⟨_, rfl⟩
  have hB1m : ∀ k i, i ∈ B1 k ↔ u1 i = some k := by intro k i; simp [hB1]
  have hB1c : ∀ k, (B1 k).card = r k := by intro k; rw [hB1]; exact hu1c k
  have hB1p : ∀ k i, i ∈ B1 k → i.val < p := by
    intro k i hi; have := hu1s i k ((hB1m k i).1 hi); omega
  have hB1d : ∀ k1 k2 i, i ∈ B1 k1 → i ∈ B1 k2 → k1 = k2 := by
    intro k1 k2 i h1 h2; rw [hB1m] at h1 h2; rw [h1] at h2; exact Option.some.inj h2
  obtain ⟨LT, hLT⟩ : ∃ LT : (Fin (p+q) → Option (Reply a b)) → Fin (mval H) → ℕ,
      LT = fun t k => ((B1 k).filter (fun i => t i = none)).card := ⟨_, rfl⟩
  obtain ⟨CN, hCN⟩ : ∃ CN : (Fin (p+q) → Option (Reply a b)) → Fin (mval H) → Reply a b → ℕ,
      CN = fun t k ρ => ((B1 k).filter (fun i => t i = some ρ)).card := ⟨_, rfl⟩
  obtain ⟨VT, hVT⟩ : ∃ VT : (Fin (p+q) → Option (Reply a b)) → Fin (mval H) → ℕ,
      VT = fun t k => min (r k - LT t k - Finset.univ.sup (CN t k)) ((r k - LT t k) / 2) := ⟨_, rfl⟩
  obtain ⟨ND, hND⟩ : ∃ ND : (Fin (p+q) → Option (Reply a b)) → Fin (mval H) → ℕ,
      ND = fun t k => if (Finset.univ.sum (LT t) ≤ z ∧ Finset.univ.sum (VT t) ≤ e) then
        req (r k - LT t k - 2 * VT t k) (e - Finset.univ.sum (VT t)) (z - Finset.univ.sum (LT t)) else 0 :=
    ⟨_, rfl⟩
  have hLTle : ∀ t k, LT t k ≤ r k := by
    intro t k; rw [hLT, ← hB1c k]; exact Finset.card_filter_le _ _
  have hadm : ∀ t k, LT t k + 2 * VT t k ≤ r k := by
    intro t k; have := hLTle t k; rw [hVT]; simp only; omega
  have hNDq : ∀ t, ∑ k, ND t k ≤ q := by
    intro t
    by_cases hc : Finset.univ.sum (LT t) ≤ z ∧ Finset.univ.sum (VT t) ≤ e
    · rw [hND]; simp only [if_pos hc]
      exact hgood (LT t) (VT t) (hadm t) hc.1 hc.2
    · rw [hND]; simp [if_neg hc]
  have hNDagree : ∀ s t : Fin (p+q) → Option (Reply a b), (∀ j : Fin (p+q), j.val < p → s j = t j) →
      ND s = ND t := by
    intro s t hst
    have h1 : LT s = LT t := by
      rw [hLT]; funext k; simp only
      congr 1; apply Finset.filter_congr; intro i hi; rw [hst i (hB1p k i hi)]
    have h2 : CN s = CN t := by
      rw [hCN]; funext k ρ; simp only
      congr 1; apply Finset.filter_congr; intro i hi; rw [hst i (hB1p k i hi)]
    have h3 : VT s = VT t := by rw [hVT]; simp only [h1, h2]
    rw [hND]; simp only [h1, h3]
  have hex : ∀ nv : Fin (mval H) → ℕ, ∃ u : Fin (p+q) → Option (Fin (mval H)),
      (∀ i k, u i = some k → p ≤ i.val) ∧
      (∑ k, nv k ≤ q → ∀ k, (Finset.univ.filter (fun i => u i = some k)).card = nv k) := by
    intro nv
    by_cases h : ∑ k, nv k ≤ q
    · obtain ⟨u, h1, h2⟩ := assign nv (p+q) p q h le_rfl
      exact ⟨u, fun i k hk => (h1 i k hk).1, fun _ => h2⟩
    · exact ⟨fun _ => none, by simp, fun h' => absurd h' h⟩
  choose u2 hu2s hu2c using hex
  obtain ⟨f, hf⟩ : ∃ f : Fin (p+q) → (Fin (p+q) → Option (Reply a b)) → Pin a b,
      f = fun i t => if i.val < p then (u1 i).elim (fun _ => none) P
        else (u2 (ND t) i).elim (fun _ => none) P := ⟨_, rfl⟩
  have hfB1 : ∀ k i t, i ∈ B1 k → f i t = P k := by
    intro k i t hi
    rw [hf]; simp only [if_pos (hB1p k i hi), (hB1m k i).1 hi, Option.elim]
  have hfQ : ∀ k i t, u2 (ND t) i = some k → f i t = P k := by
    intro k i t hi
    have := hu2s _ i k hi
    rw [hf]; simp only [if_neg (show ¬ i.val < p by omega), hi, Option.elim]
  have uniq : ∀ (t : Fin (p+q) → Option (Reply a b)) (D1 D2 : Finset (Fin a × Fin b)), D1 ⊆ H → D2 ⊆ H →
      ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isNone)).card ≤ z →
      ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isSome ∧ t i ≠ some (ans D1 (f i t)))).card ≤ e →
      ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isSome ∧ t i ≠ some (ans D2 (f i t)))).card ≤ e →
      D1 = D2 := by
    intro t D1 D2 hD1 hD2 hz he1 he2
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, ans D1 (P k) ≠ ans D2 (P k) := by
      by_contra hn; push Not at hn; exact hne (hPd D1 D2 hD1 hD2 hn)
    obtain ⟨Q2, hQ2⟩ : ∃ Q2 : Finset (Fin (p+q)), Q2 = Finset.univ.filter (fun i => u2 (ND t) i = some k) :=
      ⟨_, rfl⟩
    have hQ2m : ∀ i, i ∈ Q2 ↔ u2 (ND t) i = some k := by intro i; simp [hQ2]
    have hQ2p : ∀ i ∈ Q2, p ≤ i.val := fun i hi => hu2s _ i k ((hQ2m i).1 hi)
    have hfQ2 : ∀ i ∈ Q2, f i t = P k := fun i hi => hfQ k i t ((hQ2m i).1 hi)
    obtain ⟨pc, hpc⟩ : ∃ pc : Finset (Fin a × Fin b) → Fin (mval H) → Finset (Fin (p+q)),
        pc = fun D j => (B1 j).filter (fun i => (t i).isSome ∧ t i ≠ some (ans D (P j))) := ⟨_, rfl⟩
    obtain ⟨pq, hpq⟩ : ∃ pq : Finset (Fin a × Fin b) → Finset (Fin (p+q)),
        pq = fun D => Q2.filter (fun i => (t i).isSome ∧ t i ≠ some (ans D (P k))) := ⟨_, rfl⟩
    have world : ∀ D : Finset (Fin a × Fin b),
        ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isSome ∧ t i ≠ some (ans D (f i t)))).card ≤ e →
        ∑ j, (pc D j).card + (pq D).card ≤ e := by
      intro D he
      refine le_trans (le_trans ?_ (sum_card_le_of_disj (fun o : Option (Fin (mval H)) => o.elim (pq D) (pc D))
        _ ?_ ?_)) he
      · rw [Fintype.sum_option]
        simp only [Option.elim]
        omega
      · intro o i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases o with _ | j
        · simp only [Option.elim, hpq, Finset.mem_filter] at hi
          rw [hfQ2 i hi.1]; exact hi.2
        · simp only [Option.elim, hpc, Finset.mem_filter] at hi
          rw [hfB1 j i t hi.1]; exact hi.2
      · intro o1 o2 i h1 h2
        rcases o1 with _ | j1 <;> rcases o2 with _ | j2
        · rfl
        · simp only [Option.elim, hpq, hpc, Finset.mem_filter] at h1 h2
          have := hQ2p i h1.1; have := hB1p j2 i h2.1; omega
        · simp only [Option.elim, hpq, hpc, Finset.mem_filter] at h1 h2
          have := hQ2p i h2.1; have := hB1p j1 i h1.1; omega
        · simp only [Option.elim, hpc, Finset.mem_filter] at h1 h2
          rw [hB1d j1 j2 i h1.1 h2.1]
    have ersb : Finset.univ.sum (LT t) + (Q2.filter (fun i => t i = none)).card ≤ z := by
      refine le_trans (le_trans ?_ (sum_card_le_of_disj (fun o : Option (Fin (mval H)) =>
        o.elim (Q2.filter (fun i => t i = none)) (fun j => (B1 j).filter (fun i => t i = none))) _ ?_ ?_)) hz
      · rw [Fintype.sum_option]
        simp only [Option.elim]
        rw [hLT]
        beta_reduce
        omega
      · intro o i hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases o with _ | j
        · simp only [Option.elim, Finset.mem_filter] at hi; rw [hi.2]; rfl
        · simp only [Option.elim, Finset.mem_filter] at hi; rw [hi.2]; rfl
      · intro o1 o2 i h1 h2
        rcases o1 with _ | j1 <;> rcases o2 with _ | j2
        · rfl
        · simp only [Option.elim, Finset.mem_filter] at h1 h2
          have := hQ2p i h1.1; have := hB1p j2 i h2.1; omega
        · simp only [Option.elim, Finset.mem_filter] at h1 h2
          have := hQ2p i h2.1; have := hB1p j1 i h1.1; omega
        · simp only [Option.elim, Finset.mem_filter] at h1 h2
          rw [hB1d j1 j2 i h1.1 h2.1]
    have hsplit : ∀ D j, r j ≤ LT t j + CN t j (ans D (P j)) + (pc D j).card := by
      intro D j
      have := card_split (B1 j) t (ans D (P j))
      rw [hB1c] at this
      rw [hLT, hCN, hpc]; beta_reduce; exact this
    have hsup : ∀ j ρ, CN t j ρ ≤ Finset.univ.sup (CN t j) := fun j ρ => Finset.le_sup (Finset.mem_univ ρ)
    have hVTpc : ∀ D j, VT t j ≤ (pc D j).card := by
      intro D j
      have h1 := hsplit D j; have h2 := hsup j (ans D (P j))
      rw [hVT]; simp only; omega
    have w1 := world D1 he1
    have w2 := world D2 he2
    have hsumVT : Finset.univ.sum (VT t) ≤ e := by
      have : Finset.univ.sum (VT t) ≤ ∑ j, (pc D1 j).card := Finset.sum_le_sum (fun j _ => hVTpc D1 j)
      omega
    have hsumLT : Finset.univ.sum (LT t) ≤ z := by omega
    have hQcard : Q2.card = ND t k := by rw [hQ2]; exact hu2c (ND t) (hNDq t) k
    have hNDk : ND t k = req (r k - LT t k - 2 * VT t k) (e - Finset.univ.sum (VT t))
        (z - Finset.univ.sum (LT t)) := by
      rw [hND]; simp only [if_pos (And.intro hsumLT hsumVT)]
    have F1 : ∑ j ∈ Finset.univ.erase k, VT t j + VT t k = Finset.univ.sum (VT t) :=
      Finset.sum_erase_add _ _ (Finset.mem_univ k)
    have F2a : ∑ j ∈ Finset.univ.erase k, (pc D1 j).card + (pc D1 k).card = ∑ j, (pc D1 j).card :=
      Finset.sum_erase_add _ _ (Finset.mem_univ k)
    have F2b : ∑ j ∈ Finset.univ.erase k, (pc D2 j).card + (pc D2 k).card = ∑ j, (pc D2 j).card :=
      Finset.sum_erase_add _ _ (Finset.mem_univ k)
    have F3a : ∑ j ∈ Finset.univ.erase k, VT t j ≤ ∑ j ∈ Finset.univ.erase k, (pc D1 j).card :=
      Finset.sum_le_sum (fun j _ => hVTpc D1 j)
    have F3b : ∑ j ∈ Finset.univ.erase k, VT t j ≤ ∑ j ∈ Finset.univ.erase k, (pc D2 j).card :=
      Finset.sum_le_sum (fun j _ => hVTpc D2 j)
    have F5a := hsplit D1 k
    have F5b := hsplit D2 k
    have F6a := card_split Q2 t (ans D1 (P k))
    have F6b := card_split Q2 t (ans D2 (P k))
    have hnab : (some (ans D1 (P k)) : Option (Reply a b)) ≠ some (ans D2 (P k)) := fun h => hk (Option.some.inj h)
    have F7 := card_three Q2 t none (some (ans D1 (P k))) (some (ans D2 (P k))) (by simp) (by simp) hnab
    have F8 := card_three (B1 k) t none (some (ans D1 (P k))) (some (ans D2 (P k))) (by simp) (by simp) hnab
    rw [hB1c] at F8
    obtain ⟨ρ, -, hρ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (CN t k)
    have F9 : LT t k + Finset.univ.sup (CN t k) + min (CN t k (ans D1 (P k))) (CN t k (ans D2 (P k))) ≤ r k := by
      rw [hρ]
      by_cases h1 : ρ = ans D1 (P k)
      · subst h1; rw [hLT, hCN]; simp only; omega
      · have := card_three (B1 k) t none (some (ans D1 (P k))) (some ρ) (by simp) (by simp)
          (fun h => h1 (Option.some.inj h).symm)
        rw [hB1c] at this
        rw [hLT, hCN]; simp only; omega
    have F11 : VT t k = min (r k - LT t k - Finset.univ.sup (CN t k)) ((r k - LT t k) / 2) := by
      rw [hVT]
    rw [hpq] at w1 w2
    simp only at w1 w2
    have eLT : LT t k = ((B1 k).filter (fun i => t i = none)).card := by rw [hLT]
    have eCa : CN t k (ans D1 (P k)) = ((B1 k).filter (fun i => t i = some (ans D1 (P k)))).card := by rw [hCN]
    have eCb : CN t k (ans D2 (P k)) = ((B1 k).filter (fun i => t i = some (ans D2 (P k)))).card := by rw [hCN]
    rw [hQcard, hNDk] at F6a F6b F7
    unfold req at F6a F6b F7
    split_ifs at F6a F6b F7 with hg
    · omega
    · omega
  have hPw' : ∀ o : Option (Fin (mval H)), width (o.elim (fun _ => none) P) ≤ w := by
    intro o
    rcases o with _ | k
    · simp only [Option.elim]; rw [width_nopin]; exact Nat.zero_le _
    · exact le_trans (hPw k) hw
  unfold Solve
  refine ⟨f, fun t => if h : ∃ D, D ⊆ H ∧
      ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isNone)).card ≤ z ∧
      ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isSome ∧ t i ≠ some (ans D (f i t)))).card ≤ e
      then h.choose else ∅, ?_, ?_, ?_⟩
  · intro i t
    rw [hf]
    dsimp only
    split_ifs
    · exact hPw' _
    · exact hPw' _
  · intro i s t hst
    by_cases hip : i.val < p
    · rw [hf]; simp only [if_pos hip]
    · rw [hf]; simp only [if_neg hip]
      rw [hNDagree s t (fun j hj => hst j ⟨hj, by omega⟩)]
  · intro D hD t h1o h2o
    have h1 : ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isNone)).card ≤ z := by
      convert h1o using 3
    have h2 : ((Finset.univ : Finset (Fin (p+q))).filter
        (fun i => (t i).isSome ∧ t i ≠ some (ans D (f i t)))).card ≤ e := by
      convert h2o using 3
    have hex : ∃ D, D ⊆ H ∧
      ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isNone)).card ≤ z ∧
      ((Finset.univ : Finset (Fin (p+q))).filter (fun i => (t i).isSome ∧ t i ≠ some (ans D (f i t)))).card ≤ e :=
      ⟨D, hD, h1, h2⟩
    dsimp only
    rw [dif_pos hex]
    obtain ⟨hsub, -, herr⟩ := hex.choose_spec
    exact uniq t _ _ hsub hD h1 herr h2

end Upper

theorem main {a b : ℕ} (w p q e z : ℕ) (H : Finset (Fin a × Fin b)) :
    Solve w p q e z H ↔ H = ∅ ∨ Cond w p q e z (mval H) := by
  constructor
  · intro hS
    by_cases hH : H = ∅
    · exact Or.inl hH
    · exact Or.inr (lower hS hH)
  · rintro (hH | hC)
    · subst hH
      unfold Solve
      refine ⟨fun _ _ _ => none, fun _ => ∅, fun i t => by rw [width_nopin]; exact Nat.zero_le _,
        fun _ _ _ _ => rfl, ?_⟩
      intro D hD t _ _
      exact (Finset.subset_empty.1 hD).symm
    · exact upper hC

end PEqualNP.Outside.L_lib_2050

theorem PEqualNP.Outside.L_lib_2050 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b w p q e z : Nat,
let L := Fin a
let R := Fin b
let Board := Finset (L × R)
let Site := Sum L R
let Mask := Finset Site
let Pin := Site → Option Bool
let Reply := Option (Mask × Mask)
let ans := fun (D : Board) (u : Pin) =>
  let fam := (Finset.univ : Finset Mask).filter (fun W =>
    (∀ v, u v = none ∨ u v = some (decide (v ∈ W))) ∧
    ∀ i j, (i,j) ∉ D → Sum.inl i ∈ W → Sum.inr j ∈ W)
  if fam.Nonempty then some (
    (Finset.univ : Mask).filter (fun v => ∀ W ∈ fam, v ∈ W),
    (Finset.univ : Mask).filter (fun v => ∃ W ∈ fam, v ∈ W))
  else (none : Reply)
let width := fun u : Pin => ((Finset.univ : Mask).filter (fun v => (u v).isSome)).card
∀ H : Board,
let m := H.powerset.sup (fun s =>
  if (s.image Prod.fst).card = s.card ∧ (s.image Prod.snd).card = s.card then s.card else 0)
let J := Fin (p+q)
let T := J → Option Reply
let solve := ∃ (f : J → T → Pin) (g : T → Board), (∀ i t, width (f i t) ≤ w) ∧
  (∀ (i : J) (s t : T), (∀ j : J, j.val < p ∧ p ≤ i.val → s j = t j) → f i s = f i t) ∧
  ∀ D ⊆ H, ∀ t : T,
    ((Finset.univ : Finset J).filter (fun i => (t i).isNone)).card ≤ z →
    ((Finset.univ : Finset J).filter (fun i => (t i).isSome ∧ t i ≠ some (ans D (f i t)))).card ≤ e → g t = D
let I := Fin m
solve ↔ H = ∅ ∨ 0 < w ∧ ∃ r : I → Nat, Finset.univ.sum r = p ∧
  ∀ l v : I → Nat, (∀ i, l i + 2*v i ≤ r i) →
  Finset.univ.sum l ≤ z → Finset.univ.sum v ≤ e →
  let E := e-Finset.univ.sum v
  let Z := z-Finset.univ.sum l
  let gap := fun i => r i-l i-2*v i
  Finset.univ.sum (fun i : I => if gap i ≤ E then 2*E+Z+1-gap i else 0) ≤ q := by
  intro a b w p q e z
  dsimp only
  intro H
  exact PEqualNP.Outside.L_lib_2050.main (a := a) (b := b) w p q e z H

