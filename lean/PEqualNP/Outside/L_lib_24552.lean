import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24552 :
∀ (n t : ℕ) (phi phi' : Fin n → ℤ) (h h' : Fin n → Fin n → ℤ) (C : Fin t → List (Fin n)),
  (∀ x y, h y x = - h x y) → (∀ x y, h' y x = - h' x y) →
  let edges : List (Fin n) → List (Fin n × Fin n) := fun l => l.zip (l.rotate 1)
  let wind : (Fin n → ℤ) → (Fin n → Fin n → ℤ) → List (Fin n) → ℤ := fun p g l =>
    ((edges l).map (fun e => p e.2 - p e.1 + 3 * g e.1 e.2)).sum
  (∀ i j, i ≠ j → ∀ e ∈ edges (C i), ∀ e' ∈ edges (C j), e ≠ e' ∧ e ≠ (e'.2, e'.1)) →
  (∀ i, wind phi h (C i) ≠ wind phi' h' (C i)) →
  t ≤ (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ h e.1 e.2 ≠ h' e.1 e.2)).card := by
  classical
  intro n t phi phi' h h' C anti anti'
  let es (l : List (Fin n)) := l.zip (l.rotate 1)
  let term (p : Fin n → ℤ) (g : Fin n → Fin n → ℤ) (e : Fin n × Fin n) :=
    p e.2 - p e.1 + 3 * g e.1 e.2
  let weight (g : Fin n → Fin n → ℤ) (e : Fin n × Fin n) := 3 * g e.1 e.2
  change (∀ i j : Fin t, i ≠ j → ∀ e ∈ es (C i), ∀ e' ∈ es (C j),
      e ≠ e' ∧ e ≠ (e'.2,e'.1)) →
    (∀ i, ((es (C i)).map (term phi h)).sum ≠
      ((es (C i)).map (term phi' h')).sum) →
    t ≤ (Finset.univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ h e.1 e.2 ≠ h' e.1 e.2)).card
  intro disjoint different
  have zipSum (p : Fin n → ℤ) (g : Fin n → Fin n → ℤ) (a b : List (Fin n))
      (len : a.length = b.length) :
      ((a.zip b).map (term p g)).sum =
        (b.map p).sum - (a.map p).sum + ((a.zip b).map (weight g)).sum := by
    induction a generalizing b with
    | nil =>
      cases b with
      | nil => simp
      | cons y ys => simp at len
    | cons x xs ih =>
      cases b with
      | nil => simp at len
      | cons y ys =>
        have tail := ih ys (by simpa using len)
        change (p y - p x + 3 * g x y) + ((xs.zip ys).map (term p g)).sum =
          (p y + (ys.map p).sum) - (p x + (xs.map p).sum) +
            (3 * g x y + ((xs.zip ys).map (weight g)).sum)
        omega
  have closed (p : Fin n → ℤ) (g : Fin n → Fin n → ℤ) (l : List (Fin n)) :
      ((es l).map (term p g)).sum = ((es l).map (weight g)).sum := by
    have perm : (l.rotate 1).Perm l := by
      first | exact List.rotate_perm _ _ | exact List.perm_rotate _ _ | exact?
    have sums := (perm.map p).sum_eq
    have z := zipSum p g l (l.rotate 1) perm.length_eq.symm
    change ((l.zip (l.rotate 1)).map (term p g)).sum =
      ((l.zip (l.rotate 1)).map (weight g)).sum
    rw [sums] at z
    simpa using z
  have witness (i : Fin t) : ∃ e ∈ es (C i), h e.1 e.2 ≠ h' e.1 e.2 := by
    by_contra! same
    apply different i
    rw [closed,closed]
    have eq : (es (C i)).map (weight h) = (es (C i)).map (weight h') := by
      apply List.map_congr_left
      intro e he
      exact congrArg (fun z : ℤ => 3*z) (same e he)
    rw [eq]
  choose edge inside changed using witness
  let orient (e : Fin n × Fin n) := if e.1 < e.2 then e else (e.2,e.1)
  have good (e : Fin n × Fin n) (diff : h e.1 e.2 ≠ h' e.1 e.2) :
      (orient e).1 < (orient e).2 ∧
      h (orient e).1 (orient e).2 ≠ h' (orient e).1 (orient e).2 := by
    rcases e with ⟨a,b⟩
    by_cases ab : a < b
    · simpa [orient,ab] using diff
    · have ne : a ≠ b := by
        rintro rfl
        exact diff (by change h a a = h' a a; linarith [anti a a,anti' a a])
      have ba : b < a := lt_of_le_of_ne (le_of_not_gt ab) ne.symm
      have reverse : h b a ≠ h' b a := by
        intro eq
        apply diff
        change h a b = h' a b
        linarith [anti a b,anti' a b]
      simpa [orient,ab,ba] using reverse
  have orient_eq (e f : Fin n × Fin n) (hw : orient e = orient f) :
      e=f ∨ e=(f.2,f.1) := by
    rcases e with ⟨a,b⟩
    rcases f with ⟨c,d⟩
    by_cases ab : a<b <;> by_cases cd : c<d <;>
      simp only [orient,ab,cd,if_true,if_false,Prod.mk.injEq] at hw ⊢ <;> tauto
  let targets := Finset.univ.filter (fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ h e.1 e.2 ≠ h' e.1 e.2)
  let f (i : Fin t) : ↥targets := ⟨orient (edge i),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,good _ (changed i)⟩⟩
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have apart := disjoint i j ne _ (inside i) _ (inside j)
    exact (orient_eq _ _ (congrArg Subtype.val eq)).elim apart.1 apart.2
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inj
