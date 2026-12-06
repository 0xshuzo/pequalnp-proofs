import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30707_aux

def nbf (k m v : ℕ) : List ℕ :=
  ((v / m) * m + (v % m + 1) % m) ::
    ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
     (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ)))

def ringN (k m : ℕ) : List (List ℕ) :=
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

def clsE (N : List (List ℕ)) : List (Finset (ℕ × Bool)) :=
  ([{(0, true)}, {(1, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

theorem ringN_length (k m : ℕ) : (ringN k m).length = k * m := by
  simp [ringN]

theorem ringN_getD (k m v : ℕ) (hv : v < k * m) : (ringN k m).getD v [] = nbf k m v := by
  rw [List.getD_eq_getElem _ _ (by rw [ringN_length]; exact hv)]
  simp [ringN, nbf]

theorem divmod (m a c : ℕ) (hc : c < m) : (a * m + c) / m = a ∧ (a * m + c) % m = c := by
  have hm : 0 < m := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem nbf_eval (m a c : ℕ) (hc : c < m) :
    nbf 3 m (a * m + c) = (a * m + (c + 1) % m) ::
      ((if c % 2 = 0 ∧ a + 1 < 3 then [a * m + c + m] else ([] : List ℕ)) ++
       (if c % 2 = 1 ∧ 1 ≤ a then [a * m + c - m] else ([] : List ℕ))) := by
  obtain ⟨h1, h2⟩ := divmod m a c hc
  unfold nbf
  rw [h1, h2]

theorem nb0e (m c : ℕ) (hc : c + 1 < m) (he : c % 2 = 0) : nbf 3 m c = [c + 1, c + m] := by
  have h := nbf_eval m 0 c (by omega)
  simp only [Nat.zero_mul, Nat.zero_add] at h
  rw [h, Nat.mod_eq_of_lt hc]
  simp [he]

theorem nb0o (m c : ℕ) (hc : c + 1 < m) (ho : c % 2 = 1) : nbf 3 m c = [c + 1] := by
  have h := nbf_eval m 0 c (by omega)
  simp only [Nat.zero_mul, Nat.zero_add] at h
  rw [h, Nat.mod_eq_of_lt hc]
  simp [ho]

theorem nb0w (m : ℕ) (hm : 2 ≤ m) (he : m % 2 = 0) : nbf 3 m (m - 1) = [0] := by
  have h := nbf_eval m 0 (m - 1) (by omega)
  simp only [Nat.zero_mul, Nat.zero_add] at h
  have h1 : m - 1 + 1 = m := by omega
  have h2 : (m - 1) % 2 = 1 := by omega
  rw [h, h1, Nat.mod_self]
  simp [h2]

theorem nb1e (m c : ℕ) (hc : c + 1 < m) (he : c % 2 = 0) : nbf 3 m (m + c) = [m + c + 1, 2 * m + c] := by
  have h := nbf_eval m 1 c (by omega)
  rw [show 1 * m + c = m + c by omega] at h
  rw [h, Nat.mod_eq_of_lt hc]
  simp only [he, show (1 : ℕ) + 1 < 3 by omega, ite_true, show ¬ ((0 : ℕ) = 1) by omega, false_and,
    ite_false, List.append_nil, List.cons.injEq, and_true]
  omega

theorem nb1o (m c : ℕ) (hc : c + 1 < m) (ho : c % 2 = 1) : nbf 3 m (m + c) = [m + c + 1, c] := by
  have h := nbf_eval m 1 c (by omega)
  rw [show 1 * m + c = m + c by omega] at h
  rw [h, Nat.mod_eq_of_lt hc]
  simp only [ho, show ¬ ((1 : ℕ) = 0) by omega, false_and, ite_false, show (1 : ℕ) ≤ 1 by omega,
    ite_true, List.nil_append, List.cons.injEq, and_true]
  omega

theorem nb1w (m : ℕ) (hm : 2 ≤ m) (he : m % 2 = 0) : nbf 3 m (m + (m - 1)) = [m, m - 1] := by
  have h := nbf_eval m 1 (m - 1) (by omega)
  rw [show 1 * m + (m - 1) = m + (m - 1) by omega] at h
  have h1 : m - 1 + 1 = m := by omega
  have h2 : (m - 1) % 2 = 1 := by omega
  rw [h, h1, Nat.mod_self]
  simp only [h2, show ¬ ((1 : ℕ) = 0) by omega, false_and, ite_false, show (1 : ℕ) ≤ 1 by omega,
    ite_true, List.nil_append, List.cons.injEq, and_true]
  omega

theorem nb2e (m c : ℕ) (hc : c + 1 < m) (he : c % 2 = 0) : nbf 3 m (2 * m + c) = [2 * m + c + 1] := by
  have h := nbf_eval m 2 c (by omega)
  rw [show 2 * m + c = 2 * m + c by omega] at h
  rw [h, Nat.mod_eq_of_lt hc]
  simp only [he, true_and, show ¬ ((2 : ℕ) + 1 < 3) by omega, ite_false, show ¬ ((0 : ℕ) = 1) by omega,
    false_and, List.append_nil, List.cons.injEq, and_true]
  omega

theorem nb2o (m c : ℕ) (hc : c + 1 < m) (ho : c % 2 = 1) : nbf 3 m (2 * m + c) = [2 * m + c + 1, m + c] := by
  have h := nbf_eval m 2 c (by omega)
  rw [h, Nat.mod_eq_of_lt hc]
  simp only [ho, show ¬ ((1 : ℕ) = 0) by omega, false_and, ite_false, show (1 : ℕ) ≤ 2 by omega,
    ite_true, List.nil_append, List.cons.injEq, and_true]
  omega

theorem memA (m w : ℕ) (hw : w < 3 * m) :
    (insert (w, false) ((nbf 3 m w).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool)) ∈ clsE (ringN 3 m) := by
  unfold clsE
  rw [← ringN_getD 3 m w hw]
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.2 ⟨w, List.mem_range.2 (by rw [ringN_length]; exact hw), rfl⟩

theorem memB (m w : ℕ) (hw : w < 3 * m) :
    (insert (w, true) ((nbf 3 m w).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)) ∈ clsE (ringN 3 m) := by
  unfold clsE
  rw [← ringN_getD 3 m w hw]
  apply List.mem_append_right
  exact List.mem_map.2 ⟨w, List.mem_range.2 (by rw [ringN_length]; exact hw), rfl⟩

theorem memUs (m : ℕ) : ({(0, true)} : Finset (ℕ × Bool)) ∈ clsE (ringN 3 m) := by
  unfold clsE
  simp

theorem memUt (m : ℕ) : ({(1, false)} : Finset (ℕ × Bool)) ∈ clsE (ringN 3 m) := by
  unfold clsE
  simp

theorem step (R : Finset (ℕ × Bool) → Prop)
    (hRes : ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 2 →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    {C1 C2 E : Finset (ℕ × Bool)} (x : ℕ) (h1 : R C1) (h2 : R C2)
    (hx1 : (x, true) ∈ C1) (hx2 : (x, false) ∈ C2)
    (hE : C1.erase (x, true) ∪ C2.erase (x, false) = E)
    (hnt : ∀ y : ℕ, (y, true) ∈ E → (y, false) ∈ E → False) (hc : E.card ≤ 2) : R E := by
  rw [← hE] at hnt hc ⊢
  exact hRes C1 C2 x h1 h2 hx1 hx2 (fun ⟨y, hy1, hy2⟩ => hnt y hy1 hy2) hc

section
variable (m : ℕ) (R : Finset (ℕ × Bool) → Prop) (hF : ∀ D ∈ clsE (ringN 3 m), R D)
  (hRes : ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 2 →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
include hF

theorem cA2 (w x y : ℕ) (hw : w < 3 * m) (h : nbf 3 m w = [x, y]) :
    R {(w, false), (x, true), (y, true)} := by
  have h0 := hF _ (memA m w hw)
  rw [h] at h0
  simpa only [List.toFinset_cons, List.toFinset_nil, Finset.image_insert, Finset.image_empty, Finset.image_singleton,
    Finset.insert_empty] using h0

theorem cA1 (w x : ℕ) (hw : w < 3 * m) (h : nbf 3 m w = [x]) :
    R {(w, false), (x, true)} := by
  have h0 := hF _ (memA m w hw)
  rw [h] at h0
  simpa only [List.toFinset_cons, List.toFinset_nil, Finset.image_insert, Finset.image_empty, Finset.image_singleton,
    Finset.insert_empty] using h0

theorem cB2 (w x y : ℕ) (hw : w < 3 * m) (h : nbf 3 m w = [x, y]) :
    R {(w, true), (x, false), (y, false)} := by
  have h0 := hF _ (memB m w hw)
  rw [h] at h0
  simpa only [List.toFinset_cons, List.toFinset_nil, Finset.image_insert, Finset.image_empty, Finset.image_singleton,
    Finset.insert_empty] using h0

theorem cB1 (w x : ℕ) (hw : w < 3 * m) (h : nbf 3 m w = [x]) :
    R {(w, true), (x, false)} := by
  have h0 := hF _ (memB m w hw)
  rw [h] at h0
  simpa only [List.toFinset_cons, List.toFinset_nil, Finset.image_insert, Finset.image_empty, Finset.image_singleton,
    Finset.insert_empty] using h0

end

section
variable (m : ℕ) (R : Finset (ℕ × Bool) → Prop) (hF : ∀ D ∈ clsE (ringN 3 m), R D)
  (hRes : ∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 2 →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
include hF hRes

theorem base (hm : 6 ≤ m) :
    R {(m + 2, true), (2 * m + 2, true)} ∧ R {(m + 2, false), (2 + 1, false)} ∧ R {(m, true)} := by
  have hUs : R {(0, true)} := hF _ (memUs m)
  have hUt : R {(1, false)} := hF _ (memUt m)
  have hB01 := cB1 m R hF 1 _ (by omega) (nb0o m 1 (by omega) (by omega))
  have hB02 := cB2 m R hF 2 _ _ (by omega) (nb0e m 2 (by omega) (by omega))
  have hA11 := cA2 m R hF (m + 1) _ _ (by omega) (nb1o m 1 (by omega) (by omega))
  have hA00 := cA2 m R hF 0 _ _ (by omega) (nb0e m 0 (by omega) (by omega))
  have hA10 := cA2 m R hF (m + 0) _ _ (by omega) (nb1e m 0 (by omega) (by omega))
  have hA20 := cA1 m R hF (2 * m + 0) _ (by omega) (nb2e m 0 (by omega) (by omega))
  have hA21 := cA2 m R hF (2 * m + 1) _ _ (by omega) (nb2o m 1 (by omega) (by omega))
  have s1 : R {(2, false)} := step R hRes 1 hB01 hUt (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp) (by intro y h1 h2; simp at h1 h2) (by simp)
  have s2 : R {(m + 2, false), (2 + 1, false)} :=
    step R hRes 2 hB02 s1 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have s3 : R {(m + 1, false), (m + 2, true)} :=
    step R hRes 1 hA11 hUt (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have s4 : R {(0, false), (m, true)} :=
    step R hRes 1 hA00 hUt (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have s5 : R {(m, true)} := step R hRes 0 hUs s4 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp) (by intro y h1 h2; simp at h1 h2) (by simp)
  have s6 : R {(m + 1, true), (2 * m, true)} :=
    step R hRes m s5 hA10 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have s7 : R {(m + 1, true), (2 * m + 1, true)} :=
    step R hRes (2 * m) s6 hA20 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have s8 : R {(m + 1, true), (2 * m + 2, true)} :=
    step R hRes (2 * m + 1) s7 hA21 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have s9 : R {(m + 2, true), (2 * m + 2, true)} :=
    step R hRes (m + 1) s8 s3 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  exact ⟨s9, s2, s5⟩

theorem period (c : ℕ) (hce : c % 2 = 0) (hc : c + 4 ≤ m)
    (hP : R {(m + c, true), (2 * m + c, true)}) (hQ : R {(m + c, false), (c + 1, false)}) :
    R {(m + (c + 2), true), (2 * m + (c + 2), true)} ∧ R {(m + (c + 2), false), (c + 2 + 1, false)} := by
  have hB1c := cB2 m R hF (m + c) _ _ (by omega) (nb1e m c (by omega) hce)
  have hB1c1 := cB2 m R hF (m + (c + 1)) _ _ (by omega) (nb1o m (c + 1) (by omega) (by omega))
  have hB0c1 := cB1 m R hF (c + 1) _ (by omega) (nb0o m (c + 1) (by omega) (by omega))
  have hB0c2 := cB2 m R hF (c + 2) _ _ (by omega) (nb0e m (c + 2) (by omega) (by omega))
  have hA1c1 := cA2 m R hF (m + (c + 1)) _ _ (by omega) (nb1o m (c + 1) (by omega) (by omega))
  have hA1c := cA2 m R hF (m + c) _ _ (by omega) (nb1e m c (by omega) hce)
  have hA2c := cA1 m R hF (2 * m + c) _ (by omega) (nb2e m c (by omega) hce)
  have hA2c1 := cA2 m R hF (2 * m + (c + 1)) _ _ (by omega) (nb2o m (c + 1) (by omega) (by omega))
  have x1 : R {(m + c, true), (m + c + 1, false)} :=
    step R hRes (2 * m + c) hP hB1c (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp <;> omega) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have x2 : R {(c + 1, false), (m + c + 1, false)} :=
    step R hRes (m + c) x1 hQ (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have x3 : R {(c + 1, false), (m + c + 2, false)} :=
    step R hRes (m + c + 1) hB1c1 x2 (by simp; omega) (by simp) (by ext ⟨y, b⟩; cases b <;> simp <;> omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have x4 : R {(c + 2, false), (m + c + 2, false)} :=
    step R hRes (c + 1) hB0c1 x3 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have x5 : R {(m + (c + 2), false), (c + 2 + 1, false)} :=
    step R hRes (c + 2) hB0c2 x4 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have x6 : R {(m + c + 1, false), (m + c + 2, true)} :=
    step R hRes (c + 1) hA1c1 x2 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp <;> omega) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have x7 : R {(m + c + 1, true), (2 * m + c, true)} :=
    step R hRes (m + c) hP hA1c (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have x8 : R {(m + c + 1, true), (2 * m + c + 1, true)} :=
    step R hRes (2 * m + c) x7 hA2c (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have x9 : R {(m + c + 1, true), (2 * m + c + 2, true)} :=
    step R hRes (2 * m + c + 1) x8 hA2c1 (by simp) (by simp; omega) (by ext ⟨y, b⟩; cases b <;> simp <;> omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have x10 : R {(m + (c + 2), true), (2 * m + (c + 2), true)} :=
    step R hRes (m + c + 1) x9 x6 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  exact ⟨x10, x5⟩

theorem sweep (hm : 6 ≤ m) : ∀ j : ℕ, 2 + 2 * j + 4 ≤ m →
    R {(m + (2 + 2 * j), true), (2 * m + (2 + 2 * j), true)} ∧
      R {(m + (2 + 2 * j), false), (2 + 2 * j + 1, false)} := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨h1, h2, _⟩ := base m R hF hRes hm
    exact ⟨h1, h2⟩
  | succ j ih =>
    intro hj
    obtain ⟨hP, hQ⟩ := ih (by omega)
    have h := period m R hF hRes (2 + 2 * j) (by omega) (by omega) hP hQ
    rw [show 2 + 2 * (j + 1) = 2 + 2 * j + 2 by omega]
    exact h

theorem finish (hm : 6 ≤ m) (he : m % 2 = 0) (c : ℕ) (hmc : c + 4 = m) (hce : c % 2 = 0)
    (hP : R {(m + c, true), (2 * m + c, true)}) (hQ : R {(m + c, false), (c + 1, false)})
    (s5 : R {(m, true)}) : R ∅ := by
  have hUs : R {(0, true)} := hF _ (memUs m)
  have hB0w := cB1 m R hF (m - 1) _ (by omega) (nb0w m (by omega) he)
  have hB0c2 := cB2 m R hF (c + 2) _ _ (by omega) (nb0e m (c + 2) (by omega) (by omega))
  have hB0c1 := cB1 m R hF (c + 1) _ (by omega) (nb0o m (c + 1) (by omega) (by omega))
  have hA1c1 := cA2 m R hF (m + (c + 1)) _ _ (by omega) (nb1o m (c + 1) (by omega) (by omega))
  have hB1c := cB2 m R hF (m + c) _ _ (by omega) (nb1e m c (by omega) hce)
  have hB1c1 := cB2 m R hF (m + (c + 1)) _ _ (by omega) (nb1o m (c + 1) (by omega) (by omega))
  have hA1c := cA2 m R hF (m + c) _ _ (by omega) (nb1e m c (by omega) hce)
  have hA2c := cA1 m R hF (2 * m + c) _ (by omega) (nb2e m c (by omega) hce)
  have hA2c1 := cA2 m R hF (2 * m + (c + 1)) _ _ (by omega) (nb2o m (c + 1) (by omega) (by omega))
  have hB1c2 := cB2 m R hF (m + (c + 2)) _ _ (by omega) (nb1e m (c + 2) (by omega) (by omega))
  have hB1w := cB2 m R hF (m + (m - 1)) _ _ (by omega) (nb1w m (by omega) he)
  have e1 : R {(c + 3, true)} := step R hRes 0 hUs hB0w (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by simp)
  have e2 : R {(c + 2, true), (m + c + 2, false)} :=
    step R hRes (c + 3) e1 hB0c2 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have e3 : R {(c + 1, true), (m + c + 2, false)} :=
    step R hRes (c + 2) e2 hB0c1 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have e4 : R {(c + 1, true), (m + c + 1, false)} :=
    step R hRes (m + c + 2) hA1c1 e3 (by simp; omega) (by simp) (by ext ⟨y, b⟩; cases b <;> simp <;> omega) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have e5 : R {(m + c, false), (m + c + 1, false)} :=
    step R hRes (c + 1) e4 hQ (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have e6 : R {(m + c, true), (m + c + 1, false)} :=
    step R hRes (2 * m + c) hP hB1c (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp <;> omega) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have e7 : R {(m + c + 1, false)} :=
    step R hRes (m + c) e6 e5 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp) (by intro y h1 h2; simp at h1 h2) (by simp)
  have e8 : R {(m + c + 1, true), (m + c + 2, false)} :=
    step R hRes (c + 1) e3 hB1c1 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp <;> omega) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have e9 : R {(m + c + 2, false)} :=
    step R hRes (m + c + 1) e8 e7 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp) (by intro y h1 h2; simp at h1 h2) (by simp)
  have e10 : R {(m + c + 1, true), (2 * m + c, true)} :=
    step R hRes (m + c) hP hA1c (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have e11 : R {(m + c + 1, true), (2 * m + c + 1, true)} :=
    step R hRes (2 * m + c) e10 hA2c (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have e12 : R {(m + c + 1, true), (2 * m + c + 2, true)} :=
    step R hRes (2 * m + c + 1) e11 hA2c1 (by simp) (by simp; omega) (by ext ⟨y, b⟩; cases b <;> simp <;> omega) (by intro y h1 h2; simp at h1 h2) (by exact Finset.card_le_two)
  have e13 : R {(2 * m + c + 2, true)} :=
    step R hRes (m + c + 1) e12 e7 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp; omega) (by intro y h1 h2; simp at h1 h2) (by simp)
  have e14 : R {(m + c + 2, true), (m + c + 3, false)} :=
    step R hRes (2 * m + c + 2) e13 hB1c2 (by simp) (by simp; omega) (by ext ⟨y, b⟩; cases b <;> simp <;> omega) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have e15 : R {(m + c + 3, false)} :=
    step R hRes (m + c + 2) e14 e9 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp) (by intro y h1 h2; simp at h1 h2) (by simp)
  have e16 : R {(m + c + 3, true), (c + 3, false)} :=
    step R hRes m s5 hB1w (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp <;> omega) (by intro y h1 h2; simp at h1 h2; omega) (by exact Finset.card_le_two)
  have e17 : R {(m + c + 3, true)} :=
    step R hRes (c + 3) e1 e16 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp) (by intro y h1 h2; simp at h1 h2) (by simp)
  exact step R hRes (m + c + 3) e17 e15 (by simp) (by simp) (by ext ⟨y, b⟩; cases b <;> simp) (by intro y h1 h2; simp at h1 h2) (by simp)

theorem main (hm : 6 ≤ m) (he : m % 2 = 0) : R ∅ := by
  obtain ⟨_, _, s5⟩ := base m R hF hRes hm
  obtain ⟨hP, hQ⟩ := sweep m R hF hRes hm ((m - 6) / 2) (by omega)
  exact finish m R hF hRes hm he (2 + 2 * ((m - 6) / 2)) (by omega) (by omega) hP hQ s5

end

theorem main' : ∀ m : ℕ, 6 ≤ m → m % 2 = 0 → ∀ R : Finset (ℕ × Bool) → Prop,
    (∀ D ∈ clsE (ringN 3 m), R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 2 →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R ∅ := by
  intro m hm he R hF hRes
  exact main m R hF hRes hm he

end PEqualNP.Outside.L_lib_30707_aux

theorem PEqualNP.Outside.L_lib_30707 : (
let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C
let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
∀ m : ℕ, 6 ≤ m → m % 2 = 0 → Der (Cls (Ring 3 m) 0 1) 2 ∅
) := by
  exact PEqualNP.Outside.L_lib_30707_aux.main'
