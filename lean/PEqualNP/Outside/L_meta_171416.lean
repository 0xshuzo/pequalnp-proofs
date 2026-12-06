import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171416

private lemma even_mul_pred (m : ℕ) : 2 ∣ m * (m - 1) := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ j =>
      rcases ih with ⟨t, ht⟩
      refine ⟨t + j + 1, ?_⟩
      simp only [Nat.add_sub_cancel] at ht ⊢
      linarith

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
  Nat.mul_div_cancel' (even_mul_pred m)

private lemma pairIdx_symm (u v : ℕ) :
    PEqualNP.UniformTemplate.pairIdx u v = PEqualNP.UniformTemplate.pairIdx v u := by
  simp [PEqualNP.UniformTemplate.pairIdx, Nat.min_comm, Nat.max_comm]

private lemma pairIdx_lt {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ) < N * (N - 1) / 2 := by
  dsimp only [PEqualNP.UniformTemplate.pairIdx]
  set lo := min (i : ℕ) (j : ℕ)
  set hi := max (i : ℕ) (j : ℕ)
  have hlt : lo < hi := by
    have hne : (i : ℕ) ≠ (j : ℕ) := fun he => h (Fin.ext he)
    omega
  have hhi : hi < N := max_lt i.2 j.2
  have h1 : 2 * (hi * (hi - 1) / 2) = hi * (hi - 1) := two_mul_tri hi
  have h2 : 2 * (N * (N - 1) / 2) = N * (N - 1) := two_mul_tri N
  have h3 : hi * (hi - 1) + 2 * lo < hi * (hi + 1) := by
    have : hi * (hi - 1) + 2 * hi = hi * (hi + 1) := by
      cases hi with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega
  have h4 : hi * (hi + 1) ≤ N * (N - 1) := by
    have hle1 : hi ≤ N - 1 := by omega
    have hle2 : hi + 1 ≤ N := by omega
    calc hi * (hi + 1) ≤ (N - 1) * N := Nat.mul_le_mul hle1 hle2
      _ = N * (N - 1) := Nat.mul_comm _ _
  omega

private lemma pairIdx_inj_lt {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : PEqualNP.UniformTemplate.pairIdx i1 j1 = PEqualNP.UniformTemplate.pairIdx i2 j2) :
    i1 = i2 ∧ j1 = j2 := by
  dsimp only [PEqualNP.UniformTemplate.pairIdx] at heq
  rw [Nat.min_eq_left (le_of_lt h1), Nat.max_eq_right (le_of_lt h1),
      Nat.min_eq_left (le_of_lt h2), Nat.max_eq_right (le_of_lt h2)] at heq
  have ht1 := two_mul_tri j1
  have ht2 := two_mul_tri j2
  have hj : j1 = j2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha : j1 * (j1 - 1) + 2 * i1 < j1 * (j1 + 1) := by
        have : j1 * (j1 - 1) + 2 * j1 = j1 * (j1 + 1) := by
          cases j1 with
          | zero => omega
          | succ k => simp only [Nat.add_sub_cancel]; ring
        omega
      have hb : j1 * (j1 + 1) ≤ j2 * (j2 - 1) := by
        have : j1 + 1 ≤ j2 := hlt
        have : j1 ≤ j2 - 1 := by omega
        calc j1 * (j1 + 1) ≤ (j2 - 1) * j2 := Nat.mul_le_mul ‹_› ‹_›
          _ = j2 * (j2 - 1) := Nat.mul_comm _ _
      omega
    · have ha : j2 * (j2 - 1) + 2 * i2 < j2 * (j2 + 1) := by
        have : j2 * (j2 - 1) + 2 * j2 = j2 * (j2 + 1) := by
          cases j2 with
          | zero => omega
          | succ k => simp only [Nat.add_sub_cancel]; ring
        omega
      have hb : j2 * (j2 + 1) ≤ j1 * (j1 - 1) := by
        have : j2 + 1 ≤ j1 := hgt
        have : j2 ≤ j1 - 1 := by omega
        calc j2 * (j2 + 1) ≤ (j1 - 1) * j1 := Nat.mul_le_mul ‹_› ‹_›
          _ = j1 * (j1 - 1) := Nat.mul_comm _ _
      omega
  subst hj
  exact ⟨by omega, rfl⟩

private lemma pairIdx_eq_iff {i1 j1 i2 j2 : ℕ} (h1 : i1 ≠ j1) (h2 : i2 ≠ j2) :
    PEqualNP.UniformTemplate.pairIdx i1 j1 = PEqualNP.UniformTemplate.pairIdx i2 j2 ↔
      (i1 = i2 ∧ j1 = j2) ∨ (i1 = j2 ∧ j1 = i2) := by
  constructor
  · intro heq
    rcases lt_or_gt_of_ne h1 with h1' | h1' <;> rcases lt_or_gt_of_ne h2 with h2' | h2'
    · left; exact pairIdx_inj_lt h1' h2' heq
    · right
      rw [pairIdx_symm i2 j2] at heq
      have h := pairIdx_inj_lt h1' h2' heq
      exact ⟨h.1, h.2⟩
    · right
      rw [pairIdx_symm i1 j1] at heq
      have h := pairIdx_inj_lt h1' h2' heq
      exact ⟨h.2, h.1⟩
    · left
      rw [pairIdx_symm i1 j1, pairIdx_symm i2 j2] at heq
      have h := pairIdx_inj_lt h1' h2' heq
      exact ⟨h.2, h.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pairIdx_symm _ _

private lemma pairIdx_surj {N : ℕ} (hN : 2 ≤ N) (b : Fin (N * (N - 1) / 2)) :
    ∃ i j : Fin N, (i : ℕ) < (j : ℕ) ∧ PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ) = b.1 := by
  have hex : ∃ hi : ℕ, b.1 < (hi + 1) * hi / 2 := by
    refine ⟨N - 1, ?_⟩
    have : (N - 1 + 1) * (N - 1) = N * (N - 1) := by congr 1; omega
    rw [this]; exact b.2
  classical
  let hi := Nat.find hex
  have hhi_spec : b.1 < (hi + 1) * hi / 2 := Nat.find_spec hex
  have hhi_le : hi ≤ N - 1 := Nat.find_min' hex (by
    have : (N - 1 + 1) * (N - 1) = N * (N - 1) := by congr 1; omega
    rw [this]; exact b.2)
  have hhi_pos : 0 < hi := by
    by_contra h0
    have h0' : hi = 0 := by omega
    rw [h0'] at hhi_spec
    simp at hhi_spec
  have hhi_prev : ¬ (b.1 < ((hi - 1) + 1) * (hi - 1) / 2) :=
    Nat.find_min hex (by omega)
  have hhi_ge : hi * (hi - 1) / 2 ≤ b.1 := by
    have : (hi - 1) + 1 = hi := by omega
    rw [this] at hhi_prev
    omega
  let lo := b.1 - hi * (hi - 1) / 2
  have ht1 := two_mul_tri hi
  have ht2 := two_mul_tri (hi + 1)
  have hlo_lt : lo < hi := by
    have hmul : (hi + 1) * hi = hi * (hi - 1) + 2 * hi := by
      cases hi with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have ht2' : 2 * ((hi + 1) * hi / 2) = (hi + 1) * hi := by
      simpa [Nat.add_sub_cancel] using ht2
    omega
  refine ⟨⟨lo, by omega⟩, ⟨hi, by omega⟩, hlo_lt, ?_⟩
  dsimp only [PEqualNP.UniformTemplate.pairIdx]
  rw [Nat.min_eq_left (le_of_lt hlo_lt), Nat.max_eq_right (le_of_lt hlo_lt)]
  omega

private noncomputable def p1 {N : ℕ} (hN : 2 ≤ N) (b : Fin (N * (N - 1) / 2)) : Fin N :=
  Classical.choose (pairIdx_surj hN b)

private noncomputable def p2 {N : ℕ} (hN : 2 ≤ N) (b : Fin (N * (N - 1) / 2)) : Fin N :=
  Classical.choose (Classical.choose_spec (pairIdx_surj hN b))

private lemma p1_lt_p2 {N : ℕ} (hN : 2 ≤ N) (b : Fin (N * (N - 1) / 2)) :
    (p1 hN b : ℕ) < (p2 hN b : ℕ) :=
  (Classical.choose_spec (Classical.choose_spec (pairIdx_surj hN b))).1

private lemma pairIdx_p1_p2 {N : ℕ} (hN : 2 ≤ N) (b : Fin (N * (N - 1) / 2)) :
    PEqualNP.UniformTemplate.pairIdx (p1 hN b : ℕ) (p2 hN b : ℕ) = b.1 :=
  (Classical.choose_spec (Classical.choose_spec (pairIdx_surj hN b))).2

private lemma p1_p2_of_pairIdx {N : ℕ} (hN : 2 ≤ N) {i j : Fin N} (hij : (i : ℕ) < (j : ℕ)) :
    let b : Fin (N * (N - 1) / 2) := ⟨PEqualNP.UniformTemplate.pairIdx i.1 j.1,
      pairIdx_lt (fun h => ne_of_lt hij (congrArg Fin.val h))⟩
    p1 hN b = i ∧ p2 hN b = j := by
  intro b
  have h := pairIdx_inj_lt (p1_lt_p2 hN b) hij (pairIdx_p1_p2 hN b)
  exact ⟨Fin.ext h.1, Fin.ext h.2⟩

private noncomputable def act {N : ℕ} (hN : 2 ≤ N) (π : Equiv.Perm (Fin N))
    (y : Fin (N * (N - 1) / 2) → Bool) : Fin (N * (N - 1) / 2) → Bool :=
  fun b => y ⟨PEqualNP.UniformTemplate.pairIdx (π⁻¹ (p1 hN b) : ℕ) (π⁻¹ (p2 hN b) : ℕ),
    pairIdx_lt (fun h => ne_of_lt (p1_lt_p2 hN b) (congrArg Fin.val (π⁻¹.injective h)))⟩

private lemma getD_ofFn_lt {n : ℕ} (y : Fin n → Bool) (k : ℕ) (hk : k < n) :
    (List.ofFn y).getD k false = y ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

private lemma edge_act {N : ℕ} (hN : 2 ≤ N) (π : Equiv.Perm (Fin N))
    (y : Fin (N * (N - 1) / 2) → Bool) (i j : Fin N) (hij : i ≠ j) :
    (List.ofFn (act hN π y)).getD (PEqualNP.UniformTemplate.pairIdx (π i : ℕ) (π j : ℕ)) false =
      (List.ofFn y).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false := by
  have hlt1 : PEqualNP.UniformTemplate.pairIdx (π i : ℕ) (π j : ℕ) < N * (N - 1) / 2 :=
    pairIdx_lt (fun h => hij (π.injective h))
  have hlt2 : PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ) < N * (N - 1) / 2 :=
    pairIdx_lt hij
  rw [getD_ofFn_lt _ _ hlt1, getD_ofFn_lt _ _ hlt2]
  dsimp only [act]
  set b : Fin (N * (N - 1) / 2) := ⟨PEqualNP.UniformTemplate.pairIdx (π i : ℕ) (π j : ℕ), hlt1⟩
  have heq : PEqualNP.UniformTemplate.pairIdx (p1 hN b : ℕ) (p2 hN b : ℕ) =
      PEqualNP.UniformTemplate.pairIdx (π i : ℕ) (π j : ℕ) := pairIdx_p1_p2 hN b
  have hne1 : (p1 hN b : ℕ) ≠ (p2 hN b : ℕ) := ne_of_lt (p1_lt_p2 hN b)
  have hne2 : (π i : ℕ) ≠ (π j : ℕ) := fun h => hij (π.injective (Fin.ext h))
  rcases (pairIdx_eq_iff hne1 hne2).mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp1 : p1 hN b = π i := Fin.ext h1
    have hp2 : p2 hN b = π j := Fin.ext h2
    congr 1; ext; simp [hp1, hp2]
  · have hp1 : p1 hN b = π j := Fin.ext h1
    have hp2 : p2 hN b = π i := Fin.ext h2
    congr 1; ext; simp [hp1, hp2, pairIdx_symm]

private lemma act_one {N : ℕ} (hN : 2 ≤ N) (y : Fin (N * (N - 1) / 2) → Bool) :
    act hN 1 y = y := by
  funext b
  dsimp only [act]
  congr 1; ext
  simpa using pairIdx_p1_p2 hN b

private lemma act_mul {N : ℕ} (hN : 2 ≤ N) (π₁ π₂ : Equiv.Perm (Fin N))
    (y : Fin (N * (N - 1) / 2) → Bool) :
    act hN (π₁ * π₂) y = act hN π₁ (act hN π₂ y) := by
  funext b
  dsimp only [act]
  set u := π₁⁻¹ (p1 hN b)
  set v := π₁⁻¹ (p2 hN b)
  have huv : u ≠ v := fun h => ne_of_lt (p1_lt_p2 hN b) (congrArg Fin.val (π₁⁻¹.injective h))
  set b' : Fin (N * (N - 1) / 2) := ⟨PEqualNP.UniformTemplate.pairIdx (u : ℕ) (v : ℕ), pairIdx_lt huv⟩
  have heq : PEqualNP.UniformTemplate.pairIdx (p1 hN b' : ℕ) (p2 hN b' : ℕ) =
      PEqualNP.UniformTemplate.pairIdx (u : ℕ) (v : ℕ) := pairIdx_p1_p2 hN b'
  have hne1 : (p1 hN b' : ℕ) ≠ (p2 hN b' : ℕ) := ne_of_lt (p1_lt_p2 hN b')
  have hne2 : (u : ℕ) ≠ (v : ℕ) := fun h => huv (Fin.ext h)
  rcases (pairIdx_eq_iff hne1 hne2).mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp1 : p1 hN b' = u := Fin.ext h1
    have hp2 : p2 hN b' = v := Fin.ext h2
    congr 1; ext
    simp [hp1, hp2, u, v, Equiv.Perm.mul_apply]
  · have hp1 : p1 hN b' = v := Fin.ext h1
    have hp2 : p2 hN b' = u := Fin.ext h2
    congr 1; ext
    simp [hp1, hp2, u, v, Equiv.Perm.mul_apply, pairIdx_symm]

private def verts {q : ℕ} : List (Fin q × Fin q) → List (Fin q)
  | [] => []
  | (a, b) :: rest => a :: b :: verts rest

private lemma verts_length {q : ℕ} (L : List (Fin q × Fin q)) :
    (verts L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [verts, ih]
    omega

private def permOf {q : ℕ} : (L : List (Fin q × Fin q)) → (Fin L.length → Bool) → Equiv.Perm (Fin q)
  | [], _ => 1
  | (a, b) :: rest, m =>
    let tail := permOf rest (fun i => m i.succ)
    if m 0 then Equiv.swap a b * tail else tail

private lemma permOf_false {q : ℕ} (L : List (Fin q × Fin q)) :
    permOf L (fun _ => false) = 1 := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [permOf, ih]

private lemma permOf_apply_of_not_mem {q : ℕ} (L : List (Fin q × Fin q))
    (m : Fin L.length → Bool) {v : Fin q} (hv : v ∉ verts L) :
    permOf L m v = v := by
  induction L with
  | nil => simp [permOf]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [verts, List.mem_cons, not_or] at hv
    rcases hv with ⟨hva, hvb, hvr⟩
    simp only [permOf]
    split_ifs
    · rw [Equiv.Perm.mul_apply, ih _ hvr, Equiv.swap_apply_of_ne_of_ne hva hvb]
    · exact ih _ hvr

private lemma swap_comm_permOf {q : ℕ} (L : List (Fin q × Fin q))
    (m : Fin L.length → Bool) {a b : Fin q} (ha : a ∉ verts L) (hb : b ∉ verts L) :
    Equiv.swap a b * permOf L m = permOf L m * Equiv.swap a b := by
  ext v
  simp only [Equiv.Perm.mul_apply]
  by_cases hva : v = a
  · subst hva
    rw [Equiv.swap_apply_left, permOf_apply_of_not_mem L m ha, permOf_apply_of_not_mem L m hb,
        Equiv.swap_apply_left]
  · by_cases hvb : v = b
    · subst hvb
      rw [Equiv.swap_apply_right, permOf_apply_of_not_mem L m hb, permOf_apply_of_not_mem L m ha,
          Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]
      have h1 : permOf L m v ≠ a := by
        intro h
        have := (permOf L m).injective (h.trans (permOf_apply_of_not_mem L m ha).symm)
        exact hva this
      have h2 : permOf L m v ≠ b := by
        intro h
        have := (permOf L m).injective (h.trans (permOf_apply_of_not_mem L m hb).symm)
        exact hvb this
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma permOf_mul {q : ℕ} (L : List (Fin q × Fin q)) (hnd : (verts L).Nodup)
    (m1 m2 : Fin L.length → Bool) :
    permOf L m1 * permOf L m2 = permOf L (fun i => xor (m1 i) (m2 i)) := by
  induction L with
  | nil => simp [permOf]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [verts, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨_, ha⟩, ⟨hb, hnd'⟩⟩
    have ihr := ih hnd' (fun i => m1 i.succ) (fun i => m2 i.succ)
    simp only [permOf]
    cases hm1 : m1 0 <;> cases hm2 : m2 0
    · simpa using ihr
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      rw [← mul_assoc, ← swap_comm_permOf rest _ ha hb, mul_assoc, ihr]
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.xor_false]
      rw [mul_assoc, ihr]
    · simp only [↓reduceIte, Bool.xor_self, Bool.false_eq_true]
      rw [mul_assoc, ← mul_assoc (permOf rest _), ← swap_comm_permOf rest _ ha hb,
          ← mul_assoc, ← mul_assoc (Equiv.swap a b), Equiv.swap_mul_self, one_mul, ihr]

private lemma permOf_mul_self {q : ℕ} (L : List (Fin q × Fin q)) (hnd : (verts L).Nodup)
    (m : Fin L.length → Bool) :
    permOf L m * permOf L m = 1 := by
  rw [permOf_mul L hnd m m]
  have h : (fun i => xor (m i) (m i)) = fun _ => false := by funext i; simp
  rw [h, permOf_false]

private lemma permOf_inv {q : ℕ} (L : List (Fin q × Fin q)) (hnd : (verts L).Nodup)
    (m : Fin L.length → Bool) :
    (permOf L m)⁻¹ = permOf L m := by
  symm
  exact eq_inv_of_mul_eq_one_left (permOf_mul_self L hnd m)

private lemma permOf_comm {q : ℕ} (L : List (Fin q × Fin q)) (hnd : (verts L).Nodup)
    (m1 m2 : Fin L.length → Bool) :
    permOf L m1 * permOf L m2 = permOf L m2 * permOf L m1 := by
  rw [permOf_mul L hnd, permOf_mul L hnd]
  congr 1; funext i; exact Bool.xor_comm _ _

private def Indep {q : ℕ} (H : Subgroup (Equiv.Perm (Fin q))) (L : List (Fin q × Fin q)) : Prop :=
  ∀ m : Fin L.length → Bool, (∃ i, m i = true) → permOf L m ∉ H

private lemma exists_maximal_indep {q : ℕ} (H : Subgroup (Equiv.Perm (Fin q)))
    (L : List (Fin q × Fin q)) (hnd : (verts L).Nodup) (hind : Indep H L) :
    ∃ L' : List (Fin q × Fin q), (verts L').Nodup ∧ Indep H L' ∧
      ∀ x y : Fin q, x ≠ y → x ∉ verts L' → y ∉ verts L' →
        ∃ m : Fin L'.length → Bool, Equiv.swap x y * permOf L' m ∈ H := by
  have hlen : (verts L).length ≤ q := by
    have := hnd.length_le_card
    simpa using this
  generalize hk : q - (verts L).length = k
  induction k using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    by_cases hex : ∃ x y : Fin q, x ≠ y ∧ x ∉ verts L ∧ y ∉ verts L ∧ Indep H ((x, y) :: L)
    · rcases hex with ⟨x, y, hxy, hx, hy, hind'⟩
      have hnd' : (verts ((x, y) :: L)).Nodup := by
        simp [verts, List.nodup_cons, hxy, hx, hy, hnd]
      have hlen' : (verts ((x, y) :: L)).length ≤ q := by
        have := hnd'.length_le_card
        simpa using this
      have hlt : q - (verts ((x, y) :: L)).length < k := by
        simp [verts] at hlen' ⊢
        omega
      exact ih (q - (verts ((x, y) :: L)).length) hlt ((x, y) :: L) hnd' hind' hlen' rfl
    · refine ⟨L, hnd, hind, ?_⟩
      intro x y hxy hx hy
      have hni : ¬ Indep H ((x, y) :: L) := fun hi => hex ⟨x, y, hxy, hx, hy, hi⟩
      unfold Indep at hni
      push Not at hni
      rcases hni with ⟨m, ⟨i, hi⟩, hmem⟩
      cases hm0 : m 0
      · exfalso
        have htail_ex : ∃ j : Fin L.length, m j.succ = true := by
          cases i using Fin.cases with
          | zero => rw [hm0] at hi; simp at hi
          | succ j => exact ⟨j, hi⟩
        simp only [permOf, hm0, Bool.false_eq_true, ↓reduceIte] at hmem
        exact hind (fun j => m j.succ) htail_ex hmem
      · refine ⟨fun j => m j.succ, ?_⟩
        simpa [permOf, hm0] using hmem

private lemma indep_card_le {q M : ℕ} (H : Subgroup (Equiv.Perm (Fin q)))
    (f : Equiv.Perm (Fin q) → Fin M)
    (hf : ∀ π₁ π₂, f π₁ = f π₂ → π₁ * π₂⁻¹ ∈ H)
    (L : List (Fin q × Fin q)) (hnd : (verts L).Nodup) (hind : Indep H L) :
    2 ^ L.length ≤ M := by
  have hinj : Function.Injective (fun m : Fin L.length → Bool => f (permOf L m)) := by
    intro m1 m2 heq
    have hmem : permOf L m1 * (permOf L m2)⁻¹ ∈ H := hf _ _ heq
    rw [permOf_inv L hnd, permOf_mul L hnd] at hmem
    by_contra hne
    have hex : ∃ i, xor (m1 i) (m2 i) = true := by
      by_contra hall
      push Not at hall
      apply hne
      funext i
      have hi := hall i
      cases h1 : m1 i <;> cases h2 : m2 i <;> simp_all
    exact hind (fun i => xor (m1 i) (m2 i)) hex hmem
  have hc := Fintype.card_le_of_injective _ hinj
  simpa using hc

private def c3 {q : ℕ} (u v w : Fin q) : Equiv.Perm (Fin q) :=
  Equiv.swap u v * Equiv.swap v w * Equiv.swap u v * Equiv.swap v w

private lemma c3_mem_of_maximal {q : ℕ} (H : Subgroup (Equiv.Perm (Fin q)))
    (L : List (Fin q × Fin q)) (hnd : (verts L).Nodup)
    (hmax : ∀ x y : Fin q, x ≠ y → x ∉ verts L → y ∉ verts L →
      ∃ m : Fin L.length → Bool, Equiv.swap x y * permOf L m ∈ H)
    {u v w : Fin q} (huv : u ≠ v) (hvw : v ≠ w)
    (hu : u ∉ verts L) (hv : v ∉ verts L) (hw : w ∉ verts L) :
    c3 u v w ∈ H := by
  rcases hmax u v huv hu hv with ⟨m1, hm1⟩
  rcases hmax v w hvw hv hw with ⟨m2, hm2⟩
  have hcomm : (Equiv.swap u v * permOf L m1) * (Equiv.swap v w * permOf L m2) *
      (Equiv.swap u v * permOf L m1)⁻¹ * (Equiv.swap v w * permOf L m2)⁻¹ ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem hm1 hm2) (H.inv_mem hm1)) (H.inv_mem hm2)
  have heq : (Equiv.swap u v * permOf L m1) * (Equiv.swap v w * permOf L m2) *
      (Equiv.swap u v * permOf L m1)⁻¹ * (Equiv.swap v w * permOf L m2)⁻¹ = c3 u v w := by
    rw [mul_inv_rev, mul_inv_rev, permOf_inv L hnd, permOf_inv L hnd,
        Equiv.swap_inv, Equiv.swap_inv]
    rw [← swap_comm_permOf L m1 hu hv, ← swap_comm_permOf L m2 hv hw]
    dsimp only [c3]
    calc Equiv.swap u v * permOf L m1 * (Equiv.swap v w * permOf L m2) *
          (Equiv.swap u v * permOf L m1) * (Equiv.swap v w * permOf L m2)
        = Equiv.swap u v * (permOf L m1 * Equiv.swap v w) * permOf L m2 *
          Equiv.swap u v * permOf L m1 * Equiv.swap v w * permOf L m2 := by
            simp only [mul_assoc]
      _ = Equiv.swap u v * (Equiv.swap v w * permOf L m1) * permOf L m2 *
          Equiv.swap u v * permOf L m1 * Equiv.swap v w * permOf L m2 := by
            rw [← swap_comm_permOf L m1 hv hw]
      _ = Equiv.swap u v * Equiv.swap v w * (permOf L m1 * (permOf L m2 * Equiv.swap u v)) *
          permOf L m1 * Equiv.swap v w * permOf L m2 := by
            simp only [mul_assoc]
      _ = Equiv.swap u v * Equiv.swap v w * (permOf L m1 * (Equiv.swap u v * permOf L m2)) *
          permOf L m1 * Equiv.swap v w * permOf L m2 := by
            rw [← swap_comm_permOf L m2 hu hv]
      _ = Equiv.swap u v * Equiv.swap v w * ((permOf L m1 * Equiv.swap u v) * permOf L m2) *
          permOf L m1 * Equiv.swap v w * permOf L m2 := by
            simp only [mul_assoc]
      _ = Equiv.swap u v * Equiv.swap v w * ((Equiv.swap u v * permOf L m1) * permOf L m2) *
          permOf L m1 * Equiv.swap v w * permOf L m2 := by
            rw [← swap_comm_permOf L m1 hu hv]
      _ = Equiv.swap u v * Equiv.swap v w * Equiv.swap u v *
          ((permOf L m1 * permOf L m2) * permOf L m1) * Equiv.swap v w * permOf L m2 := by
            simp only [mul_assoc]
      _ = Equiv.swap u v * Equiv.swap v w * Equiv.swap u v *
          (permOf L m2 * (permOf L m1 * permOf L m1)) * Equiv.swap v w * permOf L m2 := by
            rw [permOf_comm L hnd m1 m2]; simp only [mul_assoc]
      _ = Equiv.swap u v * Equiv.swap v w * Equiv.swap u v *
          (permOf L m2 * Equiv.swap v w) * permOf L m2 := by
            rw [permOf_mul_self L hnd m1, mul_one]; simp only [mul_assoc]
      _ = Equiv.swap u v * Equiv.swap v w * Equiv.swap u v *
          (Equiv.swap v w * permOf L m2) * permOf L m2 := by
            rw [← swap_comm_permOf L m2 hv hw]
      _ = Equiv.swap u v * Equiv.swap v w * Equiv.swap u v * Equiv.swap v w *
          (permOf L m2 * permOf L m2) := by
            simp only [mul_assoc]
      _ = Equiv.swap u v * Equiv.swap v w * Equiv.swap u v * Equiv.swap v w := by
            rw [permOf_mul_self L hnd m2, mul_one]
  rwa [heq] at hcomm

private lemma c3_apply_u {q : ℕ} {u v w : Fin q} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    c3 u v w u = w := by
  dsimp only [c3]
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv huw,
        Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm, Equiv.swap_apply_left]

private lemma c3_apply_v {q : ℕ} {u v w : Fin q} (_huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    c3 u v w v = u := by
  dsimp only [c3]
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]

private lemma c3_apply_w {q : ℕ} {u v w : Fin q} (huv : u ≠ v) (huw : u ≠ w) (_hvw : v ≠ w) :
    c3 u v w w = v := by
  dsimp only [c3]
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne huv huw]

private lemma c3_apply_other {q : ℕ} {u v w x : Fin q}
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w) :
    c3 u v w x = x := by
  dsimp only [c3]
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv,
        Equiv.swap_apply_of_ne_of_ne hxv hxw]

private lemma exists_perm_match_target {q : ℕ} (H : Subgroup (Equiv.Perm (Fin q)))
    (R Ru A₁ A₂ : Finset (Fin q))
    (hc3 : ∀ u v w : Fin q, u ≠ v → v ≠ w → u ∉ R → v ∉ R → w ∉ R → c3 u v w ∈ H)
    (hinter : A₁ ∩ R = A₂ ∩ R)
    (hpos : ((Ru \ R) ∩ A₂).card ≤ (A₁ \ R).card)
    (hneg : ((Ru \ R) \ A₂).card ≤ ((Finset.univ \ R) \ A₁).card)
    (hfree : 2 ≤ ((Finset.univ \ R) \ (Ru \ R)).card) :
    ∃ τ ∈ H, (A₁.map τ.toEmbedding) ∩ Ru = A₂ ∩ Ru := by
  set T := Ru \ R
  set Tp := T ∩ A₂
  set Tm := T \ A₂
  have hstep : ∀ (k : ℕ) (A : Finset (Fin q)),
      A ∩ R = A₂ ∩ R →
      Tp.card ≤ (A \ R).card →
      Tm.card ≤ ((Finset.univ \ R) \ A).card →
      (Tp \ A).card + (Tm ∩ A).card = k →
      ∃ τ ∈ H, (A.map τ.toEmbedding) ∩ Ru = A₂ ∩ Ru := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro A hAR hAp hAn hk
      by_cases hTp : (Tp \ A).Nonempty
      · rcases hTp with ⟨y, hy⟩
        have hyTp : y ∈ Tp := (Finset.mem_sdiff.mp hy).1
        have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
        have hyT : y ∈ T := (Finset.mem_inter.mp hyTp).1
        have hyR : y ∉ R := (Finset.mem_sdiff.mp hyT).2
        have hx_ne : ((A \ R) \ Tp).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hsub : A \ R ⊆ Tp := Finset.sdiff_eq_empty_iff_subset.mp hempty
          have hsub' : A \ R ⊆ Tp.erase y := by
            intro v hv
            exact Finset.mem_erase.mpr ⟨fun hvy => hyA (hvy ▸ (Finset.mem_sdiff.mp hv).1), hsub hv⟩
          have hc1 : (A \ R).card ≤ (Tp.erase y).card := Finset.card_le_card hsub'
          rw [Finset.card_erase_of_mem hyTp] at hc1
          have hposTp : 0 < Tp.card := Finset.card_pos.mpr ⟨y, hyTp⟩
          omega
        rcases hx_ne with ⟨x, hx⟩
        have hxAR : x ∈ A \ R := (Finset.mem_sdiff.mp hx).1
        have hxA : x ∈ A := (Finset.mem_sdiff.mp hxAR).1
        have hxR : x ∉ R := (Finset.mem_sdiff.mp hxAR).2
        have hxTp : x ∉ Tp := (Finset.mem_sdiff.mp hx).2
        have hxy : x ≠ y := fun h => hyA (h ▸ hxA)
        have hz_ne : (((Finset.univ \ R) \ T).erase x).Nonempty := by
          have hc : 1 ≤ (((Finset.univ \ R) \ T).erase x).card := by
            have := Finset.card_erase_le (s := (Finset.univ \ R) \ T) (a := x)
            by_cases hxin : x ∈ (Finset.univ \ R) \ T
            · rw [Finset.card_erase_of_mem hxin]; omega
            · rw [Finset.erase_eq_of_notMem hxin]; omega
          exact Finset.card_pos.mp (by omega)
        rcases hz_ne with ⟨z, hz⟩
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        have hzF : z ∈ (Finset.univ \ R) \ T := (Finset.mem_erase.mp hz).2
        have hzR : z ∉ R := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzF).1).2
        have hzT : z ∉ T := (Finset.mem_sdiff.mp hzF).2
        have hzy : z ≠ y := fun h => hzT (h ▸ hyT)
        let σ := c3 x z y
        have hσH : σ ∈ H := hc3 x z y hzx.symm hzy hxR hzR hyR
        have hσ_fixR : ∀ v ∈ R, σ v = v := by
          intro v hv
          exact c3_apply_other (fun h => hxR (h ▸ hv)) (fun h => hzR (h ▸ hv)) (fun h => hyR (h ▸ hv))
        let A' := A.map σ.toEmbedding
        have hA'_mem : ∀ v, v ∈ A' ↔ σ⁻¹ v ∈ A := by
          intro v
          simp only [A', Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨w, hw, rfl⟩; simpa using hw
          · intro hv; exact ⟨σ⁻¹ v, hv, by simp⟩
        have hσx : σ x = y := c3_apply_u hzx.symm hxy hzy
        have hσz : σ z = x := c3_apply_v hzx.symm hxy hzy
        have hσy : σ y = z := c3_apply_w hzx.symm hxy hzy
        have hσinv_y : σ⁻¹ y = x := by rw [← hσx]; simp
        have hσinv_x : σ⁻¹ x = z := by rw [← hσz]; simp
        have hσinv_other : ∀ v, v ≠ x → v ≠ y → v ≠ z → σ⁻¹ v = v := by
          intro v hvx hvy hvz
          have h := c3_apply_other hvx hvy hvz
          have h' : σ v = v := c3_apply_other hvx hvz hvy
          calc σ⁻¹ v = σ⁻¹ (σ v) := by rw [h']
            _ = v := by simp
        have hA'R : A' ∩ R = A₂ ∩ R := by
          rw [← hAR]
          ext v
          simp only [Finset.mem_inter, hA'_mem]
          constructor
          · rintro ⟨hv1, hv2⟩
            have hfix : σ⁻¹ v = v := by
              calc σ⁻¹ v = σ⁻¹ (σ v) := by rw [hσ_fixR v hv2]
                _ = v := by simp
            rw [hfix] at hv1
            exact ⟨hv1, hv2⟩
          · rintro ⟨hv1, hv2⟩
            have hfix : σ⁻¹ v = v := by
              calc σ⁻¹ v = σ⁻¹ (σ v) := by rw [hσ_fixR v hv2]
                _ = v := by simp
            rw [hfix]
            exact ⟨hv1, hv2⟩
        have hA'card : (A' \ R).card = (A \ R).card := by
          have h1 : A'.card = A.card := Finset.card_map _
          have h2 : (A' ∩ R).card = (A ∩ R).card := by rw [hA'R, hAR]
          have h3 : (A' \ R).card + (A' ∩ R).card = A'.card := Finset.card_sdiff_add_card_inter A' R
          have h4 : (A \ R).card + (A ∩ R).card = A.card := Finset.card_sdiff_add_card_inter A R
          omega
        have hA'ncard : ((Finset.univ \ R) \ A').card = ((Finset.univ \ R) \ A).card := by
          have h1 : ((Finset.univ \ R) \ A').card = (Finset.univ \ R).card - (A' \ R).card := by
            rw [Finset.card_sdiff]
            have heq : A' ∩ (Finset.univ \ R) = A' \ R := by ext v; simp [and_comm]
            rw [heq]
          have h2 : ((Finset.univ \ R) \ A).card = (Finset.univ \ R).card - (A \ R).card := by
            rw [Finset.card_sdiff]
            have heq : A ∩ (Finset.univ \ R) = A \ R := by ext v; simp [and_comm]
            rw [heq]
          omega
        have hsub1 : Tp \ A' ⊆ (Tp \ A).erase y := by
          intro v hv
          have hvTp : v ∈ Tp := (Finset.mem_sdiff.mp hv).1
          have hvA' : v ∉ A' := (Finset.mem_sdiff.mp hv).2
          have hvy : v ≠ y := by
            intro heq; subst heq
            exact hvA' ((hA'_mem v).mpr (by rw [hσinv_y]; exact hxA))
          have hvx : v ≠ x := fun heq => hxTp (heq ▸ hvTp)
          have hvz : v ≠ z := fun heq => hzT (heq ▸ (Finset.mem_inter.mp hvTp).1)
          have hvA : v ∉ A := by
            intro hmem
            apply hvA'
            rw [hA'_mem, hσinv_other v hvx hvy hvz]
            exact hmem
          exact Finset.mem_erase.mpr ⟨hvy, Finset.mem_sdiff.mpr ⟨hvTp, hvA⟩⟩
        have hsub2 : Tm ∩ A' ⊆ Tm ∩ A := by
          intro v hv
          have hvTm : v ∈ Tm := (Finset.mem_inter.mp hv).1
          have hvA' : v ∈ A' := (Finset.mem_inter.mp hv).2
          have hvy : v ≠ y := fun heq => (Finset.mem_sdiff.mp hvTm).2 (heq ▸ (Finset.mem_inter.mp hyTp).2)
          have hvz : v ≠ z := fun heq => hzT (heq ▸ (Finset.mem_sdiff.mp hvTm).1)
          by_cases hvx : v = x
          · subst hvx; exact Finset.mem_inter.mpr ⟨hvTm, hxA⟩
          · rw [hA'_mem, hσinv_other v hvx hvy hvz] at hvA'
            exact Finset.mem_inter.mpr ⟨hvTm, hvA'⟩
        have hlt : (Tp \ A').card + (Tm ∩ A').card < k := by
          have hc1 : (Tp \ A').card ≤ ((Tp \ A).erase y).card := Finset.card_le_card hsub1
          rw [Finset.card_erase_of_mem hy] at hc1
          have hc2 : (Tm ∩ A').card ≤ (Tm ∩ A).card := Finset.card_le_card hsub2
          have hpos1 : 0 < (Tp \ A).card := Finset.card_pos.mpr ⟨y, hy⟩
          omega
        rcases ih _ hlt A' hA'R (by omega) (by omega) rfl with ⟨τ', hτ'H, hτ'eq⟩
        refine ⟨τ' * σ, H.mul_mem hτ'H hσH, ?_⟩
        have hmap : A.map (τ' * σ).toEmbedding = A'.map τ'.toEmbedding := by
          ext v
          simp only [A', Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
          constructor
          · rintro ⟨w, hw, rfl⟩; exact ⟨σ w, ⟨w, hw, rfl⟩, rfl⟩
          · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
        rw [hmap, hτ'eq]
      · have hTp_sub : Tp ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hTp)
        by_cases hTm : (Tm ∩ A).Nonempty
        · rcases hTm with ⟨x, hx⟩
          have hxTm : x ∈ Tm := (Finset.mem_inter.mp hx).1
          have hxA : x ∈ A := (Finset.mem_inter.mp hx).2
          have hxT : x ∈ T := (Finset.mem_sdiff.mp hxTm).1
          have hxR : x ∉ R := (Finset.mem_sdiff.mp hxT).2
          have hy_ne : (((Finset.univ \ R) \ A) \ Tm).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hempty
            have hsub : (Finset.univ \ R) \ A ⊆ Tm := Finset.sdiff_eq_empty_iff_subset.mp hempty
            have hsub' : (Finset.univ \ R) \ A ⊆ Tm.erase x := by
              intro v hv
              exact Finset.mem_erase.mpr ⟨fun hvx => (Finset.mem_sdiff.mp hv).2 (hvx ▸ hxA), hsub hv⟩
            have hc1 : ((Finset.univ \ R) \ A).card ≤ (Tm.erase x).card := Finset.card_le_card hsub'
            rw [Finset.card_erase_of_mem hxTm] at hc1
            have hposTm : 0 < Tm.card := Finset.card_pos.mpr ⟨x, hxTm⟩
            omega
          rcases hy_ne with ⟨y, hy⟩
          have hyNA : y ∈ (Finset.univ \ R) \ A := (Finset.mem_sdiff.mp hy).1
          have hyR : y ∉ R := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyNA).1).2
          have hyA : y ∉ A := (Finset.mem_sdiff.mp hyNA).2
          have hyTm : y ∉ Tm := (Finset.mem_sdiff.mp hy).2
          have hyT : y ∉ T := by
            intro hmem
            by_cases hyA2 : y ∈ A₂
            · exact hyA (hTp_sub (Finset.mem_inter.mpr ⟨hmem, hyA2⟩))
            · exact hyTm (Finset.mem_sdiff.mpr ⟨hmem, hyA2⟩)
          have hxy : y ≠ x := fun h => hyA (h ▸ hxA)
          have hz_ne : (((Finset.univ \ R) \ T).erase y).Nonempty := by
            have hc : 1 ≤ (((Finset.univ \ R) \ T).erase y).card := by
              by_cases hyin : y ∈ (Finset.univ \ R) \ T
              · rw [Finset.card_erase_of_mem hyin]; omega
              · rw [Finset.erase_eq_of_notMem hyin]; omega
            exact Finset.card_pos.mp (by omega)
          rcases hz_ne with ⟨z, hz⟩
          have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
          have hzF : z ∈ (Finset.univ \ R) \ T := (Finset.mem_erase.mp hz).2
          have hzR : z ∉ R := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzF).1).2
          have hzT : z ∉ T := (Finset.mem_sdiff.mp hzF).2
          have hzx : z ≠ x := fun h => hzT (h ▸ hxT)
          let σ := c3 y z x
          have hσH : σ ∈ H := hc3 y z x hzy.symm hzx hyR hzR hxR
          have hσ_fixR : ∀ v ∈ R, σ v = v := by
            intro v hv
            exact c3_apply_other (fun h => hyR (h ▸ hv)) (fun h => hzR (h ▸ hv)) (fun h => hxR (h ▸ hv))
          let A' := A.map σ.toEmbedding
          have hA'_mem : ∀ v, v ∈ A' ↔ σ⁻¹ v ∈ A := by
            intro v
            simp only [A', Finset.mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨w, hw, rfl⟩; simpa using hw
            · intro hv; exact ⟨σ⁻¹ v, hv, by simp⟩
          have hσy : σ y = x := c3_apply_u hzy.symm hxy hzx
          have hσinv_x : σ⁻¹ x = y := by rw [← hσy]; simp
          have hσinv_other : ∀ v, v ≠ x → v ≠ y → v ≠ z → σ⁻¹ v = v := by
            intro v hvx hvy hvz
            have h' : σ v = v := c3_apply_other hvy hvz hvx
            calc σ⁻¹ v = σ⁻¹ (σ v) := by rw [h']
              _ = v := by simp
          have hA'R : A' ∩ R = A₂ ∩ R := by
            rw [← hAR]
            ext v
            simp only [Finset.mem_inter, hA'_mem]
            constructor
            · rintro ⟨hv1, hv2⟩
              have hfix : σ⁻¹ v = v := by
                calc σ⁻¹ v = σ⁻¹ (σ v) := by rw [hσ_fixR v hv2]
                  _ = v := by simp
              rw [hfix] at hv1
              exact ⟨hv1, hv2⟩
            · rintro ⟨hv1, hv2⟩
              have hfix : σ⁻¹ v = v := by
                calc σ⁻¹ v = σ⁻¹ (σ v) := by rw [hσ_fixR v hv2]
                  _ = v := by simp
              rw [hfix]
              exact ⟨hv1, hv2⟩
          have hA'card : (A' \ R).card = (A \ R).card := by
            have h1 : A'.card = A.card := Finset.card_map _
            have h2 : (A' ∩ R).card = (A ∩ R).card := by rw [hA'R, hAR]
            have h3 : (A' \ R).card + (A' ∩ R).card = A'.card := Finset.card_sdiff_add_card_inter A' R
            have h4 : (A \ R).card + (A ∩ R).card = A.card := Finset.card_sdiff_add_card_inter A R
            omega
          have hA'ncard : ((Finset.univ \ R) \ A').card = ((Finset.univ \ R) \ A).card := by
            have h1 : ((Finset.univ \ R) \ A').card = (Finset.univ \ R).card - (A' \ R).card := by
              rw [Finset.card_sdiff]
              have heq : A' ∩ (Finset.univ \ R) = A' \ R := by ext v; simp [and_comm]
              rw [heq]
            have h2 : ((Finset.univ \ R) \ A).card = (Finset.univ \ R).card - (A \ R).card := by
              rw [Finset.card_sdiff]
              have heq : A ∩ (Finset.univ \ R) = A \ R := by ext v; simp [and_comm]
              rw [heq]
            omega
          have hTp_sub' : Tp \ A' = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]
            intro v hvTp
            have hvx : v ≠ x := fun heq => (Finset.mem_sdiff.mp hxTm).2 (heq ▸ (Finset.mem_inter.mp hvTp).2)
            have hvy : v ≠ y := fun heq => hyT (heq ▸ (Finset.mem_inter.mp hvTp).1)
            have hvz : v ≠ z := fun heq => hzT (heq ▸ (Finset.mem_inter.mp hvTp).1)
            rw [hA'_mem, hσinv_other v hvx hvy hvz]
            exact hTp_sub hvTp
          have hsub2 : Tm ∩ A' ⊆ (Tm ∩ A).erase x := by
            intro v hv
            have hvTm : v ∈ Tm := (Finset.mem_inter.mp hv).1
            have hvA' : v ∈ A' := (Finset.mem_inter.mp hv).2
            have hvx : v ≠ x := by
              intro heq; subst heq
              exact hyA (by rw [← hσinv_x]; exact (hA'_mem v).mp hvA')
            have hvy : v ≠ y := fun heq => hyT (heq ▸ (Finset.mem_sdiff.mp hvTm).1)
            have hvz : v ≠ z := fun heq => hzT (heq ▸ (Finset.mem_sdiff.mp hvTm).1)
            rw [hA'_mem, hσinv_other v hvx hvy hvz] at hvA'
            exact Finset.mem_erase.mpr ⟨hvx, Finset.mem_inter.mpr ⟨hvTm, hvA'⟩⟩
          have hlt : (Tp \ A').card + (Tm ∩ A').card < k := by
            rw [hTp_sub', Finset.card_empty, zero_add]
            have hc2 : (Tm ∩ A').card ≤ ((Tm ∩ A).erase x).card := Finset.card_le_card hsub2
            rw [Finset.card_erase_of_mem hx] at hc2
            have hpos2 : 0 < (Tm ∩ A).card := Finset.card_pos.mpr ⟨x, hx⟩
            omega
          rcases ih _ hlt A' hA'R (by omega) (by omega) rfl with ⟨τ', hτ'H, hτ'eq⟩
          refine ⟨τ' * σ, H.mul_mem hτ'H hσH, ?_⟩
          have hmap : A.map (τ' * σ).toEmbedding = A'.map τ'.toEmbedding := by
            ext v
            simp only [A', Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
            constructor
            · rintro ⟨w, hw, rfl⟩; exact ⟨σ w, ⟨w, hw, rfl⟩, rfl⟩
            · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
          rw [hmap, hτ'eq]
        · have hTm_empty : Tm ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTm
          refine ⟨1, H.one_mem, ?_⟩
          have hmap1 : A.map (1 : Equiv.Perm (Fin q)).toEmbedding = A := by
            ext v
            simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.one_apply, exists_eq_right]
          rw [hmap1]
          ext v
          simp only [Finset.mem_inter]
          by_cases hvR : v ∈ R
          · have h1 : v ∈ A ∩ R ↔ v ∈ A₂ ∩ R := by rw [hAR]
            simp only [Finset.mem_inter, hvR, and_true] at h1
            exact ⟨fun ⟨hA, hRu⟩ => ⟨h1.mp hA, hRu⟩, fun ⟨hA2, hRu⟩ => ⟨h1.mpr hA2, hRu⟩⟩
          · constructor
            · rintro ⟨hA, hRu⟩
              refine ⟨?_, hRu⟩
              by_contra hA2
              have hvTm : v ∈ Tm := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hRu, hvR⟩, hA2⟩
              have hvIn : v ∈ Tm ∩ A := Finset.mem_inter.mpr ⟨hvTm, hA⟩
              rw [hTm_empty] at hvIn
              exact Finset.notMem_empty v hvIn
            · rintro ⟨hA2, hRu⟩
              have hvTp : v ∈ Tp := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hRu, hvR⟩, hA2⟩
              exact ⟨hTp_sub hvTp, hRu⟩
  exact hstep _ A₁ hinter hpos hneg rfl

private def flipSlot (s : Fin 48) : Fin 48 :=
  if h1 : s.1 < 8 then ⟨s.1 + 8, by omega⟩
  else if h2 : s.1 < 16 then ⟨s.1 - 8, by omega⟩
  else if h3 : s.1 < 20 then ⟨s.1 + 4, by omega⟩
  else if h4 : s.1 < 24 then ⟨s.1 - 4, by omega⟩
  else s

private lemma flipSlot_invol (s : Fin 48) : flipSlot (flipSlot s) = s := by
  fin_cases s <;> decide

private lemma pow3_ge_48 (k : ℕ) (hk : 4 ≤ k) : 48 ≤ 3 ^ k :=
  le_trans (by decide : 48 ≤ 3 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 3) hk)

private lemma budget_le {t q N : ℕ}
    (hN : q * t + q * (q - 1) / 2 * t * 3 ^ 459 ≤ N) :
    q * t + (q * (q - 1) / 2) * t * 48 ≤ N := by
  have h1 : (q * (q - 1) / 2) * t * 48 ≤ (q * (q - 1) / 2) * t * 3 ^ 459 :=
    Nat.mul_le_mul_left _ (pow3_ge_48 459 (by decide))
  exact le_trans (Nat.add_le_add_left h1 _) hN

private def vBase {t q N : ℕ} (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (v : Fin q) (r : Fin t) : Fin N :=
  ⟨v.1 * t + r.1, by
    have h1 : (v.1 + 1) * t ≤ q * t := Nat.mul_le_mul_right t v.2
    have h2 : v.1 * t + r.1 < (v.1 + 1) * t := by rw [Nat.add_mul, one_mul]; omega
    omega⟩

private def vGad {t q N : ℕ} (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (e : Fin (q * (q - 1) / 2)) (r : Fin t) (s : Fin 48) : Fin N :=
  ⟨q * t + (e.1 * t + r.1) * 48 + s.1, by
    have h1 : (e.1 + 1) * t ≤ (q * (q - 1) / 2) * t := Nat.mul_le_mul_right t e.2
    have h2 : e.1 * t + r.1 < (e.1 + 1) * t := by rw [Nat.add_mul, one_mul]; omega
    have h3 : (e.1 * t + r.1 + 1) * 48 ≤ (q * (q - 1) / 2) * t * 48 :=
      Nat.mul_le_mul_right 48 (by omega)
    have h4 : (e.1 * t + r.1) * 48 + s.1 < (e.1 * t + r.1 + 1) * 48 := by omega
    omega⟩

private lemma vBase_ne_vGad {t q N : ℕ} (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (v : Fin q) (r1 : Fin t) (e : Fin (q * (q - 1) / 2)) (r2 : Fin t) (s : Fin 48) :
    vBase hN v r1 ≠ vGad hN e r2 s := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [vBase, vGad] at hv
  have h1 : (v.1 + 1) * t ≤ q * t := Nat.mul_le_mul_right t v.2
  have h2 : v.1 * t + r1.1 < (v.1 + 1) * t := by rw [Nat.add_mul, one_mul]; omega
  omega

private lemma vGad_inj {t q N : ℕ} (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    {e1 e2 : Fin (q * (q - 1) / 2)} {r1 r2 : Fin t} {s1 s2 : Fin 48}
    (h : vGad hN e1 r1 s1 = vGad hN e2 r2 s2) :
    e1 = e2 ∧ r1 = r2 ∧ s1 = s2 := by
  have hv := congrArg Fin.val h
  dsimp only [vGad] at hv
  have her : e1.1 * t + r1.1 = e2.1 * t + r2.1 := by omega
  have hs : s1.1 = s2.1 := by omega
  have he : e1.1 = e2.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (e1.1 + 1) * t ≤ e2.1 * t := Nat.mul_le_mul_right t hlt
      rw [Nat.add_mul, one_mul] at this
      omega
    · have : (e2.1 + 1) * t ≤ e1.1 * t := Nat.mul_le_mul_right t hgt
      rw [Nat.add_mul, one_mul] at this
      omega
  exact ⟨Fin.ext he, Fin.ext (by rw [he] at her; omega), Fin.ext hs⟩

private noncomputable def embFun {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (τ : Equiv.Perm (Fin q)) (x : Fin N) : Fin N :=
  if h1 : x.1 < q * t then
    let v : Fin q := ⟨x.1 / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let r : Fin t := ⟨x.1 % t, Nat.mod_lt _ (by omega)⟩
    vBase hN (τ v) r
  else if h2 : x.1 < q * t + (q * (q - 1) / 2) * t * 48 then
    let d := x.1 - q * t
    let s : Fin 48 := ⟨d % 48, Nat.mod_lt _ (by omega)⟩
    let er := d / 48
    have her_lt : er < (q * (q - 1) / 2) * t := Nat.div_lt_of_lt_mul (by omega)
    let e : Fin (q * (q - 1) / 2) := ⟨er / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let r : Fin t := ⟨er % t, Nat.mod_lt _ (by omega)⟩
    let u := p1 hq e
    let v := p2 hq e
    let e' : Fin (q * (q - 1) / 2) := ⟨PEqualNP.UniformTemplate.pairIdx (τ u : ℕ) (τ v : ℕ),
      pairIdx_lt (fun h => ne_of_lt (p1_lt_p2 hq e) (congrArg Fin.val (τ.injective h)))⟩
    let s' := if (τ u : ℕ) < (τ v : ℕ) then s else flipSlot s
    vGad hN e' r s'
  else x

private lemma embFun_vBase {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (τ : Equiv.Perm (Fin q)) (v : Fin q) (r : Fin t) :
    embFun ht hq hN τ (vBase hN v r) = vBase hN (τ v) r := by
  have hlt : (vBase hN v r).1 < q * t := by
    dsimp only [vBase]
    have h1 : (v.1 + 1) * t ≤ q * t := Nat.mul_le_mul_right t v.2
    have h2 : v.1 * t + r.1 < (v.1 + 1) * t := by rw [Nat.add_mul, one_mul]; omega
    omega
  simp only [embFun, hlt, ↓reduceDIte]
  congr 1
  · congr 1; ext
    dsimp only [vBase]
    rw [Nat.mul_comm v.1 t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt r.2, Nat.add_zero]
  · ext
    dsimp only [vBase]
    rw [Nat.mul_comm v.1 t, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]

private lemma embFun_vGad {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (τ : Equiv.Perm (Fin q)) (e : Fin (q * (q - 1) / 2)) (r : Fin t) (s : Fin 48) :
    embFun ht hq hN τ (vGad hN e r s) =
      vGad hN ⟨PEqualNP.UniformTemplate.pairIdx (τ (p1 hq e) : ℕ) (τ (p2 hq e) : ℕ),
        pairIdx_lt (fun h => ne_of_lt (p1_lt_p2 hq e) (congrArg Fin.val (τ.injective h)))⟩
        r (if (τ (p1 hq e) : ℕ) < (τ (p2 hq e) : ℕ) then s else flipSlot s) := by
  have hge : ¬ (vGad hN e r s).1 < q * t := by dsimp only [vGad]; omega
  have hlt : (vGad hN e r s).1 < q * t + (q * (q - 1) / 2) * t * 48 := by
    dsimp only [vGad]
    have h1 : (e.1 + 1) * t ≤ (q * (q - 1) / 2) * t := Nat.mul_le_mul_right t e.2
    have h2 : e.1 * t + r.1 < (e.1 + 1) * t := by rw [Nat.add_mul, one_mul]; omega
    have h3 : (e.1 * t + r.1 + 1) * 48 ≤ (q * (q - 1) / 2) * t * 48 :=
      Nat.mul_le_mul_right 48 (by omega)
    have h4 : (e.1 * t + r.1) * 48 + s.1 < (e.1 * t + r.1 + 1) * 48 := by omega
    omega
  simp only [embFun, hge, hlt, ↓reduceDIte]
  have hd : (vGad hN e r s).1 - q * t = (e.1 * t + r.1) * 48 + s.1 := by
    dsimp only [vGad]; omega
  have hs_eq : ((vGad hN e r s).1 - q * t) % 48 = s.1 := by
    rw [hd, Nat.mul_add_mod_of_lt s.2]
  have her_eq : ((vGad hN e r s).1 - q * t) / 48 = e.1 * t + r.1 := by
    rw [hd, Nat.mul_comm (e.1 * t + r.1) 48, Nat.mul_add_div (by omega : 0 < 48),
        Nat.div_eq_of_lt s.2, Nat.add_zero]
  have he_eq : ((vGad hN e r s).1 - q * t) / 48 / t = e.1 := by
    rw [her_eq, Nat.mul_comm e.1 t, Nat.mul_add_div (by omega : 0 < t),
        Nat.div_eq_of_lt r.2, Nat.add_zero]
  have hr_eq : ((vGad hN e r s).1 - q * t) / 48 % t = r.1 := by
    rw [her_eq, Nat.mul_comm e.1 t, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  have hlt_sub : (vGad hN e r s).1 - q * t < 48 * (t * (q * (q - 1) / 2)) := by
    rw [Nat.mul_comm t, Nat.mul_comm 48]; omega
  have he_fin : (⟨((vGad hN e r s).1 - q * t) / 48 / t,
    Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul hlt_sub)⟩ :
    Fin (q * (q - 1) / 2)) = e := Fin.ext he_eq
  have hr_fin : (⟨((vGad hN e r s).1 - q * t) / 48 % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = r :=
    Fin.ext hr_eq
  have hs_fin : (⟨((vGad hN e r s).1 - q * t) % 48, Nat.mod_lt _ (by omega)⟩ : Fin 48) = s :=
    Fin.ext hs_eq
  simp only [he_fin, hr_fin, hs_fin]

private lemma embFun_inv {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (τ : Equiv.Perm (Fin q)) (x : Fin N) :
    embFun ht hq hN τ⁻¹ (embFun ht hq hN τ x) = x := by
  by_cases h1 : x.1 < q * t
  · let v : Fin q := ⟨x.1 / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let r : Fin t := ⟨x.1 % t, Nat.mod_lt _ (by omega)⟩
    have hx : x = vBase hN v r := by
      ext; dsimp only [vBase, v, r]; exact (Nat.div_add_mod' x.1 t).symm
    rw [hx, embFun_vBase, embFun_vBase]
    simp
  · by_cases h2 : x.1 < q * t + (q * (q - 1) / 2) * t * 48
    · set d := x.1 - q * t
      let s : Fin 48 := ⟨d % 48, Nat.mod_lt _ (by omega)⟩
      set er := d / 48
      have her_lt : er < (q * (q - 1) / 2) * t := Nat.div_lt_of_lt_mul (by omega)
      let e : Fin (q * (q - 1) / 2) := ⟨er / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let r : Fin t := ⟨er % t, Nat.mod_lt _ (by omega)⟩
      have hx : x = vGad hN e r s := by
        apply Fin.ext
        dsimp only [vGad, e, r, s]
        have hdm1 : er / t * t + er % t = er := Nat.div_add_mod' er t
        have hdm2 : d / 48 * 48 + d % 48 = d := Nat.div_add_mod' d 48
        rw [hdm1]
        change x.1 = q * t + d / 48 * 48 + d % 48
        omega
      rw [hx, embFun_vGad, embFun_vGad]
      set u := p1 hq e
      set v := p2 hq e
      have huv : (u : ℕ) < (v : ℕ) := p1_lt_p2 hq e
      have hτne : (τ u : ℕ) ≠ (τ v : ℕ) := fun h => ne_of_lt huv (congrArg Fin.val (τ.injective (Fin.ext h)))
      set e' : Fin (q * (q - 1) / 2) := ⟨PEqualNP.UniformTemplate.pairIdx (τ u : ℕ) (τ v : ℕ),
        pairIdx_lt (fun h => ne_of_lt huv (congrArg Fin.val (τ.injective h)))⟩
      by_cases hlt : (τ u : ℕ) < (τ v : ℕ)
      · have hp : p1 hq e' = τ u ∧ p2 hq e' = τ v := p1_p2_of_pairIdx hq hlt
        have h1' : τ⁻¹ (p1 hq e') = u := by rw [hp.1]; simp
        have h2' : τ⁻¹ (p2 hq e') = v := by rw [hp.2]; simp
        have he_back : (⟨PEqualNP.UniformTemplate.pairIdx (τ⁻¹ (p1 hq e') : ℕ) (τ⁻¹ (p2 hq e') : ℕ),
            pairIdx_lt (fun h => ne_of_lt (p1_lt_p2 hq e') (congrArg Fin.val (τ⁻¹.injective h)))⟩ :
            Fin (q * (q - 1) / 2)) = e := by
          apply Fin.ext; dsimp only; rw [h1', h2']; exact pairIdx_p1_p2 hq e
        have hs_back : (if (τ⁻¹ (p1 hq e') : ℕ) < (τ⁻¹ (p2 hq e') : ℕ) then
            (if (τ u : ℕ) < (τ v : ℕ) then s else flipSlot s)
            else flipSlot (if (τ u : ℕ) < (τ v : ℕ) then s else flipSlot s)) = s := by
          simp only [h1', h2', huv, hlt, ↓reduceIte]
        exact congrArg₂ (fun a b => vGad hN a r b) he_back hs_back
      · have hgt : (τ v : ℕ) < (τ u : ℕ) := by omega
        have he'_eq : e' = ⟨PEqualNP.UniformTemplate.pairIdx (τ v : ℕ) (τ u : ℕ),
            pairIdx_lt (fun h => ne_of_lt hgt (congrArg Fin.val h))⟩ := Fin.ext (pairIdx_symm _ _)
        have hp : p1 hq e' = τ v ∧ p2 hq e' = τ u := by
          rw [he'_eq]; exact p1_p2_of_pairIdx hq hgt
        have h1' : τ⁻¹ (p1 hq e') = v := by rw [hp.1]; simp
        have h2' : τ⁻¹ (p2 hq e') = u := by rw [hp.2]; simp
        have he_back : (⟨PEqualNP.UniformTemplate.pairIdx (τ⁻¹ (p1 hq e') : ℕ) (τ⁻¹ (p2 hq e') : ℕ),
            pairIdx_lt (fun h => ne_of_lt (p1_lt_p2 hq e') (congrArg Fin.val (τ⁻¹.injective h)))⟩ :
            Fin (q * (q - 1) / 2)) = e := by
          apply Fin.ext; dsimp only; rw [h1', h2', pairIdx_symm]; exact pairIdx_p1_p2 hq e
        have hnotlt : ¬ (v : ℕ) < (u : ℕ) := by omega
        have hs_back : (if (τ⁻¹ (p1 hq e') : ℕ) < (τ⁻¹ (p2 hq e') : ℕ) then
            (if (τ u : ℕ) < (τ v : ℕ) then s else flipSlot s)
            else flipSlot (if (τ u : ℕ) < (τ v : ℕ) then s else flipSlot s)) = s := by
          simp only [h1', h2', hnotlt, hlt, ↓reduceIte, flipSlot_invol]
        exact congrArg₂ (fun a b => vGad hN a r b) he_back hs_back
    · simp only [embFun, h1, h2, ↓reduceDIte]

private noncomputable def emb {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (τ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin N) :=
  { toFun := embFun ht hq hN τ
    invFun := embFun ht hq hN τ⁻¹
    left_inv := embFun_inv ht hq hN τ
    right_inv := by
      intro x
      have h := embFun_inv ht hq hN τ⁻¹ x
      simpa using h }

private def symPair {α : Type*} (a b x y : α) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private lemma symPair_symm {α : Type*} (a b x y : α) :
    symPair a b x y ↔ symPair a b y x := by
  dsimp only [symPair]; tauto

private lemma symPair_swap_ab {α : Type*} (a b x y : α) :
    symPair a b x y ↔ symPair b a x y := by
  dsimp only [symPair]; tauto

private lemma symPair_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (a b x y : α) :
    symPair (f a) (f b) (f x) (f y) ↔ symPair a b x y := by
  dsimp only [symPair]
  simp [hf.eq_iff]

private lemma symPair_ne {α : Type*} {a b x y : α} (hab : a ≠ b) (h : symPair a b x y) :
    x ≠ y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hab.symm

private lemma symPair_col {α : Type*} {c : α → Fin 3} {a b x y : α}
    (h : c a ≠ c b) (hp : symPair a b x y) : c x ≠ c y := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

private def IsTEdges {α : Type*} (u a b x F B : α) (p q : α) : Prop :=
  symPair a u p q ∨ symPair a B p q ∨
  symPair b u p q ∨ symPair b F p q ∨
  symPair x a p q ∨ symPair x b p q ∨ symPair x B p q

private def NotFEdges {α : Type*} (u a b x T B : α) (p q : α) : Prop :=
  symPair a u p q ∨ symPair a B p q ∨
  symPair b u p q ∨ symPair b T p q ∨
  symPair x a p q ∨ symPair x b p q ∨ symPair x B p q

private def NotEdges {α : Type*} (x nx B : α) (p q : α) : Prop :=
  symPair nx x p q ∨ symPair nx B p q

private def OrEdges {α : Type*} (x y p q out B : α) (u v : α) : Prop :=
  symPair p x u v ∨ symPair q y u v ∨ symPair p q u v ∨
  symPair out p u v ∨ symPair out q u v ∨ symPair out B u v

private def ImpEdges {α : Type*} (a z p q T F : α) (u v : α) : Prop :=
  symPair p a u v ∨ symPair p T u v ∨
  symPair q z u v ∨ symPair q F u v ∨ symPair p q u v

private lemma isT_sound {cu ca cb cx : Fin 3}
    (h1 : ca ≠ cu) (h2 : ca ≠ 2) (h3 : cb ≠ cu) (h4 : cb ≠ 1)
    (h5 : cx ≠ ca) (h6 : cx ≠ cb) (h7 : cx ≠ 2) :
    cx = if cu = 0 then 0 else 1 := by
  fin_cases cu <;> fin_cases ca <;> fin_cases cb <;> fin_cases cx <;> simp_all

private lemma notF_sound {cu ca cb cx : Fin 3}
    (h1 : ca ≠ cu) (h2 : ca ≠ 2) (h3 : cb ≠ cu) (h4 : cb ≠ 0)
    (h5 : cx ≠ ca) (h6 : cx ≠ cb) (h7 : cx ≠ 2) :
    cx = if cu = 1 then 1 else 0 := by
  fin_cases cu <;> fin_cases ca <;> fin_cases cb <;> fin_cases cx <;> simp_all

private lemma not_sound {cx cnx : Fin 3} (hx : cx = 0 ∨ cx = 1)
    (h1 : cnx ≠ cx) (h2 : cnx ≠ 2) :
    cnx = if cx = 0 then 1 else 0 := by
  fin_cases cx <;> fin_cases cnx <;> simp_all

private lemma or_sound {cx cy cp cq cout : Fin 3}
    (h1 : cp ≠ cx) (h2 : cq ≠ cy) (h3 : cp ≠ cq)
    (h4 : cout ≠ cp) (h5 : cout ≠ cq) (h6 : cout ≠ 2) :
    (cout = 0 ∨ cout = 1) ∧ (cx = 1 → cy = 1 → cout = 1) := by
  fin_cases cx <;> fin_cases cy <;> fin_cases cp <;> fin_cases cq <;> fin_cases cout <;> simp_all

private lemma imp_sound {ca cz cp cq : Fin 3}
    (h1 : cp ≠ ca) (h2 : cp ≠ 0) (h3 : cq ≠ cz) (h4 : cq ≠ 1) (h5 : cp ≠ cq)
    (h6 : cz ≠ 2) :
    ca = 1 → cz = 1 := by
  fin_cases ca <;> fin_cases cz <;> fin_cases cp <;> fin_cases cq <;> simp_all

private lemma isT_of_edges {α : Type*} {c : α → Fin 3} {u a b x F B : α}
    (hcF : c F = 1) (hcB : c B = 2)
    (h : ∀ p q, IsTEdges u a b x F B p q → c p ≠ c q) :
    c x = if c u = 0 then 0 else 1 :=
  isT_sound
    (h _ _ (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    (by rw [← hcB]; exact h _ _ (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
    (h _ _ (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))))
    (by rw [← hcF]; exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))))
    (h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))))))
    (h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))))))
    (by rw [← hcB]; exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))

private lemma notF_of_edges {α : Type*} {c : α → Fin 3} {u a b x T B : α}
    (hcT : c T = 0) (hcB : c B = 2)
    (h : ∀ p q, NotFEdges u a b x T B p q → c p ≠ c q) :
    c x = if c u = 1 then 1 else 0 :=
  notF_sound
    (h _ _ (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    (by rw [← hcB]; exact h _ _ (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
    (h _ _ (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))))
    (by rw [← hcT]; exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))))
    (h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))))))
    (h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))))))
    (by rw [← hcB]; exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))

private lemma not_of_edges {α : Type*} {c : α → Fin 3} {x nx B : α}
    (hx : c x = 0 ∨ c x = 1) (hcB : c B = 2)
    (h : ∀ p q, NotEdges x nx B p q → c p ≠ c q) :
    c nx = if c x = 0 then 1 else 0 :=
  not_sound hx
    (h _ _ (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    (by rw [← hcB]; exact h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private lemma or_of_edges {α : Type*} {c : α → Fin 3} {x y p q out B : α}
    (hcB : c B = 2)
    (h : ∀ u v, OrEdges x y p q out B u v → c u ≠ c v) :
    c x = 1 → c y = 1 → c out = 1 :=
  (or_sound
    (h _ _ (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    (h _ _ (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
    (h _ _ (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))))
    (h _ _ (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))))
    (h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))))))
    (by rw [← hcB]; exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))).2

private lemma imp_of_edges {α : Type*} {c : α → Fin 3} {a z p q T F : α}
    (hcT : c T = 0) (hcF : c F = 1) (hzB : c z ≠ 2)
    (h : ∀ u v, ImpEdges a z p q T F u v → c u ≠ c v) :
    c a = 1 → c z = 1 :=
  imp_sound
    (h _ _ (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    (by rw [← hcT]; exact h _ _ (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
    (h _ _ (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))))
    (by rw [← hcF]; exact h _ _ (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))))
    (h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    hzB

private def boolCol (b : Bool) : Fin 3 := if b then 0 else 1

private def orP (bx by_ : Bool) : Fin 3 :=
  if bx then 1 else if by_ then 2 else 0

private def orQ (bx by_ : Bool) : Fin 3 :=
  if bx then 2 else if by_ then 1 else 2

private lemma or_complete (bx by_ : Bool) :
    orP bx by_ ≠ boolCol bx ∧ orQ bx by_ ≠ boolCol by_ ∧ orP bx by_ ≠ orQ bx by_ ∧
    boolCol (bx || by_) ≠ orP bx by_ ∧ boolCol (bx || by_) ≠ orQ bx by_ ∧
    boolCol (bx || by_) ≠ 2 := by
  cases bx <;> cases by_ <;> decide

private def impP (ba : Bool) : Fin 3 := if ba then 1 else 2
private def impQ (ba : Bool) : Fin 3 := if ba then 2 else 0

private lemma imp_complete (ba bz : Bool) (h : bz = true → ba = true) :
    impP ba ≠ boolCol ba ∧ impP ba ≠ 0 ∧ impQ ba ≠ boolCol bz ∧ impQ ba ≠ 1 ∧
    impP ba ≠ impQ ba := by
  cases ba <;> cases bz <;> simp_all [impP, impQ, boolCol]

private lemma isT_edges_ok {α : Type*} {c : α → Fin 3} {u a b x F B p q : α}
    (hcF : c F = 1) (hcB : c B = 2)
    (ha : c a = if c u = 0 then 1 else 0)
    (hb : c b = if c u = 2 then 0 else 2)
    (hx : c x = boolCol (decide (c u = 0)))
    (hed : IsTEdges u a b x F B p q) : c p ≠ c q := by
  have hok : ∀ cu : Fin 3,
      (if cu = 0 then (1 : Fin 3) else 0) ≠ cu ∧
      (if cu = 0 then (1 : Fin 3) else 0) ≠ 2 ∧
      (if cu = 2 then (0 : Fin 3) else 2) ≠ cu ∧
      (if cu = 2 then (0 : Fin 3) else 2) ≠ 1 ∧
      boolCol (decide (cu = 0)) ≠ (if cu = 0 then (1 : Fin 3) else 0) ∧
      boolCol (decide (cu = 0)) ≠ (if cu = 2 then (0 : Fin 3) else 2) ∧
      boolCol (decide (cu = 0)) ≠ 2 := by intro cu; fin_cases cu <;> decide
  have h := hok (c u)
  rcases hed with h1|h1|h1|h1|h1|h1|h1
  · exact symPair_col (by rw [ha]; exact h.1) h1
  · exact symPair_col (by rw [ha, hcB]; exact h.2.1) h1
  · exact symPair_col (by rw [hb]; exact h.2.2.1) h1
  · exact symPair_col (by rw [hb, hcF]; exact h.2.2.2.1) h1
  · exact symPair_col (by rw [hx, ha]; exact h.2.2.2.2.1) h1
  · exact symPair_col (by rw [hx, hb]; exact h.2.2.2.2.2.1) h1
  · exact symPair_col (by rw [hx, hcB]; exact h.2.2.2.2.2.2) h1

private lemma notF_edges_ok {α : Type*} {c : α → Fin 3} {u a b x T B p q : α}
    (hcT : c T = 0) (hcB : c B = 2)
    (ha : c a = if c u = 1 then 0 else 1)
    (hb : c b = if c u = 2 then 1 else 2)
    (hx : c x = boolCol (decide (c u ≠ 1)))
    (hed : NotFEdges u a b x T B p q) : c p ≠ c q := by
  have hok : ∀ cu : Fin 3,
      (if cu = 1 then (0 : Fin 3) else 1) ≠ cu ∧
      (if cu = 1 then (0 : Fin 3) else 1) ≠ 2 ∧
      (if cu = 2 then (1 : Fin 3) else 2) ≠ cu ∧
      (if cu = 2 then (1 : Fin 3) else 2) ≠ 0 ∧
      boolCol (decide (cu ≠ 1)) ≠ (if cu = 1 then (0 : Fin 3) else 1) ∧
      boolCol (decide (cu ≠ 1)) ≠ (if cu = 2 then (1 : Fin 3) else 2) ∧
      boolCol (decide (cu ≠ 1)) ≠ 2 := by intro cu; fin_cases cu <;> decide
  have h := hok (c u)
  rcases hed with h1|h1|h1|h1|h1|h1|h1
  · exact symPair_col (by rw [ha]; exact h.1) h1
  · exact symPair_col (by rw [ha, hcB]; exact h.2.1) h1
  · exact symPair_col (by rw [hb]; exact h.2.2.1) h1
  · exact symPair_col (by rw [hb, hcT]; exact h.2.2.2.1) h1
  · exact symPair_col (by rw [hx, ha]; exact h.2.2.2.2.1) h1
  · exact symPair_col (by rw [hx, hb]; exact h.2.2.2.2.2.1) h1
  · exact symPair_col (by rw [hx, hcB]; exact h.2.2.2.2.2.2) h1

private lemma not_edges_ok {α : Type*} {c : α → Fin 3} {x nx B p q : α} {b : Bool}
    (hcB : c B = 2) (hx : c x = boolCol b) (hnx : c nx = boolCol (!b))
    (hed : NotEdges x nx B p q) : c p ≠ c q := by
  have hok : boolCol (!b) ≠ boolCol b ∧ boolCol (!b) ≠ 2 := by cases b <;> decide
  rcases hed with h1 | h1
  · exact symPair_col (by rw [hnx, hx]; exact hok.1) h1
  · exact symPair_col (by rw [hnx, hcB]; exact hok.2) h1

private lemma or_edges_ok {α : Type*} {c : α → Fin 3} {x y p q out B u v : α} {bx by_ : Bool}
    (hcB : c B = 2) (hx : c x = boolCol bx) (hy : c y = boolCol by_)
    (hp : c p = orP bx by_) (hq_ : c q = orQ bx by_) (hout : c out = boolCol (bx || by_))
    (hed : OrEdges x y p q out B u v) : c u ≠ c v := by
  have h := or_complete bx by_
  rcases hed with h1|h1|h1|h1|h1|h1
  · exact symPair_col (by rw [hp, hx]; exact h.1) h1
  · exact symPair_col (by rw [hq_, hy]; exact h.2.1) h1
  · exact symPair_col (by rw [hp, hq_]; exact h.2.2.1) h1
  · exact symPair_col (by rw [hout, hp]; exact h.2.2.2.1) h1
  · exact symPair_col (by rw [hout, hq_]; exact h.2.2.2.2.1) h1
  · exact symPair_col (by rw [hout, hcB]; exact h.2.2.2.2.2) h1

private lemma imp_edges_ok {α : Type*} {c : α → Fin 3} {a z p q T F u v : α} {ba bz : Bool}
    (hcT : c T = 0) (hcF : c F = 1) (ha : c a = boolCol ba) (hz : c z = boolCol bz)
    (hp : c p = impP ba) (hq_ : c q = impQ ba) (himp : bz = true → ba = true)
    (hed : ImpEdges a z p q T F u v) : c u ≠ c v := by
  have h := imp_complete ba bz himp
  rcases hed with h1|h1|h1|h1|h1
  · exact symPair_col (by rw [hp, ha]; exact h.1) h1
  · exact symPair_col (by rw [hp, hcT]; exact h.2.1) h1
  · exact symPair_col (by rw [hq_, hz]; exact h.2.2.1) h1
  · exact symPair_col (by rw [hq_, hcF]; exact h.2.2.2.1) h1
  · exact symPair_col (by rw [hp, hq_]; exact h.2.2.2.2) h1

private def accVert {t q N : ℕ} (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (e : Fin (q * (q - 1) / 2)) (r : Fin t) : Fin N :=
  if r.1 = 0 then vGad hN e r ⟨40, by omega⟩ else vGad hN e r ⟨43, by omega⟩

private def SideEdges {α : Type*} (u aT bT xT nxT aF bF xF nxF T F B : α) (p q : α) : Prop :=
  IsTEdges u aT bT xT F B p q ∨ NotEdges xT nxT B p q ∨
  NotFEdges u aF bF xF T B p q ∨ NotEdges xF nxF B p q

private def XorEdges {α : Type*} (x0 x1 nx0 nx1 p1 q1 a p2 q2 b z ip1 iq1 ip2 iq2 T F B : α)
    (u v : α) : Prop :=
  OrEdges x0 x1 p1 q1 a B u v ∨ OrEdges nx0 nx1 p2 q2 b B u v ∨
  symPair z B u v ∨ ImpEdges a z ip1 iq1 T F u v ∨ ImpEdges b z ip2 iq2 T F u v

private lemma xorEdges_swap {α : Type*} (x0 x1 nx0 nx1 p1 q1 a p2 q2 b z ip1 iq1 ip2 iq2 T F B u v : α) :
    XorEdges x1 x0 nx1 nx0 q1 p1 a q2 p2 b z ip1 iq1 ip2 iq2 T F B u v ↔
      XorEdges x0 x1 nx0 nx1 p1 q1 a p2 q2 b z ip1 iq1 ip2 iq2 T F B u v := by
  have hor : ∀ (a1 a2 b1 b2 out : α),
      OrEdges a2 a1 b2 b1 out B u v ↔ OrEdges a1 a2 b1 b2 out B u v := by
    intro a1 a2 b1 b2 out
    dsimp only [OrEdges]
    rw [symPair_swap_ab b2 b1 u v]
    tauto
  dsimp only [XorEdges]
  rw [hor x0 x1 p1 q1 a, hor nx0 nx1 p2 q2 b]

private noncomputable def CoordEdges {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (e : Fin (q * (q - 1) / 2)) (r : Fin t) (x y : Fin N) : Prop :=
  let r0 : Fin t := ⟨0, by omega⟩
  let G := vGad hN e
  let T := G r0 ⟨44, by omega⟩
  let F := G r0 ⟨45, by omega⟩
  let B := G r0 ⟨46, by omega⟩
  SideEdges (vBase hN (p1 hq e) r)
    (G r ⟨0, by omega⟩) (G r ⟨1, by omega⟩) (G r ⟨2, by omega⟩) (G r ⟨3, by omega⟩)
    (G r ⟨4, by omega⟩) (G r ⟨5, by omega⟩) (G r ⟨6, by omega⟩) (G r ⟨7, by omega⟩) T F B x y ∨
  SideEdges (vBase hN (p2 hq e) r)
    (G r ⟨8, by omega⟩) (G r ⟨9, by omega⟩) (G r ⟨10, by omega⟩) (G r ⟨11, by omega⟩)
    (G r ⟨12, by omega⟩) (G r ⟨13, by omega⟩) (G r ⟨14, by omega⟩) (G r ⟨15, by omega⟩) T F B x y ∨
  XorEdges (G r ⟨2, by omega⟩) (G r ⟨10, by omega⟩) (G r ⟨3, by omega⟩) (G r ⟨11, by omega⟩)
    (G r ⟨16, by omega⟩) (G r ⟨20, by omega⟩) (G r ⟨24, by omega⟩)
    (G r ⟨17, by omega⟩) (G r ⟨21, by omega⟩) (G r ⟨25, by omega⟩)
    (G r ⟨26, by omega⟩) (G r ⟨27, by omega⟩) (G r ⟨28, by omega⟩)
    (G r ⟨29, by omega⟩) (G r ⟨30, by omega⟩) T F B x y ∨
  XorEdges (G r ⟨6, by omega⟩) (G r ⟨14, by omega⟩) (G r ⟨7, by omega⟩) (G r ⟨15, by omega⟩)
    (G r ⟨18, by omega⟩) (G r ⟨22, by omega⟩) (G r ⟨31, by omega⟩)
    (G r ⟨19, by omega⟩) (G r ⟨23, by omega⟩) (G r ⟨32, by omega⟩)
    (G r ⟨33, by omega⟩) (G r ⟨34, by omega⟩) (G r ⟨35, by omega⟩)
    (G r ⟨36, by omega⟩) (G r ⟨37, by omega⟩) T F B x y ∨
  OrEdges (G r ⟨26, by omega⟩) (G r ⟨33, by omega⟩)
    (G r ⟨38, by omega⟩) (G r ⟨39, by omega⟩) (G r ⟨40, by omega⟩) B x y

private noncomputable def GadEdge {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (e : Fin (q * (q - 1) / 2)) (x y : Fin N) : Prop :=
  let r0 : Fin t := ⟨0, by omega⟩
  let G := vGad hN e
  let T := G r0 ⟨44, by omega⟩
  let F := G r0 ⟨45, by omega⟩
  let B := G r0 ⟨46, by omega⟩
  symPair T F x y ∨ symPair F B x y ∨ symPair B T x y ∨
  (∃ r : Fin t, CoordEdges ht hq hN e r x y) ∨
  (∃ (r : Fin t) (hr : 0 < r.1),
    OrEdges (accVert hN e ⟨r.1 - 1, by omega⟩) (G r ⟨40, by omega⟩)
      (G r ⟨41, by omega⟩) (G r ⟨42, by omega⟩) (G r ⟨43, by omega⟩) B x y) ∨
  symPair (accVert hN e ⟨t - 1, by omega⟩) F x y

private lemma gadEdge_symm {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (e : Fin (q * (q - 1) / 2)) (x y : Fin N) :
    GadEdge ht hq hN e x y ↔ GadEdge ht hq hN e y x := by
  dsimp only [GadEdge, CoordEdges, SideEdges, XorEdges, IsTEdges, NotFEdges, NotEdges, OrEdges, ImpEdges]
  simp only [symPair_symm]

private lemma gadEdge_ne {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (e : Fin (q * (q - 1) / 2)) (x y : Fin N) (h : GadEdge ht hq hN e x y) : x ≠ y := by
  have hg : ∀ {r1 r2 : Fin t} {s1 s2 : Fin 48}, s1.1 ≠ s2.1 →
      symPair (vGad hN e r1 s1) (vGad hN e r2 s2) x y → x ≠ y :=
    fun hs hp => symPair_ne (fun heq => hs (congrArg Fin.val (vGad_inj hN heq).2.2)) hp
  have hb : ∀ {v : Fin q} {r1 r2 : Fin t} {s : Fin 48},
      symPair (vGad hN e r1 s) (vBase hN v r2) x y → x ≠ y :=
    fun hp => symPair_ne (vBase_ne_vGad hN _ _ _ _ _).symm hp
  have hacc_ne : ∀ {r1 r2 : Fin t} {s : Fin 48},
      s.1 ≠ 40 → s.1 ≠ 43 →
      symPair (vGad hN e r1 s) (accVert hN e r2) x y → x ≠ y := by
    intro r1 r2 s h40 h43 hp
    dsimp only [accVert] at hp
    split_ifs at hp
    · exact hg h40 hp
    · exact hg h43 hp
  dsimp only [GadEdge] at h
  rcases h with h|h|h | ⟨r, hr⟩ | ⟨r, _, hr⟩ | h
  · exact hg (by simp) h
  · exact hg (by simp) h
  · exact hg (by simp) h
  · dsimp only [CoordEdges, SideEdges, XorEdges, IsTEdges, NotFEdges, NotEdges, OrEdges, ImpEdges] at hr
    rcases hr with
      ((h|h|h|h|h|h|h) | (h|h) | (h|h|h|h|h|h|h) | (h|h)) |
      ((h|h|h|h|h|h|h) | (h|h) | (h|h|h|h|h|h|h) | (h|h)) |
      ((h|h|h|h|h|h) | (h|h|h|h|h|h) | h | (h|h|h|h|h) | (h|h|h|h|h)) |
      ((h|h|h|h|h|h) | (h|h|h|h|h|h) | h | (h|h|h|h|h) | (h|h|h|h|h)) |
      (h|h|h|h|h|h) <;> first | exact hb h | exact hg (by simp) h
  · dsimp only [OrEdges] at hr
    rcases hr with h|h|h|h|h|h
    · exact hacc_ne (by simp) (by simp) h
    · exact hg (by simp) h
    · exact hg (by simp) h
    · exact hg (by simp) h
    · exact hg (by simp) h
    · exact hg (by simp) h
  · rw [symPair_swap_ab] at h
    exact hacc_ne (by simp) (by simp) h

private lemma gadEdge_has_vGad {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (e : Fin (q * (q - 1) / 2)) (x y : Fin N) (h : GadEdge ht hq hN e x y) :
    (∃ r s, x = vGad hN e r s) ∨ (∃ r s, y = vGad hN e r s) := by
  have hsp : ∀ {a b : Fin N}, (∃ r s, a = vGad hN e r s) → symPair a b x y →
      (∃ r s, x = vGad hN e r s) ∨ (∃ r s, y = vGad hN e r s) := by
    intro a b ha hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ha
    · exact Or.inr ha
  dsimp only [GadEdge] at h
  rcases h with h | h | h | ⟨r, hr⟩ | ⟨r, _, hr⟩ | h
  · exact hsp ⟨_, _, rfl⟩ h
  · exact hsp ⟨_, _, rfl⟩ h
  · exact hsp ⟨_, _, rfl⟩ h
  · dsimp only [CoordEdges, SideEdges, XorEdges, IsTEdges, NotFEdges, NotEdges, OrEdges, ImpEdges] at hr
    rcases hr with
      ((h|h|h|h|h|h|h) | (h|h) | (h|h|h|h|h|h|h) | (h|h)) |
      ((h|h|h|h|h|h|h) | (h|h) | (h|h|h|h|h|h|h) | (h|h)) |
      ((h|h|h|h|h|h) | (h|h|h|h|h|h) | h | (h|h|h|h|h) | (h|h|h|h|h)) |
      ((h|h|h|h|h|h) | (h|h|h|h|h|h) | h | (h|h|h|h|h) | (h|h|h|h|h)) |
      (h|h|h|h|h|h) <;> exact hsp ⟨_, _, rfl⟩ h
  · dsimp only [OrEdges] at hr
    rcases hr with h|h|h|h|h|h <;> exact hsp ⟨_, _, rfl⟩ h
  · exact hsp (by dsimp only [accVert]; split_ifs <;> exact ⟨_, _, rfl⟩) h

private lemma gadEdge_endpoints_in {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (e : Fin (q * (q - 1) / 2)) (x y : Fin N) (h : GadEdge ht hq hN e x y) :
    ((∃ v r, x = vBase hN v r) ∨ (∃ r s, x = vGad hN e r s)) ∧
    ((∃ v r, y = vBase hN v r) ∨ (∃ r s, y = vGad hN e r s)) := by
  have hsp : ∀ {a b : Fin N},
      ((∃ v r, a = vBase hN v r) ∨ (∃ r s, a = vGad hN e r s)) →
      ((∃ v r, b = vBase hN v r) ∨ (∃ r s, b = vGad hN e r s)) →
      symPair a b x y →
      ((∃ v r, x = vBase hN v r) ∨ (∃ r s, x = vGad hN e r s)) ∧
      ((∃ v r, y = vBase hN v r) ∨ (∃ r s, y = vGad hN e r s)) := by
    intro a b ha hb hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb⟩
    · exact ⟨hb, ha⟩
  have hacc : ∀ r : Fin t, (∃ v r', accVert hN e r = vBase hN v r') ∨
      (∃ r' s, accVert hN e r = vGad hN e r' s) := by
    intro r; right; dsimp only [accVert]; split_ifs <;> exact ⟨_, _, rfl⟩
  dsimp only [GadEdge] at h
  rcases h with h | h | h | ⟨r, hr⟩ | ⟨r, _, hr⟩ | h
  · exact hsp (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩) h
  · exact hsp (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩) h
  · exact hsp (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩) h
  · dsimp only [CoordEdges, SideEdges, XorEdges, IsTEdges, NotFEdges, NotEdges, OrEdges, ImpEdges] at hr
    rcases hr with
      ((h|h|h|h|h|h|h) | (h|h) | (h|h|h|h|h|h|h) | (h|h)) |
      ((h|h|h|h|h|h|h) | (h|h) | (h|h|h|h|h|h|h) | (h|h)) |
      ((h|h|h|h|h|h) | (h|h|h|h|h|h) | h | (h|h|h|h|h) | (h|h|h|h|h)) |
      ((h|h|h|h|h|h) | (h|h|h|h|h|h) | h | (h|h|h|h|h) | (h|h|h|h|h)) |
      (h|h|h|h|h|h) <;>
      first
      | exact hsp (Or.inr ⟨_, _, rfl⟩) (Or.inl ⟨_, _, rfl⟩) h
      | exact hsp (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩) h
  · dsimp only [OrEdges] at hr
    rcases hr with h|h|h|h|h|h <;>
      first
      | exact hsp (Or.inr ⟨_, _, rfl⟩) (hacc _) h
      | exact hsp (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩) h
  · exact hsp (hacc _) (Or.inr ⟨_, _, rfl⟩) h

private lemma gadEdge_unique_e {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    {e1 e2 : Fin (q * (q - 1) / 2)} {x y : Fin N}
    (h1 : GadEdge ht hq hN e1 x y) (h2 : GadEdge ht hq hN e2 x y) : e1 = e2 := by
  have he2 := gadEdge_endpoints_in ht hq hN e2 x y h2
  rcases gadEdge_has_vGad ht hq hN e1 x y h1 with ⟨r1, s1, hx1⟩ | ⟨r1, s1, hy1⟩
  · rcases he2.1 with ⟨v, r, hx2⟩ | ⟨r2, s2, hx2⟩
    · exfalso; exact vBase_ne_vGad hN v r e1 r1 s1 (hx2.symm.trans hx1)
    · exact (vGad_inj hN (hx1.symm.trans hx2)).1
  · rcases he2.2 with ⟨v, r, hy2⟩ | ⟨r2, s2, hy2⟩
    · exfalso; exact vBase_ne_vGad hN v r e1 r1 s1 (hy2.symm.trans hy1)
    · exact (vGad_inj hN (hy1.symm.trans hy2)).1

private lemma gadEdge_emb {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (τ : Equiv.Perm (Fin q)) (e : Fin (q * (q - 1) / 2)) (x y : Fin N) :
    let e' : Fin (q * (q - 1) / 2) := ⟨PEqualNP.UniformTemplate.pairIdx (τ (p1 hq e) : ℕ) (τ (p2 hq e) : ℕ),
      pairIdx_lt (fun h => ne_of_lt (p1_lt_p2 hq e) (congrArg Fin.val (τ.injective h)))⟩
    GadEdge ht hq hN e' (emb ht hq hN τ x) (emb ht hq hN τ y) ↔ GadEdge ht hq hN e x y := by
  intro e'
  set f := emb ht hq hN τ
  have hf_inj : Function.Injective f := f.injective
  have hf_base : ∀ v r, f (vBase hN v r) = vBase hN (τ v) r :=
    fun v r => embFun_vBase ht hq hN τ v r
  have huv : (p1 hq e : ℕ) < (p2 hq e : ℕ) := p1_lt_p2 hq e
  have hτne : (τ (p1 hq e) : ℕ) ≠ (τ (p2 hq e) : ℕ) :=
    fun h => ne_of_lt huv (congrArg Fin.val (τ.injective (Fin.ext h)))
  by_cases hlt : (τ (p1 hq e) : ℕ) < (τ (p2 hq e) : ℕ)
  · have hp : p1 hq e' = τ (p1 hq e) ∧ p2 hq e' = τ (p2 hq e) := p1_p2_of_pairIdx hq hlt
    have hf_gad : ∀ r s, f (vGad hN e r s) = vGad hN e' r s := by
      intro r s
      change embFun ht hq hN τ (vGad hN e r s) = vGad hN e' r s
      rw [embFun_vGad]
      simp only [hlt, ↓reduceIte, e']
    have hf_acc : ∀ r, f (accVert hN e r) = accVert hN e' r := by
      intro r; dsimp only [accVert]; split_ifs <;> exact hf_gad _ _
    dsimp only [GadEdge, CoordEdges, SideEdges, XorEdges, IsTEdges, NotFEdges, NotEdges, OrEdges, ImpEdges]
    rw [hp.1, hp.2]
    simp only [← hf_base, ← hf_gad, ← hf_acc, symPair_map_iff hf_inj]
  · have hgt : (τ (p2 hq e) : ℕ) < (τ (p1 hq e) : ℕ) := by omega
    have he'_eq : e' = ⟨PEqualNP.UniformTemplate.pairIdx (τ (p2 hq e) : ℕ) (τ (p1 hq e) : ℕ),
        pairIdx_lt (fun h => ne_of_lt hgt (congrArg Fin.val h))⟩ := Fin.ext (pairIdx_symm _ _)
    have hp1 : p1 hq e' = τ (p2 hq e) := by rw [he'_eq]; exact (p1_p2_of_pairIdx hq hgt).1
    have hp2 : p2 hq e' = τ (p1 hq e) := by rw [he'_eq]; exact (p1_p2_of_pairIdx hq hgt).2
    have hf_gad : ∀ r s, vGad hN e' r s = f (vGad hN e r (flipSlot s)) := by
      intro r s
      have h : f (vGad hN e r (flipSlot s)) = vGad hN e' r (flipSlot (flipSlot s)) := by
        change embFun ht hq hN τ (vGad hN e r (flipSlot s)) = _
        rw [embFun_vGad]
        simp only [hlt, ↓reduceIte, e']
      rw [h, flipSlot_invol]
    have hacc_eq : ∀ r, accVert hN e' r = f (accVert hN e r) := by
      intro r; dsimp only [accVert]; split_ifs
      · rw [hf_gad]; rfl
      · rw [hf_gad]; rfl
    have hcoord : ∀ r, CoordEdges ht hq hN e' r (f x) (f y) ↔ CoordEdges ht hq hN e r x y := by
      intro r
      dsimp only [CoordEdges]
      rw [hp1, hp2]
      have hs0 : SideEdges (vBase hN (τ (p2 hq e)) r)
          (vGad hN e' r ⟨0, by omega⟩) (vGad hN e' r ⟨1, by omega⟩) (vGad hN e' r ⟨2, by omega⟩) (vGad hN e' r ⟨3, by omega⟩)
          (vGad hN e' r ⟨4, by omega⟩) (vGad hN e' r ⟨5, by omega⟩) (vGad hN e' r ⟨6, by omega⟩) (vGad hN e' r ⟨7, by omega⟩)
          (vGad hN e' ⟨0, by omega⟩ ⟨44, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨45, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨46, by omega⟩)
          (f x) (f y) ↔
          SideEdges (vBase hN (p2 hq e) r)
          (vGad hN e r ⟨8, by omega⟩) (vGad hN e r ⟨9, by omega⟩) (vGad hN e r ⟨10, by omega⟩) (vGad hN e r ⟨11, by omega⟩)
          (vGad hN e r ⟨12, by omega⟩) (vGad hN e r ⟨13, by omega⟩) (vGad hN e r ⟨14, by omega⟩) (vGad hN e r ⟨15, by omega⟩)
          (vGad hN e ⟨0, by omega⟩ ⟨44, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨45, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨46, by omega⟩)
          x y := by
        dsimp only [SideEdges, IsTEdges, NotFEdges, NotEdges]
        simp only [← hf_base, hf_gad, flipSlot, symPair_map_iff hf_inj]; rfl
      have hs1 : SideEdges (vBase hN (τ (p1 hq e)) r)
          (vGad hN e' r ⟨8, by omega⟩) (vGad hN e' r ⟨9, by omega⟩) (vGad hN e' r ⟨10, by omega⟩) (vGad hN e' r ⟨11, by omega⟩)
          (vGad hN e' r ⟨12, by omega⟩) (vGad hN e' r ⟨13, by omega⟩) (vGad hN e' r ⟨14, by omega⟩) (vGad hN e' r ⟨15, by omega⟩)
          (vGad hN e' ⟨0, by omega⟩ ⟨44, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨45, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨46, by omega⟩)
          (f x) (f y) ↔
          SideEdges (vBase hN (p1 hq e) r)
          (vGad hN e r ⟨0, by omega⟩) (vGad hN e r ⟨1, by omega⟩) (vGad hN e r ⟨2, by omega⟩) (vGad hN e r ⟨3, by omega⟩)
          (vGad hN e r ⟨4, by omega⟩) (vGad hN e r ⟨5, by omega⟩) (vGad hN e r ⟨6, by omega⟩) (vGad hN e r ⟨7, by omega⟩)
          (vGad hN e ⟨0, by omega⟩ ⟨44, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨45, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨46, by omega⟩)
          x y := by
        dsimp only [SideEdges, IsTEdges, NotFEdges, NotEdges]
        simp only [← hf_base, hf_gad, flipSlot, symPair_map_iff hf_inj]; rfl
      have hxT : XorEdges (vGad hN e' r ⟨2, by omega⟩) (vGad hN e' r ⟨10, by omega⟩) (vGad hN e' r ⟨3, by omega⟩) (vGad hN e' r ⟨11, by omega⟩)
          (vGad hN e' r ⟨16, by omega⟩) (vGad hN e' r ⟨20, by omega⟩) (vGad hN e' r ⟨24, by omega⟩)
          (vGad hN e' r ⟨17, by omega⟩) (vGad hN e' r ⟨21, by omega⟩) (vGad hN e' r ⟨25, by omega⟩)
          (vGad hN e' r ⟨26, by omega⟩) (vGad hN e' r ⟨27, by omega⟩) (vGad hN e' r ⟨28, by omega⟩)
          (vGad hN e' r ⟨29, by omega⟩) (vGad hN e' r ⟨30, by omega⟩)
          (vGad hN e' ⟨0, by omega⟩ ⟨44, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨45, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨46, by omega⟩)
          (f x) (f y) ↔
          XorEdges (vGad hN e r ⟨2, by omega⟩) (vGad hN e r ⟨10, by omega⟩) (vGad hN e r ⟨3, by omega⟩) (vGad hN e r ⟨11, by omega⟩)
          (vGad hN e r ⟨16, by omega⟩) (vGad hN e r ⟨20, by omega⟩) (vGad hN e r ⟨24, by omega⟩)
          (vGad hN e r ⟨17, by omega⟩) (vGad hN e r ⟨21, by omega⟩) (vGad hN e r ⟨25, by omega⟩)
          (vGad hN e r ⟨26, by omega⟩) (vGad hN e r ⟨27, by omega⟩) (vGad hN e r ⟨28, by omega⟩)
          (vGad hN e r ⟨29, by omega⟩) (vGad hN e r ⟨30, by omega⟩)
          (vGad hN e ⟨0, by omega⟩ ⟨44, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨45, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨46, by omega⟩)
          x y := by
        rw [← xorEdges_swap]
        dsimp only [XorEdges, OrEdges, ImpEdges]
        simp only [hf_gad, flipSlot, symPair_map_iff hf_inj]; rfl
      have hxF : XorEdges (vGad hN e' r ⟨6, by omega⟩) (vGad hN e' r ⟨14, by omega⟩) (vGad hN e' r ⟨7, by omega⟩) (vGad hN e' r ⟨15, by omega⟩)
          (vGad hN e' r ⟨18, by omega⟩) (vGad hN e' r ⟨22, by omega⟩) (vGad hN e' r ⟨31, by omega⟩)
          (vGad hN e' r ⟨19, by omega⟩) (vGad hN e' r ⟨23, by omega⟩) (vGad hN e' r ⟨32, by omega⟩)
          (vGad hN e' r ⟨33, by omega⟩) (vGad hN e' r ⟨34, by omega⟩) (vGad hN e' r ⟨35, by omega⟩)
          (vGad hN e' r ⟨36, by omega⟩) (vGad hN e' r ⟨37, by omega⟩)
          (vGad hN e' ⟨0, by omega⟩ ⟨44, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨45, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨46, by omega⟩)
          (f x) (f y) ↔
          XorEdges (vGad hN e r ⟨6, by omega⟩) (vGad hN e r ⟨14, by omega⟩) (vGad hN e r ⟨7, by omega⟩) (vGad hN e r ⟨15, by omega⟩)
          (vGad hN e r ⟨18, by omega⟩) (vGad hN e r ⟨22, by omega⟩) (vGad hN e r ⟨31, by omega⟩)
          (vGad hN e r ⟨19, by omega⟩) (vGad hN e r ⟨23, by omega⟩) (vGad hN e r ⟨32, by omega⟩)
          (vGad hN e r ⟨33, by omega⟩) (vGad hN e r ⟨34, by omega⟩) (vGad hN e r ⟨35, by omega⟩)
          (vGad hN e r ⟨36, by omega⟩) (vGad hN e r ⟨37, by omega⟩)
          (vGad hN e ⟨0, by omega⟩ ⟨44, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨45, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨46, by omega⟩)
          x y := by
        rw [← xorEdges_swap]
        dsimp only [XorEdges, OrEdges, ImpEdges]
        simp only [hf_gad, flipSlot, symPair_map_iff hf_inj]; rfl
      have hcomb : OrEdges (vGad hN e' r ⟨26, by omega⟩) (vGad hN e' r ⟨33, by omega⟩)
          (vGad hN e' r ⟨38, by omega⟩) (vGad hN e' r ⟨39, by omega⟩) (vGad hN e' r ⟨40, by omega⟩)
          (vGad hN e' ⟨0, by omega⟩ ⟨46, by omega⟩) (f x) (f y) ↔
          OrEdges (vGad hN e r ⟨26, by omega⟩) (vGad hN e r ⟨33, by omega⟩)
          (vGad hN e r ⟨38, by omega⟩) (vGad hN e r ⟨39, by omega⟩) (vGad hN e r ⟨40, by omega⟩)
          (vGad hN e ⟨0, by omega⟩ ⟨46, by omega⟩) x y := by
        dsimp only [OrEdges]
        simp only [hf_gad, flipSlot, symPair_map_iff hf_inj]; rfl
      rw [hs0, hs1, hxT, hxF, hcomb]
      exact ⟨fun h => by
        rcases h with h | h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))),
        fun h => by
        rcases h with h | h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
    dsimp only [GadEdge]
    have htri :
        (symPair (vGad hN e' ⟨0, by omega⟩ ⟨44, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨45, by omega⟩) (f x) (f y) ↔
          symPair (vGad hN e ⟨0, by omega⟩ ⟨44, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨45, by omega⟩) x y) ∧
        (symPair (vGad hN e' ⟨0, by omega⟩ ⟨45, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨46, by omega⟩) (f x) (f y) ↔
          symPair (vGad hN e ⟨0, by omega⟩ ⟨45, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨46, by omega⟩) x y) ∧
        (symPair (vGad hN e' ⟨0, by omega⟩ ⟨46, by omega⟩) (vGad hN e' ⟨0, by omega⟩ ⟨44, by omega⟩) (f x) (f y) ↔
          symPair (vGad hN e ⟨0, by omega⟩ ⟨46, by omega⟩) (vGad hN e ⟨0, by omega⟩ ⟨44, by omega⟩) x y) := by
      simp only [hf_gad, flipSlot, symPair_map_iff hf_inj]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    have hchain : ∀ (r : Fin t) (hr : 0 < r.1),
        OrEdges (accVert hN e' ⟨r.1 - 1, by omega⟩) (vGad hN e' r ⟨40, by omega⟩)
          (vGad hN e' r ⟨41, by omega⟩) (vGad hN e' r ⟨42, by omega⟩) (vGad hN e' r ⟨43, by omega⟩)
          (vGad hN e' ⟨0, by omega⟩ ⟨46, by omega⟩) (f x) (f y) ↔
        OrEdges (accVert hN e ⟨r.1 - 1, by omega⟩) (vGad hN e r ⟨40, by omega⟩)
          (vGad hN e r ⟨41, by omega⟩) (vGad hN e r ⟨42, by omega⟩) (vGad hN e r ⟨43, by omega⟩)
          (vGad hN e ⟨0, by omega⟩ ⟨46, by omega⟩) x y := by
      intro r _
      dsimp only [OrEdges]
      simp only [hacc_eq, hf_gad, flipSlot, symPair_map_iff hf_inj]; rfl
    have hlast : symPair (accVert hN e' ⟨t - 1, by omega⟩)
        (vGad hN e' ⟨0, by omega⟩ ⟨45, by omega⟩) (f x) (f y) ↔
        symPair (accVert hN e ⟨t - 1, by omega⟩)
        (vGad hN e ⟨0, by omega⟩ ⟨45, by omega⟩) x y := by
      simp only [hacc_eq, hf_gad, flipSlot, symPair_map_iff hf_inj]; rfl
    rw [htri.1, htri.2.1, htri.2.2, hlast]
    refine or_congr_right (or_congr_right (or_congr_right (or_congr ?_ (or_congr ?_ Iff.rfl))))
    · exact exists_congr hcoord
    · exact exists_congr fun r => exists_congr fun hr => hchain r hr

private noncomputable def GadGraph {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (A : Finset (Fin q)) (x y : Fin N) : Prop :=
  ∃ e : Fin (q * (q - 1) / 2), p1 hq e ∈ A ∧ p2 hq e ∈ A ∧ GadEdge ht hq hN e x y

private noncomputable def phi {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q) (hN2 : 2 ≤ N)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (A : Finset (Fin q)) : Fin (N * (N - 1) / 2) → Bool :=
  fun b => @decide (GadGraph ht hq hN A (p1 hN2 b) (p2 hN2 b)) (Classical.propDecidable _)

private lemma phi_edge_iff {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q) (hN2 : 2 ≤ N)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (A : Finset (Fin q)) (x y : Fin N) (hxy : x ≠ y) :
    (List.ofFn (phi ht hq hN2 hN A)).getD (PEqualNP.UniformTemplate.pairIdx (x : ℕ) (y : ℕ)) false = true ↔
      GadGraph ht hq hN A x y := by
  have hlt := pairIdx_lt hxy
  rw [getD_ofFn_lt _ _ hlt]
  dsimp only [phi]
  simp only [decide_eq_true_eq]
  set b : Fin (N * (N - 1) / 2) := ⟨PEqualNP.UniformTemplate.pairIdx (x : ℕ) (y : ℕ), hlt⟩
  have heq : PEqualNP.UniformTemplate.pairIdx (p1 hN2 b : ℕ) (p2 hN2 b : ℕ) =
      PEqualNP.UniformTemplate.pairIdx (x : ℕ) (y : ℕ) := pairIdx_p1_p2 hN2 b
  rcases (pairIdx_eq_iff (ne_of_lt (p1_lt_p2 hN2 b)) (fun h => hxy (Fin.ext h))).mp heq with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show p1 hN2 b = x from Fin.ext h1, show p2 hN2 b = y from Fin.ext h2]
  · rw [show p1 hN2 b = y from Fin.ext h1, show p2 hN2 b = x from Fin.ext h2]
    dsimp only [GadGraph]
    exact exists_congr fun e => and_congr_right fun _ => and_congr_right fun _ =>
      gadEdge_symm ht hq hN e y x

private lemma phi_equiv {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q) (hN2 : 2 ≤ N)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N)
    (τ : Equiv.Perm (Fin q)) (A : Finset (Fin q)) :
    phi ht hq hN2 hN (A.map τ.toEmbedding) = act hN2 (emb ht hq hN τ) (phi ht hq hN2 hN A) := by
  funext b
  have hlt : PEqualNP.UniformTemplate.pairIdx (p1 hN2 b : ℕ) (p2 hN2 b : ℕ) < N * (N - 1) / 2 := by
    rw [pairIdx_p1_p2 hN2 b]; exact b.2
  have hne : p1 hN2 b ≠ p2 hN2 b := fun h => ne_of_lt (p1_lt_p2 hN2 b) (congrArg Fin.val h)
  have h1 : phi ht hq hN2 hN (A.map τ.toEmbedding) b =
      (List.ofFn (phi ht hq hN2 hN (A.map τ.toEmbedding))).getD
        (PEqualNP.UniformTemplate.pairIdx (p1 hN2 b : ℕ) (p2 hN2 b : ℕ)) false := by
    rw [getD_ofFn_lt _ _ hlt]; congr 1; ext; exact (pairIdx_p1_p2 hN2 b).symm
  have h2 : act hN2 (emb ht hq hN τ) (phi ht hq hN2 hN A) b =
      (List.ofFn (act hN2 (emb ht hq hN τ) (phi ht hq hN2 hN A))).getD
        (PEqualNP.UniformTemplate.pairIdx (p1 hN2 b : ℕ) (p2 hN2 b : ℕ)) false := by
    rw [getD_ofFn_lt _ _ hlt]; congr 1; ext; exact (pairIdx_p1_p2 hN2 b).symm
  rw [h1, h2]
  set x := (emb ht hq hN τ)⁻¹ (p1 hN2 b)
  set y := (emb ht hq hN τ)⁻¹ (p2 hN2 b)
  have hxy : x ≠ y := fun h => hne ((emb ht hq hN τ)⁻¹.injective h)
  have hpx : emb ht hq hN τ x = p1 hN2 b := by simp [x]
  have hpy : emb ht hq hN τ y = p2 hN2 b := by simp [y]
  rw [← hpx, ← hpy, edge_act hN2 (emb ht hq hN τ) _ x y hxy]
  rw [Bool.eq_iff_iff, phi_edge_iff ht hq hN2 hN _ _ _ (fun h => hxy ((emb ht hq hN τ).injective h)),
      phi_edge_iff ht hq hN2 hN _ _ _ hxy]
  dsimp only [GadGraph]
  constructor
  · rintro ⟨e', he1, he2, hed⟩
    let u := τ⁻¹ (p1 hq e')
    let v := τ⁻¹ (p2 hq e')
    have huv : u ≠ v := fun h => ne_of_lt (p1_lt_p2 hq e') (congrArg Fin.val (τ⁻¹.injective h))
    let e : Fin (q * (q - 1) / 2) := ⟨PEqualNP.UniformTemplate.pairIdx (u : ℕ) (v : ℕ), pairIdx_lt huv⟩
    have he'_eq : e' = ⟨PEqualNP.UniformTemplate.pairIdx (τ (p1 hq e) : ℕ) (τ (p2 hq e) : ℕ),
        pairIdx_lt (fun h => ne_of_lt (p1_lt_p2 hq e) (congrArg Fin.val (τ.injective h)))⟩ := by
      ext
      have hpe := pairIdx_p1_p2 hq e
      rcases (pairIdx_eq_iff (ne_of_lt (p1_lt_p2 hq e)) (fun h => huv (Fin.ext h))).mp hpe with
        ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hp1 : p1 hq e = u := Fin.ext ha
        have hp2 : p2 hq e = v := Fin.ext hb
        simp [hp1, hp2, u, v, pairIdx_p1_p2]
      · have hp1 : p1 hq e = v := Fin.ext ha
        have hp2 : p2 hq e = u := Fin.ext hb
        simp [hp1, hp2, u, v, pairIdx_symm, pairIdx_p1_p2]
    have hmem : p1 hq e ∈ A ∧ p2 hq e ∈ A := by
      have huA : u ∈ A := by
        rcases Finset.mem_map.mp he1 with ⟨w, hw, hweq⟩
        have : w = u := by dsimp only [u]; rw [← hweq]; simp
        rwa [← this]
      have hvA : v ∈ A := by
        rcases Finset.mem_map.mp he2 with ⟨w, hw, hweq⟩
        have : w = v := by dsimp only [v]; rw [← hweq]; simp
        rwa [← this]
      have hpe := pairIdx_p1_p2 hq e
      rcases (pairIdx_eq_iff (ne_of_lt (p1_lt_p2 hq e)) (fun h => huv (Fin.ext h))).mp hpe with
        ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨by rw [Fin.ext ha]; exact huA, by rw [Fin.ext hb]; exact hvA⟩
      · exact ⟨by rw [Fin.ext ha]; exact hvA, by rw [Fin.ext hb]; exact huA⟩
    refine ⟨e, hmem.1, hmem.2, ?_⟩
    rw [he'_eq] at hed
    exact (gadEdge_emb ht hq hN τ e x y).mp hed
  · rintro ⟨e, he1, he2, hed⟩
    let e' : Fin (q * (q - 1) / 2) := ⟨PEqualNP.UniformTemplate.pairIdx (τ (p1 hq e) : ℕ) (τ (p2 hq e) : ℕ),
      pairIdx_lt (fun h => ne_of_lt (p1_lt_p2 hq e) (congrArg Fin.val (τ.injective h)))⟩
    have hmem : p1 hq e' ∈ A.map τ.toEmbedding ∧ p2 hq e' ∈ A.map τ.toEmbedding := by
      have h1 : τ (p1 hq e) ∈ A.map τ.toEmbedding := Finset.mem_map.mpr ⟨p1 hq e, he1, rfl⟩
      have h2 : τ (p2 hq e) ∈ A.map τ.toEmbedding := Finset.mem_map.mpr ⟨p2 hq e, he2, rfl⟩
      have hpe := pairIdx_p1_p2 hq e'
      have hne' : (τ (p1 hq e) : ℕ) ≠ (τ (p2 hq e) : ℕ) :=
        fun h => ne_of_lt (p1_lt_p2 hq e) (congrArg Fin.val (τ.injective (Fin.ext h)))
      rcases (pairIdx_eq_iff (ne_of_lt (p1_lt_p2 hq e')) hne').mp hpe with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨by rw [Fin.ext ha]; exact h1, by rw [Fin.ext hb]; exact h2⟩
      · exact ⟨by rw [Fin.ext ha]; exact h2, by rw [Fin.ext hb]; exact h1⟩
    exact ⟨e', hmem.1, hmem.2, (gadEdge_emb ht hq hN τ e x y).mpr hed⟩

private lemma phi_input_support {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q) (hN2 : 2 ≤ N)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N) (b : Fin (N * (N - 1) / 2)) :
    ∃ R : Finset (Fin q), R.card ≤ 2 ∧
      ∀ A₁ A₂ : Finset (Fin q), A₁ ∩ R = A₂ ∩ R →
        phi ht hq hN2 hN A₁ b = phi ht hq hN2 hN A₂ b := by
  set x := p1 hN2 b
  set y := p2 hN2 b
  by_cases hex : ∃ e : Fin (q * (q - 1) / 2), GadEdge ht hq hN e x y
  · rcases hex with ⟨e, he⟩
    refine ⟨{p1 hq e, p2 hq e}, Finset.card_le_two, ?_⟩
    intro A₁ A₂ hAR
    dsimp only [phi]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    have hmem_iff : ∀ v ∈ ({p1 hq e, p2 hq e} : Finset (Fin q)), v ∈ A₁ ↔ v ∈ A₂ := by
      intro v hv
      have h1 : v ∈ A₁ ∩ {p1 hq e, p2 hq e} ↔ v ∈ A₂ ∩ {p1 hq e, p2 hq e} := by rw [hAR]
      simpa [hv] using h1
    constructor
    · rintro ⟨e', h1, h2, h3⟩
      have heq := gadEdge_unique_e ht hq hN h3 he
      subst heq
      exact ⟨e', (hmem_iff _ (by simp)).mp h1, (hmem_iff _ (by simp)).mp h2, h3⟩
    · rintro ⟨e', h1, h2, h3⟩
      have heq := gadEdge_unique_e ht hq hN h3 he
      subst heq
      exact ⟨e', (hmem_iff _ (by simp)).mpr h1, (hmem_iff _ (by simp)).mpr h2, h3⟩
  · refine ⟨∅, by simp, ?_⟩
    intro A₁ A₂ _
    dsimp only [phi]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨e, _, _, hed⟩; exact False.elim (hex ⟨e, hed⟩)
    · rintro ⟨e, _, _, hed⟩; exact False.elim (hex ⟨e, hed⟩)

private lemma perm_fin3_of_distinct {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ ρ : Equiv.Perm (Fin 3), ρ a = 0 ∧ ρ b = 1 ∧ ρ c = 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · exact ⟨Equiv.refl _, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 1, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 2, rfl, rfl, rfl⟩

private lemma phi_sound {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q) (hN2 : 2 ≤ N)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N) (A : Finset (Fin q))
    (hcol : ∃ col : Fin N → Fin 3, ∀ i j : Fin N, i < j →
      (List.ofFn (phi ht hq hN2 hN A)).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false = true →
      col i ≠ col j) :
    A.card ≤ 3 ^ t := by
  rcases hcol with ⟨col, hproper⟩
  have hne_of_gad : ∀ {e : Fin (q * (q - 1) / 2)} {x y : Fin N},
      p1 hq e ∈ A → p2 hq e ∈ A → GadEdge ht hq hN e x y → col x ≠ col y := by
    intro e x y h1 h2 hed
    have hxy := gadEdge_ne ht hq hN e x y hed
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hproper x y hlt ((phi_edge_iff ht hq hN2 hN A x y hxy).mpr ⟨e, h1, h2, hed⟩)
    · exact (hproper y x hgt ((phi_edge_iff ht hq hN2 hN A y x hxy.symm).mpr
        ⟨e, h1, h2, (gadEdge_symm ht hq hN e x y).mp hed⟩)).symm
  let χ : A → (Fin t → Fin 3) := fun v r => col (vBase hN v.1 r)
  have hinj : Function.Injective χ := by
    intro v1 v2 hchi
    by_contra hne
    have hne' : v1.1 ≠ v2.1 := fun h => hne (Subtype.ext h)
    let e : Fin (q * (q - 1) / 2) := ⟨PEqualNP.UniformTemplate.pairIdx (v1.1 : ℕ) (v2.1 : ℕ), pairIdx_lt hne'⟩
    have hpe := pairIdx_p1_p2 hq e
    have hmem : p1 hq e ∈ A ∧ p2 hq e ∈ A ∧ ∀ r : Fin t, col (vBase hN (p1 hq e) r) = col (vBase hN (p2 hq e) r) := by
      rcases (pairIdx_eq_iff (ne_of_lt (p1_lt_p2 hq e)) (fun h => hne' (Fin.ext h))).mp hpe with
        ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hp1 : p1 hq e = v1.1 := Fin.ext ha
        have hp2 : p2 hq e = v2.1 := Fin.ext hb
        exact ⟨hp1 ▸ v1.2, hp2 ▸ v2.2, fun r => by rw [hp1, hp2]; exact congrFun hchi r⟩
      · have hp1 : p1 hq e = v2.1 := Fin.ext ha
        have hp2 : p2 hq e = v1.1 := Fin.ext hb
        exact ⟨hp1 ▸ v2.2, hp2 ▸ v1.2, fun r => by rw [hp1, hp2]; exact (congrFun hchi r).symm⟩
    rcases hmem with ⟨hA1, hA2, hcol_eq⟩
    let r0 : Fin t := ⟨0, by omega⟩
    let G := vGad hN e
    let T := G r0 ⟨44, by omega⟩
    let F := G r0 ⟨45, by omega⟩
    let B := G r0 ⟨46, by omega⟩
    have hTF : col T ≠ col F := hne_of_gad hA1 hA2 (Or.inl (Or.inl ⟨rfl, rfl⟩))
    have hFB : col F ≠ col B := hne_of_gad hA1 hA2 (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    have hBT : col B ≠ col T := hne_of_gad hA1 hA2 (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
    rcases perm_fin3_of_distinct hTF hFB hBT with ⟨ρ, hcT, hcF, hcB⟩
    let c : Fin N → Fin 3 := fun x => ρ (col x)
    have hc_ne : ∀ {x y : Fin N}, GadEdge ht hq hN e x y → c x ≠ c y :=
      fun hed h => hne_of_gad hA1 hA2 hed (ρ.injective h)
    have hz_all : ∀ r : Fin t, c (G r ⟨40, by omega⟩) = 1 := by
      intro r
      have hcoord : ∀ x y, CoordEdges ht hq hN e r x y → c x ≠ c y :=
        fun x y h => hc_ne (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, h⟩))))
      have hce : c (vBase hN (p1 hq e) r) = c (vBase hN (p2 hq e) r) := congrArg ρ (hcol_eq r)
      have hxT0 : c (G r ⟨2, by omega⟩) = if c (vBase hN (p1 hq e) r) = 0 then 0 else 1 :=
        isT_of_edges hcF hcB (fun x y h => hcoord x y (Or.inl (Or.inl h)))
      have hnxT0 : c (G r ⟨3, by omega⟩) = if c (G r ⟨2, by omega⟩) = 0 then 1 else 0 :=
        not_of_edges (by rw [hxT0]; split_ifs <;> simp) hcB
          (fun x y h => hcoord x y (Or.inl (Or.inr (Or.inl h))))
      have hxF0 : c (G r ⟨6, by omega⟩) = if c (vBase hN (p1 hq e) r) = 1 then 1 else 0 :=
        notF_of_edges hcT hcB (fun x y h => hcoord x y (Or.inl (Or.inr (Or.inr (Or.inl h)))))
      have hnxF0 : c (G r ⟨7, by omega⟩) = if c (G r ⟨6, by omega⟩) = 0 then 1 else 0 :=
        not_of_edges (by rw [hxF0]; split_ifs <;> simp) hcB
          (fun x y h => hcoord x y (Or.inl (Or.inr (Or.inr (Or.inr h)))))
      have hxT1 : c (G r ⟨10, by omega⟩) = if c (vBase hN (p2 hq e) r) = 0 then 0 else 1 :=
        isT_of_edges hcF hcB (fun x y h => hcoord x y (Or.inr (Or.inl (Or.inl h))))
      have hnxT1 : c (G r ⟨11, by omega⟩) = if c (G r ⟨10, by omega⟩) = 0 then 1 else 0 :=
        not_of_edges (by rw [hxT1]; split_ifs <;> simp) hcB
          (fun x y h => hcoord x y (Or.inr (Or.inl (Or.inr (Or.inl h)))))
      have hxF1 : c (G r ⟨14, by omega⟩) = if c (vBase hN (p2 hq e) r) = 1 then 1 else 0 :=
        notF_of_edges hcT hcB (fun x y h => hcoord x y (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))))
      have hnxF1 : c (G r ⟨15, by omega⟩) = if c (G r ⟨14, by omega⟩) = 0 then 1 else 0 :=
        not_of_edges (by rw [hxF1]; split_ifs <;> simp) hcB
          (fun x y h => hcoord x y (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h))))))
      have haT := or_of_edges (c := c) hcB (fun x y h => hcoord x y (Or.inr (Or.inr (Or.inl (Or.inl h)))))
      have hbT := or_of_edges (c := c) hcB (fun x y h => hcoord x y (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))))
      have hzT_B : c (G r ⟨26, by omega⟩) ≠ 2 := by
        rw [← hcB]; exact hcoord _ _ (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))))))
      have himpT1 := imp_of_edges (c := c) hcT hcF hzT_B
        (fun x y h => hcoord x y (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      have himpT2 := imp_of_edges (c := c) hcT hcF hzT_B
        (fun x y h => hcoord x y (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
      have hzT : c (G r ⟨26, by omega⟩) = 1 := by
        rw [hce] at hxT0
        by_cases h0 : c (vBase hN (p2 hq e) r) = 0
        · rw [h0] at hxT0 hxT1; simp only [↓reduceIte] at hxT0 hxT1
          rw [hxT0] at hnxT0; rw [hxT1] at hnxT1
          simp only [↓reduceIte] at hnxT0 hnxT1
          exact himpT2 (hbT hnxT0 hnxT1)
        · simp only [h0, ↓reduceIte] at hxT0 hxT1
          exact himpT1 (haT hxT0 hxT1)
      have haF := or_of_edges (c := c) hcB (fun x y h => hcoord x y (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))))
      have hbF := or_of_edges (c := c) hcB (fun x y h => hcoord x y (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h)))))))
      have hzF_B : c (G r ⟨33, by omega⟩) ≠ 2 := by
        rw [← hcB]; exact hcoord _ _ (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))))))
      have himpF1 := imp_of_edges (c := c) hcT hcF hzF_B
        (fun x y h => hcoord x y (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      have himpF2 := imp_of_edges (c := c) hcT hcF hzF_B
        (fun x y h => hcoord x y (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
      have hzF : c (G r ⟨33, by omega⟩) = 1 := by
        rw [hce] at hxF0
        by_cases h1 : c (vBase hN (p2 hq e) r) = 1
        · rw [h1] at hxF0 hxF1; simp only [↓reduceIte] at hxF0 hxF1
          exact himpF1 (haF hxF0 hxF1)
        · simp only [h1, ↓reduceIte] at hxF0 hxF1
          rw [hxF0] at hnxF0; rw [hxF1] at hnxF1
          simp only [↓reduceIte] at hnxF0 hnxF1
          exact himpF2 (hbF hnxF0 hnxF1)
      exact or_of_edges (c := c) hcB (fun x y h => hcoord x y (Or.inr (Or.inr (Or.inr (Or.inr h))))) hzT hzF
    have hacc_all : ∀ k (hk : k < t), c (accVert hN e ⟨k, hk⟩) = 1 := by
      intro k
      induction k with
      | zero =>
        intro hk
        dsimp only [accVert]
        exact hz_all ⟨0, hk⟩
      | succ k ih =>
        intro hk
        have hprev : c (accVert hN e ⟨k, by omega⟩) = 1 := ih (by omega)
        have hcur : c (G ⟨k + 1, hk⟩ ⟨40, by omega⟩) = 1 := hz_all ⟨k + 1, hk⟩
        dsimp only [accVert]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact or_of_edges (c := c) hcB
          (fun x y h => hc_ne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨k + 1, hk⟩, Nat.succ_pos k, h⟩))))))
          hprev hcur
    have hlast := hacc_all (t - 1) (by omega)
    have hlast_ne : c (accVert hN e ⟨t - 1, by omega⟩) ≠ 1 := by
      rw [← hcF]
      exact hc_ne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    exact hlast_ne hlast
  have hc := Fintype.card_le_of_injective χ hinj
  simpa using hc

private noncomputable def gadSlotCol (χ : Fin q → Fin t → Fin 3)
    (u v : Fin q) (r : Fin t) (s : Fin 48) : Fin 3 :=
  let cu := χ u r
  let cv := χ v r
  let bT0 := decide (cu = 0)
  let bF0 := decide (cu ≠ 1)
  let bT1 := decide (cv = 0)
  let bF1 := decide (cv ≠ 1)
  let aT := bT0 || bT1
  let bT := (!bT0) || (!bT1)
  let zT := xor bT0 bT1
  let aF := bF0 || bF1
  let bF := (!bF0) || (!bF1)
  let zF := xor bF0 bF1
  let zr := zT || zF
  let prevB : Bool := @decide (∃ j : Fin t, j.1 < r.1 ∧ χ u j ≠ χ v j) (Classical.propDecidable _)
  match s.1 with
  | 0 => if cu = 0 then 1 else 0
  | 1 => if cu = 2 then 0 else 2
  | 2 => boolCol bT0
  | 3 => boolCol (!bT0)
  | 4 => if cu = 1 then 0 else 1
  | 5 => if cu = 2 then 1 else 2
  | 6 => boolCol bF0
  | 7 => boolCol (!bF0)
  | 8 => if cv = 0 then 1 else 0
  | 9 => if cv = 2 then 0 else 2
  | 10 => boolCol bT1
  | 11 => boolCol (!bT1)
  | 12 => if cv = 1 then 0 else 1
  | 13 => if cv = 2 then 1 else 2
  | 14 => boolCol bF1
  | 15 => boolCol (!bF1)
  | 16 => orP bT0 bT1
  | 17 => orP (!bT0) (!bT1)
  | 18 => orP bF0 bF1
  | 19 => orP (!bF0) (!bF1)
  | 20 => orQ bT0 bT1
  | 21 => orQ (!bT0) (!bT1)
  | 22 => orQ bF0 bF1
  | 23 => orQ (!bF0) (!bF1)
  | 24 => boolCol aT
  | 25 => boolCol bT
  | 26 => boolCol zT
  | 27 => impP aT
  | 28 => impQ aT
  | 29 => impP bT
  | 30 => impQ bT
  | 31 => boolCol aF
  | 32 => boolCol bF
  | 33 => boolCol zF
  | 34 => impP aF
  | 35 => impQ aF
  | 36 => impP bF
  | 37 => impQ bF
  | 38 => orP zT zF
  | 39 => orQ zT zF
  | 40 => boolCol zr
  | 41 => orP prevB zr
  | 42 => orQ prevB zr
  | 43 => boolCol (prevB || zr)
  | 44 => 0
  | 45 => 1
  | 46 => 2
  | _ => 0

private lemma neq_iff_bits (cu cv : Fin 3) :
    (xor (decide (cu = 0)) (decide (cv = 0)) || xor (decide (cu ≠ 1)) (decide (cv ≠ 1))) = true ↔
      cu ≠ cv := by
  fin_cases cu <;> fin_cases cv <;> decide

private lemma phi_complete {t q N : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q) (hN2 : 2 ≤ N)
    (hN : q * t + (q * (q - 1) / 2) * t * 48 ≤ N) (A : Finset (Fin q))
    (hcard : A.card ≤ 3 ^ t) :
    ∃ col : Fin N → Fin 3, ∀ i j : Fin N, i < j →
      (List.ofFn (phi ht hq hN2 hN A)).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false = true →
      col i ≠ col j := by
  have hle : Fintype.card A ≤ Fintype.card (Fin t → Fin 3) := by simpa using hcard
  rcases Function.Embedding.nonempty_of_card_le hle with ⟨embA⟩
  classical
  let χ : Fin q → Fin t → Fin 3 := fun v => if hv : v ∈ A then embA ⟨v, hv⟩ else fun _ => 0
  let col : Fin N → Fin 3 := fun x =>
    if h1 : x.1 < q * t then
      let v : Fin q := ⟨x.1 / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let r : Fin t := ⟨x.1 % t, Nat.mod_lt _ (by omega)⟩
      χ v r
    else if h2 : x.1 < q * t + (q * (q - 1) / 2) * t * 48 then
      let d := x.1 - q * t
      let s : Fin 48 := ⟨d % 48, Nat.mod_lt _ (by omega)⟩
      let er := d / 48
      have her_lt : er < (q * (q - 1) / 2) * t := Nat.div_lt_of_lt_mul (by omega)
      let e : Fin (q * (q - 1) / 2) := ⟨er / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      let r : Fin t := ⟨er % t, Nat.mod_lt _ (by omega)⟩
      gadSlotCol χ (p1 hq e) (p2 hq e) r s
    else 0
  have hcol_base : ∀ v r, col (vBase hN v r) = χ v r := by
    intro v r
    have hlt : (vBase hN v r).1 < q * t := by
      dsimp only [vBase]
      have h1 : (v.1 + 1) * t ≤ q * t := Nat.mul_le_mul_right t v.2
      have h2 : v.1 * t + r.1 < (v.1 + 1) * t := by rw [Nat.add_mul, one_mul]; omega
      omega
    simp only [col, hlt, ↓reduceDIte]
    have hv_eq : (⟨(vBase hN v r).1 / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ : Fin q) = v := by
      ext; dsimp only [vBase]
      rw [Nat.mul_comm v.1 t, Nat.mul_add_div (by omega : 0 < t), Nat.div_eq_of_lt r.2, Nat.add_zero]
    have hr_eq : (⟨(vBase hN v r).1 % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = r := by
      ext; dsimp only [vBase]; rw [Nat.mul_comm v.1 t, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
    rw [hv_eq, hr_eq]
  have hcol_gad : ∀ e r s, col (vGad hN e r s) = gadSlotCol χ (p1 hq e) (p2 hq e) r s := by
    intro e r s
    have hge : ¬ (vGad hN e r s).1 < q * t := by dsimp only [vGad]; omega
    have hlt : (vGad hN e r s).1 < q * t + (q * (q - 1) / 2) * t * 48 := by
      dsimp only [vGad]
      have h1 : (e.1 + 1) * t ≤ (q * (q - 1) / 2) * t := Nat.mul_le_mul_right t e.2
      have h2 : e.1 * t + r.1 < (e.1 + 1) * t := by rw [Nat.add_mul, one_mul]; omega
      have h3 : (e.1 * t + r.1 + 1) * 48 ≤ (q * (q - 1) / 2) * t * 48 :=
        Nat.mul_le_mul_right 48 (by omega)
      have h4 : (e.1 * t + r.1) * 48 + s.1 < (e.1 * t + r.1 + 1) * 48 := by omega
      omega
    simp only [col, hge, hlt, ↓reduceDIte]
    have hd : (vGad hN e r s).1 - q * t = (e.1 * t + r.1) * 48 + s.1 := by dsimp only [vGad]; omega
    have hs_eq : ((vGad hN e r s).1 - q * t) % 48 = s.1 := by rw [hd, Nat.mul_add_mod_of_lt s.2]
    have her_eq : ((vGad hN e r s).1 - q * t) / 48 = e.1 * t + r.1 := by
      rw [hd, Nat.mul_comm (e.1 * t + r.1) 48, Nat.mul_add_div (by omega : 0 < 48),
          Nat.div_eq_of_lt s.2, Nat.add_zero]
    have he_eq : ((vGad hN e r s).1 - q * t) / 48 / t = e.1 := by
      rw [her_eq, Nat.mul_comm e.1 t, Nat.mul_add_div (by omega : 0 < t),
          Nat.div_eq_of_lt r.2, Nat.add_zero]
    have hr_eq : ((vGad hN e r s).1 - q * t) / 48 % t = r.1 := by
      rw [her_eq, Nat.mul_comm e.1 t, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
    have hlt_sub : (vGad hN e r s).1 - q * t < 48 * (t * (q * (q - 1) / 2)) := by
      rw [Nat.mul_comm t, Nat.mul_comm 48]; omega
    have he_fin : (⟨((vGad hN e r s).1 - q * t) / 48 / t,
      Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul hlt_sub)⟩ :
      Fin (q * (q - 1) / 2)) = e := Fin.ext he_eq
    have hr_fin : (⟨((vGad hN e r s).1 - q * t) / 48 % t, Nat.mod_lt _ (by omega)⟩ : Fin t) = r :=
      Fin.ext hr_eq
    have hs_fin : (⟨((vGad hN e r s).1 - q * t) % 48, Nat.mod_lt _ (by omega)⟩ : Fin 48) = s :=
      Fin.ext hs_eq
    simp only [he_fin, hr_fin, hs_fin]
  have hcol_acc : ∀ e (r : Fin t), col (accVert hN e r) =
      boolCol (@decide (∃ j : Fin t, j.1 ≤ r.1 ∧ χ (p1 hq e) j ≠ χ (p2 hq e) j) (Classical.propDecidable _)) := by
    intro e r
    dsimp only [accVert]
    split_ifs with hr0
    · rw [hcol_gad]
      change boolCol _ = boolCol _
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, neq_iff_bits]
      constructor
      · intro h; exact ⟨r, le_refl _, h⟩
      · rintro ⟨j, hj, hne⟩
        have hjeq : j = r := Fin.ext (by omega)
        rwa [← hjeq]
    · rw [hcol_gad]
      change boolCol _ = boolCol _
      congr 1
      rw [Bool.eq_iff_iff]
      rw [Bool.or_eq_true]
      simp only [neq_iff_bits, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, hne⟩ | hne)
        · exact ⟨j, by omega, hne⟩
        · exact ⟨r, le_refl _, hne⟩
      · rintro ⟨j, hj, hne⟩
        by_cases hlt : j.1 < r.1
        · exact Or.inl ⟨j, hlt, hne⟩
        · have hjeq : j = r := Fin.ext (by omega)
          exact Or.inr (hjeq ▸ hne)
  refine ⟨col, ?_⟩
  intro x y hxy hedge
  have hg := (phi_edge_iff ht hq hN2 hN A x y (ne_of_lt hxy)).mp hedge
  rcases hg with ⟨e, hA1, hA2, hed⟩
  have hT : col (vGad hN e ⟨0, by omega⟩ ⟨44, by omega⟩) = 0 := by rw [hcol_gad]; rfl
  have hF : col (vGad hN e ⟨0, by omega⟩ ⟨45, by omega⟩) = 1 := by rw [hcol_gad]; rfl
  have hB : col (vGad hN e ⟨0, by omega⟩ ⟨46, by omega⟩) = 2 := by rw [hcol_gad]; rfl
  have hXor1 : ∀ (b1 b2 : Bool), xor b1 b2 = true → (b1 || b2) = true := by
    intro b1 b2; cases b1 <;> cases b2 <;> decide
  have hXor2 : ∀ (b1 b2 : Bool), xor b1 b2 = true → ((!b1) || (!b2)) = true := by
    intro b1 b2; cases b1 <;> cases b2 <;> decide
  have hBoolNe2 : ∀ b : Bool, boolCol b ≠ 2 := by intro b; cases b <;> decide
  dsimp only [GadEdge] at hed
  rcases hed with h | h | h | ⟨r, hr⟩ | ⟨r, hr0, hr⟩ | h
  · exact symPair_col (by rw [hT, hF]; decide) h
  · exact symPair_col (by rw [hF, hB]; decide) h
  · exact symPair_col (by rw [hB, hT]; decide) h
  · dsimp only [CoordEdges, SideEdges, XorEdges] at hr
    rcases hr with (h|h|h|h) | (h|h|h|h) | (h|h|h|h|h) | (h|h|h|h|h) | h
    · exact isT_edges_ok hF hB (by rw [hcol_gad, hcol_base]; rfl) (by rw [hcol_gad, hcol_base]; rfl)
        (by rw [hcol_gad, hcol_base]; rfl) h
    · exact not_edges_ok hB (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) h
    · exact notF_edges_ok hT hB (by rw [hcol_gad, hcol_base]; rfl) (by rw [hcol_gad, hcol_base]; rfl)
        (by rw [hcol_gad, hcol_base]; rfl) h
    · exact not_edges_ok hB (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) h
    · exact isT_edges_ok hF hB (by rw [hcol_gad, hcol_base]; rfl) (by rw [hcol_gad, hcol_base]; rfl)
        (by rw [hcol_gad, hcol_base]; rfl) h
    · exact not_edges_ok hB (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) h
    · exact notF_edges_ok hT hB (by rw [hcol_gad, hcol_base]; rfl) (by rw [hcol_gad, hcol_base]; rfl)
        (by rw [hcol_gad, hcol_base]; rfl) h
    · exact not_edges_ok hB (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) h
    · exact or_edges_ok hB (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl)
        (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) h
    · exact or_edges_ok hB (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl)
        (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) h
    · exact symPair_col (by rw [hcol_gad, hB]; exact hBoolNe2 _) h
    · exact imp_edges_ok hT hF (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl)
        (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) (hXor1 _ _) h
    · exact imp_edges_ok hT hF (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl)
        (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) (hXor2 _ _) h
    · exact or_edges_ok hB (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl)
        (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) h
    · exact or_edges_ok hB (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl)
        (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) h
    · exact symPair_col (by rw [hcol_gad, hB]; exact hBoolNe2 _) h
    · exact imp_edges_ok hT hF (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl)
        (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) (hXor1 _ _) h
    · exact imp_edges_ok hT hF (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl)
        (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) (hXor2 _ _) h
    · exact or_edges_ok hB (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl)
        (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) h
  · have hprev_eq :
        @decide (∃ j : Fin t, j.1 ≤ r.1 - 1 ∧ χ (p1 hq e) j ≠ χ (p2 hq e) j) (Classical.propDecidable _) =
        @decide (∃ j : Fin t, j.1 < r.1 ∧ χ (p1 hq e) j ≠ χ (p2 hq e) j) (Classical.propDecidable _) := by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
      exact exists_congr fun j => and_congr_left fun _ => by omega
    exact or_edges_ok hB (by rw [hcol_acc, hprev_eq]) (by rw [hcol_gad]; rfl)
      (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) (by rw [hcol_gad]; rfl) hr
  · apply symPair_col _ h
    rw [hcol_acc, hF]
    have hdiff : ∃ j : Fin t, j.1 ≤ t - 1 ∧ χ (p1 hq e) j ≠ χ (p2 hq e) j := by
      have hne_chi : χ (p1 hq e) ≠ χ (p2 hq e) := by
        intro heq
        dsimp only [χ] at heq
        split_ifs at heq
        have := embA.injective heq
        exact ne_of_lt (p1_lt_p2 hq e) (congrArg Fin.val (congrArg Subtype.val this))
      by_contra hall
      push Not at hall
      apply hne_chi
      funext j
      exact hall j (by omega)
    have hdec : @decide (∃ j : Fin t, j.1 ≤ t - 1 ∧ χ (p1 hq e) j ≠ χ (p2 hq e) j)
        (Classical.propDecidable _) = true := by simp [hdiff]
    rw [hdec]
    decide

private def stepGate (w : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma foldl_step_length (gs : List PEqualNP.CircuitLowerBounds.Gate) (x : List Bool) :
    (gs.foldl stepGate x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g rest ih =>
    simp [List.foldl_cons, ih, stepGate]
    omega

private lemma foldl_step_getD_lt (gs : List PEqualNP.CircuitLowerBounds.Gate) (x : List Bool)
    (i : ℕ) (hi : i < x.length) :
    (gs.foldl stepGate x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepGate x g).length := by simp [stepGate]; omega
    rw [ih (stepGate x g) hlt]
    simp [stepGate, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma wires_length (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length :=
  foldl_step_length C.gates x

private lemma wires_getD_input (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool)
    (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  foldl_step_getD_lt C.gates x i hi

private lemma wires_gate_val (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool)
    (j : ℕ) (hj : j < C.gates.length)
    (hearlier : ∀ r ∈ (C.gates[j]).inputs, r < x.length + j) :
    (C.wires x).getD (x.length + j) false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun r => (C.wires x).getD r false) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := (List.take_append_drop j C.gates).symm
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    exact h1
  set pre := C.gates.take j
  set g := C.gates[j]
  set post := C.gates.drop (j + 1)
  have hpre_len : pre.length = j := List.length_take_of_le (le_of_lt hj)
  set w1 := pre.foldl stepGate x
  have hw1_len : w1.length = x.length + j := by rw [foldl_step_length, hpre_len]
  have hwires : C.wires x = post.foldl stepGate (stepGate w1 g) := by
    change C.gates.foldl stepGate x = post.foldl stepGate (stepGate w1 g)
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have h_at : (C.wires x).getD (x.length + j) false =
      g.op.eval (g.inputs.map fun r => w1.getD r false) := by
    rw [hwires, foldl_step_getD_lt post (stepGate w1 g) (x.length + j) (by simp [stepGate, hw1_len])]
    simp [stepGate, List.getD_eq_getElem?_getD, hw1_len]
  rw [h_at]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hrlt : r < w1.length := by have := hearlier r hr; omega
  rw [hwires, foldl_step_getD_lt post (stepGate w1 g) r (by simp [stepGate]; omega)]
  simp [stepGate, List.getD_eq_getElem?_getD, List.getElem?_append_left hrlt]

private lemma map_getD_op (C : PEqualNP.CircuitLowerBounds.Circuit) (j : ℕ) (hj : j < C.gates.length) :
    (C.gates.map PEqualNP.CircuitLowerBounds.Gate.op).getD j PEqualNP.CircuitLowerBounds.GateOp.and =
      (C.gates[j]).op := by
  simp [List.getD_eq_getElem?_getD, hj]

private lemma map_getD_inputs (C : PEqualNP.CircuitLowerBounds.Circuit) (j : ℕ) (hj : j < C.gates.length) :
    (C.gates.map PEqualNP.CircuitLowerBounds.Gate.inputs).getD j [] = (C.gates[j]).inputs := by
  simp [List.getD_eq_getElem?_getD, hj]

end PEqualNP.Outside.L_meta_171416

theorem PEqualNP.Outside.L_meta_171416 : ∀ (t q N : ℕ),
  let n := N * (N - 1) / 2
  let op := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.op).getD (w - n) PEqualNP.CircuitLowerBounds.GateOp.and
  let rd := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (w : ℕ) => (D.gates.map PEqualNP.CircuitLowerBounds.Gate.inputs).getD (w - n) []
  let Earlier := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → ∀ r ∈ rd D w, r < w
  let Plain := fun (D : PEqualNP.CircuitLowerBounds.Circuit) => ∀ w : ℕ, n ≤ w → w < n + D.gates.length → op D w ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ (op D w = PEqualNP.CircuitLowerBounds.GateOp.not → (rd D w).length = 1)
  let Sym := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (π : Equiv.Perm (Fin N)) => ∃ σ : ℕ → ℕ,
    (∀ i j : Fin N, i < j → σ (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) = PEqualNP.UniformTemplate.pairIdx ((π i : Fin N) : ℕ) ((π j : Fin N) : ℕ)) ∧
    (∀ w : ℕ, n ≤ w → w < n + D.gates.length → n ≤ σ w ∧ σ w < n + D.gates.length ∧ op D (σ w) = op D w ∧
      (rd D (σ w)).toFinset = (rd D w).toFinset.image σ) ∧
    (∀ w w' : ℕ, w < n + D.gates.length → w' < n + D.gates.length → σ w = σ w' → w = w') ∧
    σ D.output = D.output
  let edge := fun (y : Fin n → Bool) (i j : Fin N) => (List.ofFn y).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  1 ≤ t → 4 ≤ 3 ^ t → 2 * 3 ^ t + 1 ≤ q → q * t + q * (q - 1) / 2 * t * 3 ^ 459 ≤ N →
  Earlier C → Plain C →
  (∀ π : Equiv.Perm (Fin N), Sym C π) →
  (∀ y : Fin n → Bool, C.eval (List.ofFn y) = true ↔
    ∃ col : Fin N → Fin 3, ∀ i j : Fin N, i < j → edge y i j = true → col i ≠ col j) →
  2 ^ (3 ^ t / 4 + 1) ≤ C.size + 1 := by
  intro t q N n op rd Earlier Plain Sym edge C ht ht4 hq hN_ge hEarlier hPlain hSym hEval
  by_contra hlt
  push Not at hlt
  have ht2 : 2 ≤ t := by
    by_contra h1
    have ht1 : t = 1 := by omega
    rw [ht1] at ht4; omega
  have h3t9 : 9 ≤ 3 ^ t := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by omega) ht2)
  have hq2 : 2 ≤ q := by omega
  have hN48 : q * t + (q * (q - 1) / 2) * t * 48 ≤ N :=
    PEqualNP.Outside.L_meta_171416.budget_le hN_ge
  clear hN_ge
  have hN2 : 2 ≤ N := by
    have : 2 ≤ q * t := by nlinarith
    omega
  set B := 2 * (3 ^ t / 4)
  have hB_ge4 : 4 ≤ B := by omega
  have h2B_le : 2 * B ≤ 3 ^ t := by omega
  have hsz_lt : C.gates.length < 2 ^ (3 ^ t / 4 + 1) := by
    dsimp only [PEqualNP.CircuitLowerBounds.Circuit.size] at hlt
    omega
  set M := n + C.gates.length
  let wireVal (w : ℕ) (y : Fin n → Bool) : Bool := (C.wires (List.ofFn y)).getD w false
  have hwire_sym : ∀ (π : Equiv.Perm (Fin N)) (σ : ℕ → ℕ),
      (∀ i j : Fin N, i < j → σ (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) =
        PEqualNP.UniformTemplate.pairIdx ((π i : Fin N) : ℕ) ((π j : Fin N) : ℕ)) →
      (∀ w : ℕ, n ≤ w → w < M → n ≤ σ w ∧ σ w < M ∧ op C (σ w) = op C w ∧
        (rd C (σ w)).toFinset = (rd C w).toFinset.image σ) →
      ∀ w < M, ∀ y : Fin n → Bool,
        wireVal (σ w) (PEqualNP.Outside.L_meta_171416.act hN2 π y) = wireVal w y := by
    intro π σ h_in h_gate w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw y
      by_cases hwn : w < n
      · rcases PEqualNP.Outside.L_meta_171416.pairIdx_surj hN2 ⟨w, hwn⟩ with ⟨i, j, hij, hp⟩
        dsimp only at hp
        have hlt_ij : i < j := hij
        have hσw : σ w = PEqualNP.UniformTemplate.pairIdx (π i : ℕ) (π j : ℕ) := by
          rw [← hp]; exact h_in i j hlt_ij
        have hσw_lt : σ w < n := by
          rw [hσw]
          exact PEqualNP.Outside.L_meta_171416.pairIdx_lt (fun h => ne_of_lt hlt_ij (π.injective h))
        dsimp only [wireVal]
        rw [PEqualNP.Outside.L_meta_171416.wires_getD_input C _ (σ w) (by simp [n, hσw_lt]),
            PEqualNP.Outside.L_meta_171416.wires_getD_input C _ w (by simp [n, hwn]),
            hσw, ← hp]
        exact PEqualNP.Outside.L_meta_171416.edge_act hN2 π y i j (ne_of_lt hlt_ij)
      · push Not at hwn
        rcases h_gate w hwn hw with ⟨hσn, hσM, hσop, hσrd⟩
        have hj : w - n < C.gates.length := by omega
        have hj' : σ w - n < C.gates.length := by omega
        have hlen1 : (List.ofFn (PEqualNP.Outside.L_meta_171416.act hN2 π y)).length = n := by simp [n]
        have hlen2 : (List.ofFn y).length = n := by simp [n]
        have he1 : ∀ r ∈ (C.gates[w - n]).inputs, r < (List.ofFn y).length + (w - n) := by
          intro r hr
          have hr' : r ∈ rd C w := by
            dsimp only [rd]; rwa [PEqualNP.Outside.L_meta_171416.map_getD_inputs C (w - n) hj]
          have := hEarlier w hwn hw r hr'
          omega
        have he2 : ∀ r ∈ (C.gates[σ w - n]).inputs,
            r < (List.ofFn (PEqualNP.Outside.L_meta_171416.act hN2 π y)).length + (σ w - n) := by
          intro r hr
          have hr' : r ∈ rd C (σ w) := by
            dsimp only [rd]; rwa [PEqualNP.Outside.L_meta_171416.map_getD_inputs C (σ w - n) hj']
          have := hEarlier (σ w) hσn hσM r hr'
          omega
        have hv1 : wireVal w y =
            (op C w).eval ((rd C w).map fun r => wireVal r y) := by
          dsimp only [wireVal, op, rd]
          rw [PEqualNP.Outside.L_meta_171416.map_getD_op C (w - n) hj,
              PEqualNP.Outside.L_meta_171416.map_getD_inputs C (w - n) hj]
          have h := PEqualNP.Outside.L_meta_171416.wires_gate_val C (List.ofFn y) (w - n) hj he1
          have hwn' : (List.ofFn y).length + (w - n) = w := by omega
          rwa [hwn'] at h
        have hv2 : wireVal (σ w) (PEqualNP.Outside.L_meta_171416.act hN2 π y) =
            (op C (σ w)).eval ((rd C (σ w)).map fun r => wireVal r (PEqualNP.Outside.L_meta_171416.act hN2 π y)) := by
          dsimp only [wireVal, op, rd]
          rw [PEqualNP.Outside.L_meta_171416.map_getD_op C (σ w - n) hj',
              PEqualNP.Outside.L_meta_171416.map_getD_inputs C (σ w - n) hj']
          have h := PEqualNP.Outside.L_meta_171416.wires_gate_val C
            (List.ofFn (PEqualNP.Outside.L_meta_171416.act hN2 π y)) (σ w - n) hj' he2
          have hσn' : (List.ofFn (PEqualNP.Outside.L_meta_171416.act hN2 π y)).length + (σ w - n) = σ w := by omega
          rwa [hσn'] at h
        rw [hv1, hv2, hσop]
        rcases hPlain w hwn hw with ⟨hop_mem, hnot_len⟩
        rcases hop_mem with hop | hop | hop
        · rw [hop]
          dsimp only [PEqualNP.CircuitLowerBounds.GateOp.eval]
          rw [Bool.eq_iff_iff]
          simp only [List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂]
          constructor
          · intro hall r hr
            have hmem : σ r ∈ rd C (σ w) := by
              rw [← List.mem_toFinset, hσrd]
              exact Finset.mem_image_of_mem σ (List.mem_toFinset.mpr hr)
            have hlt_r : r < w := hEarlier w hwn hw r hr
            rw [← ih r hlt_r (by omega) y]
            exact hall (σ r) hmem
          · intro hall r' hr'
            have hmem : r' ∈ (rd C w).toFinset.image σ := by
              rw [← hσrd]; exact List.mem_toFinset.mpr hr'
            rcases Finset.mem_image.mp hmem with ⟨r, hr, rfl⟩
            have hr_list : r ∈ rd C w := List.mem_toFinset.mp hr
            have hlt_r : r < w := hEarlier w hwn hw r hr_list
            rw [ih r hlt_r (by omega) y]
            exact hall r hr_list
        · rw [hop]
          dsimp only [PEqualNP.CircuitLowerBounds.GateOp.eval]
          rw [Bool.eq_iff_iff]
          simp only [List.any_eq_true, List.mem_map, id_eq]
          constructor
          · rintro ⟨_, ⟨r', hr', rfl⟩, htrue⟩
            have hmem : r' ∈ (rd C w).toFinset.image σ := by
              rw [← hσrd]; exact List.mem_toFinset.mpr hr'
            rcases Finset.mem_image.mp hmem with ⟨r, hr, rfl⟩
            have hr_list : r ∈ rd C w := List.mem_toFinset.mp hr
            have hlt_r : r < w := hEarlier w hwn hw r hr_list
            rw [ih r hlt_r (by omega) y] at htrue
            exact ⟨_, ⟨r, hr_list, rfl⟩, htrue⟩
          · rintro ⟨_, ⟨r, hr, rfl⟩, htrue⟩
            have hmem : σ r ∈ rd C (σ w) := by
              rw [← List.mem_toFinset, hσrd]
              exact Finset.mem_image_of_mem σ (List.mem_toFinset.mpr hr)
            have hlt_r : r < w := hEarlier w hwn hw r hr
            refine ⟨_, ⟨σ r, hmem, rfl⟩, ?_⟩
            rwa [ih r hlt_r (by omega) y]
        · rw [hop]
          dsimp only [PEqualNP.CircuitLowerBounds.GateOp.eval]
          have hlen_w : (rd C w).length = 1 := hnot_len hop
          have hlen_σw : (rd C (σ w)).length = 1 := (hPlain (σ w) hσn hσM).2 (by rw [hσop, hop])
          cases hlw : rd C w with
          | nil => rw [hlw] at hlen_w; simp at hlen_w
          | cons r tl =>
            cases tl with
            | cons _ _ => rw [hlw] at hlen_w; simp at hlen_w
            | nil =>
              cases hlσ : rd C (σ w) with
              | nil => rw [hlσ] at hlen_σw; simp at hlen_σw
              | cons r' tl' =>
                cases tl' with
                | cons _ _ => rw [hlσ] at hlen_σw; simp at hlen_σw
                | nil =>
                  rw [hlw, hlσ] at hσrd
                  simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty,
                    Finset.image_singleton] at hσrd
                  have hr'eq : r' = σ r := Finset.singleton_injective hσrd
                  subst hr'eq
                  have hlt_r : r < w := hEarlier w hwn hw r (by rw [hlw]; simp)
                  simp only [List.map_cons, List.map_nil, List.headD_cons]
                  rw [ih r hlt_r (by omega) y]
  let evalA (w : ℕ) (A : Finset (Fin q)) : Bool :=
    wireVal w (PEqualNP.Outside.L_meta_171416.phi ht hq2 hN2 hN48 A)
  have hcollapse : ∀ w < M, ∃ R : Finset (Fin q), R.card ≤ B ∧
      ∀ A₁ A₂ : Finset (Fin q),
        2 * B ≤ A₁.card → A₁.card ≤ q - 2 * B →
        2 * B ≤ A₂.card → A₂.card ≤ q - 2 * B →
        A₁ ∩ R = A₂ ∩ R → evalA w A₁ = evalA w A₂ := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases hwn : w < n
      · rcases PEqualNP.Outside.L_meta_171416.phi_input_support ht hq2 hN2 hN48 ⟨w, hwn⟩ with
          ⟨R, hRcard, hReq⟩
        refine ⟨R, by omega, ?_⟩
        intro A₁ A₂ _ _ _ _ hAR
        dsimp only [evalA, wireVal]
        rw [PEqualNP.Outside.L_meta_171416.wires_getD_input C _ w (by simp [n, hwn]),
            PEqualNP.Outside.L_meta_171416.wires_getD_input C _ w (by simp [n, hwn]),
            PEqualNP.Outside.L_meta_171416.getD_ofFn_lt _ w hwn,
            PEqualNP.Outside.L_meta_171416.getD_ofFn_lt _ w hwn]
        exact hReq A₁ A₂ hAR
      · push Not at hwn
        let stab : Subgroup (Equiv.Perm (Fin q)) :=
          { carrier := { τ | ∀ A : Finset (Fin q), evalA w (A.map τ.toEmbedding) = evalA w A }
            one_mem' := fun A => by
              have : A.map (1 : Equiv.Perm (Fin q)).toEmbedding = A := by
                ext v; simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.one_apply, exists_eq_right]
              rw [this]
            mul_mem' := fun {a b} ha hb A => by
              have hmap : A.map (a * b).toEmbedding = (A.map b.toEmbedding).map a.toEmbedding := by
                ext v
                simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
                exact ⟨fun ⟨u, hu, h⟩ => ⟨b u, ⟨u, hu, rfl⟩, h⟩, fun ⟨_, ⟨u, hu, rfl⟩, h⟩ => ⟨u, hu, h⟩⟩
              rw [hmap, ha, hb]
            inv_mem' := fun {a} ha A => by
              have h1 := ha (A.map a⁻¹.toEmbedding)
              have hmap : (A.map a⁻¹.toEmbedding).map a.toEmbedding = A := by
                ext v; simp [Equiv.Perm.inv_def]
              rw [hmap] at h1
              exact h1.symm }
        have hchoice : ∀ τ : Equiv.Perm (Fin q), ∃ idx : Fin C.gates.length,
            ∀ A : Finset (Fin q), evalA (n + idx.1) A = evalA w (A.map τ.toEmbedding) := by
          intro τ
          rcases hSym (PEqualNP.Outside.L_meta_171416.emb ht hq2 hN48 τ⁻¹) with
            ⟨σ, h_in, h_gate, _, _⟩
          rcases h_gate w hwn hw with ⟨hσn, hσM, _, _⟩
          refine ⟨⟨σ w - n, by omega⟩, fun A => ?_⟩
          have heq_idx : n + (σ w - n) = σ w := by omega
          rw [heq_idx]
          dsimp only [evalA]
          have h1 := hwire_sym (PEqualNP.Outside.L_meta_171416.emb ht hq2 hN48 τ⁻¹) σ h_in h_gate w hw
            (PEqualNP.Outside.L_meta_171416.phi ht hq2 hN2 hN48 (A.map τ.toEmbedding))
          have h2 : PEqualNP.Outside.L_meta_171416.act hN2
              (PEqualNP.Outside.L_meta_171416.emb ht hq2 hN48 τ⁻¹)
              (PEqualNP.Outside.L_meta_171416.phi ht hq2 hN2 hN48 (A.map τ.toEmbedding)) =
              PEqualNP.Outside.L_meta_171416.phi ht hq2 hN2 hN48 A := by
            rw [← PEqualNP.Outside.L_meta_171416.phi_equiv]
            congr 1; ext v; simp [Equiv.Perm.inv_def]
          rwa [h2] at h1
        classical
        let f : Equiv.Perm (Fin q) → Fin C.gates.length := fun τ => Classical.choose (hchoice τ)
        have hf_spec : ∀ τ A, evalA (n + (f τ).1) A = evalA w (A.map τ.toEmbedding) :=
          fun τ => Classical.choose_spec (hchoice τ)
        have hf_inj : ∀ τ₁ τ₂, f τ₁ = f τ₂ → τ₁ * τ₂⁻¹ ∈ stab := by
          intro τ₁ τ₂ heq A
          have h1 := hf_spec τ₁ (A.map τ₂⁻¹.toEmbedding)
          have h2 := hf_spec τ₂ (A.map τ₂⁻¹.toEmbedding)
          rw [heq] at h1
          have hm1 : (A.map τ₂⁻¹.toEmbedding).map τ₁.toEmbedding = A.map (τ₁ * τ₂⁻¹).toEmbedding := by
            ext v
            simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
            exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ => ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ => ⟨τ₂⁻¹ u, ⟨u, hu, rfl⟩, h⟩⟩
          have hm2 : (A.map τ₂⁻¹.toEmbedding).map τ₂.toEmbedding = A := by
            ext v; simp [Equiv.Perm.inv_def]
          rw [hm1] at h1
          rw [hm2] at h2
          rw [← h1, h2]
        have hind0 : PEqualNP.Outside.L_meta_171416.Indep stab [] := by
          intro m ⟨i, _⟩; exact Fin.elim0 i
        rcases PEqualNP.Outside.L_meta_171416.exists_maximal_indep stab []
          (by simp [PEqualNP.Outside.L_meta_171416.verts]) hind0 with ⟨L, hnd, hind, hmax⟩
        have hpow : 2 ^ L.length ≤ C.gates.length :=
          PEqualNP.Outside.L_meta_171416.indep_card_le stab f hf_inj L hnd hind
        have hL_le : L.length ≤ 3 ^ t / 4 := by
          have h1 : 2 ^ L.length < 2 ^ (3 ^ t / 4 + 1) := lt_of_le_of_lt hpow hsz_lt
          have h2 : L.length < 3 ^ t / 4 + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
          omega
        let R : Finset (Fin q) := (PEqualNP.Outside.L_meta_171416.verts L).toFinset
        have hRcard : R.card ≤ B := by
          rw [List.toFinset_card_of_nodup hnd, PEqualNP.Outside.L_meta_171416.verts_length]
          omega
        have hc3 : ∀ u v z : Fin q, u ≠ v → v ≠ z → u ∉ R → v ∉ R → z ∉ R →
            PEqualNP.Outside.L_meta_171416.c3 u v z ∈ stab := by
          intro u v z huv hvz hu hv hz
          exact PEqualNP.Outside.L_meta_171416.c3_mem_of_maximal stab L hnd hmax huv hvz
            (by simpa [R] using hu) (by simpa [R] using hv) (by simpa [R] using hz)
        have hj : w - n < C.gates.length := by omega
        have heval_w : ∀ A, evalA w A = (op C w).eval ((rd C w).map fun r => evalA r A) := by
          intro A
          dsimp only [evalA, wireVal, op, rd]
          rw [PEqualNP.Outside.L_meta_171416.map_getD_op C (w - n) hj,
              PEqualNP.Outside.L_meta_171416.map_getD_inputs C (w - n) hj]
          have hlenA : (List.ofFn (PEqualNP.Outside.L_meta_171416.phi ht hq2 hN2 hN48 A)).length = n := by
            simp [n]
          have h := PEqualNP.Outside.L_meta_171416.wires_gate_val C
            (List.ofFn (PEqualNP.Outside.L_meta_171416.phi ht hq2 hN2 hN48 A)) (w - n) hj (by
              intro r hr
              have hr' : r ∈ rd C w := by
                dsimp only [rd]; rwa [PEqualNP.Outside.L_meta_171416.map_getD_inputs C (w - n) hj]
              have := hEarlier w hwn hw r hr'
              omega)
          have hwn' : (List.ofFn (PEqualNP.Outside.L_meta_171416.phi ht hq2 hN2 hN48 A)).length + (w - n) = w := by
            omega
          rwa [hwn'] at h
        have hmatch_aux : ∀ (u : ℕ), u < w →
            ∀ A₁ A₂ : Finset (Fin q),
              2 * B ≤ A₁.card → A₁.card ≤ q - 2 * B →
              2 * B ≤ A₂.card → A₂.card ≤ q - 2 * B →
              A₁ ∩ R = A₂ ∩ R →
              ∃ τ ∈ stab, evalA u (A₁.map τ.toEmbedding) = evalA u A₂ := by
          intro u hu A₁ A₂ h1l h1u h2l h2u hAR
          rcases ih u hu (by omega) with ⟨Ru, hRu_card, hRu_dep⟩
          have hpos : ((Ru \ R) ∩ A₂).card ≤ (A₁ \ R).card := by
            have hc1 : ((Ru \ R) ∩ A₂).card ≤ Ru.card :=
              Finset.card_le_card (Finset.inter_subset_left.trans Finset.sdiff_subset)
            have hc2 : (A₁ \ R).card + (A₁ ∩ R).card = A₁.card := Finset.card_sdiff_add_card_inter A₁ R
            have hc3' : (A₁ ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
            omega
          have hneg : ((Ru \ R) \ A₂).card ≤ ((Finset.univ \ R) \ A₁).card := by
            have hc1 : ((Ru \ R) \ A₂).card ≤ Ru.card :=
              Finset.card_le_card (Finset.sdiff_subset.trans Finset.sdiff_subset)
            have hc2 : ((Finset.univ \ R) \ A₁).card = (Finset.univ \ R).card - (A₁ ∩ (Finset.univ \ R)).card :=
              Finset.card_sdiff
            have hc3' : (Finset.univ \ R).card = q - R.card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have hc4 : (A₁ ∩ (Finset.univ \ R)).card ≤ A₁.card := Finset.card_le_card Finset.inter_subset_left
            omega
          have hfree : 2 ≤ ((Finset.univ \ R) \ (Ru \ R)).card := by
            have hc1 : ((Finset.univ \ R) \ (Ru \ R)).card =
                (Finset.univ \ R).card - ((Ru \ R) ∩ (Finset.univ \ R)).card := Finset.card_sdiff
            have hc2 : (Finset.univ \ R).card = q - R.card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
            have hc3' : ((Ru \ R) ∩ (Finset.univ \ R)).card ≤ Ru.card :=
              Finset.card_le_card (Finset.inter_subset_left.trans Finset.sdiff_subset)
            omega
          rcases PEqualNP.Outside.L_meta_171416.exists_perm_match_target stab R Ru A₁ A₂
            hc3 hAR hpos hneg hfree with ⟨τ, hτH, hτeq⟩
          refine ⟨τ, hτH, ?_⟩
          exact hRu_dep (A₁.map τ.toEmbedding) A₂ (by simpa using h1l) (by simpa using h1u) h2l h2u hτeq
        rcases hPlain w hwn hw with ⟨hop_mem, hnot_len⟩
        rcases hop_mem with hop | hop | hop
        · refine ⟨R, hRcard, ?_⟩
          intro A₁ A₂ h1l h1u h2l h2u hAR
          rw [Bool.eq_iff_iff]
          have hdir : ∀ X Y : Finset (Fin q),
              2 * B ≤ X.card → X.card ≤ q - 2 * B →
              2 * B ≤ Y.card → Y.card ≤ q - 2 * B →
              X ∩ R = Y ∩ R → evalA w X = true → evalA w Y = true := by
            intro X Y hXl hXu hYl hYu hXY hXt
            rw [heval_w Y, hop]
            dsimp only [PEqualNP.CircuitLowerBounds.GateOp.eval]
            rw [List.all_eq_true]
            intro b hb
            rcases List.mem_map.mp hb with ⟨u, hu, rfl⟩
            have hult : u < w := hEarlier w hwn hw u hu
            rcases hmatch_aux u hult X Y hXl hXu hYl hYu hXY with ⟨τ, hτH, hτeq⟩
            have hXτ : evalA w (X.map τ.toEmbedding) = true := by rw [hτH X]; exact hXt
            rw [heval_w (X.map τ.toEmbedding), hop] at hXτ
            dsimp only [PEqualNP.CircuitLowerBounds.GateOp.eval] at hXτ
            rw [List.all_eq_true] at hXτ
            have := hXτ (evalA u (X.map τ.toEmbedding)) (List.mem_map_of_mem hu)
            simpa [hτeq] using this
          exact ⟨hdir A₁ A₂ h1l h1u h2l h2u hAR, hdir A₂ A₁ h2l h2u h1l h1u hAR.symm⟩
        · refine ⟨R, hRcard, ?_⟩
          intro A₁ A₂ h1l h1u h2l h2u hAR
          rw [Bool.eq_iff_iff]
          have hdir : ∀ X Y : Finset (Fin q),
              2 * B ≤ X.card → X.card ≤ q - 2 * B →
              2 * B ≤ Y.card → Y.card ≤ q - 2 * B →
              X ∩ R = Y ∩ R → evalA w X = true → evalA w Y = true := by
            intro X Y hXl hXu hYl hYu hXY hXt
            rw [heval_w X, hop] at hXt
            dsimp only [PEqualNP.CircuitLowerBounds.GateOp.eval] at hXt
            rw [List.any_eq_true] at hXt
            rcases hXt with ⟨_, hmem, htrue⟩
            rcases List.mem_map.mp hmem with ⟨u, hu, rfl⟩
            have hult : u < w := hEarlier w hwn hw u hu
            rcases hmatch_aux u hult Y X hYl hYu hXl hXu hXY.symm with ⟨τ, hτH, hτeq⟩
            have hYτ : evalA w (Y.map τ.toEmbedding) = true := by
              rw [heval_w (Y.map τ.toEmbedding), hop]
              dsimp only [PEqualNP.CircuitLowerBounds.GateOp.eval]
              rw [List.any_eq_true]
              refine ⟨evalA u (Y.map τ.toEmbedding), List.mem_map_of_mem hu, ?_⟩
              simpa [hτeq] using htrue
            rwa [hτH Y] at hYτ
          exact ⟨hdir A₁ A₂ h1l h1u h2l h2u hAR, hdir A₂ A₁ h2l h2u h1l h1u hAR.symm⟩
        · have hlen1 : (rd C w).length = 1 := hnot_len hop
          cases hlw : rd C w with
          | nil => rw [hlw] at hlen1; simp at hlen1
          | cons u tl =>
            cases tl with
            | cons _ _ => rw [hlw] at hlen1; simp at hlen1
            | nil =>
              have hult : u < w := hEarlier w hwn hw u (by rw [hlw]; simp)
              rcases ih u hult (by omega) with ⟨Ru, hRu_card, hRu_dep⟩
              refine ⟨Ru, hRu_card, ?_⟩
              intro A₁ A₂ h1l h1u h2l h2u hAR
              rw [heval_w A₁, heval_w A₂, hop, hlw]
              dsimp only [PEqualNP.CircuitLowerBounds.GateOp.eval]
              simp only [List.map_cons, List.map_nil, List.headD_cons]
              rw [hRu_dep A₁ A₂ h1l h1u h2l h2u hAR]
  have hOut_lt : C.output < M := by
    by_contra hge
    push Not at hge
    have htrue : C.eval (List.ofFn (fun _ : Fin n => false)) = true := by
      rw [hEval]
      refine ⟨fun _ => 0, fun i j _ he => ?_⟩
      dsimp only [edge] at he
      have : (List.ofFn (fun _ : Fin n => false)).getD
          (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false = false := by
        by_cases hlt' : PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ) < n
        · rw [PEqualNP.Outside.L_meta_171416.getD_ofFn_lt _ _ hlt']
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [n]; omega)]; rfl
      rw [this] at he; cases he
    have hfalse : C.eval (List.ofFn (fun _ : Fin n => false)) = false := by
      dsimp only [PEqualNP.CircuitLowerBounds.Circuit.eval]
      have hlen : (C.wires (List.ofFn (fun _ : Fin n => false))).length = M := by
        rw [PEqualNP.Outside.L_meta_171416.wires_length]; simp [M, n]
      rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : (C.wires (List.ofFn (fun _ : Fin n => false))).length ≤ C.output)]
      rfl
    rw [hfalse] at htrue; cases htrue
  rcases hcollapse C.output hOut_lt with ⟨R, hRcard, hRdep⟩
  have hcomp_card : 3 ^ t + 1 ≤ (Finset.univ \ R).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.exists_subset_card_eq (le_trans (by omega : 3 ^ t ≤ 3 ^ t + 1) hcomp_card) with
    ⟨A₁, hA₁_sub, hA₁_card⟩
  rcases Finset.exists_subset_card_eq hcomp_card with ⟨A₂, hA₂_sub, hA₂_card⟩
  have hA₁_disj : A₁ ∩ R = ∅ := by
    ext v; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2; exact (Finset.mem_sdiff.mp (hA₁_sub h1)).2 h2
  have hA₂_disj : A₂ ∩ R = ∅ := by
    ext v; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2; exact (Finset.mem_sdiff.mp (hA₂_sub h1)).2 h2
  have heq_out : evalA C.output A₁ = evalA C.output A₂ :=
    hRdep A₁ A₂ (by omega) (by omega) (by omega) (by omega) (hA₁_disj.trans hA₂_disj.symm)
  have h1_true : evalA C.output A₁ = true := by
    change C.eval (List.ofFn (PEqualNP.Outside.L_meta_171416.phi ht hq2 hN2 hN48 A₁)) = true
    rw [hEval]
    exact PEqualNP.Outside.L_meta_171416.phi_complete ht hq2 hN2 hN48 A₁ (by omega)
  have h2_false : evalA C.output A₂ = false := by
    by_contra hne
    have h2t : evalA C.output A₂ = true := by cases h : evalA C.output A₂ <;> simp_all
    change C.eval (List.ofFn (PEqualNP.Outside.L_meta_171416.phi ht hq2 hN2 hN48 A₂)) = true at h2t
    rw [hEval] at h2t
    have hle := PEqualNP.Outside.L_meta_171416.phi_sound ht hq2 hN2 hN48 A₂ h2t
    omega
  rw [h1_true, h2_false] at heq_out
  cases heq_out
