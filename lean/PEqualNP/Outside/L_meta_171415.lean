import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PEqualNP.Outside.L_meta_171415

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
    have : (N - 1 + 1) * (N - 1) = N * (N - 1) := by
      congr 1; omega
    rw [this]
    exact b.2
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

private def oneEdge {N : ℕ} (i j : Fin N) : Fin (N * (N - 1) / 2) → Bool :=
  fun b => decide (b.1 = PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ))

private lemma act_empty {N : ℕ} (hN : 2 ≤ N) (π : Equiv.Perm (Fin N)) :
    act hN π (fun _ => false) = fun _ => false := by
  funext b; rfl

private lemma act_oneEdge {N : ℕ} (hN : 2 ≤ N) (π : Equiv.Perm (Fin N))
    (i j : Fin N) (hij : i ≠ j) :
    act hN π (oneEdge i j) = oneEdge (π i) (π j) := by
  funext b
  dsimp only [act, oneEdge]
  have hne1 : (π⁻¹ (p1 hN b) : ℕ) ≠ (π⁻¹ (p2 hN b) : ℕ) := fun h =>
    ne_of_lt (p1_lt_p2 hN b) (congrArg Fin.val (π⁻¹.injective (Fin.ext h)))
  have hne2 : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  have hne3 : (p1 hN b : ℕ) ≠ (p2 hN b : ℕ) := ne_of_lt (p1_lt_p2 hN b)
  have hne4 : (π i : ℕ) ≠ (π j : ℕ) := fun h => hij (π.injective (Fin.ext h))
  rw [← pairIdx_p1_p2 hN b]
  simp only [decide_eq_decide]
  rw [pairIdx_eq_iff hne1 hne2, pairIdx_eq_iff hne3 hne4]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      exact ⟨congrArg Fin.val (by simpa using congrArg π (Fin.ext h1)),
             congrArg Fin.val (by simpa using congrArg π (Fin.ext h2))⟩
    · right
      exact ⟨congrArg Fin.val (by simpa using congrArg π (Fin.ext h1)),
             congrArg Fin.val (by simpa using congrArg π (Fin.ext h2))⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      exact ⟨congrArg Fin.val (by simpa using congrArg (⇑π⁻¹) (Fin.ext h1)),
             congrArg Fin.val (by simpa using congrArg (⇑π⁻¹) (Fin.ext h2))⟩
    · right
      exact ⟨congrArg Fin.val (by simpa using congrArg (⇑π⁻¹) (Fin.ext h1)),
             congrArg Fin.val (by simpa using congrArg (⇑π⁻¹) (Fin.ext h2))⟩

private def verts {N : ℕ} : List (Fin N × Fin N) → List (Fin N)
  | [] => []
  | (a, b) :: rest => a :: b :: verts rest

private lemma verts_length {N : ℕ} (L : List (Fin N × Fin N)) :
    (verts L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [verts, ih]
    omega

private def permOf {N : ℕ} : (L : List (Fin N × Fin N)) → (Fin L.length → Bool) → Equiv.Perm (Fin N)
  | [], _ => 1
  | (a, b) :: rest, m =>
    let tail := permOf rest (fun i => m i.succ)
    if m 0 then Equiv.swap a b * tail else tail

private lemma permOf_false {N : ℕ} (L : List (Fin N × Fin N)) :
    permOf L (fun _ => false) = 1 := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [permOf, ih]

private lemma permOf_apply_of_not_mem {N : ℕ} (L : List (Fin N × Fin N))
    (m : Fin L.length → Bool) {v : Fin N} (hv : v ∉ verts L) :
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

private lemma swap_comm_permOf {N : ℕ} (L : List (Fin N × Fin N))
    (m : Fin L.length → Bool) {a b : Fin N} (ha : a ∉ verts L) (hb : b ∉ verts L) :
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

private lemma permOf_mul {N : ℕ} (L : List (Fin N × Fin N)) (hnd : (verts L).Nodup)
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

private lemma permOf_mul_self {N : ℕ} (L : List (Fin N × Fin N)) (hnd : (verts L).Nodup)
    (m : Fin L.length → Bool) :
    permOf L m * permOf L m = 1 := by
  rw [permOf_mul L hnd m m]
  have h : (fun i => xor (m i) (m i)) = fun _ => false := by funext i; simp
  rw [h, permOf_false]

private lemma permOf_inv {N : ℕ} (L : List (Fin N × Fin N)) (hnd : (verts L).Nodup)
    (m : Fin L.length → Bool) :
    (permOf L m)⁻¹ = permOf L m := by
  symm
  exact eq_inv_of_mul_eq_one_left (permOf_mul_self L hnd m)

private lemma permOf_comm {N : ℕ} (L : List (Fin N × Fin N)) (hnd : (verts L).Nodup)
    (m1 m2 : Fin L.length → Bool) :
    permOf L m1 * permOf L m2 = permOf L m2 * permOf L m1 := by
  rw [permOf_mul L hnd, permOf_mul L hnd]
  congr 1; funext i; exact Bool.xor_comm _ _

private def Indep {N : ℕ} (H : Subgroup (Equiv.Perm (Fin N))) (L : List (Fin N × Fin N)) : Prop :=
  ∀ m : Fin L.length → Bool, (∃ i, m i = true) → permOf L m ∉ H

private lemma exists_maximal_indep {N : ℕ} (H : Subgroup (Equiv.Perm (Fin N)))
    (L : List (Fin N × Fin N)) (hnd : (verts L).Nodup) (hind : Indep H L) :
    ∃ L' : List (Fin N × Fin N), (verts L').Nodup ∧ Indep H L' ∧
      ∀ x y : Fin N, x ≠ y → x ∉ verts L' → y ∉ verts L' →
        ∃ m : Fin L'.length → Bool, Equiv.swap x y * permOf L' m ∈ H := by
  have hlen : (verts L).length ≤ N := by
    have := hnd.length_le_card
    simpa using this
  generalize hk : N - (verts L).length = k
  induction k using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    by_cases hex : ∃ x y : Fin N, x ≠ y ∧ x ∉ verts L ∧ y ∉ verts L ∧ Indep H ((x, y) :: L)
    · rcases hex with ⟨x, y, hxy, hx, hy, hind'⟩
      have hnd' : (verts ((x, y) :: L)).Nodup := by
        simp [verts, List.nodup_cons, hxy, hx, hy, hnd]
      have hlen' : (verts ((x, y) :: L)).length ≤ N := by
        have := hnd'.length_le_card
        simpa using this
      have hlt : N - (verts ((x, y) :: L)).length < k := by
        simp [verts] at hlen' ⊢
        omega
      exact ih (N - (verts ((x, y) :: L)).length) hlt ((x, y) :: L) hnd' hind' hlen' rfl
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

private lemma indep_card_le {N M : ℕ} (H : Subgroup (Equiv.Perm (Fin N)))
    (f : Equiv.Perm (Fin N) → Fin M)
    (hf : ∀ π₁ π₂, f π₁ = f π₂ → π₁ * π₂⁻¹ ∈ H)
    (L : List (Fin N × Fin N)) (hnd : (verts L).Nodup) (hind : Indep H L) :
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

private def c3 {N : ℕ} (u v w : Fin N) : Equiv.Perm (Fin N) :=
  Equiv.swap u v * Equiv.swap v w * Equiv.swap u v * Equiv.swap v w

private lemma c3_mem_of_maximal {N : ℕ} (H : Subgroup (Equiv.Perm (Fin N)))
    (L : List (Fin N × Fin N)) (hnd : (verts L).Nodup)
    (hmax : ∀ x y : Fin N, x ≠ y → x ∉ verts L → y ∉ verts L →
      ∃ m : Fin L.length → Bool, Equiv.swap x y * permOf L m ∈ H)
    {u v w : Fin N} (huv : u ≠ v) (hvw : v ≠ w)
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

private lemma c3_apply_left {N : ℕ} {u v w : Fin N} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    c3 u v w u = w := by
  dsimp only [c3]
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv huw,
        Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm, Equiv.swap_apply_left]

private lemma c3_apply_other {N : ℕ} {u v w x : Fin N}
    (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w) :
    c3 u v w x = x := by
  dsimp only [c3]
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxu hxv,
        Equiv.swap_apply_of_ne_of_ne hxv hxw]

private lemma share_one_trans {N : ℕ} (H : Subgroup (Equiv.Perm (Fin N)))
    (R : Finset (Fin N)) (hcard : 4 ≤ (Finset.univ \ R).card)
    (hc3 : ∀ u v w : Fin N, u ≠ v → v ≠ w → u ∉ R → v ∉ R → w ∉ R → c3 u v w ∈ H)
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (_ha : a ∉ R) (hb : b ∉ R) (hc : c ∉ R) :
    ∃ π ∈ H, π a = a ∧ π b = c := by
  have hex : ((Finset.univ \ R) \ {a, b, c}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : Finset.univ \ R ⊆ {a, b, c} := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hc1 : (Finset.univ \ R).card ≤ ({a, b, c} : Finset (Fin N)).card :=
      Finset.card_le_card hsub
    have hc2 : ({a, b, c} : Finset (Fin N)).card ≤ 3 := by
      calc ({a, b, c} : Finset (Fin N)).card
          ≤ ({b, c} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c} : Finset (Fin N)).card + 1 + 1 := by
            have := Finset.card_insert_le b {c}; omega
        _ = 3 := by simp
    omega
  rcases hex with ⟨t, ht⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨htR, hta, htb, htc⟩
  refine ⟨c3 b t c, hc3 b t c (Ne.symm htb) htc hb htR hc, ?_, ?_⟩
  · exact c3_apply_other hab (Ne.symm hta) hac
  · exact c3_apply_left (Ne.symm htb) hbc htc

private lemma edge_trans {N : ℕ} (H : Subgroup (Equiv.Perm (Fin N)))
    (R : Finset (Fin N)) (hcard : 4 ≤ (Finset.univ \ R).card)
    (hc3 : ∀ u v w : Fin N, u ≠ v → v ≠ w → u ∉ R → v ∉ R → w ∉ R → c3 u v w ∈ H)
    {a b c d : Fin N} (hab : a ≠ b) (hcd : c ≠ d)
    (ha : a ∉ R) (hb : b ∉ R) (hc : c ∉ R) (hd : d ∉ R) :
    ∃ π ∈ H, (π a = c ∧ π b = d) ∨ (π a = d ∧ π b = c) := by
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd; exact ⟨1, H.one_mem, Or.inl ⟨rfl, rfl⟩⟩
    · rcases share_one_trans H R hcard hc3 hab hcd hbd ha hb hd with ⟨π, hπ, h1, h2⟩
      exact ⟨π, hπ, Or.inl ⟨h1, h2⟩⟩
  · by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc; exact ⟨1, H.one_mem, Or.inr ⟨rfl, rfl⟩⟩
      · rcases share_one_trans H R hcard hc3 hab hcd.symm hbc ha hb hc with ⟨π, hπ, h1, h2⟩
        exact ⟨π, hπ, Or.inr ⟨h1, h2⟩⟩
    · by_cases hbc : b = c
      · subst hbc
        rcases share_one_trans H R hcard hc3 hab.symm hcd had hb ha hd with ⟨π, hπ, h1, h2⟩
        exact ⟨π, hπ, Or.inr ⟨h2, h1⟩⟩
      · by_cases hbd : b = d
        · subst hbd
          rcases share_one_trans H R hcard hc3 hab.symm hcd.symm hac hb ha hc with ⟨π, hπ, h1, h2⟩
          exact ⟨π, hπ, Or.inl ⟨h2, h1⟩⟩
        · rcases share_one_trans H R hcard hc3 hab.symm hbc hac hb ha hc with ⟨π1, hπ1, h1b, h1a⟩
          rcases share_one_trans H R hcard hc3 (Ne.symm hbc) hcd hbd hc hb hd with ⟨π2, hπ2, h2c, h2b⟩
          refine ⟨π2 * π1, H.mul_mem hπ2 hπ1, Or.inl ⟨?_, ?_⟩⟩
          · simp [Equiv.Perm.mul_apply, h1a, h2c]
          · simp [Equiv.Perm.mul_apply, h1b, h2b]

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
    have hlt : i < (stepGate x g).length := by
      simp [stepGate]; omega
    rw [ih (stepGate x g) hlt]
    simp [stepGate, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma wires_length (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length :=
  foldl_step_length C.gates x

private lemma wires_getD_input (C : PEqualNP.CircuitLowerBounds.Circuit) (x : List Bool)
    (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  foldl_step_getD_lt C.gates x i hi

private lemma wires_gate_eq (C : PEqualNP.CircuitLowerBounds.Circuit) (x1 x2 : List Bool)
    (hlen : x1.length = x2.length) (j : ℕ) (hj : j < C.gates.length)
    (hin : ∀ u ∈ (C.gates[j]).inputs, u < x1.length + j →
      (C.wires x1).getD u false = (C.wires x2).getD u false) :
    (C.wires x1).getD (x1.length + j) false = (C.wires x2).getD (x2.length + j) false := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := (List.take_append_drop j C.gates).symm
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    exact h1
  set pre := C.gates.take j
  set g := C.gates[j]
  set post := C.gates.drop (j + 1)
  have hpre_len : pre.length = j := List.length_take_of_le (le_of_lt hj)
  set w1 := pre.foldl stepGate x1
  set w2 := pre.foldl stepGate x2
  have hw1_len : w1.length = x1.length + j := by rw [foldl_step_length, hpre_len]
  have hw2_len : w2.length = x2.length + j := by rw [foldl_step_length, hpre_len]
  have hwires1 : C.wires x1 = post.foldl stepGate (stepGate w1 g) := by
    change C.gates.foldl stepGate x1 = post.foldl stepGate (stepGate w1 g)
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hwires2 : C.wires x2 = post.foldl stepGate (stepGate w2 g) := by
    change C.gates.foldl stepGate x2 = post.foldl stepGate (stepGate w2 g)
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have h1_at : (C.wires x1).getD (x1.length + j) false =
      g.op.eval (g.inputs.map fun u => w1.getD u false) := by
    rw [hwires1, foldl_step_getD_lt post (stepGate w1 g) (x1.length + j) (by
      simp [stepGate, hw1_len])]
    simp [stepGate, List.getD_eq_getElem?_getD, hw1_len]
  have h2_at : (C.wires x2).getD (x2.length + j) false =
      g.op.eval (g.inputs.map fun u => w2.getD u false) := by
    rw [hwires2, foldl_step_getD_lt post (stepGate w2 g) (x2.length + j) (by
      simp [stepGate, hw2_len])]
    simp [stepGate, List.getD_eq_getElem?_getD, hw2_len]
  rw [h1_at, h2_at]
  congr 1
  apply List.map_congr_left
  intro u hu
  by_cases hlt : u < x1.length + j
  · have hu1 : (C.wires x1).getD u false = w1.getD u false := by
      rw [hwires1, foldl_step_getD_lt post (stepGate w1 g) u (by simp [stepGate, hw1_len]; omega)]
      simp [stepGate, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : u < w1.length)]
    have hu2 : (C.wires x2).getD u false = w2.getD u false := by
      rw [hwires2, foldl_step_getD_lt post (stepGate w2 g) u (by simp [stepGate, hw2_len]; omega)]
      simp [stepGate, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : u < w2.length)]
    rw [← hu1, ← hu2]
    exact hin u hu hlt
  · have hge1 : w1.length ≤ u := by omega
    have hge2 : w2.length ≤ u := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

private lemma card_sdiff_ge_four {N : ℕ} (U : Finset (Fin N)) (hU : U.card + 4 ≤ N) :
    4 ≤ (Finset.univ \ U).card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  omega

private lemma exists_two_outside {N : ℕ} (U : Finset (Fin N)) (hU : U.card + 4 ≤ N) :
    ∃ a b : Fin N, a ≠ b ∧ a ∉ U ∧ b ∉ U := by
  have hc : 2 ≤ (Finset.univ \ U).card := by
    have := card_sdiff_ge_four U hU; omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ U).card) with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, b, hab, (Finset.mem_sdiff.mp ha).2, (Finset.mem_sdiff.mp hb).2⟩

private lemma exists_three_outside {N : ℕ} (U : Finset (Fin N)) (hU : U.card + 4 ≤ N) :
    ∃ a b c : Fin N, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∉ U ∧ b ∉ U ∧ c ∉ U := by
  have hc := card_sdiff_ge_four U hU
  rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ \ U).card) with ⟨a, ha⟩
  have hc1 : 1 < ((Finset.univ \ U).erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  rcases Finset.one_lt_card.mp hc1 with ⟨b, hb, c, hc', hbc⟩
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hca : c ≠ a := (Finset.mem_erase.mp hc').1
  exact ⟨a, b, c, hba.symm, hca.symm, hbc,
    (Finset.mem_sdiff.mp ha).2,
    (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb).2).2,
    (Finset.mem_sdiff.mp (Finset.mem_erase.mp hc').2).2⟩

end PEqualNP.Outside.L_meta_171415

theorem PEqualNP.Outside.L_meta_171415 : ∀ (N : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  let n := N * (N - 1) / 2
  let edge := fun (y : Fin n → Bool) (i j : Fin N) => (List.ofFn y).getD (PEqualNP.UniformTemplate.pairIdx (i : ℕ) (j : ℕ)) false
  2 ≤ N → PEqualNP.MetaComplexity.FanInTwo C →
  (∀ π : Equiv.Perm (Fin N), ∀ w : ℕ, w < n + C.gates.length → ∃ w' : ℕ, w' < n + C.gates.length ∧
    ∀ y z : Fin n → Bool, (∀ i j : Fin N, i ≠ j → edge z (π i) (π j) = edge y i j) →
      (C.wires (List.ofFn y)).getD w' false = (C.wires (List.ofFn z)).getD w false) →
  (∀ y : Fin n → Bool, C.eval (List.ofFn y) = decide (∃ b : Fin n, y b = true)) →
  (2 : ℝ) ^ (((N : ℝ) - 4) / 6) < (C.size : ℝ) + (n : ℝ) := by
  intro N C n edge hN hFan hSym hEval
  by_contra hle
  push Not at hle
  by_cases hN4 : N < 4
  · have hexp : ((N : ℝ) - 4) / 6 < 0 := by
      have hNr : (N : ℝ) < 4 := by exact_mod_cast hN4
      linarith
    have hpow : (2 : ℝ) ^ (((N : ℝ) - 4) / 6) < 1 := by
      calc (2 : ℝ) ^ (((N : ℝ) - 4) / 6) < (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
        _ = 1 := Real.rpow_zero 2
    have hn1 : 1 ≤ n := by
      dsimp only [n]
      interval_cases N <;> decide
    have hge1 : (1 : ℝ) ≤ (C.size : ℝ) + (n : ℝ) := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hcs : (0 : ℝ) ≤ (C.size : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  · push Not at hN4
    set M := n + C.gates.length
    have hMr : (M : ℝ) ≤ (2 : ℝ) ^ (((N : ℝ) - 4) / 6) := by
      have hMeq : (M : ℝ) = (C.size : ℝ) + (n : ℝ) := by
        dsimp only [M, PEqualNP.CircuitLowerBounds.Circuit.size]
        push_cast; ring
      linarith
    let wireVal (w : ℕ) (y : Fin n → Bool) : Bool := (C.wires (List.ofFn y)).getD w false
    let emptyG : Fin n → Bool := fun _ => false
    let stab (w : ℕ) : Subgroup (Equiv.Perm (Fin N)) :=
      { carrier := { π | ∀ y : Fin n → Bool, wireVal w (PEqualNP.Outside.L_meta_171415.act hN π y) = wireVal w y }
        one_mem' := fun y => by simp [PEqualNP.Outside.L_meta_171415.act_one]
        mul_mem' := fun {a b} ha hb y => by
          rw [PEqualNP.Outside.L_meta_171415.act_mul, ha, hb]
        inv_mem' := fun {a} ha y => by
          have h1 := ha (PEqualNP.Outside.L_meta_171415.act hN a⁻¹ y)
          rw [← PEqualNP.Outside.L_meta_171415.act_mul, mul_inv_cancel,
              PEqualNP.Outside.L_meta_171415.act_one] at h1
          exact h1.symm }
    have hsupport : ∀ w : ℕ, w < M → ∃ R : Finset (Fin N), 3 * R.card + 4 ≤ N ∧
        (∀ a b c d : Fin N, a ≠ b → c ≠ d → a ∉ R → b ∉ R → c ∉ R → d ∉ R →
          wireVal w (PEqualNP.Outside.L_meta_171415.oneEdge a b) =
          wireVal w (PEqualNP.Outside.L_meta_171415.oneEdge c d)) := by
      intro w hw
      have hchoice : ∀ π : Equiv.Perm (Fin N), ∃ w' : Fin M,
          ∀ y : Fin n → Bool, wireVal w' y = wireVal w (PEqualNP.Outside.L_meta_171415.act hN π y) := by
        intro π
        rcases hSym π w hw with ⟨w', hw', hact⟩
        refine ⟨⟨w', hw'⟩, fun y => ?_⟩
        exact hact y (PEqualNP.Outside.L_meta_171415.act hN π y)
          (fun i j hij => PEqualNP.Outside.L_meta_171415.edge_act hN π y i j hij)
      classical
      let f : Equiv.Perm (Fin N) → Fin M := fun π => Classical.choose (hchoice π)
      have hf_spec : ∀ π y, wireVal (f π) y = wireVal w (PEqualNP.Outside.L_meta_171415.act hN π y) :=
        fun π => Classical.choose_spec (hchoice π)
      have hf_inj : ∀ π₁ π₂, f π₁ = f π₂ → π₁ * π₂⁻¹ ∈ stab w := by
        intro π₁ π₂ heq y
        have h1 := hf_spec π₁ (PEqualNP.Outside.L_meta_171415.act hN π₂⁻¹ y)
        have h2 := hf_spec π₂ (PEqualNP.Outside.L_meta_171415.act hN π₂⁻¹ y)
        rw [heq] at h1
        rw [← PEqualNP.Outside.L_meta_171415.act_mul, mul_inv_cancel,
            PEqualNP.Outside.L_meta_171415.act_one] at h2
        rw [PEqualNP.Outside.L_meta_171415.act_mul, ← h1, h2]
      have hind0 : PEqualNP.Outside.L_meta_171415.Indep (stab w) [] := by
        intro m ⟨i, _⟩; exact Fin.elim0 i
      rcases PEqualNP.Outside.L_meta_171415.exists_maximal_indep (stab w) []
        (by simp [PEqualNP.Outside.L_meta_171415.verts]) hind0 with ⟨L, hnd, hind, hmax⟩
      have hpow : 2 ^ L.length ≤ M :=
        PEqualNP.Outside.L_meta_171415.indep_card_le (stab w) f hf_inj L hnd hind
      have hlen_bound : 6 * L.length + 4 ≤ N := by
        have hr1 : (2 : ℝ) ^ (L.length : ℝ) ≤ (2 : ℝ) ^ (((N : ℝ) - 4) / 6) := by
          calc (2 : ℝ) ^ (L.length : ℝ) = ((2 ^ L.length : ℕ) : ℝ) := by
                rw [Real.rpow_natCast]; norm_cast
            _ ≤ (M : ℝ) := by exact_mod_cast hpow
            _ ≤ (2 : ℝ) ^ (((N : ℝ) - 4) / 6) := hMr
        have hr2 : (L.length : ℝ) ≤ ((N : ℝ) - 4) / 6 :=
          (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hr1
        have hr3 : ((6 * L.length + 4 : ℕ) : ℝ) ≤ (N : ℝ) := by
          push_cast; linarith
        exact_mod_cast hr3
      let R : Finset (Fin N) := (PEqualNP.Outside.L_meta_171415.verts L).toFinset
      have hRcard : R.card = 2 * L.length := by
        rw [List.toFinset_card_of_nodup hnd, PEqualNP.Outside.L_meta_171415.verts_length]
      have hRbound : 3 * R.card + 4 ≤ N := by omega
      refine ⟨R, hRbound, ?_⟩
      intro a b c d hab hcd ha hb hc hd
      have hcard4 : 4 ≤ (Finset.univ \ R).card :=
        PEqualNP.Outside.L_meta_171415.card_sdiff_ge_four R (by omega)
      have hc3 : ∀ u v t : Fin N, u ≠ v → v ≠ t → u ∉ R → v ∉ R → t ∉ R →
          PEqualNP.Outside.L_meta_171415.c3 u v t ∈ stab w := by
        intro u v t huv hvt hu hv ht
        exact PEqualNP.Outside.L_meta_171415.c3_mem_of_maximal (stab w) L hnd hmax huv hvt
          (by simpa [R] using hu) (by simpa [R] using hv) (by simpa [R] using ht)
      rcases PEqualNP.Outside.L_meta_171415.edge_trans (stab w) R hcard4 hc3 hab hcd ha hb hc hd with
        ⟨π, hπ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hact := hπ (PEqualNP.Outside.L_meta_171415.oneEdge a b)
        rw [PEqualNP.Outside.L_meta_171415.act_oneEdge hN π a b hab, h1, h2] at hact
        exact hact.symm
      · have hact := hπ (PEqualNP.Outside.L_meta_171415.oneEdge a b)
        rw [PEqualNP.Outside.L_meta_171415.act_oneEdge hN π a b hab, h1, h2] at hact
        have hsymE : PEqualNP.Outside.L_meta_171415.oneEdge d c =
            PEqualNP.Outside.L_meta_171415.oneEdge c d := by
          funext x; simp [PEqualNP.Outside.L_meta_171415.oneEdge, PEqualNP.Outside.L_meta_171415.pairIdx_symm]
        rw [hsymE] at hact
        exact hact.symm
    classical
    let Rof (w : ℕ) : Finset (Fin N) :=
      if hw : w < M then Classical.choose (hsupport w hw) else ∅
    have hRof_bound : ∀ w, w < M → 3 * (Rof w).card + 4 ≤ N := by
      intro w hw
      dsimp only [Rof]
      split_ifs
      exact (Classical.choose_spec (hsupport w hw)).1
    have hRof_const : ∀ w, w < M → ∀ a b c d : Fin N, a ≠ b → c ≠ d →
        a ∉ Rof w → b ∉ Rof w → c ∉ Rof w → d ∉ Rof w →
        wireVal w (PEqualNP.Outside.L_meta_171415.oneEdge a b) =
        wireVal w (PEqualNP.Outside.L_meta_171415.oneEdge c d) := by
      intro w hw
      dsimp only [Rof]
      split_ifs
      exact (Classical.choose_spec (hsupport w hw)).2
    let CoSmall (w : ℕ) : Prop :=
      ∀ a b : Fin N, a ≠ b → a ∉ Rof w → b ∉ Rof w →
        wireVal w (PEqualNP.Outside.L_meta_171415.oneEdge a b) ≠ wireVal w emptyG
    have hSmall_of_not_CoSmall : ∀ w, w < M → ¬ CoSmall w →
        ∀ a b : Fin N, a ≠ b → a ∉ Rof w → b ∉ Rof w →
          wireVal w (PEqualNP.Outside.L_meta_171415.oneEdge a b) = wireVal w emptyG := by
      intro w hw hnc a b hab ha hb
      unfold CoSmall at hnc
      push Not at hnc
      rcases hnc with ⟨c, d, hcd, hc, hd, heq⟩
      rw [hRof_const w hw a b c d hab hcd ha hb hc hd, heq]
    have hInput_small : ∀ w, w < n → ¬ CoSmall w := by
      intro w hw hco
      have hwM : w < M := by omega
      have hRb : (Rof w).card + 4 ≤ N := by have := hRof_bound w hwM; omega
      rcases PEqualNP.Outside.L_meta_171415.exists_three_outside (Rof w) hRb with
        ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
      have h1 := hco a b hab ha hb
      have h2 := hco a c hac ha hc
      have hval : ∀ y : Fin n → Bool, wireVal w y = y ⟨w, hw⟩ := by
        intro y
        dsimp only [wireVal]
        rw [PEqualNP.Outside.L_meta_171415.wires_getD_input C (List.ofFn y) w (by simp [hw])]
        exact PEqualNP.Outside.L_meta_171415.getD_ofFn_lt y w hw
      rw [hval, hval] at h1 h2
      simp only [emptyG, PEqualNP.Outside.L_meta_171415.oneEdge, ne_eq, decide_eq_false_iff_not,
        not_not] at h1 h2
      have heqp : PEqualNP.UniformTemplate.pairIdx (a : ℕ) (b : ℕ) =
          PEqualNP.UniformTemplate.pairIdx (a : ℕ) (c : ℕ) := by omega
      rcases (PEqualNP.Outside.L_meta_171415.pairIdx_eq_iff
        (fun h => hab (Fin.ext h)) (fun h => hac (Fin.ext h))).mp heqp with ⟨_, h2'⟩ | ⟨h1', _⟩
      · exact hbc (Fin.ext h2')
      · exact hac (Fin.ext h1')
    have hn_pos : 0 < n := by
      dsimp only [n]
      have := PEqualNP.Outside.L_meta_171415.two_mul_tri N
      have : 12 ≤ N * (N - 1) := by
        have : 3 ≤ N - 1 := by omega
        calc 12 = 4 * 3 := by norm_num
          _ ≤ N * (N - 1) := Nat.mul_le_mul hN4 this
      omega
    have hOut_lt : C.output < M := by
      by_contra hge
      push Not at hge
      have h1 := hEval (fun _ => true)
      have h2 : C.eval (List.ofFn (fun _ : Fin n => true)) = false := by
        dsimp only [PEqualNP.CircuitLowerBounds.Circuit.eval]
        have hlen : (C.wires (List.ofFn (fun _ : Fin n => true))).length = M := by
          rw [PEqualNP.Outside.L_meta_171415.wires_length]; simp [M]
        rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : (C.wires (List.ofFn (fun _ : Fin n => true))).length ≤ C.output)]
        rfl
      rw [h2] at h1
      simp at h1
      omega
    have hOut_co : CoSmall C.output := by
      intro a b hab _ _
      have h1 : wireVal C.output (PEqualNP.Outside.L_meta_171415.oneEdge a b) = true := by
        change C.eval (List.ofFn (PEqualNP.Outside.L_meta_171415.oneEdge a b)) = true
        rw [hEval]
        simp only [decide_eq_true_eq]
        refine ⟨⟨PEqualNP.UniformTemplate.pairIdx (a : ℕ) (b : ℕ),
          PEqualNP.Outside.L_meta_171415.pairIdx_lt hab⟩, ?_⟩
        simp [PEqualNP.Outside.L_meta_171415.oneEdge]
      have h2 : wireVal C.output emptyG = false := by
        change C.eval (List.ofFn emptyG) = false
        rw [hEval]
        simp [emptyG]
      rw [h1, h2]
      decide
    have hex_co : ∃ w, w < M ∧ CoSmall w := ⟨C.output, hOut_lt, hOut_co⟩
    let w := Nat.find hex_co
    have hw_spec : w < M ∧ CoSmall w := Nat.find_spec hex_co
    have hw_min : ∀ u < w, ¬ CoSmall u := fun u hu hco =>
      Nat.find_min hex_co hu ⟨by omega, hco⟩
    have hwn : n ≤ w := by
      by_contra hlt
      exact hInput_small w (by omega) hw_spec.2
    let j := w - n
    have hj : j < C.gates.length := by omega
    have hwj : w = n + j := by omega
    let g := C.gates[j]
    have hg_len : g.inputs.length ≤ 2 := (hFan g (List.getElem_mem hj)).2
    set l := g.inputs.filter (fun u => decide (u < w)) with hl_def
    let U : Finset (Fin N) :=
      Rof w ∪ l.foldr (fun u acc => Rof u ∪ acc) ∅
    have hU_card : U.card + 4 ≤ N := by
      have h3w := hRof_bound w hw_spec.1
      have hfilt_len : l.length ≤ 2 :=
        (List.length_filter_le _ _).trans hg_len
      have hfilt_lt : ∀ u ∈ l, u < M := by
        intro u hu
        rw [hl_def] at hu
        have := (List.mem_filter.mp hu).2
        simp only [decide_eq_true_eq] at this
        omega
      dsimp only [U]
      cases hl : l with
      | nil =>
        simp only [List.foldr_nil, Finset.union_empty]
        omega
      | cons u1 tl1 =>
        cases hl1 : tl1 with
        | nil =>
          subst hl1
          have h3u1 := hRof_bound u1 (hfilt_lt u1 (by simp [hl]))
          have hle : (Rof w ∪ (Rof u1 ∪ ∅)).card ≤ (Rof w).card + (Rof u1).card := by
            simpa using Finset.card_union_le (Rof w) (Rof u1)
          simp only [List.foldr_cons, List.foldr_nil]
          omega
        | cons u2 tl2 =>
          cases hl2 : tl2 with
          | nil =>
            subst hl1 hl2
            have h3u1 := hRof_bound u1 (hfilt_lt u1 (by simp [hl]))
            have h3u2 := hRof_bound u2 (hfilt_lt u2 (by simp [hl]))
            have hle : (Rof w ∪ (Rof u1 ∪ (Rof u2 ∪ ∅))).card ≤
                (Rof w).card + (Rof u1).card + (Rof u2).card := by
              simp only [Finset.union_empty]
              calc (Rof w ∪ (Rof u1 ∪ Rof u2)).card
                  ≤ (Rof w).card + (Rof u1 ∪ Rof u2).card := Finset.card_union_le _ _
                _ ≤ (Rof w).card + ((Rof u1).card + (Rof u2).card) :=
                    Nat.add_le_add_left (Finset.card_union_le _ _) _
                _ = (Rof w).card + (Rof u1).card + (Rof u2).card := by omega
            simp only [List.foldr_cons, List.foldr_nil]
            omega
          | cons _ _ =>
            subst hl1 hl2
            rw [hl] at hfilt_len
            simp at hfilt_len
    rcases PEqualNP.Outside.L_meta_171415.exists_two_outside U hU_card with ⟨a, b, hab, haU, hbU⟩
    have haRw : a ∉ Rof w := fun h => haU (Finset.mem_union_left _ h)
    have hbRw : b ∉ Rof w := fun h => hbU (Finset.mem_union_left _ h)
    have hfold_mem : ∀ (xs : List ℕ) (u : ℕ) (x : Fin N),
        u ∈ xs → x ∈ Rof u → x ∈ xs.foldr (fun v acc => Rof v ∪ acc) ∅ := by
      intro xs u x hu hx
      induction xs with
      | nil => cases hu
      | cons y ys ih =>
        simp only [List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp hu with rfl | hys
        · exact Or.inl hx
        · exact Or.inr (ih hys)
    have hweq : wireVal w (PEqualNP.Outside.L_meta_171415.oneEdge a b) = wireVal w emptyG := by
      dsimp only [wireVal]
      have hlen1 : (List.ofFn (PEqualNP.Outside.L_meta_171415.oneEdge a b)).length = n := by
        simp [n]
      have hlen2 : (List.ofFn emptyG).length = n := by simp [n]
      rw [hwj]
      have hres := PEqualNP.Outside.L_meta_171415.wires_gate_eq C
        (List.ofFn (PEqualNP.Outside.L_meta_171415.oneEdge a b))
        (List.ofFn emptyG) (by rw [hlen1, hlen2]) j hj (by
          intro u hu hult
          have hult' : u < w := by omega
          have hu_filt : u ∈ l := by
            rw [hl_def]; simp [g, hu, hult']
          have haRu : a ∉ Rof u := fun h =>
            haU (Finset.mem_union_right _ (hfold_mem _ u a hu_filt h))
          have hbRu : b ∉ Rof u := fun h =>
            hbU (Finset.mem_union_right _ (hfold_mem _ u b hu_filt h))
          exact hSmall_of_not_CoSmall u (by omega) (hw_min u hult') a b hab haRu hbRu)
      simpa [hlen1, hlen2] using hres
    exact hw_spec.2 a b hab haRw hbRw hweq
