import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26637

def adj : List (List ℕ) :=
  [[1, 2, 4], [3, 4], [4, 5], [0, 2], [1, 2, 3, 5], [0, 1]]

def hasOut (mask : ℕ) (v : ℕ) : Bool :=
  (adj.getD v []).any (fun w => mask.testBit w)

def peelStep (mask : ℕ) : ℕ :=
  (List.range 6).foldl (fun acc v => if mask.testBit v && hasOut mask v then acc ||| (1 <<< v) else acc) 0

def peelN : ℕ → ℕ → ℕ
  | 0, mask => mask
  | k + 1, mask => peelN k (peelStep mask)

def validA (mask : ℕ) : Bool :=
  mask.testBit 3 && !mask.testBit 5 &&
  (List.range 6).all (fun v => !mask.testBit v || hasOut mask v)

def checkAll : Bool :=
  (List.range 64).all (fun a => !validA a || !((peelN 6 (63 ^^^ a)).testBit 5))

lemma checkAll_true : checkAll = true := by decide

lemma all_adj_lt : ∀ v < 6, ∀ w ∈ adj.getD v [], w < 6 := by decide

lemma testBit_peelStep (mask v : ℕ) (hv : v < 6) (hm : mask.testBit v = true)
    (ho : hasOut mask v = true) : (peelStep mask).testBit v = true := by
  have haux : ∀ (l : List ℕ) (acc : ℕ),
      (acc.testBit v = true ∨ (v ∈ l ∧ mask.testBit v = true ∧ hasOut mask v = true)) →
      (l.foldl (fun acc u => if mask.testBit u && hasOut mask u then acc ||| (1 <<< u) else acc) acc).testBit v = true := by
    intro l
    induction l with
    | nil =>
      intro acc h
      rcases h with h | ⟨h, _, _⟩
      · exact h
      · cases h
    | cons u rest ih =>
      intro acc h
      apply ih
      rcases h with h | ⟨hmem, hm', ho'⟩
      · left
        by_cases hcond : (mask.testBit u && hasOut mask u) = true
        · simp [hcond, Nat.testBit_or, h]
        · simp [hcond, h]
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · left
          simp [hm', ho', Nat.testBit_or, Nat.testBit_shiftLeft]
        · right
          exact ⟨hrest, hm', ho'⟩
  exact haux (List.range 6) 0 (Or.inr ⟨List.mem_range.mpr hv, hm, ho⟩)

lemma mem_peelN (B : ℕ → Prop) (hB_lt : ∀ v, B v → v < 6)
    (hB_out : ∀ v, B v → ∃ w, B w ∧ w ∈ adj.getD v []) :
    ∀ k mask, (∀ v, B v → mask.testBit v = true) →
      ∀ v, B v → (peelN k mask).testBit v = true := by
  intro k
  induction k with
  | zero => intro mask h v hv; exact h v hv
  | succ k ih =>
    intro mask h
    apply ih
    intro v hv
    apply testBit_peelStep mask v (hB_lt v hv) (h v hv)
    rcases hB_out v hv with ⟨w, hwB, hwadj⟩
    unfold hasOut
    exact List.any_eq_true.mpr ⟨w, hwadj, h w hwB⟩

noncomputable def walkMask (p : ℕ → ℕ) : ℕ :=
  open Classical in
  (List.range 6).foldl (fun acc v => if ∃ i, p i = v then acc ||| (1 <<< v) else acc) 0

lemma walkMask_lt (p : ℕ → ℕ) : walkMask p < 64 := by
  classical
  have haux : ∀ (l : List ℕ) (acc : ℕ), acc < 64 → (∀ u ∈ l, u < 6) →
      (l.foldl (fun acc u => if ∃ i, p i = u then acc ||| (1 <<< u) else acc) acc) < 64 := by
    intro l
    induction l with
    | nil => intro acc h _; exact h
    | cons u rest ih =>
      intro acc hacc hlt
      apply ih
      · dsimp only
        split_ifs
        · have hu : u < 6 := hlt u (by simp)
          have h1 : (1 <<< u) < 2 ^ 6 := by
            rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by omega) hu
          exact Nat.or_lt_two_pow (n := 6) hacc h1
        · exact hacc
      · intro w hw; exact hlt w (by simp [hw])
  exact haux (List.range 6) 0 (by omega) (fun u hu => List.mem_range.mp hu)

lemma testBit_walkMask (p : ℕ → ℕ) (v : ℕ) (hv : v < 6) :
    (walkMask p).testBit v = true ↔ ∃ i, p i = v := by
  classical
  have haux : ∀ (l : List ℕ) (acc : ℕ),
      ((l.foldl (fun acc u => if ∃ i, p i = u then acc ||| (1 <<< u) else acc) acc).testBit v = true) ↔
      (acc.testBit v = true ∨ (v ∈ l ∧ ∃ i, p i = v)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons u rest ih =>
      intro acc
      rw [List.foldl_cons, ih]
      by_cases hcond : ∃ i, p i = u
      · simp only [hcond, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          List.mem_cons]
        by_cases huv : v = u
        · subst huv
          simp [hcond]
        · have hne : ¬ (u ≤ v ∧ Nat.testBit 1 (v - u) = true) := by
            rintro ⟨hle, htb⟩
            have hpos : 0 < v - u := by omega
            cases hk : v - u with
            | zero => omega
            | succ m =>
              rw [hk, Nat.testBit_succ] at htb
              simp at htb
          simp [huv, hne]
      · simp only [hcond, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (h | ⟨hr, hex⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr hr, hex⟩
        · rintro (h | ⟨rfl | hr, hex⟩)
          · exact Or.inl h
          · exact absurd hex hcond
          · exact Or.inr ⟨hr, hex⟩
  have h := haux (List.range 6) 0
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, hv, true_and] at h
  exact h

lemma walk_lt (p : ℕ → ℕ) (hp0 : p 0 < 6) (hstep : ∀ i, p (i + 1) ∈ adj.getD (p i) []) :
    ∀ i, p i < 6 := by
  intro i
  induction i with
  | zero => exact hp0
  | succ i ih => exact all_adj_lt (p i) ih (p (i + 1)) (hstep i)

end PEqualNP.Outside.L_lib_26637

theorem PEqualNP.Outside.L_lib_26637 : (let N : List (List ℕ) := [[1, 2, 4], [3, 4], [4, 5], [0, 2], [1, 2, 3, 5], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hp_lt : ∀ i, p i < 6 :=
    PEqualNP.Outside.L_lib_26637.walk_lt p (by omega) (fun i => (hstep i).1)
  have hq_lt : ∀ i, q i < 6 :=
    PEqualNP.Outside.L_lib_26637.walk_lt q (by omega) (fun i => (hstep i).2)
  let a := PEqualNP.Outside.L_lib_26637.walkMask p
  have ha_lt : a < 64 := PEqualNP.Outside.L_lib_26637.walkMask_lt p
  have ha_valid : PEqualNP.Outside.L_lib_26637.validA a = true := by
    unfold PEqualNP.Outside.L_lib_26637.validA
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
      Bool.or_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (PEqualNP.Outside.L_lib_26637.testBit_walkMask p 3 (by omega)).mpr ⟨0, hp0⟩
    · cases h5 : a.testBit 5
      · rfl
      · exfalso
        rcases (PEqualNP.Outside.L_lib_26637.testBit_walkMask p 5 (by omega)).mp h5 with ⟨i, hi⟩
        exact hdisj i 0 (by omega)
    · intro v hv
      cases htv : a.testBit v
      · left; rfl
      · right
        rcases (PEqualNP.Outside.L_lib_26637.testBit_walkMask p v hv).mp htv with ⟨i, hi⟩
        unfold PEqualNP.Outside.L_lib_26637.hasOut
        refine List.any_eq_true.mpr ⟨p (i + 1), ?_, ?_⟩
        · have h1 := (hstep i).1
          rw [hi] at h1
          exact h1
        · exact (PEqualNP.Outside.L_lib_26637.testBit_walkMask p (p (i + 1)) (hp_lt (i + 1))).mpr ⟨i + 1, rfl⟩
  have h5_peel : (PEqualNP.Outside.L_lib_26637.peelN 6 (63 ^^^ a)).testBit 5 = true := by
    apply PEqualNP.Outside.L_lib_26637.mem_peelN (fun v => ∃ j, q j = v)
    · rintro v ⟨j, rfl⟩; exact hq_lt j
    · rintro v ⟨j, rfl⟩; exact ⟨q (j + 1), ⟨j + 1, rfl⟩, (hstep j).2⟩
    · rintro v ⟨j, rfl⟩
      rw [Nat.testBit_xor]
      have hv : q j < 6 := hq_lt j
      have h63 : (63 : ℕ).testBit (q j) = true := by
        have h : ∀ u < 6, (63 : ℕ).testBit u = true := by decide
        exact h (q j) hv
      have ha0 : a.testBit (q j) = false := by
        cases h : a.testBit (q j)
        · rfl
        · exfalso
          rcases (PEqualNP.Outside.L_lib_26637.testBit_walkMask p (q j) hv).mp h with ⟨i, hi⟩
          exact hdisj i j hi
      simp [h63, ha0]
    · exact ⟨0, hq0⟩
  have hchk := List.all_eq_true.mp PEqualNP.Outside.L_lib_26637.checkAll_true a (List.mem_range.mpr ha_lt)
  simp [ha_valid, h5_peel] at hchk
