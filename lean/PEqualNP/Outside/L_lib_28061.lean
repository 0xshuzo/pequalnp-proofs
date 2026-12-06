import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28061

def s (a b : Fin 3) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1
  else if (b.val + 1) % 3 = a.val then -1
  else 0

lemma s_antisymm (a b : Fin 3) : s a b = - s b a := by
  fin_cases a <;> fin_cases b <;> decide

lemma s_mod_two (a b : Fin 3) (h : a ≠ b) : s a b % 2 = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [s]

lemma s_four_cycle (a b c d : Fin 3)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    s a b + s b c + s c d + s d a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [s]

lemma fin3_ne_eq (a b d p : Fin 3)
    (hap : a ≠ p) (hbp : b ≠ p) (hdp : d ≠ p) (hab : a ≠ b) (hbd : b ≠ d) :
    a = d := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases p <;> simp_all

lemma sum_range_shift (f : ℕ → ℤ) (c : ℕ) (h : f c = f 0) :
    ∑ i ∈ Finset.range c, f (i + 1) = ∑ i ∈ Finset.range c, f i := by
  have h1 := Finset.sum_range_succ f c
  have h2 := Finset.sum_range_succ' f c
  linarith

lemma sum_range_mod_two (f : ℕ → ℤ) (n : ℕ) (h : ∀ i < n, f i % 2 = 1) :
    (∑ i ∈ Finset.range n, f i) % 2 = (n : ℤ) % 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : f k % 2 = 1 := h k (Nat.lt_succ_self k)
    have ih' : (∑ i ∈ Finset.range k, f i) % 2 = (k : ℤ) % 2 :=
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    push_cast
    omega

lemma layered_color_absurd (c r : ℕ) (v : ℕ → ℕ → Fin 3) (apex : Fin 3)
    (hodd : c % 2 = 1) (_hc : 3 ≤ c) (hr : 1 ≤ r)
    (hv_per : ∀ j i, v j (i + c) = v j i)
    (hv0 : ∀ i, v 0 i ≠ v 0 (i + 1))
    (hv_up_r : ∀ j i, j + 1 < r → v (j + 1) i ≠ v j (i + 1))
    (hv_up_l : ∀ j i, j + 1 < r → v (j + 1) (i + 1) ≠ v j i)
    (hv_apex : ∀ i, apex ≠ v (r - 1) i) : False := by
  by_cases hr1 : r = 1
  · subst hr1
    have h2 : ∀ i, v 0 (i + 2) = v 0 i := by
      intro i
      exact (fin3_ne_eq
        (v 0 i) (v 0 (i + 1)) (v 0 (i + 2)) apex
        (Ne.symm (hv_apex i))
        (Ne.symm (hv_apex (i + 1)))
        (Ne.symm (hv_apex (i + 2)))
        (hv0 i)
        (hv0 (i + 1))).symm
    have heven : ∀ k, v 0 (2 * k) = v 0 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hstep2 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hstep2, h2, ih]
    have hne := hv0 (2 * (c / 2))
    have hc_eq : 2 * (c / 2) + 1 = c := by omega
    rw [heven (c / 2), hc_eq] at hne
    have hvc : v 0 c = v 0 0 := by
      simpa using hv_per 0 0
    exact hne hvc.symm
  · have hr2 : 2 ≤ r := by omega
    let T : ℤ := ∑ i ∈ Finset.range c, s (v 0 i) (v 0 (i + 1))
    let Z : ℕ → ℤ := fun j => ∑ i ∈ Finset.range c,
      (s (v j i) (v (j + 1) (i + 1)) + s (v (j + 1) (i + 1)) (v j (i + 2)))
    have hT_odd : T % 2 = 1 := by
      have hm := sum_range_mod_two
        (fun i => s (v 0 i) (v 0 (i + 1))) c
        (fun i _ => s_mod_two _ _ (hv0 i))
      have hcmod : (c : ℤ) % 2 = 1 := by omega
      dsimp [T]
      omega
    have hZ0 : Z 0 = 2 * T := by
      have hterm : ∀ i,
          s (v 0 i) (v 1 (i + 1)) + s (v 1 (i + 1)) (v 0 (i + 2)) =
          s (v 0 i) (v 0 (i + 1)) + s (v 0 (i + 1)) (v 0 (i + 2)) := by
        intro i
        have hcyc := s_four_cycle
          (v 0 i) (v 0 (i + 1)) (v 0 (i + 2)) (v 1 (i + 1))
          (hv0 i)
          (hv0 (i + 1))
          (Ne.symm (hv_up_r 0 (i + 1) (by omega)))
          (hv_up_l 0 i (by omega))
        have ha1 := s_antisymm (v 0 i) (v 1 (i + 1))
        have ha2 := s_antisymm (v 1 (i + 1)) (v 0 (i + 2))
        linarith
      have hshift :
          ∑ i ∈ Finset.range c, s (v 0 (i + 1)) (v 0 (i + 2)) = T := by
        have hp : s (v 0 c) (v 0 (c + 1)) = s (v 0 0) (v 0 1) := by
          have h1 : v 0 c = v 0 0 := by simpa using hv_per 0 0
          have h2 : v 0 (c + 1) = v 0 1 := by simpa [Nat.add_comm] using hv_per 0 1
          rw [h1, h2]
        exact sum_range_shift (fun i => s (v 0 i) (v 0 (i + 1))) c hp
      dsimp [Z]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [hshift]
      dsimp [T]
      ring
    have hZ_step : ∀ j, j + 2 < r → Z (j + 1) = Z j := by
      intro j hj
      have hterm : ∀ i,
          s (v (j + 1) i) (v (j + 2) (i + 1)) + s (v (j + 2) (i + 1)) (v (j + 1) (i + 2)) =
          s (v j (i + 1)) (v (j + 1) (i + 2)) + s (v (j + 1) i) (v j (i + 1)) := by
        intro i
        have hcyc := s_four_cycle
          (v (j + 1) i) (v (j + 2) (i + 1)) (v (j + 1) (i + 2)) (v j (i + 1))
          (Ne.symm (hv_up_l (j + 1) i (by omega)))
          (hv_up_r (j + 1) (i + 1) (by omega))
          (hv_up_l j (i + 1) (by omega))
          (Ne.symm (hv_up_r j i (by omega)))
        have ha1 := s_antisymm (v j (i + 1)) (v (j + 1) (i + 2))
        have ha2 := s_antisymm (v (j + 1) i) (v j (i + 1))
        linarith
      have hshift1 :
          ∑ i ∈ Finset.range c, s (v j (i + 1)) (v (j + 1) (i + 2)) =
          ∑ i ∈ Finset.range c, s (v j i) (v (j + 1) (i + 1)) := by
        have hp : s (v j c) (v (j + 1) (c + 1)) = s (v j 0) (v (j + 1) 1) := by
          have h1 : v j c = v j 0 := by simpa using hv_per j 0
          have h2 : v (j + 1) (c + 1) = v (j + 1) 1 := by
            simpa [Nat.add_comm] using hv_per (j + 1) 1
          rw [h1, h2]
        exact sum_range_shift (fun i => s (v j i) (v (j + 1) (i + 1))) c hp
      have hshift2 :
          ∑ i ∈ Finset.range c, s (v (j + 1) (i + 1)) (v j (i + 2)) =
          ∑ i ∈ Finset.range c, s (v (j + 1) i) (v j (i + 1)) := by
        have hp : s (v (j + 1) c) (v j (c + 1)) = s (v (j + 1) 0) (v j 1) := by
          have h1 : v (j + 1) c = v (j + 1) 0 := by simpa using hv_per (j + 1) 0
          have h2 : v j (c + 1) = v j 1 := by simpa [Nat.add_comm] using hv_per j 1
          rw [h1, h2]
        exact sum_range_shift (fun i => s (v (j + 1) i) (v j (i + 1))) c hp
      dsimp [Z]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [hshift1, ← hshift2]
    have hZ_eq : ∀ j, j + 1 < r → Z j = Z 0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [hZ_step j (by omega), ih (by omega)]
    have hZ_top : Z (r - 2) = 0 := by
      set k := r - 2
      have hk1 : k + 1 = r - 1 := by omega
      have hkr : k + 1 < r := by omega
      have hterm : ∀ i,
          s (v k (i + 1)) (v (k + 1) (i + 2)) + s (v (k + 1) i) (v k (i + 1)) =
          s (v (k + 1) i) apex - s (v (k + 1) (i + 2)) apex := by
        intro i
        have hap1 : v (k + 1) i ≠ apex := by
          rw [hk1]; exact Ne.symm (hv_apex i)
        have hap2 : apex ≠ v (k + 1) (i + 2) := by
          rw [hk1]; exact hv_apex (i + 2)
        have hcyc := s_four_cycle
          (v (k + 1) i) apex (v (k + 1) (i + 2)) (v k (i + 1))
          hap1
          hap2
          (hv_up_l k (i + 1) hkr)
          (Ne.symm (hv_up_r k i hkr))
        have ha1 := s_antisymm (v k (i + 1)) (v (k + 1) (i + 2))
        have ha2 := s_antisymm (v (k + 1) i) (v k (i + 1))
        have ha3 := s_antisymm (v (k + 1) (i + 2)) apex
        linarith
      have hshift1 :
          ∑ i ∈ Finset.range c, s (v k (i + 1)) (v (k + 1) (i + 2)) =
          ∑ i ∈ Finset.range c, s (v k i) (v (k + 1) (i + 1)) := by
        have hp : s (v k c) (v (k + 1) (c + 1)) = s (v k 0) (v (k + 1) 1) := by
          have h1 : v k c = v k 0 := by simpa using hv_per k 0
          have h2 : v (k + 1) (c + 1) = v (k + 1) 1 := by
            simpa [Nat.add_comm] using hv_per (k + 1) 1
          rw [h1, h2]
        exact sum_range_shift (fun i => s (v k i) (v (k + 1) (i + 1))) c hp
      have hshift2 :
          ∑ i ∈ Finset.range c, s (v (k + 1) (i + 1)) (v k (i + 2)) =
          ∑ i ∈ Finset.range c, s (v (k + 1) i) (v k (i + 1)) := by
        have hp : s (v (k + 1) c) (v k (c + 1)) = s (v (k + 1) 0) (v k 1) := by
          have h1 : v (k + 1) c = v (k + 1) 0 := by simpa using hv_per (k + 1) 0
          have h2 : v k (c + 1) = v k 1 := by simpa [Nat.add_comm] using hv_per k 1
          rw [h1, h2]
        exact sum_range_shift (fun i => s (v (k + 1) i) (v k (i + 1))) c hp
      have hap_shift1 :
          ∑ i ∈ Finset.range c, s (v (k + 1) (i + 1)) apex =
          ∑ i ∈ Finset.range c, s (v (k + 1) i) apex := by
        have hp : s (v (k + 1) c) apex = s (v (k + 1) 0) apex := by
          have h1 : v (k + 1) c = v (k + 1) 0 := by simpa using hv_per (k + 1) 0
          rw [h1]
        exact sum_range_shift (fun i => s (v (k + 1) i) apex) c hp
      have hap_shift2 :
          ∑ i ∈ Finset.range c, s (v (k + 1) (i + 2)) apex =
          ∑ i ∈ Finset.range c, s (v (k + 1) (i + 1)) apex := by
        have hp : s (v (k + 1) (c + 1)) apex = s (v (k + 1) 1) apex := by
          have h1 : v (k + 1) (c + 1) = v (k + 1) 1 := by
            simpa [Nat.add_comm] using hv_per (k + 1) 1
          rw [h1]
        exact sum_range_shift (fun i => s (v (k + 1) (i + 1)) apex) c hp
      have hsum :
          ∑ i ∈ Finset.range c,
            (s (v k (i + 1)) (v (k + 1) (i + 2)) + s (v (k + 1) i) (v k (i + 1))) = 0 := by
        simp_rw [hterm, Finset.sum_sub_distrib]
        rw [hap_shift2, hap_shift1, sub_self]
      rw [Finset.sum_add_distrib, hshift1, ← hshift2, ← Finset.sum_add_distrib] at hsum
      exact hsum
    have hZ_r2 : Z (r - 2) = Z 0 := hZ_eq (r - 2) (by omega)
    omega

def any8 {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | [a] => p a
  | [a, b] => p a || p b
  | [a, b, c] => p a || p b || p c
  | [a, b, c, d] => p a || p b || p c || p d
  | [a, b, c, d, e] => p a || p b || p c || p d || p e
  | [a, b, c, d, e, f] => p a || p b || p c || p d || p e || p f
  | [a, b, c, d, e, f, g] => p a || p b || p c || p d || p e || p f || p g
  | a :: b :: c :: d :: e :: f :: g :: h :: l =>
      p a || p b || p c || p d || p e || p f || p g || p h || any8 p l

lemma any8_eq_any {α : Type} (p : α → Bool) : ∀ l : List α, any8 p l = l.any p
  | [] => rfl
  | [a] => by simp [any8]
  | [a, b] => by simp [any8]
  | [a, b, c] => by simp [any8, Bool.or_assoc]
  | [a, b, c, d] => by simp [any8, Bool.or_assoc]
  | [a, b, c, d, e] => by simp [any8, Bool.or_assoc]
  | [a, b, c, d, e, f] => by simp [any8, Bool.or_assoc]
  | [a, b, c, d, e, f, g] => by simp [any8, Bool.or_assoc]
  | a :: b :: c :: d :: e :: f :: g :: h :: l => by
      simp [any8, any8_eq_any p l, Bool.or_assoc]

def adj (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  any8 (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)) E

lemma col_ne_of_adj {E : List (ℕ × ℕ)} {col : ℕ → Fin 3}
    (hcol : ∀ e ∈ E, col e.1 ≠ col e.2) {u v : ℕ} (h : adj E u v = true) :
    col u ≠ col v := by
  simp only [adj, any8_eq_any, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hcol e he
  · exact Ne.symm (hcol e he)

def getN {α : Type} : List α → ℕ → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => getN xs n d

def vert (c : ℕ) (layers : List (List ℕ)) (j i : ℕ) : ℕ :=
  getN (getN layers j []) (i % c) 0

lemma vert_mod (c : ℕ) (layers : List (List ℕ)) (j i : ℕ) :
    vert c layers j i = vert c layers j (i % c) := by
  simp [vert]

lemma vert_succ_mod (c : ℕ) (layers : List (List ℕ)) (j i : ℕ) :
    vert c layers j (i + 1) = vert c layers j (i % c + 1) := by
  simp [vert, Nat.add_mod]

def checkLayer0 (E : List (ℕ × ℕ)) (c : ℕ) (layers : List (List ℕ)) : Bool :=
  (List.range c).all (fun i => adj E (vert c layers 0 i) (vert c layers 0 (i + 1)))

def checkUpR (E : List (ℕ × ℕ)) (c r : ℕ) (layers : List (List ℕ)) : Bool :=
  (List.range (r - 1)).all (fun j =>
    (List.range c).all (fun i => adj E (vert c layers (j + 1) i) (vert c layers j (i + 1))))

def checkUpL (E : List (ℕ × ℕ)) (c r : ℕ) (layers : List (List ℕ)) : Bool :=
  (List.range (r - 1)).all (fun j =>
    (List.range c).all (fun i => adj E (vert c layers (j + 1) (i + 1)) (vert c layers j i)))

def checkApex (E : List (ℕ × ℕ)) (c r : ℕ) (layers : List (List ℕ)) (ap : ℕ) : Bool :=
  (List.range c).all (fun i => adj E ap (vert c layers (r - 1) i))

def checkLayered (E : List (ℕ × ℕ)) (c r : ℕ) (layers : List (List ℕ)) (ap : ℕ) : Bool :=
  checkLayer0 E c layers && checkUpR E c r layers && checkUpL E c r layers && checkApex E c r layers ap

lemma layered_absurd_of_check (E : List (ℕ × ℕ)) (c r : ℕ) (layers : List (List ℕ)) (ap : ℕ)
    (hodd : c % 2 = 1) (hc : 3 ≤ c) (hr : 1 ≤ r)
    (hchk : checkLayered E c r layers ap = true)
    (col : ℕ → Fin 3) (hcol : ∀ e ∈ E, col e.1 ≠ col e.2) : False := by
  have hcpos : 0 < c := by omega
  simp only [checkLayered, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨h0, hur⟩, hul⟩, hap⟩
  refine layered_color_absurd c r (fun j i => col (vert c layers j i)) (col ap)
    hodd hc hr ?_ ?_ ?_ ?_ ?_
  · intro j i
    simp [vert, Nat.add_mod_right]
  · intro i
    simp only [checkLayer0, List.all_eq_true, List.mem_range] at h0
    have ha := h0 (i % c) (Nat.mod_lt i hcpos)
    rw [vert_mod c layers 0 i, vert_succ_mod c layers 0 i]
    exact col_ne_of_adj hcol ha
  · intro j i hj
    simp only [checkUpR, List.all_eq_true, List.mem_range] at hur
    have ha := hur j (by omega) (i % c) (Nat.mod_lt i hcpos)
    rw [vert_mod c layers (j + 1) i, vert_succ_mod c layers j i]
    exact col_ne_of_adj hcol ha
  · intro j i hj
    simp only [checkUpL, List.all_eq_true, List.mem_range] at hul
    have ha := hul j (by omega) (i % c) (Nat.mod_lt i hcpos)
    rw [vert_succ_mod c layers (j + 1) i, vert_mod c layers j i]
    exact col_ne_of_adj hcol ha
  · intro i
    simp only [checkApex, List.all_eq_true, List.mem_range] at hap
    have ha := hap (i % c) (Nat.mod_lt i hcpos)
    rw [vert_mod c layers (r - 1) i]
    exact col_ne_of_adj hcol ha

def layers75 : List (List ℕ) :=
  [ [55, 28, 79, 93, 92, 38, 8, 27, 71],
    [30, 51, 0, 18, 68, 37, 22, 91, 61],
    [15, 45, 58, 98, 69, 25, 49, 65, 17],
    [62, 83, 87, 36, 56, 41, 39, 64, 50],
    [24, 80, 42, 10, 46, 35, 3, 59, 9] ]

def layers86 : List (List ℕ) :=
  [ [20, 44, 96, 13, 77, 24, 26, 54, 60, 12, 2],
    [47, 43, 72, 89, 81, 19, 16, 66, 32, 94, 67],
    [4, 7, 11, 31, 40, 82, 57, 23, 97, 53, 34] ]

def layers20 : List (List ℕ) :=
  [ [85, 21, 5, 63, 99, 76, 33],
    [48, 73, 74, 1, 88, 6, 29],
    [84, 14, 95, 52, 90, 70, 78] ]

end PEqualNP.Outside.L_lib_28061

theorem PEqualNP.Outside.L_lib_28061 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 28), (0, 45), (0, 93), (0, 98), (1, 5), (1, 90), (1, 95), (1, 99), (2, 12), (2, 47), (2, 84), (2, 94), (3, 41), (3, 64), (3, 75), (4, 43), (4, 67), (4, 86), (5, 21), (5, 63), (5, 73), (6, 33), (6, 78), (6, 90), (6, 99), (7, 47), (7, 72), (7, 86), (8, 27), (8, 37), (8, 38), (8, 91), (9, 62), (9, 64), (9, 75), (10, 56), (10, 75), (10, 87), (11, 43), (11, 86), (11, 89), (12, 32), (12, 60), (12, 67), (13, 72), (13, 77), (13, 81), (13, 96), (14, 20), (14, 48), (14, 74), (15, 50), (15, 51), (15, 61), (15, 83), (16, 23), (16, 24), (16, 54), (16, 82), (17, 30), (17, 62), (17, 64), (17, 91), (18, 58), (18, 69), (18, 79), (18, 92), (19, 26), (19, 40), (19, 57), (19, 77), (20, 43), (20, 44), (20, 52), (20, 67), (20, 70), (20, 78), (20, 90), (20, 95), (21, 48), (21, 74), (21, 85), (22, 25), (22, 27), (22, 38), (22, 65), (23, 32), (23, 86), (24, 26), (24, 50), (24, 81), (24, 83), (25, 39), (25, 56), (25, 68), (26, 54), (26, 66), (27, 61), (27, 71), (28, 30), (28, 55), (28, 79), (29, 70), (29, 76), (29, 84), (29, 85), (30, 45), (30, 71), (31, 72), (31, 81), (31, 86), (32, 53), (32, 54), (33, 48), (33, 76), (33, 85), (34, 47), (34, 86), (34, 94), (35, 39), (35, 56), (35, 75), (36, 42), (36, 46), (36, 58), (36, 69), (37, 49), (37, 69), (37, 92), (38, 68), (38, 92), (39, 59), (39, 65), (40, 86), (40, 89), (41, 46), (41, 49), (41, 69), (42, 75), (42, 83), (43, 96), (44, 47), (44, 72), (44, 96), (45, 62), (45, 87), (46, 75), (48, 78), (49, 64), (49, 91), (50, 59), (50, 65), (51, 55), (51, 58), (51, 79), (52, 74), (52, 88), (53, 67), (53, 86), (54, 60), (55, 61), (55, 71), (56, 98), (57, 66), (57, 86), (58, 83), (59, 75), (60, 66), (60, 94), (61, 65), (62, 80), (63, 74), (63, 88), (63, 99), (66, 97), (68, 93), (68, 98), (70, 88), (71, 91), (73, 84), (73, 85), (73, 95), (75, 77), (75, 80), (76, 88), (76, 99), (77, 89), (79, 93), (80, 87), (81, 82), (82, 86), (86, 97), (87, 98), (89, 96), (92, 93), (94, 97)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  rintro ⟨col, hcol⟩
  have h75_77 : col 75 ≠ col 77 :=
    PEqualNP.Outside.L_lib_28061.col_ne_of_adj hcol (by subst hE; rfl)
  have h2_84 : col 2 ≠ col 84 :=
    PEqualNP.Outside.L_lib_28061.col_ne_of_adj hcol (by subst hE; rfl)
  have hchk75 : PEqualNP.Outside.L_lib_28061.checkLayered ((24, 75) :: E) 9 5
      PEqualNP.Outside.L_lib_28061.layers75 75 = true := by subst hE; rfl
  have hchk86 : PEqualNP.Outside.L_lib_28061.checkLayered ((2, 20) :: (24, 77) :: E) 11 3
      PEqualNP.Outside.L_lib_28061.layers86 86 = true := by subst hE; rfl
  have hchk20 : PEqualNP.Outside.L_lib_28061.checkLayered ((20, 84) :: E) 7 3
      PEqualNP.Outside.L_lib_28061.layers20 20 = true := by subst hE; rfl
  by_cases h24_75 : col 24 = col 75
  · have h24_77 : col 24 ≠ col 77 := fun h => h75_77 (h24_75.symm.trans h)
    by_cases h20_84 : col 20 = col 84
    · have h2_20 : col 2 ≠ col 20 := fun h => h2_84 (h.trans h20_84)
      have hcol86 : ∀ e ∈ (2, 20) :: (24, 77) :: E, col e.1 ≠ col e.2 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h2_20
        · rcases List.mem_cons.mp he with rfl | he
          · exact h24_77
          · exact hcol e he
      exact PEqualNP.Outside.L_lib_28061.layered_absurd_of_check ((2, 20) :: (24, 77) :: E) 11 3
        PEqualNP.Outside.L_lib_28061.layers86 86 (by decide) (by decide) (by decide) hchk86 col hcol86
    · have hcol20 : ∀ e ∈ (20, 84) :: E, col e.1 ≠ col e.2 := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h20_84
        · exact hcol e he
      exact PEqualNP.Outside.L_lib_28061.layered_absurd_of_check ((20, 84) :: E) 7 3
        PEqualNP.Outside.L_lib_28061.layers20 20 (by decide) (by decide) (by decide) hchk20 col hcol20
  · have hcol75 : ∀ e ∈ (24, 75) :: E, col e.1 ≠ col e.2 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact h24_75
      · exact hcol e he
    exact PEqualNP.Outside.L_lib_28061.layered_absurd_of_check ((24, 75) :: E) 9 5
      PEqualNP.Outside.L_lib_28061.layers75 75 (by decide) (by decide) (by decide) hchk75 col hcol75
