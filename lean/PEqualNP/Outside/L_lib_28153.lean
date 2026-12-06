import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28153

def LitTrue (p q : ℕ → ℕ) (n k : ℕ) : Prop :=
  if k < n then ∃ i, p i = k else ∃ j, q j = k - n

def Sat (p q : ℕ → ℕ) (n pos neg : ℕ) : Prop :=
  (∃ k, pos.testBit k = true ∧ LitTrue p q n k) ∨
  (∃ k, neg.testBit k = true ∧ ¬ LitTrue p q n k)

def SatAssign (p q : ℕ → ℕ) (n T F : ℕ) : Prop :=
  (∀ k, T.testBit k = true → LitTrue p q n k) ∧
  (∀ k, F.testBit k = true → ¬ LitTrue p q n k)

def isSingleton (m : ℕ) : Bool :=
  m == (1 <<< m.log2)

private theorem testBit_eq_of_isSingleton {m k : ℕ} (hm : isSingleton m = true)
    (hk : m.testBit k = true) : k = m.log2 := by
  simp only [isSingleton, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at hm
  rw [hm, Nat.testBit_two_pow] at hk
  simpa [eq_comm] using hk

def rupHints (db : List (ℕ × ℕ)) (T F : ℕ) : List ℕ → Bool
  | [] => false
  | h :: hs =>
    if h < db.length then
      let c := db.getD h (0, 0)
      let rp := c.1 ^^^ (c.1 &&& F)
      let rn := c.2 ^^^ (c.2 &&& T)
      if rp == 0 && rn == 0 then true
      else if rn == 0 && isSingleton rp then rupHints db (T ||| rp) F hs
      else if rp == 0 && isSingleton rn then rupHints db T (F ||| rn) hs
      else false
    else false

private theorem testBit_diff {a b k : ℕ} :
    (a ^^^ (a &&& b)).testBit k = (a.testBit k && !(b.testBit k)) := by
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit k <;> cases b.testBit k <;> rfl

private theorem diff_zero_elim {a b k : ℕ} (hzero : (a ^^^ (a &&& b)) = 0)
    (ha : a.testBit k = true) : b.testBit k = true := by
  have ht : (a ^^^ (a &&& b)).testBit k = false := by rw [hzero]; simp
  rw [testBit_diff, ha] at ht
  simpa using ht

theorem rupHints_sound (p q : ℕ → ℕ) (n : ℕ) (db : List (ℕ × ℕ))
    (hdb : ∀ c ∈ db, Sat p q n c.1 c.2) :
    ∀ hs T F, rupHints db T F hs = true → SatAssign p q n T F → False := by
  intro hs
  induction hs with
  | nil => intro T F h _; simp [rupHints] at h
  | cons h hs ih =>
    intro T F hr ⟨hT, hF⟩
    dsimp only [rupHints] at hr
    split at hr
    · rename_i hlt
      set c := db.getD h (0, 0)
      have hsat : Sat p q n c.1 c.2 := by
        dsimp only [c]
        rw [List.getD_eq_getElem _ _ hlt]
        exact hdb _ (List.getElem_mem hlt)
      set rp := c.1 ^^^ (c.1 &&& F)
      set rn := c.2 ^^^ (c.2 &&& T)
      split at hr
      · rename_i hzero
        simp only [Bool.and_eq_true, beq_iff_eq] at hzero
        rcases hsat with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
        · exact hF k (diff_zero_elim hzero.1 hk1) hk2
        · exact hk2 (hT k (diff_zero_elim hzero.2 hk1))
      · split at hr
        · rename_i hs1
          simp only [Bool.and_eq_true, beq_iff_eq] at hs1
          apply ih (T ||| rp) F hr
          refine ⟨fun k hk => ?_, hF⟩
          rw [Nat.testBit_or, Bool.or_eq_true] at hk
          rcases hk with hk | hk
          · exact hT k hk
          · have hkeq := testBit_eq_of_isSingleton hs1.2 hk
            rcases hsat with ⟨k', hk'1, hk'2⟩ | ⟨k', hk'1, hk'2⟩
            · have hk'F : F.testBit k' = false := by
                by_contra htf
                have htf' : F.testBit k' = true := by cases F.testBit k' <;> simp_all
                exact hF k' htf' hk'2
              have hrp : rp.testBit k' = true := by
                simp only [rp, testBit_diff, hk'1, hk'F, Bool.not_false, Bool.and_true]
              have hk'eq := testBit_eq_of_isSingleton hs1.2 hrp
              rw [hkeq, ← hk'eq]
              exact hk'2
            · exact False.elim (hk'2 (hT k' (diff_zero_elim hs1.1 hk'1)))
        · split at hr
          · rename_i hs2
            simp only [Bool.and_eq_true, beq_iff_eq] at hs2
            apply ih T (F ||| rn) hr
            refine ⟨hT, fun k hk => ?_⟩
            rw [Nat.testBit_or, Bool.or_eq_true] at hk
            rcases hk with hk | hk
            · exact hF k hk
            · have hkeq := testBit_eq_of_isSingleton hs2.2 hk
              rcases hsat with ⟨k', hk'1, hk'2⟩ | ⟨k', hk'1, hk'2⟩
              · exact False.elim (hF k' (diff_zero_elim hs2.1 hk'1) hk'2)
              · have hk'T : T.testBit k' = false := by
                  by_contra htt
                  have htt' : T.testBit k' = true := by cases T.testBit k' <;> simp_all
                  exact False.elim (hk'2 (hT k' htt'))
                have hrn : rn.testBit k' = true := by
                  simp only [rn, testBit_diff, hk'1, hk'T, Bool.not_false, Bool.and_true]
                have hk'eq := testBit_eq_of_isSingleton hs2.2 hrn
                rw [hkeq, ← hk'eq]
                exact hk'2
          · simp at hr
    · simp at hr

def checkSteps (db : List (ℕ × ℕ)) : List ((ℕ × ℕ) × List ℕ) → Bool
  | [] => true
  | ((p, n), hs) :: rest =>
    rupHints db n p hs && checkSteps (db ++ [(p, n)]) rest

theorem checkSteps_sound (p q : ℕ → ℕ) (n : ℕ) :
    ∀ steps db, (∀ c ∈ db, Sat p q n c.1 c.2) → checkSteps db steps = true →
      ∀ s ∈ steps, Sat p q n s.1.1 s.1.2 := by
  intro steps
  induction steps with
  | nil => intro db _ _ s hs; simp at hs
  | cons st rest ih =>
    intro db hdb hc s hs
    simp only [checkSteps, Bool.and_eq_true] at hc
    have hsat : Sat p q n st.1.1 st.1.2 := by
      by_contra hnot
      apply rupHints_sound p q n db hdb st.2 st.1.2 st.1.1 hc.1
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · by_contra hlit
        exact hnot (Or.inr ⟨k, hk, hlit⟩)
      · intro hlit
        exact hnot (Or.inl ⟨k, hk, hlit⟩)
    rcases List.mem_cons.1 hs with rfl | hs'
    · exact hsat
    · apply ih (db ++ [st.1]) _ hc.2 s hs'
      intro c hc'
      rcases List.mem_append.1 hc' with hc1 | hc2
      · exact hdb c hc1
      · simp only [List.mem_singleton] at hc2
        rw [hc2]
        exact hsat

def maskOf (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if y < n then 1 <<< y else 0) ||| maskOf n ys

def maskOfShift (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if y < n then 1 <<< (n + y) else 0) ||| maskOfShift n ys

private theorem maskOf_testBit {n y : ℕ} {L : List ℕ} (hy : y ∈ L) (hlt : y < n) :
    (maskOf n L).testBit y = true := by
  induction L with
  | nil => simp at hy
  | cons a ys ih =>
    rcases List.mem_cons.1 hy with rfl | hy'
    · simp [maskOf, hlt, Nat.testBit_or, Nat.shiftLeft_eq]
    · simp [maskOf, Nat.testBit_or, ih hy']

private theorem maskOfShift_testBit {n y : ℕ} {L : List ℕ} (hy : y ∈ L) (hlt : y < n) :
    (maskOfShift n L).testBit (n + y) = true := by
  induction L with
  | nil => simp at hy
  | cons a ys ih =>
    rcases List.mem_cons.1 hy with rfl | hy'
    · simp [maskOfShift, hlt, Nat.testBit_or, Nat.shiftLeft_eq]
    · simp [maskOfShift, Nat.testBit_or, ih hy']

def initClauses (N : List (List ℕ)) (u v : ℕ) : List (ℕ × ℕ) :=
  let n := N.length
  [(1 <<< u, 0), (1 <<< (n + v), 0)] ++
  ((List.range n).flatMap fun x =>
    [ (0, (1 <<< x) ||| (1 <<< (n + x))),
      (maskOf n (N.getD x []), 1 <<< x),
      (maskOfShift n (N.getD x []), 1 <<< (n + x)) ])

private theorem walk_lt (N : List (List ℕ)) (w : ℕ → ℕ) (hw : ∀ j, w (j + 1) ∈ N.getD (w j) [])
    (j : ℕ) : w j < N.length := by
  by_contra h
  have hmem := hw j
  rw [List.getD_eq_default _ _ (by omega)] at hmem
  simp at hmem

theorem initClauses_sound (N : List (List ℕ)) (u v : ℕ) (p q : ℕ → ℕ)
    (hp : p 0 = u) (hq : q 0 = v)
    (hs : ∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) []))
    (hd : ∀ i j : ℕ, p i ≠ q j) :
    ∀ c ∈ initClauses N u v, Sat p q N.length c.1 c.2 := by
  intro c hc
  have hpu : u < N.length := by rw [← hp]; exact walk_lt N p (fun i => (hs i).1) 0
  simp only [initClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range] at hc
  rcases hc with (rfl | rfl) | ⟨x, hx, hc⟩
  · refine Or.inl ⟨u, ?_, ?_⟩
    · simp [Nat.shiftLeft_eq]
    · simp [LitTrue, hpu]; exact ⟨0, hp⟩
  · refine Or.inl ⟨N.length + v, ?_, ?_⟩
    · simp [Nat.shiftLeft_eq]
    · simp [LitTrue, show ¬ (N.length + v < N.length) by omega]; exact ⟨0, hq⟩
  · rcases hc with rfl | rfl | rfl
    · by_cases hex : ∃ i, p i = x
      · refine Or.inr ⟨N.length + x, ?_, ?_⟩
        · simp [Nat.testBit_or, Nat.shiftLeft_eq]
        · simp only [LitTrue, show ¬ (N.length + x < N.length) by omega, ↓reduceIte,
            Nat.add_sub_cancel_left]
          intro ⟨j, hj⟩
          obtain ⟨i, hi⟩ := hex
          exact hd i j (hi.trans hj.symm)
      · refine Or.inr ⟨x, ?_, ?_⟩
        · simp [Nat.testBit_or, Nat.shiftLeft_eq]
        · simp [LitTrue, show x < N.length from hx, hex]
    · by_cases hex : ∃ i, p i = x
      · obtain ⟨i, hi⟩ := hex
        have hmem : p (i + 1) ∈ N.getD x [] := by rw [← hi]; exact (hs i).1
        have hlt : p (i + 1) < N.length := walk_lt N p (fun k => (hs k).1) (i + 1)
        refine Or.inl ⟨p (i + 1), maskOf_testBit hmem hlt, ?_⟩
        simp [LitTrue, hlt]
      · refine Or.inr ⟨x, ?_, ?_⟩
        · simp [Nat.shiftLeft_eq]
        · simp [LitTrue, show x < N.length from hx, hex]
    · by_cases hex : ∃ j, q j = x
      · obtain ⟨j, hj⟩ := hex
        have hmem : q (j + 1) ∈ N.getD x [] := by rw [← hj]; exact (hs j).2
        have hlt : q (j + 1) < N.length := walk_lt N q (fun k => (hs k).2) (j + 1)
        refine Or.inl ⟨N.length + q (j + 1), maskOfShift_testBit hmem hlt, ?_⟩
        simp [LitTrue, show ¬ (N.length + q (j + 1) < N.length) by omega]
      · refine Or.inr ⟨N.length + x, ?_, ?_⟩
        · simp [Nat.shiftLeft_eq]
        · simp [LitTrue, show ¬ (N.length + x < N.length) by omega, hex]

def hasEmpty (steps : List ((ℕ × ℕ) × List ℕ)) : Bool :=
  steps.any (fun s => s.1.1 == 0 && s.1.2 == 0)

theorem lrat_sound (N : List (List ℕ)) (u v : ℕ) (steps : List ((ℕ × ℕ) × List ℕ))
    (hc : checkSteps (initClauses N u v) steps = true)
    (he : hasEmpty steps = true) :
    ¬ (∃ p q : ℕ → ℕ, p 0 = u ∧ q 0 = v ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp, hq, hs, hd⟩
  have hsteps := checkSteps_sound p q N.length steps (initClauses N u v)
    (initClauses_sound N u v p q hp hq hs hd) hc
  simp only [hasEmpty, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨s, hs_mem, hs1, hs2⟩ := he
  have h00 := hsteps s hs_mem
  rw [hs1, hs2] at h00
  rcases h00 with ⟨k, hk, _⟩ | ⟨k, hk, _⟩ <;> simp at hk

def NN : List (List ℕ) := [[1, 8], [2, 11], [3, 10], [4, 12], [5, 12], [0, 6], [7, 14], [0, 8], [9, 16], [1, 10], [11, 18], [3, 12], [13, 20], [5, 14], [15, 22], [7, 8], [14, 17], [9, 18], [16, 19], [11, 20], [16, 21], [13, 22], [16, 23], [15, 16]]

def certSteps : List ((ℕ × ℕ) × List ℕ) := [((0, 16777216), [0, 2]), ((258, 0), [0, 3]), ((0, 16), [1, 14]), ((69256347648, 0), [1, 16]), ((1073741824, 536870912), [74, 19]), ((4294967296, 2147483648), [74, 25]), ((331776, 0), [76, 12, 36, 33, 9, 6, 75, 30, 27]), ((2768896, 0), [51, 57, 63, 80, 38, 39, 77, 42, 17]), ((274878431232, 140737488388096), [47, 73, 50, 57, 80, 38, 77, 78, 22, 23, 79, 48, 26]), ((9216, 8796093026306), [38, 39, 62, 61, 35, 37, 6, 11, 9]), ((9216, 8796093022210), [76, 83, 12, 36, 9, 6]), ((0, 184717953482752), [59, 71, 44, 82, 45, 68, 69, 67, 50, 41, 43, 78, 22, 79, 26, 28, 75, 5, 31, 32, 84]), ((9216, 149533581377536), [84, 75, 30, 26, 27, 79, 50, 49, 73]), ((2695168, 0), [57, 63, 80, 39]), ((4294967296, 549755813888), [79, 49]), ((2105344, 149533581377536), [59, 86, 32, 87, 50, 73, 88, 26, 28, 75, 31, 5]), ((1099511631872, 140737488355328), [76, 12, 36, 73, 88, 26, 28, 75, 5, 6, 31, 9, 32]), ((0, 184717953466368), [65, 59, 85, 89, 42, 17, 77, 38, 90, 50, 57, 80]), ((1118208, 0), [76, 12, 80, 36, 57, 60]), ((10551296, 0), [63, 69, 92, 38, 39, 77, 17, 78, 42, 44, 45, 22, 23, 79, 48, 26]), ((0, 175921860444160), [71, 65, 91, 93, 50, 73, 90, 58, 88, 38, 26, 28, 75, 5, 31, 32, 34, 35, 37, 6, 11, 9]), ((18726057410560, 17179869184), [61, 34, 58]), ((1099511627776, 140737488355328), [94, 73, 90, 64, 88, 38, 26, 28, 75, 5, 31, 32, 95, 35, 37, 6, 11, 9]), ((3328, 140737488355328), [76, 71, 96, 50, 69, 93, 66, 75, 6, 9, 12, 38, 77, 17, 78, 42, 44, 45, 22, 48, 23]), ((3072, 140737488355328), [76, 71, 96, 50, 69, 93, 66, 97, 26, 27, 79, 30, 6, 9, 12, 38, 77, 17, 78, 42, 22, 44]), ((0, 140738025226240), [71, 96, 50, 69, 93, 66, 17, 78, 42, 44, 45, 22, 23, 79, 48, 26]), ((0, 140737488355328), [71, 96, 50, 69, 93, 66, 41, 99, 77, 38, 40, 92, 62]), ((137438953472, 68719476736), [100, 38, 40, 62, 92, 50, 70, 64, 67]), ((277025390592, 137438953472), [22, 43, 78]), ((0, 70437463654400), [100, 101, 41, 38, 68, 70, 66, 50, 63, 92]), ((0, 618475290624), [76, 101, 41, 38, 12, 36, 47, 88, 26, 75, 5, 6, 9, 32, 31, 28, 50, 92, 72, 63, 69, 66]), ((0, 68719476736), [76, 38, 12, 36, 101, 103, 104, 46, 102, 79, 26, 75, 5, 6, 9, 32, 33, 31, 56, 28, 55, 52]), ((536870912, 0), [105, 77]), ((0, 32), [106, 17]), ((1073741824, 0), [106, 78]), ((0, 64), [108, 20]), ((274877911040, 0), [108, 76, 22, 79, 26, 75, 5, 12, 36, 6, 9, 32, 33, 31, 56, 28, 55, 52]), ((106496, 1048576), [72, 63, 69, 66]), ((274877915136, 0), [108, 105, 110, 22, 79, 26, 75, 5, 23, 48, 39, 62, 111, 50, 28, 31, 32, 95, 35, 37, 6, 11, 9]), ((36283883716608, 4294967296), [105, 26, 75, 5, 28, 64, 31, 32, 95, 35, 37, 6, 11, 9]), ((70643622084608, 0), [108, 107, 22, 23, 79, 26, 48, 112, 41, 42, 67, 45, 113, 50, 72, 69]), ((106496, 0), [111, 92, 39]), ((70368744177664, 0), [107, 105, 114, 44, 46, 42, 47, 88, 26, 75, 5, 115, 50, 51, 28, 29, 31, 54, 32, 56, 34, 35, 37, 6, 11, 9]), ((0, 4194304), [116, 68]), ((1099511627776, 0), [116, 100, 70]), ((0, 65536), [118, 50]), ((8192, 0), [117, 119, 66, 63, 92, 39]), ((0, 137438953472), [120, 41]), ((16384, 0), [120, 107, 42]), ((0, 274877906944), [122, 44]), ((32768, 0), [122, 117, 45]), ((2147483648, 0), [123, 108, 22]), ((4096, 0), [123, 110]), ((2199023255552, 0), [123, 118, 52]), ((0, 549755813888), [124, 47]), ((0, 128), [125, 23]), ((4294967296, 0), [125, 79]), ((0, 131072), [127, 53]), ((256, 0), [129, 124, 48]), ((0, 0), [132, 130, 26])]

theorem certOk : checkSteps (initClauses NN 0 4) certSteps = true ∧
    hasEmpty certSteps = true := by decide +kernel

end PEqualNP.Outside.L_lib_28153

theorem PEqualNP.Outside.L_lib_28153 : (
  let N : List (List ℕ) := [[1, 8], [2, 11], [3, 10], [4, 12], [5, 12], [0, 6], [7, 14], [0, 8], [9, 16], [1, 10], [11, 18], [3, 12], [13, 20], [5, 14], [15, 22], [7, 8], [14, 17], [9, 18], [16, 19], [11, 20], [16, 21], [13, 22], [16, 23], [15, 16]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) := by
  exact PEqualNP.Outside.L_lib_28153.lrat_sound _ 0 4 PEqualNP.Outside.L_lib_28153.certSteps PEqualNP.Outside.L_lib_28153.certOk.1 PEqualNP.Outside.L_lib_28153.certOk.2
