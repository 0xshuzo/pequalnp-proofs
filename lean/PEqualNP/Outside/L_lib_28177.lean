import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28177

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

def NN : List (List ℕ) := [[1, 8], [2, 11], [3, 10], [4, 13], [5, 12], [0, 6], [7, 14], [0, 8], [9, 16], [1, 10], [11, 18], [3, 12], [13, 20], [5, 14], [15, 22], [7, 8], [14, 17], [9, 18], [16, 19], [11, 20], [16, 21], [13, 22], [16, 23], [15, 16]]

def certSteps : List ((ℕ × ℕ) × List ℕ) := [((0, 16777216), [0, 2]), ((258, 0), [0, 3]), ((0, 8), [1, 11]), ((137707388928, 0), [1, 13]), ((1073741824, 536870912), [74, 19]), ((4294967296, 2147483648), [74, 25]), ((4096, 2048), [76, 36]), ((1064960, 4096), [38, 39, 41, 42, 77, 17, 16]), ((2768896, 0), [76, 51, 57, 63, 81, 80, 33, 9, 6, 75, 30, 27]), ((329728, 0), [76, 33, 9, 6, 75, 30, 27]), ((274880528384, 140737488388096), [47, 73, 50, 57, 63, 83, 80, 38, 39, 41, 77, 16, 78, 22, 23, 79, 48, 26]), ((0, 184717953482752), [76, 59, 65, 71, 44, 84, 45, 68, 69, 67, 50, 41, 43, 78, 22, 79, 26, 28, 75, 5, 31, 32, 9, 6, 35, 80, 61, 39, 62]), ((4294967296, 549755813888), [79, 49]), ((1099511627776, 140737488486400), [76, 73, 86, 26, 28, 75, 29, 5, 54, 31, 56, 32, 34, 9, 35, 6]), ((0, 184717953466368), [65, 59, 85, 82, 87, 50, 57, 63, 83, 81, 80]), ((5242880, 4096), [38, 81, 39, 44, 45, 41, 77, 16, 78, 22, 23, 79, 48, 26]), ((10551296, 0), [63, 69, 89, 80, 83, 60, 57]), ((0, 175921860444160), [76, 71, 65, 88, 90, 50, 73, 58, 86, 26, 28, 75, 5, 31, 32, 34, 9, 35, 6]), ((1099511627776, 140737488355328), [76, 91, 73, 64, 86, 26, 28, 75, 5, 31, 32, 9, 6, 35, 61, 34, 58]), ((0, 140738025226240), [71, 92, 50, 69, 90, 66, 17, 78, 42, 44, 45, 22, 23, 79, 48, 26]), ((0, 140737488355328), [71, 92, 50, 69, 90, 66, 41, 77, 93, 16, 38, 40, 80, 62, 83, 60, 57]), ((4194304, 4294983680), [76, 26, 75, 5, 44, 45, 48, 23, 22, 78, 43, 77, 16, 38, 40, 80, 62, 60, 6, 9, 32, 33, 31, 57, 28, 50]), ((137975824384, 4294967296), [76, 26, 75, 5, 77, 16, 38, 40, 80, 62, 60, 6, 9, 32, 33, 31, 57, 28, 50]), ((550296879104, 4294967296), [94, 96, 41, 43, 66, 46, 70, 50, 63, 39, 80, 60, 83, 57]), ((551907491840, 4294967296), [94, 95, 97, 17, 78, 42, 22, 66, 46, 70, 50, 63, 39, 80, 60, 83, 57]), ((2195456, 0), [90, 72]), ((16384, 4295032832), [76, 26, 75, 5, 50, 51, 28, 29, 31, 54, 32, 56, 9, 34, 6, 35]), ((16384, 4294975488), [41, 42, 96, 17]), ((4194304, 4294967296), [26, 95, 100, 101, 66, 99, 47, 48, 98, 23]), ((2113536, 4294967296), [100, 101, 63, 39, 80, 60, 83, 57]), ((2170880, 0), [63, 39, 80, 60, 83, 57]), ((2105344, 4294967296), [76, 26, 75, 5, 104, 50, 28, 31, 32, 9, 6, 35, 80, 34, 39, 58, 62, 61]), ((2097152, 4294967296), [76, 102, 68, 26, 75, 5, 103, 44, 105, 41, 96, 67, 78, 22, 23, 48, 99, 50, 28, 64, 31, 32, 9, 6, 35, 34, 61, 58]), ((1099511627776, 4294967296), [76, 106, 65, 26, 75, 5, 28, 64, 31, 32, 9, 6, 35, 34, 61, 58]), ((0, 4294967296), [26, 102, 68, 107, 50, 69, 72, 47, 48, 46, 23, 22, 78, 96, 43]), ((0, 2147483648), [108, 79]), ((0, 549755813888), [108, 86]), ((68719476736, 8192), [109, 41, 77, 16, 17, 78, 42, 22, 44]), ((343597383680, 0), [109, 22, 78, 43, 16, 77]), ((68719542272, 0), [110, 111, 112, 104, 46, 66, 68]), ((65536, 0), [110, 109, 113, 38, 80, 83, 57, 60, 62, 63, 40, 41, 66, 68, 46, 22, 43, 78]), ((0, 1099511627776), [114, 50]), ((0, 70368744177664), [115, 94, 70]), ((0, 274877906944), [116, 110, 46]), ((0, 1073741824), [117, 109, 22]), ((68719476736, 0), [117, 112]), ((0, 536870912), [118, 78]), ((0, 4096), [119, 38]), ((0, 137438953472), [120, 117, 43]), ((0, 2048), [121, 80]), ((268435456, 0), [122, 77]), ((0, 35184372088832), [122, 116, 67]), ((17592186044416, 0), [122, 119, 40]), ((0, 16), [124, 14]), ((0, 0), [126, 125, 115, 64])]

theorem certOk : checkSteps (initClauses NN 0 3) certSteps = true ∧
    hasEmpty certSteps = true := by decide +kernel

end PEqualNP.Outside.L_lib_28177

theorem PEqualNP.Outside.L_lib_28177 : (
  let N : List (List ℕ) := [[1, 8], [2, 11], [3, 10], [4, 13], [5, 12], [0, 6], [7, 14], [0, 8], [9, 16], [1, 10], [11, 18], [3, 12], [13, 20], [5, 14], [15, 22], [7, 8], [14, 17], [9, 18], [16, 19], [11, 20], [16, 21], [13, 22], [16, 23], [15, 16]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) := by
  exact PEqualNP.Outside.L_lib_28177.lrat_sound _ 0 3 PEqualNP.Outside.L_lib_28177.certSteps PEqualNP.Outside.L_lib_28177.certOk.1 PEqualNP.Outside.L_lib_28177.certOk.2
