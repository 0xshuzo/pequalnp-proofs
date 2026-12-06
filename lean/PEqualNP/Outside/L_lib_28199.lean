import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28199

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

def NN : List (List ℕ) := [[1, 7, 12, 17], [3, 7, 8], [1, 3, 4, 5, 6], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18, 19], [15, 19, 20], [16, 20, 21], [0, 21], [2, 18], [2, 19], [2, 20], [2, 21], [0, 2, 5, 17, 20]]

def certSteps : List ((ℕ × ℕ) × List ℕ) := [((0, 4194304), [0, 2]), ((135298, 0), [0, 3]), ((0, 4), [1, 8]), ((511705088, 0), [1, 10]), ((8589934592, 268435456), [68, 22]), ((274877906944, 8589934592), [68, 37]), ((8796093022208, 274877906944), [68, 52]), ((262144, 131072), [70, 54]), ((524288, 262144), [70, 57]), ((1048576, 524288), [70, 60]), ((2097152, 1048576), [70, 63]), ((260096, 0), [33, 30, 27, 24, 69, 5, 6, 11, 12, 14, 15, 17, 18, 71, 20]), ((268628992, 0), [30, 27, 24, 69, 5, 6, 11, 12, 14, 15, 71, 17]), ((402813440, 0), [27, 24, 69, 5, 6, 11, 12, 71, 14]), ((503459840, 0), [71, 5, 69, 23, 24, 7, 26]), ((258048, 0), [79, 35, 72, 80, 32, 19, 81, 29, 16, 82, 11, 13, 26, 24, 69, 6]), ((2162688, 0), [78, 77, 76, 75, 48, 45, 42, 39, 83]), ((4297080832, 0), [78, 77, 76, 75, 42, 39, 84, 50, 73, 72, 19, 81, 29, 16, 82, 11, 13, 26, 24, 69, 6]), ((2113536, 0), [84, 50, 73, 72, 78, 77, 76, 75, 42, 39, 85, 32, 34, 80, 47]), ((2105344, 0), [84, 50, 73, 78, 77, 86, 45, 47, 34, 72, 19, 44, 31, 16, 76, 75, 39, 82, 11, 13, 26, 24, 69, 6]), ((2097152, 0), [78, 77, 76, 75, 84, 50, 73, 72, 86, 44, 45, 47, 34, 19, 31, 16, 87, 41, 28, 13, 71, 5, 7, 23, 25, 69, 38]), ((0, 8796093022208), [88, 65]), ((0, 274877906944), [89, 74]), ((0, 8589934592), [90, 73]), ((0, 268435456), [91, 72]), ((52646903808, 8388608), [25, 7]), ((262144, 68719484928), [90, 89, 44, 42, 59, 77, 62, 49, 46]), ((206158430208, 2147483648), [91, 90, 34, 31]), ((262144, 137438961664), [90, 89, 47, 49, 62, 77, 42, 45]), ((54962159616, 0), [92, 13, 93, 71]), ((59190018048, 0), [97, 16]), ((59055800320, 0), [92, 91, 98, 19]), ((17180131328, 8192), [91, 90, 41, 94, 96, 34, 95, 28, 99]), ((17179869184, 8192), [89, 91, 90, 41, 100, 76, 59, 77, 62, 49, 46, 34, 95, 28, 99]), ((7516327936, 0), [91, 92, 19, 16, 13, 71, 5, 7, 69, 23]), ((0, 137438961664), [90, 89, 49, 96, 62, 76, 77]), ((0, 68719484928), [103, 94, 76, 59, 77, 46, 62]), ((0, 8192), [91, 90, 41, 101, 38, 103, 34, 104, 95, 28, 102, 53, 75, 40, 56]), ((137438953472, 262144), [90, 91, 105, 92, 34, 19, 56, 76, 59, 77, 62, 46, 43, 95, 16, 28, 97, 13, 38, 40, 82, 53]), ((139586437120, 0), [90, 91, 92, 105, 106, 75, 39, 34, 19, 16, 102, 82, 26, 11, 24, 69, 6]), ((137438953472, 0), [90, 91, 105, 92, 34, 19, 106, 75, 39, 107, 29, 95, 81, 44]), ((0, 32768), [108, 47]), ((4398046511104, 0), [108, 89, 90, 49]), ((0, 1048576), [110, 62]), ((0, 524288), [111, 77]), ((0, 262144), [112, 76]), ((0, 16384), [112, 111, 109, 45]), ((0, 131072), [113, 75]), ((0, 4096), [113, 105, 115, 39]), ((1024, 0), [114, 92, 105, 109, 116, 115, 80]), ((65536, 0), [114, 115, 109, 105, 116, 83]), ((0, 4294967296), [117, 32]), ((0, 134217728), [119, 92, 91, 19]), ((512, 0), [120, 92, 114, 105, 116, 115, 81]), ((0, 2147483648), [121, 29]), ((0, 67108864), [122, 120, 119, 16]), ((1073741824, 0), [122, 116, 119, 115, 102]), ((33554432, 0), [123, 120, 92, 116, 105, 115, 82]), ((0, 256), [124, 26]), ((0, 8), [125, 11]), ((0, 128), [126, 116, 105, 24]), ((2, 0), [128, 116, 115, 69]), ((0, 0), [129, 128, 127, 126, 6])]

theorem certOk : checkSteps (initClauses NN 0 2) certSteps = true ∧
    hasEmpty certSteps = true := by decide +kernel

end PEqualNP.Outside.L_lib_28199

theorem PEqualNP.Outside.L_lib_28199 : (
  let N : List (List ℕ) := [[1, 7, 12, 17], [3, 7, 8], [1, 3, 4, 5, 6], [4, 8, 9], [5, 9, 10], [6, 10, 11], [0, 11], [8, 12, 13], [9, 13, 14], [10, 14, 15], [11, 15, 16], [0, 16], [13, 17, 18], [14, 18, 19], [15, 19, 20], [16, 20, 21], [0, 21], [2, 18], [2, 19], [2, 20], [2, 21], [0, 2, 5, 17, 20]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) := by
  exact PEqualNP.Outside.L_lib_28199.lrat_sound _ 0 2 PEqualNP.Outside.L_lib_28199.certSteps PEqualNP.Outside.L_lib_28199.certOk.1 PEqualNP.Outside.L_lib_28199.certOk.2
