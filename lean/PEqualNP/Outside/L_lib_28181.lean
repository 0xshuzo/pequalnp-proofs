import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28181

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

def NN : List (List ℕ) := [[3, 4], [0, 6], [5, 10], [4, 8], [2, 10], [1, 6], [7, 12], [0, 8], [9, 14], [4, 10], [11, 16], [5, 6], [13, 18], [7, 14], [15, 20], [9, 16], [17, 22], [11, 12], [19, 20], [13, 20], [21, 22], [15, 22], [1, 23], [17, 18]]

def certSteps : List ((ℕ × ℕ) × List ℕ) := [((0, 33554432), [0, 5]), ((65, 0), [0, 6]), ((0, 4), [1, 8]), ((17716740096, 0), [1, 10]), ((1024, 16), [76, 15]), ((1073741824, 536870912), [74, 19]), ((140737488355328, 70368744177664), [74, 70]), ((21504, 0), [78, 30, 27, 12, 3, 75, 24, 21]), ((65536, 1024), [32, 33, 77, 17, 79, 36, 20]), ((279552, 0), [78, 30, 81, 39, 27, 42, 12, 24, 3]), ((1376256, 0), [82, 78, 30, 83, 48, 45]), ((1100585369600, 0), [79, 77, 37, 34]), ((1099511627776, 2048), [85, 20, 35, 36, 34, 17, 77]), ((272, 1), [3, 12]), ((6815744, 0), [63, 57, 84, 50, 51, 85, 20, 75, 2, 86, 54, 38, 39, 22, 23, 25, 26, 87, 14, 78, 32, 42, 31, 44, 28]), ((0, 549755813904), [14, 78, 32, 82, 31, 50, 49]), ((2147516416, 8796093038592), [44, 45, 43, 62, 61]), ((0, 549755814400), [89, 29, 30, 49, 82, 50]), ((70368744210944, 8796093022464), [26, 27, 90, 23, 25, 2, 75, 20, 21, 79, 85, 38, 37, 52, 55]), ((0, 43980465111040), [65, 59, 88, 68, 67, 47, 89, 91, 92, 87, 75, 24, 20, 21, 79, 85, 38, 37, 52, 55]), ((2097424, 140737488355328), [87, 75, 24, 20, 21, 79, 85, 38, 37, 50, 55, 52, 73, 68, 56, 63, 84]), ((4672924418048, 2199023255616), [20, 79, 37, 55, 38, 40, 21, 43, 23]), ((0, 176471616258048), [93, 65, 47, 89, 91, 94, 26, 27, 44, 45, 62, 58, 73, 95, 75, 2, 25, 43, 40, 22, 55, 79, 37]), ((1073741824, 175921860444160), [65, 96, 67, 68, 63, 79, 85, 77, 50, 32, 78, 30, 94, 48, 27, 45]), ((16778240, 175921860444160), [97, 65, 96, 67, 68, 63, 78, 30, 94, 26, 27, 25, 45, 22, 48, 38, 50, 51, 86, 54]), ((0, 175921860444161), [97, 65, 96, 67, 68, 63, 88, 60, 2, 98, 32, 82, 50, 51, 86, 54, 38, 22, 23, 25, 42, 26, 44, 87, 28, 14, 31]), ((0, 175921860444160), [97, 99, 20, 75]), ((35459249995776, 1073741840), [20, 75, 2, 14, 78, 32, 82, 31, 50, 28, 86, 25, 43, 22, 38, 40, 54, 51, 68, 64, 61, 58]), ((17729624997888, 4398046511104), [61, 58]), ((35459249995776, 1073741824), [20, 75, 2, 101, 87, 26, 25, 43, 22, 38, 40, 56, 102, 62, 64, 84, 68, 51, 50, 54, 86]), ((16384, 549755813889), [89, 91, 87, 27]), ((4214784, 0), [81, 82, 50, 51, 86, 54]), ((35184372088832, 1073741824), [20, 75, 103, 44, 104, 46, 62, 64, 68, 105, 38, 22, 23, 42, 60, 39, 57]), ((16384, 140737488355328), [100, 106, 79, 77, 32, 37, 83, 81, 56, 38, 73, 55]), ((4194304, 140737488355328), [100, 106, 85, 50, 79, 77, 32, 78, 30, 48, 107, 45, 63, 66]), ((0, 145135534866432), [100, 106, 79, 37, 85, 108, 68, 52, 55, 38, 50, 77, 32, 78, 30, 48, 107, 45, 62, 44, 102, 58, 43, 92, 23, 87, 21, 75]), ((0, 140737488355328), [100, 106, 79, 85, 77, 37, 32, 78, 107, 44, 108, 68, 52, 55, 109, 40, 95, 43, 75, 2, 87, 25, 26]), ((0, 70368744177664), [110, 80]), ((274877906944, 4294967297), [26, 28, 87, 14, 78, 31, 32]), ((70866960384, 0), [111, 22, 79, 85, 37, 52, 55]), ((4675071901696, 0), [43, 40, 113]), ((274877911040, 2147483648), [23, 21, 75, 2, 112, 25]), ((277025423360, 0), [111, 43, 114, 56, 102, 62, 64, 45, 84, 67, 50, 104, 85, 75, 20]), ((274877939712, 4398046511104), [116, 115, 23, 56, 39, 41, 42, 102, 45, 62]), ((274878988288, 0), [116, 115, 23, 45, 42, 60, 39, 57]), ((4672924418048, 64), [111, 20, 95, 85, 52]), ((274877939712, 0), [116, 117, 119, 75, 2, 112, 25]), ((549755813888, 274877906944), [111, 67, 46, 64]), ((0, 274877906944), [111, 44, 121, 91, 104, 27, 75, 24, 20, 21, 79, 85, 38, 37, 52, 55]), ((32768, 0), [122, 120]), ((0, 549755813888), [123, 47]), ((0, 35184372088832), [124, 111, 67]), ((0, 1073741824), [125, 106]), ((0, 17592186044416), [125, 111, 64]), ((0, 536870912), [126, 79]), ((1099511627776, 0), [126, 85]), ((17179869184, 0), [128, 77]), ((0, 34359738368), [128, 126, 37]), ((0, 65536), [129, 50]), ((2199023255552, 0), [129, 111, 52]), ((0, 1024), [130, 32]), ((512, 0), [132, 123, 48]), ((0, 131072), [133, 53]), ((68719476736, 0), [133, 131, 55]), ((0, 16), [134, 78]), ((0, 8589934592), [135, 29]), ((0, 0), [138, 135, 134, 30])]

theorem certOk : checkSteps (initClauses NN 1 2) certSteps = true ∧
    hasEmpty certSteps = true := by decide +kernel

end PEqualNP.Outside.L_lib_28181

theorem PEqualNP.Outside.L_lib_28181 : (
  let N : List (List ℕ) := [[3, 4], [0, 6], [5, 10], [4, 8], [2, 10], [1, 6], [7, 12], [0, 8], [9, 14], [4, 10], [11, 16], [5, 6], [13, 18], [7, 14], [15, 20], [9, 16], [17, 22], [11, 12], [19, 20], [13, 20], [21, 22], [15, 22], [1, 23], [17, 18]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))) := by
  exact PEqualNP.Outside.L_lib_28181.lrat_sound _ 1 2 PEqualNP.Outside.L_lib_28181.certSteps PEqualNP.Outside.L_lib_28181.certOk.1 PEqualNP.Outside.L_lib_28181.certOk.2
