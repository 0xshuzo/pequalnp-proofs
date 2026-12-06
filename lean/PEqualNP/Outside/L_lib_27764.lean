import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27764

def Cl : List (List ℕ) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [18, 24, 26], [18, 28, 8], [30, 20, 26], [32, 34, 36], [22, 38, 34], [30, 0, 8], [32, 4, 6], [32, 40, 24], [22, 26, 4], [30, 6, 14], [22, 8, 16], [34, 4, 24], [42, 44, 4], [34, 46, 0], [20, 36, 14], [42, 26, 16], [24, 0, 48], [24, 12, 22], [38, 14, 32], [2, 8, 46], [2, 14, 50], [40, 46, 18], [28, 36, 44], [40, 10, 30], [46, 50, 30], [44, 8, 50], [46, 10, 36], [44, 48, 34], [44, 14, 10], [26, 8, 34], [36, 52, 8], [52, 12, 2], [48, 14, 4]]

def MW : List ℕ := [129129624, 103963833, 120810539, 120803115, 120802603, 2349746, 80344358, 2595474, 120511274, 130645290, 2529938, 104029361, 119789346, 2529946, 79797140, 430998, 118713643, 129394889, 119790370, 120810795, 130643241, 119785254, 119986986, 119170413, 120810155, 2349234, 2333362, 113343881, 128570484, 94501026, 127690093, 122907947, 127690061, 120810673, 81541273, 120810603, 128015540]

def RD : List ℕ := [0, 0, 0, 1, 1, 14, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 6, 7, 7, 7, 8, 11, 16, 16, 17, 20, 24, 34]

def RP : List ℕ := [0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 0, 1, 2, 1, 2, 1, 0, 0, 1, 2, 1, 1, 0, 1, 1, 2, 2, 1]

theorem len3 : ∀ d < 37, (Cl.getD d []).length = 3 := by decide +kernel

theorem nodup : ∀ a < 37, ∀ b < 37, Cl.getD a [] = Cl.getD b [] → a = b := by decide +kernel

def lw (w d q : ℕ) : Bool :=
  w.testBit ((Cl.getD d []).getD q 0 / 2) != ((Cl.getD d []).getD q 0 % 2 == 1)

theorem mu : ∀ d0 < 37, ∀ d < 37, d ≠ d0 →
    ¬ (lw (MW.getD d0 0) d 0 = lw (MW.getD d0 0) d 1 ∧
       lw (MW.getD d0 0) d 1 = lw (MW.getD d0 0) d 2) := by decide +kernel

def vl (v w n e q : ℕ) : Bool :=
  (if (Cl.getD e []).getD q 0 / 2 = v then n.testBit q
    else w.testBit ((Cl.getD e []).getD q 0 / 2)) != ((Cl.getD e []).getD q 0 % 2 == 1)

def good (v d p d' p' w : ℕ) : Bool :=
  (List.range 37).all fun e => (List.range 8).all fun n =>
    (decide (e = d) && n.testBit p) || (decide (e = d') && !n.testBit p') ||
      !(vl v w n e 0 == vl v w n e 1 && vl v w n e 1 == vl v w n e 2)

theorem bits3 : ∀ b0 b1 b2 : Bool,
    ∃ n < 8, n.testBit 0 = b0 ∧ n.testBit 1 = b1 ∧ n.testBit 2 = b2 := by decide

theorem link (U : ℕ → ℕ → ℕ) (ph : ℕ → ℕ)
    (hph : ∀ e < 37, ∀ q < 3, ph (U e q) = (Cl.getD e []).getD q 0 / 2)
    (H2 : ∀ T : ℕ → Bool, ∃ e < 37,
      (T (U e 0) != ((Cl.getD e []).getD 0 0 % 2 == 1)) =
        (T (U e 1) != ((Cl.getD e []).getD 1 0 % 2 == 1)) ∧
      (T (U e 1) != ((Cl.getD e []).getD 1 0 % 2 == 1)) =
        (T (U e 2) != ((Cl.getD e []).getD 2 0 % 2 == 1)))
    (v d p d' p' w : ℕ) (hp : p < 3) (hp' : p' < 3) (hg : good v d p d' p' w = true) :
    U d p = U d' p' := by
  by_contra hne
  obtain ⟨e, he, h01, h12⟩ :=
    H2 (fun u => if ph u = v then decide (u = U d' p') else w.testBit (ph u))
  obtain ⟨n, hn, h0, h1, h2⟩ := bits3 (decide (U e 0 = U d' p')) (decide (U e 1 = U d' p'))
    (decide (U e 2 = U d' p'))
  have hq : ∀ q < 3, n.testBit q = decide (U e q = U d' p') := by
    intro q hq
    interval_cases q <;> assumption
  have c1 : e = d → n.testBit p = false := by
    intro h
    subst h
    rw [hq p hp]
    exact decide_eq_false hne
  have c2 : e = d' → n.testBit p' = true := by
    intro h
    subst h
    rw [hq p' hp']
    exact decide_eq_true rfl
  have hv : ∀ q < 3, ((if ph (U e q) = v then decide (U e q = U d' p') else w.testBit (ph (U e q)))
      != ((Cl.getD e []).getD q 0 % 2 == 1)) = vl v w n e q := by
    intro q hq'
    unfold vl
    rw [hph e he q hq', hq q hq']
  have e01 : vl v w n e 0 = vl v w n e 1 := by
    rw [← hv 0 (by norm_num), ← hv 1 (by norm_num)]
    exact h01
  have e12 : vl v w n e 1 = vl v w n e 2 := by
    rw [← hv 1 (by norm_num), ← hv 2 (by norm_num)]
    exact h12
  unfold good at hg
  rw [List.all_eq_true] at hg
  have h1 := hg e (List.mem_range.mpr he)
  rw [List.all_eq_true] at h1
  have h2 := h1 n (List.mem_range.mpr hn)
  have h3 : (vl v w n e 0 == vl v w n e 1 && vl v w n e 1 == vl v w n e 2) = true := by
    rw [e01, e12]
    simp
  have hA : (decide (e = d) && n.testBit p) = false := by
    by_cases h : e = d
    · rw [c1 h]
      simp
    · simp [h]
  have hB : (decide (e = d') && !n.testBit p') = false := by
    by_cases h : e = d'
    · rw [c2 h]
      simp
    · simp [h]
  rw [hA, hB, h3] at h2
  simp at h2

theorem g0 : good 0 0 0 9 1 52323694 = true := by decide +kernel
theorem g1 : good 0 0 0 17 2 21865318 = true := by decide +kernel
theorem g2 : good 0 0 0 20 1 6193998 = true := by decide +kernel
theorem g3 : good 1 0 1 23 0 39592781 = true := by decide +kernel
theorem g4 : good 1 23 0 24 0 80336148 = true := by decide +kernel
theorem g5 : good 1 23 0 35 2 16005273 = true := by decide +kernel
theorem g6 : good 2 0 2 12 2 54396779 = true := by decide +kernel
theorem g7 : good 2 0 2 15 1 22848331 = true := by decide +kernel
theorem g8 : good 2 0 2 16 2 52323691 = true := by decide +kernel
theorem g9 : good 2 0 2 36 2 6202187 = true := by decide +kernel
theorem g10 : good 2 10 1 15 1 131687785 = true := by decide +kernel
theorem g11 : good 3 1 0 10 2 103963825 = true := by decide +kernel
theorem g12 : good 3 1 0 13 1 52299638 = true := by decide +kernel
theorem g13 : good 4 1 1 9 2 52299630 = true := by decide +kernel
theorem g14 : good 4 1 1 23 1 103963817 = true := by decide +kernel
theorem g15 : good 4 5 2 23 1 119785316 = true := by decide +kernel
theorem g16 : good 4 23 1 29 1 77847714 = true := by decide +kernel
theorem g17 : good 4 23 1 33 1 80336166 = true := by decide +kernel
theorem g18 : good 4 5 2 34 2 52676454 = true := by decide +kernel
theorem g19 : good 5 1 2 30 1 103963801 = true := by decide +kernel
theorem g20 : good 5 1 2 32 2 54265437 = true := by decide +kernel
theorem g21 : good 5 27 1 32 2 54428244 = true := by decide +kernel
theorem g22 : good 6 2 0 35 1 13407124 = true := by decide +kernel
theorem g23 : good 6 21 1 35 1 13908121 = true := by decide +kernel
theorem g24 : good 7 2 1 24 1 13407060 = true := by decide +kernel
theorem g25 : good 7 18 2 24 1 14431325 = true := by decide +kernel
theorem g26 : good 7 22 1 24 1 80319764 = true := by decide +kernel
theorem g27 : good 7 13 2 18 2 96598282 = true := by decide +kernel
theorem g28 : good 7 18 2 32 1 37619293 = true := by decide +kernel
theorem g29 : good 7 13 2 36 1 79944970 = true := by decide +kernel
theorem g30 : good 8 2 2 19 2 13406932 = true := by decide +kernel
theorem g31 : good 8 14 2 19 2 79813780 = true := by decide +kernel
theorem g32 : good 9 3 0 4 0 120802603 = true := by decide +kernel
theorem g33 : good 9 3 0 25 2 119790890 = true := by decide +kernel
theorem g34 : good 9 4 0 5 0 97302794 = true := by decide +kernel
theorem g35 : good 10 3 1 18 0 119786283 = true := by decide +kernel
theorem g36 : good 10 6 1 18 0 96598306 = true := by decide +kernel
theorem g37 : good 11 3 2 12 0 119789354 = true := by decide +kernel
theorem g38 : good 11 3 2 21 2 119785254 = true := by decide +kernel
theorem g39 : good 11 8 0 12 0 120509226 = true := by decide +kernel
theorem g40 : good 11 8 0 14 0 54403691 = true := by decide +kernel
theorem g41 : good 12 4 1 11 2 30188366 = true := by decide +kernel
theorem g42 : good 12 4 1 15 2 97364746 = true := by decide +kernel
theorem g43 : good 12 15 2 20 0 4425590 = true := by decide +kernel
theorem g44 : good 12 15 2 21 0 120309542 = true := by decide +kernel
theorem g45 : good 13 4 2 19 1 13406932 = true := by decide +kernel
theorem g46 : good 13 4 2 33 0 80515854 = true := by decide +kernel
theorem g47 : good 13 12 1 19 1 79812756 = true := by decide +kernel
theorem g48 : good 13 6 2 33 0 97115402 = true := by decide +kernel
theorem g49 : good 14 5 1 26 0 2333362 = true := by decide +kernel
theorem g50 : good 15 6 0 9 0 97090858 = true := by decide +kernel
theorem g51 : good 15 9 0 13 0 53282421 = true := by decide +kernel
theorem g52 : good 15 9 0 27 2 79788177 = true := by decide +kernel
theorem g53 : good 15 9 0 28 2 6038229 = true := by decide +kernel
theorem g54 : good 16 7 0 10 0 2529938 = true := by decide +kernel
theorem g55 : good 16 7 0 11 0 19825270 = true := by decide +kernel
theorem g56 : good 16 7 0 22 2 119986986 = true := by decide +kernel
theorem g57 : good 17 7 1 15 0 52767339 = true := by decide +kernel
theorem g58 : good 17 7 1 17 0 53314164 = true := by decide +kernel
theorem g59 : good 17 8 2 15 0 54274667 = true := by decide +kernel
theorem g60 : good 17 15 0 31 2 111238324 = true := by decide +kernel
theorem g61 : good 17 15 0 33 2 80336678 = true := by decide +kernel
theorem g62 : good 18 7 2 18 1 119786283 = true := by decide +kernel
theorem g63 : good 18 7 2 26 1 2333362 = true := by decide +kernel
theorem g64 : good 18 7 2 30 2 6527634 = true := by decide +kernel
theorem g65 : good 18 7 2 34 0 53701739 = true := by decide +kernel
theorem g66 : good 19 8 1 22 0 119986986 = true := by decide +kernel
theorem g67 : good 20 11 1 25 0 102980785 = true := by decide +kernel
theorem g68 : good 20 11 1 27 0 113342857 = true := by decide +kernel
theorem g69 : good 21 16 0 19 0 79812756 = true := by decide +kernel
theorem g70 : good 22 16 1 31 0 77716628 = true := by decide +kernel
theorem g71 : good 22 26 2 31 0 113014921 = true := by decide +kernel
theorem g72 : good 22 29 0 31 0 35398365 = true := by decide +kernel
theorem g73 : good 22 31 0 32 0 18777950 = true := by decide +kernel
theorem g74 : good 23 17 1 23 2 121006281 = true := by decide +kernel
theorem g75 : good 23 17 1 25 1 102980785 = true := by decide +kernel
theorem g76 : good 23 17 1 30 0 103963801 = true := by decide +kernel
theorem g77 : good 23 23 2 28 0 8140955 = true := by decide +kernel
theorem g78 : good 24 20 2 31 1 113014921 = true := by decide +kernel
theorem g79 : good 24 20 2 36 0 113866025 = true := by decide +kernel
theorem g80 : good 25 24 2 28 1 74853003 = true := by decide +kernel
theorem g81 : good 25 24 2 29 2 86231971 = true := by decide +kernel
theorem g82 : good 26 34 1 35 0 13407124 = true := by decide +kernel

theorem core2 (U : ℕ → ℕ → ℕ) (ph : ℕ → ℕ)
    (hph : ∀ e < 37, ∀ q < 3, ph (U e q) = (Cl.getD e []).getD q 0 / 2)
    (H2 : ∀ T : ℕ → Bool, ∃ e < 37,
      (T (U e 0) != ((Cl.getD e []).getD 0 0 % 2 == 1)) =
        (T (U e 1) != ((Cl.getD e []).getD 1 0 % 2 == 1)) ∧
      (T (U e 1) != ((Cl.getD e []).getD 1 0 % 2 == 1)) =
        (T (U e 2) != ((Cl.getD e []).getD 2 0 % 2 == 1)))
    (U3 : ∀ u < 37, ∃ d < 37, ∃ q < 3, U d q = u) : False := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ, ∀ j, R j = U (RD.getD j 0) (RP.getD j 0) := ⟨_, fun _ => rfl⟩
  have e_0_0 : U 0 0 = R 0 := (hR 0).symm
  have e_9_1 : U 9 1 = R 0 := (link U ph hph H2 0 0 0 9 1 52323694 (by norm_num) (by norm_num) g0).symm.trans e_0_0
  have e_17_2 : U 17 2 = R 0 := (link U ph hph H2 0 0 0 17 2 21865318 (by norm_num) (by norm_num) g1).symm.trans e_0_0
  have e_20_1 : U 20 1 = R 0 := (link U ph hph H2 0 0 0 20 1 6193998 (by norm_num) (by norm_num) g2).symm.trans e_0_0
  have e_0_1 : U 0 1 = R 1 := (hR 1).symm
  have e_23_0 : U 23 0 = R 1 := (link U ph hph H2 1 0 1 23 0 39592781 (by norm_num) (by norm_num) g3).symm.trans e_0_1
  have e_24_0 : U 24 0 = R 1 := (link U ph hph H2 1 23 0 24 0 80336148 (by norm_num) (by norm_num) g4).symm.trans e_23_0
  have e_35_2 : U 35 2 = R 1 := (link U ph hph H2 1 23 0 35 2 16005273 (by norm_num) (by norm_num) g5).symm.trans e_23_0
  have e_0_2 : U 0 2 = R 2 := (hR 2).symm
  have e_12_2 : U 12 2 = R 2 := (link U ph hph H2 2 0 2 12 2 54396779 (by norm_num) (by norm_num) g6).symm.trans e_0_2
  have e_15_1 : U 15 1 = R 2 := (link U ph hph H2 2 0 2 15 1 22848331 (by norm_num) (by norm_num) g7).symm.trans e_0_2
  have e_16_2 : U 16 2 = R 2 := (link U ph hph H2 2 0 2 16 2 52323691 (by norm_num) (by norm_num) g8).symm.trans e_0_2
  have e_36_2 : U 36 2 = R 2 := (link U ph hph H2 2 0 2 36 2 6202187 (by norm_num) (by norm_num) g9).symm.trans e_0_2
  have e_10_1 : U 10 1 = R 2 := (link U ph hph H2 2 10 1 15 1 131687785 (by norm_num) (by norm_num) g10).trans e_15_1
  have e_1_0 : U 1 0 = R 3 := (hR 3).symm
  have e_10_2 : U 10 2 = R 3 := (link U ph hph H2 3 1 0 10 2 103963825 (by norm_num) (by norm_num) g11).symm.trans e_1_0
  have e_13_1 : U 13 1 = R 3 := (link U ph hph H2 3 1 0 13 1 52299638 (by norm_num) (by norm_num) g12).symm.trans e_1_0
  have e_1_1 : U 1 1 = R 4 := (hR 4).symm
  have e_9_2 : U 9 2 = R 4 := (link U ph hph H2 4 1 1 9 2 52299630 (by norm_num) (by norm_num) g13).symm.trans e_1_1
  have e_23_1 : U 23 1 = R 4 := (link U ph hph H2 4 1 1 23 1 103963817 (by norm_num) (by norm_num) g14).symm.trans e_1_1
  have e_5_2 : U 5 2 = R 4 := (link U ph hph H2 4 5 2 23 1 119785316 (by norm_num) (by norm_num) g15).trans e_23_1
  have e_29_1 : U 29 1 = R 4 := (link U ph hph H2 4 23 1 29 1 77847714 (by norm_num) (by norm_num) g16).symm.trans e_23_1
  have e_33_1 : U 33 1 = R 4 := (link U ph hph H2 4 23 1 33 1 80336166 (by norm_num) (by norm_num) g17).symm.trans e_23_1
  have e_34_2 : U 34 2 = R 4 := (link U ph hph H2 4 5 2 34 2 52676454 (by norm_num) (by norm_num) g18).symm.trans e_5_2
  have e_14_1 : U 14 1 = R 5 := (hR 5).symm
  have e_1_2 : U 1 2 = R 6 := (hR 6).symm
  have e_30_1 : U 30 1 = R 6 := (link U ph hph H2 5 1 2 30 1 103963801 (by norm_num) (by norm_num) g19).symm.trans e_1_2
  have e_32_2 : U 32 2 = R 6 := (link U ph hph H2 5 1 2 32 2 54265437 (by norm_num) (by norm_num) g20).symm.trans e_1_2
  have e_27_1 : U 27 1 = R 6 := (link U ph hph H2 5 27 1 32 2 54428244 (by norm_num) (by norm_num) g21).trans e_32_2
  have e_2_0 : U 2 0 = R 7 := (hR 7).symm
  have e_35_1 : U 35 1 = R 7 := (link U ph hph H2 6 2 0 35 1 13407124 (by norm_num) (by norm_num) g22).symm.trans e_2_0
  have e_21_1 : U 21 1 = R 7 := (link U ph hph H2 6 21 1 35 1 13908121 (by norm_num) (by norm_num) g23).trans e_35_1
  have e_2_1 : U 2 1 = R 8 := (hR 8).symm
  have e_24_1 : U 24 1 = R 8 := (link U ph hph H2 7 2 1 24 1 13407060 (by norm_num) (by norm_num) g24).symm.trans e_2_1
  have e_18_2 : U 18 2 = R 8 := (link U ph hph H2 7 18 2 24 1 14431325 (by norm_num) (by norm_num) g25).trans e_24_1
  have e_22_1 : U 22 1 = R 8 := (link U ph hph H2 7 22 1 24 1 80319764 (by norm_num) (by norm_num) g26).trans e_24_1
  have e_13_2 : U 13 2 = R 8 := (link U ph hph H2 7 13 2 18 2 96598282 (by norm_num) (by norm_num) g27).trans e_18_2
  have e_32_1 : U 32 1 = R 8 := (link U ph hph H2 7 18 2 32 1 37619293 (by norm_num) (by norm_num) g28).symm.trans e_18_2
  have e_36_1 : U 36 1 = R 8 := (link U ph hph H2 7 13 2 36 1 79944970 (by norm_num) (by norm_num) g29).symm.trans e_13_2
  have e_2_2 : U 2 2 = R 9 := (hR 9).symm
  have e_19_2 : U 19 2 = R 9 := (link U ph hph H2 8 2 2 19 2 13406932 (by norm_num) (by norm_num) g30).symm.trans e_2_2
  have e_14_2 : U 14 2 = R 9 := (link U ph hph H2 8 14 2 19 2 79813780 (by norm_num) (by norm_num) g31).trans e_19_2
  have e_3_0 : U 3 0 = R 10 := (hR 10).symm
  have e_4_0 : U 4 0 = R 10 := (link U ph hph H2 9 3 0 4 0 120802603 (by norm_num) (by norm_num) g32).symm.trans e_3_0
  have e_25_2 : U 25 2 = R 10 := (link U ph hph H2 9 3 0 25 2 119790890 (by norm_num) (by norm_num) g33).symm.trans e_3_0
  have e_5_0 : U 5 0 = R 10 := (link U ph hph H2 9 4 0 5 0 97302794 (by norm_num) (by norm_num) g34).symm.trans e_4_0
  have e_3_1 : U 3 1 = R 11 := (hR 11).symm
  have e_18_0 : U 18 0 = R 11 := (link U ph hph H2 10 3 1 18 0 119786283 (by norm_num) (by norm_num) g35).symm.trans e_3_1
  have e_6_1 : U 6 1 = R 11 := (link U ph hph H2 10 6 1 18 0 96598306 (by norm_num) (by norm_num) g36).trans e_18_0
  have e_3_2 : U 3 2 = R 12 := (hR 12).symm
  have e_12_0 : U 12 0 = R 12 := (link U ph hph H2 11 3 2 12 0 119789354 (by norm_num) (by norm_num) g37).symm.trans e_3_2
  have e_21_2 : U 21 2 = R 12 := (link U ph hph H2 11 3 2 21 2 119785254 (by norm_num) (by norm_num) g38).symm.trans e_3_2
  have e_8_0 : U 8 0 = R 12 := (link U ph hph H2 11 8 0 12 0 120509226 (by norm_num) (by norm_num) g39).trans e_12_0
  have e_14_0 : U 14 0 = R 12 := (link U ph hph H2 11 8 0 14 0 54403691 (by norm_num) (by norm_num) g40).symm.trans e_8_0
  have e_4_1 : U 4 1 = R 13 := (hR 13).symm
  have e_11_2 : U 11 2 = R 13 := (link U ph hph H2 12 4 1 11 2 30188366 (by norm_num) (by norm_num) g41).symm.trans e_4_1
  have e_15_2 : U 15 2 = R 13 := (link U ph hph H2 12 4 1 15 2 97364746 (by norm_num) (by norm_num) g42).symm.trans e_4_1
  have e_20_0 : U 20 0 = R 13 := (link U ph hph H2 12 15 2 20 0 4425590 (by norm_num) (by norm_num) g43).symm.trans e_15_2
  have e_21_0 : U 21 0 = R 13 := (link U ph hph H2 12 15 2 21 0 120309542 (by norm_num) (by norm_num) g44).symm.trans e_15_2
  have e_4_2 : U 4 2 = R 14 := (hR 14).symm
  have e_19_1 : U 19 1 = R 14 := (link U ph hph H2 13 4 2 19 1 13406932 (by norm_num) (by norm_num) g45).symm.trans e_4_2
  have e_33_0 : U 33 0 = R 14 := (link U ph hph H2 13 4 2 33 0 80515854 (by norm_num) (by norm_num) g46).symm.trans e_4_2
  have e_12_1 : U 12 1 = R 14 := (link U ph hph H2 13 12 1 19 1 79812756 (by norm_num) (by norm_num) g47).trans e_19_1
  have e_6_2 : U 6 2 = R 14 := (link U ph hph H2 13 6 2 33 0 97115402 (by norm_num) (by norm_num) g48).trans e_33_0
  have e_5_1 : U 5 1 = R 15 := (hR 15).symm
  have e_26_0 : U 26 0 = R 15 := (link U ph hph H2 14 5 1 26 0 2333362 (by norm_num) (by norm_num) g49).symm.trans e_5_1
  have e_6_0 : U 6 0 = R 16 := (hR 16).symm
  have e_9_0 : U 9 0 = R 16 := (link U ph hph H2 15 6 0 9 0 97090858 (by norm_num) (by norm_num) g50).symm.trans e_6_0
  have e_13_0 : U 13 0 = R 16 := (link U ph hph H2 15 9 0 13 0 53282421 (by norm_num) (by norm_num) g51).symm.trans e_9_0
  have e_27_2 : U 27 2 = R 16 := (link U ph hph H2 15 9 0 27 2 79788177 (by norm_num) (by norm_num) g52).symm.trans e_9_0
  have e_28_2 : U 28 2 = R 16 := (link U ph hph H2 15 9 0 28 2 6038229 (by norm_num) (by norm_num) g53).symm.trans e_9_0
  have e_7_0 : U 7 0 = R 17 := (hR 17).symm
  have e_10_0 : U 10 0 = R 17 := (link U ph hph H2 16 7 0 10 0 2529938 (by norm_num) (by norm_num) g54).symm.trans e_7_0
  have e_11_0 : U 11 0 = R 17 := (link U ph hph H2 16 7 0 11 0 19825270 (by norm_num) (by norm_num) g55).symm.trans e_7_0
  have e_22_2 : U 22 2 = R 17 := (link U ph hph H2 16 7 0 22 2 119986986 (by norm_num) (by norm_num) g56).symm.trans e_7_0
  have e_7_1 : U 7 1 = R 18 := (hR 18).symm
  have e_15_0 : U 15 0 = R 18 := (link U ph hph H2 17 7 1 15 0 52767339 (by norm_num) (by norm_num) g57).symm.trans e_7_1
  have e_17_0 : U 17 0 = R 18 := (link U ph hph H2 17 7 1 17 0 53314164 (by norm_num) (by norm_num) g58).symm.trans e_7_1
  have e_8_2 : U 8 2 = R 18 := (link U ph hph H2 17 8 2 15 0 54274667 (by norm_num) (by norm_num) g59).trans e_15_0
  have e_31_2 : U 31 2 = R 18 := (link U ph hph H2 17 15 0 31 2 111238324 (by norm_num) (by norm_num) g60).symm.trans e_15_0
  have e_33_2 : U 33 2 = R 18 := (link U ph hph H2 17 15 0 33 2 80336678 (by norm_num) (by norm_num) g61).symm.trans e_15_0
  have e_7_2 : U 7 2 = R 19 := (hR 19).symm
  have e_18_1 : U 18 1 = R 19 := (link U ph hph H2 18 7 2 18 1 119786283 (by norm_num) (by norm_num) g62).symm.trans e_7_2
  have e_26_1 : U 26 1 = R 19 := (link U ph hph H2 18 7 2 26 1 2333362 (by norm_num) (by norm_num) g63).symm.trans e_7_2
  have e_30_2 : U 30 2 = R 19 := (link U ph hph H2 18 7 2 30 2 6527634 (by norm_num) (by norm_num) g64).symm.trans e_7_2
  have e_34_0 : U 34 0 = R 19 := (link U ph hph H2 18 7 2 34 0 53701739 (by norm_num) (by norm_num) g65).symm.trans e_7_2
  have e_8_1 : U 8 1 = R 20 := (hR 20).symm
  have e_22_0 : U 22 0 = R 20 := (link U ph hph H2 19 8 1 22 0 119986986 (by norm_num) (by norm_num) g66).symm.trans e_8_1
  have e_11_1 : U 11 1 = R 21 := (hR 21).symm
  have e_25_0 : U 25 0 = R 21 := (link U ph hph H2 20 11 1 25 0 102980785 (by norm_num) (by norm_num) g67).symm.trans e_11_1
  have e_27_0 : U 27 0 = R 21 := (link U ph hph H2 20 11 1 27 0 113342857 (by norm_num) (by norm_num) g68).symm.trans e_11_1
  have e_16_0 : U 16 0 = R 22 := (hR 22).symm
  have e_19_0 : U 19 0 = R 22 := (link U ph hph H2 21 16 0 19 0 79812756 (by norm_num) (by norm_num) g69).symm.trans e_16_0
  have e_16_1 : U 16 1 = R 23 := (hR 23).symm
  have e_31_0 : U 31 0 = R 23 := (link U ph hph H2 22 16 1 31 0 77716628 (by norm_num) (by norm_num) g70).symm.trans e_16_1
  have e_26_2 : U 26 2 = R 23 := (link U ph hph H2 22 26 2 31 0 113014921 (by norm_num) (by norm_num) g71).trans e_31_0
  have e_29_0 : U 29 0 = R 23 := (link U ph hph H2 22 29 0 31 0 35398365 (by norm_num) (by norm_num) g72).trans e_31_0
  have e_32_0 : U 32 0 = R 23 := (link U ph hph H2 22 31 0 32 0 18777950 (by norm_num) (by norm_num) g73).symm.trans e_31_0
  have e_17_1 : U 17 1 = R 24 := (hR 24).symm
  have e_23_2 : U 23 2 = R 24 := (link U ph hph H2 23 17 1 23 2 121006281 (by norm_num) (by norm_num) g74).symm.trans e_17_1
  have e_25_1 : U 25 1 = R 24 := (link U ph hph H2 23 17 1 25 1 102980785 (by norm_num) (by norm_num) g75).symm.trans e_17_1
  have e_30_0 : U 30 0 = R 24 := (link U ph hph H2 23 17 1 30 0 103963801 (by norm_num) (by norm_num) g76).symm.trans e_17_1
  have e_28_0 : U 28 0 = R 24 := (link U ph hph H2 23 23 2 28 0 8140955 (by norm_num) (by norm_num) g77).symm.trans e_23_2
  have e_20_2 : U 20 2 = R 25 := (hR 25).symm
  have e_31_1 : U 31 1 = R 25 := (link U ph hph H2 24 20 2 31 1 113014921 (by norm_num) (by norm_num) g78).symm.trans e_20_2
  have e_36_0 : U 36 0 = R 25 := (link U ph hph H2 24 20 2 36 0 113866025 (by norm_num) (by norm_num) g79).symm.trans e_20_2
  have e_24_2 : U 24 2 = R 26 := (hR 26).symm
  have e_28_1 : U 28 1 = R 26 := (link U ph hph H2 25 24 2 28 1 74853003 (by norm_num) (by norm_num) g80).symm.trans e_24_2
  have e_29_2 : U 29 2 = R 26 := (link U ph hph H2 25 24 2 29 2 86231971 (by norm_num) (by norm_num) g81).symm.trans e_24_2
  have e_34_1 : U 34 1 = R 27 := (hR 27).symm
  have e_35_0 : U 35 0 = R 27 := (link U ph hph H2 26 34 1 35 0 13407124 (by norm_num) (by norm_num) g82).symm.trans e_34_1
  have hrep : ∀ d < 37, ∀ q < 3, ∃ j < 28, U d q = R j := by
    intro d hd q hq
    interval_cases d <;> interval_cases q
    · exact ⟨0, by norm_num, e_0_0⟩
    · exact ⟨1, by norm_num, e_0_1⟩
    · exact ⟨2, by norm_num, e_0_2⟩
    · exact ⟨3, by norm_num, e_1_0⟩
    · exact ⟨4, by norm_num, e_1_1⟩
    · exact ⟨6, by norm_num, e_1_2⟩
    · exact ⟨7, by norm_num, e_2_0⟩
    · exact ⟨8, by norm_num, e_2_1⟩
    · exact ⟨9, by norm_num, e_2_2⟩
    · exact ⟨10, by norm_num, e_3_0⟩
    · exact ⟨11, by norm_num, e_3_1⟩
    · exact ⟨12, by norm_num, e_3_2⟩
    · exact ⟨10, by norm_num, e_4_0⟩
    · exact ⟨13, by norm_num, e_4_1⟩
    · exact ⟨14, by norm_num, e_4_2⟩
    · exact ⟨10, by norm_num, e_5_0⟩
    · exact ⟨15, by norm_num, e_5_1⟩
    · exact ⟨4, by norm_num, e_5_2⟩
    · exact ⟨16, by norm_num, e_6_0⟩
    · exact ⟨11, by norm_num, e_6_1⟩
    · exact ⟨14, by norm_num, e_6_2⟩
    · exact ⟨17, by norm_num, e_7_0⟩
    · exact ⟨18, by norm_num, e_7_1⟩
    · exact ⟨19, by norm_num, e_7_2⟩
    · exact ⟨12, by norm_num, e_8_0⟩
    · exact ⟨20, by norm_num, e_8_1⟩
    · exact ⟨18, by norm_num, e_8_2⟩
    · exact ⟨16, by norm_num, e_9_0⟩
    · exact ⟨0, by norm_num, e_9_1⟩
    · exact ⟨4, by norm_num, e_9_2⟩
    · exact ⟨17, by norm_num, e_10_0⟩
    · exact ⟨2, by norm_num, e_10_1⟩
    · exact ⟨3, by norm_num, e_10_2⟩
    · exact ⟨17, by norm_num, e_11_0⟩
    · exact ⟨21, by norm_num, e_11_1⟩
    · exact ⟨13, by norm_num, e_11_2⟩
    · exact ⟨12, by norm_num, e_12_0⟩
    · exact ⟨14, by norm_num, e_12_1⟩
    · exact ⟨2, by norm_num, e_12_2⟩
    · exact ⟨16, by norm_num, e_13_0⟩
    · exact ⟨3, by norm_num, e_13_1⟩
    · exact ⟨8, by norm_num, e_13_2⟩
    · exact ⟨12, by norm_num, e_14_0⟩
    · exact ⟨5, by norm_num, e_14_1⟩
    · exact ⟨9, by norm_num, e_14_2⟩
    · exact ⟨18, by norm_num, e_15_0⟩
    · exact ⟨2, by norm_num, e_15_1⟩
    · exact ⟨13, by norm_num, e_15_2⟩
    · exact ⟨22, by norm_num, e_16_0⟩
    · exact ⟨23, by norm_num, e_16_1⟩
    · exact ⟨2, by norm_num, e_16_2⟩
    · exact ⟨18, by norm_num, e_17_0⟩
    · exact ⟨24, by norm_num, e_17_1⟩
    · exact ⟨0, by norm_num, e_17_2⟩
    · exact ⟨11, by norm_num, e_18_0⟩
    · exact ⟨19, by norm_num, e_18_1⟩
    · exact ⟨8, by norm_num, e_18_2⟩
    · exact ⟨22, by norm_num, e_19_0⟩
    · exact ⟨14, by norm_num, e_19_1⟩
    · exact ⟨9, by norm_num, e_19_2⟩
    · exact ⟨13, by norm_num, e_20_0⟩
    · exact ⟨0, by norm_num, e_20_1⟩
    · exact ⟨25, by norm_num, e_20_2⟩
    · exact ⟨13, by norm_num, e_21_0⟩
    · exact ⟨7, by norm_num, e_21_1⟩
    · exact ⟨12, by norm_num, e_21_2⟩
    · exact ⟨20, by norm_num, e_22_0⟩
    · exact ⟨8, by norm_num, e_22_1⟩
    · exact ⟨17, by norm_num, e_22_2⟩
    · exact ⟨1, by norm_num, e_23_0⟩
    · exact ⟨4, by norm_num, e_23_1⟩
    · exact ⟨24, by norm_num, e_23_2⟩
    · exact ⟨1, by norm_num, e_24_0⟩
    · exact ⟨8, by norm_num, e_24_1⟩
    · exact ⟨26, by norm_num, e_24_2⟩
    · exact ⟨21, by norm_num, e_25_0⟩
    · exact ⟨24, by norm_num, e_25_1⟩
    · exact ⟨10, by norm_num, e_25_2⟩
    · exact ⟨15, by norm_num, e_26_0⟩
    · exact ⟨19, by norm_num, e_26_1⟩
    · exact ⟨23, by norm_num, e_26_2⟩
    · exact ⟨21, by norm_num, e_27_0⟩
    · exact ⟨6, by norm_num, e_27_1⟩
    · exact ⟨16, by norm_num, e_27_2⟩
    · exact ⟨24, by norm_num, e_28_0⟩
    · exact ⟨26, by norm_num, e_28_1⟩
    · exact ⟨16, by norm_num, e_28_2⟩
    · exact ⟨23, by norm_num, e_29_0⟩
    · exact ⟨4, by norm_num, e_29_1⟩
    · exact ⟨26, by norm_num, e_29_2⟩
    · exact ⟨24, by norm_num, e_30_0⟩
    · exact ⟨6, by norm_num, e_30_1⟩
    · exact ⟨19, by norm_num, e_30_2⟩
    · exact ⟨23, by norm_num, e_31_0⟩
    · exact ⟨25, by norm_num, e_31_1⟩
    · exact ⟨18, by norm_num, e_31_2⟩
    · exact ⟨23, by norm_num, e_32_0⟩
    · exact ⟨8, by norm_num, e_32_1⟩
    · exact ⟨6, by norm_num, e_32_2⟩
    · exact ⟨14, by norm_num, e_33_0⟩
    · exact ⟨4, by norm_num, e_33_1⟩
    · exact ⟨18, by norm_num, e_33_2⟩
    · exact ⟨19, by norm_num, e_34_0⟩
    · exact ⟨27, by norm_num, e_34_1⟩
    · exact ⟨4, by norm_num, e_34_2⟩
    · exact ⟨27, by norm_num, e_35_0⟩
    · exact ⟨7, by norm_num, e_35_1⟩
    · exact ⟨1, by norm_num, e_35_2⟩
    · exact ⟨25, by norm_num, e_36_0⟩
    · exact ⟨8, by norm_num, e_36_1⟩
    · exact ⟨2, by norm_num, e_36_2⟩
  have hsub : Finset.range 37 ⊆ (Finset.range 28).image R := by
    intro u hu
    obtain ⟨d, hd, q, hq, rfl⟩ := U3 u (Finset.mem_range.mp hu)
    obtain ⟨j, hj, e⟩ := hrep d hd q hq
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, e.symm⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := Finset.range 28) (f := R)
  rw [Finset.card_range] at h1 h2
  omega

theorem mapget (L : List ℕ) (g : ℕ → ℕ) (q : ℕ) (hq : q < L.length) :
    (L.map g).getD q 0 = g (L.getD q 0) := by
  simp [hq]

theorem imgfact (f : ℕ → ℕ) (L : List ℕ) (d : ℕ) (hd : d < 37)
    (hmap : L.map (fun l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) = Cl.getD d []) :
    L.length = 3 ∧ ∀ q < 3, (Cl.getD d []).getD q 0 =
      2 * (f (L.getD q 0 / 2) / 2) + (f (L.getD q 0 / 2) % 2 + L.getD q 0 % 2) % 2 := by
  have hl : L.length = 3 := by
    have h := congrArg List.length hmap
    rw [List.length_map, len3 d hd] at h
    exact h
  refine ⟨hl, fun q hq => ?_⟩
  rw [← hmap, mapget L _ q (by omega)]

theorem litfact (t : Bool) (a x : ℕ) :
    ((t != (a % 2 == 1)) != (x % 2 == 1)) =
      (t != ((2 * (a / 2) + (a % 2 + x % 2) % 2) % 2 == 1)) := by
  have e2 : (2 * (a / 2) + (a % 2 + x % 2) % 2) % 2 = (a % 2 + x % 2) % 2 := by omega
  rw [e2]
  rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> cases t <;> simp [h1, h2]

theorem clause_ok (Cp : List (List ℕ)) (f : ℕ → ℕ) (T : ℕ → Bool) (c d : ℕ) (hd : d < 37)
    (hmap : (Cp.getD c []).map (fun l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2)
      = Cl.getD d [])
    (h : ¬ ((T ((Cp.getD c []).getD 0 0 / 2) != ((Cl.getD d []).getD 0 0 % 2 == 1)) =
            (T ((Cp.getD c []).getD 1 0 / 2) != ((Cl.getD d []).getD 1 0 % 2 == 1)) ∧
           (T ((Cp.getD c []).getD 1 0 / 2) != ((Cl.getD d []).getD 1 0 % 2 == 1)) =
            (T ((Cp.getD c []).getD 2 0 / 2) != ((Cl.getD d []).getD 2 0 % 2 == 1)))) :
    ∃ p : ℕ, p < (Cp.getD c []).length ∧ ∃ q : ℕ, q < (Cp.getD c []).length ∧
      ((T ((Cp.getD c []).getD p 0 / 2) != (f ((Cp.getD c []).getD p 0 / 2) % 2 == 1))
        != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
      ((T ((Cp.getD c []).getD q 0 / 2) != (f ((Cp.getD c []).getD q 0 / 2) % 2 == 1))
        != ((Cp.getD c []).getD q 0 % 2 == 1)) := by
  obtain ⟨hl, hq⟩ := imgfact f _ d hd hmap
  have key : ∀ q < 3,
      ((T ((Cp.getD c []).getD q 0 / 2) != (f ((Cp.getD c []).getD q 0 / 2) % 2 == 1))
        != ((Cp.getD c []).getD q 0 % 2 == 1)) =
      (T ((Cp.getD c []).getD q 0 / 2) != ((Cl.getD d []).getD q 0 % 2 == 1)) := by
    intro q hq'
    rw [hq q hq', litfact]
  by_cases h01 : (T ((Cp.getD c []).getD 0 0 / 2) != ((Cl.getD d []).getD 0 0 % 2 == 1)) =
      (T ((Cp.getD c []).getD 1 0 / 2) != ((Cl.getD d []).getD 1 0 % 2 == 1))
  · refine ⟨1, by omega, 2, by omega, ?_⟩
    rw [key 1 (by norm_num), key 2 (by norm_num)]
    exact fun h12 => h ⟨h01, h12⟩
  · refine ⟨0, by omega, 1, by omega, ?_⟩
    rw [key 0 (by norm_num), key 1 (by norm_num)]
    exact h01

theorem core1 (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hsq2 : ∀ v : ℕ, v < Cp.length → ∃ c : ℕ, c < Cp.length ∧ ∃ p : ℕ,
      p < (Cp.getD c []).length ∧ (Cp.getD c []).getD p 0 / 2 = v)
    (hbad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → ∃ p : ℕ, p < (Cp.getD c []).length ∧
      ∃ q : ℕ, q < (Cp.getD c []).length ∧
        (A ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((Cp.getD c []).getD q 0 / 2) != ((Cp.getD c []).getD q 0 % 2 == 1)))
    (honto : ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < Cl.length ∧
      (Cp.getD c []).map (fun l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2)
        = Cl.getD d [])
    (hlen : Cp.length ≤ 37) : False := by
  have hCl : Cl.length = 37 := by decide
  have hcov : ∀ d0 < 37, ∃ c < Cp.length,
      (Cp.getD c []).map (fun l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2)
        = Cl.getD d0 [] := by
    intro d0 hd0
    by_contra hno
    apply hbad
    refine ⟨fun u => (MW.getD d0 0).testBit (f u / 2) != (f u % 2 == 1), ?_⟩
    intro c hc
    obtain ⟨d, hd, hm⟩ := honto c hc
    rw [hCl] at hd
    have hne : d ≠ d0 := by
      intro h
      subst h
      exact hno ⟨c, hc, hm⟩
    apply clause_ok Cp f (fun u => (MW.getD d0 0).testBit (f u / 2)) c d hd hm
    obtain ⟨hl, hq⟩ := imgfact f _ d hd hm
    have hv : ∀ q < 3, f ((Cp.getD c []).getD q 0 / 2) / 2 = (Cl.getD d []).getD q 0 / 2 := by
      intro q hq'
      have := hq q hq'
      omega
    have hmu := mu d0 hd0 d hd hne
    unfold lw at hmu
    simp only [hv 0 (by norm_num), hv 1 (by norm_num), hv 2 (by norm_num)]
    exact hmu
  have hex : ∀ d : ℕ, ∃ c : ℕ, d < 37 → (c < Cp.length ∧
      (Cp.getD c []).map (fun l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2)
        = Cl.getD d []) := by
    intro d
    by_cases hd : d < 37
    · obtain ⟨c, hc, hm⟩ := hcov d hd
      exact ⟨c, fun _ => ⟨hc, hm⟩⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose cd hcd using hex
  have hinj : Set.InjOn cd (Finset.range 37 : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < 37 := Finset.mem_range.mp ha
    have hb' : b < 37 := Finset.mem_range.mp hb
    have h1 := (hcd a ha').2
    have h2 := (hcd b hb').2
    rw [hab] at h1
    exact nodup a ha' b hb' (h1.symm.trans h2)
  have hsub : (Finset.range 37).image cd ⊆ Finset.range Cp.length := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hcd a (Finset.mem_range.mp ha)).1
  have hcard : ((Finset.range 37).image cd).card = 37 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hk : Cp.length = 37 := by
    have h := Finset.card_le_card hsub
    rw [hcard, Finset.card_range] at h
    omega
  have hsurj : ∀ c < Cp.length, ∃ d < 37, cd d = c := by
    have heq : (Finset.range 37).image cd = Finset.range Cp.length :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range, hk])
    intro c hc
    have hmem : c ∈ (Finset.range 37).image cd := by
      rw [heq]
      exact Finset.mem_range.mpr hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨a, Finset.mem_range.mp ha, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℕ → ℕ, ∀ d q, U d q = (Cp.getD (cd d) []).getD q 0 / 2 :=
    ⟨_, fun _ _ => rfl⟩
  have hph : ∀ e < 37, ∀ q < 3, (fun u => f u / 2) (U e q) = (Cl.getD e []).getD q 0 / 2 := by
    intro e he q hq'
    obtain ⟨hl, hq⟩ := imgfact f _ e he (hcd e he).2
    have := hq q hq'
    rw [hU e q]
    show f ((Cp.getD (cd e) []).getD q 0 / 2) / 2 = (Cl.getD e []).getD q 0 / 2
    omega
  have H2 : ∀ T : ℕ → Bool, ∃ e < 37,
      (T (U e 0) != ((Cl.getD e []).getD 0 0 % 2 == 1)) =
        (T (U e 1) != ((Cl.getD e []).getD 1 0 % 2 == 1)) ∧
      (T (U e 1) != ((Cl.getD e []).getD 1 0 % 2 == 1)) =
        (T (U e 2) != ((Cl.getD e []).getD 2 0 % 2 == 1)) := by
    intro T
    by_contra hno
    apply hbad
    refine ⟨fun u => T u != (f u % 2 == 1), ?_⟩
    intro c hc
    obtain ⟨d, hd, rfl⟩ := hsurj c hc
    apply clause_ok Cp f T (cd d) d hd (hcd d hd).2
    rw [← hU d 0, ← hU d 1, ← hU d 2]
    intro h
    exact hno ⟨d, hd, h⟩
  have U3 : ∀ u < 37, ∃ d < 37, ∃ q < 3, U d q = u := by
    intro u hu
    obtain ⟨c, hc, p, hp, hpu⟩ := hsq2 u (by omega)
    obtain ⟨d, hd, rfl⟩ := hsurj c hc
    obtain ⟨hl, -⟩ := imgfact f _ d hd (hcd d hd).2
    exact ⟨d, hd, p, by omega, by rw [hU d p]; exact hpu⟩
  exact core2 U (fun u => f u / 2) hph H2 U3

end PEqualNP.Outside.L_lib_27764

theorem PEqualNP.Outside.L_lib_27764 : (
  ¬ (∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [18, 24, 26], [18, 28, 8], [30, 20, 26], [32, 34, 36], [22, 38, 34], [30, 0, 8], [32, 4, 6], [32, 40, 24], [22, 26, 4], [30, 6, 14], [22, 8, 16], [34, 4, 24], [42, 44, 4], [34, 46, 0], [20, 36, 14], [42, 26, 16], [24, 0, 48], [24, 12, 22], [38, 14, 32], [2, 8, 46], [2, 14, 50], [40, 46, 18], [28, 36, 44], [40, 10, 30], [46, 50, 30], [44, 8, 50], [46, 10, 36], [44, 48, 34], [44, 14, 10], [26, 8, 34], [36, 52, 8], [52, 12, 2], [48, 14, 4]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
    let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
      ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 37)
  ) := by
  intro h
  obtain ⟨Cp, f, ⟨⟨_, hsq2⟩, hbad, _, honto⟩, hlen⟩ := h _ rfl
  exact PEqualNP.Outside.L_lib_27764.core1 Cp f hsq2 hbad honto hlen
