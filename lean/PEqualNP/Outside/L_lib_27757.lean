import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27757_aux

def Cl : List (List ℕ) := [[0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], [19, 48, 34], [57, 49, 30], [12, 34, 53]]

def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

def bad (F : List (List ℕ)) : Prop := ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
def minl (F : List (List ℕ)) : Prop := ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
def img (f : ℕ → ℕ) (l : ℕ) : ℕ := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
def onto (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
def sq (F : List (List ℕ)) : Prop :=
  (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
def fold (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop := sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f

def naeClauseB (C : List ℕ) (mask : ℕ) : Bool :=
  (C.any (fun l => (mask.testBit (l / 2) != (l % 2 == 1)) == true)) &&
  (C.any (fun l => (mask.testBit (l / 2) != (l % 2 == 1)) == false))

theorem naeClauseB_sound (F : List (List ℕ)) (c mask : ℕ)
    (h : naeClauseB (F.getD c []) mask = true) : naeL F (fun v => mask.testBit v) c := by
  simp only [naeClauseB, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨l1, hl1, hv1⟩, ⟨l2, hl2, hv2⟩⟩ := h
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hl1
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl2
  refine ⟨p, hp, q, hq, ?_⟩
  simp only [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq, hv1, hv2]
  decide

theorem testBit_one_shift (a b : ℕ) : ((1 : ℕ) <<< a).testBit b = decide (a = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = b
  · subst h; simp
  · by_cases hle : a ≤ b
    · have hpos : 0 < b - a := by omega
      cases hm : b - a with
      | zero => omega
      | succ k => simp [h, Nat.testBit_succ]
    · simp [h, hle]

theorem Cl_vars_lt37 : ∀ c : Fin 53, ∀ l ∈ Cl.getD c.val [], l / 2 < 37 := by decide +kernel
theorem Cl_len3 : ∀ c : Fin 53, (Cl.getD c.val []).length = 3 := by decide +kernel
theorem Cl_distinct_vars : ∀ c : Fin 53, ∀ p : Fin 3, ∀ q : Fin 3, p ≠ q →
    (Cl.getD c.val []).getD p.val 0 / 2 ≠ (Cl.getD c.val []).getD q.val 0 / 2 := by decide +kernel

def minlMasks : List ℕ := [11489930023, 81649033262, 17520105604, 9209276682, 9142168586, 17489109634, 47253582884, 68774641668, 81649033278, 108464821284, 17655371972, 61146045380, 2773125634, 109278762020, 9142167562, 17654323396, 17520105668, 17520105476, 81649033276, 108465345572, 17655306436, 127783998500, 72574438182, 108465083428, 11356760842, 75183494180, 125636514852, 77893165060, 308994698, 61148142532, 9209276426, 17489101442, 18056976388, 877107204, 19452036034, 107391603748, 73031865380, 59283610468, 110612550692, 77893165068, 619341834, 89872796006, 60611271620, 38672127012, 55781497804, 77893099558, 9175719946, 877393924, 26824049604, 9142166538, 68774772740, 68757995524, 76865364794]
theorem minl_check : ∀ c : Fin 53, ∀ d : Fin 53, d ≠ c → naeClauseB (Cl.getD d.val []) (minlMasks.getD c.val 0) = true := by decide +kernel

theorem minl_Cl : minl Cl := by
  intro c hc
  refine ⟨fun v => (minlMasks.getD c 0).testBit v, fun d hd hne => ?_⟩
  exact naeClauseB_sound Cl d _ (minl_check ⟨c, hc⟩ ⟨d, hd⟩ (by intro heq; exact hne (congrArg Fin.val heq)))

abbrev Cl3 := ℕ × Bool × ℕ × Bool × ℕ × Bool

abbrev Cl3.v0 (c : Cl3) : ℕ := c.1
abbrev Cl3.s0 (c : Cl3) : Bool := c.2.1
abbrev Cl3.v1 (c : Cl3) : ℕ := c.2.2.1
abbrev Cl3.s1 (c : Cl3) : Bool := c.2.2.2.1
abbrev Cl3.v2 (c : Cl3) : ℕ := c.2.2.2.2.1
abbrev Cl3.s2 (c : Cl3) : Bool := c.2.2.2.2.2

def Cl3.toList (c : Cl3) : List ℕ :=
  [2 * c.v0 + (if c.s0 then 1 else 0),
   2 * c.v1 + (if c.s1 then 1 else 0),
   2 * c.v2 + (if c.s2 then 1 else 0)]

def Cl3.mapV (q : ℕ → ℕ) (c : Cl3) : Cl3 :=
  (q c.v0, c.s0, q c.v1, c.s1, q c.v2, c.s2)

def ClB : List Cl3 := [(0, false, 1, false, 2, false), (3, true, 4, false, 5, true), (6, false, 2, true, 7, true), (8, true, 6, false, 9, false), (10, true, 11, true, 12, false), (13, false, 14, true, 15, false), (9, false, 16, false, 17, false), (5, true, 17, true, 2, false), (1, false, 4, false, 2, false), (18, false, 19, false, 20, false), (0, true, 20, false, 16, false), (21, true, 17, false, 22, true), (9, true, 7, false, 23, false), (24, false, 23, false, 15, false), (25, false, 26, false, 10, false), (6, false, 20, true, 27, false), (2, false, 6, false, 27, true), (28, true, 7, false, 29, false), (12, true, 22, true, 1, true), (19, true, 2, true, 30, true), (16, true, 2, false, 23, true), (8, false, 23, true, 31, true), (24, true, 5, true, 32, false), (14, true, 8, false, 18, true), (31, true, 0, false, 33, true), (1, false, 5, true, 22, true), (31, false, 14, false, 28, false), (5, false, 3, false, 15, false), (18, true, 7, false, 0, true), (2, false, 21, false, 29, false), (8, true, 26, false, 33, false), (19, false, 13, true, 28, false), (34, false, 6, true, 29, false), (24, true, 34, true, 18, false), (28, false, 20, false, 7, true), (30, false, 35, true, 36, true), (22, true, 12, false, 35, true), (12, true, 28, false, 9, true), (31, true, 15, true, 9, false), (21, false, 30, false, 3, true), (33, false, 30, false, 23, true), (24, true, 6, false, 7, true), (17, true, 23, true, 29, false), (16, true, 5, true, 36, false), (32, true, 12, false, 3, false), (32, true, 5, false, 25, false), (7, true, 36, true, 25, false), (28, true, 18, false, 3, false), (23, false, 22, false, 15, false), (11, true, 25, true, 32, true), (9, true, 24, false, 17, false), (28, true, 24, true, 15, false), (6, false, 17, false, 26, true)]

theorem ClB_toList : ClB.map Cl3.toList = Cl := rfl

abbrev B12 := ℕ
def unpack12 (m : ℕ) : B12 := m
def getB12 (b : B12) (i : ℕ) : Bool := b.testBit i
theorem getB12_unpack12 (m i : ℕ) (_hi : i < 12) : getB12 (unpack12 m) i = m.testBit i := rfl

def okC (b : ℕ) (c : Cl3) : Bool :=
  ((b.testBit c.v0 != c.s0) != (b.testBit c.v1 != c.s1)) ||
  ((b.testBit c.v0 != c.s0) != (b.testBit c.v2 != c.s2))

def satAll (b : ℕ) (L : List Cl3) : Bool := L.all (okC b)

def countVar3 (v : ℕ) : List Cl3 → ℕ
  | [] => 0
  | c :: t =>
    (if c.v0 == v then 1 else 0) +
    (if c.v1 == v then 1 else 0) +
    (if c.v2 == v then 1 else 0) + countVar3 v t

def splitF (v : ℕ) (bm : B12) (newV : ℕ) : List Cl3 → ℕ → List Cl3
  | [], _ => []
  | c :: t, i =>
    let (v0, i1) := if c.v0 == v then (if getB12 bm i then newV else v, i + 1) else (c.v0, i)
    let (v1, i2) := if c.v1 == v then (if getB12 bm i1 then newV else v, i1 + 1) else (c.v1, i1)
    let (v2, i3) := if c.v2 == v then (if getB12 bm i2 then newV else v, i2 + 1) else (c.v2, i2)
    (v0, c.s0, v1, c.s1, v2, c.s2) :: splitF v bm newV t i3

def subMasks : List (List ℕ) := [[], [], [], [], [6, 10, 12], [6, 10, 12, 14, 18, 20, 22, 24, 26, 28], [6, 10, 12, 14, 18, 20, 22, 24, 26, 28, 30, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60], [6, 10, 12, 14, 18, 20, 22, 24, 26, 28, 30, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124], [6, 10, 12, 14, 18, 20, 22, 24, 26, 28, 30, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252], [6, 10, 12, 14, 18, 20, 22, 24, 26, 28, 30, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302, 304, 306, 308, 310, 312, 314, 316, 318, 320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 340, 342, 344, 346, 348, 350, 352, 354, 356, 358, 360, 362, 364, 366, 368, 370, 372, 374, 376, 378, 380, 382, 384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414, 416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446, 448, 450, 452, 454, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478, 480, 482, 484, 486, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508]]

def baseOf (extras : List ℕ) : List Cl3 :=
  ClB ++ extras.map (fun idx => ClB.getD idx (0, false, 0, false, 0, false))
theorem countVar3_append (v : ℕ) (L1 L2 : List Cl3) :
    countVar3 v (L1 ++ L2) = countVar3 v L1 + countVar3 v L2 := by
  induction L1 with
  | nil => simp [countVar3]
  | cons c t ih => simp only [List.cons_append, countVar3, ih]; omega

theorem countVar3_zero_mem (v : ℕ) (L : List Cl3) (h : countVar3 v L = 0) (c : Cl3) (hc : c ∈ L) :
    c.v0 ≠ v ∧ c.v1 ≠ v ∧ c.v2 ≠ v := by
  induction L with
  | nil => cases hc
  | cons d t ih =>
    simp only [countVar3] at h
    rcases List.mem_cons.mp hc with rfl | ht
    · refine ⟨?_, ?_, ?_⟩ <;> intro he <;> simp [he] at h
    · exact ih (by omega) ht

theorem splitF_noV (v : ℕ) (bm : B12) (nv : ℕ) (L : List Cl3) (i : ℕ) (h : countVar3 v L = 0) :
    splitF v bm nv L i = L := by
  induction L generalizing i with
  | nil => rfl
  | cons c t ih =>
    have hc := countVar3_zero_mem v (c :: t) h c List.mem_cons_self
    have ht : countVar3 v t = 0 := by simp only [countVar3] at h; omega
    have e0 : (c.v0 == v) = false := by simpa using hc.1
    have e1 : (c.v1 == v) = false := by simpa using hc.2.1
    have e2 : (c.v2 == v) = false := by simpa using hc.2.2
    simp only [splitF, e0, e1, e2, Bool.false_eq_true, ite_false, ih _ ht]

theorem splitF_append_noV (v : ℕ) (bm : B12) (nv : ℕ) (L1 L2 : List Cl3) (i : ℕ)
    (h : countVar3 v L2 = 0) :
    splitF v bm nv (L1 ++ L2) i = splitF v bm nv L1 i ++ L2 := by
  induction L1 generalizing i with
  | nil => rw [List.nil_append, splitF_noV v bm nv L2 i h]; rfl
  | cons c t ih =>
    simp only [List.cons_append, splitF]
    split <;> split <;> split <;> simp [ih]

theorem mem_splitF_noV (v : ℕ) (bm : B12) (nv : ℕ) (L : List Cl3) (i : ℕ) (c : Cl3)
    (hc : c ∈ L) (hv : c.v0 ≠ v ∧ c.v1 ≠ v ∧ c.v2 ≠ v) : c ∈ splitF v bm nv L i := by
  induction L generalizing i with
  | nil => cases hc
  | cons d t ih =>
    rcases List.mem_cons.mp hc with rfl | ht
    · have e0 : (c.v0 == v) = false := by simpa using hv.1
      have e1 : (c.v1 == v) = false := by simpa using hv.2.1
      have e2 : (c.v2 == v) = false := by simpa using hv.2.2
      simp only [splitF, e0, e1, e2, Bool.false_eq_true, ite_false]
      exact List.mem_cons_self
    · simp only [splitF]
      split <;> split <;> split <;> exact List.mem_cons_of_mem _ (ih _ ht)

theorem satAll_iff (b : ℕ) (L : List Cl3) : satAll b L = true ↔ ∀ c ∈ L, okC b c = true := by
  simp [satAll, List.all_eq_true]

theorem satAll_append_of_sub (b : ℕ) (L E : List Cl3) (h : satAll b L = true) (hs : ∀ c ∈ E, c ∈ L) :
    satAll b (L ++ E) = true := by
  rw [satAll_iff] at h ⊢
  intro c hc
  rcases List.mem_append.mp hc with h1 | h2
  · exact h c h1
  · exact h c (hs c h2)

theorem satAll_sound (b : ℕ) (Cp : List Cl3) (q : ℕ → ℕ)
    (hsat : satAll b (Cp.map (Cl3.mapV q)) = true) :
    ∀ c < (Cp.map Cl3.toList).length, naeL (Cp.map Cl3.toList) (fun u => b.testBit (q u)) c := by
  have hall : ∀ cl ∈ Cp,
      ((b.testBit (q cl.v0) != cl.s0) != (b.testBit (q cl.v1) != cl.s1)) ||
      ((b.testBit (q cl.v0) != cl.s0) != (b.testBit (q cl.v2) != cl.s2)) = true := by
    intro cl hcl
    exact (satAll_iff b _).mp hsat (Cl3.mapV q cl) (List.mem_map_of_mem hcl)
  intro c hc
  have hc' : c < Cp.length := by simpa using hc
  have hmem : Cp[c] ∈ Cp := List.getElem_mem hc'
  have hcl := hall Cp[c] hmem
  have hget : (Cp.map Cl3.toList).getD c [] = Cp[c].toList := by
    rw [List.getD_eq_getElem _ _ hc, List.getElem_map]
  unfold naeL; rw [hget]
  set cl := Cp[c]
  have hlit : ∀ (v : ℕ) (s : Bool), (2 * v + if s then 1 else 0) / 2 = v ∧ ((2 * v + if s then 1 else 0) % 2 == 1) = s := by
    intro v s; cases s
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp; omega, by simp⟩
  simp only [Bool.or_eq_true, bne_iff_ne] at hcl
  rcases hcl with h01 | h02
  · refine ⟨0, by simp [Cl3.toList], 1, by simp [Cl3.toList], ?_⟩
    simp only [Cl3.toList, List.getD_cons_zero, List.getD_cons_succ, (hlit cl.v0 cl.s0).1, (hlit cl.v0 cl.s0).2, (hlit cl.v1 cl.s1).1, (hlit cl.v1 cl.s1).2]
    simpa using h01
  · refine ⟨0, by simp [Cl3.toList], 2, by simp [Cl3.toList], ?_⟩
    simp only [Cl3.toList, List.getD_cons_zero, List.getD_cons_succ, (hlit cl.v0 cl.s0).1, (hlit cl.v0 cl.s0).2, (hlit cl.v2 cl.s2).1, (hlit cl.v2 cl.s2).2]
    simpa using h02

def occCountEq (q : ℕ → ℕ) (v0 : ℕ) : List Cl3 → ℕ
  | [] => 0
  | c :: t =>
    (if q c.v0 == v0 then 1 else 0) +
    (if q c.v1 == v0 then 1 else 0) +
    (if q c.v2 == v0 then 1 else 0) + occCountEq q v0 t

theorem countVar3_mapV (q : ℕ → ℕ) (v0 : ℕ) (L : List Cl3) :
    countVar3 v0 (L.map (Cl3.mapV q)) = occCountEq q v0 L := by
  induction L with
  | nil => rfl
  | cons c t ih => simp [countVar3, occCountEq, Cl3.mapV, Cl3.v0, Cl3.v1, Cl3.v2, ih]

def occCountU (u : ℕ) : List Cl3 → ℕ
  | [] => 0
  | c :: t =>
    (if c.v0 == u then 1 else 0) +
    (if c.v1 == u then 1 else 0) +
    (if c.v2 == u then 1 else 0) + occCountU u t

def firstVarOf (q : ℕ → ℕ) (v0 : ℕ) : List Cl3 → Option ℕ
  | [] => none
  | c :: t =>
    if q c.v0 == v0 then some c.v0
    else if q c.v1 == v0 then some c.v1
    else if q c.v2 == v0 then some c.v2
    else firstVarOf q v0 t

def buildMaskAux (q : ℕ → ℕ) (v0 u0 : ℕ) : List Cl3 → ℕ → ℕ
  | [], _ => 0
  | c :: t, i =>
    let d0 := if q c.v0 == v0 then 1 else 0
    let d1 := if q c.v1 == v0 then 1 else 0
    let d2 := if q c.v2 == v0 then 1 else 0
    let b0 := if q c.v0 == v0 && c.v0 != u0 then 1 <<< i else 0
    let b1 := if q c.v1 == v0 && c.v1 != u0 then 1 <<< (i + d0) else 0
    let b2 := if q c.v2 == v0 && c.v2 != u0 then 1 <<< (i + d0 + d1) else 0
    b0 ||| (b1 ||| (b2 ||| buildMaskAux q v0 u0 t (i + d0 + d1 + d2)))

def popCountB (d m : ℕ) : ℕ :=
  ((List.range d).filter (fun i => m.testBit i)).length

theorem mem_subMasks_check : ∀ dl : Fin 10, ∀ m : Fin 512,
    4 ≤ dl.val → m.val < 2 ^ dl.val → m.val.testBit 0 = false →
    2 ≤ popCountB dl.val m.val → popCountB dl.val m.val ≤ dl.val - 2 →
    m.val ∈ subMasks.getD dl.val [] := by decide +kernel

theorem buildMaskAux_lt (q : ℕ → ℕ) (v0 u0 : ℕ) (L : List Cl3) (i : ℕ) :
    buildMaskAux q v0 u0 L i < 2 ^ (i + occCountEq q v0 L) := by
  induction L generalizing i with
  | nil => simp [buildMaskAux, occCountEq]
  | cons c t ih =>
    simp only [buildMaskAux, occCountEq]
    have hshift : ∀ k m, k < m → (1 <<< k) < 2 ^ m := by
      intro k m hkm; rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hkm
    set d0 := if q c.v0 == v0 then 1 else 0
    set d1 := if q c.v1 == v0 then 1 else 0
    set d2 := if q c.v2 == v0 then 1 else 0
    set tot := i + (d0 + d1 + d2 + occCountEq q v0 t)
    have htail : buildMaskAux q v0 u0 t (i + d0 + d1 + d2) < 2 ^ tot := by
      have := ih (i + d0 + d1 + d2)
      rwa [show i + d0 + d1 + d2 + occCountEq q v0 t = tot by omega] at this
    have hb0 : (if q c.v0 == v0 && c.v0 != u0 then 1 <<< i else 0) < 2 ^ tot := by
      split_ifs with h0
      · apply hshift; have h0' : (q c.v0 == v0) = true := (Bool.and_eq_true _ _).mp h0 |>.1
        simp only [d0, h0', ↓reduceIte, tot]; omega
      · exact Nat.pos_of_ne_zero (by positivity)
    have hb1 : (if q c.v1 == v0 && c.v1 != u0 then 1 <<< (i + d0) else 0) < 2 ^ tot := by
      split_ifs with h1
      · apply hshift; have h1' : (q c.v1 == v0) = true := (Bool.and_eq_true _ _).mp h1 |>.1
        simp only [d1, h1', ↓reduceIte, tot]; omega
      · exact Nat.pos_of_ne_zero (by positivity)
    have hb2 : (if q c.v2 == v0 && c.v2 != u0 then 1 <<< (i + d0 + d1) else 0) < 2 ^ tot := by
      split_ifs with h2
      · apply hshift; have h2' : (q c.v2 == v0) = true := (Bool.and_eq_true _ _).mp h2 |>.1
        simp only [d2, h2', ↓reduceIte, tot]; omega
      · exact Nat.pos_of_ne_zero (by positivity)
    exact Nat.or_lt_two_pow hb0 (Nat.or_lt_two_pow hb1 (Nat.or_lt_two_pow hb2 htail))

theorem buildMaskAux_testBit_lt (q : ℕ → ℕ) (v0 u0 : ℕ) (L : List Cl3) (i j : ℕ) (hj : j < i) :
    (buildMaskAux q v0 u0 L i).testBit j = false := by
  induction L generalizing i with
  | nil => simp [buildMaskAux]
  | cons c t ih =>
    simp only [buildMaskAux]
    set d0 := if q c.v0 == v0 then 1 else 0
    set d1 := if q c.v1 == v0 then 1 else 0
    set d2 := if q c.v2 == v0 then 1 else 0
    have hbit_shift : ∀ k, i ≤ k → ((1 : ℕ) <<< k).testBit j = false := by
      intro k hk; rw [testBit_one_shift]; simp [show k ≠ j by omega]
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, ih (i + d0 + d1 + d2) (by omega)]
    have hb0 : (if q c.v0 == v0 && c.v0 != u0 then 1 <<< i else 0).testBit j = false := by
      split_ifs; exact hbit_shift i (by omega); simp
    have hb1 : (if q c.v1 == v0 && c.v1 != u0 then 1 <<< (i + d0) else 0).testBit j = false := by
      split_ifs; exact hbit_shift (i + d0) (by omega); simp
    have hb2 : (if q c.v2 == v0 && c.v2 != u0 then 1 <<< (i + d0 + d1) else 0).testBit j = false := by
      split_ifs; exact hbit_shift (i + d0 + d1) (by omega); simp
    rw [hb0, hb1, hb2]; rfl

def occCountOther (q : ℕ → ℕ) (v0 u0 : ℕ) : List Cl3 → ℕ
  | [] => 0
  | c :: t =>
    (if q c.v0 == v0 && c.v0 != u0 then 1 else 0) +
    (if q c.v1 == v0 && c.v1 != u0 then 1 else 0) +
    (if q c.v2 == v0 && c.v2 != u0 then 1 else 0) + occCountOther q v0 u0 t

theorem buildMaskAux_pop (q : ℕ → ℕ) (v0 u0 : ℕ) (L : List Cl3) (i : ℕ) :
    ((List.range (occCountEq q v0 L)).filter (fun k => (buildMaskAux q v0 u0 L i).testBit (i + k))).length =
      occCountOther q v0 u0 L := by
  have hslot : ∀ (cond ne : Bool) (idx len tail : ℕ),
      (∀ j < idx + (if cond then 1 else 0), tail.testBit j = false) →
      ((List.range ((if cond then 1 else 0) + len)).filter (fun k =>
        ((if cond && ne then 1 <<< idx else 0) ||| tail).testBit (idx + k))).length =
      (if cond && ne then 1 else 0) + ((List.range len).filter (fun k => tail.testBit (idx + (if cond then 1 else 0) + k))).length := by
    intro cond ne idx len tail htail
    cases cond
    · simp
    · cases ne
      · simp only [↓reduceIte, Bool.true_and, Bool.false_eq_true, Nat.zero_add]
        have hrange : List.range (1 + len) = 0 :: (List.range len).map (· + 1) := by
          rw [Nat.add_comm, List.range_succ_eq_map]
        rw [hrange, List.filter_cons, List.filter_map]
        have h0 : (0 ||| tail).testBit (idx + 0) = false := by
          rw [Nat.zero_or, Nat.add_zero]; exact htail idx (by simp)
        rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]
        congr 1; apply List.filter_congr; intro k _
        simp only [Function.comp, Nat.zero_or, show idx + (k + 1) = idx + 1 + k by omega]
      · simp only [↓reduceIte, Bool.true_and]
        have hrange : List.range (1 + len) = 0 :: (List.range len).map (· + 1) := by
          rw [Nat.add_comm, List.range_succ_eq_map]
        rw [hrange, List.filter_cons, List.filter_map]
        have h0 : (1 <<< idx ||| tail).testBit (idx + 0) = true := by
          rw [Nat.add_zero, Nat.testBit_or, testBit_one_shift]; simp
        rw [h0]; simp only [↓reduceIte, List.length_cons, List.length_map]
        rw [Nat.add_comm 1]; congr 1; congr 1; apply List.filter_congr; intro k _
        simp only [Function.comp]
        rw [Nat.testBit_or, testBit_one_shift, show idx + (k + 1) = idx + 1 + k by omega]
        rw [decide_eq_false (by omega)]; rfl
  induction L generalizing i with
  | nil => simp [occCountEq, occCountOther]
  | cons c t ih =>
    simp only [buildMaskAux, occCountEq, occCountOther]
    set d0 := if q c.v0 == v0 then 1 else 0
    set d1 := if q c.v1 == v0 then 1 else 0
    set d2 := if q c.v2 == v0 then 1 else 0
    set b0 := if q c.v0 == v0 && c.v0 != u0 then 1 <<< i else 0
    set b1 := if q c.v1 == v0 && c.v1 != u0 then 1 <<< (i + d0) else 0
    set b2 := if q c.v2 == v0 && c.v2 != u0 then 1 <<< (i + d0 + d1) else 0
    set tail := buildMaskAux q v0 u0 t (i + d0 + d1 + d2)
    have hlt_tail : ∀ j < i + d0 + d1 + d2, tail.testBit j = false := fun j hj => buildMaskAux_testBit_lt q v0 u0 t _ j hj
    have hlt_2 : ∀ j < i + d0 + d1, (b2 ||| tail).testBit j = false := by
      intro j hj; rw [Nat.testBit_or, hlt_tail j (by omega), Bool.or_false]
      simp only [b2]; split_ifs; rw [testBit_one_shift]; simp [show i + d0 + d1 ≠ j by omega]; simp
    have hlt_1 : ∀ j < i + d0, (b1 ||| (b2 ||| tail)).testBit j = false := by
      intro j hj; rw [Nat.testBit_or, hlt_2 j (by omega), Bool.or_false]
      simp only [b1]; split_ifs; rw [testBit_one_shift]; simp [show i + d0 ≠ j by omega]; simp
    have heq_len : d0 + d1 + d2 + occCountEq q v0 t = d0 + (d1 + (d2 + occCountEq q v0 t)) := by omega
    rw [heq_len]
    rw [hslot (q c.v0 == v0) (c.v0 != u0) i (d1 + (d2 + occCountEq q v0 t)) (b1 ||| (b2 ||| tail)) hlt_1]
    rw [hslot (q c.v1 == v0) (c.v1 != u0) (i + d0) (d2 + occCountEq q v0 t) (b2 ||| tail) hlt_2]
    rw [hslot (q c.v2 == v0) (c.v2 != u0) (i + d0 + d1) (occCountEq q v0 t) tail hlt_tail]
    rw [ih (i + d0 + d1 + d2)]; omega

theorem buildMaskAux_bit0_false (q : ℕ → ℕ) (v0 u0 : ℕ) (L : List Cl3)
    (hfirst : firstVarOf q v0 L = some u0) : (buildMaskAux q v0 u0 L 0).testBit 0 = false := by
  induction L with
  | nil => simp [firstVarOf] at hfirst
  | cons c t ih =>
    simp only [firstVarOf] at hfirst
    simp only [buildMaskAux]
    set d0 := if q c.v0 == v0 then 1 else 0
    set d1 := if q c.v1 == v0 then 1 else 0
    set d2 := if q c.v2 == v0 then 1 else 0
    have hshift_pos : ∀ k, 1 ≤ k → ((1 : ℕ) <<< k).testBit 0 = false := by
      intro k hk; rw [testBit_one_shift]; simp [show k ≠ 0 by omega]
    by_cases h0 : (q c.v0 == v0) = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at hfirst; subst hfirst
      have hd0 : d0 = 1 := by simp [d0, h0]
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, buildMaskAux_testBit_lt q v0 c.v0 t _ 0 (by omega)]
      have hb0 : (if q c.v0 == v0 && c.v0 != c.v0 then 1 <<< 0 else 0).testBit 0 = false := by simp
      have hb1 : (if q c.v1 == v0 && c.v1 != c.v0 then 1 <<< (0 + d0) else 0).testBit 0 = false := by
        split_ifs; exact hshift_pos _ (by omega); simp
      have hb2 : (if q c.v2 == v0 && c.v2 != c.v0 then 1 <<< (0 + d0 + d1) else 0).testBit 0 = false := by
        split_ifs; exact hshift_pos _ (by omega); simp
      rw [hb0, hb1, hb2]; rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hfirst
      have hd0 : d0 = 0 := by simp [d0, h0]
      have hb0 : (if q c.v0 == v0 && c.v0 != u0 then 1 <<< 0 else 0).testBit 0 = false := by simp [h0]
      by_cases h1 : (q c.v1 == v0) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hfirst; subst hfirst
        have hd1 : d1 = 1 := by simp [d1, h1]
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, buildMaskAux_testBit_lt q v0 c.v1 t _ 0 (by omega)]
        have hb1 : (if q c.v1 == v0 && c.v1 != c.v1 then 1 <<< (0 + d0) else 0).testBit 0 = false := by simp
        have hb2 : (if q c.v2 == v0 && c.v2 != c.v1 then 1 <<< (0 + d0 + d1) else 0).testBit 0 = false := by
          split_ifs; exact hshift_pos _ (by omega); simp
        rw [hb0, hb1, hb2]; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hfirst
        have hd1 : d1 = 0 := by simp [d1, h1]
        have hb1 : (if q c.v1 == v0 && c.v1 != u0 then 1 <<< (0 + d0) else 0).testBit 0 = false := by simp [h1]
        by_cases h2 : (q c.v2 == v0) = true
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hfirst; subst hfirst
          have hd2 : d2 = 1 := by simp [d2, h2]
          rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, buildMaskAux_testBit_lt q v0 c.v2 t _ 0 (by omega)]
          have hb2 : (if q c.v2 == v0 && c.v2 != c.v2 then 1 <<< (0 + d0 + d1) else 0).testBit 0 = false := by simp
          rw [hb0, hb1, hb2]; rfl
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hfirst
          have hd2 : d2 = 0 := by simp [d2, h2]
          have hb2 : (if q c.v2 == v0 && c.v2 != u0 then 1 <<< (0 + d0 + d1) else 0).testBit 0 = false := by simp [h2]
          rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hb0, hb1, hb2]
          simp only [Bool.false_or, hd0, hd1, hd2, Nat.add_zero]
          exact ih hfirst

theorem splitF_mapV (q : ℕ → ℕ) (v0 u0 nv : ℕ) (L : List Cl3) (i : ℕ) (m : ℕ)
    (hsize : i + occCountEq q v0 L ≤ 12)
    (hbits : ∀ j, i ≤ j → j < i + occCountEq q v0 L → m.testBit j = (buildMaskAux q v0 u0 L i).testBit j) :
    splitF v0 (unpack12 m) nv (L.map (Cl3.mapV q)) i =
      L.map (Cl3.mapV (fun u => if q u = v0 ∧ u ≠ u0 then nv else q u)) := by
  induction L generalizing i with
  | nil => rfl
  | cons c t ih =>
    simp only [List.map_cons, splitF, Cl3.mapV, Cl3.v0, Cl3.s0, Cl3.v1, Cl3.s1, Cl3.v2, Cl3.s2]
    simp only [occCountEq] at hsize hbits
    set d0 := if q c.v0 == v0 then 1 else 0
    set d1 := if q c.v1 == v0 then 1 else 0
    set d2 := if q c.v2 == v0 then 1 else 0
    have hb_def : buildMaskAux q v0 u0 (c :: t) i =
        (if q c.v0 == v0 && c.v0 != u0 then 1 <<< i else 0) |||
        ((if q c.v1 == v0 && c.v1 != u0 then 1 <<< (i + d0) else 0) |||
         ((if q c.v2 == v0 && c.v2 != u0 then 1 <<< (i + d0 + d1) else 0) |||
          buildMaskAux q v0 u0 t (i + d0 + d1 + d2))) := rfl
    have hlt_tail : ∀ j < i + d0 + d1 + d2, (buildMaskAux q v0 u0 t (i + d0 + d1 + d2)).testBit j = false :=
      fun j hj => buildMaskAux_testBit_lt q v0 u0 t _ j hj
    have hbit0 : (q c.v0 == v0) = true → getB12 (unpack12 m) i = (c.v0 != u0) := by
      intro h0
      have hi12 : i < 12 := by simp only [d0, h0, ↓reduceIte] at hsize; omega
      rw [getB12_unpack12 m i hi12, hbits i (by omega) (by simp only [d0, h0, ↓reduceIte]; omega), hb_def]
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hlt_tail i (by simp only [d0, h0, ↓reduceIte]; omega)]
      have h1f : (if q c.v1 == v0 && c.v1 != u0 then 1 <<< (i + d0) else 0).testBit i = false := by
        split_ifs
        · rw [testBit_one_shift]; exact decide_eq_false (by simp only [d0, h0, ↓reduceIte]; omega)
        · simp
      have h2f : (if q c.v2 == v0 && c.v2 != u0 then 1 <<< (i + d0 + d1) else 0).testBit i = false := by
        split_ifs
        · rw [testBit_one_shift]; exact decide_eq_false (by simp only [d0, h0, ↓reduceIte]; omega)
        · simp
      rw [h1f, h2f]; simp only [h0, Bool.true_and, Bool.or_false]
      cases c.v0 != u0 <;> simp
    have hbit1 : (q c.v1 == v0) = true → getB12 (unpack12 m) (i + d0) = (c.v1 != u0) := by
      intro h1
      have hi12 : i + d0 < 12 := by simp only [d1, h1, ↓reduceIte] at hsize; omega
      rw [getB12_unpack12 m (i + d0) hi12, hbits (i + d0) (by omega) (by simp only [d1, h1, ↓reduceIte]; omega), hb_def]
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hlt_tail (i + d0) (by simp only [d1, h1, ↓reduceIte]; omega)]
      have h0f : (if q c.v0 == v0 && c.v0 != u0 then 1 <<< i else 0).testBit (i + d0) = false := by
        split_ifs with h0
        · have h0' : (q c.v0 == v0) = true := (Bool.and_eq_true _ _).mp h0 |>.1
          rw [testBit_one_shift]; exact decide_eq_false (by simp only [d0, h0', ↓reduceIte]; omega)
        · simp
      have h2f : (if q c.v2 == v0 && c.v2 != u0 then 1 <<< (i + d0 + d1) else 0).testBit (i + d0) = false := by
        split_ifs
        · rw [testBit_one_shift]; exact decide_eq_false (by simp only [d1, h1, ↓reduceIte]; omega)
        · simp
      rw [h0f, h2f]; simp only [h1, Bool.true_and, Bool.false_or, Bool.or_false]
      cases c.v1 != u0 <;> simp
    have hbit2 : (q c.v2 == v0) = true → getB12 (unpack12 m) (i + d0 + d1) = (c.v2 != u0) := by
      intro h2
      have hi12 : i + d0 + d1 < 12 := by simp only [d2, h2, ↓reduceIte] at hsize; omega
      rw [getB12_unpack12 m (i + d0 + d1) hi12, hbits (i + d0 + d1) (by omega) (by simp only [d2, h2, ↓reduceIte]; omega), hb_def]
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, hlt_tail (i + d0 + d1) (by simp only [d2, h2, ↓reduceIte]; omega)]
      have h0f : (if q c.v0 == v0 && c.v0 != u0 then 1 <<< i else 0).testBit (i + d0 + d1) = false := by
        split_ifs with h0
        · have h0' : (q c.v0 == v0) = true := (Bool.and_eq_true _ _).mp h0 |>.1
          rw [testBit_one_shift]; exact decide_eq_false (by simp only [d0, h0', ↓reduceIte]; omega)
        · simp
      have h1f : (if q c.v1 == v0 && c.v1 != u0 then 1 <<< (i + d0) else 0).testBit (i + d0 + d1) = false := by
        split_ifs with h1
        · have h1' : (q c.v1 == v0) = true := (Bool.and_eq_true _ _).mp h1 |>.1
          rw [testBit_one_shift]; exact decide_eq_false (by simp only [d1, h1', ↓reduceIte]; omega)
        · simp
      rw [h0f, h1f]; simp only [h2, Bool.true_and, Bool.false_or, Bool.or_false]
      cases c.v2 != u0 <;> simp
    have hs0 : (if q c.v0 == v0 then (if getB12 (unpack12 m) i = true then nv else v0, i + 1) else (q c.v0, i)) =
        (if q c.v0 = v0 ∧ c.v0 ≠ u0 then nv else q c.v0, i + d0) := by
      by_cases h0 : q c.v0 = v0
      · have h0b : (q c.v0 == v0) = true := beq_iff_eq.mpr h0
        have hd0 : d0 = 1 := by simp [d0, h0b]
        simp only [h0b, ↓reduceIte, hd0, hbit0 h0b]
        rw [h0]; by_cases hu : c.v0 = u0 <;> simp [hu]
      · have h0b : (q c.v0 == v0) = false := beq_false_of_ne h0
        have hd0 : d0 = 0 := by simp [d0, h0b]
        simp [h0b, hd0, h0]
    have hs1 : (if q c.v1 == v0 then (if getB12 (unpack12 m) (i + d0) = true then nv else v0, i + d0 + 1) else (q c.v1, i + d0)) =
        (if q c.v1 = v0 ∧ c.v1 ≠ u0 then nv else q c.v1, i + d0 + d1) := by
      by_cases h1 : q c.v1 = v0
      · have h1b : (q c.v1 == v0) = true := beq_iff_eq.mpr h1
        have hd1 : d1 = 1 := by simp [d1, h1b]
        simp only [h1b, ↓reduceIte, hd1, hbit1 h1b]
        rw [h1]; by_cases hu : c.v1 = u0 <;> simp [hu]
      · have h1b : (q c.v1 == v0) = false := beq_false_of_ne h1
        have hd1 : d1 = 0 := by simp [d1, h1b]
        simp [h1b, hd1, h1]
    have hs2 : (if q c.v2 == v0 then (if getB12 (unpack12 m) (i + d0 + d1) = true then nv else v0, i + d0 + d1 + 1) else (q c.v2, i + d0 + d1)) =
        (if q c.v2 = v0 ∧ c.v2 ≠ u0 then nv else q c.v2, i + d0 + d1 + d2) := by
      by_cases h2 : q c.v2 = v0
      · have h2b : (q c.v2 == v0) = true := beq_iff_eq.mpr h2
        have hd2 : d2 = 1 := by simp [d2, h2b]
        simp only [h2b, ↓reduceIte, hd2, hbit2 h2b]
        rw [h2]; by_cases hu : c.v2 = u0 <;> simp [hu]
      · have h2b : (q c.v2 == v0) = false := beq_false_of_ne h2
        have hd2 : d2 = 0 := by simp [d2, h2b]
        simp [h2b, hd2, h2]
    rw [hs0]; dsimp only; rw [hs1]; dsimp only; rw [hs2]; dsimp only
    congr 1
    apply ih (i + d0 + d1 + d2) (by omega)
    intro j hj1 hj2
    rw [hbits j (by omega) (by omega), hb_def]
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]
    have h0f : (if q c.v0 == v0 && c.v0 != u0 then 1 <<< i else 0).testBit j = false := by
      split_ifs with h0
      · have h0' : (q c.v0 == v0) = true := (Bool.and_eq_true _ _).mp h0 |>.1
        rw [testBit_one_shift]; simp [show i ≠ j by simp only [d0, h0', ↓reduceIte] at hj1; omega]
      · simp
    have h1f : (if q c.v1 == v0 && c.v1 != u0 then 1 <<< (i + d0) else 0).testBit j = false := by
      split_ifs with h1
      · have h1' : (q c.v1 == v0) = true := (Bool.and_eq_true _ _).mp h1 |>.1
        rw [testBit_one_shift]; simp [show i + d0 ≠ j by simp only [d1, h1', ↓reduceIte] at hj1; omega]
      · simp
    have h2f : (if q c.v2 == v0 && c.v2 != u0 then 1 <<< (i + d0 + d1) else 0).testBit j = false := by
      split_ifs with h2
      · have h2' : (q c.v2 == v0) = true := (Bool.and_eq_true _ _).mp h2 |>.1
        rw [testBit_one_shift]; simp [show i + d0 + d1 ≠ j by simp only [d2, h2', ↓reduceIte] at hj1; omega]
      · simp
    rw [h0f, h1f, h2f]; simp

theorem occCountU_le_eq (q : ℕ → ℕ) (v0 u : ℕ) (hqu : q u = v0) (L : List Cl3) :
    occCountU u L ≤ occCountEq q v0 L := by
  induction L with
  | nil => simp [occCountU, occCountEq]
  | cons c t ih =>
    simp only [occCountU, occCountEq]
    have hle : ∀ x, (if x == u then 1 else 0) ≤ (if q x == v0 then 1 else 0) := by
      intro x; by_cases hx : x = u <;> simp [hx, hqu]
    have := hle c.v0; have := hle c.v1; have := hle c.v2; omega

theorem occCount_add (q : ℕ → ℕ) (v0 u0 : ℕ) (hqu0 : q u0 = v0) (L : List Cl3) :
    occCountU u0 L + occCountOther q v0 u0 L = occCountEq q v0 L := by
  induction L with
  | nil => simp [occCountU, occCountOther, occCountEq]
  | cons c t ih =>
    simp only [occCountU, occCountOther, occCountEq]
    have h1 : ∀ x, (if x == u0 then 1 else 0) + (if q x == v0 && x != u0 then 1 else 0) = (if q x == v0 then 1 else 0) := by
      intro x; by_cases hx : x = u0
      · subst hx; simp [hqu0]
      · by_cases hq : q x = v0 <;> simp [hx, hq]
    have := h1 c.v0; have := h1 c.v1; have := h1 c.v2; omega

theorem occCountU_le_other (q : ℕ → ℕ) (v0 u0 u1 : ℕ) (hqu1 : q u1 = v0) (hne : u1 ≠ u0) (L : List Cl3) :
    occCountU u1 L ≤ occCountOther q v0 u0 L := by
  induction L with
  | nil => simp [occCountU, occCountOther]
  | cons c t ih =>
    simp only [occCountU, occCountOther]
    have h1 : ∀ x, (if x == u1 then 1 else 0) ≤ (if q x == v0 && x != u0 then 1 else 0) := by
      intro x; by_cases hx : x = u1
      · subst hx; simp [hqu1, hne]
      · simp [hx]
    have := h1 c.v0; have := h1 c.v1; have := h1 c.v2; omega

theorem firstVarOf_spec (q : ℕ → ℕ) (v0 : ℕ) (L : List Cl3) (hpos : 0 < occCountEq q v0 L) :
    ∃ u0, firstVarOf q v0 L = some u0 ∧ q u0 = v0 ∧ ∃ c ∈ L, c.v0 = u0 ∨ c.v1 = u0 ∨ c.v2 = u0 := by
  induction L with
  | nil => simp [occCountEq] at hpos
  | cons c t ih =>
    simp only [firstVarOf, occCountEq] at hpos ⊢
    by_cases h0 : (q c.v0 == v0) = true
    · exact ⟨c.v0, by simp [h0], beq_iff_eq.mp h0, c, List.mem_cons_self, Or.inl rfl⟩
    · by_cases h1 : (q c.v1 == v0) = true
      · exact ⟨c.v1, by simp [h0, h1], beq_iff_eq.mp h1, c, List.mem_cons_self, Or.inr (Or.inl rfl)⟩
      · by_cases h2 : (q c.v2 == v0) = true
        · exact ⟨c.v2, by simp [h0, h1, h2], beq_iff_eq.mp h2, c, List.mem_cons_self, Or.inr (Or.inr rfl)⟩
        · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
          obtain ⟨u0, hf, hqu, cl, hcl, hor⟩ := ih (by omega)
          exact ⟨u0, hf, hqu, cl, List.mem_cons_of_mem _ hcl, hor⟩

def clW : List (List ℕ) := [[265442105700, 155094325444, 148795714314], [75183494182, 212622447652, 219087986748], [68774641668, 125930149044, 207849416738, 127867885940, 108465345588, 52012947700, 51877746820, 47792682036, 34379258884, 108993803316, 108500997148], [193220451268, 215332118532, 77893165068, 877393932, 55781497804], [], [210508567556, 171816115204, 75183494180, 9140075556, 215332118532, 73036059684, 180397636612, 38672127012, 60076465148, 215332052998, 197515418572, 146579028996, 73069614116, 42958683172, 210013391622], [], [], [265222951972, 17489126274, 163518014082], [70922240516, 138318374922, 110612551204, 248051504164, 625658370, 184709313572, 879421962, 47253583396], [], [], [193253999564, 219087986748, 77318421540, 196722557796, 55781497804], [], [], [], [128003152228, 155094259908], [206213595140, 60609174468, 198047996868, 68774772740, 198050094020, 198584867780, 47253713956, 61146045380, 60611271620], [108465083428, 877107204, 138316347396, 109261952060], [], [108465869860, 17655371972, 155093276868], [], [75183494180, 210470818852, 110616712228, 26790501316, 26824049604], [155094259908, 110620906532, 109278762020, 190527740100, 60611271620, 155631130820, 191064611012, 189451901124, 55781530564, 248051471396, 198041835972, 246709326884, 138049906698], [138316060676, 72574438182, 68774772740, 206196948996, 893884420, 246700938276], [9175719946, 146581120010, 9175721994], [], [], [263075468324, 156891014082, 196722563940, 877369348, 206196957188, 137511032836, 137511041028, 109278729252], [18056976388, 109270373412], [244830557220, 206742183948], [263075468324, 110612550692], [193254005708, 193220451276, 215332053030], [], [], [], []]
def clCnt : List ℕ := [4, 4, 8, 5, 2, 7, 7, 7, 4, 6, 2, 2, 5, 2, 3, 6, 4, 6, 5, 3, 4, 3, 5, 7, 6, 4, 3, 2, 7, 4, 4, 4, 4, 3, 2, 2, 3]
def clOK : List Bool := [true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]
def ent1 : List (List (ℕ × List ℕ)) := []
def ent2 : List (List (List (ℕ × List ℕ))) := []

def verB (F : List Cl3) (x : ℕ) (ws : List ℕ) : Bool :=
  (subMasks.getD (countVar3 x F) []).all
    (fun m => ws.any (fun w => satAll w (splitF x (unpack12 m) 37 F 0)))

theorem verB_sound (F : List Cl3) (x : ℕ) (ws : List ℕ) (h : verB F x ws = true) :
    ∀ m ∈ subMasks.getD (countVar3 x F) [], ∃ w : ℕ, satAll w (splitF x (unpack12 m) 37 F 0) = true := by
  intro m hm
  simp only [verB, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨w, _, hw⟩ := h m hm
  exact ⟨w, hw⟩

theorem verB_transfer (L E : List Cl3) (x : ℕ) (ws : List ℕ) (hE : countVar3 x E = 0)
    (hsub : ∀ c ∈ E, c ∈ L) (h : verB L x ws = true) : verB (L ++ E) x ws = true := by
  simp only [verB, List.all_eq_true, List.any_eq_true] at h ⊢
  rw [countVar3_append, hE, Nat.add_zero]
  intro m hm
  obtain ⟨w, hw, hs⟩ := h m hm
  refine ⟨w, hw, ?_⟩
  rw [splitF_append_noV x _ 37 L E 0 hE]
  exact satAll_append_of_sub w _ E hs
    (fun c hc => mem_splitF_noV x _ 37 L 0 c (hsub c hc) (countVar3_zero_mem x E hE c hc))

def noX (x : ℕ) (c : Cl3) : Bool := (c.v0 != x) && (c.v1 != x) && (c.v2 != x)

theorem mem_split_filter (x : ℕ) (bm : B12) (nv : ℕ) (F : List Cl3) (i : ℕ) :
    ∀ d ∈ splitF x bm nv F i, d ∈ F.filter (noX x) ∨
      d ∈ splitF x bm nv (F.filter (fun c => !noX x c)) i := by
  induction F generalizing i with
  | nil => intro d hd; cases hd
  | cons c t ih =>
    intro d hd
    by_cases h : noX x c = true
    · have h' : c.v0 ≠ x ∧ c.v1 ≠ x ∧ c.v2 ≠ x := by
        simp only [noX, Bool.and_eq_true, bne_iff_ne] at h; exact ⟨h.1.1, h.1.2, h.2⟩
      have e0 : (c.v0 == x) = false := by simpa using h'.1
      have e1 : (c.v1 == x) = false := by simpa using h'.2.1
      have e2 : (c.v2 == x) = false := by simpa using h'.2.2
      simp only [splitF, e0, e1, e2, Bool.false_eq_true, ite_false] at hd
      rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by simp [h])]
      rcases List.mem_cons.mp hd with rfl | ht
      · exact Or.inl List.mem_cons_self
      · rcases ih i d ht with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h1
    · rw [List.filter_cons_of_neg h, List.filter_cons_of_pos (by simpa using h)]
      simp only [splitF] at hd ⊢
      revert hd
      split <;> split <;> split <;>
      · intro hd
        rcases List.mem_cons.mp hd with rfl | ht
        · exact Or.inr List.mem_cons_self
        · rcases ih _ d ht with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h1)

def verB2 (F : List Cl3) (x : ℕ) (ws : List ℕ) : Bool :=
  ws.all (fun w => satAll w (F.filter (noX x))) &&
  (subMasks.getD (countVar3 x F) []).all
    (fun m => ws.any (fun w => satAll w (splitF x (unpack12 m) 37 (F.filter (fun c => !noX x c)) 0)))

theorem verB2_sound (F : List Cl3) (x : ℕ) (ws : List ℕ) (h : verB2 F x ws = true) :
    ∀ m ∈ subMasks.getD (countVar3 x F) [], ∃ w : ℕ, satAll w (splitF x (unpack12 m) 37 F 0) = true := by
  intro m hm
  simp only [verB2, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨w, hw, hs⟩ := h.2 m hm
  refine ⟨w, ?_⟩
  have hH := h.1 w hw
  rw [satAll_iff] at hH hs ⊢
  intro d hd
  rcases mem_split_filter x _ 37 F 0 d hd with h1 | h1
  · exact hH d h1
  · exact hs d h1

theorem cp_vars_lt (Cp : List Cl3) (hsq : sq (Cp.map Cl3.toList)) :
    ∀ c ∈ Cp, c.v0 < Cp.length ∧ c.v1 < Cp.length ∧ c.v2 < Cp.length := by
  intro c hc
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
  have h1 := hsq.1 idx (by simpa using hidx)
  have hget : (Cp.map Cl3.toList).getD idx [] = Cp[idx].toList := by
    rw [List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map]
  have hlit : ∀ v (s : Bool), (2 * v + if s then 1 else 0) / 2 = v := fun v s => by cases s; simp; (simp; omega)
  refine ⟨?_, ?_, ?_⟩
  · have := h1 0 (by rw [hget]; simp [Cl3.toList]); rw [hget] at this; simpa [Cl3.toList, hlit] using this
  · have := h1 1 (by rw [hget]; simp [Cl3.toList]); rw [hget] at this; simpa [Cl3.toList, hlit] using this
  · have := h1 2 (by rw [hget]; simp [Cl3.toList]); rw [hget] at this; simpa [Cl3.toList, hlit] using this

theorem split_contra (F : List Cl3) (nv : ℕ) (Cp : List Cl3) (q : ℕ → ℕ)
    (hbad : bad (Cp.map Cl3.toList)) (hsq : sq (Cp.map Cl3.toList))
    (hdeg2 : ∀ u < Cp.length, 2 ≤ occCountU u Cp)
    (hlt10 : ∀ v, countVar3 v F < 10)
    (hmap : Cp.map (Cl3.mapV q) = F)
    (v0 ua ub : ℕ) (hua : ua < Cp.length) (hub : ub < Cp.length) (huab : ua ≠ ub)
    (hqua : q ua = v0) (hqub : q ub = v0)
    (hver : ∀ m ∈ subMasks.getD (countVar3 v0 F) [], ∃ w : ℕ,
      satAll w (splitF v0 (unpack12 m) nv F 0) = true) : False := by
  have hdl_eq : countVar3 v0 F = occCountEq q v0 Cp := by rw [← hmap, countVar3_mapV]
  have hdl_lt10 : countVar3 v0 F < 10 := hlt10 v0
  have hdl_pos : 0 < occCountEq q v0 Cp := by
    have := hdeg2 ua hua; have := occCountU_le_eq q v0 ua hqua Cp; omega
  obtain ⟨u0, hfirst, hqu0, cl0, hcl0, hor0⟩ := firstVarOf_spec q v0 Cp hdl_pos
  have hu0_lt : u0 < Cp.length := by
    have := cp_vars_lt Cp hsq cl0 hcl0
    rcases hor0 with rfl | rfl | rfl
    · exact this.1
    · exact this.2.1
    · exact this.2.2
  have hex_u1 : ∃ u1 < Cp.length, u1 ≠ u0 ∧ q u1 = v0 := by
    by_cases h : ua = u0
    · exact ⟨ub, hub, by omega, hqub⟩
    · exact ⟨ua, hua, h, hqua⟩
  obtain ⟨u1, hu1_lt, hu1_ne, hqu1⟩ := hex_u1
  have hcnt_u0 : 2 ≤ occCountU u0 Cp := hdeg2 u0 hu0_lt
  have hcnt_oth : 2 ≤ occCountOther q v0 u0 Cp :=
    le_trans (hdeg2 u1 hu1_lt) (occCountU_le_other q v0 u0 u1 hqu1 hu1_ne Cp)
  have hcnt_sum : occCountU u0 Cp + occCountOther q v0 u0 Cp = occCountEq q v0 Cp :=
    occCount_add q v0 u0 hqu0 Cp
  have hdl_ge4 : 4 ≤ countVar3 v0 F := by omega
  set mask := buildMaskAux q v0 u0 Cp 0
  have hmask_lt : mask < 2 ^ countVar3 v0 F := by
    rw [hdl_eq]; simpa using buildMaskAux_lt q v0 u0 Cp 0
  have hmask_lt512 : mask < 512 := by
    have : 2 ^ countVar3 v0 F ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hbit0 : mask.testBit 0 = false := buildMaskAux_bit0_false q v0 u0 Cp hfirst
  have hpop : popCountB (countVar3 v0 F) mask = occCountOther q v0 u0 Cp := by
    rw [hdl_eq]; unfold popCountB; simpa using buildMaskAux_pop q v0 u0 Cp 0
  have hmask_mem : mask ∈ subMasks.getD (countVar3 v0 F) [] :=
    mem_subMasks_check ⟨countVar3 v0 F, hdl_lt10⟩ ⟨mask, hmask_lt512⟩ hdl_ge4 hmask_lt hbit0
      (by dsimp only; rw [hpop]; omega) (by dsimp only; rw [hpop]; omega)
  obtain ⟨w, hw⟩ := hver mask hmask_mem
  let q' : ℕ → ℕ := fun u => if q u = v0 ∧ u ≠ u0 then nv else q u
  have hsplit_eq : splitF v0 (unpack12 mask) nv F 0 = Cp.map (Cl3.mapV q') := by
    rw [← hmap]; exact splitF_mapV q v0 u0 nv Cp 0 mask (by omega) (fun j _ _ => rfl)
  rw [hsplit_eq] at hw
  exact hbad ⟨fun u => w.testBit (q' u), satAll_sound w Cp q' hw⟩

theorem occCountEq_sum (q : ℕ → ℕ) (x N : ℕ) (L : List Cl3)
    (hL : ∀ c ∈ L, c.v0 < N ∧ c.v1 < N ∧ c.v2 < N) :
    occCountEq q x L = ∑ u ∈ (Finset.range N).filter (fun u => q u = x), occCountU u L := by
  induction L with
  | nil => simp [occCountEq, occCountU]
  | cons c t ih =>
    have hc := hL c List.mem_cons_self
    have ht := ih (fun d hd => hL d (List.mem_cons_of_mem _ hd))
    have key : ∀ y, y < N → (if q y == x then 1 else 0) =
        ∑ u ∈ (Finset.range N).filter (fun u => q u = x), (if y == u then 1 else 0) := by
      intro y hy
      simp only [beq_iff_eq]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_filter, hy]
    simp only [occCountEq, occCountU, Finset.sum_add_distrib, ← ht]
    rw [key _ hc.1, key _ hc.2.1, key _ hc.2.2]

theorem fiber_card_le_half (q : ℕ → ℕ) (x : ℕ) (Cp : List Cl3)
    (hvars : ∀ c ∈ Cp, c.v0 < Cp.length ∧ c.v1 < Cp.length ∧ c.v2 < Cp.length)
    (hdeg2 : ∀ u < Cp.length, 2 ≤ occCountU u Cp) :
    2 * ((Finset.range Cp.length).filter (fun u => q u = x)).card ≤ occCountEq q x Cp := by
  rw [occCountEq_sum q x Cp.length Cp hvars, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_range] at hu
  exact hdeg2 u hu.1

theorem finset_sum_range_list (g : ℕ → ℕ) (n : ℕ) :
    ∑ x ∈ Finset.range n, g x = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

def dupsOf (ex : List ℕ) : List Cl3 := ex.map (fun idx => ClB.getD idx (0, false, 0, false, 0, false))

theorem clOK_sound : ∀ x : Fin 37, clOK.getD x.val false = true → verB ClB x.val (clW.getD x.val []) = true := by
  decide +kernel

def entFind (ent : List (ℕ × List ℕ)) (x : ℕ) : List ℕ :=
  match ent.find? (fun e => e.1 == x) with
  | some e => e.2
  | none => []

def okX (ent : List (ℕ × List ℕ)) (ex : List ℕ) (x : ℕ) : Bool :=
  (countVar3 x (dupsOf ex) == 0 && clOK.getD x false) ||
  (!(entFind ent x).isEmpty && verB2 (baseOf ex) x (entFind ent x))

def caseEnt (ex : List ℕ) : List (ℕ × List ℕ) :=
  match ex with
  | [a] => ent1.getD a []
  | [a, c] => (ent2.getD a []).getD c []
  | _ => []

def bndSum (ex : List ℕ) : ℕ :=
  ((List.range 37).map (fun x => if okX (caseEnt ex) ex x then 1 else
    (clCnt.getD x 0 + countVar3 x (dupsOf ex)) / 2)).sum

def checkEx (ex : List ℕ) : Bool :=
  ex.all (fun i => decide (i < 53)) &&
  (List.range 37).all (fun v => decide (clCnt.getD v 0 + countVar3 v (dupsOf ex) < 10)) &&
  decide (bndSum ex < 53 + ex.length)

theorem ClB_vars_lt37 : ∀ c ∈ ClB, c.v0 < 37 ∧ c.v1 < 37 ∧ c.v2 < 37 := by decide +kernel

theorem clCnt_eq : ∀ x : Fin 37, countVar3 x.val ClB = clCnt.getD x.val 0 := by decide +kernel

theorem baseOf_eq (ex : List ℕ) : baseOf ex = ClB ++ dupsOf ex := rfl

theorem dupsOf_sub (ex : List ℕ) (hex : ∀ i ∈ ex, i < 53) : ∀ c ∈ dupsOf ex, c ∈ ClB := by
  intro c hc
  simp only [dupsOf, List.mem_map] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  have hi53 : i < ClB.length := by have := hex i hi; simpa [show ClB.length = 53 from rfl] using this
  rw [List.getD_eq_getElem _ _ hi53]; exact List.getElem_mem hi53

theorem countVar3_ge37 (v : ℕ) (hv : 37 ≤ v) (L : List Cl3) (hL : ∀ c ∈ L, c ∈ ClB) : countVar3 v L = 0 := by
  induction L with
  | nil => rfl
  | cons c t ih =>
    have hc := ClB_vars_lt37 c (hL c List.mem_cons_self)
    simp only [countVar3, ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
    simp [show c.v0 ≠ v by omega, show c.v1 ≠ v by omega, show c.v2 ≠ v by omega]

theorem cnt_base (ex : List ℕ) (x : ℕ) (hx : x < 37) :
    countVar3 x (baseOf ex) = clCnt.getD x 0 + countVar3 x (dupsOf ex) := by
  rw [baseOf_eq, countVar3_append, clCnt_eq ⟨x, hx⟩]

theorem checkEx_parts (ex : List ℕ) (h : checkEx ex = true) :
    (∀ i ∈ ex, i < 53) ∧ (∀ v, countVar3 v (baseOf ex) < 10) ∧ bndSum ex < 53 + ex.length := by
  simp only [checkEx, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨hex, hcnt⟩, hsum⟩ := h
  refine ⟨hex, ?_, hsum⟩
  intro v
  by_cases hv : v < 37
  · rw [cnt_base ex v hv]; exact hcnt v hv
  · have h0 : countVar3 v (baseOf ex) = 0 := by
      rw [baseOf_eq]
      exact countVar3_ge37 v (by omega) _ (fun c hc => by
        rcases List.mem_append.mp hc with h1 | h2
        · exact h1
        · exact dupsOf_sub ex hex c h2)
    omega

theorem okX_sound (ent : List (ℕ × List ℕ)) (ex : List ℕ) (x : ℕ) (hx : x < 37)
    (hok : okX ent ex x = true) (hex : ∀ i ∈ ex, i < 53)
    (Cp : List Cl3) (q : ℕ → ℕ)
    (hbad : bad (Cp.map Cl3.toList)) (hsq : sq (Cp.map Cl3.toList))
    (hdeg2 : ∀ u < Cp.length, 2 ≤ occCountU u Cp)
    (hlt10 : ∀ v, countVar3 v (baseOf ex) < 10)
    (hmap : Cp.map (Cl3.mapV q) = baseOf ex)
    (ua ub : ℕ) (hua : ua < Cp.length) (hub : ub < Cp.length)
    (hqua : q ua = x) (hqub : q ub = x) : ua = ub := by
  by_contra huab
  have hver : ∀ m ∈ subMasks.getD (countVar3 x (baseOf ex)) [], ∃ w : ℕ,
      satAll w (splitF x (unpack12 m) 37 (baseOf ex) 0) = true := by
    simp only [okX, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with h1 | h1
    · have hcl := clOK_sound ⟨x, hx⟩ h1.2
      exact verB_sound _ x _ (verB_transfer ClB (dupsOf ex) x _ h1.1 (dupsOf_sub ex hex) hcl)
    · exact verB2_sound _ x _ h1.2
  exact split_contra (baseOf ex) 37 Cp q hbad hsq hdeg2 hlt10 hmap x ua ub hua hub huab hqua hqub hver

theorem count_sound (ex : List ℕ) (hchk : checkEx ex = true) (Cp : List Cl3) (q : ℕ → ℕ)
    (hbad : bad (Cp.map Cl3.toList)) (hsq : sq (Cp.map Cl3.toList))
    (hdeg2 : ∀ u < Cp.length, 2 ≤ occCountU u Cp)
    (hmap : Cp.map (Cl3.mapV q) = baseOf ex)
    (hqlt : ∀ u < Cp.length, q u < 37) (hlen : Cp.length = 53 + ex.length) : False := by
  obtain ⟨hex, hlt10, hsum⟩ := checkEx_parts ex hchk
  have hvars := cp_vars_lt Cp hsq
  have hfib : Cp.length = ∑ x ∈ Finset.range 37, ((Finset.range Cp.length).filter (fun u => q u = x)).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := q) (s := Finset.range Cp.length) (t := Finset.range 37)
      (fun u hu => by simpa using hqlt u (by simpa using hu))
    simpa using this
  have hle : ∀ x ∈ Finset.range 37, ((Finset.range Cp.length).filter (fun u => q u = x)).card ≤
      (fun x => if okX (caseEnt ex) ex x then 1 else (clCnt.getD x 0 + countVar3 x (dupsOf ex)) / 2) x := by
    intro x hx
    simp only [Finset.mem_range] at hx
    dsimp only
    split_ifs with hok
    · apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      exact okX_sound (caseEnt ex) ex x hx hok hex Cp q hbad hsq hdeg2 hlt10 hmap a b ha.1 hb.1 ha.2 hb.2
    · have h2 := fiber_card_le_half q x Cp hvars hdeg2
      have : countVar3 x (baseOf ex) = occCountEq q x Cp := by rw [← hmap, countVar3_mapV]
      have h5 := cnt_base ex x hx
      omega
  have h3 := Finset.sum_le_sum hle
  rw [← hfib, finset_sum_range_list] at h3
  have h4 : Cp.length < 53 + ex.length := lt_of_le_of_lt h3 hsum
  omega

def toCl3 (C : List ℕ) : Cl3 :=
  (C.getD 0 0 / 2, C.getD 0 0 % 2 == 1,
   C.getD 1 0 / 2, C.getD 1 0 % 2 == 1,
   C.getD 2 0 / 2, C.getD 2 0 % 2 == 1)

theorem toCl3_toList (C : List ℕ) (h3 : C.length = 3) : (toCl3 C).toList = C := by
  rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at h3
  simp only [toCl3, Cl3.toList, Cl3.v0, Cl3.s0, Cl3.v1, Cl3.s1, Cl3.v2, Cl3.s2, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs with h <;> simp at h <;> omega)

theorem Cl3_toList_inj (a b : Cl3) (h : a.toList = b.toList) : a = b := by
  rcases a with ⟨a0, sa0, a1, sa1, a2, sa2⟩
  rcases b with ⟨b0, sb0, b1, sb1, b2, sb2⟩
  simp only [Cl3.toList, Cl3.v0, Cl3.s0, Cl3.v1, Cl3.s1, Cl3.v2, Cl3.s2, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2⟩ := h
  simp only [Prod.mk.injEq]
  have hpart : ∀ v1 v2 (s1 s2 : Bool), 2 * v1 + (if s1 then 1 else 0) = 2 * v2 + (if s2 then 1 else 0) → v1 = v2 ∧ s1 = s2 := by
    intro v1 v2 s1 s2 heq; cases s1 <;> cases s2 <;> simp at heq <;> exact ⟨by omega, by first | rfl | omega⟩
  have p0 := hpart _ _ _ _ h0
  have p1 := hpart _ _ _ _ h1
  have p2 := hpart _ _ _ _ h2
  exact ⟨p0.1, p0.2, p1.1, p1.2, p2.1, p2.2⟩

theorem Cl3_mapV_toList (q : ℕ → ℕ) (c : Cl3) :
    (Cl3.mapV q c).toList = c.toList.map (fun l => 2 * q (l / 2) + l % 2) := by
  rcases c with ⟨a0, sa0, a1, sa1, a2, sa2⟩
  simp only [Cl3.mapV, Cl3.toList, Cl3.v0, Cl3.s0, Cl3.v1, Cl3.s1, Cl3.v2, Cl3.s2, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  have h1 : ∀ v (s : Bool), 2 * q ((2 * v + if s then 1 else 0) / 2) + (2 * v + if s then 1 else 0) % 2 = 2 * q v + if s then 1 else 0 := by
    intro v s
    have hd : (2 * v + if s then 1 else 0) / 2 = v := by cases s; simp; simp; omega
    have hm : (2 * v + if s then 1 else 0) % 2 = if s then 1 else 0 := by cases s <;> simp
    rw [hd, hm]
  exact ⟨(h1 _ _).symm, (h1 _ _).symm, (h1 _ _).symm⟩

theorem occCountU_ge2 (L : List Cl3) (u i j : ℕ) (hij : i < j) (hj : j < L.length)
    (hi_has : L[i].v0 = u ∨ L[i].v1 = u ∨ L[i].v2 = u)
    (hj_has : L[j].v0 = u ∨ L[j].v1 = u ∨ L[j].v2 = u) :
    2 ≤ occCountU u L := by
  have hge1 : ∀ (K : List Cl3) (k : ℕ) (hk : k < K.length), (K[k].v0 = u ∨ K[k].v1 = u ∨ K[k].v2 = u) → 1 ≤ occCountU u K := by
    intro K; induction K with
    | nil => intro k hk; cases hk
    | cons hd tl ihk =>
      intro k hk hhas
      cases k with
      | zero =>
        simp only [occCountU]
        simp only [List.getElem_cons_zero] at hhas
        rcases hhas with h | h | h <;> simp [h] <;> omega
      | succ k' =>
        simp only [occCountU]
        have := ihk k' (by simpa using hk) (by simpa using hhas); omega
  induction L generalizing i j with
  | nil => cases hj
  | cons hd tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [occCountU]
        simp only [List.getElem_cons_zero] at hi_has
        have h1 : 1 ≤ (if hd.v0 == u then 1 else 0) + (if hd.v1 == u then 1 else 0) + (if hd.v2 == u then 1 else 0) := by
          rcases hi_has with h | h | h <;> simp [h] <;> omega
        have h2 := hge1 tl j' (by simpa using hj) (by simpa using hj_has)
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [occCountU]
        have := ih i' j' (by omega) (by simpa using hj) (by simpa using hi_has) (by simpa using hj_has)
        omega

theorem checkEx_cover_0 : checkEx [] = true := by decide +kernel
theorem no_fold : ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ Cl.length := by
  rintro ⟨Cp, f, ⟨hsq, hbad, hminl, honto⟩, hle⟩
  have hCl53 : Cl.length = 53 := rfl
  rw [hCl53] at hle
  let g : ℕ → ℕ := fun w => f w / 2
  let sg : ℕ → ℕ := fun w => f w % 2
  let Cp1 : List (List ℕ) := Cp.map (fun C => C.map (fun l => 2 * (l / 2) + (sg (l / 2) + l % 2) % 2))
  have hCp1_len : Cp1.length = Cp.length := by simp [Cp1]
  have hCp1_clen : ∀ c < Cp.length, (Cp1.getD c []).length = (Cp.getD c []).length := by
    intro c hc
    rw [List.getD_eq_getElem _ _ (by rw [hCp1_len]; exact hc)]
    simp only [Cp1, List.getElem_map, List.length_map]
    rw [List.getD_eq_getElem _ _ hc]
  have hCp1_el : ∀ c < Cp.length, ∀ p < (Cp.getD c []).length,
      (Cp1.getD c []).getD p 0 = 2 * ((Cp.getD c []).getD p 0 / 2) + (sg ((Cp.getD c []).getD p 0 / 2) + (Cp.getD c []).getD p 0 % 2) % 2 := by
    intro c hc p hp
    have hc1 : Cp1.getD c [] = (Cp.getD c []).map (fun l => 2 * (l / 2) + (sg (l / 2) + l % 2) % 2) := by
      rw [List.getD_eq_getElem _ _ (by rw [hCp1_len]; exact hc)]
      simp only [Cp1, List.getElem_map, List.getD_eq_getElem _ _ hc]
    rw [hc1, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, List.getD_eq_getElem _ _ hp]
  have hCp1_nae : ∀ A c, c < Cp.length → (naeL Cp1 A c ↔ naeL Cp (fun w => A w != (sg w == 1)) c) := by
    intro A c hc
    have hbit : ∀ (a : Bool) (s b : ℕ), s < 2 → b < 2 →
        (a != (((s + b) % 2) == 1)) = ((a != (s == 1)) != (b == 1)) := by
      intro a s b hs hb; cases a <;> interval_cases s <;> interval_cases b <;> decide
    constructor
    · rintro ⟨p, hp, q, hq, hne⟩
      have hp' : p < (Cp.getD c []).length := by rw [← hCp1_clen c hc]; exact hp
      have hq' : q < (Cp.getD c []).length := by rw [← hCp1_clen c hc]; exact hq
      refine ⟨p, hp', q, hq', ?_⟩
      rw [hCp1_el c hc p hp', hCp1_el c hc q hq'] at hne
      have hd1 : (2 * ((Cp.getD c []).getD p 0 / 2) + (sg ((Cp.getD c []).getD p 0 / 2) + (Cp.getD c []).getD p 0 % 2) % 2) / 2 = (Cp.getD c []).getD p 0 / 2 := by omega
      have hm1 : (2 * ((Cp.getD c []).getD p 0 / 2) + (sg ((Cp.getD c []).getD p 0 / 2) + (Cp.getD c []).getD p 0 % 2) % 2) % 2 = (sg ((Cp.getD c []).getD p 0 / 2) + (Cp.getD c []).getD p 0 % 2) % 2 := by omega
      have hd2 : (2 * ((Cp.getD c []).getD q 0 / 2) + (sg ((Cp.getD c []).getD q 0 / 2) + (Cp.getD c []).getD q 0 % 2) % 2) / 2 = (Cp.getD c []).getD q 0 / 2 := by omega
      have hm2 : (2 * ((Cp.getD c []).getD q 0 / 2) + (sg ((Cp.getD c []).getD q 0 / 2) + (Cp.getD c []).getD q 0 % 2) % 2) % 2 = (sg ((Cp.getD c []).getD q 0 / 2) + (Cp.getD c []).getD q 0 % 2) % 2 := by omega
      rw [hd1, hm1, hd2, hm2, hbit _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), hbit _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))] at hne
      exact hne
    · rintro ⟨p, hp, q, hq, hne⟩
      refine ⟨p, by rw [hCp1_clen c hc]; exact hp, q, by rw [hCp1_clen c hc]; exact hq, ?_⟩
      rw [hCp1_el c hc p hp, hCp1_el c hc q hq]
      have hd1 : (2 * ((Cp.getD c []).getD p 0 / 2) + (sg ((Cp.getD c []).getD p 0 / 2) + (Cp.getD c []).getD p 0 % 2) % 2) / 2 = (Cp.getD c []).getD p 0 / 2 := by omega
      have hm1 : (2 * ((Cp.getD c []).getD p 0 / 2) + (sg ((Cp.getD c []).getD p 0 / 2) + (Cp.getD c []).getD p 0 % 2) % 2) % 2 = (sg ((Cp.getD c []).getD p 0 / 2) + (Cp.getD c []).getD p 0 % 2) % 2 := by omega
      have hd2 : (2 * ((Cp.getD c []).getD q 0 / 2) + (sg ((Cp.getD c []).getD q 0 / 2) + (Cp.getD c []).getD q 0 % 2) % 2) / 2 = (Cp.getD c []).getD q 0 / 2 := by omega
      have hm2 : (2 * ((Cp.getD c []).getD q 0 / 2) + (sg ((Cp.getD c []).getD q 0 / 2) + (Cp.getD c []).getD q 0 % 2) % 2) % 2 = (sg ((Cp.getD c []).getD q 0 / 2) + (Cp.getD c []).getD q 0 % 2) % 2 := by omega
      rw [hd1, hm1, hd2, hm2, hbit _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), hbit _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
      exact hne
  have hCp1_bad : bad Cp1 := by
    rintro ⟨A, hA⟩; apply hbad; refine ⟨fun w => A w != (sg w == 1), fun c hc => ?_⟩
    exact (hCp1_nae A c hc).mp (hA c (by omega))
  have hCp1_minl : minl Cp1 := by
    intro c hc
    obtain ⟨A, hA⟩ := hminl c (by omega)
    refine ⟨fun w => A w != (sg w == 1), fun d hd hne => ?_⟩
    have hinv : (fun w => (A w != (sg w == 1)) != (sg w == 1)) = A := by
      funext w; cases A w <;> cases (sg w == 1) <;> rfl
    rw [hCp1_nae _ d (by omega), hinv]; exact hA d (by omega) hne
  have hCp1_sq : sq Cp1 := by
    refine ⟨fun c hc p hp => ?_, fun v hv => ?_⟩
    · have hc' : c < Cp.length := by omega
      have hp' : p < (Cp.getD c []).length := by rw [← hCp1_clen c hc']; exact hp
      rw [hCp1_el c hc' p hp']; have := hsq.1 c hc' p hp'; omega
    · obtain ⟨c, hc, p, hp, hvp⟩ := hsq.2 v (by omega)
      refine ⟨c, by omega, p, by rw [hCp1_clen c hc]; exact hp, ?_⟩
      rw [hCp1_el c hc p hp]; omega
  have hCp1_onto : ∀ c < Cp1.length, ∃ d < 53, (Cp1.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = Cl.getD d [] := by
    intro c hc
    have hc' : c < Cp.length := by omega
    obtain ⟨d, hd, hmap⟩ := honto c hc'
    refine ⟨d, by omega, ?_⟩
    have hc1 : Cp1.getD c [] = (Cp.getD c []).map (fun l => 2 * (l / 2) + (sg (l / 2) + l % 2) % 2) := by
      rw [List.getD_eq_getElem _ _ (by rw [hCp1_len]; exact hc')]
      simp only [Cp1, List.getElem_map, List.getD_eq_getElem _ _ hc']
    rw [hc1, List.map_map, ← hmap]
    congr 1; funext l; simp only [Function.comp, img, g, sg]
    have hd : (2 * (l / 2) + (f (l / 2) % 2 + l % 2) % 2) / 2 = l / 2 := by omega
    have hm : (2 * (l / 2) + (f (l / 2) % 2 + l % 2) % 2) % 2 = (f (l / 2) % 2 + l % 2) % 2 := by omega
    rw [hd, hm]
  classical
  let tag : Fin Cp1.length → Fin 53 := fun c => ⟨Classical.choose (hCp1_onto c.val c.isLt), (Classical.choose_spec (hCp1_onto c.val c.isLt)).1⟩
  have htag_map : ∀ c : Fin Cp1.length, (Cp1.getD c.val []).map (fun l => 2 * g (l / 2) + l % 2) = Cl.getD (tag c).val [] :=
    fun c => (Classical.choose_spec (hCp1_onto c.val c.isLt)).2
  have htag_surj : Function.Surjective tag := by
    intro d0
    by_contra hnone; push Not at hnone
    obtain ⟨A, hA⟩ := minl_Cl d0.val d0.isLt
    apply hCp1_bad; refine ⟨fun u => A (g u), fun c hc => ?_⟩
    have hne : (tag ⟨c, hc⟩).val ≠ d0.val := fun h => hnone ⟨c, hc⟩ (Fin.ext h)
    have hmapc := htag_map ⟨c, hc⟩
    have hAd := hA (tag ⟨c, hc⟩).val (tag ⟨c, hc⟩).isLt hne
    obtain ⟨p, hp, r, hr, hdiff⟩ := hAd
    have hlenC : (Cp1.getD c []).length = (Cl.getD (tag ⟨c, hc⟩).val []).length := by
      have := congrArg List.length hmapc; simpa using this
    have hel : ∀ pos, pos < (Cp1.getD c []).length →
        (Cl.getD (tag ⟨c, hc⟩).val []).getD pos 0 = 2 * g ((Cp1.getD c []).getD pos 0 / 2) + (Cp1.getD c []).getD pos 0 % 2 := by
      intro pos hpos
      have := congrArg (fun L => L.getD pos 0) hmapc
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hpos), List.getElem_map, ← List.getD_eq_getElem _ _ hpos] at this
      exact this.symm
    refine ⟨p, by omega, r, by omega, ?_⟩
    have h1 := hel p (by omega); have h2 := hel r (by omega)
    have hd1 : (Cl.getD (tag ⟨c, hc⟩).val []).getD p 0 / 2 = g ((Cp1.getD c []).getD p 0 / 2) := by omega
    have hm1 : (Cl.getD (tag ⟨c, hc⟩).val []).getD p 0 % 2 = (Cp1.getD c []).getD p 0 % 2 := by omega
    have hd2 : (Cl.getD (tag ⟨c, hc⟩).val []).getD r 0 / 2 = g ((Cp1.getD c []).getD r 0 / 2) := by omega
    have hm2 : (Cl.getD (tag ⟨c, hc⟩).val []).getD r 0 % 2 = (Cp1.getD c []).getD r 0 % 2 := by omega
    rw [hd1, hm1, hd2, hm2] at hdiff; exact hdiff
  have hk_ge53 : 53 ≤ Cp1.length := by
    have := Fintype.card_le_of_surjective tag htag_surj; simp at this; exact this
  let pre53 : Fin 53 → Fin Cp1.length := fun d => Classical.choose (htag_surj d)
  have hpre53 : ∀ d : Fin 53, tag (pre53 d) = d := fun d => Classical.choose_spec (htag_surj d)
  have hpre53_inj : Function.Injective pre53 := fun d1 d2 heq => by rw [← hpre53 d1, ← hpre53 d2, heq]
  let remList : List (Fin Cp1.length) := (List.finRange Cp1.length).filter (fun c => decide (c ∉ (Finset.univ.image pre53)))
  let remSorted : List (Fin Cp1.length) :=
    match remList with
    | [a, b] => if (tag a).val ≤ (tag b).val then [a, b] else [b, a]
    | l => l
  have hrem_perm : remSorted.Perm remList := by
    dsimp only [remSorted]
    generalize remList = rl
    rcases rl with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    · dsimp only; split_ifs
      · exact List.Perm.refl _
      · exact List.Perm.swap a b []
    · exact List.Perm.refl _
  let orderList : List (Fin Cp1.length) := (List.finRange 53).map pre53 ++ remSorted
  have horder_nd : orderList.Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange 53).map hpre53_inj, ?_, ?_⟩
    · exact (List.Perm.nodup_iff hrem_perm).mpr ((List.nodup_finRange Cp1.length).filter _)
    · intro a ha b hb
      rw [List.mem_map] at ha; obtain ⟨d, _, rfl⟩ := ha
      have hb' : b ∈ remList := hrem_perm.mem_iff.mp hb
      simp only [remList, List.mem_filter, decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and] at hb'
      intro heq; exact hb'.2 ⟨d, heq⟩
  have horder_mem : ∀ c : Fin Cp1.length, c ∈ orderList := by
    intro c
    by_cases h : c ∈ Finset.univ.image pre53
    · rw [Finset.mem_image] at h; obtain ⟨d, _, rfl⟩ := h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨d, List.mem_finRange d, rfl⟩)
    · apply List.mem_append_right
      rw [hrem_perm.mem_iff]
      simp only [remList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact h
  have horder_len : orderList.length = Cp1.length := by
    have hsub : orderList.toFinset = Finset.univ := by ext c; simp [horder_mem]
    have := congrArg Finset.card hsub
    rw [List.toFinset_card_of_nodup horder_nd, Finset.card_univ, Fintype.card_fin] at this
    exact this
  let Cp2 : List (List ℕ) := orderList.map (fun c => Cp1.getD c.val [])
  have hCp2_len : Cp2.length = Cp1.length := by simp [Cp2, horder_len]
  have hCp2_get : ∀ (i : ℕ) (hi : i < Cp2.length), ∃ c : Fin Cp1.length, orderList[i]'(by omega) = c ∧ Cp2.getD i [] = Cp1.getD c.val [] := by
    intro i hi; refine ⟨orderList[i]'(by omega), rfl, ?_⟩
    rw [List.getD_eq_getElem _ _ hi]; simp only [Cp2, List.getElem_map]
  have hCp2_bad : bad Cp2 := by
    rintro ⟨A, hA⟩; apply hCp1_bad; refine ⟨A, fun c hc => ?_⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (horder_mem ⟨c, hc⟩)
    have hAi := hA i (by omega)
    have hEq : Cp2.getD i [] = Cp1.getD c [] := by
      rw [List.getD_eq_getElem _ _ (by omega : i < Cp2.length)]; simp only [Cp2, List.getElem_map, hget]
    unfold naeL at hAi ⊢; rw [← hEq]; exact hAi
  have hCp2_minl : minl Cp2 := by
    intro i hi
    set c0 := orderList[i]'(by omega)
    obtain ⟨A, hA⟩ := hCp1_minl c0.val c0.isLt
    refine ⟨A, fun j hj hne => ?_⟩
    set cj := orderList[j]'(by omega)
    have hcj_ne : cj.val ≠ c0.val := by
      intro heq; apply hne
      have hinj := List.nodup_iff_injective_getElem.mp horder_nd
      exact congrArg Fin.val (@hinj ⟨j, by omega⟩ ⟨i, by omega⟩ (Fin.ext heq))
    have hEq : Cp2.getD j [] = Cp1.getD cj.val [] := by
      rw [List.getD_eq_getElem _ _ hj]; simp only [Cp2, List.getElem_map]; rfl
    have hAj := hA cj.val cj.isLt hcj_ne
    unfold naeL at hAj ⊢; rw [hEq]; exact hAj
  have hCp2_sq : sq Cp2 := by
    refine ⟨fun i hi p hp => ?_, fun v hv => ?_⟩
    · obtain ⟨c, _, hEq⟩ := hCp2_get i hi; rw [hEq] at hp ⊢; have := hCp1_sq.1 c.val c.isLt p hp; omega
    · obtain ⟨c, hc, p, hp, hvp⟩ := hCp1_sq.2 v (by omega)
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (horder_mem ⟨c, hc⟩)
      have hEq : Cp2.getD i [] = Cp1.getD c [] := by
        rw [List.getD_eq_getElem _ _ (by omega : i < Cp2.length)]; simp only [Cp2, List.getElem_map, hget]
      exact ⟨i, by omega, p, by rw [hEq]; exact hp, by rw [hEq]; exact hvp⟩
  have hCp2_len3 : ∀ i < Cp2.length, (Cp2.getD i []).length = 3 := by
    intro i hi; obtain ⟨c, _, hEq⟩ := hCp2_get i hi
    have hm := congrArg List.length (htag_map c); rw [List.length_map, Cl_len3 (tag c)] at hm; rw [hEq]; exact hm
  have hCp2_dist : ∀ i < Cp2.length, ∀ p r, p < (Cp2.getD i []).length → r < (Cp2.getD i []).length → p ≠ r →
      (Cp2.getD i []).getD p 0 / 2 ≠ (Cp2.getD i []).getD r 0 / 2 := by
    intro i hi p r hp hr hpr heq
    obtain ⟨c, _, hEq⟩ := hCp2_get i hi; rw [hEq] at hp hr heq
    have hm := htag_map c
    have hp3 : p < 3 := by have := hCp2_len3 i hi; rw [hEq] at this; omega
    have hr3 : r < 3 := by have := hCp2_len3 i hi; rw [hEq] at this; omega
    have hel : ∀ pos, pos < (Cp1.getD c.val []).length →
        (Cl.getD (tag c).val []).getD pos 0 = 2 * g ((Cp1.getD c.val []).getD pos 0 / 2) + (Cp1.getD c.val []).getD pos 0 % 2 := by
      intro pos hpos; have := congrArg (fun L => L.getD pos 0) hm
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hpos), List.getElem_map, ← List.getD_eq_getElem _ _ hpos] at this; exact this.symm
    have h1 := hel p hp; have h2 := hel r hr
    rw [heq] at h1
    exact Cl_distinct_vars (tag c) ⟨p, hp3⟩ ⟨r, hr3⟩ (fun h => hpr (congrArg Fin.val h)) (by dsimp only; omega)
  have hCp2_deg2 : ∀ u < Cp2.length, ∃ c1 c2, c1 < c2 ∧ c2 < Cp2.length ∧
      (∃ p1 < (Cp2.getD c1 []).length, (Cp2.getD c1 []).getD p1 0 / 2 = u) ∧
      (∃ p2 < (Cp2.getD c2 []).length, (Cp2.getD c2 []).getD p2 0 / 2 = u) := by
    intro u hu; obtain ⟨c0, hc0, p0, hp0, hvu0⟩ := hCp2_sq.2 u hu
    by_contra hno; push Not at hno
    have honly : ∀ c < Cp2.length, c ≠ c0 → ∀ p < (Cp2.getD c []).length, (Cp2.getD c []).getD p 0 / 2 ≠ u := by
      intro c hc hne p hp hv
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact (hno c c0 hlt hc0 ⟨p, hp, hv⟩) p0 hp0 hvu0
      · exact (hno c0 c hgt hc ⟨p0, hp0, hvu0⟩) p hp hv
    obtain ⟨A, hA⟩ := hCp2_minl c0 hc0
    have h3 := hCp2_len3 c0 hc0
    have hex_p1 : ∃ p1 < (Cp2.getD c0 []).length, p1 ≠ p0 := by
      by_cases h0 : p0 = 0; exact ⟨1, by omega, by omega⟩; exact ⟨0, by omega, by omega⟩
    obtain ⟨p1, hp1, hp1_ne⟩ := hex_p1
    have hu1_ne : (Cp2.getD c0 []).getD p1 0 / 2 ≠ u := by rw [← hvu0]; exact hCp2_dist c0 hc0 p1 p0 hp1 hp0 hp1_ne
    let val1 := A ((Cp2.getD c0 []).getD p1 0 / 2) != ((Cp2.getD c0 []).getD p1 0 % 2 == 1)
    let b0 := ((Cp2.getD c0 []).getD p0 0 % 2 == 1)
    let A' : ℕ → Bool := fun w => if w = u then (!val1) != b0 else A w
    apply hCp2_bad; refine ⟨A', fun c hc => ?_⟩
    by_cases hcc : c = c0
    · subst hcc; refine ⟨p0, hp0, p1, hp1, ?_⟩
      simp only [A', hvu0, ↓reduceIte, hu1_ne]; change (((!val1) != b0) != b0) ≠ val1; cases val1 <;> cases b0 <;> decide
    · obtain ⟨p, hp, r, hr, hdiff⟩ := hA c hc hcc
      refine ⟨p, hp, r, hr, ?_⟩
      simp only [A', honly c hc hcc p hp, honly c hc hcc r hr, ↓reduceIte]; exact hdiff

  let Cp3 : List Cl3 := Cp2.map toCl3
  have hCp3_len : Cp3.length = Cp2.length := by simp [Cp3]
  have hCp3_eq : Cp3.map Cl3.toList = Cp2 := by
    apply List.ext_getElem (by simp [Cp3])
    intro i hi1 hi2
    simp only [Cp3, List.map_map, List.getElem_map, Function.comp]
    have hget : Cp2[i] = Cp2.getD i [] := (List.getD_eq_getElem _ _ hi2).symm
    rw [hget]; exact toCl3_toList (Cp2.getD i []) (hCp2_len3 i hi2)
  have hCp3_deg2 : ∀ u < Cp3.length, 2 ≤ occCountU u Cp3 := by
    intro u hu
    obtain ⟨c1, c2, h12, hc2, ⟨p1, hp1, hv1⟩, ⟨p2, hp2, hv2⟩⟩ := hCp2_deg2 u (by omega)
    have hhas : ∀ (c : ℕ) (hc : c < Cp2.length), ∀ p < (Cp2.getD c []).length, (Cp2.getD c []).getD p 0 / 2 = u →
        (Cp3[c]'(by omega)).v0 = u ∨ (Cp3[c]'(by omega)).v1 = u ∨ (Cp3[c]'(by omega)).v2 = u := by
      intro c hc p hp hv
      have h3 := hCp2_len3 c hc
      have hp3 : p < 3 := by omega
      have hcl : Cp3[c]'(by omega) = toCl3 (Cp2.getD c []) := by
        simp only [Cp3, List.getElem_map, List.getD_eq_getElem _ _ hc]
      rw [hcl]; simp only [toCl3]
      interval_cases p
      · exact Or.inl hv
      · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr hv)
    exact occCountU_ge2 Cp3 u c1 c2 h12 (by omega) (hhas c1 (by omega) p1 hp1 hv1) (hhas c2 hc2 p2 hp2 hv2)
  let extras : List ℕ := remSorted.map (fun c => (tag c).val)
  have hex_len : extras.length + 53 = Cp2.length := by
    have : orderList.length = 53 + remSorted.length := by simp [orderList]
    simp only [extras, List.length_map]; omega
  have hbase_toList : (baseOf extras).map Cl3.toList = Cl ++ extras.map (fun idx => Cl.getD idx []) := by
    simp only [baseOf, List.map_append, ClB_toList, List.map_map]
    congr 1; apply List.map_congr_left
    intro idx hidx
    simp only [extras, List.mem_map] at hidx
    obtain ⟨c, _, rfl⟩ := hidx
    simp only [Function.comp]
    have h53 : ClB.length = 53 := rfl
    have hget : ClB.getD (tag c).val (0, false, 0, false, 0, false) = ClB[(tag c).val]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    rw [hget]
    have hcl_get : Cl.getD (tag c).val [] = (ClB.map Cl3.toList)[(tag c).val]'(by simp [h53]) := by
      rw [← ClB_toList, List.getD_eq_getElem _ _ (by simp [h53])]
    rw [hcl_get, List.getElem_map]
  have hCp3_map : Cp3.map (Cl3.mapV g) = baseOf extras := by
    apply List.ext_getElem (by simp [Cp3, baseOf, show ClB.length = 53 from rfl]; omega)
    intro i hi1 hi2
    apply Cl3_toList_inj
    have hi2' : i < Cp2.length := by simpa [Cp3] using hi1
    have h1 : (Cp3.map (Cl3.mapV g))[i].toList = (Cp2.getD i []).map (fun l => 2 * g (l / 2) + l % 2) := by
      simp only [List.getElem_map, Cl3_mapV_toList]
      have : (Cp3[i]'(by omega)).toList = Cp2.getD i [] := by
        have := congrArg (fun L => L[i]?) hCp3_eq
        simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < Cp3.length), List.getElem?_eq_getElem hi2', Option.map_some, Option.some.injEq] at this
        rw [this, List.getD_eq_getElem _ _ hi2']
      rw [this]
    have h2 : (baseOf extras)[i].toList = (Cl ++ extras.map (fun idx => Cl.getD idx [])).getD i [] := by
      have := congrArg (fun L => L[i]?) hbase_toList
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi2, Option.map_some] at this
      have hlen_rhs : i < (Cl ++ extras.map (fun idx => Cl.getD idx [])).length := by rw [← hbase_toList, List.length_map]; exact hi2
      rw [List.getElem?_eq_getElem hlen_rhs, Option.some.injEq] at this
      rw [this, List.getD_eq_getElem _ _ hlen_rhs]
    rw [h1, h2]
    have hi_ord : i < orderList.length := by omega
    have hCp2_i : Cp2.getD i [] = Cp1.getD (orderList[i]'hi_ord).val [] := by
      simp only [Cp2, List.getD_eq_getElem _ _ hi2', List.getElem_map]
    rw [hCp2_i, htag_map (orderList[i]'hi_ord)]
    by_cases hi53 : i < 53
    · have hord_i : orderList[i]'hi_ord = pre53 ⟨i, hi53⟩ := by
        simp only [orderList]; rw [List.getElem_append_left (by simp; omega)]; simp
      rw [hord_i, hpre53 ⟨i, hi53⟩]
      symm
      rw [List.getD_eq_getElem _ _ (by simp [hCl53]; omega), List.getElem_append_left (by omega : i < Cl.length), ← List.getD_eq_getElem _ _ (by omega : i < Cl.length)]
    · have hord_len_eq : orderList.length = 53 + remSorted.length := by simp [orderList]
      have hidx : i - 53 < remSorted.length := by omega
      have hord_i : orderList[i]'hi_ord = remSorted[i - 53]'hidx := by
        simp only [orderList]; rw [List.getElem_append_right (by simp; omega)]; simp
      rw [hord_i]
      have hblen : (Cl ++ extras.map (fun idx => Cl.getD idx [])).length = 53 + extras.length := by simp [hCl53]
      rw [List.getD_eq_getElem _ _ (by omega : i < (Cl ++ extras.map (fun idx => Cl.getD idx [])).length),
          List.getElem_append_right (by omega : Cl.length ≤ i)]
      simp only [hCl53, extras, List.getElem_map]
  have hg_lt37 : ∀ u < Cp3.length, g u < 37 := by
    intro u hu
    obtain ⟨i, hi, p, hp, hvu⟩ := hCp2_sq.2 u (by omega)
    obtain ⟨c, _, hEq⟩ := hCp2_get i hi; rw [hEq] at hp hvu
    have hm := htag_map c
    have hel : (Cl.getD (tag c).val []).getD p 0 = 2 * g ((Cp1.getD c.val []).getD p 0 / 2) + (Cp1.getD c.val []).getD p 0 % 2 := by
      have := congrArg (fun L => L.getD p 0) hm
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hp), List.getElem_map, ← List.getD_eq_getElem _ _ hp] at this; exact this.symm
    have hpCl : p < (Cl.getD (tag c).val []).length := by rw [← hm, List.length_map]; exact hp
    have hlt37 := Cl_vars_lt37 (tag c) ((Cl.getD (tag c).val []).getD p 0) (by rw [List.getD_eq_getElem _ _ hpCl]; exact List.getElem_mem hpCl)
    rw [hvu] at hel; omega
  have hchk : checkEx extras = true := by
    have h0 : extras.length = 0 := by omega
    have : extras = [] := List.eq_nil_of_length_eq_zero h0
    rw [this]; exact checkEx_cover_0
  exact count_sound extras hchk Cp3 g (by rwa [hCp3_eq]) (by rwa [hCp3_eq]) hCp3_deg2 hCp3_map hg_lt37 (by omega)

end PEqualNP.Outside.L_lib_27757_aux

theorem PEqualNP.Outside.L_lib_27757 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], [19, 48, 34], [57, 49, 30], [12, 34, 53]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 53) := by
  intro h
  obtain ⟨Cp, f, hf, hle⟩ := h _ rfl
  exact PEqualNP.Outside.L_lib_27757_aux.no_fold ⟨Cp, f, hf, hle⟩
