import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27791_aux

inductive CTree where
  | L : List ℕ → CTree
  | N : CTree → CTree → CTree

open CTree

def CTree.get : CTree → ℕ → ℕ → List ℕ
  | L cl, _, _ => cl
  | N l _, 0, _ => l.get 0 0
  | N l r, d + 1, k => if k % 2 == 0 then l.get d (k / 2) else r.get d (k / 2)

def flipLit (l : ℕ) : ℕ :=
  if l % 2 == 0 then l + 1 else l - 1

def evalLit (a : ℕ → Bool) (l : ℕ) : Bool :=
  if l % 2 == 0 then a (l / 2) else !(a (l / 2))

lemma evalLit_flipLit (a : ℕ → Bool) (l : ℕ) : evalLit a (flipLit l) = !(evalLit a l) := by
  unfold evalLit flipLit
  rcases Nat.mod_two_eq_zero_or_one l with hm | hm
  · have h1 : (l + 1) % 2 = 1 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [hm, h1, h2]
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [hm, h1, h2]

def evalCl (a : ℕ → Bool) (cl : List ℕ) : Bool :=
  cl.any (evalLit a)

def fmaskOk (a : ℕ → Bool) (fm : ℕ) : Prop :=
  ∀ l : ℕ, fm.testBit l = true → evalLit a l = false

def addFmask (fm : ℕ) (cl : List ℕ) : ℕ :=
  cl.foldl (fun m l => m ||| (1 <<< l)) fm

lemma testBit_or_one_shift (m u l : ℕ) :
    (m ||| (1 <<< u)).testBit l = (m.testBit l || decide (l = u)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : l = u
  · subst h; simp
  · have : ¬(u ≤ l ∧ (1 : ℕ).testBit (l - u) = true) := by
      intro ⟨hle, hb⟩
      have hgt : 0 < l - u := by omega
      have h0 : (1 : ℕ).testBit (l - u) = false := by
        cases hlu : l - u with
        | zero => omega
        | succ k => simp [Nat.testBit_succ]
      rw [h0] at hb; exact Bool.noConfusion hb
    simp [h, this]

lemma fmaskOk_insert {a : ℕ → Bool} {fm u : ℕ} (hfm : fmaskOk a fm) (hu : evalLit a u = false) :
    fmaskOk a (fm ||| (1 <<< u)) := by
  intro l hl
  rw [testBit_or_one_shift, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with hl | rfl
  · exact hfm l hl
  · exact hu

lemma fmaskOk_addFmask {a : ℕ → Bool} :
    ∀ (cl : List ℕ) (fm : ℕ), fmaskOk a fm → evalCl a cl = false → fmaskOk a (addFmask fm cl)
  | [], fm, hfm, _ => hfm
  | u :: tl, fm, hfm, hcl => by
    unfold evalCl at hcl
    simp only [List.any_cons, Bool.or_eq_false_iff] at hcl
    exact fmaskOk_addFmask tl (fm ||| (1 <<< u)) (fmaskOk_insert hfm hcl.1) hcl.2

inductive ScanRes where
  | conflict
  | unit (u : ℕ)
  | multi

def scanCl (fm : ℕ) : List ℕ → Option ℕ → ScanRes
  | [], none => .conflict
  | [], some u => .unit u
  | l :: tl, acc =>
    if fm.testBit l then scanCl fm tl acc
    else match acc with
      | none => scanCl fm tl (some l)
      | some _ => .multi

lemma scanCl_conflict {a : ℕ → Bool} {fm : ℕ} (hfm : fmaskOk a fm) :
    ∀ (cl : List ℕ), scanCl fm cl none = .conflict → evalCl a cl = false
  | [], _ => rfl
  | l :: tl, hs => by
    unfold scanCl at hs
    cases htb : fm.testBit l
    · rw [htb] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
      exfalso
      have hne : ∀ (xs : List ℕ) (u : ℕ), scanCl fm xs (some u) ≠ .conflict := by
        intro xs
        induction xs with
        | nil => intro u; simp [scanCl]
        | cons x rest ih =>
          intro u; unfold scanCl
          split_ifs
          · exact ih u
          · simp
      exact hne tl l hs
    · rw [htb] at hs; simp only [↓reduceIte] at hs
      unfold evalCl; simp only [List.any_cons, Bool.or_eq_false_iff]
      exact ⟨hfm l htb, scanCl_conflict hfm tl hs⟩

lemma scanCl_unit_some {a : ℕ → Bool} {fm : ℕ} (hfm : fmaskOk a fm) :
    ∀ (cl : List ℕ) (u v : ℕ), scanCl fm cl (some u) = .unit v → v = u ∧ evalCl a cl = false
  | [], u, v, hs => by unfold scanCl at hs; injection hs with h; exact ⟨h.symm, rfl⟩
  | l :: tl, u, v, hs => by
    unfold scanCl at hs
    cases htb : fm.testBit l
    · rw [htb] at hs; simp at hs
    · rw [htb] at hs; simp only [↓reduceIte] at hs
      obtain ⟨hv, htl⟩ := scanCl_unit_some hfm tl u v hs
      refine ⟨hv, ?_⟩
      unfold evalCl; simp only [List.any_cons, Bool.or_eq_false_iff]
      exact ⟨hfm l htb, htl⟩

lemma scanCl_unit_none {a : ℕ → Bool} {fm : ℕ} (hfm : fmaskOk a fm) :
    ∀ (cl : List ℕ) (v : ℕ), scanCl fm cl none = .unit v → evalCl a cl = true → evalLit a v = true
  | [], _, hs, _ => by simp [scanCl] at hs
  | l :: tl, v, hs, hcl => by
    unfold evalCl at hcl; simp only [List.any_cons, Bool.or_eq_true] at hcl
    unfold scanCl at hs
    cases htb : fm.testBit l
    · rw [htb] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨hv, htl⟩ := scanCl_unit_some hfm tl l v hs
      subst hv
      rcases hcl with hl | htl'
      · exact hl
      · change evalCl a tl = true at htl'
        rw [htl] at htl'; exact Bool.noConfusion htl'
    · rw [htb] at hs; simp only [↓reduceIte] at hs
      rcases hcl with hl | htl'
      · rw [hfm l htb] at hl; exact Bool.noConfusion hl
      · exact scanCl_unit_none hfm tl v hs htl'

def rupLoop (tr : CTree) (cid : ℕ) : ℕ → List ℕ → Bool
  | _, [] => false
  | fm, h :: rest =>
    if h < cid then
      match scanCl fm (tr.get 9 h) none with
      | .conflict => true
      | .unit u => rupLoop tr cid (fm ||| (1 <<< flipLit u)) rest
      | .multi => false
    else false

lemma rupLoop_sound (tr : CTree) (a : ℕ → Bool) (cid : ℕ)
    (hprev : ∀ i, i < cid → evalCl a (tr.get 9 i) = true) :
    ∀ (hints : List ℕ) (fm : ℕ), fmaskOk a fm → rupLoop tr cid fm hints = true → False
  | [], _, _, hr => by simp [rupLoop] at hr
  | h :: rest, fm, hfm, hr => by
    unfold rupLoop at hr
    split_ifs at hr with hlt
    · have hh := hprev h hlt
      cases hs : scanCl fm (tr.get 9 h) none with
      | conflict =>
        have hf := scanCl_conflict hfm (tr.get 9 h) hs
        rw [hf] at hh; exact Bool.noConfusion hh
      | unit u =>
        rw [hs] at hr
        have hu : evalLit a u = true := scanCl_unit_none hfm (tr.get 9 h) u hs hh
        have huf : evalLit a (flipLit u) = false := by rw [evalLit_flipLit, hu]; rfl
        exact rupLoop_sound tr a cid hprev rest _ (fmaskOk_insert hfm huf) hr
      | multi =>
        rw [hs] at hr; exact Bool.noConfusion hr

def stepOk (tr : CTree) (cid : ℕ) (hints : List ℕ) : Bool :=
  rupLoop tr cid (addFmask 0 (tr.get 9 cid)) hints

lemma stepOk_sound (tr : CTree) (a : ℕ → Bool) (cid : ℕ) (hints : List ℕ)
    (hprev : ∀ i, i < cid → evalCl a (tr.get 9 i) = true)
    (hok : stepOk tr cid hints = true) :
    evalCl a (tr.get 9 cid) = true := by
  cases hev : evalCl a (tr.get 9 cid)
  · exfalso
    have hfm0 : fmaskOk a 0 := fun l hl => by simp at hl
    have hfm := fmaskOk_addFmask (tr.get 9 cid) 0 hfm0 hev
    exact rupLoop_sound tr a cid hprev hints _ hfm hok
  · rfl

def perm3 (a b x : Fin 3) : Fin 3 :=
  if x = a then 0 else if x = b then 1 else 2

lemma perm3_a (a b : Fin 3) : perm3 a b a = 0 := by simp [perm3]
lemma perm3_b (a b : Fin 3) (h : a ≠ b) : perm3 a b b = 1 := by simp [perm3, h.symm]
lemma perm3_ne (a b x y : Fin 3) (hab : a ≠ b) (hxy : x ≠ y) :
    perm3 a b x ≠ perm3 a b y := by revert a b x y; decide

def ofCol (c : ℕ → Fin 3) (k : ℕ) : Bool :=
  decide ((c (k / 3)).val = k % 3)

def validInit (E : List (ℕ × ℕ)) (u0 v0 : ℕ) (cl : List ℕ) : Bool :=
  match cl with
  | [l] => (l == 2 * (3 * u0)) || (l == 2 * (3 * v0 + 1))
  | [l1, l2] =>
    if (l1 % 2 == 1) && (l2 % 2 == 1) then
      let k1 := l1 / 2; let k2 := l2 / 2
      let v1 := k1 / 3; let c1 := k1 % 3
      let v2 := k2 / 3; let c2 := k2 % 3
      ((v1 == v2) && (c1 != c2)) || ((c1 == c2) && E.any (fun e => e.1 == v1 && e.2 == v2))
    else false
  | [l1, l2, l3] =>
    if (l1 % 2 == 0) && (l2 % 2 == 0) && (l3 % 2 == 0) then
      let v := (l1 / 2) / 3
      (l1 == 2 * (3 * v)) && (l2 == 2 * (3 * v + 1)) && (l3 == 2 * (3 * v + 2))
    else false
  | _ => false

lemma validInit_sound (E : List (ℕ × ℕ)) (u0 v0 : ℕ) (c : ℕ → Fin 3)
    (hu0 : c u0 = 0) (hv0 : c v0 = 1) (hE : ∀ e ∈ E, c e.1 ≠ c e.2)
    (cl : List ℕ) (hv : validInit E u0 v0 cl = true) :
    evalCl (ofCol c) cl = true := by
  match cl with
  | [l] =>
    dsimp only [validInit] at hv
    simp only [Bool.or_eq_true, beq_iff_eq] at hv
    unfold evalCl evalLit ofCol
    rcases hv with rfl | rfl
    · have h2 : (3 * u0) / 3 = u0 := by omega
      simp [h2, hu0]
    · have h2 : (3 * v0 + 1) / 3 = v0 := by omega
      have h3 : (3 * v0 + 1) % 3 = 1 := by omega
      simp [h2, h3, hv0]
  | [l1, l2] =>
    dsimp only [validInit] at hv
    split_ifs at hv with hodd
    simp only [Bool.and_eq_true, beq_iff_eq] at hodd
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at hv
    unfold evalCl evalLit ofCol
    have h10 : ((1 : ℕ) == 0) = false := rfl
    simp only [List.any_cons, List.any_nil, Bool.or_false, hodd.1, hodd.2,
      h10, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    rcases hv with ⟨hv_eq, hc_ne⟩ | ⟨hc_eq, ⟨e, he_mem, he1, he2⟩⟩
    · rw [hv_eq]
      by_cases h : (c (l2 / 2 / 3)).val = l1 / 2 % 3
      · right; omega
      · left; exact h
    · have hne := hE e he_mem
      rw [he1, he2] at hne
      by_cases h : (c (l1 / 2 / 3)).val = l1 / 2 % 3
      · right; intro h2; apply hne; apply Fin.ext; omega
      · left; exact h
  | [l1, l2, l3] =>
    dsimp only [validInit] at hv
    split_ifs at hv with hev
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨hl1, hl2⟩, hl3⟩ := hv
    set v := l1 / 2 / 3
    rw [hl1, hl2, hl3]
    unfold evalCl evalLit ofCol
    have h0b : (3 * v) / 3 = v := by omega
    have h0c : (3 * v) % 3 = 0 := by omega
    have h1b : (3 * v + 1) / 3 = v := by omega
    have h1c : (3 * v + 1) % 3 = 1 := by omega
    have h2b : (3 * v + 2) / 3 = v := by omega
    have h2c : (3 * v + 2) % 3 = 2 := by omega
    have hcv : (c v).val = 0 ∨ (c v).val = 1 ∨ (c v).val = 2 := by have := (c v).isLt; omega
    rcases hcv with h | h | h <;> simp [h0b, h0c, h1b, h1c, h2b, h2c, h]
  | [] => simp [validInit] at hv
  | _ :: _ :: _ :: _ :: _ => simp [validInit] at hv

def graphE : List (ℕ × ℕ) := [(0, 1), (0, 8), (0, 24), (0, 30), (1, 15), (1, 16), (1, 49), (2, 36), (2, 38), (2, 39), (3, 18), (3, 25), (3, 34), (3, 48), (4, 7), (4, 14), (4, 15), (4, 16), (4, 23), (4, 25), (4, 34), (5, 10), (5, 13), (5, 28), (5, 30), (6, 20), (6, 39), (6, 40), (6, 41), (7, 22), (7, 44), (8, 17), (8, 21), (8, 49), (9, 38), (9, 39), (9, 40), (10, 21), (10, 22), (10, 44), (11, 15), (11, 28), (11, 38), (11, 49), (12, 23), (12, 27), (12, 34), (12, 48), (13, 27), (13, 37), (13, 48), (14, 19), (14, 22), (14, 33), (16, 24), (17, 18), (17, 37), (17, 48), (18, 21), (18, 44), (19, 26), (19, 35), (19, 41), (20, 31), (20, 33), (20, 45), (21, 30), (22, 28), (23, 24), (24, 27), (25, 44), (26, 36), (26, 42), (26, 47), (27, 30), (28, 37), (29, 38), (29, 40), (29, 46), (31, 32), (31, 43), (31, 47), (32, 38), (32, 46), (33, 41), (33, 43), (35, 36), (35, 38), (36, 45), (37, 49), (38, 43), (39, 45), (40, 42), (41, 42), (42, 46), (45, 47), (46, 47)]

def allClauses : CTree := N (N (N (N (N (N (N (N (N (L [24]) (L [199,247])) (N (L [53,107]) (L [288,60,104,20,128]))) (N (N (L [1,145]) (L [247,236,120,274])) (N (L [113,131]) (L [113])))) (N (N (N (L [156,158,160]) (L [43])) (N (L [75,165]) (L [288,290,82,185]))) (N (N (L [25,97]) (L [149,2,10])) (N (L [161,221]) (L []))))) (N (N (N (N (L [72,74,76]) (L [239,275])) (N (L [63,129]) (L [104,20,128]))) (N (N (L [17,233]) (L [233,250,278,237,252])) (N (L [123,273]) (L [])))) (N (N (N (L [252,254,256]) (L [269,168,293,226])) (N (L [87,117]) (L [79]))) (N (N (L [37,121]) (L [78,299])) (N (L [177,243]) (L [])))))) (N (N (N (N (N (L [30,32,34]) (L [221,275])) (N (L [59,233]) (L [183,82,20,128]))) (N (N (L [11,101]) (L [274,272,247,236])) (N (L [115,247]) (L [])))) (N (N (N (L [204,206,208]) (L [201])) (N (L [81,165]) (L [103]))) (N (N (L [33,81]) (L [129,64,299])) (N (L [165,183]) (L []))))) (N (N (N (N (L [114,116,118]) (L [255,279])) (N (L [67,169]) (L [111]))) (N (N (L [23,155]) (L [120,40,124,236,270])) (N (L [143,149]) (L [])))) (N (N (N (L [288,290,292]) (L [279,287,230])) (N (L [103,223]) (L [23]))) (N (N (L [41,245]) (L [9])) (N (L [189,261]) (L []))))))) (N (N (N (N (N (N (L [6,8,10]) (L [213,219])) (N (L [49,295]) (L [268,20,128]))) (N (N (L [3,183]) (L [285,218,270,160])) (N (L [115,157]) (L [])))) (N (N (N (L [180,182,184]) (L [151])) (N (L [73,289]) (L [83,48]))) (N (N (L [31,61]) (L [167,20,78,292])) (N (L [157,283]) (L []))))) (N (N (N (N (L [90,92,94]) (L [247,253])) (N (L [61,265]) (L [75,128]))) (N (N (L [19,109]) (L [279,38,229,230])) (N (L [131,185]) (L [])))) (N (N (N (L [271,275]) (L [131,110,268])) (N (L [101,149]) (L [222]))) (N (N (L [39,237]) (L [181,48,128])) (N (L [179,281]) (L [])))))) (N (N (N (N (N (L [48,50,52]) (L [229,259])) (N (L [55,241]) (L [82,20,128]))) (N (N (L [13,217]) (L [236,252,230])) (N (L [125,191]) (L [])))) (N (N (N (L [228,230,232]) (L [241,262,230,122,279,190])) (N (L [83,227]) (L [35,290,82]))) (N (N (L [35,173]) (L [64,299])) (N (L [173,227]) (L []))))) (N (N (N (N (L [132,134,136]) (L [275,287])) (N (L [71,299]) (L [163,74,185,106]))) (N (N (L [21,291]) (L [236,233,230])) (N (L [153,267]) (L [])))) (N (N (N (L [5,11]) (L [121,258,190])) (N (L [105,291]) (L [75]))) (N (N (L [47,137]) (L [81,185,288])) (N (L [197,233]) (L [])))))))) (N (N (N (N (N (N (N (L [0,2,4]) (L [199,259])) (N (L [51,129]) (L [111,268,20,128]))) (N (N (L [5,149]) (L [219,12,160,230])) (N (L [111,267]) (L [])))) (N (N (N (L [168,170,172]) (L [97])) (N (L [75,207]) (L [82,185,48]))) (N (N (L [25,151]) (L [106,127,104,299])) (N (L [159,255]) (L []))))) (N (N (N (N (L [78,80,82]) (L [243,255])) (N (L [61,133]) (L [83,128]))) (N (N (L [15,237]) (L [252,230])) (N (L [127,181]) (L [])))) (N (N (N (L [264,266,268]) (L [185,0,164,76])) (N (L [87,201]) (L [227]))) (N (N (L [41,125]) (L [299])) (N (L [175,277]) (L [])))))) (N (N (N (N (N (L [39,41]) (L [225,297])) (N (L [57,237]) (L [78,292,82,20,128]))) (N (N (L [9,297]) (L [275,120,40,236])) (N (L [121,187]) (L [])))) (N (N (N (L [216,218,220]) (L [37,244,54,236])) (N (L [79,223]) (L [296]))) (N (N (L [31,169]) (L [163,146,184,10])) (N (L [169,223]) (L []))))) (N (N (N (N (L [121,125]) (L [271,283])) (N (L [69,231]) (L [81,20,185]))) (N (N (L [23,209]) (L [41,236,58,240])) (N (L [147,165]) (L [])))) (N (N (N (L [294,296,298]) (L [125,236,54,250,252])) (N (L [107,227]) (L [290]))) (N (N (L [39,249]) (L [79,60,104,128])) (N (L [191,287]) (L []))))))) (N (N (N (N (N (N (L [18,20,22]) (L [215,233])) (N (L [53,299]) (L [291,183,82]))) (N (N (L [9,93]) (L [249,236,252,230])) (N (L [115,211]) (L [])))) (N (N (N (L [192,194,196]) (L [117])) (N (L [77,293]) (L [48]))) (N (N (L [35,65]) (L [75,20,292])) (N (L [161,287]) (L []))))) (N (N (N (N (L [102,104,106]) (L [251,257])) (N (L [65,269]) (L [51]))) (N (N (L [23,113]) (L [229,161,230])) (N (L [137,173]) (L [])))) (N (N (N (L [279,281]) (L [233,120,194,190])) (N (L [105,111]) (L [64]))) (N (N (L [37,241]) (L [11,148,2])) (N (L [189,195]) (L [])))))) (N (N (N (N (N (L [60,62,64]) (L [235,271])) (N (L [59,245]) (L [181,20,128]))) (N (N (L [17,221]) (L [229,270,252,230])) (N (L [125,203]) (L [])))) (N (N (N (L [240,242,244]) (L [244,240,262,230,273,194,190])) (N (L [81,291]) (L [290,82]))) (N (N (L [33,183]) (L [23,110,268])) (N (L [179,233]) (L []))))) (N (N (N (N (L [144,146,148]) (L [279,285])) (N (L [77,143]) (L [83,34,74,106]))) (N (N (L [25,43]) (L [230])) (N (L [157,217]) (L [])))) (N (N (N (L [3,51]) (L [229,252,287])) (N (L [109,127]) (L [106]))) (N (N (L [49,103]) (L [182,288,60,104,128])) (N (L [195,279]) (L []))))))))) (N (N (N (N (N (N (N (N (L [86]) (L [203,251])) (N (L [49,127]) (L [81,226,52,166,292,20,128]))) (N (N (L [3,147]) (L [287,230])) (N (L [109,265]) (L [])))) (N (N (N (L [162,164,166]) (L [91])) (N (L [77,167]) (L [289,82,185,0]))) (N (N (L [25,139]) (L [147,166,74])) (N (L [157,253]) (L []))))) (N (N (N (N (L [75,77]) (L [241,253])) (N (L [65,131]) (L [20,128]))) (N (N (L [13,235]) (L [160,252,230])) (N (L [125,275]) (L [])))) (N (N (N (L [258,260,262]) (L [79,173,106,299])) (N (L [87,135]) (L [35]))) (N (N (L [39,123]) (L [110,299])) (N (L [179,245]) (L [])))))) (N (N (N (N (N (L [36,38,40]) (L [223,295])) (N (L [55,235]) (L [105,292,82,20,128]))) (N (N (L [7,295]) (L [247,236,252,230])) (N (L [119,251]) (L [])))) (N (N (N (L [210,212,214]) (L [173,30,64])) (N (L [83,167]) (L [295]))) (N (N (L [35,83]) (L [21,131])) (N (L [167,185]) (L []))))) (N (N (N (N (L [120,122,124]) (L [257,281])) (N (L [71,173]) (L [183]))) (N (N (L [21,207]) (L [40,124,236,270,246])) (N (L [145,163]) (L [])))) (N (N (N (L [289,293]) (L [251,252,160])) (N (L [105,225]) (L [289]))) (N (N (L [37,247]) (L [183,79,104])) (N (L [187,283]) (L []))))))) (N (N (N (N (N (N (L [12,14,16]) (L [211,229])) (N (L [51,297]) (L [293,183,112,20]))) (N (N (L [5,185]) (L [41,257,236,230])) (N (L [119,161]) (L [])))) (N (N (N (L [186,188,190]) (L [205])) (N (L [75,291]) (L [33,48]))) (N (N (L [33,63]) (L [81,166,20,148,292])) (N (L [159,285]) (L []))))) (N (N (N (N (L [96,98,100]) (L [249,255])) (N (L [63,267]) (L [128]))) (N (N (L [21,111]) (L [38,270,229,230])) (N (L [133,169]) (L [])))) (N (N (N (L [276,278,280]) (L [168,293,299])) (N (L [103,109]) (L [169]))) (N (N (L [41,239]) (L [33,172,60])) (N (L [187,193]) (L [])))))) (N (N (N (N (N (L [54,56,58]) (L [233,263])) (N (L [57,243]) (L [103,83,128]))) (N (N (L [15,219]) (L [161,220,252,230])) (N (L [121,199]) (L [])))) (N (N (N (L [234,236,238]) (L [229,38,244,262,273,190])) (N (L [79,289]) (L [289,34,82]))) (N (N (L [31,181]) (L [127,78,299])) (N (L [175,229]) (L []))))) (N (N (N (N (L [138,140,142]) (L [277,283])) (N (L [75,141]) (L [103,226,34]))) (N (N (L [23,293]) (L [233,230])) (N (L [155,269]) (L [])))) (N (N (N (L [1,49]) (L [236,229,252,287])) (N (L [107,293]) (L [18]))) (N (N (L [45,267]) (L [222,226,34,60])) (N (L [193,277]) (L [])))))))) (N (N (N (N (N (N (N (L [1,3]) (L [203,263])) (N (L [53,131]) (L [185,82,288,60]))) (N (N (L [1,181]) (L [283,174,124,280,230])) (N (L [113,269]) (L [])))) (N (N (N (L [174,176,178]) (L [139])) (N (L [77,209]) (L [185,48]))) (N (N (L [25,205]) (L [79,64,299])) (N (L [161,257]) (L []))))) (N (N (N (N (L [79,83]) (L [245,257])) (N (L [65,137]) (L [2,148,48]))) (N (N (L [17,239]) (L [237,229,230])) (N (L [129,183]) (L [])))) (N (N (N (L [270,272,274]) (L [173,268,293,299])) (N (L [99,147]) (L [293]))) (N (N (L [37,235]) (L [173,222])) (N (L [177,279]) (L [])))))) (N (N (N (N (N (L [42,44,46]) (L [227,299])) (N (L [59,239]) (L [292,82,20,128]))) (N (N (L [11,299]) (L [271,210,220,236,230])) (N (L [123,189]) (L [])))) (N (N (N (L [222,224,226]) (L [263,230,273,279])) (N (L [81,225]) (L [225]))) (N (N (L [33,171]) (L [131,64,299])) (N (L [171,225]) (L []))))) (N (N (N (N (L [126,128,130]) (L [273,285])) (N (L [67,295]) (L [289,226,20,34,106]))) (N (N (L [19,289]) (L [161,230])) (N (L [149,167]) (L [])))) (N (N (N (L [1,7]) (L [38,244,124,236,229,287])) (N (L [103,289]) (L [21]))) (N (N (L [41,251]) (L [49,182,288,60,104,128])) (N (L [193,229]) (L []))))))) (N (N (N (N (N (N (L [21,23]) (L [217,271])) (N (L [55,229]) (L [107,166,81,292,20,128]))) (N (N (L [9,99]) (L [257,247,236,230])) (N (L [119,215]) (L [])))) (N (N (N (L [198,200,202]) (L [135])) (N (L [79,163]) (L [1]))) (N (N (L [31,79]) (L [127,104,78,299])) (N (L [163,181]) (L []))))) (N (N (N (N (L [108,110,112]) (L [253,277])) (N (L [71,95]) (L [63]))) (N (N (L [21,153]) (L [125,186,233])) (N (L [141,147]) (L [])))) (N (N (N (L [282,284,286]) (L [219,210,160])) (N (L [107,113]) (L [269]))) (N (N (L [39,243]) (L [7,2,48])) (N (L [191,197]) (L [])))))) (N (N (N (N (N (L [66,68,70]) (L [237,273])) (N (L [61,127]) (L [127,52,83]))) (N (N (L [13,229]) (L [270,252,230])) (N (L [121,271]) (L [])))) (N (N (N (L [246,248,250]) (L [230,273,279,190])) (N (L [83,293]) (L [82]))) (N (N (L [35,185]) (L [289,22,0,182,78,34])) (N (L [175,241]) (L []))))) (N (N (N (N (L [150,152,154]) (L [281,287])) (N (L [73,163]) (L [2,48]))) (N (N (L [25,91]) (L [69])) (N (L [159,219]) (L [])))) (N (N (N (L [5,53]) (L [237,242,58,250,252])) (N (L [111,129]) (L [109]))) (N (N (L [51,105]) (L [83,183,60,104,20])) (N (L [197,281]) (L [])))))))))

lemma ok_init0 : (List.range' 0 48).all (fun i => validInit graphE 4 14 (allClauses.get 9 i)) = true := by decide
lemma ok_init1 : (List.range' 48 48).all (fun i => validInit graphE 4 14 (allClauses.get 9 i)) = true := by decide
lemma ok_init2 : (List.range' 96 48).all (fun i => validInit graphE 4 14 (allClauses.get 9 i)) = true := by decide
lemma ok_init3 : (List.range' 144 48).all (fun i => validInit graphE 4 14 (allClauses.get 9 i)) = true := by decide
lemma ok_init4 : (List.range' 192 48).all (fun i => validInit graphE 4 14 (allClauses.get 9 i)) = true := by decide
lemma ok_init5 : (List.range' 240 48).all (fun i => validInit graphE 4 14 (allClauses.get 9 i)) = true := by decide

lemma ok_init_all (i : ℕ) (hi : i < 288) :
    validInit graphE 4 14 (allClauses.get 9 i) = true := by
  by_cases h0 : i < 48
  · exact (List.all_eq_true.mp ok_init0) i (List.mem_range'.mpr ⟨i - 0, by omega, by omega⟩)
  by_cases h1 : i < 96
  · exact (List.all_eq_true.mp ok_init1) i (List.mem_range'.mpr ⟨i - 48, by omega, by omega⟩)
  by_cases h2 : i < 144
  · exact (List.all_eq_true.mp ok_init2) i (List.mem_range'.mpr ⟨i - 96, by omega, by omega⟩)
  by_cases h3 : i < 192
  · exact (List.all_eq_true.mp ok_init3) i (List.mem_range'.mpr ⟨i - 144, by omega, by omega⟩)
  by_cases h4 : i < 240
  · exact (List.all_eq_true.mp ok_init4) i (List.mem_range'.mpr ⟨i - 192, by omega, by omega⟩)
  exact (List.all_eq_true.mp ok_init5) i (List.mem_range'.mpr ⟨i - 240, by omega, by omega⟩)

lemma ok_ids_append {L1 L2 : List (ℕ × List ℕ)} {s a b : ℕ}
    (h1 : L1.map Prod.fst = List.range' s a)
    (h2 : L2.map Prod.fst = List.range' (s + a) b) :
    (L1 ++ L2).map Prod.fst = List.range' s (a + b) := by
  rw [List.map_append, h1, h2, ← List.range'_append, Nat.one_mul]

def steps0 : List (ℕ × List ℕ) := [(288, [0,94]), (289, [0,95]), (290, [0,96]), (291, [0,97]), (292, [0,98]), (293, [0,99]), (294, [1,176]), (295, [1,177]), (296, [1,178]), (297, [295,108,214,8,28,101,146,14]), (298, [115,118,45,46,139,141,13]), (299, [296,271,208,280,243,259,269,39,205,256,25,114,44,135,237,35,241,298,9,119,122,46,47,273,278,48]), (300, [296,280,243,118,239,273,35,48,238,278,44,268,49,248,37,202,25,114,206,9,39,122,256,47]), (301, [271,208,135,268,298,49,9,248,114,37,25,202]), (302, [296,271,208,46,119,141,301,44,136,252,13,38,137,245,45,37,117,248,9,49,112,258,25,39,206]), (303, [296,208,280,254,243,299,300,302,120,241,275,35,48,237,276,44,252,38,245,37,248,49,258,39,206,257,25,47,112,122,9]), (304, [292,189,175,93,150,195,221,31,87,6,84,23,182,22,184,43,171,235,18,34,103,297]), (305, [290,108,267,134,75,103,167,170,297,8,43,145,110,185,22,126,12,62,130,27,210,36,69,233,2,33,59,64,218,4,30,71,180,21]), (306, [291,69,233,2,33,65,159,217,30,16,216,157,29]), (307, [295,189,175,166,267,134,108,214,28,146,305,18,104,168,171,8,43,109,184,22,127,182,12,61,129,306,36,211,27,145,192,14,23,149,193,50]), (308, [288,295,145,192,23,193,50,125,149,11,14,124,146,28]), (309, [295,288,189,175,166,267,134,304,307,34,107,235,43,170,184,18,22,168,127,182,12,61,129,306,308,27,144,211,36,109,8,102,14,146,148,28,50,124,125,11]), (310, [296,252,269,38,245,37,203,248,25,49,206,258,39]), (311, [294,223,260,32,41,196,199,24]), (312, [296,284,250,230,243,254,280,303,51,207,263,270,310,44,79,135,237,261,35,241,311,42,78,5,82,45,298,117,9,113,119,122,25,46,206,273,39,48,256,278,47]), (313, [294,201,278,24,48,196,226,32]), (314, [296,114,206,39,256,47,122,277,9,48,298,275]), (315, [296,135,298,284,250,9,117,45,270,51,208,301,25,259,205,39]), (316, [296,202,205,37,39,248,259,49]), (317, [250,268,316,135,230,313,314,25,113,315,120,275,9,48,121,277,47]), (318, [284,230,79,261,311,317,82,271,5,51,78,263,42]), (319, [116,138,13,140,46,120,275,9,48,121,277,47])]
def steps1 : List (ℕ × List ℕ) := [(320, [296,121,256,39,206,25,113,208,9,51,117,270,45]), (321, [230,250,284,287,312,53,242,253,279,313,318,44,136,238,252,35,38,240,246,37,202,319,320,47,122,277,48,275,46,118,140,9,314,117,25,45,208,270,51]), (322, [77,311,5,261,80,44]), (323, [249,285,53,243,254,35,238,44,251,268,38,247,37,316,203,25]), (324, [229,283,32,51,222,264,42]), (325, [281,275,227,321,114,117,45,81,137,270,322,324,55,323,237,239,44,46,136,141,13]), (326, [321,122,277,48,275,281,325,9,112,115,118,298,45,46,135,272,240,44,238,35,242,53,254,286,310,55,204,282,25,51,208]), (327, [294,296,256,39,206,200,24,197,121,321,275,281,325,9,113,119,25,46,207,239,323,55,283,324,51,322,272,81,45]), (328, [320,51,207]), (329, [294,321,200,24,197,327,48,226,32,228,55,283,328,52,272,324,45,322,81]), (330, [209,272,25,45,113,115,9]), (331, [263,270,42,45,77,260,83,5,41,79,262,44]), (332, [294,296,321,326,329,47,123,201,257,278,313,24,39,48,224,198,205,280,330,331,51,208,283,25,55,204,249,285,37,53,246,255,310,38,44,251]), (333, [294,332,138,116,82,197,227,24,48,198,200,274,277,47,123,9,118,46,142,13,135,44,80,262,5,41,76,260,42]), (334, [332,271,51,264,333,209,321,79,237,322,324,42,55,222,323,32,281,226,48]), (335, [332,271,82,321,51,264,333,313,334,44,80,136,238,5,319,76,240,274,42,35,48,223,242,281,32,53,228,286,55]), (336, [136,238,319,240,274,35,48,242,281,53]), (337, [321,335,282,55,286,263,332,82,313,336,44,79,322,5,42,78]), (338, [337,224,333]), (339, [237,135,338,279,273,321,138,271,13,142,46,240,35,244,53,286,55,282,323,51,209]), (340, [339,237,135,321,54,243,286,35,55,241,323,298,114,9]), (341, [339,251,237,338,279,273,321,340,53,244,255,35,38,240,246,46,120,9,112,330,51,208,283,25,55,204,249,37]), (342, [294,296,197,24,198,224,338,279,276,273,321,237,251,339,331,341,10,113,119,122,46,47,241,257,35,39,243,205,53,330,25,255,51,204,38,283,246,55,37,249]), (343, [26,204,310,37,246]), (344, [330,25,51,208]), (345, [296,344,112,205,9,39,122,257,47]), (346, [117,120,45,46,137,141,13]), (347, [294,338,276,273,321,197,224,24,198,342,44,80,136,262,41,260,42,76,263,5,82,346,345,209,343,51,249,283,55]), (348, [321,338,225,347,32,229,55,249,343,136,282,276,273,346,345]), (349, [321,338,225,347,32,229,55,282,223,80,348,82,271,5,51,76,264,42]), (350, [321,338,225,276,279,347,32,229,55,249,282,349,44,251,339,341,10,345,204,209,37,51,246,303,38,53,255]), (351, [350,154])]
def steps2 : List (ℕ × List ℕ) := [(352, [290,66,180,2,21,59,71,4]), (353, [291,215,218,29,33,158,159,16]), (354, [351,75,134,129,12,62,352,210,156,15,152,309,267,22,184,187,43,56,171,235,165,34,305,18,169,353,30,64,217,2,33,69,232,36]), (355, [351,156,15,152,267,103,170,297,43,34,235]), (356, [293,161,169,18,174,56,91,164,6,16,90,162,40]), (357, [293,168,174,33,56,217,91,30,6,353,90,162,40]), (358, [293,162,165,40,56,90,91,6]), (359, [351,156,15,152,309,134,75,129,190,210,12,62,352,354,183,23,85,356,358,353,30,64,217,2,33,69,232,36]), (360, [351,295,288,292,355,156,15,152,309,144,211,14,100,146,148,297,28,34,124,107,11,8,125,105,111,50,18,36,221,168,231,31,33,87,356]), (361, [292,85,87,308,31,221]), (362, [217,231,30,36,352,68]), (363, [351,355,156,15,152,309,75,212,361,356,358,353,362,33,168,232,18,36,105,109,297,8,34,107]), (364, [134,355,360,363,27,129,359,12,127]), (365, [134,129,359,12,127]), (366, [292,86,88,23,31,193,220,50]), (367, [293,91,164,6,89,40,163,16,160,306,36,231,109,33,8,169,104,18]), (368, [351,364,150,145,102,156,15,152,309,134,365,27,130,191,211,12,61,126,366,367,56,92,188,6,22,84,183,23]), (369, [351,368,156,15,152,364,102,103,8,107,34,305,183,309,173,56,92,150,366,23,6,84]), (370, [351,75,134,156,15,152,309,364,102,145,368,103,173,8,56,110,165,369,191,27,129,210,12,36,62,69,233,352,2,353,30,64]), (371, [351,370,153,236,15,43,155,266,58]), (372, [370,351,289,67,210,27,131,12,62,133,2,58,60,73,155,4,15,70,151,20]), (373, [295,101,107,14,34,147,213,28]), (374, [290,60,72,2,21,64,179,30]), (375, [370,59,73,2,58,63,133,12]), (376, [289,370,351,70,74,20,58,151,155,15]), (377, [376,370,170,167,68,232,33,219,374,4,73,375,58,126,266,22,43,186]), (378, [370,103,170,371,373,8,111,377,36,372,126,132,22,58,186,266,43]), (379, [378,126,129,22,27,189,145,212,56,14,36,174,101,109,18,8,105]), (380, [291,376,233,168,174,33,56,159,166,16,306,157,3,59,29,4,216,374]), (381, [371,43,373,235,8,34,106]), (382, [370,378,379,372,36,111,380,18,172,381,184,265,22,58,128,133,12]), (383, [370,232,68,105,169,172,175,33,381,358,217,184,265,353,30,22,58,66,128,133,2,12,61])]
def steps3 : List (ℕ × List ℕ) := [(384, [376,291,378,382,68,232,383,18,174,56,166,189,22,126,375,4,374,216,219,29,33,157,159,16]), (385, [370,168,171,357,33,43,66,231,265,58,133,12,61,129,2,27,68,212,36]), (386, [370,182,194,50,148,378,384,57,187,356,22,128,186,385,18,105,383,381,265,58,133,12,129,27,145,212,14,36,101,109,8]), (387, [111,380,18,103,170,8,371,373]), (388, [291,376,386,308,366,27,6,129,143,210,91,384,188,56,166,175,387,36,68,232,375,4,374,216,219,29,33,157,159,16]), (389, [376,291,232,68,93,166,189,6,84,23,182,22,126,375,4,374,216,219,29,33,157,159,16]), (390, [174,188,18,377]), (391, [128,186,385]), (392, [388,195,68,389,390,56,173,187,18,356,357,66,2,61,391,22,127,182,12,23,131,190,27]), (393, [392,388,195,182,188,23,56,190,173,27,18,356,212,168,33,36,231]), (394, [393,18,356,174,391,56,22,187]), (395, [370,392,393,394,170,378,143,27,212,36,372,126,132,22,58,186,266,43]), (396, [388,195,392,395,57,93,189,6,84,23,182,382,22,143,126,27,372,212,36]), (397, [172,105,126,184,372,381,100,143,8,27,110,212,36]), (398, [370,396,172,105,388,150,109,372,297,8,132,107,58,34,266,234,43]), (399, [370,172,105,129,143,12,381,133,265,58]), (400, [398,396,397,105,22,128,399,27,212,36,110,383,8,100]), (401, [388,195,396,169,175,358,353,398,400,127,182,23,190,27,131,212,12,36,61,68,232,2,33,60,362]), (402, [293,291,376,401,361,27,129,89,40,163,92,169,175,56,164,16,157,160,29,33,216,217,30,65,375,374,4]), (403, [376,375,374,4]), (404, [293,291,401,361,27,210,129,89,40,163,157,160,29,216,403,3,68,306,36]), (405, [293,401,89,361,40,27,163,129,143,210,402,404,16,159,164,387,36,68,232,403,33,219]), (406, [405,130]), (407, [405,144]), (408, [405,191]), (409, [405,211]), (410, [407,408,111,104,380,8,91,100,6,14,366,150]), (411, [408,407,91,187,6,22,366,185,150,43,14,234,100,297,8,34,107]), (412, [293,408,295,288,111,159,167,16,163,166,40,89,410,18,172,411,56,188,22,181,184,23,381,195,146,148,28,50,124,125,11]), (413, [408,295,288,181,184,23,381,195,146,148,28,50,124,125,11]), (414, [293,172,175,413,22,188,56,164,411,16,89,163,40]), (415, [406,291,409,295,288,408,292,12,128,63,403,2,216,219,67,29,36,157,111,412,33,168,414,18,173,387,146,148,28,124,11,125,50,195,221,23,31,84,181,87,6,22,93,188,56])]
def steps4 : List (ℕ × List ℕ) := [(416, [295,288,408,292,387,56,146,148,93,28,124,11,125,50,195,221,23,31,84,87,6]), (417, [409,111,173,367,18,7,410]), (418, [406,295,288,408,415,3,12,128,417,387,416,146,148,188,28,22,124,181,11,23,125,195,50]), (419, [406,415,3,12,128,111,418,414,17,160,306]), (420, [406,409,419,36,231,12,128,105,169,414,33,160]), (421, [406,295,288,408,292,420,12,128,104,18,170,173,371,373,146,148,28,124,11,125,50,195,221,23,31,84,181,87,6,22,93,188,56]), (422, [406,409,407,295,288,408,292,12,128,419,36,109,231,420,421,8,102,14,146,148,28,124,11,125,50,195,221,23,31,84,181,87,6,22,93,188,56,173,356,18,33,168]), (423, [422,61]), (424, [422,126]), (425, [422,132]), (426, [425,370,58]), (427, [426,266]), (428, [407,409,295,288,408,292,102,111,14,36,146,148,231,28,124,11,125,50,195,221,23,31,84,87,6,93,56,173,356,18,33,168]), (429, [423,409,173,417,18,36,104,109,8]), (430, [292,408,288,295,409,428,429,416,56,36,93,109,8,104,18,170,371,373,146,148,28,124,11,125,50,195,221,23,31,84,87,6]), (431, [424,427,430,174,188,18,22,170,186,43]), (432, [431,19]), (433, [431,105]), (434, [431,172]), (435, [431,175]), (436, [434,427,43]), (437, [436,234]), (438, [407,433,437,14,100,8,297,107,34]), (439, [438,150]), (440, [439,408,366]), (441, [440,423,433,432,409,367]), (442, [441,435,56]), (443, [442,92]), (444, [442,165]), (445, [443,440,6]), (446, [444,433,431,414]), (447, [445,84])]
def steps5 : List (ℕ × List ℕ) := [(448, [446,183]), (449, [447,448,408,23])]

lemma ok_steps0 : steps0.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids0 : steps0.map Prod.fst = List.range' 288 32 := by decide
lemma ok_steps1 : steps1.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids1 : steps1.map Prod.fst = List.range' 320 32 := by decide
lemma ok_steps2 : steps2.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids2 : steps2.map Prod.fst = List.range' 352 32 := by decide
lemma ok_steps3 : steps3.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids3 : steps3.map Prod.fst = List.range' 384 32 := by decide
lemma ok_steps4 : steps4.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids4 : steps4.map Prod.fst = List.range' 416 32 := by decide
lemma ok_steps5 : steps5.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids5 : steps5.map Prod.fst = List.range' 448 2 := by decide

def allSteps : List (ℕ × List ℕ) := steps0 ++ steps1 ++ steps2 ++ steps3 ++ steps4 ++ steps5

lemma ok_allSteps : allSteps.all (fun p => stepOk allClauses p.1 p.2) = true := by
  simp only [allSteps, List.all_append, Bool.and_eq_true, ok_steps0, ok_steps1, ok_steps2, ok_steps3, ok_steps4, ok_steps5, and_self]

lemma ok_ids : allSteps.map Prod.fst = List.range' 288 162 := by
  unfold allSteps
  have h_id1 : (steps0 ++ steps1).map Prod.fst = List.range' 288 64 := ok_ids_append ok_ids0 ok_ids1
  have h_id2 : ((steps0 ++ steps1) ++ steps2).map Prod.fst = List.range' 288 96 := ok_ids_append h_id1 ok_ids2
  have h_id3 : (((steps0 ++ steps1) ++ steps2) ++ steps3).map Prod.fst = List.range' 288 128 := ok_ids_append h_id2 ok_ids3
  have h_id4 : ((((steps0 ++ steps1) ++ steps2) ++ steps3) ++ steps4).map Prod.fst = List.range' 288 160 := ok_ids_append h_id3 ok_ids4
  have h_id5 : (((((steps0 ++ steps1) ++ steps2) ++ steps3) ++ steps4) ++ steps5).map Prod.fst = List.range' 288 162 := ok_ids_append h_id4 ok_ids5
  exact h_id5

lemma final_empty : allClauses.get 9 449 = [] := by
  decide

lemma prove_all (a : ℕ → Bool)
    (hinit : ∀ i, i < 288 → evalCl a (allClauses.get 9 i) = true) :
    ∀ k, k ≤ 162 → ∀ i, i < 288 + k → evalCl a (allClauses.get 9 i) = true := by
  intro k
  induction k with
  | zero => intro _ i hi; exact hinit i hi
  | succ k ih =>
    intro hle i hi
    by_cases hlt : i < 288 + k
    · exact ih (by omega) i hlt
    · have heq : i = 288 + k := by omega
      subst heq
      have hlen : allSteps.length = 162 := by
        have := congrArg List.length ok_ids
        simp at this; exact this
      have hk : k < allSteps.length := by omega
      have hmem : allSteps[k] ∈ allSteps := List.getElem_mem hk
      have hfst : (allSteps[k]).1 = 288 + k := by
        have := congrArg (fun l => l[k]?) ok_ids
        simp [hk, List.getElem?_range' (by omega : k < 162)] at this
        exact this
      have hst : stepOk allClauses (allSteps[k]).1 (allSteps[k]).2 = true :=
        (List.all_eq_true.mp ok_allSteps) _ hmem
      rw [hfst] at hst
      exact stepOk_sound allClauses a (288 + k) (allSteps[k]).2 (ih (by omega)) hst

end PEqualNP.Outside.L_lib_27791_aux

open PEqualNP.Outside.L_lib_27791_aux

theorem PEqualNP.Outside.L_lib_27791 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 8), (0, 24), (0, 30), (1, 15), (1, 16), (1, 49), (2, 36), (2, 38), (2, 39), (3, 18), (3, 25), (3, 34), (3, 48), (4, 7), (4, 14), (4, 15), (4, 16), (4, 23), (4, 25), (4, 34), (5, 10), (5, 13), (5, 28), (5, 30), (6, 20), (6, 39), (6, 40), (6, 41), (7, 22), (7, 44), (8, 17), (8, 21), (8, 49), (9, 38), (9, 39), (9, 40), (10, 21), (10, 22), (10, 44), (11, 15), (11, 28), (11, 38), (11, 49), (12, 23), (12, 27), (12, 34), (12, 48), (13, 27), (13, 37), (13, 48), (14, 19), (14, 22), (14, 33), (16, 24), (17, 18), (17, 37), (17, 48), (18, 21), (18, 44), (19, 26), (19, 35), (19, 41), (20, 31), (20, 33), (20, 45), (21, 30), (22, 28), (23, 24), (24, 27), (25, 44), (26, 36), (26, 42), (26, 47), (27, 30), (28, 37), (29, 38), (29, 40), (29, 46), (31, 32), (31, 43), (31, 47), (32, 38), (32, 46), (33, 41), (33, 43), (35, 36), (35, 38), (36, 45), (37, 49), (38, 43), (39, 45), (40, 42), (41, 42), (42, 46), (45, 47), (46, 47)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col, h0⟩
  have h0_e : col 4 ≠ col 14 := h0 (4, 14) (by decide)
  let c : ℕ → Fin 3 := fun v => perm3 (col 4) (col 14) (col v)
  have hE : ∀ e ∈ graphE, c e.1 ≠ c e.2 :=
    fun e he => perm3_ne (col 4) (col 14) (col e.1) (col e.2) h0_e (h0 e he)
  have hu0 : c 4 = 0 := perm3_a (col 4) (col 14)
  have hv0 : c 14 = 1 := perm3_b (col 4) (col 14) h0_e
  have hinit : ∀ i, i < 288 → evalCl (ofCol c) (allClauses.get 9 i) = true :=
    fun i hi => validInit_sound graphE 4 14 c hu0 hv0 hE _ (ok_init_all i hi)
  have hall := prove_all (ofCol c) hinit 162 (le_refl _) 449 (by omega)
  rw [final_empty] at hall
  exact Bool.noConfusion hall
