import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27615_aux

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

def graphE : List (ℕ × ℕ) := [(0, 7), (0, 31), (0, 33), (0, 50), (1, 6), (1, 9), (1, 28), (2, 13), (2, 35), (2, 42), (3, 18), (3, 23), (3, 31), (3, 50), (4, 9), (4, 11), (4, 24), (4, 30), (4, 41), (5, 15), (5, 16), (5, 33), (5, 46), (6, 18), (6, 31), (6, 45), (7, 25), (7, 43), (7, 44), (8, 12), (8, 21), (8, 42), (9, 15), (9, 16), (9, 37), (9, 43), (9, 44), (9, 45), (9, 49), (10, 18), (10, 23), (10, 39), (10, 40), (11, 21), (11, 38), (11, 48), (12, 13), (12, 14), (12, 19), (13, 22), (13, 29), (14, 21), (14, 22), (14, 48), (15, 51), (16, 39), (17, 34), (17, 35), (17, 36), (17, 47), (18, 28), (19, 29), (19, 42), (20, 26), (20, 36), (20, 47), (21, 27), (22, 42), (23, 37), (23, 49), (24, 25), (24, 40), (24, 44), (25, 33), (25, 46), (26, 34), (26, 41), (27, 28), (27, 42), (28, 40), (29, 32), (29, 35), (30, 32), (30, 35), (30, 38), (31, 51), (32, 42), (33, 51), (34, 35), (36, 47), (37, 39), (38, 42), (39, 46), (40, 46), (41, 42), (42, 48), (43, 50), (45, 51), (49, 50)]

def allClauses : CTree := N (N (N (N (N (N (N (N (N (L [24]) (L [203,311])) (N (L [57,225]) (L [22,234,300]))) (N (N (L [5,203]) (L [253,194,292])) (N (L [117,177]) (L [])))) (N (N (N (L [180,182,184]) (L [93])) (N (L [79,133]) (L []))) (N (N (L [35,95]) (L [277,311])) (N (L [153,279]) (L []))))) (N (N (N (N (L [90,92,94]) (L [249,255])) (N (L [65,245]) (L [61]))) (N (N (L [21,111]) (L [103,120,286])) (N (L [133,253]) (L [])))) (N (N (N (L [264,266,268]) (L [243,168,305,311])) (N (L [97,235]) (L []))) (N (N (L [43,151]) (L [235,189])) (N (L [177,213]) (L [])))))) (N (N (N (N (N (L [42,44,46]) (L [227,239])) (N (L [61,139]) (L [298]))) (N (N (L [17,83]) (L [217,124,286])) (N (L [121,217]) (L [])))) (N (N (N (L [222,224,226]) (L [211,178,78,14])) (N (L [89,131]) (L []))) (N (N (L [35,281]) (L [300,22,281])) (N (L [165,255]) (L []))))) (N (N (N (N (L [138,140,142]) (L [275,311])) (N (L [75,81]) (L []))) (N (N (L [19,301]) (L [153,42,311])) (N (L [149,155]) (L [])))) (N (N (N (L [306,308,310]) (L [208,160,106,286])) (N (L [103,217]) (L []))) (N (N (L [49,127]) (L [153])) (N (L [187,307]) (L []))))))) (N (N (N (N (N (N (L [12,14,16]) (L [217,283])) (N (L [57,297]) (L [305]))) (N (N (L [7,37]) (L [75,214,162])) (N (L [119,257]) (L [])))) (N (N (N (L [204,206,208]) (L [267])) (N (L [81,177]) (L []))) (N (N (L [33,201]) (L [65,22,300])) (N (L [161,209]) (L []))))) (N (N (N (N (L [114,116,118]) (L [257,293])) (N (L [71,233]) (L [237]))) (N (N (L [23,143]) (L [215,256,162])) (N (L [143,227]) (L [])))) (N (N (N (L [288,290,292]) (L [3,152,42,202])) (N (L [107,209]) (L []))) (N (N (L [47,263]) (L [22,235,300])) (N (L [183,213]) (L [])))))) (N (N (N (N (N (L [72,74,76]) (L [239,281])) (N (L [63,237]) (L [31]))) (N (N (L [13,253]) (L [77,80,128,136,292])) (N (L [123,285]) (L [])))) (N (N (N (L [243,245]) (L [76,80,253,293])) (N (L [87,291]) (L []))) (N (N (L [39,189]) (L [37,112])) (N (L [175,193]) (L []))))) (N (N (N (N (L [156,158,160]) (L [67])) (N (L [77,89]) (L []))) (N (N (L [25,145]) (L [239,311])) (N (L [151,199]) (L [])))) (N (N (N (L [3,189]) (L [75,84,255,214])) (N (L [105,285]) (L []))) (N (N (L [51,255]) (L [243])) (N (L [195,255]) (L [])))))))) (N (N (N (N (N (N (N (L [0,2,4]) (L [207,213])) (N (L [57,267]) (L [234,300]))) (N (N (L [3,303]) (L [253,83,214,292])) (N (L [115,253]) (L [])))) (N (N (N (L [192,194,196]) (L [225])) (N (L [83,137]) (L []))) (N (N (L [35,101]) (L [311])) (N (L [157,205]) (L []))))) (N (N (N (N (L [102,104,106]) (L [253,289])) (N (L [71,131]) (L [62]))) (N (N (L [19,139]) (L [214,212,162])) (N (L [137,257]) (L [])))) (N (N (N (L [276,278,280]) (L [277,168,305,311])) (N (L [103,205]) (L []))) (N (N (L [47,155]) (L [189])) (N (L [183,195]) (L [])))))) (N (N (N (N (N (L [60,62,64]) (L [235,277])) (N (L [65,143]) (L [201]))) (N (N (L [15,213]) (L [213,106,208])) (N (L [125,221]) (L [])))) (N (N (N (L [234,236,238]) (L [255,162,287,293])) (N (L [89,137]) (L []))) (N (N (L [39,111]) (L [43,154])) (N (L [171,243]) (L []))))) (N (N (N (N (L [150,152,154]) (L [299,305])) (N (L [73,85]) (L []))) (N (N (L [23,305]) (L [19,110,311])) (N (L [149,245]) (L [])))) (N (N (N (L [5,47]) (L [178,78,255,214])) (N (L [107,221]) (L []))) (N (N (L [53,131]) (L [203])) (N (L [191,311]) (L []))))))) (N (N (N (N (N (N (L [30,32,34]) (L [221,287])) (N (L [63,111]) (L [19]))) (N (N (L [11,173]) (L [160,208,286,162])) (N (L [123,159]) (L [])))) (N (N (N (L [213,215]) (L [297])) (N (L [85,127]) (L []))) (N (N (L [31,277]) (L [23,47])) (N (L [161,251]) (L []))))) (N (N (N (N (L [126,128,130]) (L [263,305])) (N (L [71,293]) (L []))) (N (N (L [21,189]) (L [162])) (N (L [143,299]) (L [])))) (N (N (N (L [300,302,304]) (L [205,218,106,286,160])) (N (L [105,213]) (L []))) (N (N (L [51,75]) (L [151,234])) (N (L [183,231]) (L [])))))) (N (N (N (N (N (L [79,81]) (L [243,279])) (N (L [61,241]) (L [65]))) (N (N (L [17,257]) (L [208,286,162])) (N (L [129,165]) (L [])))) (N (N (N (L [252,254,256]) (L [253,293])) (N (L [91,307]) (L []))) (N (N (L [37,271]) (L [300,281])) (N (L [179,197]) (L []))))) (N (N (N (N (L [168,170,172]) (L [181])) (N (L [75,117]) (L []))) (N (N (L [25,247]) (L [64,62,112,242])) (N (L [155,203]) (L [])))) (N (N (N (L [1,199]) (L [257,73,214,160,208])) (N (L [111,171]) (L []))) (N (N (L [57,93]) (L [0,138,300,22])) (N (L [199,307]) (L []))))))))) (N (N (N (N (N (N (N (N (L [56]) (L [205,211])) (N (L [57,261]) (L [65,234]))) (N (N (L [1,301]) (L [131,86,292])) (N (L [119,179]) (L [])))) (N (N (N (L [186,188,190]) (L [99])) (N (L [81,135]) (L []))) (N (N (L [31,97]) (L [281,311])) (N (L [155,281]) (L []))))) (N (N (N (N (L [96,98,100]) (L [251,257])) (N (L [69,129]) (L [223]))) (N (N (L [23,113]) (L [286,162])) (N (L [135,255]) (L [])))) (N (N (N (L [270,272,274]) (L [153,242,280])) (N (L [101,239]) (L []))) (N (N (L [45,153]) (L [33,189])) (N (L [179,215]) (L [])))))) (N (N (N (N (N (L [48,50,52]) (L [229,253])) (N (L [63,141]) (L [143]))) (N (N (L [13,211]) (L [215,176,196])) (N (L [123,219]) (L [])))) (N (N (N (L [228,230,232]) (L [213,178,194])) (N (L [87,135]) (L []))) (N (N (L [37,109]) (L [45,188,0,154])) (N (L [167,257]) (L []))))) (N (N (N (N (L [144,146,148]) (L [295,301])) (N (L [77,83]) (L []))) (N (N (L [21,303]) (L [243,311])) (N (L [147,243]) (L [])))) (N (N (N (L [3,45]) (L [293,162])) (N (L [105,219]) (L []))) (N (N (L [51,129]) (L [149])) (N (L [189,309]) (L []))))))) (N (N (N (N (N (N (L [18,20,22]) (L [219,285])) (N (L [61,109]) (L [1]))) (N (N (L [9,57]) (L [253,77,292])) (N (L [121,157]) (L [])))) (N (N (N (L [210,212,214]) (L [273])) (N (L [83,179]) (L []))) (N (N (L [35,203]) (L [22,62,300,244])) (N (L [159,249]) (L []))))) (N (N (N (N (L [120,122,124]) (L [259,301])) (N (L [69,291]) (L [239]))) (N (N (L [19,187]) (L [256,162])) (N (L [139,295]) (L [])))) (N (N (N (L [294,296,298]) (L [168,305,311])) (N (L [103,211]) (L []))) (N (N (L [43,265]) (L [23,154])) (N (L [185,215]) (L [])))))) (N (N (N (N (N (L [78,80,82]) (L [241,277])) (N (L [65,239]) (L [235]))) (N (N (L [15,255]) (L [257,215,162])) (N (L [125,287]) (L [])))) (N (N (N (L [246,248,250]) (L [80,253,293])) (N (L [89,293]) (L []))) (N (N (L [41,191]) (L [188,281])) (N (L [177,195]) (L []))))) (N (N (N (N (L [162,164,166]) (L [145])) (N (L [73,115]) (L []))) (N (N (L [25,181]) (L [281,152,311])) (N (L [153,201]) (L [])))) (N (N (N (L [5,191]) (L [255,214,162])) (N (L [107,287]) (L []))) (N (N (L [53,257]) (L [304,0,138,22,300])) (N (L [197,257]) (L [])))))))) (N (N (N (N (N (N (N (L [6,8,10]) (L [209,215])) (N (L [57,273]) (L [300]))) (N (N (L [5,305]) (L [257,75,162])) (N (L [117,255]) (L [])))) (N (N (N (L [198,200,202]) (L [261])) (N (L [79,175]) (L []))) (N (N (L [31,199]) (L [21,142,300])) (N (L [159,207]) (L []))))) (N (N (N (N (L [108,110,112]) (L [255,291])) (N (L [69,231]) (L [226]))) (N (N (L [21,141]) (L [105,162])) (N (L [139,223]) (L [])))) (N (N (N (L [282,284,286]) (L [111,64,242,168])) (N (L [105,207]) (L []))) (N (N (L [43,259]) (L [301,154])) (N (L [185,197]) (L [])))))) (N (N (N (N (N (L [66,68,70]) (L [237,279])) (N (L [61,235]) (L [198]))) (N (N (L [17,215]) (L [211,106,208])) (N (L [121,283]) (L [])))) (N (N (N (L [240,242,244]) (L [85,76,48,128])) (N (L [85,289]) (L []))) (N (N (L [41,113]) (L [301,281])) (N (L [173,245]) (L []))))) (N (N (N (N (L [153,155]) (L [9])) (N (L [75,87]) (L []))) (N (N (L [25,67]) (L [21,138,304])) (N (L [149,269]) (L [])))) (N (N (N (L [1,187]) (L [77,84,130,50])) (N (L [103,283]) (L []))) (N (N (L [49,253]) (L [146])) (N (L [193,253]) (L []))))))) (N (N (N (N (N (N (L [36,38,40]) (L [223,235])) (N (L [65,113]) (L [295]))) (N (N (L [15,81]) (L [219,124,286])) (N (L [125,161]) (L [])))) (N (N (N (L [216,218,220]) (L [219,212,160,287])) (N (L [87,129]) (L []))) (N (N (L [33,279]) (L [47,281])) (N (L [163,169]) (L []))))) (N (N (N (N (L [132,134,136]) (L [271,307])) (N (L [73,79]) (L []))) (N (N (L [23,191]) (L [169])) (N (L [147,153]) (L [])))) (N (N (N (L [301,305]) (L [218,208,106,286,160])) (N (L [107,215]) (L []))) (N (N (L [53,77]) (L [154])) (N (L [185,233]) (L [])))))) (N (N (N (N (N (L [84,86,88]) (L [245,281])) (N (L [63,243]) (L [138]))) (N (N (L [19,109]) (L [253,74,214,292])) (N (L [131,167]) (L [])))) (N (N (N (L [258,260,262]) (L [281,168,305,311])) (N (L [95,311]) (L []))) (N (N (L [41,275]) (L [281])) (N (L [175,211]) (L []))))) (N (N (N (N (L [174,176,178]) (L [247])) (N (L [77,119]) (L []))) (N (N (L [31,91]) (L [279,311])) (N (L [151,277]) (L [])))) (N (N (N (L [3,201]) (L [73,254,214,160,208,292])) (N (L [113,173]) (L []))) (N (N (L [57,99]) (L [239,22,300])) (N (L [201,309]) (L [])))))))))

lemma ok_init0 : (List.range' 0 48).all (fun i => validInit graphE 4 9 (allClauses.get 9 i)) = true := by decide
lemma ok_init1 : (List.range' 48 48).all (fun i => validInit graphE 4 9 (allClauses.get 9 i)) = true := by decide
lemma ok_init2 : (List.range' 96 48).all (fun i => validInit graphE 4 9 (allClauses.get 9 i)) = true := by decide
lemma ok_init3 : (List.range' 144 48).all (fun i => validInit graphE 4 9 (allClauses.get 9 i)) = true := by decide
lemma ok_init4 : (List.range' 192 48).all (fun i => validInit graphE 4 9 (allClauses.get 9 i)) = true := by decide
lemma ok_init5 : (List.range' 240 43).all (fun i => validInit graphE 4 9 (allClauses.get 9 i)) = true := by decide

lemma ok_init_all (i : ℕ) (hi : i < 283) :
    validInit graphE 4 9 (allClauses.get 9 i) = true := by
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

def steps0 : List (ℕ × List ℕ) := [(283, [1,69]), (284, [0,91]), (285, [0,92]), (286, [0,93]), (287, [0,94]), (288, [1,126]), (289, [1,127]), (290, [1,128]), (291, [1,129]), (292, [1,130]), (293, [1,131]), (294, [1,132]), (295, [205,189,185,201,18,21,178,181,197,37,28,259,227,36]), (296, [73,239,4,31,72,164,13]), (297, [286,240,244,31,32,236,243,34]), (298, [284,287,262,205,189,150,11,145,173,77,124,195,232,252,272,29,45,207,230,22,120,166,9,15,119,155,12,151,157,20,193,296,297,295,37,39,259,184,200,18,21,179,198,36,28,226]), (299, [154,166,12,22,118,122,9]), (300, [284,208,123,150,11,145,173,299,15,155,169,12,23,151,162,13]), (301, [284,286,251,150,11,147,265,41,247,32,242,34,238,194,300,153,159,13,20,163,192,31]), (302, [284,286,150,11,147,76,251,265,41,247,32,242,244,34,238,301,14,71,296,4,37,75]), (303, [288,294,290,282,53,213,90,67,175,16,95,256,250,104,268,271,6,100,35,62,2,60,33,85,5,80,83,24,138,212,40,263,42,140,10,133,142,19,43,191,234,30]), (304, [294,285,303,282,53,213,90,67,256,250,143,217,234,270,25,30,50,216,191,223,26,221,35,62,2,60,33,85,5,80,83,19,24,133,138,10]), (305, [285,215,224,25,50,218,269,43]), (306, [293,291,303,304,305,278,47,115,90,67,280,49,110,250,223,269,26,43,114,235,8,30,57,190,2,59,33,86,108,5,7,79,107,19]), (307, [134,190,10,30,142,235,43]), (308, [57,63,8,35,114,220,26]), (309, [288,293,291,289,278,47,115,90,67,280,49,110,175,16,95,256,250,303,304,305,306,50,103,267,6,98,17,176,42,141,307,308,2,59,33,86,108,5,7,79,107,19]), (310, [178,226,18,28,188,198,51,203,260,21,39,202]), (311, [310,36,179,227,18,28,184,187,197,39,51,202,204,21]), (312, [311,185,261,18,51,187]), (313, [284,287,150,173,276,11,145,302,46,77,124,195,232,252,272,45,230,298,29,207,22,120,166,9,15,119,155,12,151,157,20,193,297,296,37,183,259,312]), (314, [252,77,297,296,37])]
def steps1 : List (ℕ × List ℕ) := [(315, [119,156,9,15,120,167,22]), (316, [209,152,155,15,170,23,160,314,13,165]), (317, [313,124,195,232,275,29,52,207,171,315,316,12,151,157,314,20,193]), (318, [287,157,151,78,196,273,20,45,192,229,28,226,36,258,37,73,239,4,31,71,165,13]), (319, [284,286,151,154,318,46,76,208,251,265,274,52,149,172,11,15,148,170,41,23,246,161,32,13,243,72,165,34,4,237,74,31,37,239]), (320, [286,284,251,265,274,34,52,243,149,32,11,246,148,41]), (321, [284,146,168,11,15,149,171,52]), (322, [165,72,76,320,4,237,74,31,37,239]), (323, [313,155,321,118,125,233,9,29,120,206,22]), (324, [317,313,152,158,323,46,194,320,322,20,237,13,193,31,163]), (325, [156,119,123,274,9,52,121,172,321,15,22,166]), (326, [287,313,312,183,317,319,324,12,153,156,325,46,78,210,233,273,29,45,206,229,28,226,36,258,37,73,4,71,13,160,23,169,321,15,22,166]), (327, [201,261,21,51,203]), (328, [200,260,21,51,204]), (329, [286,241,245,31,32,236,242,34]), (330, [182,258,18,36,178]), (331, [181,257,18,36,179]), (332, [153,156,13,160,23,169,321,15,22,166]), (333, [313,196,210,233,253,323,29,206,329,164,192,20,332,157,12]), (334, [287,286,313,326,199,230,45,272,327,328,39,186,330,331,37,245,32,333,242,46,320]), (335, [208,274,322,325,52,12,172,151,154,13,15,161,170,23]), (336, [184,187,51,204,261,21,39,202]), (337, [287,313,334,180,228,259,317,324,335,46,78,196,210,233,273,29,45,206,229,28,197,336,18,182,37,73,239,4,71,332,12,151,157,13,20,165,192,31]), (338, [313,317,324,37,335,73,239,46,78,196,210,233,4,29,71,206,332,12,151,157,13,20,165,192,31]), (339, [286,287,337,262,205,313,179,182,185,39,200,21,198,338,245,259,333,32,36,242,226,320,28,46,230,272,45]), (340, [286,287,337,262,189,339,18,184,39,313,38,245,295,32,230,242,45,320,272,46]), (341, [313,340,317,324,46,335]), (342, [287,337,189,205,262,339,18,181,184,39,201,21,197,341,273,333,45,37,229,330,28,228]), (343, [342,231]), (344, [343,291,309,256,113,221,8,35,58,116,62,47,2,277,66,54]), (345, [288,285,292,175,16,95,256,217,270,25,216,219,48,117,344,26,220,223,35,50,100,104,6]), (346, [293,280,49,110,250,79,85,19,33,107,108,7])]
def steps2 : List (ℕ × List ℕ) := [(347, [294,83,89,24,54,214,281,53]), (348, [343,290,345,309,141,264,307,40,211,346,347,5,81,84,19,24,133,137,10]), (349, [288,175,16,95,256,104,225,6,26,100,220,35]), (350, [343,307,10,19,133]), (351, [288,289,348,175,16,95,103,267,6,42,98,176,17]), (352, [343,348,345,309,266,269,42,43,140,144,350,307,10,81,346,136,5,347]), (353, [292,285,349,215,344,25,117,219,48]), (354, [351,352,50,353]), (355, [294,83,89,24,54,213,282,53]), (356, [343,283,293,354,135,138,355,5,79,85,19,106,190,30,70,3,68,7,109,111,33,49,249,279,56]), (357, [343,283,293,354,356,10,133,142,43,234,30,70,191,3,19,68,80,106,7,5,109,111,85,33,49,249,279,56]), (358, [291,354,293,283,343,116,47,277,58,81,87,90,54,66,2,59,33,108,249,56,279,49,111,7,68,105,3,19,70,190,30]), (359, [291,290,271,268,116,47,277,358,357,137,140,42,263,40,212,355,24,5,82]), (360, [290,271,268,357,137,140,42,263,40,212,355,24,5,82]), (361, [354,57,113,2,26,61,64,220,33,35,248,255,56]), (362, [292,285,112,117,26,48,215,219,25]), (363, [354,293,283,343,359,225,362,8,65,88,361,86,108,249,5,56,81,279,49,111,7,68,105,3,19,70,190,30]), (364, [283,343,68,105,3,19,70,190,30]), (365, [363,360,87,359,225,362,8,361,33,59]), (366, [293,354,360,81,364,365,108,249,7,56,111,279,49]), (367, [363,366]), (368, [354,293,290,86,108,249,56,279,49,111,7,364,81,5,82,135,139,263,10,40,137,212,24]), (369, [354,293,343,367,108,249,56,279,49,111,7,364,191,30,234,305,254,100,103,35,50,222,223,26]), (370, [354,288,289,367,249,56,174,16,96,368,369,6,97,102,17,50,177,267,42]), (371, [370,291,362,65,277,361,47,8,116]), (372, [290,263,40,212,355,139,5,356,82,10,24,137]), (373, [370,362,87,358,33,8,59,361]), (374, [367,289,288,354,220,223,50,103,267,42,177,17,97,6,96,101,16,35,174,255,56]), (375, [367,371,373,372,374,26,305,44,143,357]), (376, [375,27]), (377, [375,216]), (378, [375,222])]
def steps3 : List (ℕ × List ℕ) := [(379, [377,285,25]), (380, [379,217]), (381, [370,54,347,66,5,2,85,61,33]), (382, [378,376,291,381,67,278,2,47,308,115]), (383, [289,290,378,354,288,177,264,17,40,97,211,382,62,35,100,255,6,56,96,174,16]), (384, [367,378,354,288,356,383,42,140,267,10,50,136,102,382,62,35,100,255,6,56,96,174,16]), (385, [380,367,141,144,42,43,267,269,50]), (386, [290,380,384,81,84,385,350,137,140,24,42,211,264,40]), (387, [289,367,370,354,378,386,176,266,372,17,50,87,98,103,33,6,248,99,56,35,255]), (388, [387,55]), (389, [387,65]), (390, [387,88]), (391, [387,281]), (392, [391,294,53]), (393, [392,214]), (394, [389,354,370,63,255,2,56,61,248,33]), (395, [394,378,35]), (396, [395,99]), (397, [289,367,396,176,266,17,50,98,103,6]), (398, [397,385]), (399, [393,388,390,398,380,24,347,137,5,350,81]), (400, [399,136]), (401, [399,211]), (402, [400,398,10]), (403, [401,290,40]), (404, [402,140]), (405, [403,264]), (406, [405,404,397,42])]

lemma ok_steps0 : steps0.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids0 : steps0.map Prod.fst = List.range' 283 32 := by decide
lemma ok_steps1 : steps1.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids1 : steps1.map Prod.fst = List.range' 315 32 := by decide
lemma ok_steps2 : steps2.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids2 : steps2.map Prod.fst = List.range' 347 32 := by decide
lemma ok_steps3 : steps3.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids3 : steps3.map Prod.fst = List.range' 379 28 := by decide

def allSteps : List (ℕ × List ℕ) := steps0 ++ steps1 ++ steps2 ++ steps3

lemma ok_allSteps : allSteps.all (fun p => stepOk allClauses p.1 p.2) = true := by
  simp only [allSteps, List.all_append, Bool.and_eq_true, ok_steps0, ok_steps1, ok_steps2, ok_steps3, and_self]

lemma ok_ids : allSteps.map Prod.fst = List.range' 283 124 := by
  unfold allSteps
  have h_id1 : (steps0 ++ steps1).map Prod.fst = List.range' 283 64 := ok_ids_append ok_ids0 ok_ids1
  have h_id2 : ((steps0 ++ steps1) ++ steps2).map Prod.fst = List.range' 283 96 := ok_ids_append h_id1 ok_ids2
  have h_id3 : (((steps0 ++ steps1) ++ steps2) ++ steps3).map Prod.fst = List.range' 283 124 := ok_ids_append h_id2 ok_ids3
  exact h_id3

lemma final_empty : allClauses.get 9 406 = [] := by
  decide

lemma prove_all (a : ℕ → Bool)
    (hinit : ∀ i, i < 283 → evalCl a (allClauses.get 9 i) = true) :
    ∀ k, k ≤ 124 → ∀ i, i < 283 + k → evalCl a (allClauses.get 9 i) = true := by
  intro k
  induction k with
  | zero => intro _ i hi; exact hinit i hi
  | succ k ih =>
    intro hle i hi
    by_cases hlt : i < 283 + k
    · exact ih (by omega) i hlt
    · have heq : i = 283 + k := by omega
      subst heq
      have hlen : allSteps.length = 124 := by
        have := congrArg List.length ok_ids
        simp at this; exact this
      have hk : k < allSteps.length := by omega
      have hmem : allSteps[k] ∈ allSteps := List.getElem_mem hk
      have hfst : (allSteps[k]).1 = 283 + k := by
        have := congrArg (fun l => l[k]?) ok_ids
        simp [hk, List.getElem?_range' (by omega : k < 124)] at this
        exact this
      have hst : stepOk allClauses (allSteps[k]).1 (allSteps[k]).2 = true :=
        (List.all_eq_true.mp ok_allSteps) _ hmem
      rw [hfst] at hst
      exact stepOk_sound allClauses a (283 + k) (allSteps[k]).2 (ih (by omega)) hst

end PEqualNP.Outside.L_lib_27615_aux

open PEqualNP.Outside.L_lib_27615_aux

theorem PEqualNP.Outside.L_lib_27615 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 7), (0, 31), (0, 33), (0, 50), (1, 6), (1, 9), (1, 28), (2, 13), (2, 35), (2, 42), (3, 18), (3, 23), (3, 31), (3, 50), (4, 9), (4, 11), (4, 24), (4, 30), (4, 41), (5, 15), (5, 16), (5, 33), (5, 46), (6, 18), (6, 31), (6, 45), (7, 25), (7, 43), (7, 44), (8, 12), (8, 21), (8, 42), (9, 15), (9, 16), (9, 37), (9, 43), (9, 44), (9, 45), (9, 49), (10, 18), (10, 23), (10, 39), (10, 40), (11, 21), (11, 38), (11, 48), (12, 13), (12, 14), (12, 19), (13, 22), (13, 29), (14, 21), (14, 22), (14, 48), (15, 51), (16, 39), (17, 34), (17, 35), (17, 36), (17, 47), (18, 28), (19, 29), (19, 42), (20, 26), (20, 36), (20, 47), (21, 27), (22, 42), (23, 37), (23, 49), (24, 25), (24, 40), (24, 44), (25, 33), (25, 46), (26, 34), (26, 41), (27, 28), (27, 42), (28, 40), (29, 32), (29, 35), (30, 32), (30, 35), (30, 38), (31, 51), (32, 42), (33, 51), (34, 35), (36, 47), (37, 39), (38, 42), (39, 46), (40, 46), (41, 42), (42, 48), (43, 50), (45, 51), (49, 50)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col, h0⟩
  have h0_e : col 4 ≠ col 9 := h0 (4, 9) (by decide)
  let c : ℕ → Fin 3 := fun v => perm3 (col 4) (col 9) (col v)
  have hE : ∀ e ∈ graphE, c e.1 ≠ c e.2 :=
    fun e he => perm3_ne (col 4) (col 9) (col e.1) (col e.2) h0_e (h0 e he)
  have hu0 : c 4 = 0 := perm3_a (col 4) (col 9)
  have hv0 : c 9 = 1 := perm3_b (col 4) (col 9) h0_e
  have hinit : ∀ i, i < 283 → evalCl (ofCol c) (allClauses.get 9 i) = true :=
    fun i hi => validInit_sound graphE 4 9 c hu0 hv0 hE _ (ok_init_all i hi)
  have hall := prove_all (ofCol c) hinit 124 (le_refl _) 406 (by omega)
  rw [final_empty] at hall
  exact Bool.noConfusion hall
