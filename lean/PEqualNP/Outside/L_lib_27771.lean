import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27771_aux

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

def graphE : List (ℕ × ℕ) := [(0, 6), (0, 15), (0, 16), (0, 34), (1, 10), (1, 12), (1, 21), (1, 23), (1, 27), (2, 13), (2, 14), (2, 33), (2, 35), (3, 6), (3, 18), (3, 22), (4, 17), (4, 25), (4, 28), (4, 33), (4, 35), (5, 6), (5, 17), (5, 28), (5, 33), (6, 7), (6, 8), (6, 12), (6, 19), (6, 24), (6, 27), (6, 30), (6, 36), (7, 9), (7, 34), (8, 18), (8, 20), (9, 11), (9, 26), (9, 31), (9, 36), (10, 11), (10, 14), (11, 16), (11, 21), (11, 32), (12, 14), (12, 20), (13, 15), (13, 23), (13, 34), (14, 19), (14, 23), (14, 27), (15, 30), (15, 35), (16, 24), (16, 29), (16, 36), (17, 24), (17, 29), (18, 25), (18, 32), (19, 33), (20, 21), (20, 32), (21, 31), (22, 25), (22, 26), (22, 30), (22, 35), (23, 31), (25, 29), (26, 34), (28, 31), (29, 32), (31, 34)]

def allClauses : CTree := N (N (N (N (N (N (N (N (N (L [0]) (L [87,68,197,192,124])) (N (L [73,85]) (L []))) (N (N (L [15,201]) (L [132])) (N (L [189,207]) (L [])))) (N (N (N (L [174,176,178]) (L [99,174,138,125])) (N (L [111,195]) (L []))) (N (N (L [39,117]) (L [])) (N (L [85,198,16]) (L []))))) (N (N (N (N (L [87,89]) (L [190,123])) (N (L [85,163]) (L []))) (N (N (L [25,199]) (L [])) (N (L [203,152,126,86,138,28,176]) (L [])))) (N (N (N (L [7,73]) (L [11])) (N (L [133,181]) (L []))) (N (N (L [55,217]) (L [])) (N (L [71,10,126,62]) (L [])))))) (N (N (N (N (N (L [48,50,52]) (L [81,197])) (N (L [83,143]) (L []))) (N (N (L [19,133]) (L [])) (N (L [51]) (L [])))) (N (N (N (L [204,206,208]) (L [125])) (N (L [123,195]) (L []))) (N (N (L [53,113]) (L [])) (N (L [13,80,214]) (L []))))) (N (N (N (N (L [126,128,130]) (L [125,138,188,88])) (N (L [103,145]) (L []))) (N (N (L [35,107]) (L [])) (N (L [125,192,112]) (L [])))) (N (N (N (L [11,167]) (L [111])) (N (L [153,177]) (L []))) (N (N (L [69,99]) (L [])) (N (L [85,221]) (L []))))))) (N (N (N (N (N (N (L [18,20,22]) (L [68,192,123])) (N (L [81,93]) (L []))) (N (N (L [17,215]) (L [])) (N (L [205]) (L [])))) (N (N (N (L [186,188,190]) (L [199,176,215])) (N (L [121,127]) (L []))) (N (N (L [39,219]) (L [])) (N (L [191,78,198,16,214]) (L []))))) (N (N (N (N (L [108,110,112]) (L [123])) (N (L [101,149]) (L []))) (N (N (L [27,213]) (L [])) (N (L [122,86,35,152,215,176]) (L [])))) (N (N (N (L [11,131]) (L [80,84])) (N (L [139,187]) (L []))) (N (N (L [65,71]) (L [])) (N (L [155,121,221]) (L [])))))) (N (N (N (N (N (L [72,74,76]) (L [85,10,123])) (N (L [89,119]) (L []))) (N (N (L [25,151]) (L [])) (N (L [165]) (L [])))) (N (N (N (L [1,97]) (L [193])) (N (L [131,191]) (L []))) (N (N (L [59,71]) (L [])) (N (L [121,106,132,24,176]) (L []))))) (N (N (N (N (L [150,152,154]) (L [17])) (N (L [109,151]) (L []))) (N (N (L [35,203]) (L [])) (N (L [138,88,126,198,152,215,176]) (L [])))) (N (N (N (L [13,85]) (L [19])) (N (L [173,191]) (L []))) (N (N (L [71,131]) (L [])) (N (L [55]) (L [])))))))) (N (N (N (N (N (N (N (L [6,8,10]) (L [199,197])) (N (L [73,121]) (L []))) (N (N (L [13,211]) (L [214])) (N (L [91]) (L [])))) (N (N (N (L [177,179]) (L [138,125])) (N (L [115,199]) (L []))) (N (N (L [39,165]) (L [])) (N (L [215,221]) (L []))))) (N (N (N (N (L [96,98,100]) (L [214,16,123])) (N (L [93,213]) (L []))) (N (N (L [29,203]) (L [])) (N (L [187,35,152,215,176]) (L [])))) (N (N (N (L [7,127]) (L [151])) (N (L [135,213]) (L []))) (N (N (L [61,67]) (L [])) (N (L [16,221]) (L [])))))) (N (N (N (N (N (L [60,62,64]) (L [11,138,190,128])) (N (L [83,209]) (L []))) (N (N (L [27,105]) (L [])) (N (L [117]) (L [])))) (N (N (N (L [216,218,220]) (L [49])) (N (L [127,187]) (L []))) (N (N (L [53,125]) (L [])) (N (L [27,121,106,176]) (L []))))) (N (N (N (N (L [138,140,142]) (L [177,17])) (N (L [105,177]) (L []))) (N (N (L [35,173]) (L [])) (N (L [15,138,126,198,152,28,176]) (L [])))) (N (N (N (L [15,81]) (L [177])) (N (L [161,209]) (L []))) (N (N (L [67,127]) (L [])) (N (L [221]) (L []))))))) (N (N (N (N (N (N (L [30,32,34]) (L [89,138,10,62])) (N (L [79,139]) (L []))) (N (N (L [19,109]) (L [])) (N (L [33]) (L [])))) (N (N (N (L [192,194,196]) (L [153,125])) (N (L [125,131]) (L []))) (N (N (L [47,209]) (L [])) (N (L [209,89,16,221]) (L []))))) (N (N (N (N (L [120,122,124]) (L [139,188,82])) (N (L [101,179]) (L []))) (N (N (L [33,39]) (L [])) (N (L [86,84,130,35,152,215,99]) (L [])))) (N (N (N (L [9,141]) (L [155])) (N (L [143,191]) (L []))) (N (N (L [63,87]) (L [])) (N (L [197,221]) (L [])))))) (N (N (N (N (N (L [81,83]) (L [80,190,123])) (N (L [87,141]) (L []))) (N (N (L [29,155]) (L [])) (N (L [219]) (L [])))) (N (N (N (L [7,61]) (L [76])) (N (L [137,155]) (L []))) (N (N (L [57,189]) (L [])) (N (L [15,16,221]) (L []))))) (N (N (N (N (L [162,164,166]) (L [69,11,138])) (N (L [113,155]) (L []))) (N (N (L [39,51]) (L [])) (N (L [139,124,192,188,68]) (L [])))) (N (N (N (L [17,89]) (L [137])) (N (L [177,195]) (L []))) (N (N (L [69,195]) (L [])) (N (L [17,197]) (L []))))))))) (N (N (N (N (N (N (N (N (L [38]) (L [103,178])) (N (L [77,89]) (L []))) (N (N (L [17,203]) (L [198])) (N (L [191,209]) (L [])))) (N (N (N (L [175,177]) (L [174,138,125])) (N (L [113,197]) (L []))) (N (N (L [39,147]) (L [])) (N (L [87,138,80,16]) (L []))))) (N (N (N (N (L [90,92,94]) (L [85,123])) (N (L [95,185]) (L []))) (N (N (L [27,201]) (L [])) (N (L [209,215,221]) (L [])))) (N (N (N (L [11,77]) (L [89])) (N (L [133,211]) (L []))) (N (N (L [59,221]) (L [])) (N (L [125,10,126]) (L [])))))) (N (N (N (N (N (L [54,56,58]) (L [192,123])) (N (L [81,207]) (L []))) (N (N (L [23,137]) (L [])) (N (L [75]) (L [])))) (N (N (N (L [210,212,214]) (L [120])) (N (L [125,197]) (L []))) (N (N (L [49,121]) (L [])) (N (L [89,16,221]) (L []))))) (N (N (N (N (L [132,134,136]) (L [121,17])) (N (L [103,175]) (L []))) (N (N (L [31,169]) (L [])) (N (L [35,152,188,215,99]) (L [])))) (N (N (N (L [13,79]) (L [135])) (N (L [155,179]) (L []))) (N (N (L [71,101]) (L [])) (N (L [126,221]) (L []))))))) (N (N (N (N (N (N (L [24,26,28]) (L [139,80,190])) (N (L [83,95]) (L []))) (N (N (L [21,39]) (L [])) (N (L [21]) (L [])))) (N (N (N (L [189,191]) (L [155,176,125])) (N (L [123,129]) (L []))) (N (N (L [43,55]) (L [])) (N (L [189,58]) (L []))))) (N (N (N (N (L [114,116,118]) (L [143,125,188])) (N (L [99,177]) (L []))) (N (N (L [29,215]) (L [])) (N (L [141,130,35,152,215,99]) (L [])))) (N (N (N (L [7,139]) (L [84,136])) (N (L [141,189]) (L []))) (N (N (L [61,85]) (L [])) (N (L [121,221]) (L [])))))) (N (N (N (N (N (L [78,80,82]) (L [178,17,174])) (N (L [85,139]) (L []))) (N (N (L [27,153]) (L [])) (N (L [183]) (L [])))) (N (N (N (L [1,205]) (L [52])) (N (L [135,153]) (L []))) (N (N (L [57,159]) (L [])) (N (L [71,128,10,60]) (L []))))) (N (N (N (N (L [156,158,160]) (L [189,125])) (N (L [111,153]) (L []))) (N (N (L [39,45]) (L [])) (N (L [152,188,215,99]) (L [])))) (N (N (N (L [15,87]) (L [22])) (N (L [175,193]) (L []))) (N (N (L [67,193]) (L [])) (N (L [176,17,197]) (L [])))))))) (N (N (N (N (N (N (N (L [12,14,16]) (L [191,192,123])) (N (L [77,125]) (L []))) (N (N (L [15,213]) (L [])) (N (L [97]) (L [])))) (N (N (N (L [180,182,184]) (L [214,125])) (N (L [119,203]) (L []))) (N (N (L [39,183]) (L [])) (N (L [131,89,68]) (L []))))) (N (N (N (N (L [102,104,106]) (L [215,123])) (N (L [95,215]) (L []))) (N (N (L [25,211]) (L [])) (N (L [13,122,86,202,152,28,176]) (L [])))) (N (N (N (L [9,129]) (L [177,178])) (N (L [137,215]) (L []))) (N (N (L [63,69]) (L [])) (N (L [133,214]) (L [])))))) (N (N (N (N (N (L [66,68,70]) (L [141,10,123])) (N (L [85,115]) (L []))) (N (N (L [29,107]) (L [])) (N (L [147]) (L [])))) (N (N (N (L [1,91]) (L [73])) (N (L [129,189]) (L []))) (N (N (L [57,69]) (L [])) (N (L [151,121,176]) (L []))))) (N (N (N (N (L [144,146,148]) (L [188,17])) (N (L [107,179]) (L []))) (N (N (L [31,199]) (L [])) (N (L [123,192,198,152,188,80,28,16,99]) (L [])))) (N (N (N (L [17,83]) (L [108])) (N (L [169,187]) (L []))) (N (N (L [69,129]) (L [])) (N (L [216]) (L []))))))) (N (N (N (N (N (N (L [42,44,46]) (L [80,10,62,190,84,16])) (N (L [81,141]) (L []))) (N (N (L [23,113]) (L [])) (N (L [45]) (L [])))) (N (N (N (L [198,200,202]) (L [176,125])) (N (L [121,193]) (L []))) (N (N (L [49,109]) (L [])) (N (L [28,24,187,89,176]) (L []))))) (N (N (N (N (L [123,125]) (L [121,176,17])) (N (L [101,221]) (L []))) (N (N (L [31,103]) (L [])) (N (L [121,6,130]) (L [])))) (N (N (N (L [11,143]) (L [152])) (N (L [151,175]) (L []))) (N (N (L [65,89]) (L [])) (N (L [139,221]) (L [])))))) (N (N (N (N (N (L [84,86,88]) (L [178,81,174])) (N (L [89,143]) (L []))) (N (N (L [27,171]) (L [])) (N (L [151,102,28,176]) (L [])))) (N (N (N (L [9,63]) (L [113])) (N (L [133,157]) (L []))) (N (N (L [59,191]) (L [])) (N (L [197,137,176]) (L []))))) (N (N (N (N (L [168,170,172]) (L [15,154,106,176,198,108])) (N (L [109,193]) (L []))) (N (N (L [39,75]) (L [])) (N (L [127,124,192,68]) (L [])))) (N (N (N (L [13,199]) (L [84])) (N (L [179,197]) (L []))) (N (N (L [71,197]) (L [])) (N (L [214,210,197]) (L [])))))))))

lemma ok_init0 : (List.range' 0 48).all (fun i => validInit graphE 0 6 (allClauses.get 9 i)) = true := by decide
lemma ok_init1 : (List.range' 48 48).all (fun i => validInit graphE 0 6 (allClauses.get 9 i)) = true := by decide
lemma ok_init2 : (List.range' 96 48).all (fun i => validInit graphE 0 6 (allClauses.get 9 i)) = true := by decide
lemma ok_init3 : (List.range' 144 48).all (fun i => validInit graphE 0 6 (allClauses.get 9 i)) = true := by decide
lemma ok_init4 : (List.range' 192 2).all (fun i => validInit graphE 0 6 (allClauses.get 9 i)) = true := by decide

lemma ok_init_all (i : ℕ) (hi : i < 194) :
    validInit graphE 0 6 (allClauses.get 9 i) = true := by
  by_cases h0 : i < 48
  · exact (List.all_eq_true.mp ok_init0) i (List.mem_range'.mpr ⟨i - 0, by omega, by omega⟩)
  by_cases h1 : i < 96
  · exact (List.all_eq_true.mp ok_init1) i (List.mem_range'.mpr ⟨i - 48, by omega, by omega⟩)
  by_cases h2 : i < 144
  · exact (List.all_eq_true.mp ok_init2) i (List.mem_range'.mpr ⟨i - 96, by omega, by omega⟩)
  by_cases h3 : i < 192
  · exact (List.all_eq_true.mp ok_init3) i (List.mem_range'.mpr ⟨i - 144, by omega, by omega⟩)
  exact (List.all_eq_true.mp ok_init4) i (List.mem_range'.mpr ⟨i - 192, by omega, by omega⟩)

lemma ok_ids_append {L1 L2 : List (ℕ × List ℕ)} {s a b : ℕ}
    (h1 : L1.map Prod.fst = List.range' s a)
    (h2 : L2.map Prod.fst = List.range' (s + a) b) :
    (L1 ++ L2).map Prod.fst = List.range' s (a + b) := by
  rw [List.map_append, h1, h2, ← List.range'_append, Nat.one_mul]

def steps0 : List (ℕ × List ℕ) := [(194, [0,43]), (195, [0,44]), (196, [0,45]), (197, [1,69]), (198, [1,86]), (199, [1,93]), (200, [1,94]), (201, [1,95]), (202, [1,96]), (203, [1,97]), (204, [1,98]), (205, [1,99]), (206, [1,100]), (207, [76,183,5,32,74,155,19]), (208, [198,202,201,200,92,163,6,21,87,139,15,129,143,12,26,48,130,54,2,52,24,165,22,106,169,8,103,207,28,158,185,20,32,160,189,38]), (209, [195,194,199,198,147,17,132,179,85,68,151,18,149,113,102,138,186,193,7,13,101,57,134,9,3,109,110,61,64,29,36,175,170,187,25,173,208,39,80,91,5,6,79,90,31]), (210, [194,201,200,92,90,147,17,132,85,68,170,180,187,31,79,5,76,80,28,39,158,185,64,32,3,189,57,60,13,136,26,54,142,15,129,12,48,130,2,52,24,165,22,106,169,8,38,103,160,20]), (211, [201,200,60,63,15,39,129,81,12,5,130,76,22,28,106,169,158,185,8,32,103,189,20,38,160]), (212, [202,201,200,92,88,85,68,211,3,64,39,80,162,5,21,74,140,19,15,153,128,32,12,185,191,131,28,22,156,105,167,8,38,104,160,20]), (213, [201,202,92,85,149,120,54,142,212,165,168,24,50,122,2,11,49,127,12,38,128,189,15,32,140,185,21,28,162,76,39,5,81]), (214, [202,92,85,149,120,212,15,165,168,140,24,21,122,162,11,39,127,81,38,5,189,76,32,28,185]), (215, [201,130,164,12,24,49,51,2]), (216, [200,106,169,8,38,103,160,20]), (217, [85,68,149,120,92,210,36,172,182,213,26,53,141,214,61,3,63,39,81,5,76,28,158,185,32,189,215,216,22,165,168,24,38,122,127,11]), (218, [61,64,208,39]), (219, [201,149,120,165,168,38,127,11,122,24,52,172,36,180,218,3,57,60,13,136,26,54,142,2,15,48,129,12]), (220, [194,147,17,132,85,68,218,3,57,60,13,15,136,142,26]), (221, [194,198,201,147,17,132,85,68,149,217,6,87,91,207,28,158,185,32,189,216,219,22,130,164,12,129,220,53,180,215,36,172]), (222, [53,180,36,172,215,22,165,168,24,38,122,127,11]), (223, [122,164,11,22,127,168,38]), (224, [202,60,139,3,21,64,163,39]), (225, [61,142,3,26,57,136,13])]
def steps1 : List (ℕ × List ℕ) := [(226, [195,194,196,197,201,151,18,120,68,85,147,179,17,132,209,40,192,221,77,157,173,5,25,80,72,4,71,20,159,216,222,223,224,225,15,129,143,12,26,48,130,54,22,2,165,52,24]), (227, [201,129,12,48,119,52,124,2,11,47,114,10]), (228, [196,194,198,188,193,40,137,13,133,17,146,41,66,83,3,64,39,82,92,5,6,79,89,31]), (229, [196,199,110,192,9,40,101,102,7]), (230, [195,202,140,21,162,143,16,113,229,226,151,18,149,138,193,36,170,180,26,135,13,57,3,64,67,39,41,82,208,83,5,77]), (231, [202,180,170,140,21,162,16,5,77,81,208,39]), (232, [194,57,66,13,41,133,146,17]), (233, [195,202,196,198,113,229,226,151,18,149,140,21,162,230,40,137,232,3,64,67,39,41,82,92,83,5,6,231,79,89,36,31,188]), (234, [200,105,8,104,167,74,77,19,153,32,185,191,28,38,156,160,20]), (235, [200,105,8,104,167,156,183,20,32,160,191,38]), (236, [200,197,105,8,104,234,5,78,235,28,157,173,20,25,70,73,4]), (237, [116,124,10,24,47,50,2]), (238, [195,201,198,197,233,113,229,226,151,18,149,120,61,67,15,41,117,128,224,83,177,12,91,49,131,6,88,90,236,22,165,168,237,11,122,125,24,38,172,161,191,36,32,187,183,31,79,5,78,28,157,173,20,25,70,73,4]), (239, [197,73,4,70,174,161,191,20,32,157,183,28]), (240, [116,124,10,24,46,51,2]), (241, [201,131,166,12,24,48,51,2]), (242, [195,194,205,197,200,113,229,226,151,18,149,120,233,238,3,57,60,63,66,232,228,15,41,132,135,36,118,178,17,170,180,145,26,35,55,176,25,73,4,70,239,240,11,125,38,160,168,20,104,8,241,105,22]), (243, [205,194,176,177,35,41,145,146,17]), (244, [195,198,226,243,242,65,151,18,149,78,174,25,178,41,83,5,236,81,88,39,6,91]), (245, [195,200,197,226,243,151,18,149,105,235,8,104,244,28,157,173,20,25,70,73,4]), (246, [195,198,226,243,242,65,151,18,149,191,239,32,25,153,183,173,178,28,41,78,83,5,74,81,19,39,88,91,6]), (247, [196,242,59,113,229,134,180,13,36,137,193,40]), (248, [195,201,246,245,151,18,120,117,128,12,49,131,22,165,168,237,38,11,125]), (249, [195,247,242,62,248,15,142,26,55,118,246,245,151,18,120,241,240,22,11,168,125,38]), (250, [113,229,242,62,247,248,15,142,26,249,182,170,36]), (251, [250,206,42]), (252, [251,112]), (253, [198,68,243,65,191,239,32,25,153,183,173,178,28,41,78,83,5,74,81,19,39,88,91,6]), (254, [195,203,198,65,68,243,253,149,154,184,18,148,27,152,19,75,88,6,91,39,81,5,76,83,28,41,174,178,25]), (255, [195,203,243,41,84,178,25,174,239,149,154,184,18,28,148,76,27,5,152,75,19]), (256, [194,196,254,61,3,57,66,255,147,17,132,13,225,138,222,40,192]), (257, [203,195,152,153,27,32,148,149,18])]
def steps2 : List (ℕ × List ℕ) := [(258, [198,191,257,80,91,6,88,19,74,154,5,239,32,78,85,183,243,28,25,173]), (259, [252,165,23,111,172,9,24,107,223]), (260, [168,38,254,258,224,165,23,223,256,24,15,227]), (261, [196,134,180,13,36,138,192,40]), (262, [119,143,10,26,46,54,2]), (263, [261,225,262,15]), (264, [194,254,58,132,3,17,66,147,255]), (265, [168,165,38,254,258,224,259,260,115,264,261,263,52,55,24,26,170,181,36]), (266, [52,55,24,26,170,181,36]), (267, [201,195,202,198,265,189,125,165,54,142,2,46,48,237,12,11,129,120,15,18,139,150,21,257,32,163,154,184,19,75,88,6,91,224,39,68,81,243,5,76,83,28,41,174,178,25]), (268, [202,195,198,265,189,125,165,117,139,237,21,11,163,120,18,150,257,32,154,184,19,75,88,6,91,224,39,68,81,243,5,76,83,28,41,174,178,25]), (269, [198,68,243,65,257,32,154,184,19,75,88,6,91,39,81,5,76,83,28,41,174,178,25]), (270, [195,265,189,125,165,261,266,267,26,143,268,15,118,225,269,150,18,120,11,108,240,229,170,36]), (271, [194,132,17,147,243,58,257,32,269,154,184,3,19,66,75,41,84,178,5,25,76,174,28]), (272, [195,265,189,125,165,270,271,150,18,120,11,108,124,229,24,36,170]), (273, [204,144,268,30,56]), (274, [196,252,195,202,198,273,265,189,125,272,111,9,107,11,121,18,149,32,155,193,40,137,232,3,61,64,67,41,83,15,140,21,162,39,82,92,5,6,74,87,19]), (275, [252,195,197,265,125,272,111,9,107,11,121,18,37,159,179,221,157,173,20,25,71,72,4]), (276, [196,272,182,193,40,137,273,275,274,59,62,13,15,134,142,26]), (277, [55,182,241,36,170]), (278, [196,134,180,13,36,137,193,40]), (279, [200,197,198,68,243,254,65,105,167,235,8,38,104,160,20,70,4,73,25,173,178,28,41,78,83,236,5,88,81,6,39,91]), (280, [201,131,277,12,26,128,142,15]), (281, [254,167,279,38,190]), (282, [33,34,269]), (283, [276,281,22,62,59,278,280]), (284, [276,195,254,281,22,166,282,283,171,229,24,108,122,11,120,126,18,38,150,189,32]), (285, [201,195,284,131,12,128,169,166,37,171,229,24,108,122,11,115,120,126,18,38,150,189,271,261,263,266]), (286, [252,107,123,9,266,111]), (287, [198,197,64,67,39,82,92,6,87,19,207,74,28,5,157,173,83,20,41,71,179,4,25,72]), (288, [200,202,284,197,285,280,140,21,162,277,26,135,106,8,103,149,32,155,185,287,3,232,179,221,157,173,20,25,71,72,4]), (289, [201,195,131,12,48,285,277,26,54,2,286,169,288,18,121,150,11,32,125,190,38])]
def steps3 : List (ℕ × List ℕ) := [(290, [200,202,197,284,285,277,106,8,103,280,26,140,135,21,162,289,33,183,189,216,71,158,4,28,72,77,173,25,179,232,3,67,287,41,75,83,5]), (291, [201,284,202,285,290,278,14,180,36,134,131,12,128,232,228,3,162,61,21,15,140]), (292, [284,198,276,85,63,80,91,3,5,6,61,77,212]), (293, [158,185,216,32,189]), (294, [200,197,291,179,106,8,103,157,173,20,25,71,72,4]), (295, [195,291,285,294,221,18,150,293,28,183,32]), (296, [252,195,169,285,290,180,36,111,9,107,291,294,221,18,121,295,11,190,125,38]), (297, [296,276,22]), (298, [297,105]), (299, [297,130]), (300, [297,167]), (301, [298,200,8]), (302, [299,201,12]), (303, [301,104]), (304, [302,49]), (305, [302,129]), (306, [297,300,198,305,284,304,76,183,235,34,154,190,257,271,19,38,75,88,258,5,6,224,79,89,15,31,118,188,263]), (307, [305,296,300,284,304,252,33,190,271,38,258,224,15,118,256,263,107,111,9]), (308, [305,284,304,297,15,118,225,263,53,172,215]), (309, [305,284,194,15,61,3,66,308,132,17,147,243,41,25,178]), (310, [284,198,297,78,174,185,307,309,224,80,91,5,6,234,88]), (311, [310,306,28]), (312, [311,157]), (313, [311,173]), (314, [311,184]), (315, [312,303,20]), (316, [315,70]), (317, [316,197,4]), (318, [317,73]), (319, [318,309]), (320, [318,313,25]), (321, [319,284,224])]
def steps4 : List (ℕ × List ℕ) := [(322, [320,243]), (323, [321,322,314,292])]

lemma ok_steps0 : steps0.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids0 : steps0.map Prod.fst = List.range' 194 32 := by decide
lemma ok_steps1 : steps1.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids1 : steps1.map Prod.fst = List.range' 226 32 := by decide
lemma ok_steps2 : steps2.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids2 : steps2.map Prod.fst = List.range' 258 32 := by decide
lemma ok_steps3 : steps3.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids3 : steps3.map Prod.fst = List.range' 290 32 := by decide
lemma ok_steps4 : steps4.all (fun p => stepOk allClauses p.1 p.2) = true := by decide
lemma ok_ids4 : steps4.map Prod.fst = List.range' 322 2 := by decide

def allSteps : List (ℕ × List ℕ) := steps0 ++ steps1 ++ steps2 ++ steps3 ++ steps4

lemma ok_allSteps : allSteps.all (fun p => stepOk allClauses p.1 p.2) = true := by
  simp only [allSteps, List.all_append, Bool.and_eq_true, ok_steps0, ok_steps1, ok_steps2, ok_steps3, ok_steps4, and_self]

lemma ok_ids : allSteps.map Prod.fst = List.range' 194 130 := by
  unfold allSteps
  have h_id1 : (steps0 ++ steps1).map Prod.fst = List.range' 194 64 := ok_ids_append ok_ids0 ok_ids1
  have h_id2 : ((steps0 ++ steps1) ++ steps2).map Prod.fst = List.range' 194 96 := ok_ids_append h_id1 ok_ids2
  have h_id3 : (((steps0 ++ steps1) ++ steps2) ++ steps3).map Prod.fst = List.range' 194 128 := ok_ids_append h_id2 ok_ids3
  have h_id4 : ((((steps0 ++ steps1) ++ steps2) ++ steps3) ++ steps4).map Prod.fst = List.range' 194 130 := ok_ids_append h_id3 ok_ids4
  exact h_id4

lemma final_empty : allClauses.get 9 323 = [] := by
  decide

lemma prove_all (a : ℕ → Bool)
    (hinit : ∀ i, i < 194 → evalCl a (allClauses.get 9 i) = true) :
    ∀ k, k ≤ 130 → ∀ i, i < 194 + k → evalCl a (allClauses.get 9 i) = true := by
  intro k
  induction k with
  | zero => intro _ i hi; exact hinit i hi
  | succ k ih =>
    intro hle i hi
    by_cases hlt : i < 194 + k
    · exact ih (by omega) i hlt
    · have heq : i = 194 + k := by omega
      subst heq
      have hlen : allSteps.length = 130 := by
        have := congrArg List.length ok_ids
        simp at this; exact this
      have hk : k < allSteps.length := by omega
      have hmem : allSteps[k] ∈ allSteps := List.getElem_mem hk
      have hfst : (allSteps[k]).1 = 194 + k := by
        have := congrArg (fun l => l[k]?) ok_ids
        simp [hk, List.getElem?_range' (by omega : k < 130)] at this
        exact this
      have hst : stepOk allClauses (allSteps[k]).1 (allSteps[k]).2 = true :=
        (List.all_eq_true.mp ok_allSteps) _ hmem
      rw [hfst] at hst
      exact stepOk_sound allClauses a (194 + k) (allSteps[k]).2 (ih (by omega)) hst

end PEqualNP.Outside.L_lib_27771_aux

open PEqualNP.Outside.L_lib_27771_aux

theorem PEqualNP.Outside.L_lib_27771 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 15), (0, 16), (0, 34), (1, 10), (1, 12), (1, 21), (1, 23), (1, 27), (2, 13), (2, 14), (2, 33), (2, 35), (3, 6), (3, 18), (3, 22), (4, 17), (4, 25), (4, 28), (4, 33), (4, 35), (5, 6), (5, 17), (5, 28), (5, 33), (6, 7), (6, 8), (6, 12), (6, 19), (6, 24), (6, 27), (6, 30), (6, 36), (7, 9), (7, 34), (8, 18), (8, 20), (9, 11), (9, 26), (9, 31), (9, 36), (10, 11), (10, 14), (11, 16), (11, 21), (11, 32), (12, 14), (12, 20), (13, 15), (13, 23), (13, 34), (14, 19), (14, 23), (14, 27), (15, 30), (15, 35), (16, 24), (16, 29), (16, 36), (17, 24), (17, 29), (18, 25), (18, 32), (19, 33), (20, 21), (20, 32), (21, 31), (22, 25), (22, 26), (22, 30), (22, 35), (23, 31), (25, 29), (26, 34), (28, 31), (29, 32), (31, 34)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  rintro _ rfl ⟨col, h0⟩
  have h0_e : col 0 ≠ col 6 := h0 (0, 6) (by decide)
  let c : ℕ → Fin 3 := fun v => perm3 (col 0) (col 6) (col v)
  have hE : ∀ e ∈ graphE, c e.1 ≠ c e.2 :=
    fun e he => perm3_ne (col 0) (col 6) (col e.1) (col e.2) h0_e (h0 e he)
  have hu0 : c 0 = 0 := perm3_a (col 0) (col 6)
  have hv0 : c 6 = 1 := perm3_b (col 0) (col 6) h0_e
  have hinit : ∀ i, i < 194 → evalCl (ofCol c) (allClauses.get 9 i) = true :=
    fun i hi => validInit_sound graphE 0 6 c hu0 hv0 hE _ (ok_init_all i hi)
  have hall := prove_all (ofCol c) hinit 130 (le_refl _) 323 (by omega)
  rw [final_empty] at hall
  exact Bool.noConfusion hall
