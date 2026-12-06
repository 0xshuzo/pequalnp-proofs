import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_27751

def clList : List (List Nat) := [[1, 2, 4], [7, 2, 4], [7, 2, 5], [6, 2, 5], [9, 10, 0], [8, 11, 6], [8, 10, 12], [13, 14, 16], [9, 11, 18], [19, 14, 16], [21, 22, 14], [20, 23, 17], [20, 22, 24], [25, 26, 28], [21, 23, 30], [31, 26, 28], [33, 34, 26], [32, 35, 29], [32, 34, 36], [37, 38, 40], [33, 35, 42], [43, 38, 40], [45, 46, 38], [44, 47, 41], [49, 50, 41], [48, 51, 38], [44, 46, 52], [53, 54, 56], [45, 47, 58], [59, 54, 56], [48, 50, 7], [6, 55, 56], [48, 50, 60], [61, 54, 57]]

def occList : List (List (Nat × Nat)) := [[(0, 0), (4, 2)], [(0, 1), (1, 1), (2, 1), (3, 1)], [(0, 2), (1, 2), (2, 2), (3, 2)], [(1, 0), (2, 0), (3, 0), (5, 2), (30, 2), (31, 0)], [(4, 0), (5, 0), (6, 0), (8, 0)], [(4, 1), (5, 1), (6, 1), (8, 1)], [(6, 2), (7, 0)], [(7, 1), (9, 1), (10, 2)], [(7, 2), (9, 2), (11, 2)], [(8, 2), (9, 0)], [(10, 0), (11, 0), (12, 0), (14, 0)], [(10, 1), (11, 1), (12, 1), (14, 1)], [(12, 2), (13, 0)], [(13, 1), (15, 1), (16, 2)], [(13, 2), (15, 2), (17, 2)], [(14, 2), (15, 0)], [(16, 0), (17, 0), (18, 0), (20, 0)], [(16, 1), (17, 1), (18, 1), (20, 1)], [(18, 2), (19, 0)], [(19, 1), (21, 1), (22, 2), (25, 2)], [(19, 2), (21, 2), (23, 2), (24, 2)], [(20, 2), (21, 0)], [(22, 0), (23, 0), (26, 0), (28, 0)], [(22, 1), (23, 1), (26, 1), (28, 1)], [(24, 0), (25, 0), (30, 0), (32, 0)], [(24, 1), (25, 1), (30, 1), (32, 1)], [(26, 2), (27, 0)], [(27, 1), (29, 1), (31, 1), (33, 1)], [(27, 2), (29, 2), (31, 2), (33, 2)], [(28, 2), (29, 0)], [(32, 2), (33, 0)]]

def missMasks : List Nat := [2122188817, 2122188840, 2122188844, 2122188842, 2122188847, 2122188832, 2122188815, 2122188879, 2122188863, 2122189375, 2122189488, 2122189616, 2122186944, 2122191040, 2122190640, 2122223408, 2122231600, 2122239792, 2122305328, 2122043184, 2122068784, 2120011568, 2085932848, 2085408560, 1777585983, 1777061695, 1072410303, 1005301439, 65777343, 602648255, 1760284479, 871083711, 1810607807, 736865983]

def sw_0 : List (Nat × Nat × Nat × Bool) := [(0, 1, 2122188817, false), (1, 1, 2122188846, false), (1, 2, 2122188840, true), (1, 3, 2122188846, false), (1, 6, 2122188844, true), (1, 7, 2122188840, true), (1, 9, 2122188846, false), (1, 11, 2122188846, false), (2, 1, 2122188846, false), (2, 2, 2122188840, true), (2, 3, 2122188846, false), (2, 5, 2122188846, false), (2, 7, 2122188846, false), (2, 10, 2122188842, true), (2, 11, 2122188840, true), (3, 1, 2122188840, false), (3, 2, 2122188844, false), (3, 3, 2122188840, false), (3, 5, 2122188840, false), (3, 7, 2122188840, false), (3, 10, 2122188832, true), (3, 11, 2122188834, true), (3, 16, 1277939519, false), (3, 17, 2122188840, false), (3, 18, 2122188844, false), (3, 19, 2122188840, false), (3, 20, 2122188842, false), (3, 21, 2122188840, false), (3, 22, 1760284479, false), (3, 23, 2122188840, false), (3, 24, 2122188832, true), (3, 25, 1760284472, false), (3, 26, 2122188832, true), (3, 27, 2122188834, true), (3, 28, 2122188832, true), (3, 29, 2122188836, true), (3, 30, 2122188832, true), (3, 31, 871083703, true), (3, 33, 2122188840, false), (3, 34, 2122188844, false)]
def sw_1 : List (Nat × Nat × Nat × Bool) := [(3, 35, 2122188840, false), (3, 37, 2122188840, false), (3, 39, 2122188840, false), (3, 42, 2122188832, true), (3, 43, 2122188834, true), (3, 49, 2122188840, false), (3, 50, 2122188844, false), (3, 51, 2122188840, false), (3, 53, 2122188840, false), (3, 55, 2122188840, false), (3, 58, 2122188832, true), (3, 59, 2122188834, true), (4, 1, 2122188816, false), (4, 3, 2122188816, false), (4, 5, 2122188815, true), (4, 7, 2122188832, true), (4, 9, 2122188848, false), (4, 11, 2122188831, false), (4, 13, 2122188848, false), (5, 1, 2122188847, false), (5, 3, 2122188847, false), (5, 5, 2122188816, true), (5, 7, 2122188831, true), (5, 9, 2122188847, false), (5, 11, 2122188847, false), (5, 13, 2122188863, false), (6, 1, 2122188815, true), (7, 1, 2122188879, true), (7, 3, 2122188720, false), (7, 5, 2122189503, false), (8, 1, 2122188879, true), (8, 3, 2122188720, false), (8, 5, 2122189631, false), (9, 1, 2122188863, true), (10, 1, 2122188096, false), (10, 3, 2122188096, false), (10, 5, 2122189488, true), (10, 7, 2122189120, true), (10, 9, 2122190640, false), (10, 11, 2122187968, false)]
def sw_2 : List (Nat × Nat × Nat × Bool) := [(10, 13, 2122190640, false), (11, 1, 2122188992, false), (11, 3, 2122188992, false), (11, 5, 2122188592, true), (11, 7, 2122187968, true), (11, 9, 2122188992, false), (11, 11, 2122188992, false), (11, 13, 2122190016, false), (12, 1, 2122186944, true), (13, 1, 2122191040, true), (13, 3, 2122182448, false), (13, 5, 2122231600, false), (14, 1, 2122191040, true), (14, 3, 2122182448, false), (14, 5, 2122239792, false), (15, 1, 2122190640, true), (16, 1, 2122142512, false), (16, 3, 2122142512, false), (16, 5, 2122305328, false), (16, 7, 2122134320, false), (16, 9, 2122231600, true), (16, 11, 2122208048, true), (16, 13, 2122305328, false), (17, 1, 2122199856, false), (17, 3, 2122199856, false), (17, 5, 2122199856, false), (17, 7, 2122199856, false), (17, 9, 2122174256, true), (17, 11, 2122134320, true), (17, 13, 2122265392, false), (18, 1, 2122305328, false), (19, 1, 2122043184, false), (19, 3, 2122043184, false), (19, 5, 2085932848, true), (19, 7, 1776537407, true), (19, 9, 2089078576, true), (19, 11, 2086457136, false), (19, 13, 2119487280, true), (20, 1, 2122043184, false), (20, 3, 2122043184, false)]
def sw_3 : List (Nat × Nat × Nat × Bool) := [(20, 5, 2085408560, true), (20, 7, 1776537407, true), (20, 9, 2089078576, true), (20, 11, 2089078576, true), (20, 13, 2118962992, true), (21, 1, 2122108720, false), (22, 1, 2085932848, false), (22, 3, 2085932848, false), (22, 5, 2096353072, false), (22, 7, 61583039, true), (22, 9, 2091634480, true), (22, 11, 2090127152, true), (22, 13, 2081214256, true), (23, 1, 2085932848, true), (23, 3, 2090127152, false), (23, 5, 2091634480, false), (23, 7, 57388735, true), (23, 9, 2085932848, true), (23, 11, 2085932848, true), (23, 13, 2081738544, true), (24, 1, 1793838911, true), (24, 3, 1793830591, true), (24, 5, 1760284479, true), (24, 7, 1793830591, true), (24, 9, 1811099983, false), (24, 11, 1777029327, false), (24, 13, 1760284479, true), (25, 1, 1777585983, true), (25, 3, 1777053375, true), (25, 5, 1760808767, true), (25, 7, 1777053375, true), (25, 9, 1810616127, false), (25, 11, 1793838911, false), (25, 13, 1760808767, true), (26, 1, 1072410303, false), (27, 1, 1005301439, false), (27, 3, 602648255, true), (27, 5, 2028719920, false), (27, 7, 602648255, true), (27, 9, 1005301439, false)]
def sw_4 : List (Nat × Nat × Nat × Bool) := [(27, 11, 1005301439, false), (27, 13, 736865983, false), (28, 1, 1005301439, false), (28, 3, 1005301439, false), (28, 5, 1005301439, false), (28, 7, 1005301439, false), (28, 9, 2028719920, false), (28, 11, 602648255, true), (28, 13, 871083711, false), (29, 1, 65777343, true), (30, 1, 1810607807, false)]
def swTable : List (Nat × Nat × Nat × Bool) := sw_0 ++ sw_1 ++ sw_2 ++ sw_3 ++ sw_4

def reqPairs : List (Nat × Nat × Nat) := [(0, 0, 1), (1, 0, 2), (1, 1, 3), (2, 0, 3), (2, 1, 2), (3, 0, 3), (3, 1, 2), (3, 4, 5), (4, 0, 1), (4, 0, 2), (4, 0, 3), (5, 0, 1), (5, 0, 2), (5, 0, 3), (6, 0, 1), (7, 0, 1), (7, 0, 2), (8, 0, 1), (8, 0, 2), (9, 0, 1), (10, 0, 1), (10, 0, 2), (10, 0, 3), (11, 0, 1), (11, 0, 2), (11, 0, 3), (12, 0, 1), (13, 0, 1), (13, 0, 2), (14, 0, 1), (14, 0, 2), (15, 0, 1), (16, 0, 1), (16, 0, 2), (16, 0, 3), (17, 0, 1), (17, 0, 2), (17, 0, 3), (18, 0, 1), (19, 0, 1), (19, 0, 2), (19, 0, 3), (20, 0, 1), (20, 0, 2), (20, 0, 3), (21, 0, 1), (22, 0, 1), (22, 0, 2), (22, 0, 3), (23, 0, 1), (23, 0, 2), (23, 0, 3), (24, 0, 1), (24, 0, 2), (24, 0, 3), (25, 0, 1), (25, 0, 2), (25, 0, 3), (26, 0, 1), (27, 0, 1), (27, 0, 2), (27, 0, 3), (28, 0, 1), (28, 0, 2), (28, 0, 3), (29, 0, 1), (30, 0, 1)]

def combList : List (Nat × Nat × Nat × Nat × Nat × Bool × Bool) := [(1, 5, 2, 9, 2122188844, true, false), (1, 5, 3, 9, 2122188834, false, true), (1, 5, 3, 6, 2122188842, false, false), (2, 9, 3, 9, 2122188836, false, true), (2, 9, 3, 6, 2122188844, false, false)]

def nonSplitDP : List (Nat × Nat) := [(0, 0), (4, 0), (4, 1), (6, 2), (7, 1), (7, 2), (8, 2), (10, 0), (10, 1), (12, 2), (13, 1), (13, 2), (14, 2), (16, 0), (16, 1), (18, 2), (19, 1), (19, 2), (20, 2), (22, 0), (22, 1), (24, 0), (24, 1), (26, 2), (27, 1), (27, 2), (28, 2), (32, 2)]

def litEval (val : Nat → Bool) (l : Nat) : Bool :=
  val (l / 2) != (l % 2 == 1)

def clauseSatFn (evalAt : Nat → Bool) (len : Nat) : Bool :=
  (List.range len).any (fun p => (List.range len).any (fun q => evalAt p != evalAt q))

def checkMiss : Bool :=
  (List.range clList.length).all (fun d =>
    let mask := missMasks.getD d 0
    (List.range clList.length).all (fun c =>
      c == d || clauseSatFn (fun p => litEval (fun u => mask.testBit u) ((clList.getD c []).getD p 0)) (clList.getD c []).length))

def checkDistinct : Bool :=
  (List.range clList.length).all (fun i =>
    (List.range clList.length).all (fun j =>
      i == j || clList.getD i [] != clList.getD j []))

def checkOccValid : Bool :=
  (List.range 31).all (fun u =>
    let ps := occList.getD u []
    ps.all (fun dp => dp.1 < clList.length && dp.2 < (clList.getD dp.1 []).length &&
      (clList.getD dp.1 []).getD dp.2 0 / 2 == u)) &&
  (List.range clList.length).all (fun d =>
    (List.range (clList.getD d []).length).all (fun p =>
      let u := (clList.getD d []).getD p 0 / 2
      u < 31 && (occList.getD u []).contains (d, p)))

def evalSingle (u pat mask : Nat) (b0 : Bool) (d p : Nat) : Bool :=
  let l := (clList.getD d []).getD p 0
  let v :=
    if l / 2 == u then
      let idx := (occList.getD u []).idxOf (d, p)
      if pat.testBit idx then b0 else mask.testBit u
    else mask.testBit (l / 2)
  v != (l % 2 == 1)

def checkSingle (u pat mask : Nat) (b0 : Bool) : Bool :=
  (List.range clList.length).all (fun d =>
    clauseSatFn (evalSingle u pat mask b0 d) (clList.getD d []).length)

def checkAllSingle : Bool :=
  swTable.all (fun t => checkSingle t.1 t.2.1 t.2.2.1 t.2.2.2)

def hasWitness (u pat : Nat) : Bool :=
  swTable.any (fun t => t.1 == u && t.2.1 == pat)

def checkReqCover : Bool :=
  reqPairs.all (fun r =>
    let u := r.1
    let i := r.2.1
    let j := r.2.2
    let k := (occList.getD u []).length
    u < 31 && i < k && j < k &&
    (List.range (1 <<< k)).all (fun pat =>
      !(pat.testBit i && !pat.testBit j) || hasWitness u pat))

def evalComb (u1 pat1 u2 pat2 mask : Nat) (b1 b2 : Bool) (d p : Nat) : Bool :=
  let l := (clList.getD d []).getD p 0
  let v :=
    if l / 2 == u1 then
      let idx := (occList.getD u1 []).idxOf (d, p)
      if pat1.testBit idx then b1 else mask.testBit u1
    else if l / 2 == u2 then
      let idx := (occList.getD u2 []).idxOf (d, p)
      if pat2.testBit idx then b2 else mask.testBit u2
    else mask.testBit (l / 2)
  v != (l % 2 == 1)

def checkAllComb : Bool :=
  combList.all (fun t =>
    (List.range clList.length).all (fun d =>
      clauseSatFn (evalComb t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 d) (clList.getD d []).length))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_miss : checkMiss = true := by decide +kernel

theorem h_dist : checkDistinct = true := by decide +kernel

theorem h_occ : checkOccValid = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_single : checkAllSingle = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_cover : checkReqCover = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem h_comb : checkAllComb = true := by decide +kernel

theorem surj_le : ∀ (b a : Nat) (g : Nat → Nat),
    (∀ d < b, ∃ c < a, g c = d) → b ≤ a := by
  intro b
  induction b with
  | zero => intro a g _; exact Nat.zero_le a
  | succ b ih =>
    intro a g hg
    obtain ⟨c0, hc0, hgc0⟩ := hg b (by omega)
    cases a with
    | zero => omega
    | succ a' =>
      let g' : Nat → Nat := fun c => if c = c0 then g a' else g c
      have hg' : ∀ d < b, ∃ c < a', g' c = d := by
        intro d hd
        obtain ⟨c, hc, hgc⟩ := hg d (by omega)
        have hne : c ≠ c0 := by intro h; subst h; omega
        by_cases hca : c = a'
        · subst hca
          refine ⟨c0, by omega, by simp [g', hgc]⟩
        · refine ⟨c, by omega, by simp [g', hne, hgc]⟩
      have hle := ih a' g' hg'
      omega

theorem inj_le : ∀ (m k : Nat) (f : Nat → Nat),
    (∀ i < k, f i < m) →
    (∀ i < k, ∀ j < k, f i = f j → i = j) → k ≤ m := by
  intro m
  induction m with
  | zero =>
    intro k f hfl _
    cases k with
    | zero => omega
    | succ k' => have := hfl 0 (by omega); omega
  | succ m ihm =>
    intro k f hfl hfinj
    cases k with
    | zero => omega
    | succ k' =>
      let f' : Nat → Nat := fun i => if f i = m then f k' else f i
      have hf'l : ∀ i < k', f' i < m := by
        intro i hi
        dsimp [f']
        split
        · rename_i hm
          have hne : f k' ≠ m := fun h => by
            have := hfinj i (by omega) k' (by omega) (hm.trans h.symm); omega
          have := hfl k' (by omega); omega
        · rename_i hm
          have := hfl i (by omega); omega
      have hf'inj : ∀ i < k', ∀ j < k', f' i = f' j → i = j := by
        intro i hi j hj heq
        dsimp [f'] at heq
        split at heq <;> split at heq
        · rename_i h1 h2; exact hfinj i (by omega) j (by omega) (h1.trans h2.symm)
        · rename_i h1 h2; have := hfinj k' (by omega) j (by omega) heq; omega
        · rename_i h1 h2; have := hfinj i (by omega) k' (by omega) heq; omega
        · exact hfinj i (by omega) j (by omega) heq
      have := ihm k' f' hf'l hf'inj
      omega

theorem inj_surj : ∀ (n : Nat) (g : Nat → Nat),
    (∀ i < n, g i < n) →
    (∀ i < n, ∀ j < n, g i = g j → i = j) →
    ∀ y < n, ∃ x < n, g x = y := by
  intro n
  induction n with
  | zero => intro g _ _ y hy; omega
  | succ n ih =>
    intro g hlt hinj y hy
    by_cases hhit : ∃ x < n + 1, g x = n
    · obtain ⟨x0, hx0, hgx0⟩ := hhit
      by_cases hyn : y = n
      · exact ⟨x0, hx0, by rw [hyn, hgx0]⟩
      · let g' : Nat → Nat := fun x => if x = x0 then g n else g x
        have hlt' : ∀ i < n, g' i < n := by
          intro i hi
          dsimp [g']
          split
          · rename_i hix
            have hne : x0 ≠ n := by omega
            have hgn : g n ≠ n := fun h => hne (hinj x0 hx0 n (by omega) (hgx0.trans h.symm))
            have := hlt n (by omega); omega
          · rename_i hix
            have hgi : g i ≠ n := fun h => hix (hinj i (by omega) x0 hx0 (h.trans hgx0.symm))
            have := hlt i (by omega); omega
        have hinj' : ∀ i < n, ∀ j < n, g' i = g' j → i = j := by
          intro i hi j hj heq
          dsimp [g'] at heq
          split at heq <;> split at heq
          · omega
          · rename_i h1 h2; have := hinj n (by omega) j (by omega) heq; omega
          · rename_i h1 h2; have := hinj i (by omega) n (by omega) heq; omega
          · exact hinj i (by omega) j (by omega) heq
        obtain ⟨x, hx, hgx⟩ := ih g' hlt' hinj' y (by omega)
        dsimp [g'] at hgx
        split at hgx
        · exact ⟨n, by omega, hgx⟩
        · exact ⟨x, by omega, hgx⟩
    · exfalso
      have hlt' : ∀ i < n + 1, g i < n := by
        intro i hi
        have := hlt i hi
        apply Classical.byContradiction
        intro hge
        exact hhit ⟨i, hi, by omega⟩
      have := inj_le n (n + 1) g hlt' hinj
      omega

theorem bool_xor_assoc (a b c : Bool) : ((a != b) != c) = (a != (b != c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mod2_xor (x y : Nat) :
    ((x % 2 == 1) != (y % 2 == 1)) = ((x % 2 + y % 2) % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
  simp [hx, hy]

theorem img_div2 (f : Nat → Nat) (l : Nat) :
    (2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) / 2 = f (l / 2) / 2 := by
  omega

theorem img_mod2 (f : Nat → Nat) (l : Nat) :
    (2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2) % 2 = (f (l / 2) % 2 + l % 2) % 2 := by
  omega

theorem clauseSatFn_spec (evalAt : Nat → Bool) (len : Nat)
    (h : clauseSatFn evalAt len = true) :
    ∃ p < len, ∃ q < len, evalAt p ≠ evalAt q := by
  unfold clauseSatFn at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, hq⟩ := h
  rw [List.mem_range] at hp
  rw [List.any_eq_true] at hq
  obtain ⟨q, hq_mem, hne⟩ := hq
  rw [List.mem_range] at hq_mem
  exact ⟨p, hp, q, hq_mem, bne_iff_ne.mp hne⟩

theorem list_map_getD_eq (g : Nat → Nat) (xs ys : List Nat)
    (heq : xs.map g = ys) (p : Nat) (hp : p < ys.length) :
    g (xs.getD p 0) = ys.getD p 0 := by
  have hlen : xs.length = ys.length := by rw [← heq, List.length_map]
  have hpx : p < xs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpx, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have h1 := congrArg (fun l => l[p]?) heq
  rw [List.getElem?_map, List.getElem?_eq_getElem hpx, List.getElem?_eq_getElem hp] at h1
  simpa using h1

def buildPat (varAt : Nat → Nat → Nat) (x0 : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | dp :: rest, idx =>
    (if varAt dp.1 dp.2 == x0 then (1 <<< idx) else 0) ||| buildPat varAt x0 rest (idx + 1)

theorem testBit_buildPat (varAt : Nat → Nat → Nat) (x0 : Nat) :
    ∀ (ps : List (Nat × Nat)) (base k : Nat),
      (buildPat varAt x0 ps base).testBit k =
        if base ≤ k ∧ k - base < ps.length then
          decide (varAt (ps.getD (k - base) (0, 0)).1 (ps.getD (k - base) (0, 0)).2 = x0)
        else false := by
  intro ps
  induction ps with
  | nil =>
    intro base k
    simp [buildPat]
  | cons dp rest ih =>
    intro base k
    unfold buildPat
    rw [Nat.testBit_or, ih (base + 1) k]
    by_cases hkb : k = base
    · subst hkb
      have h1 : ¬ (k + 1 ≤ k) := by omega
      simp only [h1, false_and, ↓reduceIte, Bool.or_false, Nat.le_refl, Nat.sub_self, true_and,
        List.length_cons, Nat.zero_lt_succ, List.getD_cons_zero]
      by_cases hv : varAt dp.1 dp.2 = x0
      · simp [hv, Nat.testBit_shiftLeft]
      · simp [hv, beq_false_of_ne hv]
    · have hbit0 : (if (varAt dp.1 dp.2 == x0) = true then 1 <<< base else 0).testBit k = false := by
        split
        · rw [Nat.testBit_shiftLeft]
          by_cases hle : base ≤ k
          · cases hd : k - base with
            | zero => omega
            | succ m => simp [hle, Nat.testBit_succ]
          · simp [hle]
        · simp
      rw [hbit0, Bool.false_or]
      by_cases hle : base + 1 ≤ k
      · have hle0 : base ≤ k := by omega
        have hsub : k - base = (k - (base + 1)) + 1 := by omega
        by_cases hlt : k - (base + 1) < rest.length
        · have hlt0 : k - (base + 1) + 1 < (dp :: rest).length := by simp; omega
          simp only [hle, hlt, hle0, hsub, hlt0, and_self, ↓reduceIte, List.getD_cons_succ]
        · have hlt0 : ¬ (k - base < (dp :: rest).length) := by simp; omega
          simp only [hle, hlt, hle0, hlt0, and_false, ↓reduceIte]
      · have hle0 : ¬ (base ≤ k) := by omega
        simp only [hle, hle0, false_and, ↓reduceIte]

theorem testBit_buildPat0 (varAt : Nat → Nat → Nat) (x0 : Nat) (ps : List (Nat × Nat)) (k : Nat) (hk : k < ps.length) :
    (buildPat varAt x0 ps 0).testBit k =
      decide (varAt (ps.getD k (0, 0)).1 (ps.getD k (0, 0)).2 = x0) := by
  rw [testBit_buildPat]
  simp only [Nat.zero_le, Nat.sub_zero, hk, and_self, ↓reduceIte]

theorem buildPat_lt (varAt : Nat → Nat → Nat) (x0 : Nat) :
    ∀ (ps : List (Nat × Nat)) (base : Nat),
      buildPat varAt x0 ps base < 1 <<< (base + ps.length) := by
  intro ps
  induction ps with
  | nil =>
    intro base
    simp only [buildPat, List.length_nil, Nat.add_zero, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.two_pow_pos _
  | cons dp rest ih =>
    intro base
    unfold buildPat
    simp only [List.length_cons, Nat.shiftLeft_eq, Nat.one_mul]
    have h1 : buildPat varAt x0 rest (base + 1) < 2 ^ (base + (rest.length + 1)) := by
      have := ih (base + 1)
      simp only [Nat.shiftLeft_eq, Nat.one_mul] at this
      rwa [show base + 1 + rest.length = base + (rest.length + 1) by omega] at this
    have h2 : (if (varAt dp.1 dp.2 == x0) = true then 2 ^ base else 0) < 2 ^ (base + (rest.length + 1)) := by
      split
      · exact Nat.pow_lt_pow_right (by decide) (by omega)
      · exact Nat.two_pow_pos _
    exact Nat.or_lt_two_pow h2 h1

theorem mem_of_in_list_or (x : Nat) (xs : List Nat) : x ∈ xs → ∃ i < xs.length, xs.getD i 0 = x := by
  intro hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩

theorem no_fold :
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
    ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp clList f ∧ Cp.length ≤ 34 := by
  intro naeL bad minl img onto sq fold
  rintro ⟨Cp, f, ⟨hsq, hbad, _, honto⟩, hlen_le⟩
  have hcl_len : clList.length = 34 := by decide

  have pullback_unsat : ∀ (val : Nat → Bool),
      (∀ c < Cp.length, ∀ d < clList.length, (Cp.getD c []).map (img f) = clList.getD d [] →
        clauseSatFn (fun p => val ((Cp.getD c []).getD p 0 / 2) != ((clList.getD d []).getD p 0 % 2 == 1))
          (clList.getD d []).length = true) → False := by
    intro val hsat
    apply hbad
    refine ⟨fun w => val w != (f w % 2 == 1), fun c hc => ?_⟩
    obtain ⟨d, hd, hmap⟩ := honto c hc
    obtain ⟨p, hp, q, hq, hne⟩ := clauseSatFn_spec _ _ (hsat c hc d hd hmap)
    have hcl_eq : (Cp.getD c []).length = (clList.getD d []).length := by rw [← hmap, List.length_map]
    refine ⟨p, by omega, q, by omega, ?_⟩
    have hp_img := list_map_getD_eq (img f) (Cp.getD c []) (clList.getD d []) hmap p hp
    have hq_img := list_map_getD_eq (img f) (Cp.getD c []) (clList.getD d []) hmap q hq
    have hpe : ((val ((Cp.getD c []).getD p 0 / 2) != (f ((Cp.getD c []).getD p 0 / 2) % 2 == 1)) !=
        ((Cp.getD c []).getD p 0 % 2 == 1)) =
        (val ((Cp.getD c []).getD p 0 / 2) != ((clList.getD d []).getD p 0 % 2 == 1)) := by
      rw [bool_xor_assoc, mod2_xor, ← hp_img]; simp [img, img_mod2]
    have hqe : ((val ((Cp.getD c []).getD q 0 / 2) != (f ((Cp.getD c []).getD q 0 / 2) % 2 == 1)) !=
        ((Cp.getD c []).getD q 0 % 2 == 1)) =
        (val ((Cp.getD c []).getD q 0 / 2) != ((clList.getD d []).getD q 0 % 2 == 1)) := by
      rw [bool_xor_assoc, mod2_xor, ← hq_img]; simp [img, img_mod2]
    rw [hpe, hqe]
    exact hne

  have hhit : ∀ d < 34, ∃ c < Cp.length, (Cp.getD c []).map (img f) = clList.getD d [] := by
    intro d hd
    apply Classical.byContradiction
    intro hno
    apply pullback_unsat (fun w => (missMasks.getD d 0).testBit (f w / 2))
    intro c hc d' hd' hmap
    have hne : d' ≠ d := fun h => hno ⟨c, hc, h ▸ hmap⟩
    have hm := h_miss
    unfold checkMiss at hm
    rw [List.all_eq_true] at hm
    have h1 := hm d (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1
    have h2 := h1 d' (List.mem_range.mpr hd')
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    have h3 : clauseSatFn (fun p => litEval (fun u => (missMasks.getD d 0).testBit u) ((clList.getD d' []).getD p 0))
        (clList.getD d' []).length = true := by
      rcases h2 with h2 | h2
      · exact absurd h2 hne
      · exact h2
    obtain ⟨p, hp, q, hq, hne_b⟩ := clauseSatFn_spec _ _ h3
    unfold clauseSatFn
    rw [List.any_eq_true]
    refine ⟨p, List.mem_range.mpr hp, ?_⟩
    rw [List.any_eq_true]
    refine ⟨q, List.mem_range.mpr hq, bne_iff_ne.mpr ?_⟩
    have hp_img := list_map_getD_eq (img f) (Cp.getD c []) (clList.getD d' []) hmap p hp
    have hq_img := list_map_getD_eq (img f) (Cp.getD c []) (clList.getD d' []) hmap q hq
    have hpf : f ((Cp.getD c []).getD p 0 / 2) / 2 = (clList.getD d' []).getD p 0 / 2 := by
      rw [← hp_img]; exact (img_div2 f _).symm
    have hqf : f ((Cp.getD c []).getD q 0 / 2) / 2 = (clList.getD d' []).getD q 0 / 2 := by
      rw [← hq_img]; exact (img_div2 f _).symm
    dsimp only
    rw [hpf, hqf]
    exact hne_b

  let φ : Nat → Nat := fun c => if hc : c < Cp.length then Classical.choose (honto c hc) else 0
  have hφ_spec : ∀ c < Cp.length, φ c < 34 ∧ (Cp.getD c []).map (img f) = clList.getD (φ c) [] := by
    intro c hc
    dsimp [φ]; rw [dif_pos hc]
    have hs := Classical.choose_spec (honto c hc)
    exact ⟨by omega, hs.2⟩
  have hdist : ∀ i < 34, ∀ j < 34, clList.getD i [] = clList.getD j [] → i = j := by
    intro i hi j hj heq
    have hd := h_dist
    unfold checkDistinct at hd
    rw [List.all_eq_true] at hd
    have h1 := hd i (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1
    have h2 := h1 j (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd heq h2
  have hlen_ge : 34 ≤ Cp.length := by
    apply surj_le 34 Cp.length φ
    intro d hd
    obtain ⟨c, hc, hmap⟩ := hhit d hd
    have ⟨hφlt, hφmap⟩ := hφ_spec c hc
    exact ⟨c, hc, hdist (φ c) hφlt d hd (hφmap.symm.trans hmap)⟩
  have hlen_eq : Cp.length = 34 := by omega

  let ψ : Nat → Nat := fun d => if hd : d < 34 then Classical.choose (hhit d hd) else 0
  have hψ_spec : ∀ d < 34, ψ d < 34 ∧ (Cp.getD (ψ d) []).map (img f) = clList.getD d [] := by
    intro d hd
    dsimp [ψ]; rw [dif_pos hd]
    have hs := Classical.choose_spec (hhit d hd)
    exact ⟨by omega, hs.2⟩
  have hψ_inj : ∀ d1 < 34, ∀ d2 < 34, ψ d1 = ψ d2 → d1 = d2 := by
    intro d1 h1 d2 h2 heq
    have hs1 := (hψ_spec d1 h1).2
    have hs2 := (hψ_spec d2 h2).2
    rw [heq] at hs1
    exact hdist d1 h1 d2 h2 (hs1.symm.trans hs2)
  have hψ_surj : ∀ c < 34, ∃ d < 34, ψ d = c :=
    inj_surj 34 ψ (fun d hd => (hψ_spec d hd).1) hψ_inj

  let varAt : Nat → Nat → Nat := fun d p => (Cp.getD (ψ d) []).getD p 0 / 2
  have hvarAt_f : ∀ d < 34, ∀ p < (clList.getD d []).length,
      f (varAt d p) / 2 = (clList.getD d []).getD p 0 / 2 := by
    intro d hd p hp
    have hmap := (hψ_spec d hd).2
    have himg := list_map_getD_eq (img f) (Cp.getD (ψ d) []) (clList.getD d []) hmap p hp
    rw [← himg]; exact (img_div2 f _).symm

  have val_unsat : ∀ (val : Nat → Bool),
      (∀ d < 34, clauseSatFn (fun p => val (varAt d p) != ((clList.getD d []).getD p 0 % 2 == 1))
        (clList.getD d []).length = true) → False := by
    intro val hsat
    apply pullback_unsat val
    intro c hc d hd hmap
    obtain ⟨d0, hd0, hψd0⟩ := hψ_surj c (by omega)
    have hmap0 := (hψ_spec d0 hd0).2
    rw [hψd0] at hmap0
    have hdeq : d = d0 := hdist d (by omega) d0 hd0 (hmap.symm.trans hmap0)
    subst hdeq
    have hv := hsat d hd0
    simpa [varAt, hψd0] using hv

  have hocc_all : ∀ d < 34, ∀ p < (clList.getD d []).length,
      let u := (clList.getD d []).getD p 0 / 2
      u < 31 ∧ (d, p) ∈ occList.getD u [] := by
    have ho := h_occ
    unfold checkOccValid at ho
    rw [Bool.and_eq_true] at ho
    have h2 := ho.2
    rw [List.all_eq_true] at h2
    intro d hd p hp
    have h3 := h2 d (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h3
    have h4 := h3 p (List.mem_range.mpr hp)
    rw [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_exists_mem_beq] at h4
    obtain ⟨x, hx, hxe⟩ := h4.2
    have hxeq : x = (d, p) := (beq_iff_eq.mp hxe).symm
    exact ⟨h4.1, hxeq ▸ hx⟩
  have hocc_sound : ∀ u < 31, ∀ dp ∈ occList.getD u [],
      dp.1 < 34 ∧ dp.2 < (clList.getD dp.1 []).length ∧ (clList.getD dp.1 []).getD dp.2 0 / 2 = u := by
    have ho := h_occ
    unfold checkOccValid at ho
    rw [Bool.and_eq_true] at ho
    have h1 := ho.1
    rw [List.all_eq_true] at h1
    intro u hu dp hdp
    have h2 := h1 u (List.mem_range.mpr hu)
    rw [List.all_eq_true] at h2
    have h3 := h2 dp hdp
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
    exact ⟨by omega, h3.1.2, h3.2⟩

  have single_unsat : ∀ (u pat mask : Nat) (b0 : Bool) (x0 : Nat),
      u < 31 → f x0 / 2 = u →
      pat = buildPat varAt x0 (occList.getD u []) 0 →
      checkSingle u pat mask b0 = true → False := by
    intro u pat mask b0 x0 hu hfx0 hpat hchk
    let val : Nat → Bool := fun w => if w = x0 then b0 else mask.testBit (f w / 2)
    apply val_unsat val
    intro d hd
    unfold checkSingle at hchk
    rw [List.all_eq_true] at hchk
    have hd_sat := hchk d (List.mem_range.mpr (by omega))
    obtain ⟨p, hp, q, hq, hne⟩ := clauseSatFn_spec _ _ hd_sat
    unfold clauseSatFn
    rw [List.any_eq_true]
    refine ⟨p, List.mem_range.mpr hp, ?_⟩
    rw [List.any_eq_true]
    refine ⟨q, List.mem_range.mpr hq, bne_iff_ne.mpr ?_⟩
    have heval : ∀ r < (clList.getD d []).length,
        (val (varAt d r) != ((clList.getD d []).getD r 0 % 2 == 1)) = evalSingle u pat mask b0 d r := by
      intro r hr
      unfold evalSingle
      dsimp only [val]
      have hf := hvarAt_f d hd r hr
      by_cases hlu : (clList.getD d []).getD r 0 / 2 = u
      · simp only [hlu, beq_self_eq_true, ↓reduceIte, hf]
        have hmem := (hocc_all d hd r hr).2
        rw [hlu] at hmem
        let ps := occList.getD u []
        let idx := ps.idxOf (d, r)
        have hidx_lt : idx < ps.length := List.idxOf_lt_length_iff.mpr hmem
        have hget : ps.getD idx (0, 0) = (d, r) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          exact List.getElem_idxOf hidx_lt
        have htb : pat.testBit idx = decide (varAt d r = x0) := by
          rw [hpat, testBit_buildPat0 varAt x0 ps idx hidx_lt, hget]
        change ((if varAt d r = x0 then b0 else mask.testBit u) != ((clList.getD d []).getD r 0 % 2 == 1)) = ((if pat.testBit idx = true then b0 else mask.testBit u) != ((clList.getD d []).getD r 0 % 2 == 1))
        rw [htb]
        by_cases hv : varAt d r = x0 <;> simp [hv]
      · have hne_x : varAt d r ≠ x0 := fun h => hlu (by rw [← hf, h, hfx0])
        have hbeq : ((clList.getD d []).getD r 0 / 2 == u) = false := beq_false_of_ne hlu
        simp only [hne_x, ↓reduceIte, hbeq, hf]
        rfl
    dsimp only
    rw [heval p hp, heval q hq]
    exact hne

  have req_eq : ∀ r ∈ reqPairs,
      let u := r.1; let i := r.2.1; let j := r.2.2
      let ps := occList.getD u []
      varAt (ps.getD i (0, 0)).1 (ps.getD i (0, 0)).2 =
        varAt (ps.getD j (0, 0)).1 (ps.getD j (0, 0)).2 := by
    intro ⟨u, i, j⟩ hr
    have hcov := h_cover
    unfold checkReqCover at hcov
    rw [List.all_eq_true] at hcov
    have h1 := hcov (u, i, j) hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨hu, hi⟩, hj⟩, hall⟩ := h1
    let ps := occList.getD u []
    let dpi := ps.getD i (0, 0)
    let dpj := ps.getD j (0, 0)
    apply Classical.byContradiction
    intro hne
    let x0 := varAt dpi.1 dpi.2
    have hdpi_mem : dpi ∈ ps := by
      dsimp [dpi]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have hfx0 : f x0 / 2 = u := by
      have ⟨hd1, hd2, hd3⟩ := hocc_sound u hu dpi hdpi_mem
      exact (hvarAt_f dpi.1 hd1 dpi.2 hd2).trans hd3
    let pat := buildPat varAt x0 ps 0
    have hpat_lt : pat < 1 <<< ps.length := by simpa using buildPat_lt varAt x0 ps 0
    have hbi : pat.testBit i = true := by
      rw [testBit_buildPat0 varAt x0 ps i hi]
      exact decide_eq_true rfl
    have hbj : pat.testBit j = false := by
      rw [testBit_buildPat0 varAt x0 ps j hj]
      exact decide_eq_false (Ne.symm hne)
    rw [List.all_eq_true] at hall
    have h2 := hall pat (List.mem_range.mpr hpat_lt)
    have hhw : hasWitness u pat = true := by
      rw [hbi, hbj] at h2
      simpa using h2
    unfold hasWitness at hhw
    rw [List.any_eq_true] at hhw
    obtain ⟨t, ht_mem, ht_eq⟩ := hhw
    simp only [Bool.and_eq_true, beq_iff_eq] at ht_eq
    have hsw := h_single
    unfold checkAllSingle at hsw
    rw [List.all_eq_true] at hsw
    have hchk := hsw t ht_mem
    rw [ht_eq.1, ht_eq.2] at hchk
    exact single_unsat u pat t.2.2.1 t.2.2.2 x0 hu hfx0 rfl hchk

  have comb_unsat : ∀ (u1 pat1 u2 pat2 mask : Nat) (b1 b2 : Bool) (x1 x2 : Nat),
      u1 < 31 → u2 < 31 → u1 ≠ u2 → f x1 / 2 = u1 → f x2 / 2 = u2 →
      pat1 = buildPat varAt x1 (occList.getD u1 []) 0 →
      pat2 = buildPat varAt x2 (occList.getD u2 []) 0 →
      (u1, pat1, u2, pat2, mask, b1, b2) ∈ combList → False := by
    intro u1 pat1 u2 pat2 mask b1 b2 x1 x2 hu1 hu2 hu12 hfx1 hfx2 hp1 hp2 hmem_comb
    let val : Nat → Bool := fun w => if w = x1 then b1 else if w = x2 then b2 else mask.testBit (f w / 2)
    have hchk := h_comb
    unfold checkAllComb at hchk
    rw [List.all_eq_true] at hchk
    have hall := hchk _ hmem_comb
    rw [List.all_eq_true] at hall
    apply val_unsat val
    intro d hd
    have hd_sat := hall d (List.mem_range.mpr (by omega))
    obtain ⟨p, hp, q, hq, hne⟩ := clauseSatFn_spec _ _ hd_sat
    unfold clauseSatFn
    rw [List.any_eq_true]
    refine ⟨p, List.mem_range.mpr hp, ?_⟩
    rw [List.any_eq_true]
    refine ⟨q, List.mem_range.mpr hq, bne_iff_ne.mpr ?_⟩
    have heval : ∀ r < (clList.getD d []).length,
        (val (varAt d r) != ((clList.getD d []).getD r 0 % 2 == 1)) =
          evalComb u1 pat1 u2 pat2 mask b1 b2 d r := by
      intro r hr
      unfold evalComb
      dsimp only [val]
      have hf := hvarAt_f d hd r hr
      by_cases h1 : (clList.getD d []).getD r 0 / 2 = u1
      · have hne2 : varAt d r ≠ x2 := fun h => hu12 (by rw [← h1, ← hf, h, hfx2])
        simp only [h1, beq_self_eq_true, ↓reduceIte, hf, hne2]
        have hmem := (hocc_all d hd r hr).2; rw [h1] at hmem
        let ps := occList.getD u1 []
        let idx := ps.idxOf (d, r)
        have hidx_lt : idx < ps.length := List.idxOf_lt_length_iff.mpr hmem
        have hget : ps.getD idx (0, 0) = (d, r) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          exact List.getElem_idxOf hidx_lt
        have htb : pat1.testBit idx = decide (varAt d r = x1) := by
          rw [hp1, testBit_buildPat0 varAt x1 ps idx hidx_lt, hget]
        change ((if varAt d r = x1 then b1 else mask.testBit u1) != ((clList.getD d []).getD r 0 % 2 == 1)) = ((if pat1.testBit idx = true then b1 else mask.testBit u1) != ((clList.getD d []).getD r 0 % 2 == 1))
        rw [htb]
        by_cases hv : varAt d r = x1 <;> simp [hv]
      · have hne1 : varAt d r ≠ x1 := fun h => h1 (by rw [← hf, h, hfx1])
        have hbeq1 : ((clList.getD d []).getD r 0 / 2 == u1) = false := beq_false_of_ne h1
        by_cases h2 : (clList.getD d []).getD r 0 / 2 = u2
        · have hne21 : (u2 == u1) = false := beq_false_of_ne (Ne.symm hu12)
          simp only [h2, hne21, beq_self_eq_true, ↓reduceIte, hne1, hf]
          have hmem := (hocc_all d hd r hr).2; rw [h2] at hmem
          let ps := occList.getD u2 []
          let idx := ps.idxOf (d, r)
          have hidx_lt : idx < ps.length := List.idxOf_lt_length_iff.mpr hmem
          have hget : ps.getD idx (0, 0) = (d, r) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
            exact List.getElem_idxOf hidx_lt
          have htb : pat2.testBit idx = decide (varAt d r = x2) := by
            rw [hp2, testBit_buildPat0 varAt x2 ps idx hidx_lt, hget]
          change ((if varAt d r = x2 then b2 else mask.testBit u2) != ((clList.getD d []).getD r 0 % 2 == 1)) = ((if pat2.testBit idx = true then b2 else mask.testBit u2) != ((clList.getD d []).getD r 0 % 2 == 1))
          rw [htb]
          by_cases hv : varAt d r = x2 <;> simp [hv]
        · have hne2 : varAt d r ≠ x2 := fun h => h2 (by rw [← hf, h, hfx2])
          have hbeq2 : ((clList.getD d []).getD r 0 / 2 == u2) = false := beq_false_of_ne h2
          simp only [hne1, hne2, ↓reduceIte, hbeq1, hbeq2, hf]
          rfl
    dsimp only
    rw [heval p hp, heval q hq]
    exact hne

  let vOf (u idx : Nat) : Nat :=
    let dp := (occList.getD u []).getD idx (0, 0)
    varAt dp.1 dp.2
  have hvOf_f : ∀ u < 31, ∀ idx < (occList.getD u []).length, f (vOf u idx) / 2 = u := by
    intro u hu idx hidx
    let ps := occList.getD u []
    let dp := ps.getD idx (0, 0)
    have hmem : dp ∈ ps := by
      dsimp [dp]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact List.getElem_mem hidx
    have ⟨hd1, hd2, hd3⟩ := hocc_sound u hu dp hmem
    exact (hvarAt_f dp.1 hd1 dp.2 hd2).trans hd3

  have h1_02 : vOf 1 0 = vOf 1 2 := req_eq (1, 0, 2) (by decide)
  have h1_13 : vOf 1 1 = vOf 1 3 := req_eq (1, 1, 3) (by decide)
  have h2_03 : vOf 2 0 = vOf 2 3 := req_eq (2, 0, 3) (by decide)
  have h2_12 : vOf 2 1 = vOf 2 2 := req_eq (2, 1, 2) (by decide)
  have h3_03 : vOf 3 0 = vOf 3 3 := req_eq (3, 0, 3) (by decide)
  have h3_12 : vOf 3 1 = vOf 3 2 := req_eq (3, 1, 2) (by decide)
  have h3_45 : vOf 3 4 = vOf 3 5 := req_eq (3, 4, 5) (by decide)

  have hpat1 : vOf 1 0 ≠ vOf 1 1 → buildPat varAt (vOf 1 0) (occList.getD 1 []) 0 = 5 := by
    intro hne
    have hlen1 : occList.getD 1 [] = [(0, 1), (1, 1), (2, 1), (3, 1)] := by decide
    rw [hlen1]
    have e0 : varAt 0 1 = vOf 1 0 := rfl
    have e1 : varAt 1 1 = vOf 1 1 := rfl
    have e2 : varAt 2 1 = vOf 1 0 := h1_02.symm
    have e3 : varAt 3 1 = vOf 1 1 := h1_13.symm
    simp only [buildPat, e0, e1, e2, e3, beq_self_eq_true, beq_false_of_ne (Ne.symm hne)]
    decide
  have hpat2 : vOf 2 0 ≠ vOf 2 1 → buildPat varAt (vOf 2 0) (occList.getD 2 []) 0 = 9 := by
    intro hne
    have hlen2 : occList.getD 2 [] = [(0, 2), (1, 2), (2, 2), (3, 2)] := by decide
    rw [hlen2]
    have e0 : varAt 0 2 = vOf 2 0 := rfl
    have e1 : varAt 1 2 = vOf 2 1 := rfl
    have e2 : varAt 2 2 = vOf 2 1 := h2_12.symm
    have e3 : varAt 3 2 = vOf 2 0 := h2_03.symm
    simp only [buildPat, e0, e1, e2, e3, beq_self_eq_true, beq_false_of_ne (Ne.symm hne)]
    decide
  have hpat3a : vOf 3 0 ≠ vOf 3 1 → vOf 3 4 ≠ vOf 3 0 →
      buildPat varAt (vOf 3 0) (occList.getD 3 []) 0 = 9 := by
    intro h01 h40
    have hlen3 : occList.getD 3 [] = [(1, 0), (2, 0), (3, 0), (5, 2), (30, 2), (31, 0)] := by decide
    rw [hlen3]
    have e0 : varAt 1 0 = vOf 3 0 := rfl
    have e1 : varAt 2 0 = vOf 3 1 := rfl
    have e2 : varAt 3 0 = vOf 3 1 := h3_12.symm
    have e3 : varAt 5 2 = vOf 3 0 := h3_03.symm
    have e4 : varAt 30 2 = vOf 3 4 := rfl
    have e5 : varAt 31 0 = vOf 3 4 := h3_45.symm
    simp only [buildPat, e0, e1, e2, e3, e4, e5, beq_self_eq_true,
      beq_false_of_ne (Ne.symm h01), beq_false_of_ne h40]
    decide
  have hpat3b : vOf 3 0 ≠ vOf 3 1 → vOf 3 4 = vOf 3 0 →
      buildPat varAt (vOf 3 1) (occList.getD 3 []) 0 = 6 := by
    intro h01 h40
    have hlen3 : occList.getD 3 [] = [(1, 0), (2, 0), (3, 0), (5, 2), (30, 2), (31, 0)] := by decide
    rw [hlen3]
    have e0 : varAt 1 0 = vOf 3 0 := rfl
    have e1 : varAt 2 0 = vOf 3 1 := rfl
    have e2 : varAt 3 0 = vOf 3 1 := h3_12.symm
    have e3 : varAt 5 2 = vOf 3 0 := h3_03.symm
    have e4 : varAt 30 2 = vOf 3 0 := h40
    have e5 : varAt 31 0 = vOf 3 0 := h3_45.symm.trans h40
    simp only [buildPat, e0, e1, e2, e3, e4, e5, beq_self_eq_true, beq_false_of_ne h01]
    decide

  have hno12 : ¬ (vOf 1 0 ≠ vOf 1 1 ∧ vOf 2 0 ≠ vOf 2 1) := by
    rintro ⟨h1, h2⟩
    exact comb_unsat 1 5 2 9 2122188844 true false (vOf 1 0) (vOf 2 0)
      (by decide) (by decide) (by decide)
      (hvOf_f 1 (by decide) 0 (by decide)) (hvOf_f 2 (by decide) 0 (by decide))
      (hpat1 h1).symm (hpat2 h2).symm (by decide)
  have hno13 : ¬ (vOf 1 0 ≠ vOf 1 1 ∧ vOf 3 0 ≠ vOf 3 1) := by
    rintro ⟨h1, h3⟩
    by_cases h4 : vOf 3 4 = vOf 3 0
    · exact comb_unsat 1 5 3 6 2122188842 false false (vOf 1 0) (vOf 3 1)
        (by decide) (by decide) (by decide)
        (hvOf_f 1 (by decide) 0 (by decide)) (hvOf_f 3 (by decide) 1 (by decide))
        (hpat1 h1).symm (hpat3b h3 h4).symm (by decide)
    · exact comb_unsat 1 5 3 9 2122188834 false true (vOf 1 0) (vOf 3 0)
        (by decide) (by decide) (by decide)
        (hvOf_f 1 (by decide) 0 (by decide)) (hvOf_f 3 (by decide) 0 (by decide))
        (hpat1 h1).symm (hpat3a h3 h4).symm (by decide)
  have hno23 : ¬ (vOf 2 0 ≠ vOf 2 1 ∧ vOf 3 0 ≠ vOf 3 1) := by
    rintro ⟨h2, h3⟩
    by_cases h4 : vOf 3 4 = vOf 3 0
    · exact comb_unsat 2 9 3 6 2122188844 false false (vOf 2 0) (vOf 3 1)
        (by decide) (by decide) (by decide)
        (hvOf_f 2 (by decide) 0 (by decide)) (hvOf_f 3 (by decide) 1 (by decide))
        (hpat2 h2).symm (hpat3b h3 h4).symm (by decide)
    · exact comb_unsat 2 9 3 9 2122188836 false true (vOf 2 0) (vOf 3 0)
        (by decide) (by decide) (by decide)
        (hvOf_f 2 (by decide) 0 (by decide)) (hvOf_f 3 (by decide) 0 (by decide))
        (hpat2 h2).symm (hpat3a h3 h4).symm (by decide)

  have hnon_split : ∀ u < 31, u ≠ 1 → u ≠ 2 → u ≠ 3 →
      ∀ idx < (occList.getD u []).length, vOf u idx = vOf u 0 := by
    have hreach : (List.range 31).all (fun u =>
        u == 1 || u == 2 || u == 3 ||
        (List.range (occList.getD u []).length).all (fun idx =>
          idx == 0 || reqPairs.contains (u, 0, idx))) = true := by
      decide +kernel
    intro u hu h1 h2 h3 idx hidx
    rw [List.all_eq_true] at hreach
    have hu1 := hreach u (List.mem_range.mpr hu)
    have hb1 : (u == 1) = false := beq_false_of_ne h1
    have hb2 : (u == 2) = false := beq_false_of_ne h2
    have hb3 : (u == 3) = false := beq_false_of_ne h3
    simp only [hb1, hb2, hb3, Bool.false_or] at hu1
    rw [List.all_eq_true] at hu1
    have hi1 := hu1 idx (List.mem_range.mpr hidx)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_exists_mem_beq] at hi1
    rcases hi1 with rfl | ⟨t, ht_mem, ht_eq⟩
    · rfl
    · exact (req_eq (u, 0, idx) (ht_eq.symm ▸ ht_mem)).symm

  let baseReps : List Nat := nonSplitDP.map (fun dp => varAt dp.1 dp.2)
  have hbase_len : baseReps.length = 28 := by simp [baseReps, nonSplitDP]
  have hbase_mem : ∀ u < 31, u ≠ 1 → u ≠ 2 → u ≠ 3 → vOf u 0 ∈ baseReps := by
    intro u hu h1 h2 h3
    have hchk : (List.range 31).all (fun u =>
        u == 1 || u == 2 || u == 3 || nonSplitDP.contains ((occList.getD u []).getD 0 (0, 0))) = true := by
      decide +kernel
    rw [List.all_eq_true] at hchk
    have hu1 := hchk u (List.mem_range.mpr hu)
    have hb1 : (u == 1) = false := beq_false_of_ne h1
    have hb2 : (u == 2) = false := beq_false_of_ne h2
    have hb3 : (u == 3) = false := beq_false_of_ne h3
    simp only [hb1, hb2, hb3, Bool.false_or, List.contains_iff_exists_mem_beq] at hu1
    obtain ⟨t, ht_mem, ht_eq⟩ := hu1
    have hteq : t = (occList.getD u []).getD 0 (0, 0) := (beq_iff_eq.mp ht_eq).symm
    exact List.mem_map.mpr ⟨_, hteq ▸ ht_mem, rfl⟩
  have hcov_all : ∀ (extra : List Nat),
      vOf 1 0 ∈ extra → vOf 1 1 ∈ extra →
      vOf 2 0 ∈ extra → vOf 2 1 ∈ extra →
      vOf 3 0 ∈ extra → vOf 3 1 ∈ extra → vOf 3 4 ∈ extra →
      extra.length ≤ 5 → False := by
    intro extra he10 he11 he20 he21 he30 he31 he34 hexlen
    let reps := baseReps ++ extra
    have hreps_len : reps.length ≤ 33 := by simp [reps, hbase_len]; omega
    have hsurj : ∀ v < 34, ∃ i < reps.length, reps.getD i 0 = v := by
      intro v hv
      obtain ⟨c, hc, p, hp, hcv⟩ := hsq.2 v (by omega)
      obtain ⟨d, hd, hψd⟩ := hψ_surj c (by omega)
      have hlen_c : (Cp.getD c []).length = (clList.getD d []).length := by
        rw [← (hψ_spec d hd).2, hψd, List.length_map]
      have hpd : p < (clList.getD d []).length := by omega
      have hvar_eq : varAt d p = v := by dsimp [varAt]; rw [hψd]; exact hcv
      let u := (clList.getD d []).getD p 0 / 2
      have ⟨hu, hmem_occ⟩ := hocc_all d hd p hpd
      obtain ⟨idx, hidx, hdp_eq⟩ := List.getElem_of_mem hmem_occ
      have hv_eq : v = vOf u idx := by
        rw [← hvar_eq]
        dsimp [vOf]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hdp_eq]
      have hvin : v ∈ reps := by
        rw [hv_eq]
        change idx < (occList.getD u []).length at hidx
        by_cases hu1 : u = 1
        · rw [hu1] at hidx ⊢
          apply List.mem_append_right
          have hidx4 : idx < 4 := (show (occList.getD 1 []).length = 4 by decide) ▸ hidx
          have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · exact he10
          · exact he11
          · rw [← h1_02]; exact he10
          · rw [← h1_13]; exact he11
        · by_cases hu2 : u = 2
          · rw [hu2] at hidx ⊢
            apply List.mem_append_right
            have hidx4 : idx < 4 := (show (occList.getD 2 []).length = 4 by decide) ▸ hidx
            have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
            rcases hcases with rfl | rfl | rfl | rfl
            · exact he20
            · exact he21
            · rw [← h2_12]; exact he21
            · rw [← h2_03]; exact he20
          · by_cases hu3 : u = 3
            · rw [hu3] at hidx ⊢
              apply List.mem_append_right
              have hidx6 : idx < 6 := (show (occList.getD 3 []).length = 6 by decide) ▸ hidx
              have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 := by omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
              · exact he30
              · exact he31
              · rw [← h3_12]; exact he31
              · rw [← h3_03]; exact he30
              · exact he34
              · rw [← h3_45]; exact he34
            · apply List.mem_append_left
              rw [hnon_split u hu hu1 hu2 hu3 idx hidx]
              exact hbase_mem u hu hu1 hu2 hu3
      exact mem_of_in_list_or v reps hvin
    have h34_le := surj_le 34 reps.length (fun i => reps.getD i 0) hsurj
    omega

  by_cases h1 : vOf 1 0 = vOf 1 1
  · by_cases h2 : vOf 2 0 = vOf 2 1
    · exact hcov_all [vOf 1 0, vOf 2 0, vOf 3 0, vOf 3 1, vOf 3 4]
        (by simp) (by simp [h1]) (by simp) (by simp [h2]) (by simp) (by simp) (by simp) (by simp)
    · have h3 : vOf 3 0 = vOf 3 1 := Classical.byContradiction fun h3 => hno23 ⟨h2, h3⟩
      exact hcov_all [vOf 1 0, vOf 2 0, vOf 2 1, vOf 3 0, vOf 3 4]
        (by simp) (by simp [h1]) (by simp) (by simp) (by simp) (by simp [h3]) (by simp) (by simp)
  · have h2 : vOf 2 0 = vOf 2 1 := Classical.byContradiction fun h2 => hno12 ⟨h1, h2⟩
    have h3 : vOf 3 0 = vOf 3 1 := Classical.byContradiction fun h3 => hno13 ⟨h1, h3⟩
    exact hcov_all [vOf 1 0, vOf 1 1, vOf 2 0, vOf 3 0, vOf 3 4]
      (by simp) (by simp) (by simp) (by simp [h2]) (by simp) (by simp [h3]) (by simp) (by simp)

end PEqualNP.Outside.L_lib_27751

theorem PEqualNP.Outside.L_lib_27751 : (
  ¬ (∀ (Cl : List (List ℕ)),
    Cl = [[1, 2, 4], [7, 2, 4], [7, 2, 5], [6, 2, 5], [9, 10, 0], [8, 11, 6], [8, 10, 12], [13, 14, 16], [9, 11, 18], [19, 14, 16], [21, 22, 14], [20, 23, 17], [20, 22, 24], [25, 26, 28], [21, 23, 30], [31, 26, 28], [33, 34, 26], [32, 35, 29], [32, 34, 36], [37, 38, 40], [33, 35, 42], [43, 38, 40], [45, 46, 38], [44, 47, 41], [49, 50, 41], [48, 51, 38], [44, 46, 52], [53, 54, 56], [45, 47, 58], [59, 54, 56], [48, 50, 7], [6, 55, 56], [48, 50, 60], [61, 54, 57]] →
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
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 34)
  ) := by
  intro h
  exact PEqualNP.Outside.L_lib_27751.no_fold (h PEqualNP.Outside.L_lib_27751.clList rfl)
