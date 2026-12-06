import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29057_aux
def base : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 12], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 6]]
def n : ℕ := 13
def s : ℕ := 9
def t : ℕ := 12

theorem completionFalse {b : Bool} (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim


abbrev Cnf := List (List ℕ)

def litval (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) != (l % 2 == 1)

def negLit (l : ℕ) : ℕ := if l % 2 = 0 then l + 1 else l - 1

theorem negates (a : ℕ → Bool) (l : ℕ) : litval a (negLit l) = !(litval a l) := by
  unfold negLit litval
  have hp := Nat.mod_lt l (by decide : 0 < 2)
  by_cases h : l % 2 = 0
  · have hd : (l+1)/2 = l/2 := by omega
    have hm : (l+1)%2 = 1 := by omega
    rw [ite_eq_left h, hd, hm, h]
    cases a (l/2) <;> rfl
  · have hd : (l-1)/2 = l/2 := by omega
    have hm : (l-1)%2 = 0 := by omega
    have hm' : l%2 = 1 := by omega
    rw [ite_eq_right h, hd, hm, hm']
    cases a (l/2) <;> rfl

def Sat (a : ℕ → Bool) (C : List ℕ) : Prop := ∃ p∈C, litval a p = true

def falseKnown (a : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ p : ℕ, m.testBit p = true → litval a p = false

def mark (m p : ℕ) : ℕ := m ||| (1 <<< p)

theorem mark_spec (m p q : ℕ) : (mark m p).testBit q = true ↔ m.testBit q = true ∨ q = p := by
  have hs : (1 : ℕ) <<< p = 2 ^ p := by simp [Nat.shiftLeft_eq]
  simp only [mark, hs, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact Or.inl h
  · exact Or.inr h.symm

theorem mark_known {a : ℕ → Bool} {m p : ℕ} (hm : falseKnown a m)
    (hp : litval a p = false) : falseKnown a (mark m p) := by
  intro q hq
  rcases (mark_spec m p q).mp hq with hh | rfl
  · exact hm q hh
  · exact hp

theorem start_false {a : ℕ → Bool} (C : List ℕ) (h : ¬ Sat a C) :
    falseKnown a (C.foldl mark 0) := by
  have start : falseKnown a 0 := by simp [falseKnown]
  suffices H : ∀ (L : List ℕ) (m : ℕ), falseKnown a m →
      (∀ p∈L, litval a p = false) → falseKnown a (L.foldl mark m) by
    apply H C 0 start
    intro p hp
    exact completionFalse (fun htrue => h ⟨p,hp,htrue⟩)
  intro L
  induction L with
  | nil => simp
  | cons p L ih =>
    intro m hm hL
    apply ih (mark m p) (mark_known hm (hL p (by simp)))
    exact fun u hu => hL u (List.mem_cons_of_mem _ hu)

abbrev Tape := ℕ → List ℕ

def clause (F : Tape) (i : ℕ) : List ℕ := F i

def steps (F : Tape) (cut : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => false
  | [(i,_)], m => decide (i < cut) && (clause F i).all (m.testBit)
  | (i,p) :: t, m =>
    decide (i < cut) && (clause F i).all (fun l => (l == p) || m.testBit l) &&
      steps F cut t (mark m (negLit p))

theorem steps_sound (F : Tape) (cut : ℕ) (a : ℕ → Bool)
    (hF : ∀ i < cut, Sat a (clause F i)) (hints : List (ℕ × ℕ)) (m : ℕ)
    (hm : falseKnown a m) (h : steps F cut hints m = true) : False := by
  induction hints generalizing m with
  | nil => simp [steps] at h
  | cons e rest ih =>
    rcases e with ⟨i,p⟩
    cases rest with
    | nil =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1
      have hf := hm _ (List.all_eq_true.mp h.2 l hl)
      exact Bool.false_ne_true (hf.symm.trans ht)
    | cons e t =>
      simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨l,hl,ht⟩ := hF i h.1.1
      have ch := List.all_eq_true.mp h.1.2 l hl
      simp only [Bool.or_eq_true, beq_iff_eq] at ch
      rcases ch with rfl | hf
      · have hn : litval a (negLit l) = false := by rw [negates, ht]; rfl
        exact ih _ (mark_known hm hn) h.2
      · exact Bool.false_ne_true ((hm _ hf).symm.trans ht)

theorem rup (F : Tape) (a : ℕ → Bool) (cut : ℕ) (hints : List (ℕ × ℕ))
    (hF : ∀ i < cut, Sat a (clause F i)) (h : steps F cut hints ((clause F cut).foldl mark 0) = true) :
    Sat a (clause F cut) := by
  classical
  by_contra hn
  exact steps_sound F cut a hF hints _ (start_false _ hn) h


abbrev Extends (M : List (List ℕ)) :=
  ∀ v : ℕ, v < n → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card

abbrev Win (M : List (List ℕ)) :=
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)

def options (v : ℕ) : List ℕ :=
  (List.range n).filter (fun w => decide (w ≠ v ∧ w ∉ base.getD v []))

def deficient (v : ℕ) : Bool := decide (v < n ∧ (base.getD v []).toFinset.card < 3)

def assignment (pick : ℕ → ℕ) (x : ℕ) : Bool := pick (x / n) == x % n

def arcLit (v w : ℕ) : ℕ := 2 * (n * v + w)

theorem evalPos (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w) = (pick v == w) := by
  have a : (n * v + w) / n = v := by unfold n at *; omega
  have b : (n * v + w) % n = w := by unfold n at *; omega
  unfold litval arcLit assignment
  have c : 2 * (n * v + w) / 2 = n * v + w := by omega
  have d : 2 * (n * v + w) % 2 = 0 := by omega
  simp [a, b, c, d]

theorem evalNeg (pick : ℕ → ℕ) {v w : ℕ} (hw : w < n) :
    litval (assignment pick) (arcLit v w + 1) = !(pick v == w) := by
  have e : negLit (arcLit v w) = arcLit v w + 1 := by
    have h : arcLit v w % 2 = 0 := by unfold arcLit; omega
    simp [negLit, h]
  rw [← e, negates, evalPos pick hw]

theorem optionBound {v w : ℕ} (hw : w ∈ options v) : w < n :=
  List.mem_range.mp (List.mem_filter.mp hw).1

theorem existsExtra (M : List (List ℕ)) (hM : Extends M) {v : ℕ}
    (h : deficient v = true) : ∃ w ∈ options v, w ∈ M.getD v [] := by
  classical
  obtain ⟨hv, low⟩ : v < n ∧ (base.getD v []).toFinset.card < 3 := of_decide_eq_true h
  have legal := hM v hv
  by_contra missing
  have inc : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
    intro w hw
    rw [List.mem_toFinset] at hw ⊢
    by_contra noBase
    obtain ⟨lt, neq⟩ := legal.2.1 w hw
    have allowed : w ∈ options v := List.mem_filter.mpr
      ⟨List.mem_range.mpr lt, decide_eq_true ⟨neq, noBase⟩⟩
    exact missing ⟨w, allowed, hw⟩
  have big := legal.2.2
  have le := Finset.card_le_card inc
  omega

def SoundPick (M : List (List ℕ)) (pick : ℕ → ℕ) : Prop :=
  ∀ v, deficient v = true → pick v ∈ options v ∧ pick v ∈ M.getD v []

theorem chooseExtra (M : List (List ℕ)) (hM : Extends M) :
    ∃ pick : ℕ → ℕ, SoundPick M pick := by
  classical
  have all (v : ℕ) : ∃ w, deficient v = true → w ∈ options v ∧ w ∈ M.getD v [] := by
    by_cases h : deficient v = true
    · obtain ⟨w, hw, hm⟩ := existsExtra M hM h
      exact ⟨w, fun _ => ⟨hw,hm⟩⟩
    · exact ⟨0, fun e => (h e).elim⟩
  exact ⟨fun v => Classical.choose (all v), fun v => Classical.choose_spec (all v)⟩

theorem chain (M : List (List ℕ)) (P : List ℕ) (a : ℕ) (ha : a ∈ P)
    (next : ∀ v ∈ P, ∃ w ∈ P, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = a ∧ (∀ i, p i ∈ P) ∧ (∀ i, p (i+1) ∈ M.getD (p i) []) := by
  let f (x : {v : ℕ // v ∈ P}) : {v : ℕ // v ∈ P} :=
    ⟨Classical.choose (next x.val x.prop), (Classical.choose_spec (next x.val x.prop)).1⟩
  let p : ℕ → {v : ℕ // v ∈ P} := fun i => Nat.rec ⟨a,ha⟩ (fun _ x => f x) i
  refine ⟨fun i => (p i).val, rfl, fun i => (p i).prop, ?_⟩
  intro i
  exact (Classical.choose_spec (next (p i).val (p i).prop)).2

def baseHits (c v : ℕ) : Bool :=
  (base.getD v []).any (fun w => c.testBit w == c.testBit v)

def colorOK (c : ℕ) : Bool :=
  (c.testBit s && !c.testBit t) &&
    (List.range n).all (fun v => baseHits c v || deficient v)

def blocker (c : ℕ) : List ℕ :=
  (List.range n).flatMap (fun v => if baseHits c v then [] else
    ((options v).filter (fun w => c.testBit w != c.testBit v)).map (arcLit v))

theorem covering (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ) (selected : SoundPick M pick)
    {c : ℕ} (ok : colorOK c = true) (outside : ¬ Sat (assignment pick) (blocker c)) : Win M := by
  classical
  obtain ⟨starts, all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hS, hT⟩ := Bool.and_eq_true_iff.mp starts
  have step (v : ℕ) (hv : v < n) :
      ∃ w, w < n ∧ c.testBit w = c.testBit v ∧ w ∈ M.getD v [] := by
    by_cases baseYes : baseHits c v = true
    · obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp baseYes
      have edge := (hM v hv).1 w hw
      exact ⟨w, ((hM v hv).2.1 w edge).1, beq_iff_eq.mp hc, edge⟩
    · have hb : baseHits c v = false := completionFalse baseYes
      have axes := List.all_eq_true.mp all v (List.mem_range.mpr hv)
      have hd : deficient v = true := by simpa only [hb, Bool.false_or] using axes
      obtain ⟨possible, edge⟩ := selected v hd
      have lt := optionBound possible
      refine ⟨pick v, lt, ?_, edge⟩
      by_contra different
      apply outside
      refine ⟨arcLit v (pick v), ?_, ?_⟩
      · unfold blocker
        apply List.mem_flatMap.mpr
        refine ⟨v, List.mem_range.mpr hv, ?_⟩
        simp only [hb, Bool.false_eq_true, ite_false]
        exact List.mem_map.mpr ⟨pick v,
          List.mem_filter.mpr ⟨possible, bne_iff_ne.mpr different⟩, rfl⟩
      · rw [evalPos pick lt]
        exact beq_iff_eq.mpr rfl
  let P := (List.range n).filter c.testBit
  let Q := (List.range n).filter (fun v => !c.testBit v)
  have sMem : s ∈ P := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hS⟩
  have tMem : t ∈ Q := List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hT⟩
  obtain ⟨p, hP, pin, pe⟩ := chain M P s sMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, eq.trans color⟩, e⟩)
  obtain ⟨q, hQ, qin, qe⟩ := chain M Q t tMem (by
    intro v hv
    obtain ⟨hvn, color⟩ := List.mem_filter.mp hv
    obtain ⟨w, hw, eq, e⟩ := step v (List.mem_range.mp hvn)
    exact ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw, by rw [eq]; exact color⟩, e⟩)
  refine ⟨p,q,hP,hQ,fun i => ⟨pe i, qe i⟩, ?_⟩
  intro i j eq
  have h1 : c.testBit (p i) = true := (List.mem_filter.mp (pin i)).2
  have h2 : (!c.testBit (q j)) = true := (List.mem_filter.mp (qin j)).2
  rw [← eq, h1] at h2
  contradiction

abbrev Key := ℕ × ℕ × ℕ × ℕ

def keyEntry : Key → List ℕ
  | (0,v,_,_) => (options v).map (arcLit v)
  | (1,v,a,b) => [arcLit v a+1, arcLit v b+1]
  | (2,c,_,_) => blocker c
  | _ => []

def keyOK : Key → Bool
  | (0,v,_,_) => deficient v
  | (1,_,a,b) => decide (a < n ∧ b < n ∧ a ≠ b)
  | (2,c,_,_) => colorOK c
  | _ => false

theorem inputSound (M : List (List ℕ)) (hM : Extends M) (pick : ℕ → ℕ)
    (selected : SoundPick M pick) (noWin : ¬ Win M) (k : Key)
    (ok : keyOK k = true) : Sat (assignment pick) (keyEntry k) := by
  classical
  rcases k with ⟨tag,v,a,b⟩
  cases tag with
  | zero =>
    obtain ⟨p, _⟩ := selected v ok
    refine ⟨arcLit v (pick v), List.mem_map.mpr ⟨pick v,p,rfl⟩, ?_⟩
    rw [evalPos pick (optionBound p)]
    exact beq_iff_eq.mpr rfl
  | succ tag =>
    cases tag with
    | zero =>
      obtain ⟨ha,hb,diff⟩ : a < n ∧ b < n ∧ a ≠ b := of_decide_eq_true ok
      by_cases h : pick v = a
      · refine ⟨arcLit v b+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick hb, beq_eq_false_iff_ne.mpr (fun e => diff (h.symm.trans e))]
        rfl
      · refine ⟨arcLit v a+1, by simp [keyEntry], ?_⟩
        rw [evalNeg pick ha, beq_eq_false_iff_ne.mpr h]
        rfl
    | succ tag =>
      cases tag with
      | zero =>
        change Sat (assignment pick) (blocker v)
        by_contra hn
        exact noWin (covering M hM pick selected ok hn)
      | succ tag => simp [keyOK] at ok

def seedCheck (k : Key) (C : List ℕ) : Bool := keyOK k && decide (keyEntry k = C)

def replayCheck (F : Tape) (H : ℕ → List (ℕ × ℕ)) (j : ℕ) : Bool :=
  steps F j (H j) ((F j).foldl mark 0)

theorem replayChecked (M : List (List ℕ)) (hM : Extends M)
    (F : Tape) (K : ℕ → Key) (H : ℕ → List (ℕ × ℕ)) (initial root : ℕ)
    (inputs : ∀ j < initial, seedCheck (K j) (F j) = true)
    (derived : ∀ j, initial ≤ j → j ≤ root → replayCheck F H j = true)
    (last : F root = []) : Win M := by
  classical
  by_contra noWin
  obtain ⟨pick, selected⟩ := chooseExtra M hM
  have all (j : ℕ) (bound : j ≤ root) : Sat (assignment pick) (F j) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases first : j < initial
      · obtain ⟨legal, same⟩ := Bool.and_eq_true_iff.mp (inputs j first)
        rw [← of_decide_eq_true same]
        exact inputSound M hM pick selected noWin _ legal
      · exact rup F (assignment pick) j (H j) (fun i hi => ih i hi (hi.le.trans bound))
          (derived j (Nat.le_of_not_lt first) bound)
  have h := all root le_rfl
  rw [last] at h
  simp [Sat] at h


def rowsAtPart0 : Array (List ℕ) := #[
  [9, 17],
  [9, 19],
  [13, 17],
  [13, 19],
  [17, 23],
  [17, 25],
  [19, 23],
  [19, 25],
  [27, 35],
  [27, 37],
  [27, 39],
  [27, 41],
  [27, 43],
  [27, 45],
  [27, 47],
  [27, 49],
  [27, 51],
  [35, 37],
  [35, 41],
  [35, 43]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [35, 45],
  [37, 39],
  [37, 41],
  [37, 43],
  [37, 45],
  [37, 47],
  [37, 49],
  [37, 51],
  [39, 41],
  [39, 43],
  [41, 43],
  [41, 45],
  [41, 47],
  [41, 49],
  [41, 51],
  [43, 45],
  [43, 47],
  [43, 49],
  [43, 51],
  [45, 47]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [45, 49],
  [45, 51],
  [79, 81],
  [79, 83],
  [79, 91],
  [79, 93],
  [79, 95],
  [79, 97],
  [79, 99],
  [79, 101],
  [79, 103],
  [81, 83],
  [81, 93],
  [81, 95],
  [81, 97],
  [81, 99],
  [81, 101],
  [83, 91],
  [83, 103],
  [91, 93]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [91, 95],
  [91, 97],
  [91, 99],
  [91, 101],
  [93, 103],
  [95, 103],
  [97, 103],
  [99, 103],
  [101, 103],
  [105, 107],
  [105, 111],
  [105, 117],
  [107, 109],
  [107, 117],
  [107, 119],
  [107, 121],
  [107, 125],
  [107, 127],
  [109, 111],
  [111, 117]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [111, 119],
  [111, 121],
  [111, 125],
  [111, 127],
  [117, 125],
  [117, 127],
  [133, 135],
  [133, 139],
  [133, 145],
  [133, 147],
  [133, 151],
  [133, 153],
  [133, 155],
  [135, 149],
  [137, 139],
  [137, 145],
  [137, 147],
  [145, 155],
  [147, 155],
  [149, 151]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [149, 153],
  [149, 155],
  [161, 167],
  [163, 167],
  [163, 171],
  [163, 173],
  [163, 175],
  [167, 171],
  [167, 173],
  [167, 175],
  [167, 177],
  [167, 179],
  [175, 181],
  [191, 201],
  [195, 201],
  [201, 203],
  [201, 205],
  [201, 207],
  [209, 211],
  [209, 221]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [209, 229],
  [209, 231],
  [211, 215],
  [211, 219],
  [211, 223],
  [215, 221],
  [215, 229],
  [215, 231],
  [219, 221],
  [219, 229],
  [219, 231],
  [221, 223],
  [223, 229],
  [223, 231],
  [287, 289],
  [289, 297],
  [289, 301],
  [289, 303],
  [289, 311],
  [297, 305]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [299, 305],
  [305, 311],
  [106, 110, 116],
  [134, 138, 144, 146, 150, 152, 154],
  [288, 296, 298, 310],
  [34, 36, 40, 42, 44, 46, 48, 132, 154],
  [26, 36, 40, 42, 44],
  [78, 82, 92, 94, 96, 98, 100],
  [40, 42, 44, 46, 48, 78, 80, 90, 102],
  [26, 34, 36, 40, 42, 46, 48, 50],
  [26, 40, 42, 44, 46, 48, 80, 90, 102],
  [82, 92, 94, 96, 98, 100, 132, 136, 154],
  [210, 220, 228, 230, 286, 296, 300, 302, 310],
  [90, 102, 160, 162, 170, 172, 174, 176, 178],
  [34, 36, 46, 48, 50, 132, 144, 146, 148],
  [8, 12, 22, 24, 26, 36, 42, 44, 46],
  [16, 18, 26, 34, 36, 38, 46, 48, 50],
  [104, 106, 110, 162, 166, 180],
  [34, 38, 46, 48, 50, 166, 170, 172, 174],
  [162, 166, 174]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [288, 298, 310],
  [26, 36, 40, 44, 190, 194, 202, 204, 206, 208, 214, 218, 222],
  [26, 34, 36, 38, 40, 46, 48, 50, 200],
  [104, 108, 116, 118, 120, 124, 126, 288, 304],
  [47],
  [78, 80, 44, 42, 48, 90, 40],
  [154, 138, 40, 44, 36, 42],
  [155, 50, 36, 34, 48],
  [42, 44, 40, 36],
  [133],
  [144, 146, 138, 154, 36, 34, 48, 50],
  [125],
  [211, 40, 36, 44, 26, 202, 204, 206, 190, 194],
  [229, 40, 36, 44, 26, 202, 204, 206, 190, 194],
  [289, 230, 228, 210, 220],
  [223, 104, 126, 108, 116, 118, 120],
  [288, 310, 108, 116, 118, 120, 126, 104],
  [40, 208, 36, 44, 222, 214, 218, 34, 48, 50, 154],
  [19, 26, 44, 36, 42],
  [221, 214, 44, 222, 40, 36, 34, 48, 50, 154]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [288, 108, 116, 118, 120, 126, 104],
  [231, 44, 36, 222, 40, 34, 48, 50, 154],
  [45],
  [127],
  [111, 288],
  [116, 288],
  [175, 110, 104, 106],
  [166, 174, 50, 34, 38, 48],
  [95, 174, 162, 170, 172, 160, 176, 178],
  [91],
  [162, 174],
  [50, 34, 48, 174],
  [51, 102, 80],
  [48, 80, 102, 174],
  [49],
  [81],
  [103],
  [111, 40, 36, 34, 210, 228],
  [104, 40, 36, 34, 210, 228],
  [40, 78]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [41],
  [37],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 4, 9),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 8, 9),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 9, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 10),
  (1, 3, 1, 11),
  (1, 3, 2, 6),
  (1, 3, 2, 12),
  (1, 3, 6, 7)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 7, 12),
  (1, 3, 8, 12),
  (1, 3, 9, 12),
  (1, 3, 10, 12),
  (1, 3, 11, 12),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 2, 3),
  (1, 4, 3, 6)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 10),
  (1, 5, 1, 11),
  (1, 5, 1, 12),
  (1, 5, 2, 9),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 7, 12),
  (1, 5, 8, 12),
  (1, 5, 9, 10)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 6, 2, 5),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 9, 12),
  (1, 7, 4, 9),
  (1, 7, 6, 9),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 8, 0, 1),
  (1, 8, 0, 6)
]

def keysAtPart6 : Array (Key) := #[
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 1, 3),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 3, 6),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 5, 6),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 6, 7),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 11, 0, 1),
  (1, 11, 1, 5),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 12),
  (1, 11, 5, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 11, 6, 9),
  (1, 11, 9, 12),
  (2, 3989, 0, 0),
  (2, 554, 0, 0),
  (2, 3973, 0, 0),
  (2, 4028, 0, 0),
  (2, 941, 0, 0),
  (2, 4021, 0, 0),
  (2, 3980, 0, 0),
  (2, 578, 0, 0),
  (2, 3981, 0, 0),
  (2, 4020, 0, 0),
  (2, 3654, 0, 0),
  (2, 3983, 0, 0),
  (2, 963, 0, 0),
  (2, 1837, 0, 0),
  (2, 898, 0, 0),
  (2, 4052, 0, 0),
  (2, 931, 0, 0),
  (2, 555, 0, 0)
]

def keysAtPart8 : Array (Key) := #[
  (2, 4005, 0, 0),
  (2, 685, 0, 0),
  (2, 770, 0, 0),
  (2, 538, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(14, 27), (25, 37), (32, 41), (36, 43), (39, 45), (146, 0)],
  [(164, 47), (148, 102), (58, 83), (64, 93), (65, 95), (66, 97), (67, 99), (68, 101), (147, 0)],
  [(164, 47), (146, 26), (8, 35), (15, 49), (145, 132), (86, 135), (88, 145), (89, 147), (90, 151), (91, 153), (143, 0)],
  [(164, 47), (92, 133), (97, 145), (98, 147), (101, 149), (154, 0)],
  [(164, 47), (146, 26), (8, 35), (15, 49), (16, 51), (167, 155), (145, 132), (166, 138), (87, 0)],
  [(86, 135), (87, 139), (88, 145), (89, 147), (90, 151), (91, 153), (92, 155), (143, 0)],
  [(164, 47), (169, 133), (154, 148), (93, 135), (99, 151), (100, 153), (143, 0)],
  [(76, 107), (82, 111), (84, 117), (142, 0)],
  [(118, 209), (122, 215), (123, 219), (124, 223), (161, 0)],
  [(120, 209), (126, 215), (129, 219), (132, 223), (161, 0)],
  [(134, 287), (135, 297), (136, 301), (137, 303), (138, 311), (152, 0)],
  [(171, 125), (124, 211), (131, 221), (132, 229), (133, 231), (174, 289), (163, 304), (139, 297), (140, 299), (141, 311), (144, 0)],
  [(171, 125), (160, 298), (163, 304), (140, 0)],
  [(164, 47), (168, 42), (12, 27), (29, 39), (162, 200), (113, 191), (114, 195), (115, 203), (116, 205), (117, 207), (161, 0)],
  [(164, 47), (1, 9), (3, 13), (6, 23), (7, 25), (155, 0)],
  [(119, 209), (128, 219), (177, 0)],
  [(171, 125), (176, 310), (163, 304), (141, 0)],
  [(121, 209), (127, 215), (130, 219), (177, 0)],
  [(164, 47), (13, 27), (20, 35), (24, 37), (31, 41), (35, 43), (40, 49), (41, 51), (149, 0)],
  [(77, 107), (83, 111), (85, 117), (142, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(183, 127), (70, 105), (78, 109), (79, 117), (80, 119), (81, 121), (180, 0)],
  [(183, 127), (184, 111), (142, 106), (69, 105), (72, 109), (74, 119), (75, 121), (180, 0)],
  [(106, 163), (109, 167), (112, 181), (157, 0)],
  [(164, 47), (159, 162), (104, 171), (105, 173), (158, 0)],
  [(60, 91), (65, 103), (153, 0)],
  [(44, 79), (57, 83), (59, 93), (60, 95), (61, 97), (62, 99), (63, 101), (147, 0)],
  [(189, 91), (159, 166), (102, 161), (107, 171), (108, 173), (110, 177), (111, 179), (153, 102), (188, 95), (50, 79), (58, 83), (64, 93), (66, 97), (67, 99), (68, 101), (147, 0)],
  [(182, 45), (190, 162), (103, 167), (187, 38), (10, 27), (21, 37), (28, 41), (29, 43), (146, 0)],
  [(182, 45), (16, 27), (27, 37), (34, 41), (38, 43), (146, 0)],
  [(182, 45), (192, 51), (191, 34), (8, 27), (17, 37), (18, 41), (19, 43), (146, 0)],
  [(182, 45), (15, 27), (26, 37), (33, 41), (37, 43), (146, 0)],
  [(42, 79), (51, 83), (52, 93), (53, 95), (54, 97), (55, 99), (56, 101), (147, 0)],
  [(50, 79), (58, 83), (64, 93), (65, 95), (66, 97), (67, 99), (68, 101), (147, 0)],
  [(182, 45), (183, 127), (194, 49), (195, 81), (196, 103), (70, 105), (78, 109), (79, 117), (80, 119), (81, 121), (184, 288), (192, 51), (175, 223), (134, 287), (135, 297), (136, 301), (137, 303), (138, 311), (167, 155), (181, 231), (152, 220), (125, 215), (179, 0)],
  [(182, 45), (183, 127), (194, 49), (195, 81), (196, 103), (197, 111), (192, 51), (193, 174), (167, 155), (186, 106), (72, 109), (73, 117), (74, 119), (75, 121), (185, 288), (175, 223), (134, 287), (135, 297), (136, 301), (137, 303), (138, 311), (181, 231), (152, 220), (125, 215), (179, 0)],
  [(164, 47), (182, 45), (189, 91), (194, 49), (195, 81), (196, 103), (165, 42), (192, 51), (12, 27), (19, 35), (23, 37), (29, 39), (162, 200), (113, 191), (114, 195), (115, 203), (116, 205), (117, 207), (172, 211), (173, 229), (197, 111), (198, 104), (69, 107), (71, 117), (142, 0)],
  [(164, 47), (182, 45), (194, 49), (11, 27), (18, 35), (22, 37), (28, 39), (30, 43), (34, 51), (178, 19), (156, 16), (0, 9), (2, 13), (4, 23), (5, 25), (155, 0)],
  [(164, 47), (182, 45), (189, 91), (194, 49), (195, 81), (196, 103), (200, 41), (9, 27), (23, 43), (150, 0)],
  [(169, 133), (182, 45), (194, 49), (195, 81), (196, 103), (200, 41), (201, 37), (192, 51), (199, 78), (168, 42), (43, 83), (45, 93), (46, 95), (47, 97), (48, 99), (49, 101), (19, 35), (167, 155), (151, 136), (94, 139), (95, 145), (96, 147), (170, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 184 then hintsAtPart0[i-164]?.getD [] else hintsAtPart1[i-184]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (164+i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk0 : (List.range' 0 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk16 : (List.range' 16 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk32 : (List.range' 32 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk48 : (List.range' 48 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk64 : (List.range' 64 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk80 : (List.range' 80 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk96 : (List.range' 96 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk112 : (List.range' 112 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk128 : (List.range' 128 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk144 : (List.range' 144 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk160 : (List.range' 160 4).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 164) : testSeed i = true := by
  have partition : List.range 164 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 4) := by decide +kernel
  have all : (List.range 164).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk36 : (List.range' 36 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 39) : testRup i = true := by
  have partition : List.range 39 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 3) := by decide +kernel
  have all : (List.range 39).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 164 202 allSeeds
  · intro j lo hi
    have check := allRup (j-164) (by omega)
    have e : 164+(j-164) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29057_aux

theorem PEqualNP.Outside.L_lib_29057 :
    let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 12], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [5, 6]]
    ∀ M : List (List ℕ), M.length = 13 →
      (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29057_aux.verified M hM
