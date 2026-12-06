import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29960_aux
def base : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 11], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [4, 5], [5, 12], [5, 6], [0, 6]]
def n : ℕ := 14
def s : ℕ := 6
def t : ℕ := 8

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
  [5, 19],
  [7, 17],
  [7, 19],
  [9, 19],
  [13, 17],
  [13, 19],
  [17, 23],
  [17, 25],
  [19, 21],
  [19, 23],
  [19, 25],
  [29, 37],
  [29, 39],
  [29, 43],
  [29, 45],
  [29, 47],
  [29, 49],
  [29, 51],
  [29, 53],
  [29, 55]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [37, 39],
  [37, 43],
  [37, 45],
  [37, 49],
  [37, 55],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 51],
  [39, 55],
  [41, 43],
  [41, 45],
  [43, 45],
  [43, 47],
  [43, 49],
  [43, 51],
  [43, 53],
  [43, 55],
  [45, 47]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [45, 49],
  [45, 51],
  [45, 53],
  [45, 55],
  [47, 49],
  [47, 55],
  [49, 51],
  [49, 55],
  [51, 55],
  [53, 55],
  [57, 59],
  [57, 69],
  [57, 79],
  [57, 81],
  [59, 67],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 77],
  [59, 83]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [67, 69],
  [67, 79],
  [67, 81],
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 77],
  [69, 83],
  [71, 79],
  [71, 81],
  [73, 79],
  [73, 81],
  [75, 79],
  [75, 81],
  [77, 79],
  [77, 81],
  [79, 83],
  [81, 83],
  [85, 87],
  [85, 89]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [85, 97],
  [85, 99],
  [85, 101],
  [85, 103],
  [85, 107],
  [85, 109],
  [87, 89],
  [87, 95],
  [87, 99],
  [87, 101],
  [87, 111],
  [89, 95],
  [89, 97],
  [89, 99],
  [89, 103],
  [89, 107],
  [89, 109],
  [89, 111],
  [95, 97],
  [95, 99]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [95, 101],
  [95, 103],
  [95, 107],
  [95, 109],
  [97, 99],
  [97, 101],
  [97, 111],
  [99, 101],
  [99, 103],
  [99, 107],
  [99, 109],
  [99, 111],
  [101, 103],
  [101, 107],
  [101, 109],
  [101, 111],
  [103, 111],
  [107, 111],
  [109, 111],
  [113, 115]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [113, 119],
  [113, 125],
  [113, 133],
  [113, 137],
  [115, 119],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 133],
  [115, 139],
  [119, 125],
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 133],
  [119, 137],
  [119, 139],
  [125, 127],
  [125, 129],
  [125, 131]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [125, 133],
  [125, 139],
  [127, 133],
  [127, 137],
  [129, 137],
  [131, 133],
  [131, 137],
  [131, 139],
  [133, 137],
  [133, 139],
  [137, 139],
  [141, 143],
  [141, 149],
  [141, 159],
  [141, 163],
  [141, 165],
  [143, 145],
  [143, 149],
  [143, 155],
  [143, 163]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [143, 165],
  [149, 155],
  [149, 159],
  [155, 163],
  [155, 165],
  [159, 163],
  [159, 165],
  [201, 203],
  [201, 205],
  [201, 207],
  [201, 215],
  [201, 217],
  [201, 223],
  [203, 205],
  [203, 215],
  [203, 219],
  [203, 221],
  [205, 207],
  [205, 215],
  [205, 217]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [205, 223],
  [207, 215],
  [207, 219],
  [207, 221],
  [215, 217],
  [215, 219],
  [215, 221],
  [215, 223],
  [217, 219],
  [217, 221],
  [219, 223],
  [221, 223],
  [259, 265],
  [259, 275],
  [259, 277],
  [261, 265],
  [261, 275],
  [261, 277],
  [263, 265],
  [265, 267]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [265, 269],
  [265, 273],
  [265, 275],
  [265, 277],
  [265, 279],
  [269, 275],
  [269, 277],
  [273, 277],
  [275, 277],
  [281, 283],
  [281, 293],
  [281, 303],
  [281, 305],
  [283, 285],
  [283, 295],
  [283, 297],
  [283, 307],
  [285, 293],
  [285, 303],
  [285, 305]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [293, 295],
  [293, 297],
  [293, 305],
  [293, 307],
  [295, 303],
  [295, 305],
  [297, 303],
  [297, 305],
  [299, 307],
  [303, 307],
  [305, 307],
  [309, 311],
  [309, 315],
  [309, 321],
  [309, 329],
  [311, 323],
  [311, 325],
  [311, 327],
  [311, 335],
  [315, 323]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [315, 327],
  [315, 335],
  [321, 323],
  [321, 325],
  [321, 327],
  [321, 335],
  [323, 329],
  [327, 329],
  [327, 335],
  [329, 335],
  [337, 339],
  [337, 343],
  [337, 357],
  [339, 343],
  [339, 351],
  [339, 355],
  [339, 357],
  [339, 363],
  [343, 351],
  [343, 355]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [343, 357],
  [343, 363],
  [351, 357],
  [355, 357],
  [357, 363],
  [367, 369],
  [367, 373],
  [367, 379],
  [367, 383],
  [367, 387],
  [367, 389],
  [114, 118, 124, 132, 136, 138],
  [310, 314, 320, 328, 334],
  [58, 68, 78, 80],
  [36, 42, 44, 46, 48, 112, 114, 124, 136, 138],
  [28, 42, 44, 46, 86, 94, 96, 106, 108, 110],
  [16, 18, 28, 36, 38, 40, 48, 50, 52, 54],
  [6, 12, 22, 24, 84, 88, 94, 100, 102, 110],
  [28, 38, 42, 44, 48, 54],
  [56, 66, 70, 72, 74, 76, 82, 264, 274, 276]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [310, 314, 320, 326, 328],
  [114, 118, 124, 130, 132, 136],
  [28, 38, 42, 44, 46, 54, 86, 96, 106, 108],
  [280, 284, 294, 296, 302, 306],
  [338, 342, 356],
  [88, 98, 100, 106, 108, 336, 338, 342, 354, 362],
  [84, 88, 94, 98, 100, 110],
  [38, 42, 44, 46, 48, 140, 142, 148, 162, 164],
  [280, 284, 294, 296, 306],
  [36, 38, 42, 44, 46, 48, 50, 52, 54, 366],
  [36, 38, 44, 48, 50, 52, 140, 142, 154, 158],
  [28, 38, 42, 44, 48, 142, 148, 158, 162, 164],
  [36, 44, 46, 48, 50, 308, 310, 320, 322, 334],
  [36, 44, 46, 48, 50, 52, 336, 338, 350, 362],
  [44, 46, 48, 280, 282, 292, 294, 302, 304, 306],
  [200, 202, 204, 218, 220, 258, 260, 268, 274, 276, 336, 350, 354, 356, 362],
  [112, 118, 126, 128, 130, 132, 138, 260, 264, 276],
  [258, 260, 264, 272, 274, 308, 322, 324, 326, 334],
  [42, 44, 46, 84, 86, 94, 96, 106, 108, 110],
  [200, 202, 206, 214, 216, 222, 372, 378, 386, 388]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [28, 36, 38, 40, 42, 48, 50, 52, 54, 214],
  [200, 202, 204, 216, 218, 258, 260, 268, 272, 274, 308, 320, 322, 326, 334],
  [28, 42, 44, 46, 48, 282, 292, 302, 304, 306],
  [12, 24, 28, 36, 38, 44, 46, 48, 50, 54],
  [202, 206, 214, 216, 222, 368, 372, 378, 386, 388],
  [28, 42, 44, 48, 54, 282, 292, 298, 302, 304],
  [140, 144, 148, 154, 162, 164, 202, 206, 214, 216],
  [4, 6, 8, 16, 20, 22, 24, 258, 260, 266, 268, 272, 274, 276, 336, 354, 362],
  [200, 202, 204, 206, 216, 218, 220, 222, 258, 260, 262, 268, 272, 274, 276, 278, 378, 382],
  [84, 94, 96, 98, 102, 106, 108, 110, 200, 202, 258, 268],
  [112, 126, 128, 130, 132, 138, 258, 260, 264, 276],
  [88, 100, 102, 112, 114, 118, 124, 126, 136, 138],
  [200, 204, 214, 218, 220, 336, 342, 350, 356, 362],
  [71],
  [335],
  [277, 308, 322, 324, 326],
  [215, 260, 308, 258, 320, 268, 272, 274, 326, 322],
  [342, 356, 204, 200, 218, 220, 214],
  [45, 214],
  [47]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [79, 264, 274, 276],
  [69, 264, 276, 274],
  [357, 88, 100, 108, 98, 106],
  [343, 50, 44, 48, 36, 52],
  [357, 50, 44, 48, 36, 52],
  [207, 342, 356],
  [165, 38, 48, 44, 52, 36, 50],
  [159, 142, 48, 44, 38, 164, 42, 140],
  [142, 140, 48, 44, 38, 42, 52, 36, 50],
  [203, 356, 342],
  [214, 140, 356, 164, 342, 148, 162, 144, 154],
  [265, 204, 356, 220, 350, 202, 362, 336, 200, 218, 354],
  [81, 276, 274, 264],
  [276, 274, 264],
  [309],
  [277, 326, 215, 322, 320],
  [327],
  [37],
  [51],
  [140, 214, 48, 44, 38, 42, 52]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [141, 28, 48, 44, 38, 42],
  [323],
  [302, 282, 306, 42, 48, 44, 28, 292, 296],
  [303],
  [280, 294, 44, 48, 306, 296],
  [132, 124, 130, 118, 264, 276, 260, 136],
  [124, 118, 88, 102, 100, 136, 130, 264, 276, 260],
  [118, 136, 130, 264, 276, 88, 102, 100, 260],
  [136, 130, 48, 44, 42, 264, 276, 88, 102, 100, 260],
  [130, 102, 264, 276, 48, 44, 42, 88, 260, 100],
  [102, 88, 100, 264, 276, 48, 44, 42, 260],
  [88, 100, 264, 276, 48, 44, 42, 260],
  [89, 42, 44, 48],
  [101, 42, 44, 48],
  [276, 264, 48, 44, 42],
  [325, 44, 48],
  [131, 102, 88, 100],
  [118, 102, 276, 88, 264, 100],
  [102, 88, 276, 264, 100],
  [88, 100, 276, 264]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [280, 304, 44, 294, 306, 48],
  [17, 28, 38, 44, 48, 54],
  [43],
  [28, 38, 44, 48],
  [215, 382, 274, 260, 378, 276, 262, 268, 272, 258, 278],
  [205, 378, 388, 372, 386, 368],
  [223, 342, 356],
  [38, 44, 48],
  [307, 44, 48],
  [283, 44, 48],
  [304, 44, 48],
  [44, 48],
  [89, 258, 202, 200, 268],
  [276, 264, 202, 200],
  [277, 215],
  [101, 200, 202, 258, 268],
  [339, 200, 220, 265, 202, 218, 204],
  [356, 200, 220, 265, 202, 204, 218],
  [16, 48],
  [111, 357]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [109, 12, 6, 22, 24],
  [85, 357],
  [98, 88, 100, 357, 108],
  [48],
  [99],
  [95],
  [111],
  [87],
  [97],
  [85],
  [107],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 9),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 4, 9),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 10),
  (1, 1, 4, 13),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 8, 9)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 9, 10),
  (1, 1, 9, 13),
  (1, 1, 10, 11),
  (1, 1, 10, 13),
  (1, 1, 11, 13),
  (1, 1, 12, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 11),
  (1, 2, 0, 12),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 5, 6),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 13),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 11, 13),
  (1, 2, 12, 13),
  (1, 3, 0, 1),
  (1, 3, 0, 2)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 13),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 9),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 5, 6),
  (1, 3, 5, 7)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 13),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 9, 13),
  (1, 3, 11, 13),
  (1, 3, 12, 13),
  (1, 4, 0, 1)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 10),
  (1, 4, 0, 12),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 13),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 6, 10),
  (1, 4, 6, 13),
  (1, 4, 7, 10),
  (1, 4, 7, 12),
  (1, 4, 8, 12),
  (1, 4, 9, 10),
  (1, 4, 9, 12),
  (1, 4, 9, 13),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 12, 13),
  (1, 5, 0, 1),
  (1, 5, 0, 4),
  (1, 5, 0, 9),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 1, 12),
  (1, 5, 4, 7),
  (1, 5, 4, 9),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 7, 2, 3),
  (1, 7, 2, 4),
  (1, 7, 2, 5),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 13),
  (1, 7, 3, 4),
  (1, 7, 3, 9),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 4, 5),
  (1, 7, 4, 9),
  (1, 7, 4, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 4, 13),
  (1, 7, 5, 9),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 11, 13),
  (1, 7, 12, 13),
  (1, 9, 3, 6),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 4, 6),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 5, 6),
  (1, 9, 6, 7)
]

def keysAtPart10 : Array (Key) := #[
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 10, 12),
  (1, 9, 11, 12),
  (1, 10, 0, 1),
  (1, 10, 0, 6),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 1, 2),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 1, 13),
  (1, 10, 2, 6),
  (1, 10, 2, 11),
  (1, 10, 2, 12)
]

def keysAtPart11 : Array (Key) := #[
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 9, 13),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 11, 0, 1),
  (1, 11, 0, 3),
  (1, 11, 0, 6),
  (1, 11, 0, 10),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 13),
  (1, 11, 3, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 11, 3, 9),
  (1, 11, 3, 13),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 9),
  (1, 11, 6, 13),
  (1, 11, 7, 10),
  (1, 11, 9, 10),
  (1, 11, 9, 13),
  (1, 11, 10, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 10),
  (1, 12, 1, 3),
  (1, 12, 1, 7),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 13),
  (1, 12, 3, 7),
  (1, 12, 3, 9)
]

def keysAtPart13 : Array (Key) := #[
  (1, 12, 3, 10),
  (1, 12, 3, 13),
  (1, 12, 7, 10),
  (1, 12, 9, 10),
  (1, 12, 10, 13),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 7),
  (1, 13, 1, 9),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (2, 15466, 0, 0),
  (2, 13418, 0, 0),
  (2, 6234, 0, 0),
  (2, 14435, 0, 0),
  (2, 15474, 0, 0),
  (2, 15485, 0, 0),
  (2, 6346, 0, 0),
  (2, 6738, 0, 0),
  (2, 6214, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 5738, 0, 0),
  (2, 7786, 0, 0),
  (2, 7250, 0, 0),
  (2, 5706, 0, 0),
  (2, 1130, 0, 0),
  (2, 8811, 0, 0),
  (2, 6730, 0, 0),
  (2, 14419, 0, 0),
  (2, 7754, 0, 0),
  (2, 67, 0, 0),
  (2, 8899, 0, 0),
  (2, 14930, 0, 0),
  (2, 12515, 0, 0),
  (2, 8419, 0, 0),
  (2, 14579, 0, 0),
  (2, 9953, 0, 0),
  (2, 4182, 0, 0),
  (2, 3166, 0, 0),
  (2, 15475, 0, 0),
  (2, 6353, 0, 0)
]

def keysAtPart15 : Array (Key) := #[
  (2, 15613, 0, 0),
  (2, 13025, 0, 0),
  (2, 14450, 0, 0),
  (2, 4290, 0, 0),
  (2, 6357, 0, 0),
  (2, 6770, 0, 0),
  (2, 14549, 0, 0),
  (2, 8801, 0, 0),
  (2, 705, 0, 0),
  (2, 16113, 0, 0),
  (2, 4190, 0, 0),
  (2, 14571, 0, 0),
  (2, 9449, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(55, 59), (63, 69), (68, 79), (69, 81), (273, 0)],
  [(238, 311), (241, 315), (245, 321), (248, 327), (249, 329), (280, 0)],
  [(314, 335), (194, 259), (197, 261), (203, 265), (207, 273), (208, 275), (297, 0)],
  [(314, 335), (170, 201), (174, 203), (178, 205), (184, 217), (185, 219), (301, 0)],
  [(284, 338), (250, 337), (254, 351), (257, 363), (312, 0)],
  [(14, 29), (22, 37), (26, 39), (32, 41), (33, 43), (40, 49), (41, 51), (42, 53), (43, 55), (300, 0)],
  [(15, 29), (27, 39), (34, 43), (39, 45), (44, 49), (45, 55), (278, 0)],
  [(313, 71), (52, 57), (61, 67), (70, 73), (72, 75), (74, 77), (76, 83), (279, 0)],
  [(313, 71), (51, 57), (60, 67), (64, 73), (65, 75), (66, 77), (67, 83), (279, 0)],
  [(252, 337), (256, 339), (260, 343), (263, 355), (264, 363), (285, 0)],
  [(319, 47), (251, 337), (253, 339), (258, 351), (261, 363), (293, 0)],
  [(319, 47), (252, 337), (256, 339), (262, 351), (264, 363), (293, 0)],
  [(169, 201), (177, 205), (181, 215), (182, 219), (183, 221), (317, 0)],
  [(155, 141), (160, 143), (164, 155), (166, 159), (290, 0)],
  [(319, 47), (162, 149), (165, 163), (287, 0)],
  [(319, 47), (326, 165), (327, 159), (290, 154), (161, 149), (163, 163), (287, 0)],
  [(167, 201), (173, 205), (174, 215), (175, 219), (176, 221), (317, 0)],
  [(284, 338), (325, 207), (329, 203), (250, 337), (254, 351), (257, 363), (306, 216), (171, 201), (179, 205), (188, 219), (189, 221), (312, 0)],
  [(192, 259), (195, 261), (200, 269), (202, 275), (203, 277), (295, 0)],
  [(313, 71), (53, 57), (62, 67), (71, 73), (73, 75), (75, 77), (77, 83), (279, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(313, 71), (320, 79), (321, 69), (332, 81), (273, 58), (50, 57), (54, 67), (56, 73), (57, 75), (58, 77), (59, 83), (279, 0)],
  [(314, 335), (231, 311), (232, 315), (233, 321), (234, 329), (272, 0)],
  [(334, 309), (194, 259), (197, 261), (206, 269), (207, 273), (208, 275), (316, 0)],
  [(314, 335), (237, 311), (240, 315), (244, 321), (247, 329), (272, 0)],
  [(11, 29), (20, 39), (21, 43), (22, 45), (23, 49), (24, 55), (278, 0)],
  [(17, 29), (29, 39), (36, 43), (41, 45), (46, 49), (48, 55), (278, 0)],
  [(337, 37), (338, 51), (323, 343), (324, 357), (326, 165), (328, 142), (156, 145), (157, 149), (158, 155), (159, 163), (330, 0)],
  [(151, 143), (152, 149), (153, 159), (154, 163), (155, 165), (291, 0)],
  [(314, 335), (235, 311), (239, 315), (242, 321), (246, 329), (272, 0)],
  [(319, 47), (302, 304), (212, 281), (219, 285), (225, 295), (283, 0)],
  [(211, 281), (218, 285), (224, 295), (226, 297), (229, 307), (288, 0)],
  [(319, 47), (343, 303), (288, 284), (213, 283), (217, 293), (219, 305), (294, 0)],
  [(281, 114), (119, 113), (125, 127), (126, 129), (129, 139), (296, 0)],
  [(345, 132), (122, 113), (128, 115), (142, 127), (149, 139), (311, 0)],
  [(346, 124), (121, 113), (137, 127), (138, 129), (140, 133), (141, 139), (296, 0)],
  [(319, 47), (337, 37), (347, 118), (120, 113), (124, 115), (130, 125), (136, 139), (274, 0)],
  [(348, 136), (123, 113), (135, 119), (143, 127), (144, 129), (148, 133), (150, 139), (296, 0)],
  [(349, 130), (127, 115), (133, 119), (139, 125), (145, 133), (146, 137), (147, 139), (271, 0)],
  [(350, 102), (83, 85), (101, 95), (108, 99), (116, 111), (286, 0)],
  [(319, 47), (79, 85), (86, 87), (91, 95), (92, 97), (95, 107), (96, 109), (97, 111), (298, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(319, 47), (82, 85), (89, 87), (100, 95), (105, 97), (113, 107), (114, 109), (115, 111), (298, 0)],
  [(333, 274), (352, 89), (353, 101), (196, 261), (351, 0)],
  [(314, 335), (319, 47), (334, 309), (337, 37), (338, 51), (341, 323), (236, 311), (243, 321), (292, 0)],
  [(127, 115), (133, 119), (139, 125), (145, 133), (146, 137), (147, 139), (271, 0)],
  [(333, 274), (356, 131), (196, 261), (347, 136), (123, 113), (143, 127), (144, 129), (148, 133), (150, 139), (296, 0)],
  [(333, 274), (356, 131), (357, 118), (193, 259), (196, 261), (120, 113), (131, 127), (132, 129), (134, 133), (136, 139), (310, 0)],
  [(358, 102), (83, 85), (101, 95), (108, 99), (116, 111), (286, 0)],
  [(319, 47), (343, 303), (344, 296), (215, 283), (221, 293), (294, 0)],
  [(319, 47), (337, 37), (338, 51), (4, 13), (7, 25), (303, 0)],
  [(319, 47), (337, 37), (338, 51), (13, 29), (25, 39), (31, 41), (33, 45), (35, 49), (37, 53), (38, 55), (361, 17), (276, 18), (5, 13), (10, 25), (303, 0)],
  [(334, 309), (336, 327), (337, 37), (338, 51), (341, 323), (362, 43), (355, 325), (278, 54), (340, 141), (315, 277), (49, 53), (354, 264), (323, 343), (324, 357), (339, 214), (192, 259), (195, 261), (200, 269), (202, 275), (284, 338), (329, 203), (170, 201), (178, 205), (185, 219), (186, 221), (250, 337), (254, 351), (255, 355), (257, 363), (295, 0)],
  [(170, 201), (174, 203), (178, 205), (181, 207), (184, 217), (185, 219), (186, 221), (187, 223), (308, 0)],
  [(168, 201), (173, 203), (177, 207), (178, 215), (179, 217), (180, 223), (299, 0)],
  [(172, 201), (180, 205), (187, 215), (190, 219), (191, 221), (317, 0)],
  [(319, 47), (334, 309), (336, 327), (337, 37), (338, 51), (341, 323), (362, 43), (355, 325), (363, 28), (315, 277), (18, 53), (19, 55), (354, 264), (323, 343), (324, 357), (289, 366), (192, 259), (195, 261), (198, 263), (200, 269), (201, 273), (202, 275), (204, 279), (284, 338), (325, 207), (329, 203), (366, 223), (265, 369), (266, 373), (267, 379), (268, 383), (269, 387), (270, 389), (250, 337), (254, 351), (255, 355), (257, 363), (364, 215), (365, 205), (304, 216), (171, 201), (188, 219), (189, 221), (295, 0)],
  [(343, 303), (362, 43), (216, 283), (223, 293), (228, 299), (230, 305), (367, 38), (12, 29), (30, 55), (305, 0)],
  [(343, 303), (209, 281), (213, 285), (214, 295), (215, 297), (216, 307), (283, 0)],
  [(319, 47), (343, 303), (362, 43), (367, 38), (368, 307), (369, 283), (12, 29), (302, 292), (210, 281), (220, 295), (360, 0)],
  [(343, 303), (362, 43), (367, 38), (368, 307), (369, 283), (370, 304), (12, 29), (222, 293), (227, 297), (342, 0)],
  [(79, 85), (91, 95), (92, 97), (93, 99), (94, 103), (95, 107), (96, 109), (97, 111), (309, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(333, 274), (193, 259), (205, 269), (372, 89), (359, 100), (82, 85), (100, 95), (105, 97), (107, 99), (112, 103), (113, 107), (114, 109), (115, 111), (309, 0)],
  [(334, 309), (336, 327), (341, 323), (315, 324), (335, 320), (243, 0)],
  [(82, 85), (100, 95), (105, 97), (107, 99), (112, 103), (113, 107), (114, 109), (115, 111), (309, 0)],
  [(250, 337), (254, 351), (255, 355), (256, 357), (257, 363), (331, 0)],
  [(192, 259), (195, 261), (200, 269), (202, 275), (203, 277), (376, 339), (284, 342), (251, 337), (258, 351), (259, 355), (261, 363), (295, 0)],
  [(337, 37), (338, 51), (371, 44), (14, 29), (26, 39), (32, 41), (42, 53), (43, 55), (318, 214), (276, 18), (170, 201), (174, 203), (178, 205), (185, 219), (186, 221), (374, 277), (0, 5), (2, 7), (3, 9), (8, 21), (9, 23), (10, 25), (373, 264), (192, 259), (195, 261), (199, 267), (200, 269), (201, 273), (202, 275), (377, 356), (252, 337), (263, 355), (264, 363), (307, 0)],
  [(97, 89), (111, 99), (115, 101), (117, 107), (118, 109), (322, 0)],
  [(85, 85), (96, 89), (103, 95), (110, 99), (114, 101), (118, 111), (286, 0)],
  [(79, 89), (81, 99), (82, 101), (84, 107), (85, 109), (322, 0)],
  [(379, 111), (381, 85), (322, 106), (286, 94), (102, 0)],
  [(371, 44), (378, 16), (318, 214), (1, 7), (4, 13), (6, 23), (7, 25), (170, 201), (174, 203), (178, 205), (185, 219), (186, 221), (374, 277), (380, 109), (373, 264), (192, 259), (200, 269), (377, 356), (372, 89), (375, 101), (379, 111), (381, 85), (382, 98), (99, 95), (108, 103), (277, 0)],
  [(319, 47), (362, 43), (383, 48), (81, 85), (88, 87), (99, 95), (104, 97), (109, 107), (110, 109), (111, 111), (40, 45), (298, 0)],
  [(319, 47), (362, 43), (383, 48), (87, 87), (98, 97), (102, 107), (103, 109), (16, 29), (28, 39), (40, 45), (47, 55), (282, 0)],
  [(319, 47), (362, 43), (383, 48), (90, 87), (106, 97), (117, 107), (118, 109), (16, 29), (28, 39), (40, 45), (47, 55), (282, 0)],
  [(384, 99), (385, 95), (386, 111), (78, 85), (86, 89), (89, 101), (286, 0)],
  [(384, 99), (385, 95), (386, 111), (80, 85), (92, 89), (105, 101), (286, 0)],
  [(319, 47), (362, 43), (383, 48), (385, 95), (386, 111), (387, 87), (388, 97), (84, 107), (85, 109), (16, 29), (40, 45), (275, 0)],
  [(384, 99), (385, 95), (386, 111), (389, 85), (95, 89), (113, 101), (286, 0)],
  [(319, 47), (362, 43), (383, 48), (384, 99), (385, 95), (386, 111), (387, 87), (388, 97), (389, 85), (390, 107), (16, 29), (40, 45), (275, 108), (96, 89), (114, 101), (286, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 353 then (if i < 333 then hintsAtPart0[i-313]?.getD [] else hintsAtPart1[i-333]?.getD []) else (if i < 373 then hintsAtPart2[i-353]?.getD [] else hintsAtPart3[i-373]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (313+i)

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
theorem allSeedsChunk160 : (List.range' 160 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk176 : (List.range' 176 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk192 : (List.range' 192 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk208 : (List.range' 208 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk224 : (List.range' 224 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk240 : (List.range' 240 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk256 : (List.range' 256 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk272 : (List.range' 272 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk288 : (List.range' 288 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk304 : (List.range' 304 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 313) : testSeed i = true := by
  have partition : List.range 313 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 9) := by decide +kernel
  have all : (List.range 313).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304]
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
theorem allRupChunk36 : (List.range' 36 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk48 : (List.range' 48 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk60 : (List.range' 60 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk72 : (List.range' 72 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 79) : testRup i = true := by
  have partition : List.range 79 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 7) := by decide +kernel
  have all : (List.range 79).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 313 391 allSeeds
  · intro j lo hi
    have check := allRup (j-313) (by omega)
    have e : 313+(j-313) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29960_aux

theorem PEqualNP.Outside.L_lib_29960 :
    let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 11], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [4, 5], [5, 12], [5, 6], [0, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29960_aux.verified M hM
