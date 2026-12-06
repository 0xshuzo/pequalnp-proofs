import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29955_aux
def base : List (List ℕ) := [[1, 8], [2, 9], [3, 11], [5, 12], [1, 2], [6, 7], [0, 7], [0, 1], [1, 4], [2, 10], [2, 3], [3, 5], [5, 13], [5, 6]]
def n : ℕ := 14
def s : ℕ := 4
def t : ℕ := 9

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
  [5, 7],
  [5, 13],
  [5, 19],
  [5, 21],
  [5, 25],
  [5, 27],
  [7, 9],
  [7, 11],
  [7, 15],
  [7, 23],
  [9, 13],
  [9, 19],
  [9, 21],
  [9, 25],
  [9, 27],
  [11, 13],
  [11, 19],
  [11, 21],
  [11, 25],
  [11, 27]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [13, 15],
  [13, 23],
  [15, 19],
  [15, 21],
  [15, 25],
  [15, 27],
  [19, 23],
  [21, 23],
  [23, 25],
  [23, 27],
  [29, 49],
  [29, 51],
  [35, 49],
  [35, 51],
  [39, 49],
  [39, 51],
  [41, 49],
  [41, 51],
  [43, 49],
  [43, 51]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [45, 49],
  [45, 51],
  [49, 51],
  [49, 53],
  [49, 55],
  [51, 53],
  [51, 55],
  [57, 67],
  [57, 75],
  [57, 77],
  [59, 67],
  [59, 69],
  [59, 73],
  [59, 75],
  [59, 77],
  [59, 81],
  [59, 83],
  [65, 67],
  [65, 75],
  [65, 77]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [67, 69],
  [67, 71],
  [67, 73],
  [67, 75],
  [67, 77],
  [67, 81],
  [67, 83],
  [69, 75],
  [69, 77],
  [71, 75],
  [71, 77],
  [71, 81],
  [71, 83],
  [73, 75],
  [73, 77],
  [75, 77],
  [75, 81],
  [75, 83],
  [77, 81],
  [77, 83]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [85, 89],
  [85, 93],
  [85, 97],
  [85, 101],
  [85, 107],
  [85, 111],
  [87, 89],
  [87, 93],
  [87, 97],
  [87, 101],
  [87, 107],
  [87, 111],
  [89, 97],
  [89, 99],
  [89, 103],
  [89, 105],
  [89, 111],
  [93, 99],
  [93, 103],
  [93, 105]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [97, 99],
  [97, 101],
  [97, 103],
  [97, 105],
  [97, 107],
  [99, 101],
  [99, 107],
  [99, 111],
  [101, 103],
  [101, 105],
  [101, 111],
  [103, 107],
  [103, 111],
  [105, 107],
  [105, 111],
  [107, 111],
  [141, 143],
  [141, 147],
  [141, 159],
  [141, 161]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [141, 165],
  [141, 167],
  [143, 147],
  [143, 157],
  [143, 159],
  [143, 161],
  [143, 165],
  [143, 167],
  [145, 147],
  [145, 159],
  [145, 161],
  [145, 165],
  [145, 167],
  [147, 149],
  [147, 157],
  [147, 159],
  [147, 163],
  [147, 167],
  [149, 159],
  [149, 161]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [149, 165],
  [149, 167],
  [157, 159],
  [157, 161],
  [157, 165],
  [157, 167],
  [159, 163],
  [159, 165],
  [159, 167],
  [161, 163],
  [163, 165],
  [163, 167],
  [165, 167],
  [171, 173],
  [171, 177],
  [171, 179],
  [171, 185],
  [171, 191],
  [173, 175],
  [173, 177]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [173, 179],
  [173, 185],
  [173, 187],
  [173, 189],
  [173, 191],
  [173, 193],
  [173, 195],
  [175, 177],
  [175, 179],
  [175, 185],
  [175, 191],
  [177, 179],
  [177, 185],
  [177, 187],
  [177, 189],
  [177, 193],
  [177, 195],
  [179, 185],
  [179, 187],
  [179, 189]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [179, 191],
  [179, 193],
  [179, 195],
  [185, 187],
  [185, 189],
  [185, 191],
  [187, 191],
  [189, 191],
  [191, 193],
  [191, 195],
  [201, 203],
  [201, 209],
  [201, 215],
  [201, 217],
  [201, 221],
  [201, 223],
  [203, 205],
  [203, 207],
  [203, 213],
  [203, 219]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [205, 209],
  [205, 215],
  [205, 217],
  [205, 221],
  [205, 223],
  [207, 209],
  [207, 215],
  [207, 217],
  [207, 221],
  [207, 223],
  [209, 213],
  [209, 219],
  [213, 215],
  [213, 217],
  [213, 221],
  [213, 223],
  [215, 219],
  [217, 219],
  [219, 221],
  [219, 223]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [229, 245],
  [229, 247],
  [231, 235],
  [231, 239],
  [235, 237],
  [235, 245],
  [235, 247],
  [235, 249],
  [235, 251],
  [237, 239],
  [239, 245],
  [239, 247],
  [239, 249],
  [239, 251],
  [245, 247],
  [281, 289],
  [281, 291],
  [281, 293],
  [281, 303],
  [281, 305]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [281, 307],
  [289, 291],
  [289, 293],
  [289, 295],
  [289, 297],
  [289, 299],
  [289, 303],
  [289, 305],
  [289, 307],
  [291, 297],
  [293, 297],
  [293, 303],
  [293, 305],
  [293, 307],
  [297, 303],
  [297, 305],
  [297, 307],
  [303, 305],
  [303, 307],
  [305, 307]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [309, 327],
  [309, 329],
  [311, 327],
  [311, 329],
  [311, 333],
  [311, 335],
  [317, 327],
  [317, 329],
  [321, 327],
  [321, 329],
  [323, 327],
  [323, 329],
  [323, 333],
  [323, 335],
  [325, 327],
  [325, 329],
  [327, 329],
  [327, 333],
  [327, 335],
  [329, 333]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [329, 335],
  [337, 339],
  [337, 355],
  [337, 357],
  [339, 341],
  [339, 345],
  [339, 349],
  [339, 359],
  [341, 351],
  [341, 355],
  [341, 357],
  [345, 351],
  [345, 355],
  [345, 357],
  [349, 351],
  [349, 355],
  [349, 357],
  [349, 359],
  [351, 353],
  [351, 355]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [351, 359],
  [355, 359],
  [357, 359],
  [365, 369],
  [365, 373],
  [365, 381],
  [365, 387],
  [367, 369],
  [367, 373],
  [367, 387],
  [369, 373],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 385],
  [369, 387],
  [373, 379],
  [373, 383],
  [373, 385],
  [373, 387]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [379, 387],
  [381, 387],
  [383, 387],
  [385, 387],
  [172, 176, 178, 184, 190],
  [142, 146, 158, 160, 164, 166],
  [202, 208, 212, 214, 216, 220, 222],
  [228, 234, 238, 246],
  [34, 40, 48, 52, 54, 170, 176, 178, 184, 190],
  [58, 66, 70, 74, 76],
  [310, 322, 326, 328],
  [170, 174, 186, 188, 192, 340, 344, 348, 352, 358],
  [170, 174, 186, 188, 192, 194, 368, 372, 380, 386],
  [88, 92, 96, 100, 106, 110, 170, 174, 186, 188],
  [288, 296, 304, 336, 338, 348, 350, 354, 356, 358],
  [6, 12, 18, 20, 24, 26, 172, 176, 178, 190],
  [4, 8, 10, 14, 22],
  [28, 34, 40, 44, 48, 52, 54, 234, 238, 246],
  [140, 142, 144, 148, 156, 162, 166, 326, 328, 332],
  [48, 50, 308, 310, 316, 320, 322, 324, 332, 334]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [86, 98, 102, 104, 280, 288, 292, 296, 302, 306],
  [170, 184, 186, 188, 288, 290, 292, 302, 304, 306],
  [48, 56, 58, 64, 66, 68, 70, 72, 80, 82],
  [56, 58, 64, 66, 68, 70, 72, 76, 80, 82],
  [170, 174, 184, 186, 188, 192, 194, 368, 372, 386],
  [288, 296, 302, 304, 306, 364, 366, 378, 382, 384],
  [280, 288, 296, 302, 304, 338, 348, 350, 354, 356],
  [84, 86, 96, 98, 102, 104, 110, 288, 296, 302],
  [280, 288, 292, 296, 304, 338, 350, 354, 356, 358],
  [202, 208, 214, 216, 220, 222],
  [66, 74, 76, 80, 82, 140, 142, 144, 148, 156],
  [140, 142, 144, 148, 156, 162, 326, 328, 332, 334],
  [58, 70, 74, 76, 80, 82, 364, 368, 372, 380],
  [6, 18, 20, 24, 336, 340, 344, 348, 350, 358],
  [34, 52, 54, 298, 304, 306, 364, 366, 372, 378, 380, 384, 386],
  [280, 288, 292, 296, 304, 306],
  [146, 158, 160, 164, 166, 200, 204, 206, 212, 218],
  [38, 48, 56, 58, 64, 68, 70, 72, 80, 82, 140, 142, 146, 148, 156, 162, 164, 166],
  [28, 38, 42, 44, 48, 58, 64, 68, 80, 82, 172, 178, 184, 186, 188, 230, 236, 246, 248, 250],
  [56, 68, 72, 74, 76, 80, 82, 228, 234, 238]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [38, 40, 48, 56, 58, 64, 70, 72, 80, 82, 170, 174, 176, 184, 190, 192, 194, 368, 382, 384],
  [50, 308, 310, 316, 320, 322, 324, 328, 332, 334],
  [28, 34, 38, 40, 42, 44, 50, 52, 54, 244, 280, 290, 292, 294, 296, 298, 302, 304, 306],
  [187],
  [365, 192, 170, 194, 174, 188],
  [165, 332, 328, 326],
  [157],
  [147, 326, 328, 332],
  [141],
  [159, 332, 328, 326],
  [332, 328, 166, 326, 142, 164, 146],
  [77, 82, 66, 68, 70, 72, 80, 48],
  [82, 72, 66, 68, 70, 48, 80, 142, 144, 148],
  [83],
  [66, 58, 70, 76],
  [329, 48, 50],
  [175],
  [387, 368, 76, 58, 80, 364, 70],
  [89, 296, 288, 302],
  [107, 302, 296, 288]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [189],
  [171],
  [85],
  [21],
  [101, 296, 288, 302],
  [96, 296, 110, 302, 288],
  [27],
  [345, 350, 302, 288, 296, 280, 348, 304],
  [355, 24, 18, 6],
  [336, 358, 296, 348, 350, 304, 288, 24, 344, 6, 18],
  [337, 280, 302, 288, 296, 304, 348, 350, 354],
  [280, 304, 288, 296, 302, 348, 350, 24, 344, 6, 18],
  [185, 12, 18, 24, 6],
  [281, 184],
  [350, 348, 296, 302, 280, 288, 24, 304, 6, 18],
  [193, 12, 18, 24, 6],
  [348, 304, 296, 302, 280, 288, 24, 192, 6, 18],
  [373, 304, 302, 288, 306, 296],
  [379, 194, 192, 184],
  [369, 304, 302, 288, 306, 296]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [195, 12, 18, 24, 6],
  [304, 184, 288, 296, 302, 192, 194, 24, 6, 18],
  [305, 104, 86, 102, 98],
  [13],
  [7],
  [25],
  [302, 304, 288, 18],
  [304, 288, 18],
  [103],
  [97, 305],
  [288, 18],
  [77, 48],
  [143, 200, 204, 206, 212, 218],
  [71, 142, 144, 148],
  [209, 143],
  [213],
  [221, 143],
  [203, 143],
  [207],
  [215, 143]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [201],
  [217, 143],
  [143],
  [19],
  [66, 48, 144, 148],
  [245],
  [335],
  [326, 144, 328, 148, 162],
  [327, 50],
  [167, 328, 326],
  [332, 50, 328],
  [50, 48],
  [163],
  [159, 48],
  [369, 52, 54, 34],
  [179, 70, 38, 48, 368, 72, 80, 56, 58, 64, 40],
  [238, 234, 48, 28, 40, 44, 34, 52, 54, 68, 80, 56, 72, 74],
  [239, 172, 48, 38, 44, 28, 68, 80, 58, 64, 178, 42],
  [172, 68, 48, 38, 44, 28, 42, 80, 58, 64, 178, 40, 34, 52, 54, 56, 72, 74],
  [173, 54, 48, 34, 40, 52]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [75],
  [67, 178, 48],
  [145],
  [48, 66],
  [49],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 340 then (if i < 280 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))) else (if i < 400 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 6),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 5),
  (1, 0, 3, 7),
  (1, 0, 3, 11),
  (1, 0, 4, 6),
  (1, 0, 4, 9),
  (1, 0, 4, 10),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 5, 6),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 12),
  (1, 0, 5, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 6, 7),
  (1, 0, 6, 11),
  (1, 0, 7, 9),
  (1, 0, 7, 10),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 9, 11),
  (1, 0, 10, 11),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 6, 10),
  (1, 1, 6, 11),
  (1, 1, 7, 10),
  (1, 1, 7, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 2, 0, 5),
  (1, 2, 0, 9),
  (1, 2, 0, 10),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 9),
  (1, 2, 4, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 10, 12),
  (1, 2, 10, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 0, 2),
  (1, 3, 0, 4),
  (1, 3, 0, 6),
  (1, 3, 0, 8),
  (1, 3, 0, 11),
  (1, 3, 0, 13),
  (1, 3, 1, 2),
  (1, 3, 1, 4),
  (1, 3, 1, 6),
  (1, 3, 1, 8),
  (1, 3, 1, 11),
  (1, 3, 1, 13),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 4, 7),
  (1, 3, 4, 9),
  (1, 3, 4, 10)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 7, 8),
  (1, 3, 7, 11),
  (1, 3, 7, 13),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 13),
  (1, 3, 9, 11),
  (1, 3, 9, 13),
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 11, 13),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 9),
  (1, 5, 0, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 1, 3),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 10),
  (1, 5, 1, 12),
  (1, 5, 1, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 3, 4),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 11),
  (1, 5, 3, 13),
  (1, 5, 4, 9),
  (1, 5, 4, 10)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 10, 11),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 8),
  (1, 6, 1, 11),
  (1, 6, 2, 3),
  (1, 6, 2, 4)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 8),
  (1, 6, 3, 11),
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 12),
  (1, 6, 4, 13),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 9, 11),
  (1, 6, 10, 11),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 7, 2, 3),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 3, 4),
  (1, 7, 3, 5),
  (1, 7, 3, 8),
  (1, 7, 3, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 4, 6),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 5, 6),
  (1, 7, 5, 9),
  (1, 7, 5, 10),
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 6, 8),
  (1, 7, 6, 11),
  (1, 7, 8, 9),
  (1, 7, 8, 10),
  (1, 7, 8, 12),
  (1, 7, 8, 13),
  (1, 7, 9, 11),
  (1, 7, 10, 11),
  (1, 7, 11, 12),
  (1, 7, 11, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 2, 10),
  (1, 8, 2, 11),
  (1, 8, 3, 5),
  (1, 8, 3, 7),
  (1, 8, 5, 6),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 6, 7),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 10, 11),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 6),
  (1, 10, 0, 11),
  (1, 10, 0, 12)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 0, 13),
  (1, 10, 4, 5),
  (1, 10, 4, 6),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 5, 8),
  (1, 10, 6, 8),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 12, 13)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 4, 9),
  (1, 11, 4, 10),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 10, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 10, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 9),
  (1, 12, 0, 10),
  (1, 12, 1, 2),
  (1, 12, 1, 4),
  (1, 12, 1, 6),
  (1, 12, 1, 11),
  (1, 12, 2, 7),
  (1, 12, 2, 9),
  (1, 12, 2, 10),
  (1, 12, 4, 7),
  (1, 12, 4, 9),
  (1, 12, 4, 10),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 7, 8),
  (1, 12, 7, 9)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 7, 11),
  (1, 12, 9, 11),
  (1, 12, 10, 11),
  (1, 13, 0, 2),
  (1, 13, 0, 4),
  (1, 13, 0, 8),
  (1, 13, 0, 11),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 11),
  (1, 13, 2, 4),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 11),
  (1, 13, 4, 7),
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 11)
]

def keysAtPart16 : Array (Key) := #[
  (1, 13, 7, 11),
  (1, 13, 8, 11),
  (1, 13, 9, 11),
  (1, 13, 10, 11),
  (2, 2485, 0, 0),
  (2, 2357, 0, 0),
  (2, 2228, 0, 0),
  (2, 2230, 0, 0),
  (2, 2483, 0, 0),
  (2, 12629, 0, 0),
  (2, 14677, 0, 0),
  (2, 10612, 0, 0),
  (2, 2420, 0, 0),
  (2, 14708, 0, 0),
  (2, 4380, 0, 0),
  (2, 2229, 0, 0),
  (2, 2486, 0, 0),
  (2, 2226, 0, 0),
  (2, 10711, 0, 0),
  (2, 12795, 0, 0)
]

def keysAtPart17 : Array (Key) := #[
  (2, 10589, 0, 0),
  (2, 14460, 0, 0),
  (2, 14843, 0, 0),
  (2, 15867, 0, 0),
  (2, 2164, 0, 0),
  (2, 14620, 0, 0),
  (2, 6429, 0, 0),
  (2, 2332, 0, 0),
  (2, 4445, 0, 0),
  (2, 2484, 0, 0),
  (2, 471, 0, 0),
  (2, 2519, 0, 0),
  (2, 373, 0, 0),
  (2, 10485, 0, 0),
  (2, 3571, 0, 0),
  (2, 12637, 0, 0),
  (2, 2359, 0, 0),
  (2, 14811, 0, 0),
  (2, 14426, 0, 0),
  (2, 182, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 14747, 0, 0),
  (2, 13819, 0, 0),
  (2, 1042, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 280 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))) else (if i < 320 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(162, 173), (173, 177), (178, 179), (183, 185), (186, 191), (324, 0)],
  [(363, 187), (303, 369), (304, 373), (305, 381), (306, 387), (332, 0)],
  [(120, 141), (126, 143), (131, 145), (140, 149), (144, 157), (150, 163), (152, 167), (338, 0)],
  [(123, 143), (134, 147), (142, 159), (143, 161), (144, 165), (145, 167), (325, 0)],
  [(366, 157), (117, 141), (122, 143), (128, 145), (133, 149), (136, 163), (137, 167), (338, 0)],
  [(116, 143), (117, 147), (118, 159), (119, 161), (120, 165), (121, 167), (325, 0)],
  [(366, 157), (368, 141), (124, 143), (129, 145), (138, 149), (146, 163), (148, 167), (338, 0)],
  [(366, 157), (368, 141), (369, 159), (325, 160), (130, 145), (139, 149), (149, 163), (338, 0)],
  [(49, 57), (54, 59), (59, 65), (342, 0)],
  [(366, 157), (368, 141), (371, 77), (350, 74), (48, 57), (53, 59), (58, 65), (342, 0)],
  [(56, 59), (66, 67), (72, 71), (77, 75), (79, 77), (329, 0)],
  [(373, 83), (329, 74), (48, 57), (58, 65), (67, 69), (73, 73), (76, 81), (343, 0)],
  [(261, 309), (263, 311), (267, 317), (269, 321), (271, 323), (275, 325), (279, 333), (280, 335), (339, 0)],
  [(158, 173), (167, 177), (168, 179), (169, 185), (170, 191), (324, 0)],
  [(373, 83), (319, 373), (321, 381), (374, 66), (352, 74), (63, 0)],
  [(80, 85), (86, 87), (92, 97), (93, 99), (94, 103), (95, 105), (96, 111), (347, 0)],
  [(84, 85), (90, 87), (104, 97), (106, 99), (111, 103), (113, 105), (115, 111), (347, 0)],
  [(163, 173), (174, 177), (179, 179), (184, 185), (187, 191), (324, 0)],
  [(153, 173), (154, 177), (155, 179), (156, 185), (157, 191), (324, 0)],
  [(363, 187), (376, 175), (380, 189), (381, 171), (80, 89), (81, 93), (82, 97), (83, 101), (84, 107), (85, 111), (333, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(3, 5), (12, 9), (17, 11), (23, 15), (27, 23), (336, 0)],
  [(382, 85), (89, 87), (101, 97), (105, 99), (108, 103), (109, 105), (110, 111), (347, 0)],
  [(363, 187), (376, 175), (380, 189), (381, 171), (382, 85), (378, 89), (379, 107), (384, 101), (333, 92), (87, 87), (97, 99), (98, 103), (99, 105), (347, 0)],
  [(5, 5), (14, 9), (19, 11), (25, 15), (29, 23), (336, 0)],
  [(285, 339), (292, 355), (293, 357), (346, 0)],
  [(383, 21), (282, 337), (289, 341), (292, 345), (295, 349), (299, 351), (301, 359), (353, 0)],
  [(383, 21), (388, 355), (353, 340), (284, 339), (290, 357), (334, 0)],
  [(281, 339), (283, 357), (346, 0)],
  [(388, 355), (390, 337), (389, 358), (287, 339), (302, 357), (346, 0)],
  [(383, 21), (386, 27), (161, 173), (172, 177), (177, 179), (185, 191), (335, 0)],
  [(363, 187), (380, 189), (381, 171), (235, 289), (236, 291), (237, 293), (238, 303), (239, 305), (240, 307), (341, 0)],
  [(387, 345), (391, 0)],
  [(383, 21), (386, 27), (165, 173), (175, 177), (181, 179), (188, 191), (335, 0)],
  [(363, 187), (376, 175), (380, 189), (381, 171), (394, 350), (288, 341), (291, 345), (298, 353), (300, 359), (331, 0)],
  [(304, 365), (308, 367), (316, 379), (317, 383), (318, 385), (345, 0)],
  [(363, 187), (376, 175), (380, 189), (381, 171), (311, 369), (316, 373), (320, 387), (344, 0)],
  [(303, 365), (307, 367), (311, 379), (313, 383), (314, 385), (345, 0)],
  [(383, 21), (386, 27), (166, 173), (176, 177), (182, 179), (189, 191), (335, 0)],
  [(363, 187), (376, 175), (380, 189), (381, 171), (393, 281), (398, 379), (388, 355), (364, 365), (396, 348), (286, 339), (294, 351), (296, 357), (297, 359), (348, 292), (253, 307), (397, 373), (399, 369), (344, 386), (309, 367), (322, 383), (323, 385), (345, 0)],
  [(239, 281), (247, 289), (252, 293), (255, 297), (257, 303), (259, 307), (340, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(1, 5), (10, 9), (15, 11), (20, 15), (21, 23), (336, 0)],
  [(0, 5), (6, 9), (7, 11), (8, 15), (9, 23), (336, 0)],
  [(4, 5), (13, 9), (18, 11), (24, 15), (28, 23), (336, 0)],
  [(363, 187), (380, 189), (381, 171), (403, 13), (404, 7), (405, 25), (392, 185), (395, 193), (400, 195), (401, 296), (249, 291), (250, 293), (256, 307), (341, 0)],
  [(406, 302), (238, 281), (251, 293), (254, 297), (258, 307), (355, 0)],
  [(363, 187), (376, 175), (380, 189), (381, 171), (94, 89), (98, 93), (102, 97), (108, 101), (111, 107), (112, 111), (333, 0)],
  [(408, 103), (88, 87), (100, 99), (103, 105), (402, 0)],
  [(408, 103), (407, 304), (239, 281), (252, 293), (255, 297), (257, 303), (259, 307), (409, 97), (385, 110), (91, 87), (107, 99), (114, 105), (340, 0)],
  [(373, 83), (49, 57), (54, 59), (59, 65), (64, 67), (68, 69), (70, 71), (74, 73), (78, 81), (342, 0)],
  [(122, 147), (124, 159), (125, 161), (126, 165), (127, 167), (356, 0)],
  [(366, 157), (368, 141), (373, 83), (61, 67), (69, 75), (70, 77), (71, 81), (350, 0)],
  [(191, 201), (200, 205), (205, 207), (210, 213), (211, 219), (412, 0)],
  [(198, 203), (210, 209), (212, 215), (213, 217), (214, 221), (215, 223), (349, 0)],
  [(415, 213), (194, 201), (203, 205), (208, 207), (218, 219), (412, 0)],
  [(415, 213), (190, 201), (196, 205), (197, 207), (199, 219), (412, 0)],
  [(415, 213), (197, 203), (205, 209), (206, 215), (207, 217), (208, 221), (209, 223), (326, 0)],
  [(415, 213), (418, 207), (192, 201), (201, 205), (216, 219), (412, 0)],
  [(415, 213), (190, 203), (191, 209), (192, 215), (193, 217), (194, 221), (195, 223), (326, 0)],
  [(415, 213), (418, 207), (420, 201), (202, 205), (217, 219), (412, 0)],
  [(415, 213), (418, 207), (420, 201), (122, 147), (124, 159), (125, 161), (126, 165), (127, 167), (414, 209), (416, 221), (417, 203), (419, 215), (421, 217), (326, 222), (204, 205), (219, 219), (356, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(2, 5), (11, 9), (16, 11), (22, 15), (26, 23), (336, 0)],
  [(373, 83), (422, 143), (411, 77), (413, 71), (374, 58), (51, 69), (52, 73), (55, 81), (372, 0)],
  [(220, 229), (225, 235), (230, 239), (234, 247), (327, 0)],
  [(265, 311), (273, 323), (278, 327), (280, 329), (330, 0)],
  [(366, 157), (368, 141), (422, 143), (426, 335), (351, 332), (264, 311), (272, 323), (330, 0)],
  [(426, 335), (260, 309), (262, 311), (266, 317), (268, 321), (270, 323), (274, 325), (276, 329), (277, 333), (361, 0)],
  [(132, 145), (141, 149), (151, 163), (427, 0)],
  [(422, 143), (428, 327), (365, 165), (367, 147), (429, 167), (370, 0)],
  [(428, 327), (375, 329), (430, 332), (264, 311), (272, 323), (330, 0)],
  [(422, 143), (136, 147), (146, 159), (149, 161), (150, 165), (151, 167), (325, 0)],
  [(366, 157), (368, 141), (373, 83), (422, 143), (432, 163), (129, 145), (135, 147), (138, 149), (147, 165), (148, 167), (431, 50), (413, 71), (424, 66), (35, 39), (47, 57), (50, 59), (57, 65), (60, 69), (62, 73), (65, 81), (357, 0)],
  [(423, 19), (303, 365), (307, 367), (310, 373), (311, 379), (312, 381), (314, 385), (315, 387), (410, 288), (245, 299), (247, 305), (248, 307), (354, 0)],
  [(363, 187), (373, 83), (376, 175), (380, 189), (381, 171), (171, 177), (177, 185), (180, 191), (181, 193), (182, 195), (411, 77), (364, 365), (377, 387), (344, 372), (317, 383), (318, 385), (360, 0)],
  [(373, 83), (411, 77), (337, 246), (359, 228), (221, 0)],
  [(363, 187), (373, 83), (380, 189), (403, 13), (404, 7), (405, 25), (423, 19), (223, 231), (229, 237), (231, 247), (232, 249), (233, 251), (392, 185), (358, 0)],
  [(363, 187), (373, 83), (380, 189), (403, 13), (404, 7), (405, 25), (423, 19), (437, 239), (392, 185), (436, 234), (222, 231), (224, 237), (226, 247), (227, 249), (228, 251), (358, 0)],
  [(381, 171), (159, 177), (160, 179), (161, 185), (164, 191), (328, 0)],
  [(53, 59), (63, 67), (69, 71), (75, 77), (374, 0)],
  [(440, 75), (47, 57), (50, 59), (57, 65), (60, 69), (62, 73), (65, 81), (431, 50), (31, 29), (33, 35), (35, 39), (37, 41), (39, 43), (41, 45), (45, 53), (46, 55), (438, 172), (439, 0)],
  [(422, 143), (128, 147), (129, 159), (130, 161), (131, 165), (132, 167), (325, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(422, 143), (442, 145), (433, 159), (424, 148), (133, 147), (139, 161), (140, 165), (141, 167), (325, 0)],
  [(403, 13), (404, 7), (405, 25), (423, 19), (425, 245), (30, 29), (32, 35), (34, 39), (36, 41), (38, 43), (40, 45), (42, 51), (43, 53), (44, 55), (392, 185), (410, 288), (393, 281), (241, 291), (242, 293), (243, 295), (244, 297), (245, 299), (246, 303), (247, 305), (248, 307), (362, 0)],
  [(444, 49), (431, 50), (443, 66), (33, 35), (35, 39), (37, 41), (45, 53), (46, 55), (47, 57), (50, 59), (57, 65), (61, 71), (62, 73), (65, 81), (441, 178), (434, 369), (435, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 403 then (if i < 383 then hintsAtPart0[i-363]?.getD [] else hintsAtPart1[i-383]?.getD []) else (if i < 423 then hintsAtPart2[i-403]?.getD [] else (if i < 443 then hintsAtPart3[i-423]?.getD [] else hintsAtPart4[i-443]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (363+i)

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
theorem allSeedsChunk304 : (List.range' 304 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk320 : (List.range' 320 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk336 : (List.range' 336 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk352 : (List.range' 352 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 363) : testSeed i = true := by
  have partition : List.range 363 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 11) := by decide +kernel
  have all : (List.range 363).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352]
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
theorem allRupChunk72 : (List.range' 72 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 83) : testRup i = true := by
  have partition : List.range 83 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 11) := by decide +kernel
  have all : (List.range 83).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 363 445 allSeeds
  · intro j lo hi
    have check := allRup (j-363) (by omega)
    have e : 363+(j-363) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29955_aux

theorem PEqualNP.Outside.L_lib_29955 :
    let N : List (List ℕ) := [[1, 8], [2, 9], [3, 11], [5, 12], [1, 2], [6, 7], [0, 7], [0, 1], [1, 4], [2, 10], [2, 3], [3, 5], [5, 13], [5, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29955_aux.verified M hM
