import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29963_aux
def base : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6]]
def n : ℕ := 14
def s : ℕ := 3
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
  [5, 7],
  [5, 11],
  [5, 23],
  [5, 27],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 21],
  [7, 25],
  [9, 11],
  [9, 23],
  [9, 27],
  [11, 13],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 25],
  [13, 23],
  [13, 27]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [17, 23],
  [17, 27],
  [19, 23],
  [19, 27],
  [21, 23],
  [21, 27],
  [23, 25],
  [25, 27],
  [29, 37],
  [29, 39],
  [29, 41],
  [29, 45],
  [29, 47],
  [29, 49],
  [29, 51],
  [29, 55],
  [37, 39],
  [37, 43],
  [37, 45],
  [37, 51]
]

def rowsAtPart2 : Array (List ℕ) := #[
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
  [43, 55],
  [45, 47],
  [45, 49],
  [45, 51],
  [45, 55],
  [47, 51],
  [47, 55]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [49, 51],
  [49, 55],
  [51, 55],
  [57, 59],
  [57, 65],
  [57, 69],
  [59, 67],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 79],
  [59, 83],
  [65, 67],
  [65, 71],
  [65, 73],
  [65, 75],
  [65, 79],
  [65, 83],
  [67, 69],
  [67, 75]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 79],
  [69, 83],
  [75, 79],
  [75, 83],
  [113, 115],
  [113, 125],
  [113, 131],
  [113, 135],
  [113, 139],
  [115, 117],
  [115, 125],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 133],
  [115, 135],
  [115, 139]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [117, 125],
  [117, 135],
  [125, 127],
  [125, 129],
  [125, 131],
  [125, 133],
  [125, 135],
  [125, 139],
  [127, 135],
  [127, 139],
  [129, 135],
  [129, 139],
  [131, 135],
  [131, 139],
  [133, 135],
  [135, 139],
  [141, 143],
  [141, 145],
  [141, 147],
  [141, 149]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [141, 157],
  [141, 159],
  [141, 161],
  [141, 163],
  [141, 165],
  [143, 145],
  [143, 149],
  [143, 155],
  [143, 157],
  [143, 159],
  [143, 161],
  [143, 165],
  [145, 147],
  [145, 149],
  [145, 155],
  [145, 157],
  [145, 159],
  [145, 165],
  [147, 149],
  [147, 155]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [147, 157],
  [147, 159],
  [147, 161],
  [147, 165],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 161],
  [149, 163],
  [149, 165],
  [155, 157],
  [155, 159],
  [155, 161],
  [155, 163],
  [155, 165],
  [157, 159],
  [157, 161],
  [157, 163],
  [157, 165],
  [159, 161]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [159, 165],
  [161, 163],
  [161, 165],
  [163, 165],
  [173, 179],
  [173, 191],
  [173, 195],
  [175, 179],
  [175, 183],
  [175, 185],
  [175, 187],
  [175, 191],
  [175, 193],
  [177, 179],
  [177, 191],
  [177, 195],
  [179, 183],
  [179, 185],
  [179, 187],
  [179, 189]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [179, 195],
  [183, 187],
  [183, 191],
  [183, 195],
  [185, 191],
  [185, 195],
  [187, 191],
  [187, 195],
  [189, 191],
  [189, 195],
  [191, 195],
  [193, 195],
  [201, 203],
  [201, 207],
  [201, 209],
  [201, 215],
  [201, 219],
  [201, 223],
  [203, 205],
  [203, 209]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [203, 215],
  [203, 217],
  [203, 221],
  [205, 207],
  [205, 209],
  [205, 215],
  [205, 219],
  [205, 223],
  [207, 209],
  [207, 215],
  [207, 217],
  [207, 221],
  [209, 215],
  [209, 217],
  [209, 219],
  [209, 223],
  [215, 217],
  [215, 219],
  [215, 221],
  [215, 223]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [217, 219],
  [217, 223],
  [219, 221],
  [221, 223],
  [225, 227],
  [225, 233],
  [225, 237],
  [225, 245],
  [225, 249],
  [227, 233],
  [227, 235],
  [227, 237],
  [227, 239],
  [227, 251],
  [231, 233],
  [231, 237],
  [231, 245],
  [231, 249],
  [233, 235],
  [233, 239]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [233, 245],
  [233, 247],
  [233, 251],
  [235, 237],
  [235, 245],
  [235, 249],
  [237, 239],
  [237, 247],
  [237, 251],
  [239, 245],
  [239, 249],
  [245, 247],
  [245, 251],
  [247, 249],
  [249, 251],
  [259, 261],
  [259, 265],
  [259, 273],
  [259, 277],
  [261, 263]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [261, 265],
  [261, 269],
  [261, 273],
  [261, 275],
  [261, 277],
  [261, 279],
  [263, 265],
  [263, 273],
  [263, 277],
  [265, 269],
  [265, 273],
  [265, 275],
  [265, 277],
  [265, 279],
  [269, 273],
  [269, 277],
  [273, 275],
  [273, 277],
  [273, 279],
  [275, 277]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [277, 279],
  [281, 283],
  [281, 293],
  [281, 303],
  [283, 291],
  [283, 295],
  [283, 297],
  [283, 299],
  [283, 303],
  [283, 307],
  [285, 303],
  [291, 293],
  [291, 299],
  [291, 303],
  [293, 295],
  [293, 297],
  [293, 299],
  [293, 303],
  [293, 307],
  [295, 303]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [297, 303],
  [299, 303],
  [299, 307],
  [303, 307],
  [309, 313],
  [309, 325],
  [309, 327],
  [309, 329],
  [309, 333],
  [309, 335],
  [313, 321],
  [313, 323],
  [313, 327],
  [313, 329],
  [313, 333],
  [313, 335],
  [315, 329],
  [315, 333],
  [321, 325],
  [323, 325]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [323, 327],
  [323, 329],
  [323, 333],
  [323, 335],
  [325, 327],
  [325, 329],
  [325, 333],
  [325, 335],
  [327, 329],
  [327, 333],
  [327, 335],
  [329, 333],
  [329, 335],
  [333, 335],
  [367, 369],
  [367, 373],
  [367, 381],
  [367, 383],
  [367, 385],
  [367, 389]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [369, 373],
  [369, 379],
  [369, 381],
  [369, 383],
  [369, 385],
  [369, 389],
  [371, 373],
  [371, 381],
  [371, 385],
  [371, 389],
  [373, 379],
  [373, 381],
  [373, 383],
  [373, 385],
  [373, 387],
  [373, 389],
  [379, 381],
  [379, 383],
  [379, 385],
  [379, 389]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [381, 383],
  [381, 385],
  [381, 387],
  [381, 389],
  [383, 385],
  [383, 389],
  [385, 387],
  [385, 389],
  [387, 389],
  [174, 178, 182, 190, 194],
  [260, 264, 272, 276],
  [226, 232, 236, 244, 248],
  [200, 204, 208, 214, 216, 220],
  [368, 372, 378, 380, 382, 384, 388],
  [174, 178, 190, 194],
  [124, 134, 172, 174, 176, 182, 184, 186, 188, 194],
  [58, 64, 68, 78, 112, 116, 126, 128, 130, 138],
  [112, 116, 126, 128, 132, 134, 138, 282, 292, 298],
  [56, 64, 66, 70, 72, 74, 78, 82, 264, 276],
  [112, 126, 128, 130, 138, 258, 260, 264, 272, 274]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [258, 260, 262, 272, 274, 278, 378, 380, 382, 388],
  [112, 124, 126, 128, 130, 138, 258, 260, 272, 274],
  [138, 366, 368, 370, 372, 378, 380, 382, 384, 386],
  [264, 272, 276, 280, 290, 294, 296, 298, 302, 306],
  [58, 64, 68, 74, 112, 116, 126, 128, 134, 138],
  [290, 302, 306, 366, 368, 378, 380, 382, 384, 388],
  [66, 78, 82, 366, 368, 372, 378, 380, 382, 388],
  [28, 36, 38, 42, 44, 48, 50, 142, 158, 164],
  [140, 142, 144, 146, 148, 154, 156, 158, 160, 162],
  [140, 144, 148, 154, 156, 158, 160, 164],
  [28, 38, 42, 44, 50, 54],
  [368, 372, 378, 380, 384, 388],
  [140, 144, 148, 154, 156, 160, 164],
  [258, 262, 274, 278, 372, 378, 380, 382, 384, 388],
  [28, 36, 42, 44, 48, 50, 54, 114, 124, 130],
  [124, 138, 172, 174, 176, 182, 184, 186, 188, 190],
  [142, 146, 162, 308, 312, 322, 324, 326, 328, 332],
  [144, 148, 156, 160, 164, 174, 178, 182, 186, 190],
  [4, 8, 12, 16, 18, 20, 24],
  [28, 36, 42, 44, 48, 54, 114, 124, 130, 134]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [112, 114, 116, 124, 126, 128, 130, 132, 138, 302],
  [258, 264, 274, 308, 322, 324, 326, 328, 332, 334],
  [308, 312, 322, 324, 328, 332, 334],
  [6, 10, 22, 140, 144, 148, 156, 158, 160, 164],
  [140, 148, 154, 156, 158, 160, 164, 258, 262, 274],
  [36, 38, 48, 50, 140, 142, 154, 156, 158, 164],
  [36, 38, 48, 50, 54, 366, 378, 380, 382, 388],
  [36, 48, 50, 112, 114, 124, 126, 128, 130, 138],
  [28, 36, 38, 42, 46, 48, 50, 54, 208, 220, 224, 230, 232, 234, 238, 244, 246, 250],
  [28, 38, 42, 46, 48, 50, 54, 204, 208, 220, 224, 230, 234, 238, 244, 246, 250],
  [28, 38, 42, 46, 50, 54, 204, 208, 216, 220, 224, 230, 234, 238, 246, 250],
  [202, 206, 214, 218, 222, 368, 372, 378, 384, 388],
  [6, 10, 22, 26, 368, 372, 380, 382, 384, 388],
  [56, 66, 70, 72, 74, 78, 82, 260, 264, 276],
  [112, 116, 126, 128, 130, 132, 134, 142, 146, 148, 282, 292, 306],
  [28, 36, 38, 42, 44, 46, 48, 54, 308, 312, 314, 322, 324, 326, 328, 334],
  [140, 154, 164, 200, 202, 204, 206, 214, 216, 218],
  [36, 40, 48, 50, 54, 112, 114, 126, 128, 130, 144, 146, 148, 160, 162, 178, 182, 184, 186, 192],
  [312, 324, 326, 328, 332, 334, 366, 370, 378, 386],
  [28, 36, 38, 42, 44, 46, 54, 280, 284, 290, 294, 296, 298, 306, 308, 312, 314, 322, 324, 326, 334]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [36, 38, 44, 46, 48, 50, 54, 366, 378, 388],
  [200, 202, 204, 206, 216, 218, 222, 258, 260, 262, 268, 272, 274, 278, 378, 382, 388],
  [36, 42, 44, 46, 48, 50, 112, 114, 124, 138],
  [140, 142, 144, 154, 156, 158, 160, 164, 290, 302],
  [28, 36, 42, 44, 46, 48, 114, 124, 134, 138],
  [202, 206, 218, 222, 224, 232, 236, 238, 244, 248, 368, 372, 378, 382, 384, 388],
  [200, 202, 218, 258, 268, 274, 308, 320, 322, 326, 328, 332, 334],
  [328, 332, 334, 366, 368, 370, 378, 380, 382, 386],
  [279],
  [203],
  [221, 368, 388, 372, 378, 384],
  [223],
  [209, 368, 214, 372, 378, 384, 388],
  [207],
  [265, 380, 384, 388, 378, 372, 382],
  [261, 380, 384, 388, 378, 372, 382],
  [263],
  [372, 384, 388, 378, 380, 382, 274],
  [272, 264, 380, 274, 260, 388, 382, 378],
  [43, 48, 50, 366, 378, 380, 382, 388]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [36, 38, 114, 124, 134, 138, 50, 48, 366, 378, 380, 382, 388],
  [51, 114, 124, 130, 134],
  [37],
  [114, 124, 42, 44, 50, 28, 54],
  [384, 274, 366, 290, 378, 306, 382, 302, 388, 380],
  [74, 58, 264, 276, 64, 112, 116, 126, 128, 134, 138],
  [83, 276, 264, 138, 112, 116, 126, 128, 134],
  [59, 82, 366, 368, 372, 378, 380, 382, 388],
  [67, 276, 264, 138, 112, 116, 126, 128, 134],
  [274, 264, 112, 116, 126, 128, 134, 138, 366, 378, 380, 382, 388, 290, 306, 302, 260],
  [264, 260, 112, 116, 126, 128, 134, 138, 366, 378, 380, 382, 388, 290, 306, 302],
  [260, 290, 380, 388, 382, 112, 116, 126, 128, 134, 138, 366, 378, 306, 302],
  [283, 298, 380, 388, 382, 112, 116, 126, 128, 134, 138, 366, 378],
  [298, 366, 388, 382, 112, 116, 126, 128, 134, 138, 380, 378, 132],
  [366, 382, 116, 126, 128, 134, 138, 378, 380, 112, 388, 132],
  [382, 380, 378, 388, 116, 126, 128, 134, 138, 112, 132],
  [380, 388, 378, 116, 126, 128, 134, 138, 112, 132],
  [191, 124, 134],
  [194, 186, 134, 176, 174, 182, 124, 188],
  [187]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [143, 274, 258],
  [160, 156, 140, 154, 148, 164, 258, 274],
  [148, 142, 126, 112, 132, 134, 128, 130, 116, 292, 282, 306],
  [149, 290, 302],
  [292, 282, 126, 132, 134, 138, 112, 128, 116, 130, 148, 142],
  [79, 276, 264, 112, 116, 126, 128, 134, 138],
  [64, 58, 112, 116, 126, 128, 130, 138, 264, 276, 134],
  [65, 276, 264, 260],
  [277, 126, 128, 138, 112, 130],
  [64, 264, 112, 116, 126, 128, 130, 138, 134],
  [291, 116, 126, 132, 134, 138, 112, 128],
  [292, 282, 132, 134, 138, 112, 128, 116, 130, 126, 142],
  [293, 272, 276, 264],
  [264, 132, 134, 138, 112, 128, 116, 130, 126],
  [140, 154, 160, 148, 156, 258, 274],
  [141, 312, 142, 328, 308, 324, 326, 322, 332],
  [163, 274, 258],
  [215, 328, 268, 274, 308, 258, 322, 326, 334, 332, 320],
  [5, 388, 368, 372, 380, 382, 384],
  [379, 26, 6, 22, 10]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [380, 378, 138, 116, 126, 128, 134, 112, 132],
  [214, 378, 372, 368, 384, 388],
  [27],
  [9, 379],
  [11],
  [17, 379],
  [7],
  [45, 388, 366, 378, 380, 382],
  [125, 380, 378],
  [43, 388, 366, 378, 380, 382],
  [174, 182, 124, 134, 176, 188, 148, 156, 144, 164, 160],
  [183],
  [49, 114, 124],
  [135, 46, 50, 42, 44],
  [141, 134, 124, 174, 188, 176],
  [156, 160, 48, 38, 140, 164, 178, 148, 190, 174, 50],
  [160, 40, 48, 50, 114, 148, 178, 128, 112, 130, 126, 54, 38, 140, 164, 190, 174],
  [161, 38, 48, 50],
  [135, 50],
  [38, 156, 48, 140, 50, 164, 190, 160, 178, 174]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [39, 114, 124],
  [54, 50, 114, 178, 174, 124, 164],
  [50, 114, 164, 178, 174, 124],
  [139, 51],
  [389, 138],
  [333, 28, 42, 48, 44, 54, 46, 38],
  [373, 382, 334, 378, 380, 366, 328, 332],
  [258, 274, 334, 332, 324, 326, 322, 328, 308, 218, 200, 320],
  [259],
  [275],
  [381, 214],
  [379],
  [23],
  [219],
  [39, 366, 380, 382, 388],
  [115, 366, 380, 382, 388],
  [138, 134, 366, 380, 382],
  [51, 333],
  [367],
  [165]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [174, 124, 114, 50],
  [156, 48, 158, 38, 50, 140],
  [44, 42, 48, 50, 146, 114, 148, 38, 158, 144],
  [233, 224, 50, 48, 42, 54, 28, 208, 220, 46, 204, 38],
  [249, 208, 50, 42, 54, 28, 38, 216, 220, 46, 204],
  [209, 154, 140],
  [55, 158],
  [139, 40, 144, 146, 48, 148, 160, 54],
  [235],
  [251],
  [214, 138, 134],
  [380, 138, 134],
  [29, 388],
  [244, 232, 48, 220, 54, 28, 38, 208, 204, 46, 42, 226, 50, 248],
  [245, 46, 220, 54, 28, 38, 208, 216, 204, 50, 42],
  [46, 38, 48, 54, 208, 220, 204, 50, 226, 248, 216, 388],
  [124, 138, 134, 39],
  [43, 388],
  [159],
  [139, 42, 144, 48, 146, 148, 38]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [42, 220, 38, 144, 146, 148, 48, 208, 50],
  [43, 144, 146, 160, 148],
  [48, 50, 38, 140],
  [50, 140, 38],
  [329, 284, 44, 42, 280, 46, 28, 294, 296, 298, 306, 290, 38],
  [382, 334, 380, 332, 328, 388, 384],
  [383],
  [334, 380, 388],
  [380, 388],
  [335],
  [324, 326, 328, 308, 322, 200, 332],
  [269],
  [380, 332, 328],
  [326, 322, 308, 328, 332],
  [322, 308, 332, 328],
  [323],
  [332, 328],
  [147],
  [138, 39, 134],
  [39]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [139, 42, 148, 144],
  [50],
  [115],
  [134],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 500 then (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD [])) else (if i < 540 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 5),
  (1, 0, 2, 11),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 3, 12),
  (1, 0, 4, 5),
  (1, 0, 4, 11),
  (1, 0, 4, 13),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 12),
  (1, 0, 6, 11),
  (1, 0, 6, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 8, 11),
  (1, 0, 8, 13),
  (1, 0, 9, 11),
  (1, 0, 9, 13),
  (1, 0, 10, 11),
  (1, 0, 10, 13),
  (1, 0, 11, 12),
  (1, 0, 12, 13),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 11)
]

def keysAtPart2 : Array (Key) := #[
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
  (1, 1, 7, 13),
  (1, 1, 8, 9),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 9, 11),
  (1, 1, 9, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 10, 11),
  (1, 1, 10, 13),
  (1, 1, 11, 13),
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 6),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 11),
  (1, 2, 1, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 11),
  (1, 2, 4, 13),
  (1, 2, 5, 6),
  (1, 2, 5, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 11),
  (1, 2, 6, 13),
  (1, 2, 9, 11),
  (1, 2, 9, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 6),
  (1, 4, 0, 9),
  (1, 4, 0, 11),
  (1, 4, 0, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 2, 6),
  (1, 4, 2, 11),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 13),
  (1, 4, 7, 11),
  (1, 4, 7, 13),
  (1, 4, 8, 11),
  (1, 4, 8, 13),
  (1, 4, 9, 11),
  (1, 4, 9, 13),
  (1, 4, 10, 11),
  (1, 4, 11, 13),
  (1, 5, 0, 1),
  (1, 5, 0, 2),
  (1, 5, 0, 3),
  (1, 5, 0, 4)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 10),
  (1, 5, 1, 12),
  (1, 5, 2, 3),
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 12),
  (1, 5, 3, 4),
  (1, 5, 3, 7)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 12),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 9, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 9, 12),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 11, 12),
  (1, 6, 2, 5),
  (1, 6, 2, 11),
  (1, 6, 2, 13),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 4, 5),
  (1, 6, 4, 11),
  (1, 6, 4, 13),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 5, 13),
  (1, 6, 7, 9),
  (1, 6, 7, 11),
  (1, 6, 7, 13),
  (1, 6, 8, 11),
  (1, 6, 8, 13),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 6, 10, 11),
  (1, 6, 10, 13),
  (1, 6, 11, 13),
  (1, 6, 12, 13),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 11),
  (1, 7, 2, 13),
  (1, 7, 3, 4),
  (1, 7, 3, 6)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 3, 12),
  (1, 7, 4, 5),
  (1, 7, 4, 6),
  (1, 7, 4, 9),
  (1, 7, 4, 11),
  (1, 7, 4, 13),
  (1, 7, 5, 6),
  (1, 7, 5, 9),
  (1, 7, 5, 10),
  (1, 7, 5, 12),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 13),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 10, 11),
  (1, 7, 10, 13),
  (1, 7, 11, 12),
  (1, 7, 12, 13),
  (1, 8, 0, 1),
  (1, 8, 0, 4),
  (1, 8, 0, 6),
  (1, 8, 0, 10),
  (1, 8, 0, 12),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 6),
  (1, 8, 1, 7),
  (1, 8, 1, 13),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 10),
  (1, 8, 3, 12),
  (1, 8, 4, 5),
  (1, 8, 4, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 8, 4, 10),
  (1, 8, 4, 11),
  (1, 8, 4, 13),
  (1, 8, 5, 6),
  (1, 8, 5, 10),
  (1, 8, 5, 12),
  (1, 8, 6, 7),
  (1, 8, 6, 11),
  (1, 8, 6, 13),
  (1, 8, 7, 10),
  (1, 8, 7, 12),
  (1, 8, 10, 11),
  (1, 8, 10, 13),
  (1, 8, 11, 12),
  (1, 8, 12, 13),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 10),
  (1, 9, 3, 12),
  (1, 9, 4, 5)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 4, 6),
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 5, 6),
  (1, 9, 5, 10),
  (1, 9, 5, 12),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 8, 10),
  (1, 9, 8, 12),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 11, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 12, 13),
  (1, 10, 0, 1),
  (1, 10, 0, 6),
  (1, 10, 0, 11),
  (1, 10, 1, 5),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 1, 9),
  (1, 10, 1, 11),
  (1, 10, 1, 13),
  (1, 10, 2, 11),
  (1, 10, 5, 6),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 13),
  (1, 10, 7, 11)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 8, 11),
  (1, 10, 9, 11),
  (1, 10, 9, 13),
  (1, 10, 11, 13),
  (1, 11, 0, 2),
  (1, 11, 0, 8),
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 2, 6),
  (1, 11, 2, 7),
  (1, 11, 2, 9),
  (1, 11, 2, 10),
  (1, 11, 2, 12),
  (1, 11, 2, 13),
  (1, 11, 3, 10),
  (1, 11, 3, 12),
  (1, 11, 6, 8),
  (1, 11, 7, 8)
]

def keysAtPart16 : Array (Key) := #[
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 12, 13),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 2, 4),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 12),
  (1, 13, 3, 4),
  (1, 13, 3, 8),
  (1, 13, 3, 10),
  (1, 13, 3, 12),
  (1, 13, 4, 7),
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 11),
  (1, 13, 4, 12),
  (1, 13, 7, 8),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 12)
]

def keysAtPart18 : Array (Key) := #[
  (1, 13, 8, 9),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 8, 12),
  (1, 13, 9, 10),
  (1, 13, 9, 12),
  (1, 13, 10, 11),
  (1, 13, 10, 12),
  (1, 13, 11, 12),
  (2, 10411, 0, 0),
  (2, 11177, 0, 0),
  (2, 10665, 0, 0),
  (2, 10409, 0, 0),
  (2, 10282, 0, 0),
  (2, 10283, 0, 0),
  (2, 10143, 0, 0),
  (2, 3162, 0, 0),
  (2, 602, 0, 0),
  (2, 12217, 0, 0),
  (2, 3166, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 11326, 0, 0),
  (2, 3102, 0, 0),
  (2, 4063, 0, 0),
  (2, 11193, 0, 0),
  (2, 1626, 0, 0),
  (2, 10296, 0, 0),
  (2, 11304, 0, 0),
  (2, 3517, 0, 0),
  (2, 12255, 0, 0),
  (2, 2090, 0, 0),
  (2, 10669, 0, 0),
  (2, 10794, 0, 0),
  (2, 2602, 0, 0),
  (2, 10286, 0, 0),
  (2, 11677, 0, 0),
  (2, 3999, 0, 0),
  (2, 10314, 0, 0),
  (2, 2731, 0, 0),
  (2, 10281, 0, 0),
  (2, 9629, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 2072, 0, 0),
  (2, 2126, 0, 0),
  (2, 2634, 0, 0),
  (2, 2218, 0, 0),
  (2, 2094, 0, 0),
  (2, 3132, 0, 0),
  (2, 11324, 0, 0),
  (2, 3100, 0, 0),
  (2, 11965, 0, 0),
  (2, 11949, 0, 0),
  (2, 10925, 0, 0),
  (2, 11050, 0, 0),
  (2, 10410, 0, 0),
  (2, 12201, 0, 0),
  (2, 8282, 0, 0),
  (2, 10173, 0, 0),
  (2, 3902, 0, 0),
  (2, 11356, 0, 0),
  (2, 2251, 0, 0),
  (2, 9149, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 12092, 0, 0),
  (2, 11582, 0, 0),
  (2, 3996, 0, 0),
  (2, 2104, 0, 0),
  (2, 1949, 0, 0),
  (2, 10538, 0, 0),
  (2, 2318, 0, 0),
  (2, 3023, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 320 then (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))) else (if i < 380 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(265, 261), (273, 265), (278, 273), (280, 277), (370, 0)],
  [(192, 201), (198, 205), (199, 209), (200, 215), (201, 217), (202, 221), (372, 0)],
  [(429, 203), (211, 207), (218, 215), (222, 219), (223, 223), (411, 0)],
  [(197, 201), (207, 205), (215, 209), (219, 215), (221, 217), (223, 221), (372, 0)],
  [(429, 203), (431, 223), (208, 207), (214, 219), (411, 0)],
  [(193, 201), (203, 205), (208, 209), (209, 215), (210, 217), (211, 221), (372, 0)],
  [(428, 279), (256, 259), (266, 263), (271, 275), (393, 0)],
  [(428, 279), (255, 259), (259, 263), (263, 275), (393, 0)],
  [(259, 261), (266, 265), (267, 273), (268, 277), (370, 0)],
  [(428, 279), (436, 263), (434, 265), (435, 261), (393, 258), (257, 273), (258, 277), (370, 0)],
  [(428, 279), (436, 263), (370, 276), (380, 258), (258, 0)],
  [(37, 37), (41, 39), (53, 55), (406, 0)],
  [(406, 54), (439, 43), (35, 29), (57, 45), (59, 47), (424, 0)],
  [(34, 29), (39, 37), (52, 43), (56, 45), (60, 49), (62, 55), (399, 0)],
  [(28, 29), (36, 39), (37, 43), (38, 45), (39, 51), (40, 55), (390, 0)],
  [(442, 37), (390, 38), (43, 47), (44, 49), (394, 130), (89, 113), (113, 139), (422, 0)],
  [(385, 368), (437, 372), (340, 0)],
  [(384, 68), (65, 57), (78, 67), (80, 71), (81, 73), (83, 79), (84, 83), (378, 0)],
  [(71, 59), (77, 65), (86, 75), (445, 0)],
  [(66, 67), (70, 79), (386, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(66, 59), (72, 65), (79, 75), (445, 0)],
  [(444, 384), (438, 272), (344, 369), (353, 373), (277, 277), (446, 83), (448, 67), (447, 59), (386, 78), (76, 65), (85, 75), (445, 0)],
  [(449, 274), (276, 273), (279, 277), (370, 0)],
  [(428, 279), (436, 263), (450, 264), (256, 259), (270, 273), (271, 275), (380, 0)],
  [(281, 281), (284, 291), (285, 295), (286, 297), (288, 303), (289, 307), (451, 260), (260, 265), (262, 273), (264, 277), (383, 0)],
  [(452, 283), (377, 292), (282, 281), (291, 291), (294, 295), (295, 297), (297, 303), (298, 307), (451, 260), (260, 265), (262, 273), (264, 277), (383, 0)],
  [(453, 298), (292, 291), (301, 303), (302, 307), (451, 260), (260, 265), (263, 275), (264, 277), (444, 384), (446, 83), (448, 67), (344, 369), (353, 373), (386, 78), (447, 59), (76, 65), (85, 75), (445, 0)],
  [(454, 366), (334, 369), (335, 373), (338, 385), (373, 0)],
  [(455, 382), (343, 369), (352, 373), (364, 385), (391, 0)],
  [(165, 173), (171, 175), (174, 177), (182, 183), (184, 185), (186, 187), (188, 189), (190, 195), (375, 0)],
  [(457, 191), (369, 178), (164, 173), (177, 185), (375, 0)],
  [(170, 175), (178, 179), (181, 183), (186, 191), (187, 195), (369, 0)],
  [(116, 141), (125, 145), (126, 149), (127, 155), (128, 157), (129, 159), (130, 161), (131, 165), (389, 0)],
  [(436, 263), (392, 144), (404, 158), (136, 0)],
  [(414, 146), (118, 141), (132, 145), (139, 155), (140, 157), (141, 159), (142, 161), (143, 165), (389, 0)],
  [(119, 141), (126, 143), (133, 145), (144, 155), (145, 157), (146, 159), (147, 161), (149, 165), (423, 0)],
  [(377, 298), (462, 306), (302, 0)],
  [(70, 59), (76, 65), (85, 75), (445, 0)],
  [(445, 74), (465, 79), (82, 69), (376, 0)],
  [(64, 57), (72, 67), (73, 71), (74, 73), (75, 75), (76, 79), (77, 83), (413, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(258, 259), (264, 261), (272, 265), (277, 273), (279, 275), (379, 0)],
  [(468, 277), (446, 83), (448, 67), (465, 79), (466, 58), (63, 57), (67, 71), (68, 73), (69, 75), (378, 0)],
  [(284, 283), (291, 293), (292, 299), (377, 0)],
  [(377, 298), (470, 291), (464, 148), (301, 303), (463, 0)],
  [(282, 281), (291, 291), (294, 295), (295, 297), (296, 299), (297, 303), (298, 307), (383, 0)],
  [(468, 277), (469, 64), (470, 291), (467, 260), (255, 259), (262, 273), (263, 275), (472, 293), (460, 143), (471, 282), (281, 281), (285, 295), (286, 297), (287, 299), (288, 303), (289, 307), (383, 0)],
  [(460, 143), (461, 164), (137, 145), (143, 147), (160, 159), (163, 163), (388, 0)],
  [(118, 147), (123, 163), (396, 0)],
  [(123, 141), (148, 149), (153, 155), (157, 157), (161, 161), (474, 0)],
  [(429, 203), (195, 201), (217, 219), (426, 0)],
  [(0, 7), (1, 11), (2, 23), (3, 27), (412, 0)],
  [(341, 369), (350, 373), (356, 381), (357, 383), (358, 385), (359, 389), (412, 0)],
  [(456, 388), (339, 367), (345, 369), (349, 371), (355, 373), (365, 383), (367, 385), (368, 387), (382, 0)],
  [(429, 203), (431, 223), (433, 207), (430, 221), (432, 209), (411, 218), (196, 201), (206, 205), (220, 217), (372, 0)],
  [(3, 5), (12, 9), (19, 13), (21, 17), (23, 19), (25, 21), (27, 25), (398, 0)],
  [(482, 27), (4, 7), (10, 11), (11, 23), (479, 0)],
  [(1, 5), (10, 9), (13, 13), (14, 17), (15, 19), (16, 21), (17, 25), (398, 0)],
  [(482, 27), (484, 11), (6, 7), (20, 23), (479, 0)],
  [(0, 5), (4, 9), (5, 13), (6, 17), (7, 19), (8, 21), (9, 25), (398, 0)],
  [(442, 37), (42, 39), (55, 49), (56, 51), (57, 55), (406, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(88, 113), (100, 117), (102, 127), (103, 129), (105, 133), (106, 135), (107, 139), (480, 0)],
  [(51, 49), (52, 51), (439, 0)],
  [(459, 187), (457, 191), (458, 194), (397, 178), (180, 0)],
  [(168, 175), (176, 179), (182, 191), (183, 195), (374, 0)],
  [(33, 29), (44, 39), (51, 43), (55, 45), (60, 51), (61, 55), (390, 0)],
  [(442, 37), (90, 113), (98, 115), (106, 125), (108, 127), (110, 129), (112, 131), (115, 139), (492, 49), (407, 0)],
  [(491, 183), (117, 145), (119, 149), (120, 157), (122, 161), (124, 165), (490, 0)],
  [(442, 37), (459, 187), (491, 183), (397, 144), (125, 143), (134, 155), (136, 159), (405, 0)],
  [(442, 37), (459, 187), (491, 183), (374, 194), (495, 156), (185, 185), (191, 193), (135, 145), (140, 147), (157, 163), (417, 0)],
  [(442, 37), (122, 141), (130, 143), (152, 155), (156, 157), (159, 159), (162, 165), (405, 0)],
  [(442, 37), (90, 113), (98, 115), (106, 125), (108, 127), (110, 129), (112, 131), (115, 139), (492, 49), (407, 0)],
  [(442, 37), (495, 148), (126, 143), (144, 155), (146, 159), (405, 0)],
  [(29, 29), (41, 43), (42, 45), (45, 51), (46, 55), (443, 0)],
  [(442, 37), (459, 187), (491, 183), (498, 135), (492, 49), (500, 39), (457, 191), (497, 161), (369, 194), (166, 173), (175, 177), (185, 185), (189, 189), (395, 138), (494, 141), (91, 113), (109, 127), (111, 129), (113, 131), (499, 156), (128, 143), (145, 149), (155, 159), (496, 40), (30, 29), (47, 43), (48, 45), (387, 0)],
  [(442, 37), (491, 183), (498, 135), (492, 49), (500, 39), (501, 54), (457, 191), (497, 161), (35, 29), (53, 43), (57, 45), (369, 194), (175, 177), (189, 189), (494, 141), (499, 156), (128, 143), (155, 159), (387, 0)],
  [(99, 115), (107, 125), (113, 131), (115, 135), (441, 0)],
  [(339, 367), (345, 369), (349, 371), (355, 373), (359, 379), (363, 381), (365, 383), (367, 385), (368, 387), (382, 0)],
  [(442, 37), (308, 309), (314, 313), (317, 315), (322, 323), (326, 325), (329, 327), (331, 329), (333, 335), (415, 0)],
  [(340, 369), (346, 371), (354, 387), (427, 0)],
  [(429, 203), (401, 264), (426, 268), (269, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(255, 261), (256, 265), (257, 273), (258, 277), (370, 0)],
  [(263, 261), (271, 265), (276, 273), (279, 277), (370, 0)],
  [(342, 369), (351, 373), (356, 379), (361, 385), (363, 389), (481, 0)],
  [(482, 27), (484, 11), (486, 7), (341, 369), (350, 373), (356, 381), (357, 383), (358, 385), (359, 389), (483, 9), (485, 17), (479, 22), (478, 5), (18, 13), (22, 19), (24, 21), (26, 25), (398, 0)],
  [(2, 5), (11, 9), (18, 13), (20, 17), (22, 19), (24, 21), (26, 25), (398, 0)],
  [(196, 201), (206, 205), (214, 209), (217, 215), (220, 217), (222, 221), (372, 0)],
  [(511, 379), (29, 29), (41, 43), (42, 45), (43, 47), (45, 51), (46, 55), (488, 125), (493, 135), (443, 114), (87, 113), (92, 117), (94, 127), (95, 129), (97, 133), (99, 139), (454, 0)],
  [(511, 379), (87, 113), (92, 117), (94, 127), (95, 129), (97, 133), (98, 135), (99, 139), (454, 0)],
  [(442, 37), (511, 379), (504, 389), (488, 125), (487, 45), (489, 43), (514, 39), (515, 115), (492, 49), (440, 50), (34, 29), (58, 47), (424, 0)],
  [(34, 29), (45, 39), (52, 43), (56, 45), (58, 47), (60, 49), (62, 55), (505, 0)],
  [(511, 379), (334, 369), (335, 373), (336, 381), (337, 383), (338, 385), (339, 389), (373, 0)],
  [(508, 259), (509, 275), (124, 141), (149, 149), (154, 155), (158, 157), (162, 161), (474, 0)],
  [(459, 187), (491, 183), (519, 165), (498, 135), (502, 178), (164, 173), (173, 177), (177, 185), (179, 189), (180, 195), (375, 0)],
  [(442, 37), (484, 11), (486, 7), (508, 259), (509, 275), (512, 23), (519, 165), (497, 161), (460, 143), (405, 154), (134, 145), (144, 149), (403, 0)],
  [(442, 37), (459, 187), (491, 183), (508, 259), (509, 275), (511, 379), (518, 367), (519, 165), (497, 161), (460, 143), (476, 163), (387, 28), (30, 41), (32, 47), (35, 55), (420, 388), (363, 381), (504, 138), (488, 125), (91, 113), (109, 127), (111, 129), (113, 131), (520, 174), (167, 179), (169, 185), (172, 193), (417, 0)],
  [(234, 231), (238, 235), (239, 239), (240, 245), (241, 247), (242, 251), (409, 0)],
  [(228, 225), (237, 231), (245, 235), (250, 239), (253, 247), (254, 251), (410, 0)],
  [(429, 203), (433, 207), (513, 219), (519, 165), (194, 201), (204, 205), (212, 215), (213, 217), (416, 0)],
  [(442, 37), (508, 259), (509, 275), (519, 165), (35, 29), (46, 39), (53, 43), (57, 45), (61, 49), (62, 51), (460, 143), (387, 0)],
  [(442, 37), (459, 187), (491, 183), (508, 259), (509, 275), (91, 113), (99, 115), (107, 125), (109, 127), (111, 129), (113, 131), (503, 51), (476, 163), (520, 174), (167, 179), (169, 185), (172, 193), (417, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(230, 227), (238, 233), (243, 237), (244, 245), (245, 249), (371, 0)],
  [(233, 227), (242, 233), (248, 237), (252, 245), (254, 249), (371, 0)],
  [(511, 379), (518, 367), (510, 381), (504, 389), (516, 382), (343, 369), (352, 373), (364, 385), (391, 0)],
  [(511, 379), (518, 367), (504, 389), (516, 382), (343, 369), (352, 373), (364, 385), (391, 0)],
  [(442, 37), (511, 379), (518, 367), (29, 39), (31, 45), (32, 47), (33, 49), (34, 51), (35, 55), (420, 0)],
  [(442, 37), (528, 235), (529, 251), (371, 236), (226, 225), (235, 231), (246, 239), (247, 247), (408, 0)],
  [(528, 235), (529, 251), (227, 225), (236, 231), (249, 239), (251, 247), (410, 0)],
  [(442, 37), (511, 379), (518, 367), (532, 29), (420, 44), (49, 43), (534, 245), (533, 232), (225, 225), (523, 0)],
  [(508, 259), (509, 275), (500, 114), (87, 113), (92, 117), (94, 127), (95, 129), (96, 131), (97, 133), (473, 264), (260, 261), (270, 273), (381, 0)],
  [(442, 37), (511, 379), (518, 367), (41, 39), (49, 45), (50, 47), (51, 49), (52, 51), (53, 55), (420, 0)],
  [(519, 165), (121, 141), (136, 145), (146, 149), (151, 155), (155, 157), (159, 161), (392, 0)],
  [(538, 159), (99, 115), (503, 51), (526, 55), (497, 161), (522, 44), (527, 40), (48, 0)],
  [(429, 203), (431, 223), (433, 207), (442, 37), (508, 259), (509, 275), (511, 379), (513, 219), (519, 165), (538, 159), (539, 139), (498, 135), (460, 143), (526, 55), (504, 389), (530, 214), (531, 380), (532, 29), (205, 205), (216, 217), (342, 369), (351, 373), (360, 383), (361, 385), (387, 44), (54, 47), (524, 249), (534, 245), (535, 226), (224, 225), (229, 233), (231, 237), (232, 239), (425, 0)],
  [(47, 41), (51, 49), (53, 55), (537, 388), (527, 139), (504, 0)],
  [(538, 159), (498, 135), (497, 161), (521, 156), (135, 145), (140, 147), (145, 149), (150, 155), (541, 43), (525, 209), (539, 139), (540, 220), (530, 214), (218, 0)],
  [(538, 159), (542, 48), (526, 55), (33, 29), (51, 43), (55, 45), (390, 0)],
  [(442, 37), (538, 159), (307, 309), (313, 313), (316, 315), (321, 323), (325, 325), (328, 327), (332, 335), (526, 55), (419, 0)],
  [(428, 279), (436, 263), (508, 259), (509, 275), (511, 379), (518, 367), (393, 372), (506, 0)],
  [(511, 379), (343, 369), (352, 373), (360, 381), (364, 385), (365, 389), (391, 0)],
  [(442, 37), (511, 379), (518, 367), (538, 159), (546, 383), (532, 29), (537, 43), (488, 125), (526, 55), (487, 45), (514, 39), (515, 115), (390, 50), (492, 49), (58, 47), (503, 139), (517, 333), (424, 134), (90, 113), (101, 117), (108, 127), (110, 129), (112, 131), (114, 133), (400, 302), (283, 281), (290, 285), (293, 291), (299, 295), (300, 297), (301, 299), (303, 307), (544, 329), (545, 384), (344, 369), (348, 371), (366, 387), (427, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(508, 259), (509, 275), (519, 165), (538, 159), (547, 334), (460, 143), (476, 163), (309, 309), (315, 313), (323, 323), (327, 325), (330, 327), (332, 329), (333, 333), (396, 146), (475, 141), (132, 145), (138, 149), (139, 155), (140, 157), (142, 161), (389, 0)],
  [(508, 259), (509, 275), (519, 165), (538, 159), (309, 309), (315, 313), (323, 323), (327, 325), (330, 327), (332, 329), (333, 333), (460, 143), (476, 163), (475, 141), (396, 146), (132, 145), (138, 149), (139, 155), (140, 157), (142, 161), (389, 0)],
  [(508, 259), (509, 275), (513, 219), (549, 335), (402, 312), (507, 320), (310, 0)],
  [(261, 261), (269, 265), (274, 273), (275, 277), (370, 0)],
  [(511, 379), (518, 367), (546, 383), (549, 335), (548, 388), (345, 369), (349, 371), (368, 387), (427, 0)],
  [(508, 259), (509, 275), (549, 335), (551, 269), (552, 380), (510, 214), (195, 201), (477, 320), (550, 324), (318, 0)],
  [(549, 335), (553, 326), (312, 313), (324, 325), (402, 0)],
  [(511, 379), (518, 367), (549, 335), (311, 313), (319, 325), (320, 327), (321, 329), (322, 333), (552, 380), (347, 371), (362, 387), (418, 0)],
  [(511, 379), (518, 367), (549, 335), (555, 323), (552, 380), (554, 308), (347, 371), (362, 387), (304, 313), (305, 325), (306, 327), (418, 0)],
  [(519, 165), (538, 159), (118, 141), (132, 145), (138, 149), (139, 155), (140, 157), (142, 161), (389, 0)],
  [(428, 279), (429, 203), (431, 223), (433, 207), (436, 263), (508, 259), (509, 275), (511, 379), (513, 219), (546, 383), (551, 269), (504, 389), (530, 214), (536, 124), (195, 201), (205, 205), (216, 217), (88, 113), (100, 117), (102, 127), (103, 129), (104, 131), (105, 133), (473, 264), (260, 261), (270, 273), (421, 0)],
  [(29, 29), (41, 43), (42, 45), (43, 47), (45, 51), (46, 55), (493, 135), (558, 138), (99, 115), (107, 125), (443, 0)],
  [(557, 147), (559, 39), (99, 115), (107, 125), (539, 48), (492, 0)],
  [(538, 159), (557, 147), (559, 39), (498, 135), (526, 55), (543, 140), (117, 145), (119, 149), (122, 161), (541, 43), (560, 139), (504, 389), (530, 214), (532, 29), (212, 209), (218, 221), (390, 44), (540, 48), (55, 0)],
  [(508, 259), (509, 275), (87, 113), (92, 117), (93, 125), (94, 127), (95, 129), (96, 131), (97, 133), (98, 135), (99, 139), (473, 264), (260, 261), (270, 273), (381, 0)],
  [(428, 279), (429, 203), (431, 223), (433, 207), (436, 263), (442, 37), (508, 259), (509, 275), (511, 379), (513, 219), (546, 383), (551, 269), (561, 50), (562, 115), (34, 29), (52, 43), (56, 45), (58, 47), (60, 49), (503, 139), (424, 124), (504, 389), (530, 214), (88, 113), (100, 117), (102, 127), (103, 129), (104, 131), (105, 133), (195, 201), (205, 205), (216, 217), (473, 264), (260, 261), (270, 273), (421, 0)],
  [(442, 37), (538, 159), (549, 335), (555, 323), (559, 39), (561, 50), (562, 115), (563, 134), (526, 55), (34, 29), (52, 43), (56, 45), (58, 47), (503, 139), (517, 333), (90, 113), (101, 117), (106, 125), (108, 127), (110, 129), (112, 131), (114, 133), (556, 328), (400, 302), (307, 309), (313, 313), (316, 315), (325, 325), (328, 327), (283, 281), (290, 285), (293, 291), (299, 295), (300, 297), (301, 299), (303, 307), (419, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 488 then (if i < 448 then hintsAtPart0[i-428]?.getD [] else (if i < 468 then hintsAtPart1[i-448]?.getD [] else hintsAtPart2[i-468]?.getD [])) else (if i < 528 then (if i < 508 then hintsAtPart3[i-488]?.getD [] else hintsAtPart4[i-508]?.getD []) else (if i < 548 then hintsAtPart5[i-528]?.getD [] else hintsAtPart6[i-548]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (428+i)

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
theorem allSeedsChunk352 : (List.range' 352 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk368 : (List.range' 368 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk384 : (List.range' 384 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk400 : (List.range' 400 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk416 : (List.range' 416 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 428) : testSeed i = true := by
  have partition : List.range 428 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 12) := by decide +kernel
  have all : (List.range 428).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416]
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
theorem allRupChunk72 : (List.range' 72 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk84 : (List.range' 84 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk96 : (List.range' 96 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk108 : (List.range' 108 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk120 : (List.range' 120 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk132 : (List.range' 132 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 137) : testRup i = true := by
  have partition : List.range 137 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 5) := by decide +kernel
  have all : (List.range 137).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 428 564 allSeeds
  · intro j lo hi
    have check := allRup (j-428) (by omega)
    have e : 428+(j-428) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29963_aux

theorem PEqualNP.Outside.L_lib_29963 :
    let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 12], [6, 13], [0, 1], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [5, 6], [0, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29963_aux.verified M hM
