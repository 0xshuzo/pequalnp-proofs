import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30660_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 5], [5, 6], [6, 15], [7, 16], [8, 9], [17, 18], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [3, 4], [6, 7], [7, 8], [9, 10, 18], [9, 10], [0, 1]]
def n : ℕ := 20
def s : ℕ := 0
def t : ℕ := 17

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
  [41, 49],
  [41, 51],
  [41, 53],
  [41, 57],
  [41, 61],
  [41, 65],
  [41, 69],
  [41, 71],
  [41, 73],
  [41, 75],
  [41, 77],
  [41, 79],
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 57],
  [47, 61],
  [47, 65],
  [47, 69],
  [47, 73]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [47, 75],
  [47, 77],
  [47, 79],
  [49, 55],
  [49, 59],
  [49, 63],
  [51, 55],
  [51, 59],
  [51, 63],
  [51, 69],
  [53, 55],
  [53, 59],
  [53, 63],
  [55, 57],
  [55, 61],
  [55, 65],
  [55, 69],
  [55, 73],
  [55, 75],
  [55, 77]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [55, 79],
  [57, 59],
  [59, 61],
  [59, 65],
  [59, 69],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 77],
  [59, 79],
  [63, 65],
  [63, 69],
  [63, 71],
  [63, 73],
  [69, 71],
  [121, 123],
  [121, 133],
  [121, 137],
  [121, 139],
  [121, 141]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [121, 145],
  [121, 147],
  [121, 151],
  [121, 153],
  [121, 155],
  [121, 157],
  [121, 159],
  [123, 125],
  [123, 135],
  [123, 143],
  [123, 149],
  [125, 133],
  [125, 135],
  [125, 137],
  [125, 139],
  [125, 141],
  [125, 145],
  [125, 147],
  [125, 151],
  [125, 153]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [125, 155],
  [125, 157],
  [125, 159],
  [133, 135],
  [133, 139],
  [133, 141],
  [133, 143],
  [133, 145],
  [133, 147],
  [133, 149],
  [135, 137],
  [135, 141],
  [135, 143],
  [135, 145],
  [135, 147],
  [135, 149],
  [135, 151],
  [135, 153],
  [135, 155],
  [135, 157]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [135, 159],
  [137, 139],
  [137, 145],
  [137, 149],
  [137, 151],
  [139, 143],
  [139, 149],
  [139, 151],
  [139, 153],
  [139, 155],
  [139, 157],
  [141, 143],
  [141, 149],
  [141, 151],
  [143, 145],
  [143, 147],
  [143, 151],
  [143, 159],
  [145, 149],
  [145, 151]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [145, 153],
  [145, 155],
  [145, 157],
  [147, 149],
  [147, 151],
  [149, 151],
  [149, 153],
  [149, 155],
  [149, 157],
  [149, 159],
  [151, 153],
  [151, 155],
  [151, 157],
  [201, 203],
  [201, 207],
  [201, 217],
  [201, 219],
  [201, 221],
  [201, 223],
  [201, 225]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [201, 227],
  [201, 233],
  [201, 235],
  [201, 237],
  [201, 239],
  [203, 205],
  [203, 209],
  [203, 215],
  [203, 219],
  [203, 229],
  [205, 207],
  [205, 215],
  [205, 217],
  [205, 219],
  [205, 221],
  [205, 223],
  [205, 225],
  [205, 227],
  [205, 233],
  [205, 235]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [205, 237],
  [205, 239],
  [207, 209],
  [207, 215],
  [207, 219],
  [207, 229],
  [209, 217],
  [209, 219],
  [209, 221],
  [209, 223],
  [209, 225],
  [209, 227],
  [209, 233],
  [209, 235],
  [209, 237],
  [209, 239],
  [215, 217],
  [215, 219],
  [215, 221],
  [215, 223]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [215, 225],
  [215, 227],
  [215, 233],
  [215, 235],
  [215, 237],
  [215, 239],
  [217, 219],
  [217, 229],
  [219, 221],
  [219, 223],
  [219, 225],
  [219, 227],
  [219, 233],
  [219, 235],
  [219, 237],
  [219, 239],
  [221, 229],
  [223, 225],
  [223, 227],
  [223, 233]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [223, 235],
  [223, 237],
  [225, 229],
  [227, 229],
  [229, 233],
  [229, 235],
  [229, 237],
  [229, 239],
  [281, 283],
  [281, 287],
  [281, 291],
  [281, 301],
  [281, 305],
  [281, 307],
  [281, 311],
  [281, 315],
  [281, 317],
  [281, 319],
  [283, 285],
  [283, 289]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [283, 293],
  [283, 303],
  [283, 309],
  [283, 313],
  [283, 317],
  [285, 287],
  [285, 291],
  [285, 301],
  [285, 305],
  [285, 307],
  [285, 311],
  [285, 315],
  [285, 317],
  [285, 319],
  [287, 289],
  [287, 293],
  [287, 303],
  [287, 309],
  [287, 313],
  [287, 317]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [289, 291],
  [289, 301],
  [289, 305],
  [289, 307],
  [289, 311],
  [289, 315],
  [289, 317],
  [289, 319],
  [291, 293],
  [291, 303],
  [291, 309],
  [291, 313],
  [291, 317],
  [293, 301],
  [293, 305],
  [293, 307],
  [293, 311],
  [293, 315],
  [293, 317],
  [293, 319]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [301, 303],
  [301, 309],
  [301, 313],
  [301, 317],
  [303, 305],
  [303, 307],
  [303, 311],
  [303, 315],
  [303, 317],
  [303, 319],
  [305, 309],
  [305, 313],
  [305, 317],
  [307, 309],
  [307, 313],
  [307, 317],
  [309, 311],
  [309, 315],
  [309, 317],
  [309, 319]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [311, 313],
  [311, 317],
  [313, 315],
  [313, 317],
  [313, 319],
  [315, 317],
  [317, 319],
  [323, 339],
  [327, 339],
  [331, 339],
  [335, 339],
  [339, 341],
  [339, 345],
  [339, 347],
  [339, 351],
  [339, 359],
  [363, 365],
  [363, 369],
  [363, 373],
  [363, 377]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [363, 389],
  [363, 393],
  [363, 397],
  [365, 367],
  [365, 371],
  [365, 373],
  [365, 375],
  [365, 377],
  [365, 383],
  [365, 385],
  [365, 387],
  [365, 391],
  [365, 393],
  [365, 397],
  [365, 399],
  [367, 369],
  [367, 373],
  [367, 377],
  [367, 389],
  [367, 393]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [367, 397],
  [369, 371],
  [369, 375],
  [369, 383],
  [369, 385],
  [369, 387],
  [369, 391],
  [369, 397],
  [369, 399],
  [371, 373],
  [371, 377],
  [371, 389],
  [371, 393],
  [371, 397],
  [373, 375],
  [373, 383],
  [373, 385],
  [373, 387],
  [373, 389],
  [373, 391]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [373, 397],
  [373, 399],
  [375, 377],
  [375, 389],
  [375, 393],
  [375, 397],
  [377, 383],
  [377, 385],
  [377, 387],
  [377, 389],
  [377, 391],
  [377, 397],
  [377, 399],
  [383, 385],
  [383, 389],
  [383, 393],
  [383, 397],
  [383, 399],
  [385, 389],
  [385, 393]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [385, 397],
  [387, 389],
  [387, 393],
  [387, 397],
  [389, 391],
  [389, 393],
  [389, 397],
  [389, 399],
  [391, 393],
  [391, 397],
  [393, 397],
  [393, 399],
  [397, 399],
  [521, 529],
  [521, 531],
  [521, 533],
  [521, 535],
  [521, 537],
  [521, 539],
  [521, 541]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [521, 543],
  [521, 545],
  [521, 549],
  [521, 551],
  [521, 553],
  [521, 555],
  [521, 559],
  [529, 531],
  [529, 535],
  [529, 539],
  [529, 543],
  [529, 545],
  [529, 549],
  [529, 551],
  [529, 557],
  [531, 535],
  [531, 539],
  [531, 543],
  [531, 549],
  [535, 543]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [535, 549],
  [535, 551],
  [539, 543],
  [539, 549],
  [539, 551],
  [543, 545],
  [543, 549],
  [543, 551],
  [543, 555],
  [543, 557],
  [545, 549],
  [549, 551],
  [549, 557],
  [601, 603],
  [601, 617],
  [601, 619],
  [601, 621],
  [601, 625],
  [601, 627],
  [601, 633]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [601, 635],
  [601, 637],
  [601, 639],
  [603, 605],
  [603, 609],
  [603, 623],
  [603, 629],
  [605, 617],
  [605, 619],
  [605, 621],
  [605, 625],
  [605, 627],
  [605, 633],
  [605, 635],
  [605, 637],
  [605, 639],
  [609, 617],
  [609, 619],
  [609, 621],
  [609, 625]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [609, 627],
  [609, 633],
  [609, 635],
  [609, 637],
  [609, 639],
  [617, 623],
  [617, 629],
  [619, 621],
  [619, 623],
  [619, 625],
  [619, 629],
  [619, 633],
  [619, 639],
  [621, 623],
  [621, 625],
  [621, 629],
  [621, 633],
  [623, 625],
  [623, 627],
  [623, 633]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [623, 635],
  [623, 637],
  [623, 639],
  [625, 629],
  [625, 637],
  [625, 639],
  [627, 629],
  [629, 633],
  [629, 635],
  [629, 637],
  [629, 639],
  [633, 637],
  [633, 639],
  [765, 779],
  [767, 779],
  [767, 783],
  [767, 787],
  [767, 797],
  [769, 779],
  [771, 779]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [771, 783],
  [771, 787],
  [771, 797],
  [773, 779],
  [775, 779],
  [775, 783],
  [775, 787],
  [775, 797],
  [779, 783],
  [779, 785],
  [779, 787],
  [779, 789],
  [779, 791],
  [779, 793],
  [783, 785],
  [783, 787],
  [783, 791],
  [783, 797],
  [787, 791],
  [787, 797]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [791, 797],
  [364, 368, 372, 376, 382, 388, 392, 396, 398],
  [766, 770, 774, 778, 782, 786, 790],
  [120, 124, 134, 138, 142, 148, 202, 206, 216, 220, 224, 226, 232, 234, 236, 238],
  [200, 204, 208, 214, 218, 222, 228, 232],
  [200, 204, 208, 214, 218, 222, 228],
  [120, 124, 134, 138, 144, 148, 150],
  [46, 48, 50, 52, 54, 56, 58, 64, 68, 70, 72, 74, 76, 362, 382, 398],
  [40, 46, 48, 50, 52, 54, 58, 64, 68, 70, 72],
  [364, 368, 372, 376, 384, 388, 392, 396, 398],
  [364, 368, 372, 376, 382, 388, 392, 396],
  [200, 204, 208, 214, 218, 224, 228, 232],
  [40, 46, 50, 54, 58, 62, 70],
  [40, 46, 54, 58, 62, 68, 122, 132, 136, 140, 144, 150, 152, 154, 156, 158],
  [120, 124, 132, 134, 142, 148, 150, 152, 282, 286, 300, 304, 306, 314, 316, 318],
  [280, 284, 288, 292, 302, 308, 312, 316],
  [120, 124, 142, 148, 202, 206, 214, 216, 218, 220, 224, 226, 232, 234, 236, 238],
  [284, 288, 292, 304, 308, 312, 314, 362, 366, 370, 374, 382, 386, 390, 396, 398],
  [200, 204, 208, 214, 222, 228, 232, 282, 286, 290, 300, 304, 306, 314, 316, 318],
  [600, 604, 608, 618, 622, 624, 628, 632]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [362, 372, 376, 382, 386, 392, 396, 398, 528, 530, 534, 538, 544, 548, 550, 554],
  [520, 530, 534, 538, 544, 548, 550, 556],
  [282, 286, 290, 300, 304, 306, 310, 314, 316, 318, 600, 604, 608, 622, 628, 632],
  [520, 530, 534, 538, 544, 550, 556],
  [46, 48, 50, 52, 54, 56, 60, 64, 68, 70, 72, 74, 78, 778, 782, 796],
  [766, 770, 774, 778, 784, 786, 790, 796],
  [300, 314, 316, 318, 764, 766, 768, 770, 772, 774, 782, 784, 786, 788, 790, 792],
  [338, 362, 364, 366, 368, 370, 372, 374, 376, 382, 384, 386, 388, 390, 392, 398],
  [280, 284, 288, 292, 302, 308, 312, 322, 326, 330, 334, 340, 344, 346, 350, 358],
  [48, 52, 56, 60, 64, 68, 72, 74, 76, 78, 766, 770, 774, 778, 782, 790],
  [528, 530, 532, 534, 536, 540, 544, 548, 550, 552, 554, 558, 778, 782, 786, 796],
  [122, 132, 136, 140, 144, 146, 150, 152, 154, 156, 158, 520, 534, 538, 542, 548],
  [600, 604, 608, 618, 622, 628, 636],
  [132, 134, 136, 138, 150, 152, 154, 156, 362, 364, 366, 382, 384, 386, 388, 398],
  [520, 528, 530, 542, 548, 550, 602, 616, 618, 620, 624, 626, 632, 634, 636, 638],
  [383],
  [203, 208, 214, 218, 222, 228, 232],
  [208, 214, 218, 222, 228, 232, 134, 138, 142, 148, 120, 124, 216, 220, 224, 226, 234, 236, 238],
  [209, 216, 138, 142, 148, 120, 124, 134, 220, 224, 226, 232, 234, 236, 238],
  [216, 218, 138, 142, 148, 120, 124, 220, 224, 226, 232, 234, 236, 238, 134, 222, 228]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [218, 220, 228, 232, 138, 142, 148, 120, 124, 222, 224, 226, 234, 236, 238, 134],
  [219, 222, 228, 232, 282, 286, 290, 300, 304, 306, 314, 316, 318],
  [222, 224, 232, 282, 286, 290, 300, 304, 306, 314, 316, 318, 138, 142, 148, 120, 124, 228, 226, 234, 236, 238, 134],
  [224, 226, 138, 142, 148, 120, 124, 134, 232, 234, 236, 238, 282, 286, 290, 300, 304, 306, 314, 316, 318, 228],
  [225],
  [531, 136, 140, 144, 146, 122, 152, 154, 156, 158, 132, 150],
  [548, 520, 376, 396, 398, 392, 372, 362, 534, 538, 136, 140, 144, 146, 122, 152, 154, 156, 158, 132, 150, 386],
  [520, 538, 534, 376, 396, 398, 392, 372, 362, 136, 140, 144, 146, 122, 152, 154, 156, 158, 132, 150, 386],
  [538, 534, 376, 396, 398, 392, 372, 362, 386, 136, 140, 144, 146, 122, 152, 154, 156, 158, 132, 150],
  [605, 542, 530, 528, 550, 520, 548],
  [639],
  [601, 624, 528, 550, 520, 548, 542, 618, 530, 632],
  [621],
  [623, 542, 550, 520, 548, 528, 618, 624, 530, 632],
  [627, 622, 600, 618, 624, 604, 632],
  [609, 542, 550, 520, 548, 528, 618, 624, 530, 632, 626],
  [542, 528, 550, 520, 548, 530, 618, 624, 632, 604, 600],
  [543],
  [528, 548, 550, 520, 530, 618, 624, 632],
  [529]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [549],
  [625],
  [618, 550, 530, 520],
  [311],
  [319],
  [291],
  [628, 622, 600, 608, 604, 300, 306, 314, 316, 304, 286, 282],
  [145, 314, 316, 306, 282, 286, 300, 304],
  [520, 136, 144, 146, 122, 152, 154, 156, 158, 132, 150, 140, 618, 632],
  [399],
  [123, 152, 132, 150, 282, 286, 300, 304, 306, 314, 316],
  [147, 134, 150, 132, 152, 282, 286, 300, 304, 306, 314, 316],
  [535, 300, 306, 314, 316, 304, 286, 282],
  [619, 300, 306, 314, 316, 304, 286, 282],
  [141, 124, 150, 132, 152, 282, 286, 300, 304, 306, 314, 316],
  [159, 120, 150, 124, 132, 152, 282, 286, 300, 304, 306, 314, 316],
  [153],
  [377, 136, 138, 134, 154, 156, 132, 150],
  [393, 362, 138, 134, 154, 156, 132, 150, 386, 136],
  [385]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [367],
  [521, 122, 396, 136, 156, 376, 362, 372, 386, 392, 144, 146, 140, 158, 154, 132, 150],
  [155],
  [317, 370, 386, 374, 396, 362, 390],
  [315],
  [307],
  [301],
  [287],
  [387],
  [137, 282, 304, 316],
  [633],
  [156, 146, 144, 122, 158, 132, 150, 140, 136, 618, 376, 396, 392, 372, 362],
  [157, 304, 282, 316],
  [147, 304, 316, 282],
  [141, 304, 316, 282],
  [132, 150, 316, 304, 282, 376, 396, 392, 372, 362],
  [205, 142, 120, 148, 124],
  [235],
  [227],
  [397, 138, 132, 150, 136, 134, 156]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [362, 138, 132, 150, 134, 316, 304, 282],
  [149, 304, 316, 282],
  [363],
  [237],
  [228, 214, 218, 232, 124, 148, 134, 138, 142, 282, 304, 316, 120],
  [214, 218, 148, 124, 304, 282, 120, 316, 232, 134, 138, 142],
  [215, 124, 148, 120, 138, 134, 142],
  [304, 282, 232, 316, 148, 124, 120, 134, 138, 142],
  [305],
  [283],
  [143, 316],
  [138, 124, 134, 120, 316],
  [124, 120, 316, 134],
  [125, 316],
  [134, 316],
  [782, 786, 778, 530, 534, 536, 540, 544, 532, 550, 552, 554, 558],
  [786, 784, 778, 530, 534, 536, 540, 544, 532, 550, 552, 554, 558],
  [51, 158, 156, 122, 132, 136, 140, 144, 150],
  [62, 54, 58, 40, 46, 122, 132, 136, 140, 144, 150, 156, 158],
  [54, 40, 46, 58, 122, 132, 136, 140, 144, 150, 156, 158]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [778, 774, 60, 64, 48, 72, 56, 76, 78, 68, 74, 770, 766, 782, 52, 530, 534, 536, 540, 544, 532, 550, 552, 554, 558],
  [774, 766, 770, 782, 316, 60, 64, 48, 72, 56, 76, 78, 68, 74, 52],
  [775, 558, 530, 534, 536, 540, 544, 532, 550, 552, 554],
  [61, 158, 122, 132, 136, 140, 144, 150, 156],
  [79, 158, 156, 122, 132, 136, 140, 144, 150],
  [58, 46, 54, 122, 132, 136, 140, 144, 150, 156, 158],
  [782, 778, 530, 534, 536, 540, 544, 532, 550, 552, 554, 558, 50, 60, 78, 54, 46, 64, 68, 52, 72, 56, 74, 48, 70],
  [778, 46, 534, 536, 540, 544, 532, 550, 552, 554, 558, 50, 60, 78, 54, 530, 64, 68, 52, 72, 56, 74, 48, 70],
  [46, 54, 316],
  [779, 74, 316, 52, 48, 64, 76, 72, 68, 56],
  [782, 74, 316, 48, 64, 76, 72, 68, 56, 52],
  [47, 316],
  [316],
  [339],
  [397],
  [393],
  [375],
  [389],
  [371],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 560 then (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 600 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 10),
  (1, 1, 0, 12),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 17),
  (1, 1, 0, 18),
  (1, 1, 0, 19),
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 8),
  (1, 1, 3, 10),
  (1, 1, 3, 12),
  (1, 1, 3, 14),
  (1, 1, 3, 16)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 3, 17),
  (1, 1, 3, 18),
  (1, 1, 3, 19),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 5, 7),
  (1, 1, 5, 9),
  (1, 1, 5, 11),
  (1, 1, 5, 14),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 7, 8),
  (1, 1, 7, 10),
  (1, 1, 7, 12),
  (1, 1, 7, 14),
  (1, 1, 7, 16),
  (1, 1, 7, 17),
  (1, 1, 7, 18)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 7, 19),
  (1, 1, 8, 9),
  (1, 1, 9, 10),
  (1, 1, 9, 12),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 9, 16),
  (1, 1, 9, 17),
  (1, 1, 9, 18),
  (1, 1, 9, 19),
  (1, 1, 11, 12),
  (1, 1, 11, 14),
  (1, 1, 11, 15),
  (1, 1, 11, 16),
  (1, 1, 14, 15),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 15),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 0, 18),
  (1, 3, 0, 19),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 11),
  (1, 3, 1, 14),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 15),
  (1, 3, 2, 16)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 14),
  (1, 3, 7, 8),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 16),
  (1, 3, 7, 17),
  (1, 3, 7, 18)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 7, 19),
  (1, 3, 8, 9),
  (1, 3, 8, 12),
  (1, 3, 8, 14),
  (1, 3, 8, 15),
  (1, 3, 9, 11),
  (1, 3, 9, 14),
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 9, 17),
  (1, 3, 9, 18),
  (1, 3, 10, 11),
  (1, 3, 10, 14),
  (1, 3, 10, 15),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 15),
  (1, 3, 11, 19),
  (1, 3, 12, 14),
  (1, 3, 12, 15)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 12, 16),
  (1, 3, 12, 17),
  (1, 3, 12, 18),
  (1, 3, 13, 14),
  (1, 3, 13, 15),
  (1, 3, 14, 15),
  (1, 3, 14, 16),
  (1, 3, 14, 17),
  (1, 3, 14, 18),
  (1, 3, 14, 19),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 15, 18),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 0, 13),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 0, 19),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 9),
  (1, 5, 1, 14),
  (1, 5, 2, 3),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 16),
  (1, 5, 2, 17)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 2, 18),
  (1, 5, 2, 19),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 9),
  (1, 5, 3, 14),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 18),
  (1, 5, 4, 19),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 16),
  (1, 5, 7, 17),
  (1, 5, 7, 18),
  (1, 5, 7, 19),
  (1, 5, 8, 9),
  (1, 5, 8, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 16),
  (1, 5, 9, 17),
  (1, 5, 9, 18),
  (1, 5, 9, 19),
  (1, 5, 10, 14),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 11, 16)
]

def keysAtPart10 : Array (Key) := #[
  (1, 5, 11, 17),
  (1, 5, 11, 18),
  (1, 5, 12, 14),
  (1, 5, 13, 14),
  (1, 5, 14, 16),
  (1, 5, 14, 17),
  (1, 5, 14, 18),
  (1, 5, 14, 19),
  (1, 7, 0, 1),
  (1, 7, 0, 3),
  (1, 7, 0, 5),
  (1, 7, 0, 10),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 15),
  (1, 7, 0, 17),
  (1, 7, 0, 18),
  (1, 7, 0, 19),
  (1, 7, 1, 2),
  (1, 7, 1, 4)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 1, 6),
  (1, 7, 1, 11),
  (1, 7, 1, 14),
  (1, 7, 1, 16),
  (1, 7, 1, 18),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 10),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 15),
  (1, 7, 2, 17),
  (1, 7, 2, 18),
  (1, 7, 2, 19),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 11),
  (1, 7, 3, 14),
  (1, 7, 3, 16),
  (1, 7, 3, 18)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 15),
  (1, 7, 4, 17),
  (1, 7, 4, 18),
  (1, 7, 4, 19),
  (1, 7, 5, 6),
  (1, 7, 5, 11),
  (1, 7, 5, 14),
  (1, 7, 5, 16),
  (1, 7, 5, 18),
  (1, 7, 6, 10),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 15),
  (1, 7, 6, 17),
  (1, 7, 6, 18),
  (1, 7, 6, 19)
]

def keysAtPart13 : Array (Key) := #[
  (1, 7, 10, 11),
  (1, 7, 10, 14),
  (1, 7, 10, 16),
  (1, 7, 10, 18),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 15),
  (1, 7, 11, 17),
  (1, 7, 11, 18),
  (1, 7, 11, 19),
  (1, 7, 12, 14),
  (1, 7, 12, 16),
  (1, 7, 12, 18),
  (1, 7, 13, 14),
  (1, 7, 13, 16),
  (1, 7, 13, 18),
  (1, 7, 14, 15),
  (1, 7, 14, 17),
  (1, 7, 14, 18),
  (1, 7, 14, 19)
]

def keysAtPart14 : Array (Key) := #[
  (1, 7, 15, 16),
  (1, 7, 15, 18),
  (1, 7, 16, 17),
  (1, 7, 16, 18),
  (1, 7, 16, 19),
  (1, 7, 17, 18),
  (1, 7, 18, 19),
  (1, 8, 1, 9),
  (1, 8, 3, 9),
  (1, 8, 5, 9),
  (1, 8, 7, 9),
  (1, 8, 9, 10),
  (1, 8, 9, 12),
  (1, 8, 9, 13),
  (1, 8, 9, 15),
  (1, 8, 9, 19),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 1, 14),
  (1, 9, 1, 16),
  (1, 9, 1, 18),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 7),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 15),
  (1, 9, 2, 16),
  (1, 9, 2, 18),
  (1, 9, 2, 19),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 14),
  (1, 9, 3, 16)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 3, 18),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 15),
  (1, 9, 4, 18),
  (1, 9, 4, 19),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 14),
  (1, 9, 5, 16),
  (1, 9, 5, 18),
  (1, 9, 6, 7),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 15)
]

def keysAtPart17 : Array (Key) := #[
  (1, 9, 6, 18),
  (1, 9, 6, 19),
  (1, 9, 7, 8),
  (1, 9, 7, 14),
  (1, 9, 7, 16),
  (1, 9, 7, 18),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 18),
  (1, 9, 8, 19),
  (1, 9, 11, 12),
  (1, 9, 11, 14),
  (1, 9, 11, 16),
  (1, 9, 11, 18),
  (1, 9, 11, 19),
  (1, 9, 12, 14),
  (1, 9, 12, 16)
]

def keysAtPart18 : Array (Key) := #[
  (1, 9, 12, 18),
  (1, 9, 13, 14),
  (1, 9, 13, 16),
  (1, 9, 13, 18),
  (1, 9, 14, 15),
  (1, 9, 14, 16),
  (1, 9, 14, 18),
  (1, 9, 14, 19),
  (1, 9, 15, 16),
  (1, 9, 15, 18),
  (1, 9, 16, 18),
  (1, 9, 16, 19),
  (1, 9, 18, 19),
  (1, 13, 0, 4),
  (1, 13, 0, 5),
  (1, 13, 0, 6),
  (1, 13, 0, 7),
  (1, 13, 0, 8),
  (1, 13, 0, 9),
  (1, 13, 0, 10)
]

def keysAtPart19 : Array (Key) := #[
  (1, 13, 0, 11),
  (1, 13, 0, 12),
  (1, 13, 0, 14),
  (1, 13, 0, 15),
  (1, 13, 0, 16),
  (1, 13, 0, 17),
  (1, 13, 0, 19),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 9),
  (1, 13, 4, 11),
  (1, 13, 4, 12),
  (1, 13, 4, 14),
  (1, 13, 4, 15),
  (1, 13, 4, 18),
  (1, 13, 5, 7),
  (1, 13, 5, 9),
  (1, 13, 5, 11),
  (1, 13, 5, 14),
  (1, 13, 7, 11)
]

def keysAtPart20 : Array (Key) := #[
  (1, 13, 7, 14),
  (1, 13, 7, 15),
  (1, 13, 9, 11),
  (1, 13, 9, 14),
  (1, 13, 9, 15),
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 11, 15),
  (1, 13, 11, 17),
  (1, 13, 11, 18),
  (1, 13, 12, 14),
  (1, 13, 14, 15),
  (1, 13, 14, 18),
  (1, 15, 0, 1),
  (1, 15, 0, 8),
  (1, 15, 0, 9),
  (1, 15, 0, 10),
  (1, 15, 0, 12),
  (1, 15, 0, 13),
  (1, 15, 0, 16)
]

def keysAtPart21 : Array (Key) := #[
  (1, 15, 0, 17),
  (1, 15, 0, 18),
  (1, 15, 0, 19),
  (1, 15, 1, 2),
  (1, 15, 1, 4),
  (1, 15, 1, 11),
  (1, 15, 1, 14),
  (1, 15, 2, 8),
  (1, 15, 2, 9),
  (1, 15, 2, 10),
  (1, 15, 2, 12),
  (1, 15, 2, 13),
  (1, 15, 2, 16),
  (1, 15, 2, 17),
  (1, 15, 2, 18),
  (1, 15, 2, 19),
  (1, 15, 4, 8),
  (1, 15, 4, 9),
  (1, 15, 4, 10),
  (1, 15, 4, 12)
]

def keysAtPart22 : Array (Key) := #[
  (1, 15, 4, 13),
  (1, 15, 4, 16),
  (1, 15, 4, 17),
  (1, 15, 4, 18),
  (1, 15, 4, 19),
  (1, 15, 8, 11),
  (1, 15, 8, 14),
  (1, 15, 9, 10),
  (1, 15, 9, 11),
  (1, 15, 9, 12),
  (1, 15, 9, 14),
  (1, 15, 9, 16),
  (1, 15, 9, 19),
  (1, 15, 10, 11),
  (1, 15, 10, 12),
  (1, 15, 10, 14),
  (1, 15, 10, 16),
  (1, 15, 11, 12),
  (1, 15, 11, 13),
  (1, 15, 11, 16)
]

def keysAtPart23 : Array (Key) := #[
  (1, 15, 11, 17),
  (1, 15, 11, 18),
  (1, 15, 11, 19),
  (1, 15, 12, 14),
  (1, 15, 12, 18),
  (1, 15, 12, 19),
  (1, 15, 13, 14),
  (1, 15, 14, 16),
  (1, 15, 14, 17),
  (1, 15, 14, 18),
  (1, 15, 14, 19),
  (1, 15, 16, 18),
  (1, 15, 16, 19),
  (1, 19, 2, 9),
  (1, 19, 3, 9),
  (1, 19, 3, 11),
  (1, 19, 3, 13),
  (1, 19, 3, 18),
  (1, 19, 4, 9),
  (1, 19, 5, 9)
]

def keysAtPart24 : Array (Key) := #[
  (1, 19, 5, 11),
  (1, 19, 5, 13),
  (1, 19, 5, 18),
  (1, 19, 6, 9),
  (1, 19, 7, 9),
  (1, 19, 7, 11),
  (1, 19, 7, 13),
  (1, 19, 7, 18),
  (1, 19, 9, 11),
  (1, 19, 9, 12),
  (1, 19, 9, 13),
  (1, 19, 9, 14),
  (1, 19, 9, 15),
  (1, 19, 9, 16),
  (1, 19, 11, 12),
  (1, 19, 11, 13),
  (1, 19, 11, 15),
  (1, 19, 11, 18),
  (1, 19, 13, 15),
  (1, 19, 13, 18)
]

def keysAtPart25 : Array (Key) := #[
  (1, 19, 15, 18),
  (2, 871765, 0, 0),
  (2, 43691, 0, 0),
  (2, 19125, 0, 0),
  (2, 117461, 0, 0),
  (2, 51925, 0, 0),
  (2, 53941, 0, 0),
  (2, 527363, 0, 0),
  (2, 127741, 0, 0),
  (2, 873813, 0, 0),
  (2, 347477, 0, 0),
  (2, 119509, 0, 0),
  (2, 43693, 0, 0),
  (2, 27277, 0, 0),
  (2, 116981, 0, 0),
  (2, 346965, 0, 0),
  (2, 18485, 0, 0),
  (2, 830635, 0, 0),
  (2, 116949, 0, 0),
  (2, 88789, 0, 0)
]

def keysAtPart26 : Array (Key) := #[
  (2, 863555, 0, 0),
  (2, 316077, 0, 0),
  (2, 84181, 0, 0),
  (2, 299693, 0, 0),
  (2, 264707, 0, 0),
  (2, 307883, 0, 0),
  (2, 129279, 0, 0),
  (2, 654847, 0, 0),
  (2, 84821, 0, 0),
  (2, 35499, 0, 0),
  (2, 272899, 0, 0),
  (2, 19085, 0, 0),
  (2, 281301, 0, 0),
  (2, 556047, 0, 0),
  (2, 51261, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 400 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 360 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)))) else (if i < 460 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))) else (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(308, 365), (323, 369), (335, 373), (346, 377), (353, 385), (354, 389), (355, 393), (356, 397), (357, 399), (509, 0)],
  [(133, 201), (145, 205), (504, 0)],
  [(536, 203), (503, 206), (134, 201), (150, 205), (504, 0)],
  [(146, 203), (162, 207), (503, 0)],
  [(538, 209), (537, 214), (147, 203), (163, 207), (503, 0)],
  [(539, 216), (135, 201), (152, 205), (166, 209), (176, 215), (504, 0)],
  [(136, 201), (153, 205), (167, 209), (177, 215), (518, 0)],
  [(541, 219), (540, 220), (137, 201), (154, 205), (168, 209), (178, 215), (504, 0)],
  [(542, 222), (138, 201), (155, 205), (169, 209), (179, 215), (189, 219), (511, 0)],
  [(139, 201), (156, 205), (170, 209), (180, 215), (190, 219), (197, 223), (202, 229), (505, 0)],
  [(374, 521), (395, 535), (396, 539), (397, 543), (398, 549), (531, 0)],
  [(535, 383), (531, 542), (545, 531), (390, 529), (405, 545), (407, 551), (408, 555), (520, 0)],
  [(545, 531), (546, 548), (410, 545), (411, 551), (412, 557), (523, 0)],
  [(535, 383), (545, 531), (547, 520), (373, 529), (381, 545), (382, 549), (383, 551), (385, 555), (520, 0)],
  [(423, 603), (427, 617), (428, 619), (429, 621), (430, 625), (431, 627), (432, 633), (433, 635), (434, 637), (435, 639), (534, 0)],
  [(422, 601), (435, 605), (444, 609), (452, 619), (462, 623), (465, 625), (470, 629), (472, 633), (519, 0)],
  [(550, 639), (413, 603), (414, 617), (416, 621), (418, 627), (420, 635), (421, 637), (534, 0)],
  [(416, 601), (429, 605), (438, 609), (447, 619), (453, 623), (454, 625), (455, 629), (456, 633), (519, 0)],
  [(550, 639), (552, 621), (425, 603), (445, 617), (458, 627), (460, 635), (461, 637), (534, 0)],
  [(440, 609), (466, 629), (519, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(550, 639), (552, 621), (424, 603), (436, 617), (442, 635), (443, 637), (534, 0)],
  [(550, 639), (552, 621), (553, 623), (554, 627), (555, 609), (519, 628), (426, 603), (446, 617), (468, 635), (469, 637), (534, 0)],
  [(380, 521), (397, 531), (399, 535), (402, 539), (405, 545), (406, 549), (407, 551), (409, 557), (521, 0)],
  [(557, 543), (549, 605), (551, 601), (556, 0)],
  [(373, 521), (387, 531), (388, 535), (389, 539), (391, 545), (392, 549), (393, 551), (394, 557), (521, 0)],
  [(382, 521), (398, 531), (400, 535), (403, 539), (410, 545), (411, 551), (412, 557), (523, 0)],
  [(417, 601), (430, 605), (439, 609), (449, 619), (457, 623), (463, 629), (464, 637), (532, 0)],
  [(557, 543), (559, 529), (560, 549), (561, 625), (549, 605), (558, 632), (419, 601), (441, 609), (459, 623), (467, 629), (471, 637), (532, 0)],
  [(214, 281), (230, 285), (244, 289), (256, 293), (266, 303), (276, 309), (280, 313), (281, 317), (515, 0)],
  [(217, 281), (233, 285), (247, 289), (259, 293), (269, 303), (279, 309), (284, 313), (286, 317), (515, 0)],
  [(210, 281), (226, 285), (240, 289), (248, 293), (249, 303), (250, 309), (251, 313), (252, 317), (515, 0)],
  [(563, 311), (564, 319), (565, 291), (522, 632), (451, 619), (471, 637), (532, 0)],
  [(564, 319), (60, 121), (76, 125), (87, 133), (93, 135), (114, 143), (118, 149), (119, 151), (120, 153), (514, 0)],
  [(557, 543), (559, 529), (560, 549), (561, 625), (545, 531), (558, 550), (401, 535), (404, 539), (531, 0)],
  [(535, 383), (314, 365), (328, 369), (341, 373), (352, 377), (367, 389), (371, 393), (372, 397), (510, 0)],
  [(564, 319), (55, 121), (67, 125), (68, 135), (69, 143), (70, 149), (514, 0)],
  [(564, 319), (61, 121), (77, 125), (115, 143), (123, 149), (514, 0)],
  [(557, 543), (559, 529), (560, 549), (376, 521), (395, 531), (401, 551), (549, 605), (562, 618), (415, 601), (437, 609), (448, 623), (450, 629), (566, 0)],
  [(415, 601), (428, 605), (437, 609), (448, 623), (450, 629), (566, 0)],
  [(564, 319), (59, 121), (91, 135), (111, 143), (112, 149), (514, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(564, 319), (100, 135), (117, 143), (129, 149), (514, 0)],
  [(63, 121), (79, 125), (97, 135), (108, 139), (120, 145), (126, 149), (130, 151), (506, 0)],
  [(535, 383), (569, 399), (576, 153), (299, 363), (307, 365), (317, 367), (347, 385), (348, 387), (349, 389), (533, 0)],
  [(535, 383), (569, 399), (576, 153), (312, 365), (319, 367), (359, 385), (365, 389), (533, 0)],
  [(535, 383), (569, 399), (309, 365), (324, 369), (336, 373), (347, 377), (358, 389), (359, 393), (360, 397), (501, 0)],
  [(535, 383), (569, 399), (303, 365), (315, 369), (316, 373), (317, 377), (318, 389), (319, 393), (320, 397), (501, 0)],
  [(569, 399), (576, 153), (376, 535), (378, 539), (548, 0)],
  [(64, 121), (80, 125), (98, 135), (109, 139), (121, 145), (127, 149), (131, 151), (506, 0)],
  [(535, 383), (569, 399), (580, 367), (232, 285), (246, 289), (258, 293), (272, 305), (278, 309), (283, 313), (285, 315), (517, 0)],
  [(215, 281), (231, 285), (245, 289), (257, 293), (267, 303), (277, 309), (282, 313), (285, 317), (515, 0)],
  [(213, 281), (229, 285), (243, 289), (255, 293), (265, 303), (273, 309), (274, 313), (275, 317), (515, 0)],
  [(211, 281), (227, 285), (241, 289), (253, 293), (260, 303), (261, 309), (262, 313), (263, 317), (515, 0)],
  [(209, 281), (225, 285), (234, 289), (235, 293), (236, 303), (237, 309), (238, 313), (239, 317), (515, 0)],
  [(535, 383), (569, 399), (310, 365), (325, 369), (337, 373), (348, 377), (361, 389), (362, 393), (363, 397), (501, 0)],
  [(57, 121), (73, 125), (90, 135), (101, 139), (102, 145), (103, 149), (104, 151), (506, 0)],
  [(419, 601), (432, 605), (441, 609), (451, 619), (459, 623), (467, 629), (471, 637), (532, 0)],
  [(576, 153), (582, 155), (588, 387), (590, 633), (581, 521), (568, 0)],
  [(65, 121), (81, 125), (99, 135), (110, 139), (122, 145), (128, 149), (132, 151), (506, 0)],
  [(576, 153), (584, 315), (585, 307), (586, 301), (587, 287), (88, 133), (94, 135), (124, 151), (571, 0)],
  [(576, 153), (584, 315), (585, 307), (586, 301), (587, 287), (75, 125), (85, 133), (113, 151), (574, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(576, 153), (584, 315), (585, 307), (586, 301), (587, 287), (589, 137), (592, 157), (593, 147), (594, 141), (567, 145), (570, 123), (573, 619), (591, 158), (66, 121), (82, 125), (575, 0)],
  [(544, 225), (145, 203), (150, 207), (151, 215), (152, 217), (153, 219), (154, 221), (157, 227), (158, 233), (159, 235), (160, 237), (161, 239), (516, 0)],
  [(142, 201), (159, 205), (173, 209), (183, 215), (193, 219), (200, 223), (205, 229), (505, 0)],
  [(140, 201), (157, 205), (171, 209), (181, 215), (191, 219), (198, 223), (203, 229), (505, 0)],
  [(535, 383), (569, 399), (576, 153), (579, 385), (580, 367), (582, 155), (588, 387), (302, 363), (313, 365), (366, 389), (533, 0)],
  [(535, 383), (569, 399), (576, 153), (579, 385), (580, 367), (582, 155), (588, 387), (589, 137), (592, 157), (577, 377), (578, 393), (599, 397), (595, 372), (305, 365), (338, 389), (533, 0)],
  [(535, 383), (569, 399), (582, 155), (89, 133), (95, 135), (103, 137), (106, 139), (125, 151), (128, 157), (600, 362), (577, 377), (599, 397), (296, 365), (297, 369), (298, 373), (300, 389), (301, 393), (501, 0)],
  [(535, 383), (569, 399), (296, 365), (297, 369), (298, 373), (299, 377), (300, 389), (301, 393), (302, 397), (501, 0)],
  [(143, 201), (160, 205), (174, 209), (184, 215), (194, 219), (201, 223), (206, 229), (505, 0)],
  [(544, 225), (564, 319), (565, 291), (584, 315), (585, 307), (586, 301), (587, 287), (597, 235), (598, 227), (603, 237), (596, 205), (543, 238), (144, 201), (175, 209), (511, 0)],
  [(544, 225), (597, 235), (598, 227), (603, 237), (604, 228), (149, 203), (165, 207), (187, 217), (196, 221), (207, 239), (503, 0)],
  [(544, 225), (597, 235), (598, 227), (603, 237), (147, 203), (163, 207), (176, 217), (178, 221), (182, 233), (185, 239), (503, 0)],
  [(544, 225), (597, 235), (598, 227), (603, 237), (606, 215), (605, 218), (148, 203), (164, 207), (186, 217), (188, 221), (195, 239), (503, 0)],
  [(212, 281), (228, 285), (242, 289), (254, 293), (264, 303), (270, 309), (271, 313), (272, 317), (515, 0)],
  [(208, 281), (218, 285), (219, 289), (220, 293), (221, 303), (222, 309), (223, 313), (224, 317), (515, 0)],
  [(602, 363), (608, 305), (609, 283), (86, 133), (92, 135), (105, 139), (116, 151), (600, 0)],
  [(608, 305), (609, 283), (610, 143), (601, 149), (596, 205), (606, 215), (607, 232), (141, 201), (172, 209), (192, 219), (199, 223), (204, 229), (505, 0)],
  [(564, 319), (576, 153), (584, 315), (585, 307), (586, 301), (587, 287), (608, 305), (609, 283), (610, 143), (611, 138), (601, 149), (84, 133), (107, 151), (514, 0)],
  [(602, 363), (608, 305), (609, 283), (71, 133), (72, 135), (74, 139), (78, 151), (600, 0)],
  [(602, 363), (608, 305), (609, 283), (613, 125), (612, 120), (56, 133), (58, 139), (62, 151), (600, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(559, 529), (560, 549), (530, 796), (477, 767), (482, 771), (487, 775), (500, 791), (502, 0)],
  [(615, 782), (475, 767), (480, 771), (485, 775), (496, 791), (497, 797), (525, 0)],
  [(576, 153), (582, 155), (1, 41), (13, 47), (26, 55), (27, 59), (28, 63), (29, 69), (513, 0)],
  [(576, 153), (582, 155), (617, 51), (513, 68), (512, 70), (54, 0)],
  [(617, 51), (618, 62), (25, 49), (32, 53), (50, 65), (51, 69), (52, 71), (53, 73), (508, 0)],
  [(529, 790), (615, 786), (498, 0)],
  [(564, 319), (576, 153), (582, 155), (584, 315), (585, 307), (586, 301), (587, 287), (590, 633), (608, 305), (609, 283), (614, 134), (567, 145), (572, 535), (573, 619), (589, 137), (592, 157), (593, 147), (594, 141), (68, 123), (83, 133), (96, 151), (100, 159), (545, 531), (568, 520), (375, 533), (377, 537), (379, 541), (381, 545), (383, 551), (384, 553), (385, 555), (386, 559), (620, 778), (473, 765), (478, 769), (483, 773), (489, 785), (490, 787), (491, 789), (492, 791), (493, 793), (526, 0)],
  [(484, 779), (485, 783), (486, 787), (615, 0)],
  [(4, 41), (16, 47), (34, 55), (42, 59), (619, 0)],
  [(11, 41), (22, 47), (40, 55), (49, 59), (619, 0)],
  [(535, 383), (569, 399), (602, 363), (617, 51), (619, 40), (0, 49), (2, 53), (3, 57), (5, 65), (6, 69), (7, 71), (8, 73), (9, 75), (10, 77), (507, 0)],
  [(615, 786), (524, 796), (499, 0)],
  [(626, 782), (494, 785), (495, 787), (616, 0)],
  [(576, 153), (582, 155), (584, 315), (585, 307), (586, 301), (587, 287), (590, 633), (608, 305), (609, 283), (614, 134), (567, 145), (572, 535), (573, 619), (589, 137), (592, 157), (593, 147), (594, 141), (68, 123), (83, 133), (96, 151), (100, 159), (545, 531), (568, 520), (617, 51), (623, 61), (624, 79), (625, 58), (375, 533), (377, 537), (379, 541), (381, 545), (383, 551), (384, 553), (385, 555), (386, 559), (24, 49), (31, 53), (41, 57), (43, 65), (44, 69), (45, 71), (46, 73), (47, 75), (48, 77), (622, 775), (627, 778), (474, 767), (479, 771), (488, 783), (621, 0)],
  [(564, 319), (584, 315), (586, 301), (473, 765), (474, 767), (478, 769), (479, 771), (483, 773), (484, 775), (488, 783), (489, 785), (490, 787), (491, 789), (492, 791), (493, 793), (526, 0)],
  [(576, 153), (582, 155), (584, 315), (585, 307), (586, 301), (587, 287), (590, 633), (608, 305), (609, 283), (614, 134), (629, 779), (567, 145), (572, 535), (573, 619), (589, 137), (592, 157), (593, 147), (594, 141), (68, 123), (83, 133), (96, 151), (100, 159), (545, 531), (568, 520), (623, 61), (624, 79), (375, 533), (377, 537), (379, 541), (381, 545), (383, 551), (384, 553), (385, 555), (386, 559), (615, 786), (622, 775), (476, 767), (481, 771), (620, 0)],
  [(12, 49), (14, 53), (15, 57), (17, 65), (18, 69), (19, 73), (20, 75), (21, 77), (629, 779), (630, 782), (475, 767), (480, 771), (485, 775), (494, 785), (495, 787), (496, 791), (497, 797), (525, 0)],
  [(576, 153), (582, 155), (584, 315), (585, 307), (586, 301), (587, 287), (590, 633), (608, 305), (609, 283), (614, 134), (631, 47), (567, 145), (572, 535), (573, 619), (589, 137), (592, 157), (593, 147), (594, 141), (68, 123), (83, 133), (96, 151), (100, 159), (628, 54), (545, 531), (568, 520), (23, 49), (30, 53), (33, 57), (35, 65), (36, 69), (37, 73), (38, 75), (39, 77), (375, 533), (377, 537), (379, 541), (381, 545), (383, 551), (384, 553), (385, 555), (386, 559), (629, 779), (630, 782), (494, 785), (495, 787), (616, 0)],
  [(632, 316), (287, 323), (288, 327), (289, 331), (290, 335), (291, 341), (292, 345), (293, 347), (294, 351), (295, 359), (216, 281), (232, 285), (246, 289), (258, 293), (268, 303), (278, 309), (283, 313), (528, 0)],
  [(535, 383), (569, 399), (579, 385), (580, 367), (588, 387), (602, 363), (633, 339), (313, 365), (327, 369), (333, 371), (340, 373), (345, 375), (351, 377), (366, 389), (369, 391), (370, 393), (527, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(588, 387), (602, 363), (632, 316), (634, 397), (332, 371), (344, 375), (368, 391), (583, 0)],
  [(535, 383), (569, 399), (634, 397), (635, 393), (306, 365), (322, 369), (334, 373), (342, 377), (343, 389), (501, 0)],
  [(588, 387), (602, 363), (632, 316), (634, 397), (636, 375), (331, 371), (364, 391), (583, 0)],
  [(535, 383), (569, 399), (634, 397), (635, 393), (637, 389), (304, 365), (321, 369), (329, 373), (330, 377), (501, 0)],
  [(535, 383), (569, 399), (588, 387), (602, 363), (632, 316), (634, 397), (635, 393), (636, 375), (637, 389), (638, 371), (583, 390), (311, 365), (326, 369), (339, 373), (350, 377), (501, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 595 then (if i < 555 then hintsAtPart0[i-535]?.getD [] else (if i < 575 then hintsAtPart1[i-555]?.getD [] else hintsAtPart2[i-575]?.getD [])) else (if i < 615 then hintsAtPart3[i-595]?.getD [] else (if i < 635 then hintsAtPart4[i-615]?.getD [] else hintsAtPart5[i-635]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (535+i)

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
theorem allSeedsChunk416 : (List.range' 416 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk432 : (List.range' 432 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk448 : (List.range' 448 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk464 : (List.range' 464 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk480 : (List.range' 480 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk496 : (List.range' 496 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk512 : (List.range' 512 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk528 : (List.range' 528 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 535) : testSeed i = true := by
  have partition : List.range 535 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 7) := by decide +kernel
  have all : (List.range 535).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528]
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
theorem allRupChunk96 : (List.range' 96 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 105) : testRup i = true := by
  have partition : List.range 105 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 9) := by decide +kernel
  have all : (List.range 105).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 535 639 allSeeds
  · intro j lo hi
    have check := allRup (j-535) (by omega)
    have e : 535+(j-535) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30660_aux

theorem PEqualNP.Outside.L_lib_30660 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 5], [5, 6], [6, 15], [7, 16], [8, 9], [17, 18], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [3, 4], [6, 7], [7, 8], [9, 10, 18], [9, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 20 →
      (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 17 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30660_aux.verified M hM
