import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30675_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 16], [6, 17], [7, 18], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10, 21], [9, 10], [0, 10]]
def n : ℕ := 23
def s : ℕ := 5
def t : ℕ := 14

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
  [93, 95],
  [93, 101],
  [93, 105],
  [93, 109],
  [93, 113],
  [93, 117],
  [93, 121],
  [93, 125],
  [93, 129],
  [93, 133],
  [95, 103],
  [95, 107],
  [95, 111],
  [95, 115],
  [95, 117],
  [95, 119],
  [95, 127],
  [95, 131],
  [95, 135],
  [95, 137]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [101, 103],
  [101, 107],
  [101, 111],
  [101, 115],
  [101, 117],
  [101, 119],
  [101, 127],
  [101, 131],
  [101, 135],
  [101, 137],
  [103, 105],
  [103, 109],
  [103, 113],
  [103, 121],
  [103, 125],
  [103, 129],
  [103, 135],
  [105, 107],
  [105, 111],
  [105, 115]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [105, 119],
  [105, 127],
  [105, 131],
  [105, 135],
  [105, 137],
  [107, 109],
  [107, 113],
  [107, 121],
  [107, 125],
  [107, 129],
  [109, 111],
  [109, 115],
  [109, 119],
  [109, 127],
  [109, 131],
  [109, 135],
  [109, 137],
  [111, 113],
  [111, 121],
  [111, 125]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [111, 129],
  [113, 115],
  [113, 117],
  [113, 119],
  [113, 127],
  [113, 131],
  [113, 135],
  [113, 137],
  [115, 121],
  [115, 125],
  [115, 129],
  [117, 119],
  [117, 121],
  [117, 125],
  [117, 131],
  [119, 121],
  [119, 125],
  [119, 129],
  [119, 133],
  [121, 127]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [121, 131],
  [121, 135],
  [121, 137],
  [125, 127],
  [125, 131],
  [125, 135],
  [125, 137],
  [127, 129],
  [127, 135],
  [129, 131],
  [129, 135],
  [129, 137],
  [131, 133],
  [133, 135],
  [139, 151],
  [139, 159],
  [139, 165],
  [139, 171],
  [139, 175],
  [139, 179]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [139, 181],
  [141, 173],
  [143, 151],
  [143, 159],
  [143, 165],
  [143, 171],
  [143, 173],
  [143, 175],
  [143, 179],
  [143, 181],
  [151, 153],
  [151, 157],
  [151, 161],
  [151, 165],
  [151, 169],
  [151, 173],
  [151, 177],
  [151, 181],
  [151, 183],
  [153, 159]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [153, 165],
  [153, 171],
  [153, 175],
  [153, 179],
  [153, 181],
  [155, 165],
  [155, 173],
  [157, 159],
  [157, 165],
  [157, 171],
  [157, 175],
  [157, 179],
  [157, 181],
  [159, 163],
  [159, 165],
  [159, 169],
  [159, 171],
  [159, 173],
  [159, 175],
  [159, 177]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [159, 183],
  [161, 165],
  [161, 171],
  [161, 173],
  [161, 175],
  [163, 179],
  [163, 181],
  [165, 169],
  [165, 171],
  [165, 173],
  [165, 175],
  [165, 177],
  [165, 179],
  [165, 183],
  [169, 171],
  [169, 173],
  [169, 175],
  [169, 179],
  [169, 181],
  [171, 173]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [171, 177],
  [171, 179],
  [171, 181],
  [171, 183],
  [173, 175],
  [173, 179],
  [173, 181],
  [175, 177],
  [175, 179],
  [175, 181],
  [175, 183],
  [177, 179],
  [177, 181],
  [179, 183],
  [181, 183],
  [185, 187],
  [185, 191],
  [185, 197],
  [185, 201],
  [185, 205]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [185, 211],
  [187, 189],
  [187, 199],
  [187, 201],
  [187, 203],
  [187, 205],
  [187, 207],
  [187, 209],
  [187, 211],
  [187, 215],
  [187, 219],
  [187, 221],
  [187, 223],
  [187, 225],
  [187, 227],
  [187, 229],
  [189, 191],
  [189, 197],
  [189, 201],
  [189, 205]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [189, 211],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 207],
  [191, 209],
  [191, 211],
  [191, 215],
  [191, 219],
  [191, 221],
  [191, 223],
  [191, 225],
  [191, 227],
  [191, 229],
  [197, 199],
  [197, 203],
  [197, 207],
  [197, 209],
  [197, 215]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [197, 219],
  [197, 221],
  [197, 223],
  [197, 225],
  [197, 229],
  [199, 201],
  [199, 205],
  [199, 209],
  [199, 211],
  [199, 215],
  [199, 223],
  [199, 227],
  [201, 203],
  [201, 209],
  [201, 211],
  [201, 215],
  [201, 219],
  [201, 221],
  [201, 223],
  [201, 225]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [201, 227],
  [201, 229],
  [203, 205],
  [203, 211],
  [205, 209],
  [205, 211],
  [205, 215],
  [205, 219],
  [205, 221],
  [205, 223],
  [205, 225],
  [205, 227],
  [205, 229],
  [207, 211],
  [209, 211],
  [209, 219],
  [209, 221],
  [209, 225],
  [211, 215],
  [211, 219]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [211, 221],
  [211, 223],
  [211, 225],
  [211, 227],
  [211, 229],
  [219, 221],
  [219, 225],
  [219, 227],
  [221, 223],
  [221, 225],
  [221, 227],
  [223, 225],
  [225, 227],
  [277, 279],
  [277, 283],
  [277, 287],
  [277, 293],
  [277, 297],
  [277, 303],
  [277, 311]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [279, 281],
  [279, 285],
  [279, 295],
  [279, 299],
  [279, 301],
  [279, 305],
  [279, 307],
  [279, 309],
  [279, 311],
  [279, 315],
  [279, 319],
  [279, 321],
  [281, 283],
  [281, 287],
  [281, 293],
  [281, 297],
  [281, 303],
  [281, 311],
  [283, 285],
  [283, 295]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [283, 299],
  [283, 301],
  [283, 305],
  [283, 307],
  [283, 309],
  [283, 311],
  [283, 315],
  [283, 319],
  [283, 321],
  [285, 287],
  [285, 293],
  [285, 297],
  [285, 299],
  [285, 303],
  [285, 311],
  [285, 317],
  [287, 295],
  [287, 299],
  [287, 301],
  [287, 305]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [287, 307],
  [287, 309],
  [287, 315],
  [287, 317],
  [287, 319],
  [287, 321],
  [293, 295],
  [293, 299],
  [293, 301],
  [293, 305],
  [293, 307],
  [293, 309],
  [293, 311],
  [293, 315],
  [293, 319],
  [293, 321],
  [295, 297],
  [295, 303],
  [295, 311],
  [297, 299]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [297, 301],
  [297, 305],
  [297, 307],
  [297, 309],
  [297, 311],
  [297, 315],
  [297, 319],
  [297, 321],
  [299, 303],
  [299, 305],
  [299, 311],
  [299, 315],
  [299, 319],
  [301, 303],
  [301, 311],
  [303, 305],
  [303, 307],
  [303, 309],
  [303, 311],
  [303, 315]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [303, 319],
  [303, 321],
  [305, 311],
  [305, 317],
  [307, 311],
  [309, 311],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 321],
  [315, 317],
  [317, 319],
  [465, 467],
  [465, 471],
  [465, 475],
  [465, 479],
  [465, 483],
  [465, 487],
  [465, 495],
  [465, 499]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [465, 503],
  [465, 505],
  [467, 469],
  [467, 475],
  [467, 479],
  [467, 483],
  [467, 485],
  [467, 487],
  [467, 489],
  [467, 491],
  [467, 493],
  [467, 495],
  [467, 499],
  [467, 503],
  [467, 505],
  [469, 471],
  [469, 475],
  [469, 479],
  [469, 483],
  [469, 487]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [469, 495],
  [469, 499],
  [469, 503],
  [469, 505],
  [471, 483],
  [471, 485],
  [471, 489],
  [471, 491],
  [471, 493],
  [475, 483],
  [475, 485],
  [475, 487],
  [475, 489],
  [475, 491],
  [475, 493],
  [479, 483],
  [479, 485],
  [479, 487],
  [479, 489],
  [479, 491]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [479, 493],
  [483, 485],
  [483, 487],
  [483, 489],
  [483, 493],
  [483, 495],
  [483, 499],
  [483, 503],
  [483, 505],
  [485, 487],
  [485, 495],
  [485, 499],
  [485, 503],
  [485, 505],
  [487, 489],
  [487, 491],
  [487, 493],
  [487, 495],
  [487, 499],
  [487, 505]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [489, 495],
  [489, 499],
  [489, 503],
  [489, 505],
  [491, 495],
  [491, 499],
  [491, 503],
  [491, 505],
  [493, 495],
  [493, 499],
  [493, 503],
  [493, 505],
  [559, 565],
  [559, 569],
  [559, 573],
  [559, 579],
  [559, 581],
  [559, 585],
  [559, 589],
  [559, 593]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [561, 565],
  [561, 569],
  [561, 573],
  [561, 575],
  [561, 579],
  [561, 581],
  [561, 583],
  [561, 585],
  [561, 589],
  [561, 593],
  [561, 595],
  [563, 581],
  [565, 579],
  [565, 581],
  [565, 583],
  [565, 585],
  [569, 579],
  [569, 581],
  [569, 583],
  [569, 585]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [573, 579],
  [573, 581],
  [573, 583],
  [573, 585],
  [575, 579],
  [575, 585],
  [579, 581],
  [579, 583],
  [579, 585],
  [579, 589],
  [579, 593],
  [581, 583],
  [581, 585],
  [581, 589],
  [581, 593],
  [583, 585],
  [583, 589],
  [583, 593],
  [585, 589],
  [585, 593]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [585, 595],
  [593, 595],
  [691, 711],
  [693, 701],
  [693, 703],
  [693, 705],
  [693, 707],
  [693, 709],
  [693, 711],
  [693, 713],
  [693, 717],
  [693, 723],
  [693, 725],
  [693, 727],
  [693, 729],
  [693, 731],
  [693, 733],
  [693, 735],
  [701, 711],
  [701, 713]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [701, 719],
  [701, 727],
  [701, 731],
  [701, 733],
  [703, 711],
  [703, 713],
  [703, 715],
  [703, 717],
  [703, 719],
  [703, 723],
  [703, 731],
  [703, 733],
  [705, 711],
  [705, 715],
  [705, 733],
  [707, 711],
  [707, 713],
  [707, 715],
  [707, 717],
  [707, 719]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [707, 723],
  [707, 731],
  [707, 733],
  [709, 711],
  [709, 715],
  [711, 713],
  [711, 715],
  [711, 717],
  [711, 719],
  [711, 723],
  [711, 725],
  [711, 727],
  [711, 729],
  [711, 731],
  [711, 733],
  [711, 735],
  [713, 715],
  [713, 717],
  [713, 723],
  [713, 725]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [713, 727],
  [713, 733],
  [715, 717],
  [715, 719],
  [715, 723],
  [715, 729],
  [715, 731],
  [715, 733],
  [715, 735],
  [717, 719],
  [717, 723],
  [717, 727],
  [717, 731],
  [717, 733],
  [719, 723],
  [719, 725],
  [719, 727],
  [719, 733],
  [723, 727],
  [723, 731]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [723, 733],
  [725, 727],
  [725, 731],
  [725, 733],
  [727, 731],
  [729, 733],
  [731, 733],
  [737, 739],
  [737, 743],
  [737, 757],
  [737, 763],
  [739, 741],
  [739, 751],
  [739, 753],
  [739, 755],
  [739, 757],
  [739, 759],
  [739, 767],
  [739, 771],
  [739, 773]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [739, 775],
  [739, 777],
  [739, 779],
  [739, 781],
  [741, 743],
  [741, 757],
  [741, 763],
  [741, 777],
  [743, 751],
  [743, 753],
  [743, 755],
  [743, 757],
  [743, 759],
  [743, 761],
  [743, 763],
  [743, 767],
  [743, 771],
  [743, 773],
  [743, 775],
  [743, 777]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [743, 779],
  [743, 781],
  [751, 757],
  [751, 763],
  [753, 757],
  [753, 761],
  [753, 763],
  [753, 771],
  [753, 773],
  [753, 779],
  [755, 757],
  [755, 763],
  [757, 759],
  [757, 761],
  [757, 763],
  [757, 767],
  [757, 771],
  [757, 773],
  [757, 775],
  [757, 777]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [757, 781],
  [759, 763],
  [759, 773],
  [761, 771],
  [761, 777],
  [763, 767],
  [763, 771],
  [763, 773],
  [763, 775],
  [763, 777],
  [763, 779],
  [763, 781],
  [771, 773],
  [771, 777],
  [773, 777],
  [773, 779],
  [777, 779],
  [829, 831],
  [829, 835],
  [829, 839]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [829, 849],
  [829, 855],
  [829, 863],
  [831, 833],
  [831, 837],
  [831, 839],
  [831, 847],
  [831, 849],
  [831, 851],
  [831, 853],
  [831, 857],
  [831, 859],
  [831, 861],
  [831, 863],
  [831, 867],
  [831, 869],
  [831, 871],
  [831, 873],
  [833, 835],
  [833, 839]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [833, 849],
  [833, 855],
  [833, 863],
  [835, 837],
  [835, 839],
  [835, 847],
  [835, 849],
  [835, 851],
  [835, 853],
  [835, 857],
  [835, 859],
  [835, 861],
  [835, 863],
  [835, 867],
  [835, 869],
  [835, 871],
  [835, 873],
  [837, 839],
  [837, 849],
  [837, 855]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [837, 863],
  [839, 847],
  [839, 849],
  [839, 851],
  [839, 853],
  [839, 855],
  [839, 857],
  [839, 859],
  [839, 861],
  [839, 867],
  [839, 869],
  [839, 871],
  [839, 873],
  [847, 849],
  [847, 855],
  [847, 863],
  [849, 851],
  [849, 853],
  [849, 855],
  [849, 857]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [849, 859],
  [849, 861],
  [849, 863],
  [849, 867],
  [849, 869],
  [849, 871],
  [849, 873],
  [851, 855],
  [851, 863],
  [853, 855],
  [853, 863],
  [853, 867],
  [853, 871],
  [855, 857],
  [855, 859],
  [855, 861],
  [855, 863],
  [855, 867],
  [855, 869],
  [855, 871]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [855, 873],
  [857, 863],
  [859, 863],
  [861, 863],
  [863, 867],
  [863, 869],
  [863, 871],
  [863, 873],
  [867, 869],
  [869, 871],
  [967, 969],
  [967, 973],
  [967, 977],
  [967, 981],
  [967, 991],
  [967, 993],
  [967, 1001],
  [967, 1005],
  [969, 971],
  [969, 977]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [969, 981],
  [969, 989],
  [969, 991],
  [969, 997],
  [969, 1001],
  [969, 1005],
  [969, 1007],
  [969, 1011],
  [971, 973],
  [971, 977],
  [971, 981],
  [971, 993],
  [971, 1001],
  [971, 1005],
  [973, 977],
  [973, 981],
  [973, 989],
  [973, 991],
  [973, 995],
  [973, 997]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [973, 1001],
  [973, 1005],
  [973, 1007],
  [973, 1011],
  [975, 977],
  [975, 981],
  [975, 1001],
  [975, 1005],
  [977, 979],
  [977, 989],
  [977, 991],
  [977, 993],
  [977, 995],
  [977, 997],
  [977, 999],
  [977, 1003],
  [977, 1007],
  [977, 1011],
  [979, 981],
  [979, 1001]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [979, 1005],
  [981, 989],
  [981, 991],
  [981, 993],
  [981, 995],
  [981, 997],
  [981, 999],
  [981, 1003],
  [981, 1007],
  [981, 1011],
  [989, 991],
  [989, 993],
  [989, 995],
  [989, 1001],
  [989, 1005],
  [991, 993],
  [991, 1001],
  [991, 1005],
  [991, 1011],
  [993, 995]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [993, 997],
  [993, 1001],
  [993, 1005],
  [993, 1007],
  [993, 1011],
  [995, 1001],
  [995, 1005],
  [997, 1001],
  [997, 1005],
  [999, 1001],
  [999, 1005],
  [1001, 1003],
  [1001, 1007],
  [1001, 1011],
  [1003, 1005],
  [1005, 1007],
  [1005, 1011],
  [94, 100, 104, 108, 112, 116, 120, 124, 128, 132],
  [278, 282, 286, 292, 296, 298, 302, 310, 316],
  [466, 470, 474, 478, 482, 486, 494, 498, 502, 504]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [692, 700, 702, 706, 710, 714, 716, 722, 724, 726, 732],
  [830, 834, 838, 848, 852, 854, 862, 868],
  [738, 742, 752, 756, 762, 770, 772, 776],
  [968, 972, 976, 980, 990, 992, 1000, 1004],
  [558, 560, 564, 568, 572, 578, 580, 582, 584, 588, 592],
  [560, 564, 568, 572, 578, 580, 582, 584, 588, 592],
  [142, 150, 154, 158, 160, 164, 168, 170, 174, 178, 180, 466, 474, 478, 484, 488, 494, 498, 504],
  [138, 142, 150, 152, 156, 162, 164, 168, 170, 172, 174, 176, 182],
  [138, 142, 152, 156, 160, 164, 168, 172, 176, 180, 182],
  [138, 142, 150, 152, 154, 156, 160, 168, 170, 172, 174, 176, 178, 182],
  [94, 100, 112, 118, 120, 124, 736, 740, 750, 752, 754, 758, 760, 770, 772, 774, 776, 778, 780],
  [738, 742, 752, 756, 760, 762, 772, 776],
  [186, 190, 196, 198, 200, 204, 210, 218, 220, 224],
  [186, 190, 196, 200, 204, 210, 218, 220, 224],
  [186, 190, 196, 200, 204, 210, 218, 220, 226],
  [184, 188, 196, 198, 200, 202, 204, 206, 208, 210, 214, 218, 220, 222, 224, 226, 228, 692, 718],
  [184, 188, 196, 198, 200, 202, 204, 206, 208, 214, 218, 220, 222, 224, 226, 228, 692, 716, 718],
  [692, 702, 706, 710, 714, 718, 722, 726, 732],
  [92, 102, 106, 110, 114, 116, 126, 130, 134, 136, 560, 564, 568, 572, 578, 580, 584, 588, 592],
  [140, 142, 150, 154, 158, 164, 168, 170, 174, 178, 560, 562, 564, 568, 572, 578, 582, 584, 588, 592]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [94, 100, 104, 108, 112, 116, 118, 120, 124, 128, 134],
  [186, 190, 196, 200, 204, 208, 210, 220, 224, 226],
  [838, 862, 866, 870, 966, 968, 970, 972, 974, 978, 988, 990, 992, 994, 996, 998, 1002, 1006, 1010],
  [692, 700, 702, 704, 706, 710, 714, 716, 722, 724, 726, 728, 730],
  [464, 482, 484, 488, 490, 700, 702, 704, 706, 708, 710, 716, 722, 724, 726, 728, 730, 732, 734],
  [276, 280, 294, 298, 300, 304, 306, 314, 318, 320, 692, 700, 702, 706, 710, 716, 722, 724, 730],
  [278, 282, 286, 292, 296, 302, 310, 314, 318],
  [150, 170, 172, 174, 828, 830, 832, 834, 846, 848, 850, 852, 854, 856, 858, 866, 868, 870, 872],
  [738, 742, 752, 756, 762, 772, 778],
  [564, 568, 572, 574, 578, 580, 582, 584, 588, 592, 594, 690, 700, 704, 708, 714, 724, 728, 734],
  [464, 468, 474, 478, 482, 484, 486, 488, 490, 492, 494, 498, 502, 504, 742, 752, 756, 772, 776],
  [464, 466, 468, 482, 484, 486, 488, 490, 492, 750, 752, 754, 756, 770, 772, 774, 776, 778, 780],
  [276, 280, 284, 294, 300, 304, 306, 308, 310, 314, 320, 738, 742, 752, 756, 758, 762, 776, 778],
  [186, 190, 196, 200, 204, 210, 218, 224, 226, 276, 280, 284, 294, 298, 300, 304, 306, 314, 320],
  [560, 564, 568, 572, 574, 580, 582, 584, 588, 592],
  [184, 198, 202, 208, 218, 222, 224, 228, 558, 560, 564, 568, 572, 574, 578, 580, 582, 588, 594],
  [150, 170, 174, 828, 830, 832, 834, 846, 848, 850, 852, 854, 856, 858, 862, 866, 868, 870, 872],
  [276, 278, 280, 282, 284, 292, 294, 296, 298, 300, 302, 304, 306, 308, 314, 316, 318, 320, 770],
  [558, 560, 578, 580, 582, 584, 736, 750, 752, 754, 756, 758, 760, 770, 772, 774, 776, 778, 780],
  [738, 742, 756, 762, 770, 772, 778, 828, 832, 836, 846, 850, 852, 856, 858, 860, 866, 868, 872]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [830, 834, 838, 848, 854, 862, 866, 870],
  [738, 742, 760, 762, 770, 772, 828, 832, 836, 846, 848, 850, 856, 858, 860, 866, 868, 870, 872],
  [466, 470, 474, 478, 484, 486, 494, 498, 502, 504],
  [184, 188, 198, 202, 206, 208, 214, 218, 222, 228, 692, 702, 706, 710, 716, 718, 726, 730, 732],
  [692, 702, 706, 716, 718, 722, 726, 732, 966, 970, 976, 980, 988, 990, 996, 1000, 1004, 1006, 1010],
  [966, 968, 972, 976, 980, 988, 992, 1000, 1004, 1010],
  [692, 702, 716, 718, 722, 726, 828, 832, 838, 846, 848, 850, 852, 858, 862, 866, 868, 870, 872],
  [184, 188, 196, 198, 202, 208, 214, 218, 220, 222, 226, 228, 692, 706, 710, 712, 716, 718, 730],
  [692, 710, 714, 716, 718, 722, 732, 736, 740, 750, 752, 754, 758, 766, 770, 772, 774, 776, 780],
  [489],
  [732, 730, 706, 700, 710, 716, 722, 724, 726, 482, 490, 464, 484, 704, 708, 728, 702],
  [730, 728, 704, 706, 700, 710, 716, 722, 724, 726, 702, 482, 490, 464, 484, 708],
  [731],
  [475, 724, 710, 706, 722, 732, 726, 482, 700, 716, 704, 708, 728, 702],
  [465],
  [693, 484, 706, 722, 732, 726, 482, 700, 716, 724, 490, 710, 702],
  [484, 490, 706, 722, 732, 726, 482, 700, 716, 724, 710, 702],
  [479, 724, 722, 732, 726, 482, 700, 716, 706, 710, 702],
  [485],
  [297, 300, 280, 276, 304, 306, 308, 310, 314, 284, 738, 742, 752, 756, 758, 762, 776, 778]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [305],
  [282, 770, 278, 292, 296, 314, 318, 302, 310],
  [469],
  [503, 466, 754, 482, 486, 772, 752, 756, 770, 750, 774, 776, 778, 780],
  [493],
  [283, 738, 742, 752, 756, 758, 762, 776, 778],
  [303, 318, 742, 310, 314, 752, 756, 758, 762, 776, 778, 292, 738, 278],
  [297, 314, 310, 738, 742, 752, 756, 758, 762, 776, 778],
  [292, 278, 296, 282, 302, 310, 770, 314],
  [293, 284, 742, 276, 280, 738, 310, 314, 308, 306, 752, 756, 758, 762, 776, 778],
  [279, 284, 742, 276, 280, 738, 310, 314, 308, 306, 752, 756, 758, 762, 776, 778],
  [285, 770],
  [292, 278, 310, 314, 752, 756, 758, 762, 776, 778, 738, 742, 770],
  [293, 314, 284, 738, 310, 742, 752, 756, 758, 762, 776, 778],
  [314, 310, 738, 742, 752, 756, 758, 762, 776, 778, 770],
  [310, 738, 742, 752, 756, 758, 762, 776, 778, 770],
  [771],
  [311],
  [738, 762, 756, 742, 752, 778],
  [466, 486, 482, 754, 772, 752, 756, 750, 774, 776, 778, 780]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [486, 482, 772, 742, 752, 756, 776, 754, 750, 774, 778, 780],
  [969, 970, 702, 716, 722, 706, 732, 692, 726, 976, 718, 988, 990, 996],
  [1004, 1000, 702, 716, 722, 706, 732, 692, 726, 976, 970, 988, 990, 996, 980, 718, 992],
  [1005, 970, 870, 838, 862, 866, 968, 988, 990, 992, 996],
  [981, 972, 870, 838, 862, 970, 968, 966, 866, 988, 990, 992, 996, 1006, 1010],
  [1011],
  [151],
  [181, 138, 142, 152, 164, 168, 172, 176],
  [753, 828, 832, 836, 846, 850, 852, 856, 858, 860, 866, 868, 872],
  [315],
  [564, 578, 572, 582, 560, 568, 584, 588, 592, 142, 140, 164, 168, 170, 174, 178, 154, 158],
  [578, 582, 560, 584, 736, 750, 752, 754, 756, 758, 760, 772, 774, 776, 778, 780, 572, 568, 588, 592, 142, 140, 164, 168, 170, 174, 178, 154, 158],
  [101, 92, 110, 106, 116, 102, 136, 560, 564, 568, 572, 578, 580, 584, 588, 592],
  [301],
  [219],
  [307],
  [209, 210, 204, 196, 276, 280, 294, 298, 320],
  [119],
  [295],
  [321]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [277],
  [159],
  [197, 580, 582, 560, 564, 568, 572, 574, 578, 558, 588, 594],
  [191, 208, 582, 224, 202, 580, 560, 564, 568, 572, 574, 578, 558, 588, 594],
  [179, 182, 142, 172, 164, 168, 152],
  [211, 574, 582, 224, 202, 208, 560, 564, 568, 572, 580, 578, 558, 588, 594],
  [223, 280, 298],
  [200, 186, 196, 190, 210, 204, 224, 280, 298],
  [201, 222, 582, 224, 202, 208, 580, 560, 564, 568, 572, 574, 578, 558, 588, 594],
  [101, 116, 580, 584, 572, 564, 560, 578, 568, 588, 592],
  [121, 580, 572, 584, 564, 578, 560, 568, 588, 592],
  [281],
  [93],
  [131],
  [125, 592, 572, 116, 134, 584, 564, 578, 560, 568, 588, 580],
  [127, 124, 100, 120, 94, 104, 116, 134],
  [109, 126, 572, 116, 134, 584, 580, 564, 578, 560, 568, 588, 592],
  [115, 124, 100, 120, 94, 104, 116, 108, 134],
  [129, 126, 572, 116, 134, 584, 580, 114, 564, 578, 560, 568, 588, 592],
  [592, 584, 572, 116, 134, 580, 564, 578, 560, 568, 588, 104, 100, 120, 94]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [205, 202, 574, 582, 224, 208, 222, 560, 564, 568, 572, 580, 578, 558, 588, 594],
  [225],
  [191, 208, 582, 594, 560, 564, 568, 572, 580, 578, 574, 588, 558],
  [298, 202, 582, 574, 208, 580, 560, 564, 568, 572, 578, 558, 588, 594, 204, 210],
  [299],
  [187, 208, 582, 574, 580, 560, 564, 568, 572, 578, 558, 588, 594],
  [202, 208, 574, 580, 560, 564, 568, 572, 578, 558, 588, 594, 582],
  [208, 594, 574, 580, 560, 564, 568, 572, 578, 558, 588, 190, 582],
  [594, 558, 580, 560, 564, 568, 572, 578, 574, 588, 190, 582],
  [558, 574, 588, 572, 560, 568, 578, 580, 582, 564, 190],
  [209],
  [95, 584, 572, 580, 564, 578, 560, 568, 588, 592],
  [134, 116, 572, 584, 580, 126, 564, 102, 578, 560, 568, 588, 592],
  [116, 102, 584, 580, 126, 564, 572, 578, 560, 568, 588, 592],
  [135, 116, 580, 584, 564, 572, 578, 560, 568, 588, 592],
  [116, 584, 580, 564, 572, 578, 560, 568, 588, 592],
  [189],
  [185],
  [871],
  [165, 154, 142, 172, 168, 138, 152, 174, 178, 170]
]

def rowsAtPart49 : Array (List ℕ) := #[
  [483],
  [1001, 838, 866, 862],
  [981, 992, 862, 972, 968, 966, 866, 988, 838, 1006],
  [1005, 862, 866, 838],
  [773],
  [995, 966, 980, 968, 992, 988, 1004],
  [867],
  [855, 742, 738, 762, 760],
  [831, 742, 738, 762, 760],
  [861],
  [1006, 972, 968, 988, 994, 992, 862, 966, 996, 838],
  [738, 762, 858, 742, 836, 846, 852, 832, 850, 856, 828, 868, 872, 848],
  [165],
  [181],
  [175, 176, 142, 138, 168, 152, 172],
  [848, 868, 742, 738, 762, 854, 830, 838, 862],
  [868, 838, 742, 753, 862],
  [838, 862, 742, 753],
  [839, 753],
  [753]
]

def rowsAtPart50 : Array (List ℕ) := #[
  [172, 142, 168, 852, 832, 834, 848, 854, 828, 174, 850, 846, 830, 856, 858, 868, 872],
  [142, 168, 487, 174, 852, 832, 834, 848, 854, 828, 850, 846, 830, 856, 858, 868, 872],
  [143, 174, 832, 834, 848, 854, 828, 852, 850, 846, 830, 856, 858, 868, 872],
  [174, 834, 832, 852, 848, 854, 828, 850, 846, 830, 856, 858, 868, 872, 487],
  [175],
  [179],
  [559, 560, 756, 142, 582, 584, 750, 754, 758, 760, 774, 776, 778, 780, 736, 140, 168, 170, 154],
  [693, 490],
  [221],
  [187, 712, 706, 196, 692, 710, 716, 718],
  [712, 210, 706, 196, 692, 716, 718, 204, 200, 710],
  [713, 490],
  [191, 196, 706, 710, 692, 712, 716, 718],
  [215],
  [211, 712, 706, 196, 692, 710, 716, 718],
  [227, 712, 706, 692, 716, 718, 196, 710],
  [205, 712, 706, 196, 692, 710, 716, 718],
  [712, 692, 706, 196, 710, 716, 718, 186, 190],
  [693],
  [712, 718, 706, 710, 196, 716]
]

def rowsAtPart51 : Array (List ℕ) := #[
  [718, 196, 706, 710, 716],
  [719],
  [726, 722, 710, 702, 716, 706],
  [319],
  [702, 722, 710, 716, 706],
  [491],
  [743, 758, 710, 714, 722, 732, 766, 716, 776],
  [757, 722, 716, 732, 714, 710],
  [741],
  [763, 732, 710, 722, 714, 766, 716, 776],
  [732, 766, 710, 722, 714, 716, 776, 742, 756],
  [733],
  [766, 714, 710, 722, 716, 776],
  [714, 776, 762, 710, 722, 716],
  [715],
  [776, 716, 722, 710],
  [716, 722, 710],
  [722, 710],
  [710],
  [777]
]

def rowsAtPart52 : Array (List ℕ) := #[
  [859],
  [834, 854, 862, 848, 830],
  [835],
  [851],
  [855],
  [862, 848],
  [171],
  [742, 756, 486, 762],
  [592, 568, 578, 584, 588, 582, 572, 142, 756, 750, 754, 758, 760, 774, 778, 780, 736, 140, 168, 154],
  [593, 756, 780, 778, 774, 750, 754, 758, 760, 736],
  [560, 580, 756, 578, 582, 584, 750, 754, 758, 760, 736, 774, 778, 780, 142, 140, 168, 154],
  [561, 756, 168, 140, 142, 154, 750, 754, 758, 760, 774, 778, 780, 736],
  [582, 584, 142, 578, 173, 756, 750, 754, 758, 760, 736, 774, 778, 780],
  [584, 578, 754, 758, 760, 736, 774, 778, 780, 750, 142, 173, 756],
  [578, 754, 758, 760, 736, 774, 778, 780, 750, 142, 173, 756],
  [756, 762, 173, 486, 142],
  [762, 848],
  [848],
  [969],
  [967]
]

def rowsAtPart53 : Array (List ℕ) := #[
  [995],
  [972, 980, 988, 992],
  [980, 988, 992],
  [988, 992],
  [992],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 540 then (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 400 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []))) else (if i < 460 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])) else (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []))))) else (if i < 800 then (if i < 660 then (if i < 600 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []))) else (if i < 720 then (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD [])) else (if i < 760 then (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD []) else (if i < 780 then rowsAtPart38[i-760]?.getD [] else rowsAtPart39[i-780]?.getD [])))) else (if i < 940 then (if i < 860 then (if i < 820 then rowsAtPart40[i-800]?.getD [] else (if i < 840 then rowsAtPart41[i-820]?.getD [] else rowsAtPart42[i-840]?.getD [])) else (if i < 900 then (if i < 880 then rowsAtPart43[i-860]?.getD [] else rowsAtPart44[i-880]?.getD []) else (if i < 920 then rowsAtPart45[i-900]?.getD [] else rowsAtPart46[i-920]?.getD []))) else (if i < 1000 then (if i < 960 then rowsAtPart47[i-940]?.getD [] else (if i < 980 then rowsAtPart48[i-960]?.getD [] else rowsAtPart49[i-980]?.getD [])) else (if i < 1040 then (if i < 1020 then rowsAtPart50[i-1000]?.getD [] else rowsAtPart51[i-1020]?.getD []) else (if i < 1060 then rowsAtPart52[i-1040]?.getD [] else rowsAtPart53[i-1060]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 12),
  (1, 2, 0, 14),
  (1, 2, 0, 16),
  (1, 2, 0, 18),
  (1, 2, 0, 20),
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 9),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 17),
  (1, 2, 1, 19),
  (1, 2, 1, 21),
  (1, 2, 1, 22)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 9),
  (1, 2, 4, 11),
  (1, 2, 4, 12),
  (1, 2, 4, 13),
  (1, 2, 4, 17),
  (1, 2, 4, 19),
  (1, 2, 4, 21),
  (1, 2, 4, 22),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 14),
  (1, 2, 5, 16),
  (1, 2, 5, 18),
  (1, 2, 5, 21),
  (1, 2, 6, 7),
  (1, 2, 6, 9),
  (1, 2, 6, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 6, 13),
  (1, 2, 6, 17),
  (1, 2, 6, 19),
  (1, 2, 6, 21),
  (1, 2, 6, 22),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 14),
  (1, 2, 7, 16),
  (1, 2, 7, 18),
  (1, 2, 8, 9),
  (1, 2, 8, 11),
  (1, 2, 8, 13),
  (1, 2, 8, 17),
  (1, 2, 8, 19),
  (1, 2, 8, 21),
  (1, 2, 8, 22),
  (1, 2, 9, 10),
  (1, 2, 9, 14),
  (1, 2, 9, 16)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 9, 18),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 17),
  (1, 2, 10, 19),
  (1, 2, 10, 21),
  (1, 2, 10, 22),
  (1, 2, 11, 14),
  (1, 2, 11, 16),
  (1, 2, 11, 18),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 12, 16),
  (1, 2, 12, 19),
  (1, 2, 13, 14),
  (1, 2, 13, 16),
  (1, 2, 13, 18),
  (1, 2, 13, 20),
  (1, 2, 14, 17)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 14, 19),
  (1, 2, 14, 21),
  (1, 2, 14, 22),
  (1, 2, 16, 17),
  (1, 2, 16, 19),
  (1, 2, 16, 21),
  (1, 2, 16, 22),
  (1, 2, 17, 18),
  (1, 2, 17, 21),
  (1, 2, 18, 19),
  (1, 2, 18, 21),
  (1, 2, 18, 22),
  (1, 2, 19, 20),
  (1, 2, 20, 21),
  (1, 3, 0, 6),
  (1, 3, 0, 10),
  (1, 3, 0, 13),
  (1, 3, 0, 16),
  (1, 3, 0, 18),
  (1, 3, 0, 20)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 0, 21),
  (1, 3, 1, 17),
  (1, 3, 2, 6),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 20),
  (1, 3, 2, 21),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 13),
  (1, 3, 6, 15),
  (1, 3, 6, 17),
  (1, 3, 6, 19),
  (1, 3, 6, 21),
  (1, 3, 6, 22),
  (1, 3, 7, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 7, 13),
  (1, 3, 7, 16),
  (1, 3, 7, 18),
  (1, 3, 7, 20),
  (1, 3, 7, 21),
  (1, 3, 8, 13),
  (1, 3, 8, 17),
  (1, 3, 9, 10),
  (1, 3, 9, 13),
  (1, 3, 9, 16),
  (1, 3, 9, 18),
  (1, 3, 9, 20),
  (1, 3, 9, 21),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 10, 15),
  (1, 3, 10, 16),
  (1, 3, 10, 17),
  (1, 3, 10, 18),
  (1, 3, 10, 19)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 10, 22),
  (1, 3, 11, 13),
  (1, 3, 11, 16),
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 12, 20),
  (1, 3, 12, 21),
  (1, 3, 13, 15),
  (1, 3, 13, 16),
  (1, 3, 13, 17),
  (1, 3, 13, 18),
  (1, 3, 13, 19),
  (1, 3, 13, 20),
  (1, 3, 13, 22),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 15, 18),
  (1, 3, 15, 20),
  (1, 3, 15, 21),
  (1, 3, 16, 17)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 16, 19),
  (1, 3, 16, 20),
  (1, 3, 16, 21),
  (1, 3, 16, 22),
  (1, 3, 17, 18),
  (1, 3, 17, 20),
  (1, 3, 17, 21),
  (1, 3, 18, 19),
  (1, 3, 18, 20),
  (1, 3, 18, 21),
  (1, 3, 18, 22),
  (1, 3, 19, 20),
  (1, 3, 19, 21),
  (1, 3, 20, 22),
  (1, 3, 21, 22),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 8),
  (1, 4, 0, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 0, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 15),
  (1, 4, 1, 17),
  (1, 4, 1, 18),
  (1, 4, 1, 19),
  (1, 4, 1, 20),
  (1, 4, 1, 21),
  (1, 4, 1, 22),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 2, 13),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 15),
  (1, 4, 3, 17),
  (1, 4, 3, 18),
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 3, 21),
  (1, 4, 3, 22),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 15)
]

def keysAtPart11 : Array (Key) := #[
  (1, 4, 6, 17),
  (1, 4, 6, 18),
  (1, 4, 6, 19),
  (1, 4, 6, 20),
  (1, 4, 6, 22),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 7, 15),
  (1, 4, 7, 19),
  (1, 4, 7, 21),
  (1, 4, 8, 9),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 15),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 8, 19),
  (1, 4, 8, 20)
]

def keysAtPart12 : Array (Key) := #[
  (1, 4, 8, 21),
  (1, 4, 8, 22),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 10, 15),
  (1, 4, 10, 17),
  (1, 4, 10, 18),
  (1, 4, 10, 19),
  (1, 4, 10, 20),
  (1, 4, 10, 21),
  (1, 4, 10, 22),
  (1, 4, 11, 13),
  (1, 4, 12, 13),
  (1, 4, 12, 17),
  (1, 4, 12, 18),
  (1, 4, 12, 20),
  (1, 4, 13, 15),
  (1, 4, 13, 17)
]

def keysAtPart13 : Array (Key) := #[
  (1, 4, 13, 18),
  (1, 4, 13, 19),
  (1, 4, 13, 20),
  (1, 4, 13, 21),
  (1, 4, 13, 22),
  (1, 4, 17, 18),
  (1, 4, 17, 20),
  (1, 4, 17, 21),
  (1, 4, 18, 19),
  (1, 4, 18, 20),
  (1, 4, 18, 21),
  (1, 4, 19, 20),
  (1, 4, 20, 21),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 10),
  (1, 6, 0, 13),
  (1, 6, 0, 17)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 14),
  (1, 6, 1, 15),
  (1, 6, 1, 16),
  (1, 6, 1, 17),
  (1, 6, 1, 19),
  (1, 6, 1, 21),
  (1, 6, 1, 22),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 10),
  (1, 6, 2, 13),
  (1, 6, 2, 17),
  (1, 6, 3, 4),
  (1, 6, 3, 9)
]

def keysAtPart15 : Array (Key) := #[
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 3, 17),
  (1, 6, 3, 19),
  (1, 6, 3, 21),
  (1, 6, 3, 22),
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 13),
  (1, 6, 4, 17),
  (1, 6, 4, 20),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 6, 5, 15),
  (1, 6, 5, 16),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 8, 9),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 14),
  (1, 6, 8, 15),
  (1, 6, 8, 16),
  (1, 6, 8, 17),
  (1, 6, 8, 19),
  (1, 6, 8, 21),
  (1, 6, 8, 22),
  (1, 6, 9, 10),
  (1, 6, 9, 13),
  (1, 6, 9, 17),
  (1, 6, 10, 11)
]

def keysAtPart17 : Array (Key) := #[
  (1, 6, 10, 12),
  (1, 6, 10, 14),
  (1, 6, 10, 15),
  (1, 6, 10, 16),
  (1, 6, 10, 17),
  (1, 6, 10, 19),
  (1, 6, 10, 21),
  (1, 6, 10, 22),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 6, 11, 17),
  (1, 6, 11, 19),
  (1, 6, 11, 21),
  (1, 6, 12, 13),
  (1, 6, 12, 17),
  (1, 6, 13, 14),
  (1, 6, 13, 15),
  (1, 6, 13, 16),
  (1, 6, 13, 17),
  (1, 6, 13, 19)
]

def keysAtPart18 : Array (Key) := #[
  (1, 6, 13, 21),
  (1, 6, 13, 22),
  (1, 6, 14, 17),
  (1, 6, 14, 20),
  (1, 6, 15, 17),
  (1, 6, 16, 17),
  (1, 6, 17, 19),
  (1, 6, 17, 20),
  (1, 6, 17, 21),
  (1, 6, 17, 22),
  (1, 6, 19, 20),
  (1, 6, 20, 21),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 11),
  (1, 10, 2, 13),
  (1, 10, 2, 17),
  (1, 10, 2, 19)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 2, 21),
  (1, 10, 2, 22),
  (1, 10, 3, 4),
  (1, 10, 3, 7),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 15),
  (1, 10, 3, 16),
  (1, 10, 3, 17),
  (1, 10, 3, 19),
  (1, 10, 3, 21),
  (1, 10, 3, 22),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 13)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 4, 17),
  (1, 10, 4, 19),
  (1, 10, 4, 21),
  (1, 10, 4, 22),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 5, 16),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15)
]

def keysAtPart21 : Array (Key) := #[
  (1, 10, 9, 16),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 11, 16),
  (1, 10, 11, 17),
  (1, 10, 11, 19),
  (1, 10, 11, 21),
  (1, 10, 11, 22),
  (1, 10, 12, 13),
  (1, 10, 12, 17),
  (1, 10, 12, 19),
  (1, 10, 12, 21),
  (1, 10, 12, 22),
  (1, 10, 13, 14),
  (1, 10, 13, 15),
  (1, 10, 13, 16),
  (1, 10, 13, 17),
  (1, 10, 13, 19),
  (1, 10, 13, 22)
]

def keysAtPart22 : Array (Key) := #[
  (1, 10, 14, 17),
  (1, 10, 14, 19),
  (1, 10, 14, 21),
  (1, 10, 14, 22),
  (1, 10, 15, 17),
  (1, 10, 15, 19),
  (1, 10, 15, 21),
  (1, 10, 15, 22),
  (1, 10, 16, 17),
  (1, 10, 16, 19),
  (1, 10, 16, 21),
  (1, 10, 16, 22),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 3, 16),
  (1, 12, 3, 18),
  (1, 12, 3, 20)
]

def keysAtPart23 : Array (Key) := #[
  (1, 12, 4, 6),
  (1, 12, 4, 8),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 15),
  (1, 12, 4, 16),
  (1, 12, 4, 18),
  (1, 12, 4, 20),
  (1, 12, 4, 21),
  (1, 12, 5, 14),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15),
  (1, 12, 6, 16),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 16)
]

def keysAtPart24 : Array (Key) := #[
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 10, 16),
  (1, 12, 11, 13),
  (1, 12, 11, 16),
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 16),
  (1, 12, 13, 18),
  (1, 12, 13, 20),
  (1, 12, 14, 15),
  (1, 12, 14, 16),
  (1, 12, 14, 18),
  (1, 12, 14, 20),
  (1, 12, 15, 16),
  (1, 12, 15, 18),
  (1, 12, 15, 20),
  (1, 12, 16, 18),
  (1, 12, 16, 20)
]

def keysAtPart25 : Array (Key) := #[
  (1, 12, 16, 21),
  (1, 12, 20, 21),
  (1, 15, 0, 10),
  (1, 15, 1, 5),
  (1, 15, 1, 6),
  (1, 15, 1, 7),
  (1, 15, 1, 8),
  (1, 15, 1, 9),
  (1, 15, 1, 10),
  (1, 15, 1, 11),
  (1, 15, 1, 13),
  (1, 15, 1, 16),
  (1, 15, 1, 17),
  (1, 15, 1, 18),
  (1, 15, 1, 19),
  (1, 15, 1, 20),
  (1, 15, 1, 21),
  (1, 15, 1, 22),
  (1, 15, 5, 10),
  (1, 15, 5, 11)
]

def keysAtPart26 : Array (Key) := #[
  (1, 15, 5, 14),
  (1, 15, 5, 18),
  (1, 15, 5, 20),
  (1, 15, 5, 21),
  (1, 15, 6, 10),
  (1, 15, 6, 11),
  (1, 15, 6, 12),
  (1, 15, 6, 13),
  (1, 15, 6, 14),
  (1, 15, 6, 16),
  (1, 15, 6, 20),
  (1, 15, 6, 21),
  (1, 15, 7, 10),
  (1, 15, 7, 12),
  (1, 15, 7, 21),
  (1, 15, 8, 10),
  (1, 15, 8, 11),
  (1, 15, 8, 12),
  (1, 15, 8, 13),
  (1, 15, 8, 14)
]

def keysAtPart27 : Array (Key) := #[
  (1, 15, 8, 16),
  (1, 15, 8, 20),
  (1, 15, 8, 21),
  (1, 15, 9, 10),
  (1, 15, 9, 12),
  (1, 15, 10, 11),
  (1, 15, 10, 12),
  (1, 15, 10, 13),
  (1, 15, 10, 14),
  (1, 15, 10, 16),
  (1, 15, 10, 17),
  (1, 15, 10, 18),
  (1, 15, 10, 19),
  (1, 15, 10, 20),
  (1, 15, 10, 21),
  (1, 15, 10, 22),
  (1, 15, 11, 12),
  (1, 15, 11, 13),
  (1, 15, 11, 16),
  (1, 15, 11, 17)
]

def keysAtPart28 : Array (Key) := #[
  (1, 15, 11, 18),
  (1, 15, 11, 21),
  (1, 15, 12, 13),
  (1, 15, 12, 14),
  (1, 15, 12, 16),
  (1, 15, 12, 19),
  (1, 15, 12, 20),
  (1, 15, 12, 21),
  (1, 15, 12, 22),
  (1, 15, 13, 14),
  (1, 15, 13, 16),
  (1, 15, 13, 18),
  (1, 15, 13, 20),
  (1, 15, 13, 21),
  (1, 15, 14, 16),
  (1, 15, 14, 17),
  (1, 15, 14, 18),
  (1, 15, 14, 21),
  (1, 15, 16, 18),
  (1, 15, 16, 20)
]

def keysAtPart29 : Array (Key) := #[
  (1, 15, 16, 21),
  (1, 15, 17, 18),
  (1, 15, 17, 20),
  (1, 15, 17, 21),
  (1, 15, 18, 20),
  (1, 15, 19, 21),
  (1, 15, 20, 21),
  (1, 16, 0, 1),
  (1, 16, 0, 3),
  (1, 16, 0, 10),
  (1, 16, 0, 13),
  (1, 16, 1, 2),
  (1, 16, 1, 7),
  (1, 16, 1, 8),
  (1, 16, 1, 9),
  (1, 16, 1, 10),
  (1, 16, 1, 11),
  (1, 16, 1, 15),
  (1, 16, 1, 17),
  (1, 16, 1, 18)
]

def keysAtPart30 : Array (Key) := #[
  (1, 16, 1, 19),
  (1, 16, 1, 20),
  (1, 16, 1, 21),
  (1, 16, 1, 22),
  (1, 16, 2, 3),
  (1, 16, 2, 10),
  (1, 16, 2, 13),
  (1, 16, 2, 20),
  (1, 16, 3, 7),
  (1, 16, 3, 8),
  (1, 16, 3, 9),
  (1, 16, 3, 10),
  (1, 16, 3, 11),
  (1, 16, 3, 12),
  (1, 16, 3, 13),
  (1, 16, 3, 15),
  (1, 16, 3, 17),
  (1, 16, 3, 18),
  (1, 16, 3, 19),
  (1, 16, 3, 20)
]

def keysAtPart31 : Array (Key) := #[
  (1, 16, 3, 21),
  (1, 16, 3, 22),
  (1, 16, 7, 10),
  (1, 16, 7, 13),
  (1, 16, 8, 10),
  (1, 16, 8, 12),
  (1, 16, 8, 13),
  (1, 16, 8, 17),
  (1, 16, 8, 18),
  (1, 16, 8, 21),
  (1, 16, 9, 10),
  (1, 16, 9, 13),
  (1, 16, 10, 11),
  (1, 16, 10, 12),
  (1, 16, 10, 13),
  (1, 16, 10, 15),
  (1, 16, 10, 17),
  (1, 16, 10, 18),
  (1, 16, 10, 19),
  (1, 16, 10, 20)
]

def keysAtPart32 : Array (Key) := #[
  (1, 16, 10, 22),
  (1, 16, 11, 13),
  (1, 16, 11, 18),
  (1, 16, 12, 17),
  (1, 16, 12, 20),
  (1, 16, 13, 15),
  (1, 16, 13, 17),
  (1, 16, 13, 18),
  (1, 16, 13, 19),
  (1, 16, 13, 20),
  (1, 16, 13, 21),
  (1, 16, 13, 22),
  (1, 16, 17, 18),
  (1, 16, 17, 20),
  (1, 16, 18, 20),
  (1, 16, 18, 21),
  (1, 16, 20, 21),
  (1, 18, 0, 1),
  (1, 18, 0, 3),
  (1, 18, 0, 5)
]

def keysAtPart33 : Array (Key) := #[
  (1, 18, 0, 10),
  (1, 18, 0, 13),
  (1, 18, 0, 17),
  (1, 18, 1, 2),
  (1, 18, 1, 4),
  (1, 18, 1, 5),
  (1, 18, 1, 9),
  (1, 18, 1, 10),
  (1, 18, 1, 11),
  (1, 18, 1, 12),
  (1, 18, 1, 14),
  (1, 18, 1, 15),
  (1, 18, 1, 16),
  (1, 18, 1, 17),
  (1, 18, 1, 19),
  (1, 18, 1, 20),
  (1, 18, 1, 21),
  (1, 18, 1, 22),
  (1, 18, 2, 3),
  (1, 18, 2, 5)
]

def keysAtPart34 : Array (Key) := #[
  (1, 18, 2, 10),
  (1, 18, 2, 13),
  (1, 18, 2, 17),
  (1, 18, 3, 4),
  (1, 18, 3, 5),
  (1, 18, 3, 9),
  (1, 18, 3, 10),
  (1, 18, 3, 11),
  (1, 18, 3, 12),
  (1, 18, 3, 14),
  (1, 18, 3, 15),
  (1, 18, 3, 16),
  (1, 18, 3, 17),
  (1, 18, 3, 19),
  (1, 18, 3, 20),
  (1, 18, 3, 21),
  (1, 18, 3, 22),
  (1, 18, 4, 5),
  (1, 18, 4, 10),
  (1, 18, 4, 13)
]

def keysAtPart35 : Array (Key) := #[
  (1, 18, 4, 17),
  (1, 18, 5, 9),
  (1, 18, 5, 10),
  (1, 18, 5, 11),
  (1, 18, 5, 12),
  (1, 18, 5, 13),
  (1, 18, 5, 14),
  (1, 18, 5, 15),
  (1, 18, 5, 16),
  (1, 18, 5, 19),
  (1, 18, 5, 20),
  (1, 18, 5, 21),
  (1, 18, 5, 22),
  (1, 18, 9, 10),
  (1, 18, 9, 13),
  (1, 18, 9, 17),
  (1, 18, 10, 11),
  (1, 18, 10, 12),
  (1, 18, 10, 13),
  (1, 18, 10, 14)
]

def keysAtPart36 : Array (Key) := #[
  (1, 18, 10, 15),
  (1, 18, 10, 16),
  (1, 18, 10, 17),
  (1, 18, 10, 19),
  (1, 18, 10, 20),
  (1, 18, 10, 21),
  (1, 18, 10, 22),
  (1, 18, 11, 13),
  (1, 18, 11, 17),
  (1, 18, 12, 13),
  (1, 18, 12, 17),
  (1, 18, 12, 19),
  (1, 18, 12, 21),
  (1, 18, 13, 14),
  (1, 18, 13, 15),
  (1, 18, 13, 16),
  (1, 18, 13, 17),
  (1, 18, 13, 19),
  (1, 18, 13, 20),
  (1, 18, 13, 21)
]

def keysAtPart37 : Array (Key) := #[
  (1, 18, 13, 22),
  (1, 18, 14, 17),
  (1, 18, 15, 17),
  (1, 18, 16, 17),
  (1, 18, 17, 19),
  (1, 18, 17, 20),
  (1, 18, 17, 21),
  (1, 18, 17, 22),
  (1, 18, 19, 20),
  (1, 18, 20, 21),
  (1, 21, 0, 1),
  (1, 21, 0, 3),
  (1, 21, 0, 5),
  (1, 21, 0, 7),
  (1, 21, 0, 12),
  (1, 21, 0, 13),
  (1, 21, 0, 17),
  (1, 21, 0, 19),
  (1, 21, 1, 2),
  (1, 21, 1, 5)
]

def keysAtPart38 : Array (Key) := #[
  (1, 21, 1, 7),
  (1, 21, 1, 11),
  (1, 21, 1, 12),
  (1, 21, 1, 15),
  (1, 21, 1, 17),
  (1, 21, 1, 19),
  (1, 21, 1, 20),
  (1, 21, 1, 22),
  (1, 21, 2, 3),
  (1, 21, 2, 5),
  (1, 21, 2, 7),
  (1, 21, 2, 13),
  (1, 21, 2, 17),
  (1, 21, 2, 19),
  (1, 21, 3, 5),
  (1, 21, 3, 7),
  (1, 21, 3, 11),
  (1, 21, 3, 12),
  (1, 21, 3, 14),
  (1, 21, 3, 15)
]

def keysAtPart39 : Array (Key) := #[
  (1, 21, 3, 17),
  (1, 21, 3, 19),
  (1, 21, 3, 20),
  (1, 21, 3, 22),
  (1, 21, 4, 5),
  (1, 21, 4, 7),
  (1, 21, 4, 17),
  (1, 21, 4, 19),
  (1, 21, 5, 6),
  (1, 21, 5, 11),
  (1, 21, 5, 12),
  (1, 21, 5, 13),
  (1, 21, 5, 14),
  (1, 21, 5, 15),
  (1, 21, 5, 16),
  (1, 21, 5, 18),
  (1, 21, 5, 20),
  (1, 21, 5, 22),
  (1, 21, 6, 7),
  (1, 21, 6, 17)
]

def keysAtPart40 : Array (Key) := #[
  (1, 21, 6, 19),
  (1, 21, 7, 11),
  (1, 21, 7, 12),
  (1, 21, 7, 13),
  (1, 21, 7, 14),
  (1, 21, 7, 15),
  (1, 21, 7, 16),
  (1, 21, 7, 18),
  (1, 21, 7, 20),
  (1, 21, 7, 22),
  (1, 21, 11, 12),
  (1, 21, 11, 13),
  (1, 21, 11, 14),
  (1, 21, 11, 17),
  (1, 21, 11, 19),
  (1, 21, 12, 13),
  (1, 21, 12, 17),
  (1, 21, 12, 19),
  (1, 21, 12, 22),
  (1, 21, 13, 14)
]

def keysAtPart41 : Array (Key) := #[
  (1, 21, 13, 15),
  (1, 21, 13, 17),
  (1, 21, 13, 19),
  (1, 21, 13, 20),
  (1, 21, 13, 22),
  (1, 21, 14, 17),
  (1, 21, 14, 19),
  (1, 21, 15, 17),
  (1, 21, 15, 19),
  (1, 21, 16, 17),
  (1, 21, 16, 19),
  (1, 21, 17, 18),
  (1, 21, 17, 20),
  (1, 21, 17, 22),
  (1, 21, 18, 19),
  (1, 21, 19, 20),
  (1, 21, 19, 22),
  (2, 6957733, 0, 0),
  (2, 1453482, 0, 0),
  (2, 6957739, 0, 0)
]

def keysAtPart42 : Array (Key) := #[
  (2, 2569594, 0, 0),
  (2, 1193386, 0, 0),
  (2, 1451370, 0, 0),
  (2, 669354, 0, 0),
  (2, 6953633, 0, 0),
  (2, 6953641, 0, 0),
  (2, 3517812, 0, 0),
  (2, 5223157, 0, 0),
  (2, 6990517, 0, 0),
  (2, 6261749, 0, 0),
  (2, 8264677, 0, 0),
  (2, 1324394, 0, 0),
  (2, 1517034, 0, 0),
  (2, 1516906, 0, 0),
  (2, 2565482, 0, 0),
  (2, 8372197, 0, 0),
  (2, 8364005, 0, 0),
  (2, 5941925, 0, 0),
  (2, 6986409, 0, 0),
  (2, 1418614, 0, 0)
]

def keysAtPart43 : Array (Key) := #[
  (2, 5900965, 0, 0),
  (2, 3487082, 0, 0),
  (2, 2752928, 0, 0),
  (2, 2045434, 0, 0),
  (2, 8333304, 0, 0),
  (2, 1254778, 0, 0),
  (2, 3024298, 0, 0),
  (2, 458864, 0, 0),
  (2, 2368874, 0, 0),
  (2, 4854457, 0, 0),
  (2, 1312104, 0, 0),
  (2, 8259552, 0, 0),
  (2, 3157354, 0, 0),
  (2, 3351914, 0, 0),
  (2, 6959785, 0, 0),
  (2, 5968545, 0, 0),
  (2, 327792, 0, 0),
  (2, 131168, 0, 0),
  (2, 8265697, 0, 0),
  (2, 2499690, 0, 0)
]

def keysAtPart44 : Array (Key) := #[
  (2, 2762154, 0, 0),
  (2, 405610, 0, 0),
  (2, 6959787, 0, 0),
  (2, 4954789, 0, 0),
  (2, 5938853, 0, 0),
  (2, 4861611, 0, 0),
  (2, 8036261, 0, 0),
  (2, 7312101, 0, 0),
  (2, 6196197, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 440 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 320 then (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))) else (if i < 380 then (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)))))) else (if i < 660 then (if i < 540 then (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0)))) else (if i < 600 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0))))) else (if i < 780 then (if i < 720 then (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else keysAtPart35[i-700]?.getD (3,0,0,0))) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else (if i < 760 then keysAtPart37[i-740]?.getD (3,0,0,0) else keysAtPart38[i-760]?.getD (3,0,0,0)))) else (if i < 840 then (if i < 800 then keysAtPart39[i-780]?.getD (3,0,0,0) else (if i < 820 then keysAtPart40[i-800]?.getD (3,0,0,0) else keysAtPart41[i-820]?.getD (3,0,0,0))) else (if i < 860 then keysAtPart42[i-840]?.getD (3,0,0,0) else (if i < 880 then keysAtPart43[i-860]?.getD (3,0,0,0) else keysAtPart44[i-880]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(388, 467), (406, 471), (412, 475), (418, 479), (423, 483), (434, 487), (440, 495), (441, 499), (442, 503), (443, 505), (839, 0)],
  [(889, 489), (864, 734), (517, 693), (568, 715), (840, 0)],
  [(890, 732), (516, 693), (567, 715), (863, 0)],
  [(515, 693), (522, 701), (530, 703), (541, 707), (553, 711), (566, 715), (572, 717), (579, 723), (582, 725), (584, 727), (586, 733), (840, 0)],
  [(892, 731), (374, 465), (410, 485), (413, 491), (890, 0)],
  [(372, 467), (373, 471), (374, 475), (375, 479), (376, 483), (377, 487), (378, 495), (379, 499), (380, 503), (381, 505), (839, 0)],
  [(892, 731), (894, 465), (505, 705), (507, 709), (514, 729), (890, 0)],
  [(892, 731), (894, 465), (895, 693), (840, 714), (533, 705), (544, 709), (565, 729), (890, 0)],
  [(416, 485), (419, 491), (896, 0)],
  [(386, 467), (405, 471), (410, 475), (416, 479), (421, 483), (429, 487), (430, 495), (431, 499), (432, 503), (433, 505), (839, 0)],
  [(336, 295), (347, 321), (872, 0)],
  [(285, 279), (302, 283), (319, 287), (329, 293), (341, 297), (349, 299), (355, 303), (362, 311), (363, 317), (838, 0)],
  [(900, 305), (866, 286), (275, 277), (293, 281), (309, 285), (316, 295), (317, 299), (318, 301), (320, 307), (321, 309), (323, 317), (325, 321), (877, 0)],
  [(382, 467), (395, 471), (396, 475), (397, 479), (398, 483), (399, 487), (400, 495), (401, 499), (402, 503), (403, 505), (839, 0)],
  [(889, 489), (894, 465), (898, 485), (902, 469), (446, 491), (450, 493), (871, 0)],
  [(390, 467), (408, 471), (414, 475), (420, 479), (424, 483), (436, 487), (448, 495), (449, 499), (450, 503), (451, 505), (839, 0)],
  [(900, 305), (274, 277), (292, 281), (298, 285), (299, 295), (301, 301), (303, 307), (304, 309), (305, 311), (306, 315), (308, 321), (872, 0)],
  [(900, 305), (278, 277), (296, 281), (313, 285), (337, 295), (353, 301), (356, 307), (357, 309), (361, 321), (872, 0)],
  [(900, 305), (277, 277), (295, 281), (311, 285), (340, 301), (342, 307), (343, 309), (899, 0)],
  [(901, 318), (324, 287), (352, 299), (371, 317), (838, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(900, 305), (326, 295), (328, 301), (335, 321), (872, 0)],
  [(900, 305), (282, 295), (284, 301), (291, 321), (872, 0)],
  [(281, 279), (298, 283), (309, 287), (310, 293), (311, 297), (312, 299), (313, 303), (314, 311), (315, 317), (838, 0)],
  [(905, 283), (907, 297), (908, 302), (360, 319), (906, 0)],
  [(276, 277), (294, 281), (330, 307), (331, 309), (909, 0)],
  [(911, 285), (913, 293), (912, 278), (273, 277), (280, 281), (286, 307), (287, 309), (910, 0)],
  [(905, 283), (914, 314), (289, 279), (322, 287), (333, 293), (345, 297), (351, 299), (359, 303), (370, 317), (838, 0)],
  [(598, 739), (616, 743), (627, 753), (636, 757), (643, 761), (646, 763), (652, 773), (653, 777), (851, 0)],
  [(900, 305), (916, 771), (279, 277), (288, 279), (297, 281), (305, 283), (314, 285), (332, 293), (338, 295), (344, 297), (350, 299), (354, 301), (358, 303), (364, 307), (365, 309), (366, 315), (367, 317), (368, 319), (369, 321), (877, 0)],
  [(916, 771), (917, 311), (868, 772), (642, 759), (654, 777), (915, 0)],
  [(889, 489), (894, 465), (898, 485), (902, 469), (904, 493), (916, 771), (871, 490), (903, 503), (407, 471), (413, 475), (419, 479), (444, 495), (445, 499), (447, 505), (839, 0)],
  [(889, 489), (894, 465), (898, 485), (902, 469), (904, 493), (919, 466), (383, 475), (384, 479), (389, 491), (391, 495), (392, 499), (393, 503), (394, 505), (870, 0)],
  [(750, 967), (760, 981), (764, 1001), (765, 1005), (766, 1007), (767, 1011), (884, 0)],
  [(921, 969), (843, 972), (751, 967), (782, 1007), (783, 1011), (884, 0)],
  [(757, 967), (781, 973), (787, 975), (800, 979), (826, 995), (830, 999), (834, 1003), (835, 1007), (836, 1011), (862, 0)],
  [(785, 975), (798, 979), (804, 995), (806, 999), (807, 1003), (862, 0)],
  [(767, 969), (783, 973), (797, 977), (809, 981), (818, 991), (824, 993), (833, 1001), (836, 1005), (843, 0)],
  [(94, 139), (102, 143), (110, 153), (111, 157), (112, 161), (113, 165), (114, 169), (115, 173), (116, 177), (117, 181), (118, 183), (848, 0)],
  [(926, 151), (132, 157), (146, 163), (162, 171), (169, 175), (174, 183), (847, 0)],
  [(916, 771), (593, 739), (609, 743), (624, 757), (626, 763), (628, 773), (629, 779), (879, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(917, 311), (289, 279), (306, 283), (322, 287), (333, 293), (345, 297), (351, 299), (359, 303), (370, 317), (838, 0)],
  [(926, 151), (845, 580), (859, 562), (471, 0)],
  [(916, 771), (930, 564), (452, 559), (473, 581), (878, 0)],
  [(23, 115), (26, 127), (27, 131), (28, 135), (858, 0)],
  [(916, 771), (917, 311), (929, 315), (284, 279), (301, 283), (328, 293), (340, 297), (353, 303), (908, 0)],
  [(190, 187), (209, 191), (220, 197), (236, 201), (247, 205), (255, 209), (259, 211), (265, 221), (266, 225), (267, 227), (861, 0)],
  [(916, 771), (917, 311), (929, 315), (286, 279), (303, 283), (330, 293), (342, 297), (356, 303), (908, 0)],
  [(934, 219), (187, 187), (206, 191), (227, 199), (233, 201), (256, 221), (257, 225), (852, 0)],
  [(15, 95), (25, 101), (40, 105), (52, 109), (63, 113), (71, 117), (75, 121), (76, 125), (77, 129), (78, 133), (837, 0)],
  [(916, 771), (917, 311), (929, 315), (282, 279), (299, 283), (326, 293), (336, 297), (337, 303), (908, 0)],
  [(916, 771), (917, 311), (929, 315), (291, 279), (308, 283), (335, 293), (347, 297), (361, 303), (908, 0)],
  [(916, 771), (917, 311), (929, 315), (273, 279), (274, 283), (276, 293), (277, 297), (278, 303), (908, 0)],
  [(926, 151), (95, 139), (103, 143), (119, 153), (127, 157), (133, 163), (134, 165), (135, 169), (136, 171), (137, 173), (138, 175), (139, 177), (140, 183), (847, 0)],
  [(934, 219), (177, 185), (215, 199), (216, 203), (218, 209), (222, 223), (223, 225), (224, 229), (875, 0)],
  [(934, 219), (176, 185), (201, 199), (211, 223), (214, 229), (875, 0)],
  [(926, 151), (99, 139), (131, 157), (145, 163), (161, 171), (168, 175), (171, 177), (847, 0)],
  [(934, 219), (180, 185), (228, 199), (261, 223), (264, 229), (875, 0)],
  [(934, 219), (192, 187), (211, 191), (222, 197), (230, 199), (238, 201), (249, 205), (261, 211), (268, 221), (271, 225), (852, 0)],
  [(900, 305), (916, 771), (929, 315), (933, 301), (934, 219), (935, 307), (938, 295), (939, 321), (940, 277), (911, 285), (853, 220), (873, 226), (270, 0)],
  [(934, 219), (178, 185), (225, 199), (241, 229), (875, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(1, 93), (20, 103), (21, 107), (22, 111), (29, 137), (932, 0)],
  [(6, 93), (33, 103), (47, 107), (58, 111), (68, 115), (72, 117), (79, 127), (80, 131), (81, 135), (82, 137), (858, 0)],
  [(916, 771), (917, 311), (929, 315), (280, 279), (292, 283), (294, 293), (295, 297), (296, 303), (908, 0)],
  [(0, 95), (1, 101), (2, 105), (3, 109), (4, 113), (5, 117), (6, 121), (7, 125), (8, 129), (9, 133), (837, 0)],
  [(17, 95), (27, 101), (42, 105), (54, 109), (65, 113), (74, 117), (80, 121), (84, 125), (89, 129), (92, 133), (837, 0)],
  [(952, 93), (953, 131), (34, 103), (48, 107), (59, 111), (69, 115), (83, 127), (86, 137), (858, 0)],
  [(937, 119), (53, 109), (64, 113), (87, 129), (860, 0)],
  [(952, 93), (953, 131), (31, 103), (45, 107), (50, 111), (51, 115), (56, 137), (858, 0)],
  [(937, 119), (61, 113), (70, 129), (860, 0)],
  [(952, 93), (953, 131), (35, 103), (49, 107), (60, 111), (91, 137), (858, 0)],
  [(937, 119), (952, 93), (953, 131), (954, 125), (955, 127), (956, 109), (957, 115), (958, 129), (860, 112), (32, 103), (46, 107), (57, 111), (67, 137), (858, 0)],
  [(934, 219), (179, 185), (226, 199), (252, 229), (875, 0)],
  [(934, 219), (193, 187), (212, 191), (223, 197), (239, 201), (250, 205), (262, 211), (269, 221), (272, 227), (854, 0)],
  [(961, 225), (203, 203), (943, 0)],
  [(934, 219), (951, 281), (961, 225), (942, 197), (962, 191), (946, 223), (948, 201), (947, 186), (175, 185), (182, 199), (195, 229), (875, 0)],
  [(916, 771), (917, 311), (929, 315), (283, 279), (300, 283), (327, 293), (339, 297), (348, 303), (908, 0)],
  [(964, 299), (184, 203), (185, 205), (188, 211), (963, 0)],
  [(951, 281), (961, 225), (964, 299), (945, 211), (946, 223), (963, 204), (960, 0)],
  [(951, 281), (961, 225), (964, 299), (942, 197), (965, 187), (966, 202), (232, 201), (242, 205), (243, 211), (947, 0)],
  [(938, 295), (939, 321), (940, 277), (951, 281), (964, 299), (942, 197), (967, 208), (244, 205), (254, 211), (936, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(968, 594), (500, 585), (501, 593), (844, 0)],
  [(938, 295), (939, 321), (940, 277), (951, 281), (964, 299), (218, 197), (244, 205), (254, 211), (936, 0)],
  [(952, 93), (953, 131), (10, 103), (11, 107), (12, 111), (13, 115), (14, 117), (16, 127), (18, 135), (19, 137), (858, 0)],
  [(952, 93), (953, 131), (949, 101), (950, 121), (971, 95), (959, 104), (37, 107), (38, 111), (39, 115), (44, 137), (858, 0)],
  [(949, 101), (950, 121), (971, 95), (972, 134), (43, 105), (55, 109), (66, 113), (85, 125), (90, 129), (93, 133), (837, 0)],
  [(36, 103), (88, 127), (973, 0)],
  [(949, 101), (950, 121), (971, 95), (974, 135), (959, 104), (30, 103), (41, 127), (972, 0)],
  [(951, 281), (961, 225), (964, 299), (181, 187), (196, 191), (197, 197), (198, 201), (199, 205), (200, 211), (947, 0)],
  [(951, 281), (961, 225), (964, 299), (175, 187), (176, 191), (177, 197), (178, 201), (179, 205), (180, 211), (947, 0)],
  [(676, 831), (695, 835), (711, 839), (725, 849), (732, 853), (739, 855), (746, 863), (749, 869), (841, 0)],
  [(926, 151), (128, 157), (141, 161), (151, 177), (153, 183), (849, 0)],
  [(898, 485), (385, 467), (404, 471), (409, 475), (415, 479), (422, 487), (425, 495), (426, 499), (427, 503), (428, 505), (882, 0)],
  [(925, 1011), (978, 871), (756, 967), (764, 969), (772, 971), (780, 973), (786, 975), (799, 979), (813, 989), (816, 991), (821, 993), (825, 995), (827, 997), (829, 999), (831, 1003), (832, 1007), (862, 0)],
  [(925, 1011), (978, 871), (770, 971), (802, 991), (805, 997), (924, 0)],
  [(978, 871), (765, 969), (773, 971), (814, 989), (817, 991), (822, 993), (828, 997), (923, 0)],
  [(599, 739), (617, 743), (628, 753), (637, 757), (647, 763), (655, 779), (918, 0)],
  [(925, 1011), (778, 973), (792, 977), (825, 1001), (885, 0)],
  [(674, 831), (693, 835), (709, 839), (723, 849), (731, 853), (737, 855), (744, 863), (748, 869), (841, 0)],
  [(916, 771), (978, 871), (984, 773), (986, 867), (661, 829), (681, 833), (699, 837), (714, 847), (718, 849), (727, 851), (733, 857), (734, 859), (735, 861), (738, 869), (740, 873), (881, 0)],
  [(916, 771), (978, 871), (984, 773), (986, 867), (657, 829), (663, 833), (664, 837), (666, 847), (667, 849), (668, 851), (670, 857), (671, 859), (672, 861), (675, 869), (677, 873), (881, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(978, 871), (986, 867), (672, 831), (691, 835), (708, 839), (721, 849), (735, 855), (743, 863), (880, 0)],
  [(925, 1011), (978, 871), (986, 867), (981, 1001), (982, 981), (983, 1005), (885, 976), (769, 971), (784, 975), (788, 979), (790, 991), (794, 999), (795, 1003), (862, 0)],
  [(916, 771), (978, 871), (984, 773), (986, 867), (989, 861), (881, 760), (928, 753), (633, 757), (644, 777), (842, 0)],
  [(96, 139), (104, 143), (120, 153), (125, 155), (147, 169), (148, 171), (149, 173), (150, 175), (152, 179), (979, 0)],
  [(992, 165), (100, 139), (109, 143), (124, 153), (158, 169), (166, 173), (172, 177), (927, 0)],
  [(992, 165), (993, 181), (130, 157), (144, 161), (170, 183), (848, 0)],
  [(978, 871), (986, 867), (880, 834), (658, 829), (678, 833), (683, 837), (685, 847), (687, 851), (688, 853), (689, 857), (690, 859), (696, 873), (991, 0)],
  [(916, 771), (984, 773), (986, 867), (989, 861), (593, 739), (624, 757), (625, 761), (626, 763), (629, 779), (987, 855), (988, 831), (995, 848), (660, 829), (680, 833), (698, 837), (713, 847), (716, 851), (717, 853), (719, 857), (720, 859), (726, 873), (879, 0)],
  [(978, 871), (986, 867), (593, 739), (625, 761), (626, 763), (996, 868), (987, 855), (988, 831), (694, 835), (724, 849), (880, 0)],
  [(986, 867), (989, 861), (659, 829), (679, 833), (697, 837), (701, 847), (703, 851), (704, 853), (706, 857), (707, 859), (710, 869), (712, 873), (928, 0)],
  [(916, 771), (984, 773), (986, 867), (989, 861), (593, 739), (609, 743), (624, 757), (626, 763), (629, 779), (998, 839), (997, 862), (662, 829), (682, 833), (700, 837), (715, 847), (728, 851), (730, 853), (741, 857), (742, 859), (745, 869), (747, 873), (879, 0)],
  [(926, 151), (978, 871), (986, 867), (992, 165), (993, 181), (867, 170), (97, 139), (121, 153), (129, 157), (142, 161), (160, 177), (163, 183), (848, 0)],
  [(889, 489), (898, 485), (926, 151), (941, 159), (992, 165), (993, 181), (387, 467), (411, 475), (417, 479), (437, 495), (438, 499), (439, 505), (1000, 172), (126, 155), (143, 161), (159, 171), (165, 179), (846, 0)],
  [(926, 151), (978, 871), (986, 867), (105, 171), (106, 173), (867, 0)],
  [(926, 151), (978, 871), (986, 867), (1002, 143), (1001, 168), (154, 171), (155, 173), (867, 0)],
  [(98, 139), (107, 143), (122, 153), (156, 169), (164, 173), (167, 177), (994, 0)],
  [(992, 165), (108, 143), (123, 153), (157, 169), (165, 173), (173, 183), (944, 0)],
  [(452, 565), (453, 569), (454, 573), (455, 579), (456, 581), (458, 589), (459, 593), (845, 0)],
  [(892, 731), (894, 465), (898, 485), (980, 483), (503, 701), (504, 703), (505, 705), (506, 707), (507, 709), (508, 711), (510, 717), (511, 723), (512, 725), (513, 727), (514, 729), (891, 0)],
  [(951, 281), (961, 225), (964, 299), (191, 187), (210, 191), (221, 197), (237, 201), (248, 205), (260, 211), (947, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(934, 219), (961, 225), (970, 209), (976, 189), (977, 185), (1008, 221), (182, 199), (183, 201), (184, 203), (185, 205), (186, 207), (188, 211), (189, 215), (192, 223), (194, 227), (195, 229), (855, 0)],
  [(934, 219), (951, 281), (961, 225), (964, 299), (970, 209), (976, 189), (977, 185), (1008, 221), (1009, 187), (946, 223), (853, 190), (201, 199), (203, 203), (205, 207), (208, 215), (213, 227), (214, 229), (855, 0)],
  [(509, 693), (519, 701), (525, 703), (536, 707), (545, 711), (556, 715), (557, 717), (558, 723), (559, 725), (560, 727), (561, 733), (840, 0)],
  [(202, 201), (204, 205), (207, 211), (1010, 0)],
  [(934, 219), (961, 225), (1008, 221), (189, 187), (208, 191), (219, 197), (229, 199), (235, 201), (246, 205), (258, 211), (852, 0)],
  [(934, 219), (961, 225), (970, 209), (976, 189), (977, 185), (1008, 221), (1013, 215), (228, 199), (234, 201), (243, 203), (245, 205), (253, 207), (261, 223), (263, 227), (264, 229), (856, 0)],
  [(934, 219), (961, 225), (1008, 221), (194, 187), (213, 191), (231, 199), (240, 201), (251, 205), (263, 211), (852, 0)],
  [(892, 731), (934, 219), (970, 209), (976, 189), (977, 185), (1008, 221), (1013, 215), (226, 199), (242, 203), (249, 223), (251, 227), (252, 229), (887, 0)],
  [(892, 731), (934, 219), (951, 281), (961, 225), (964, 299), (970, 209), (976, 189), (977, 185), (1008, 221), (1013, 215), (1014, 211), (1015, 227), (1016, 205), (946, 223), (853, 200), (225, 199), (232, 203), (241, 229), (887, 0)],
  [(980, 483), (503, 701), (504, 703), (505, 705), (506, 707), (507, 709), (508, 711), (510, 717), (511, 723), (512, 725), (513, 727), (514, 729), (516, 733), (1007, 490), (893, 475), (897, 479), (389, 467), (407, 471), (435, 487), (444, 495), (445, 499), (446, 503), (447, 505), (839, 0)],
  [(1018, 693), (1009, 187), (1012, 191), (1017, 0)],
  [(1018, 693), (1019, 712), (519, 701), (525, 703), (556, 715), (558, 723), (559, 725), (560, 727), (561, 733), (840, 0)],
  [(1018, 693), (520, 701), (528, 703), (539, 707), (548, 711), (563, 715), (569, 717), (574, 723), (575, 725), (576, 727), (577, 733), (840, 0)],
  [(892, 731), (934, 219), (951, 281), (964, 299), (970, 209), (976, 189), (977, 185), (1013, 215), (1018, 693), (1021, 719), (946, 223), (1020, 196), (215, 199), (216, 203), (217, 207), (224, 229), (883, 732), (523, 701), (534, 705), (567, 715), (583, 725), (585, 729), (863, 0)],
  [(916, 771), (917, 311), (929, 315), (290, 279), (307, 283), (334, 293), (346, 297), (360, 303), (908, 0)],
  [(892, 731), (900, 305), (929, 315), (933, 301), (935, 307), (938, 295), (939, 321), (940, 277), (951, 281), (964, 299), (1018, 693), (1023, 319), (1022, 726), (521, 701), (581, 725), (865, 0)],
  [(980, 483), (389, 467), (407, 471), (413, 475), (419, 479), (435, 487), (444, 495), (445, 499), (446, 503), (447, 505), (839, 0)],
  [(916, 771), (984, 773), (999, 753), (1018, 693), (1021, 719), (588, 737), (604, 741), (608, 751), (610, 755), (618, 775), (621, 781), (888, 0)],
  [(916, 771), (984, 773), (999, 753), (1018, 693), (1021, 719), (589, 737), (605, 741), (622, 751), (630, 755), (632, 759), (635, 767), (638, 775), (639, 777), (640, 781), (888, 0)],
  [(916, 771), (984, 773), (999, 753), (591, 739), (604, 743), (605, 757), (606, 763), (607, 777), (842, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(916, 771), (984, 773), (999, 753), (1018, 693), (1021, 719), (1028, 741), (590, 737), (623, 751), (631, 755), (641, 759), (648, 775), (651, 781), (888, 0)],
  [(916, 771), (984, 773), (999, 753), (1018, 693), (1021, 719), (1028, 741), (1029, 763), (842, 738), (587, 737), (592, 751), (594, 755), (596, 759), (600, 775), (603, 781), (888, 0)],
  [(531, 703), (542, 707), (554, 711), (573, 717), (580, 723), (1024, 0)],
  [(1031, 733), (1027, 757), (1030, 742), (612, 759), (1026, 0)],
  [(916, 771), (984, 773), (999, 753), (1031, 733), (1032, 766), (1027, 757), (597, 739), (615, 743), (842, 0)],
  [(526, 703), (537, 707), (546, 711), (562, 717), (564, 723), (1024, 0)],
  [(1034, 715), (1032, 766), (1033, 762), (645, 0)],
  [(984, 773), (999, 753), (1031, 733), (1034, 715), (1035, 776), (1027, 757), (601, 739), (619, 743), (649, 763), (656, 779), (868, 0)],
  [(1018, 693), (1021, 719), (1031, 733), (1034, 715), (1036, 716), (527, 703), (538, 707), (571, 727), (857, 0)],
  [(892, 731), (934, 219), (951, 281), (964, 299), (970, 209), (976, 189), (977, 185), (1013, 215), (1018, 693), (1021, 719), (1025, 491), (1031, 733), (1037, 722), (946, 223), (1011, 713), (529, 703), (540, 707), (570, 717), (578, 727), (1019, 196), (215, 199), (216, 203), (217, 207), (224, 229), (883, 0)],
  [(984, 773), (999, 753), (601, 739), (619, 743), (639, 757), (649, 763), (656, 779), (868, 0)],
  [(978, 871), (986, 867), (671, 831), (690, 835), (707, 839), (720, 849), (734, 855), (742, 863), (880, 0)],
  [(926, 151), (978, 871), (986, 867), (1004, 175), (1040, 859), (880, 838), (659, 829), (679, 833), (701, 847), (703, 851), (704, 853), (706, 857), (710, 869), (712, 873), (876, 170), (1002, 143), (154, 169), (159, 173), (1000, 0)],
  [(978, 871), (986, 867), (1018, 693), (1021, 719), (1038, 710), (1040, 859), (658, 829), (678, 833), (684, 839), (685, 847), (686, 849), (687, 851), (688, 853), (692, 863), (694, 869), (696, 873), (524, 703), (547, 717), (549, 723), (551, 727), (886, 0)],
  [(978, 871), (986, 867), (1042, 835), (668, 831), (703, 839), (716, 849), (727, 855), (728, 863), (880, 0)],
  [(978, 871), (986, 867), (1018, 693), (1021, 719), (1038, 710), (1040, 859), (1043, 851), (661, 829), (681, 833), (705, 839), (714, 847), (718, 849), (729, 853), (736, 863), (738, 869), (740, 873), (524, 703), (547, 717), (549, 723), (551, 727), (886, 0)],
  [(978, 871), (986, 867), (1018, 693), (1021, 719), (1038, 710), (1040, 859), (1042, 835), (1043, 851), (1044, 855), (524, 703), (547, 717), (549, 723), (551, 727), (1041, 830), (657, 829), (663, 833), (665, 839), (666, 847), (669, 853), (675, 869), (677, 873), (886, 0)],
  [(992, 165), (993, 181), (97, 139), (105, 143), (121, 153), (129, 157), (142, 161), (154, 169), (159, 173), (160, 177), (163, 183), (848, 0)],
  [(916, 771), (980, 483), (984, 773), (999, 753), (1039, 777), (842, 738), (592, 751), (594, 755), (600, 775), (602, 779), (603, 781), (920, 0)],
  [(941, 159), (984, 773), (992, 165), (999, 753), (1004, 175), (1005, 179), (1034, 715), (1038, 710), (1039, 777), (1046, 171), (502, 691), (518, 701), (532, 705), (543, 709), (550, 725), (552, 729), (555, 735), (931, 560), (460, 565), (463, 575), (465, 581), (470, 595), (869, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(916, 771), (984, 773), (999, 753), (1039, 777), (459, 559), (469, 561), (490, 579), (494, 581), (497, 583), (499, 585), (878, 0)],
  [(916, 771), (984, 773), (999, 753), (1039, 777), (1046, 171), (878, 558), (1006, 0)],
  [(461, 569), (462, 573), (464, 579), (466, 583), (467, 585), (468, 589), (469, 593), (1048, 0)],
  [(926, 151), (941, 159), (992, 165), (1004, 175), (1005, 179), (1046, 171), (101, 141), (126, 155), (155, 169), (1049, 593), (1051, 561), (1050, 580), (471, 563), (473, 565), (477, 569), (481, 573), (493, 589), (859, 0)],
  [(916, 771), (937, 119), (984, 773), (999, 753), (1028, 741), (1039, 777), (101, 141), (126, 155), (155, 169), (1049, 593), (1052, 582), (1051, 561), (474, 565), (478, 569), (482, 573), (491, 581), (496, 589), (950, 121), (971, 95), (975, 116), (24, 101), (62, 113), (73, 125), (850, 0)],
  [(970, 209), (101, 141), (126, 155), (155, 169), (1053, 584), (1051, 561), (457, 559), (475, 565), (479, 569), (483, 573), (485, 575), (492, 581), (495, 583), (498, 589), (500, 595), (969, 190), (962, 0)],
  [(101, 141), (126, 155), (155, 169), (1047, 742), (588, 737), (608, 751), (610, 755), (612, 759), (613, 761), (618, 775), (620, 779), (621, 781), (1049, 593), (1051, 561), (1054, 578), (472, 565), (476, 569), (480, 573), (484, 575), (486, 581), (487, 583), (488, 585), (489, 589), (874, 0)],
  [(926, 151), (978, 871), (986, 867), (1004, 175), (1040, 859), (1042, 835), (1043, 851), (1044, 855), (1046, 171), (1045, 862), (662, 829), (673, 831), (682, 833), (700, 837), (715, 847), (730, 853), (741, 857), (745, 869), (747, 873), (867, 172), (1002, 143), (1003, 487), (1055, 756), (595, 739), (611, 743), (991, 0)],
  [(980, 483), (984, 773), (999, 753), (1004, 175), (1039, 777), (1040, 859), (1042, 835), (1043, 851), (1044, 855), (1045, 862), (1056, 762), (662, 829), (673, 831), (682, 833), (715, 847), (730, 853), (741, 857), (745, 869), (747, 873), (614, 743), (623, 751), (631, 755), (634, 757), (648, 775), (650, 779), (651, 781), (1003, 487), (920, 0)],
  [(925, 1011), (1018, 693), (1021, 719), (1031, 733), (1038, 710), (750, 967), (758, 971), (759, 977), (760, 981), (761, 989), (762, 991), (763, 997), (764, 1001), (765, 1005), (766, 1007), (524, 703), (535, 707), (547, 717), (549, 723), (551, 727), (884, 0)],
  [(1058, 969), (751, 973), (752, 977), (753, 981), (754, 991), (755, 993), (756, 1001), (757, 1005), (843, 0)],
  [(1058, 969), (1059, 967), (804, 981), (812, 989), (819, 993), (826, 1005), (985, 0)],
  [(925, 1011), (986, 867), (1057, 848), (1058, 969), (1059, 967), (1060, 995), (702, 839), (722, 863), (981, 1001), (983, 1005), (885, 976), (793, 997), (796, 1007), (990, 0)],
  [(1018, 693), (1021, 719), (1031, 733), (1038, 710), (1061, 972), (524, 703), (535, 707), (547, 717), (549, 723), (551, 727), (768, 971), (774, 977), (777, 991), (779, 997), (780, 1001), (781, 1005), (922, 0)],
  [(986, 867), (1057, 848), (1058, 969), (1059, 967), (1062, 980), (702, 839), (722, 863), (775, 973), (808, 1007), (982, 0)],
  [(1058, 969), (1063, 988), (776, 973), (789, 977), (801, 981), (810, 991), (813, 1001), (814, 1005), (843, 0)],
  [(925, 1011), (1018, 693), (1021, 719), (1031, 733), (1038, 710), (1059, 967), (1064, 992), (524, 703), (535, 707), (547, 717), (549, 723), (551, 727), (771, 971), (791, 977), (803, 981), (811, 989), (815, 991), (820, 997), (821, 1001), (822, 1005), (823, 1007), (884, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 969 then (if i < 929 then (if i < 909 then hintsAtPart0[i-889]?.getD [] else hintsAtPart1[i-909]?.getD []) else (if i < 949 then hintsAtPart2[i-929]?.getD [] else hintsAtPart3[i-949]?.getD [])) else (if i < 1009 then (if i < 989 then hintsAtPart4[i-969]?.getD [] else hintsAtPart5[i-989]?.getD []) else (if i < 1029 then hintsAtPart6[i-1009]?.getD [] else (if i < 1049 then hintsAtPart7[i-1029]?.getD [] else hintsAtPart8[i-1049]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (889+i)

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
theorem allSeedsChunk528 : (List.range' 528 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk544 : (List.range' 544 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk560 : (List.range' 560 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk576 : (List.range' 576 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk592 : (List.range' 592 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk608 : (List.range' 608 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk624 : (List.range' 624 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk640 : (List.range' 640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk656 : (List.range' 656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk672 : (List.range' 672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk688 : (List.range' 688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk704 : (List.range' 704 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk720 : (List.range' 720 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk736 : (List.range' 736 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk752 : (List.range' 752 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk768 : (List.range' 768 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk784 : (List.range' 784 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk800 : (List.range' 800 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk816 : (List.range' 816 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk832 : (List.range' 832 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk848 : (List.range' 848 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk864 : (List.range' 864 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk880 : (List.range' 880 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 889) : testSeed i = true := by
  have partition : List.range 889 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 16) ++ (List.range' 784 16) ++ (List.range' 800 16) ++ (List.range' 816 16) ++ (List.range' 832 16) ++ (List.range' 848 16) ++ (List.range' 864 16) ++ (List.range' 880 9) := by decide +kernel
  have all : (List.range 889).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768, allSeedsChunk784, allSeedsChunk800, allSeedsChunk816, allSeedsChunk832, allSeedsChunk848, allSeedsChunk864, allSeedsChunk880]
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
theorem allRupChunk132 : (List.range' 132 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk144 : (List.range' 144 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk156 : (List.range' 156 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk168 : (List.range' 168 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 177) : testRup i = true := by
  have partition : List.range 177 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 9) := by decide +kernel
  have all : (List.range 177).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 889 1065 allSeeds
  · intro j lo hi
    have check := allRup (j-889) (by omega)
    have e : 889+(j-889) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30675_aux

theorem PEqualNP.Outside.L_lib_30675 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 16], [6, 17], [7, 18], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10, 21], [9, 10], [0, 10]]
    ∀ M : List (List ℕ), M.length = 23 →
      (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30675_aux.verified M hM
