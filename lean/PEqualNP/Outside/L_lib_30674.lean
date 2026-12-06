import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30674_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [6, 17], [7, 18], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7], [7, 8], [8, 9], [9, 10, 21], [9, 10], [0, 10]]
def n : ℕ := 23
def s : ℕ := 11
def t : ℕ := 22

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
  [95, 103],
  [95, 105],
  [95, 107],
  [95, 109],
  [95, 111],
  [95, 113],
  [95, 117],
  [95, 119],
  [95, 121],
  [95, 123],
  [95, 125],
  [95, 127],
  [95, 129],
  [95, 131],
  [95, 133],
  [95, 135],
  [95, 137],
  [103, 111],
  [103, 115]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [103, 121],
  [103, 133],
  [103, 135],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 119],
  [105, 121],
  [105, 123],
  [105, 125],
  [105, 135],
  [107, 115],
  [107, 121],
  [107, 133],
  [109, 111],
  [109, 115],
  [109, 119],
  [109, 121],
  [109, 123],
  [109, 125]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [109, 135],
  [111, 113],
  [111, 115],
  [111, 123],
  [111, 127],
  [111, 129],
  [111, 133],
  [113, 115],
  [113, 119],
  [113, 121],
  [113, 123],
  [113, 125],
  [113, 135],
  [115, 119],
  [115, 121],
  [115, 123],
  [115, 125],
  [115, 127],
  [115, 129],
  [115, 131]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [115, 133],
  [115, 135],
  [115, 137],
  [119, 121],
  [119, 129],
  [119, 133],
  [121, 123],
  [121, 125],
  [121, 127],
  [121, 129],
  [121, 131],
  [121, 133],
  [121, 135],
  [123, 125],
  [123, 129],
  [123, 133],
  [123, 135],
  [125, 129],
  [125, 133],
  [127, 133]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [127, 135],
  [129, 135],
  [131, 133],
  [133, 135],
  [185, 187],
  [185, 191],
  [185, 217],
  [187, 189],
  [187, 191],
  [187, 199],
  [187, 201],
  [187, 203],
  [187, 205],
  [187, 207],
  [187, 209],
  [187, 213],
  [187, 215],
  [187, 217],
  [187, 219],
  [187, 221]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [187, 223],
  [187, 225],
  [187, 227],
  [187, 229],
  [189, 191],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 207],
  [191, 209],
  [191, 213],
  [191, 215],
  [191, 217],
  [191, 219],
  [191, 221],
  [191, 223],
  [191, 225],
  [191, 227],
  [191, 229]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [199, 201],
  [199, 205],
  [199, 207],
  [199, 213],
  [199, 217],
  [199, 221],
  [199, 225],
  [201, 203],
  [201, 205],
  [201, 207],
  [201, 211],
  [201, 213],
  [201, 215],
  [201, 217],
  [201, 219],
  [201, 221],
  [201, 223],
  [201, 227],
  [203, 205],
  [203, 207]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [203, 213],
  [203, 217],
  [203, 221],
  [203, 225],
  [205, 207],
  [205, 211],
  [205, 213],
  [205, 215],
  [205, 217],
  [205, 219],
  [205, 221],
  [205, 223],
  [205, 227],
  [207, 211],
  [207, 215],
  [207, 217],
  [207, 219],
  [207, 221],
  [207, 223],
  [207, 225]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [207, 227],
  [207, 229],
  [209, 217],
  [211, 213],
  [211, 217],
  [211, 221],
  [213, 215],
  [213, 219],
  [213, 221],
  [213, 223],
  [213, 225],
  [213, 227],
  [213, 229],
  [215, 217],
  [215, 221],
  [215, 225],
  [217, 219],
  [217, 221],
  [217, 223],
  [217, 225]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [217, 227],
  [217, 229],
  [219, 221],
  [219, 225],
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
  [277, 299],
  [277, 303],
  [277, 305],
  [277, 307],
  [277, 311],
  [279, 281]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [279, 285],
  [279, 293],
  [279, 295],
  [279, 301],
  [279, 305],
  [279, 309],
  [279, 315],
  [279, 317],
  [279, 319],
  [279, 321],
  [281, 283],
  [281, 287],
  [281, 293],
  [281, 297],
  [281, 311],
  [283, 285],
  [283, 295],
  [283, 301],
  [283, 305],
  [283, 309]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [283, 315],
  [283, 317],
  [283, 319],
  [283, 321],
  [285, 287],
  [285, 293],
  [285, 297],
  [285, 305],
  [285, 311],
  [287, 293],
  [287, 295],
  [287, 301],
  [287, 305],
  [287, 309],
  [287, 315],
  [287, 317],
  [287, 319],
  [287, 321],
  [293, 295],
  [293, 301]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [293, 303],
  [293, 305],
  [293, 311],
  [293, 315],
  [293, 317],
  [293, 319],
  [293, 321],
  [295, 297],
  [295, 299],
  [295, 305],
  [295, 311],
  [297, 301],
  [297, 305],
  [297, 309],
  [297, 315],
  [297, 317],
  [297, 319],
  [297, 321],
  [299, 303],
  [299, 307]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [299, 309],
  [299, 315],
  [299, 317],
  [299, 319],
  [299, 321],
  [301, 311],
  [303, 305],
  [303, 309],
  [303, 315],
  [303, 317],
  [305, 307],
  [305, 311],
  [305, 315],
  [305, 317],
  [305, 319],
  [305, 321],
  [307, 309],
  [307, 315],
  [309, 311],
  [309, 317]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 321],
  [317, 319],
  [559, 575],
  [561, 575],
  [561, 581],
  [563, 575],
  [565, 575],
  [565, 581],
  [567, 575],
  [569, 575],
  [569, 581],
  [571, 575],
  [573, 575],
  [573, 579],
  [573, 581],
  [575, 579],
  [575, 581]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [575, 583],
  [575, 585],
  [575, 587],
  [575, 589],
  [575, 591],
  [575, 593],
  [575, 595],
  [575, 597],
  [579, 581],
  [581, 583],
  [581, 589],
  [581, 593],
  [829, 831],
  [829, 835],
  [829, 839],
  [829, 849],
  [829, 851],
  [829, 855],
  [829, 859],
  [829, 863]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [829, 869],
  [831, 833],
  [831, 837],
  [831, 847],
  [831, 853],
  [831, 855],
  [831, 859],
  [831, 867],
  [831, 869],
  [831, 871],
  [831, 873],
  [833, 835],
  [833, 839],
  [833, 849],
  [833, 863],
  [835, 837],
  [835, 847],
  [835, 853],
  [835, 855],
  [835, 859]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [835, 867],
  [835, 869],
  [835, 871],
  [835, 873],
  [837, 839],
  [837, 849],
  [837, 851],
  [837, 859],
  [837, 863],
  [839, 847],
  [839, 853],
  [839, 855],
  [839, 859],
  [839, 867],
  [839, 869],
  [839, 871],
  [839, 873],
  [847, 849],
  [847, 851],
  [847, 855]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [847, 859],
  [847, 863],
  [847, 869],
  [849, 853],
  [849, 855],
  [849, 859],
  [849, 867],
  [849, 869],
  [849, 871],
  [849, 873],
  [851, 853],
  [851, 857],
  [851, 861],
  [851, 867],
  [851, 869],
  [851, 871],
  [851, 873],
  [853, 855],
  [853, 857],
  [853, 859]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [853, 863],
  [855, 857],
  [855, 861],
  [855, 863],
  [855, 867],
  [855, 869],
  [855, 871],
  [855, 873],
  [857, 859],
  [859, 861],
  [859, 863],
  [859, 867],
  [859, 869],
  [859, 871],
  [859, 873],
  [863, 867],
  [863, 869],
  [863, 871],
  [863, 873],
  [867, 869]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [869, 871],
  [869, 873],
  [967, 969],
  [967, 973],
  [967, 977],
  [967, 981],
  [967, 989],
  [967, 993],
  [967, 995],
  [967, 1001],
  [967, 1005],
  [969, 971],
  [969, 975],
  [969, 991],
  [969, 997],
  [969, 1007],
  [969, 1011],
  [971, 973],
  [971, 977],
  [971, 981]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [971, 989],
  [971, 993],
  [971, 995],
  [971, 997],
  [971, 1001],
  [971, 1005],
  [973, 975],
  [973, 991],
  [973, 997],
  [973, 1007],
  [973, 1011],
  [975, 977],
  [975, 981],
  [975, 989],
  [975, 993],
  [975, 995],
  [975, 997],
  [975, 1001],
  [975, 1005],
  [977, 991]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [977, 997],
  [977, 1007],
  [977, 1011],
  [981, 991],
  [981, 997],
  [981, 1007],
  [981, 1011],
  [989, 991],
  [989, 997],
  [989, 1007],
  [989, 1011],
  [991, 993],
  [991, 995],
  [991, 997],
  [991, 1001],
  [991, 1005],
  [993, 997],
  [993, 1007],
  [993, 1011],
  [995, 997]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [995, 1007],
  [995, 1011],
  [997, 999],
  [997, 1001],
  [997, 1005],
  [997, 1007],
  [997, 1011],
  [1001, 1007],
  [1001, 1011],
  [1005, 1007],
  [1005, 1011],
  [94, 102, 104, 106, 108, 110, 112, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136],
  [186, 190, 198, 200, 202, 204, 210, 214, 216, 218, 220, 222, 224, 226, 228],
  [968, 972, 976, 980, 988, 992, 994, 996, 1000, 1004],
  [830, 834, 838, 846, 848, 850, 854, 856, 858, 862, 866, 868, 870],
  [278, 282, 286, 292, 296, 298, 302, 304, 306, 310, 316],
  [830, 834, 838, 848, 850, 854, 858, 862, 868],
  [830, 834, 838, 848, 850, 854, 858, 862, 866, 870],
  [278, 282, 286, 292, 296, 298, 302, 304, 308, 310, 318],
  [186, 190, 200, 204, 206, 212, 216, 220, 224]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [184, 186, 190, 198, 200, 202, 204, 208, 210, 214, 218, 220, 222, 224, 226, 228],
  [278, 282, 286, 292, 296, 298, 304, 308, 310, 316],
  [186, 190, 200, 204, 206, 212, 214, 216, 218, 220, 226],
  [94, 102, 104, 108, 112, 114, 120, 122, 124, 126, 128, 132],
  [94, 102, 104, 106, 108, 112, 114, 118, 122, 124, 126, 128, 130, 134],
  [560, 564, 568, 572, 574, 578, 582, 588, 592],
  [92, 102, 104, 106, 108, 110, 116, 118, 122, 124, 126, 128, 130, 132, 134, 136, 572, 574, 580],
  [278, 282, 286, 292, 294, 296, 302, 306, 310, 314, 316, 318, 320],
  [968, 972, 976, 980, 988, 992, 994, 998, 1000, 1004, 1006],
  [558, 560, 562, 564, 566, 568, 570, 572, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596],
  [186, 190, 204, 206, 210, 214, 218, 276, 280, 284, 292, 294, 300, 304, 308, 314, 316, 318, 320],
  [92, 102, 104, 106, 108, 110, 112, 116, 122, 124, 126, 128, 130, 132, 134, 136, 574, 578, 580],
  [94, 114, 118, 122, 184, 188, 198, 200, 202, 204, 208, 212, 216, 218, 220, 222, 224, 226, 228],
  [186, 190, 204, 206, 212, 216, 218, 220, 828, 832, 836, 846, 852, 854, 858, 866, 868, 870, 872],
  [94, 104, 108, 112, 114, 120, 124, 128, 132],
  [186, 190, 200, 204, 206, 212, 214, 216, 224, 276, 280, 284, 294, 300, 302, 310, 314, 318, 320],
  [94, 104, 108, 112, 114, 120, 122, 128, 132],
  [94, 112, 114, 118, 122, 184, 188, 198, 200, 202, 208, 212, 216, 218, 220, 222, 224, 226, 228],
  [828, 830, 834, 838, 846, 848, 852, 856, 860, 862, 866, 868, 870, 872],
  [186, 190, 198, 200, 206, 210, 212, 216, 218, 220, 222, 226, 966, 970, 974, 990, 996, 1006, 1010]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [125],
  [112, 114, 122, 108, 104, 94, 128, 132],
  [580, 572, 104, 106, 108, 110, 116, 92, 122, 126, 128, 130, 132, 134, 136, 102, 118],
  [572, 106, 104, 108, 110, 116, 92, 122, 126, 128, 130, 132, 134, 136, 102, 118],
  [121],
  [111],
  [135],
  [123],
  [112, 94, 104, 114, 108, 128],
  [831, 866, 204, 216, 186, 218, 220, 190, 206, 832, 828, 212, 868],
  [852, 870, 846, 866, 868, 828, 872, 212, 204, 216, 186, 218, 220, 190, 206, 832, 836, 854],
  [870, 854, 846, 866, 868, 828, 872, 212, 204, 216, 186, 218, 220, 190, 206, 832, 836],
  [855],
  [837, 838, 848, 830, 834, 862, 868],
  [851, 838, 830, 846, 848, 834, 828, 862, 866, 868, 870, 872],
  [838, 862, 830, 846, 848, 834, 828, 866, 868, 870, 872],
  [207],
  [94, 102, 108, 132, 118, 106, 126, 128, 130, 104, 200, 188, 216, 184, 202, 204, 208, 212, 198, 218, 220, 222, 224, 226, 228],
  [215],
  [203]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [223],
  [199],
  [103, 118, 188, 200, 216, 184, 204, 208, 212, 218, 220, 224, 226, 228],
  [94, 118, 132, 108, 128, 104, 200, 188, 216, 184, 204, 208, 212, 218, 220, 224, 226, 228],
  [105, 184, 188, 200, 208, 212, 216, 218, 220, 224, 226, 228],
  [118, 94, 200, 188, 216, 184, 204, 208, 212, 218, 220, 224, 226, 228],
  [94, 188, 200, 216, 184, 204, 208, 212, 218, 220, 224, 226, 228],
  [216, 212, 204, 200, 220, 224, 186],
  [217],
  [95],
  [1005, 996, 212, 200, 218, 220, 226, 210, 190, 186],
  [973, 990, 212, 200, 218, 220, 226, 210, 190, 186, 996, 1010],
  [1001, 186, 212, 200, 218, 220, 226, 210, 190],
  [981, 1006, 212, 200, 218, 220, 226, 190, 1010, 990, 996, 186],
  [971],
  [975, 976, 1004, 980, 972, 994, 1000, 1006],
  [976, 994, 972, 980, 1006, 212, 200, 218, 220, 226, 186, 190, 1010, 996, 990],
  [977, 990, 200, 218, 220, 226, 186, 190, 1010, 996, 1006, 212],
  [990, 1010, 200, 218, 220, 226, 186, 190, 212, 996, 1006, 972, 980],
  [991]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [1011],
  [191],
  [187],
  [213],
  [972, 980, 976, 1006, 220, 200, 218, 226],
  [973, 226, 220, 218, 200],
  [1006, 996, 218, 220, 226, 200],
  [996, 226, 220, 218, 200],
  [226, 218, 200, 220],
  [227],
  [200, 220],
  [833, 828, 846, 866, 868, 870, 872],
  [828, 846, 220, 866, 872, 868, 870],
  [829],
  [867, 834, 830, 848, 838, 862, 868],
  [871],
  [847],
  [873],
  [305, 310, 224, 200, 284, 294, 276, 204, 314],
  [317]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [286, 302, 292, 294, 296, 278, 310, 314, 282, 308, 304],
  [211],
  [221, 318, 284, 292, 294, 276, 304, 308, 314, 300, 280, 320],
  [287],
  [296, 282, 292, 310, 304, 278, 308, 294, 314],
  [301, 296, 294, 292, 314, 308, 304],
  [277],
  [279],
  [283, 300, 308, 304, 294, 292, 314],
  [296, 314, 308, 304, 294, 292],
  [314, 294, 292, 304, 308],
  [315],
  [308, 292, 304],
  [292, 304],
  [868, 220],
  [869],
  [293],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 500 then (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD [])) else (if i < 540 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 1, 21),
  (1, 2, 1, 22),
  (1, 2, 5, 9),
  (1, 2, 5, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 5, 14),
  (1, 2, 5, 20),
  (1, 2, 5, 21),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 16),
  (1, 2, 6, 21),
  (1, 2, 7, 11),
  (1, 2, 7, 14),
  (1, 2, 7, 20),
  (1, 2, 8, 9),
  (1, 2, 8, 11),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 8, 16)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 8, 21),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
  (1, 2, 9, 15),
  (1, 2, 9, 17),
  (1, 2, 9, 18),
  (1, 2, 9, 20),
  (1, 2, 10, 11),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 21),
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 11, 15),
  (1, 2, 11, 16),
  (1, 2, 11, 17),
  (1, 2, 11, 18),
  (1, 2, 11, 19)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 11, 20),
  (1, 2, 11, 21),
  (1, 2, 11, 22),
  (1, 2, 13, 14),
  (1, 2, 13, 18),
  (1, 2, 13, 20),
  (1, 2, 14, 15),
  (1, 2, 14, 16),
  (1, 2, 14, 17),
  (1, 2, 14, 18),
  (1, 2, 14, 19),
  (1, 2, 14, 20),
  (1, 2, 14, 21),
  (1, 2, 15, 16),
  (1, 2, 15, 18),
  (1, 2, 15, 20),
  (1, 2, 15, 21),
  (1, 2, 16, 18),
  (1, 2, 16, 20),
  (1, 2, 17, 20)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 17, 21),
  (1, 2, 18, 21),
  (1, 2, 19, 20),
  (1, 2, 20, 21),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 16),
  (1, 4, 1, 2),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 14),
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 1, 17),
  (1, 4, 1, 18)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 1, 19),
  (1, 4, 1, 20),
  (1, 4, 1, 21),
  (1, 4, 1, 22),
  (1, 4, 2, 3),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 3, 17),
  (1, 4, 3, 18),
  (1, 4, 3, 19),
  (1, 4, 3, 20),
  (1, 4, 3, 21),
  (1, 4, 3, 22)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 14),
  (1, 4, 7, 16),
  (1, 4, 7, 18),
  (1, 4, 7, 20),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 8, 15),
  (1, 4, 8, 16),
  (1, 4, 8, 17),
  (1, 4, 8, 18),
  (1, 4, 8, 19),
  (1, 4, 8, 21),
  (1, 4, 9, 10),
  (1, 4, 9, 11)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 9, 14),
  (1, 4, 9, 16),
  (1, 4, 9, 18),
  (1, 4, 9, 20),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 10, 15),
  (1, 4, 10, 16),
  (1, 4, 10, 17),
  (1, 4, 10, 18),
  (1, 4, 10, 19),
  (1, 4, 10, 21),
  (1, 4, 11, 13),
  (1, 4, 11, 15),
  (1, 4, 11, 16),
  (1, 4, 11, 17),
  (1, 4, 11, 18),
  (1, 4, 11, 19),
  (1, 4, 11, 20)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 11, 21),
  (1, 4, 11, 22),
  (1, 4, 12, 16),
  (1, 4, 13, 14),
  (1, 4, 13, 16),
  (1, 4, 13, 18),
  (1, 4, 14, 15),
  (1, 4, 14, 17),
  (1, 4, 14, 18),
  (1, 4, 14, 19),
  (1, 4, 14, 20),
  (1, 4, 14, 21),
  (1, 4, 14, 22),
  (1, 4, 15, 16),
  (1, 4, 15, 18),
  (1, 4, 15, 20),
  (1, 4, 16, 17),
  (1, 4, 16, 18),
  (1, 4, 16, 19),
  (1, 4, 16, 20)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 16, 21),
  (1, 4, 16, 22),
  (1, 4, 17, 18),
  (1, 4, 17, 20),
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
  (1, 6, 0, 11),
  (1, 6, 0, 13),
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 0, 17),
  (1, 6, 1, 2)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 1, 4),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 12),
  (1, 6, 1, 14),
  (1, 6, 1, 16),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 1, 21),
  (1, 6, 1, 22),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 10),
  (1, 6, 2, 17),
  (1, 6, 3, 4),
  (1, 6, 3, 9),
  (1, 6, 3, 12),
  (1, 6, 3, 14),
  (1, 6, 3, 16)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 3, 22),
  (1, 6, 4, 5),
  (1, 6, 4, 8),
  (1, 6, 4, 10),
  (1, 6, 4, 14),
  (1, 6, 4, 17),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 12),
  (1, 6, 5, 14),
  (1, 6, 5, 16),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 8, 9),
  (1, 6, 8, 12)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 17),
  (1, 6, 8, 19),
  (1, 6, 8, 20),
  (1, 6, 8, 21),
  (1, 6, 8, 22),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 14),
  (1, 6, 9, 17),
  (1, 6, 10, 12),
  (1, 6, 10, 14),
  (1, 6, 10, 16),
  (1, 6, 10, 19),
  (1, 6, 10, 20),
  (1, 6, 10, 21),
  (1, 6, 10, 22),
  (1, 6, 11, 13),
  (1, 6, 11, 15)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 11, 16),
  (1, 6, 11, 19),
  (1, 6, 11, 20),
  (1, 6, 11, 21),
  (1, 6, 11, 22),
  (1, 6, 12, 17),
  (1, 6, 13, 14),
  (1, 6, 13, 16),
  (1, 6, 13, 19),
  (1, 6, 13, 20),
  (1, 6, 14, 15),
  (1, 6, 14, 17),
  (1, 6, 14, 19),
  (1, 6, 14, 20),
  (1, 6, 14, 21),
  (1, 6, 14, 22),
  (1, 6, 15, 16),
  (1, 6, 15, 19),
  (1, 6, 16, 17),
  (1, 6, 16, 20)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 17, 19),
  (1, 6, 17, 20),
  (1, 6, 17, 21),
  (1, 6, 17, 22),
  (1, 6, 20, 21),
  (1, 12, 3, 11),
  (1, 12, 4, 11),
  (1, 12, 4, 14),
  (1, 12, 5, 11),
  (1, 12, 6, 11),
  (1, 12, 6, 14),
  (1, 12, 7, 11),
  (1, 12, 8, 11),
  (1, 12, 8, 14),
  (1, 12, 9, 11),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 13),
  (1, 12, 11, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 11, 17),
  (1, 12, 11, 18),
  (1, 12, 11, 19),
  (1, 12, 11, 20),
  (1, 12, 11, 21),
  (1, 12, 11, 22),
  (1, 12, 13, 14),
  (1, 12, 14, 15),
  (1, 12, 14, 18),
  (1, 12, 14, 20),
  (1, 18, 0, 1),
  (1, 18, 0, 3),
  (1, 18, 0, 5),
  (1, 18, 0, 10),
  (1, 18, 0, 11),
  (1, 18, 0, 13),
  (1, 18, 0, 15),
  (1, 18, 0, 17)
]

def keysAtPart16 : Array (Key) := #[
  (1, 18, 0, 20),
  (1, 18, 1, 2),
  (1, 18, 1, 4),
  (1, 18, 1, 9),
  (1, 18, 1, 12),
  (1, 18, 1, 13),
  (1, 18, 1, 15),
  (1, 18, 1, 19),
  (1, 18, 1, 20),
  (1, 18, 1, 21),
  (1, 18, 1, 22),
  (1, 18, 2, 3),
  (1, 18, 2, 5),
  (1, 18, 2, 10),
  (1, 18, 2, 17),
  (1, 18, 3, 4),
  (1, 18, 3, 9),
  (1, 18, 3, 12),
  (1, 18, 3, 13),
  (1, 18, 3, 15)
]

def keysAtPart17 : Array (Key) := #[
  (1, 18, 3, 19),
  (1, 18, 3, 20),
  (1, 18, 3, 21),
  (1, 18, 3, 22),
  (1, 18, 4, 5),
  (1, 18, 4, 10),
  (1, 18, 4, 11),
  (1, 18, 4, 15),
  (1, 18, 4, 17),
  (1, 18, 5, 9),
  (1, 18, 5, 12),
  (1, 18, 5, 13),
  (1, 18, 5, 15),
  (1, 18, 5, 19),
  (1, 18, 5, 20),
  (1, 18, 5, 21),
  (1, 18, 5, 22),
  (1, 18, 9, 10),
  (1, 18, 9, 11),
  (1, 18, 9, 13)
]

def keysAtPart18 : Array (Key) := #[
  (1, 18, 9, 15),
  (1, 18, 9, 17),
  (1, 18, 9, 20),
  (1, 18, 10, 12),
  (1, 18, 10, 13),
  (1, 18, 10, 15),
  (1, 18, 10, 19),
  (1, 18, 10, 20),
  (1, 18, 10, 21),
  (1, 18, 10, 22),
  (1, 18, 11, 12),
  (1, 18, 11, 14),
  (1, 18, 11, 16),
  (1, 18, 11, 19),
  (1, 18, 11, 20),
  (1, 18, 11, 21),
  (1, 18, 11, 22),
  (1, 18, 12, 13),
  (1, 18, 12, 14),
  (1, 18, 12, 15)
]

def keysAtPart19 : Array (Key) := #[
  (1, 18, 12, 17),
  (1, 18, 13, 14),
  (1, 18, 13, 16),
  (1, 18, 13, 17),
  (1, 18, 13, 19),
  (1, 18, 13, 20),
  (1, 18, 13, 21),
  (1, 18, 13, 22),
  (1, 18, 14, 15),
  (1, 18, 15, 16),
  (1, 18, 15, 17),
  (1, 18, 15, 19),
  (1, 18, 15, 20),
  (1, 18, 15, 21),
  (1, 18, 15, 22),
  (1, 18, 17, 19),
  (1, 18, 17, 20),
  (1, 18, 17, 21),
  (1, 18, 17, 22),
  (1, 18, 19, 20)
]

def keysAtPart20 : Array (Key) := #[
  (1, 18, 20, 21),
  (1, 18, 20, 22),
  (1, 21, 0, 1),
  (1, 21, 0, 3),
  (1, 21, 0, 5),
  (1, 21, 0, 7),
  (1, 21, 0, 11),
  (1, 21, 0, 13),
  (1, 21, 0, 14),
  (1, 21, 0, 17),
  (1, 21, 0, 19),
  (1, 21, 1, 2),
  (1, 21, 1, 4),
  (1, 21, 1, 12),
  (1, 21, 1, 15),
  (1, 21, 1, 20),
  (1, 21, 1, 22),
  (1, 21, 2, 3),
  (1, 21, 2, 5),
  (1, 21, 2, 7)
]

def keysAtPart21 : Array (Key) := #[
  (1, 21, 2, 11),
  (1, 21, 2, 13),
  (1, 21, 2, 14),
  (1, 21, 2, 15),
  (1, 21, 2, 17),
  (1, 21, 2, 19),
  (1, 21, 3, 4),
  (1, 21, 3, 12),
  (1, 21, 3, 15),
  (1, 21, 3, 20),
  (1, 21, 3, 22),
  (1, 21, 4, 5),
  (1, 21, 4, 7),
  (1, 21, 4, 11),
  (1, 21, 4, 13),
  (1, 21, 4, 14),
  (1, 21, 4, 15),
  (1, 21, 4, 17),
  (1, 21, 4, 19),
  (1, 21, 5, 12)
]

def keysAtPart22 : Array (Key) := #[
  (1, 21, 5, 15),
  (1, 21, 5, 20),
  (1, 21, 5, 22),
  (1, 21, 7, 12),
  (1, 21, 7, 15),
  (1, 21, 7, 20),
  (1, 21, 7, 22),
  (1, 21, 11, 12),
  (1, 21, 11, 15),
  (1, 21, 11, 20),
  (1, 21, 11, 22),
  (1, 21, 12, 13),
  (1, 21, 12, 14),
  (1, 21, 12, 15),
  (1, 21, 12, 17),
  (1, 21, 12, 19),
  (1, 21, 13, 15),
  (1, 21, 13, 20),
  (1, 21, 13, 22),
  (1, 21, 14, 15)
]

def keysAtPart23 : Array (Key) := #[
  (1, 21, 14, 20),
  (1, 21, 14, 22),
  (1, 21, 15, 16),
  (1, 21, 15, 17),
  (1, 21, 15, 19),
  (1, 21, 15, 20),
  (1, 21, 15, 22),
  (1, 21, 17, 20),
  (1, 21, 17, 22),
  (1, 21, 19, 20),
  (1, 21, 19, 22),
  (2, 6149, 0, 0),
  (2, 22549, 0, 0),
  (2, 716458, 0, 0),
  (2, 3862442, 0, 0),
  (2, 1502634, 0, 0),
  (2, 1224106, 0, 0),
  (2, 2796970, 0, 0),
  (2, 2583978, 0, 0),
  (2, 1396074, 0, 0)
]

def keysAtPart24 : Array (Key) := #[
  (2, 83988, 0, 0),
  (2, 1527210, 0, 0),
  (2, 2608490, 0, 0),
  (2, 1559930, 0, 0),
  (2, 3124730, 0, 0),
  (2, 1355094, 0, 0),
  (2, 19462, 0, 0),
  (2, 88149, 0, 0),
  (2, 1797802, 0, 0),
  (2, 6145, 0, 0),
  (2, 175210, 0, 0),
  (2, 26630, 0, 0),
  (2, 43034, 0, 0),
  (2, 478314, 0, 0),
  (2, 1396058, 0, 0),
  (2, 1166698, 0, 0),
  (2, 1363290, 0, 0),
  (2, 44058, 0, 0),
  (2, 305236, 0, 0),
  (2, 3107306, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))))) else (if i < 360 then (if i < 300 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))) else (if i < 420 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))) else (if i < 460 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(11, 95), (29, 105), (39, 109), (51, 113), (56, 115), (67, 121), (73, 123), (77, 129), (78, 133), (496, 0)],
  [(500, 125), (496, 120), (20, 103), (32, 107), (63, 119), (68, 127), (70, 131), (72, 135), (484, 0)],
  [(500, 125), (486, 574), (285, 559), (286, 561), (288, 563), (289, 565), (291, 567), (292, 569), (294, 571), (298, 579), (300, 583), (301, 585), (302, 587), (303, 589), (304, 591), (305, 593), (306, 595), (307, 597), (489, 0)],
  [(502, 580), (287, 561), (290, 565), (293, 569), (299, 575), (308, 579), (309, 583), (310, 589), (311, 593), (485, 0)],
  [(9, 95), (27, 105), (37, 109), (49, 113), (54, 115), (66, 123), (69, 129), (71, 133), (501, 0)],
  [(500, 125), (504, 121), (5, 95), (18, 103), (23, 105), (34, 109), (41, 113), (42, 115), (43, 123), (44, 127), (45, 129), (46, 133), (483, 0)],
  [(500, 125), (504, 121), (16, 95), (22, 103), (30, 105), (40, 109), (52, 113), (61, 115), (76, 123), (80, 127), (81, 129), (83, 133), (483, 0)],
  [(500, 125), (504, 121), (10, 95), (28, 105), (38, 109), (50, 113), (55, 115), (74, 129), (75, 133), (494, 0)],
  [(500, 125), (504, 121), (506, 135), (507, 123), (494, 132), (21, 103), (33, 107), (65, 119), (79, 127), (82, 131), (484, 0)],
  [(322, 837), (323, 847), (324, 853), (325, 855), (326, 859), (329, 871), (330, 873), (493, 0)],
  [(509, 831), (493, 858), (339, 835), (352, 839), (365, 849), (388, 857), (389, 861), (390, 863), (498, 0)],
  [(509, 831), (510, 852), (337, 835), (350, 839), (363, 849), (370, 851), (378, 857), (379, 859), (380, 863), (474, 0)],
  [(317, 829), (325, 831), (338, 835), (351, 839), (359, 847), (364, 849), (377, 853), (381, 857), (382, 861), (383, 863), (384, 867), (385, 869), (386, 871), (387, 873), (498, 0)],
  [(512, 855), (346, 851), (347, 859), (476, 0)],
  [(370, 853), (371, 857), (372, 861), (498, 0)],
  [(512, 855), (514, 851), (476, 858), (379, 853), (388, 857), (389, 861), (498, 0)],
  [(93, 187), (109, 191), (122, 199), (129, 201), (139, 203), (144, 205), (153, 211), (154, 215), (155, 217), (156, 219), (157, 221), (158, 223), (159, 225), (160, 227), (161, 229), (472, 0)],
  [(500, 125), (504, 121), (505, 111), (506, 135), (507, 123), (492, 114), (47, 113), (62, 137), (471, 0)],
  [(516, 207), (96, 187), (112, 191), (132, 201), (147, 205), (166, 213), (173, 217), (174, 221), (175, 225), (479, 0)],
  [(516, 207), (91, 187), (107, 191), (127, 201), (138, 205), (140, 213), (141, 217), (142, 221), (143, 225), (479, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(516, 207), (100, 187), (116, 191), (136, 201), (151, 205), (169, 213), (178, 217), (184, 221), (187, 225), (479, 0)],
  [(516, 207), (89, 187), (105, 191), (120, 201), (121, 205), (123, 213), (124, 217), (125, 221), (126, 225), (479, 0)],
  [(507, 123), (519, 203), (520, 223), (521, 199), (1, 95), (19, 115), (492, 0)],
  [(507, 123), (519, 203), (520, 223), (521, 199), (522, 103), (492, 114), (31, 107), (57, 127), (59, 131), (517, 0)],
  [(507, 123), (519, 203), (520, 223), (521, 199), (2, 95), (24, 113), (25, 115), (26, 119), (497, 0)],
  [(507, 123), (519, 203), (520, 223), (521, 199), (524, 105), (492, 114), (35, 109), (58, 129), (60, 133), (523, 0)],
  [(524, 105), (525, 118), (36, 109), (48, 113), (53, 115), (64, 129), (508, 0)],
  [(500, 125), (505, 111), (506, 135), (507, 123), (516, 207), (479, 190), (85, 185), (104, 189), (110, 209), (114, 219), (118, 227), (119, 229), (524, 105), (526, 94), (0, 93), (1, 103), (3, 107), (4, 109), (6, 113), (7, 117), (8, 119), (12, 127), (13, 129), (14, 131), (15, 133), (17, 137), (503, 572), (295, 575), (296, 579), (297, 581), (491, 0)],
  [(518, 215), (519, 203), (520, 223), (521, 199), (86, 185), (97, 187), (113, 191), (133, 201), (148, 205), (162, 209), (164, 211), (176, 219), (177, 221), (179, 225), (180, 227), (181, 229), (480, 0)],
  [(500, 125), (505, 111), (506, 135), (507, 123), (0, 93), (1, 103), (2, 105), (3, 107), (4, 109), (6, 113), (7, 117), (8, 119), (12, 127), (13, 129), (14, 131), (15, 133), (17, 137), (503, 572), (295, 575), (296, 579), (297, 581), (491, 0)],
  [(516, 207), (520, 223), (521, 199), (528, 217), (410, 967), (425, 971), (438, 975), (455, 991), (469, 1007), (470, 1011), (499, 0)],
  [(516, 207), (520, 223), (521, 199), (528, 217), (403, 967), (417, 971), (426, 975), (429, 1007), (499, 0)],
  [(516, 207), (520, 223), (521, 199), (528, 217), (409, 967), (424, 971), (437, 975), (454, 991), (463, 997), (467, 1007), (468, 1011), (499, 0)],
  [(516, 207), (518, 215), (520, 223), (521, 199), (528, 217), (405, 967), (419, 971), (432, 975), (482, 204), (499, 210), (145, 0)],
  [(411, 969), (417, 973), (418, 977), (419, 981), (420, 989), (421, 993), (422, 995), (423, 997), (424, 1001), (425, 1005), (473, 0)],
  [(412, 969), (433, 989), (434, 993), (436, 997), (473, 0)],
  [(516, 207), (518, 215), (520, 223), (521, 199), (528, 217), (534, 971), (482, 204), (145, 211), (530, 1005), (532, 1001), (535, 975), (499, 966), (402, 969), (406, 989), (407, 993), (473, 0)],
  [(516, 207), (518, 215), (520, 223), (521, 199), (528, 217), (534, 971), (404, 967), (431, 975), (482, 204), (499, 210), (145, 0)],
  [(516, 207), (518, 215), (520, 223), (521, 199), (528, 217), (534, 971), (537, 977), (482, 204), (536, 994), (145, 211), (408, 967), (435, 975), (499, 0)],
  [(413, 969), (427, 973), (439, 977), (443, 981), (447, 989), (451, 993), (452, 995), (453, 997), (454, 1001), (455, 1005), (473, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(416, 969), (430, 973), (442, 977), (446, 981), (450, 989), (458, 993), (461, 995), (466, 997), (468, 1001), (470, 1005), (473, 0)],
  [(528, 217), (88, 187), (106, 201), (108, 205), (111, 213), (115, 221), (117, 225), (527, 0)],
  [(528, 217), (529, 95), (84, 185), (87, 189), (90, 201), (92, 205), (94, 209), (95, 213), (98, 219), (99, 221), (101, 225), (102, 227), (103, 229), (526, 0)],
  [(518, 215), (519, 203), (520, 223), (521, 199), (528, 217), (541, 191), (542, 187), (131, 201), (146, 205), (163, 211), (167, 219), (168, 221), (170, 225), (171, 227), (172, 229), (472, 0)],
  [(539, 991), (540, 1011), (541, 191), (542, 187), (543, 213), (538, 996), (414, 969), (448, 989), (456, 993), (459, 995), (462, 999), (463, 1001), (464, 1005), (488, 0)],
  [(516, 207), (518, 215), (528, 217), (539, 991), (540, 1011), (541, 191), (542, 187), (543, 213), (428, 997), (482, 204), (531, 210), (145, 0)],
  [(539, 991), (540, 1011), (541, 191), (542, 187), (543, 213), (545, 973), (533, 981), (538, 0)],
  [(545, 973), (546, 1006), (415, 969), (441, 977), (445, 981), (449, 989), (457, 993), (460, 995), (467, 1001), (469, 1005), (473, 0)],
  [(545, 973), (547, 996), (440, 977), (444, 981), (465, 1007), (544, 0)],
  [(516, 207), (528, 217), (541, 191), (542, 187), (543, 213), (137, 201), (152, 205), (186, 221), (188, 225), (479, 0)],
  [(516, 207), (528, 217), (541, 191), (542, 187), (543, 213), (549, 227), (548, 218), (149, 205), (183, 225), (479, 0)],
  [(321, 831), (331, 835), (332, 839), (333, 849), (334, 863), (515, 0)],
  [(512, 855), (516, 207), (528, 217), (541, 191), (542, 187), (543, 213), (550, 200), (551, 833), (128, 205), (134, 219), (509, 831), (511, 836), (335, 835), (344, 839), (345, 849), (348, 863), (513, 0)],
  [(512, 855), (312, 831), (313, 835), (314, 839), (315, 849), (316, 851), (318, 859), (319, 863), (320, 869), (476, 0)],
  [(512, 855), (373, 851), (391, 859), (476, 0)],
  [(512, 855), (329, 831), (342, 835), (355, 839), (368, 849), (375, 851), (393, 859), (397, 863), (400, 869), (476, 0)],
  [(512, 855), (323, 831), (336, 835), (349, 839), (357, 849), (358, 851), (360, 859), (361, 863), (362, 869), (476, 0)],
  [(512, 855), (330, 831), (343, 835), (356, 839), (369, 849), (376, 851), (394, 859), (398, 863), (401, 869), (476, 0)],
  [(204, 279), (218, 283), (232, 287), (241, 293), (252, 297), (266, 303), (270, 307), (273, 317), (274, 319), (275, 321), (487, 0)],
  [(207, 279), (221, 283), (235, 287), (244, 293), (255, 297), (262, 299), (269, 303), (273, 305), (279, 309), (281, 311), (284, 319), (478, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(559, 317), (481, 298), (259, 307), (263, 319), (264, 321), (487, 0)],
  [(130, 201), (165, 221), (550, 0)],
  [(516, 207), (518, 215), (541, 191), (542, 187), (559, 317), (561, 211), (150, 205), (182, 219), (490, 0)],
  [(516, 207), (518, 215), (541, 191), (542, 187), (559, 317), (561, 211), (191, 277), (211, 281), (224, 285), (229, 293), (230, 295), (231, 301), (232, 305), (233, 309), (234, 315), (236, 319), (237, 321), (562, 221), (550, 200), (128, 205), (134, 219), (490, 0)],
  [(559, 317), (563, 287), (481, 298), (560, 302), (258, 0)],
  [(203, 279), (217, 283), (265, 311), (564, 0)],
  [(559, 317), (563, 287), (189, 279), (190, 283), (192, 293), (193, 297), (194, 299), (195, 303), (196, 305), (197, 307), (198, 311), (475, 0)],
  [(516, 207), (518, 215), (541, 191), (542, 187), (559, 317), (561, 211), (566, 277), (199, 281), (200, 285), (201, 293), (202, 295), (203, 301), (204, 305), (205, 309), (206, 315), (208, 319), (209, 321), (562, 221), (550, 200), (128, 205), (134, 219), (490, 0)],
  [(516, 207), (518, 215), (541, 191), (542, 187), (559, 317), (561, 211), (566, 277), (210, 281), (215, 285), (222, 319), (223, 321), (562, 221), (550, 200), (128, 205), (134, 219), (490, 0)],
  [(516, 207), (518, 215), (541, 191), (542, 187), (559, 317), (561, 211), (566, 277), (567, 279), (565, 301), (568, 283), (564, 310), (214, 281), (228, 285), (282, 319), (283, 321), (562, 221), (550, 200), (128, 205), (134, 219), (490, 0)],
  [(516, 207), (518, 215), (541, 191), (542, 187), (559, 317), (561, 211), (566, 277), (569, 296), (213, 281), (226, 285), (251, 301), (256, 319), (257, 321), (562, 221), (550, 200), (128, 205), (134, 219), (490, 0)],
  [(559, 317), (563, 287), (567, 279), (220, 283), (243, 293), (254, 297), (261, 299), (268, 303), (272, 305), (277, 307), (280, 311), (475, 0)],
  [(559, 317), (563, 287), (567, 279), (571, 315), (570, 294), (216, 283), (247, 297), (248, 299), (250, 311), (481, 0)],
  [(559, 317), (563, 287), (567, 279), (572, 308), (219, 283), (253, 297), (260, 299), (267, 303), (276, 307), (278, 311), (475, 0)],
  [(553, 829), (555, 871), (556, 847), (557, 873), (552, 866), (327, 831), (340, 835), (353, 839), (366, 849), (395, 863), (554, 0)],
  [(512, 855), (555, 871), (328, 831), (341, 835), (354, 839), (367, 849), (374, 851), (392, 859), (396, 863), (399, 867), (477, 0)],
  [(516, 207), (518, 215), (528, 217), (541, 191), (542, 187), (543, 213), (566, 277), (571, 315), (575, 869), (212, 281), (225, 285), (238, 295), (239, 301), (240, 303), (242, 311), (245, 319), (246, 321), (574, 220), (135, 201), (150, 205), (185, 225), (495, 0)],
  [(566, 277), (571, 315), (575, 869), (576, 293), (574, 220), (573, 304), (135, 201), (150, 205), (185, 225), (227, 285), (249, 295), (271, 311), (558, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 540 then (if i < 520 then hintsAtPart0[i-500]?.getD [] else hintsAtPart1[i-520]?.getD []) else (if i < 560 then hintsAtPart2[i-540]?.getD [] else hintsAtPart3[i-560]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (500+i)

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
theorem allSeedsChunk496 : (List.range' 496 4).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 500) : testSeed i = true := by
  have partition : List.range 500 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 4) := by decide +kernel
  have all : (List.range 500).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496]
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
theorem allRupChunk72 : (List.range' 72 6).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 78) : testRup i = true := by
  have partition : List.range 78 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 6) := by decide +kernel
  have all : (List.range 78).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 500 577 allSeeds
  · intro j lo hi
    have check := allRup (j-500) (by omega)
    have e : 500+(j-500) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30674_aux

theorem PEqualNP.Outside.L_lib_30674 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 6], [6, 17], [7, 18], [8, 19], [20, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [6, 7], [7, 8], [8, 9], [9, 10, 21], [9, 10], [0, 10]]
    ∀ M : List (List ℕ), M.length = 23 →
      (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 22 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30674_aux.verified M hM
