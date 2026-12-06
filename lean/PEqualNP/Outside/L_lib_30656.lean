import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30656_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [16, 17], [7, 8], [8, 9], [9, 18], [19, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [6, 7, 17], [6, 7], [9, 10], [0, 10, 20], [0, 10]]
def n : ℕ := 21
def s : ℕ := 16
def t : ℕ := 19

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
  [87, 95],
  [87, 97],
  [87, 99],
  [87, 111],
  [87, 115],
  [87, 117],
  [87, 119],
  [95, 101],
  [95, 105],
  [95, 107],
  [95, 109],
  [95, 111],
  [95, 113],
  [95, 119],
  [95, 121],
  [95, 123],
  [95, 125],
  [97, 101],
  [97, 105],
  [97, 107]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [97, 111],
  [97, 113],
  [97, 115],
  [97, 121],
  [97, 123],
  [99, 101],
  [99, 105],
  [99, 121],
  [99, 123],
  [101, 111],
  [101, 115],
  [101, 117],
  [101, 119],
  [103, 123],
  [105, 111],
  [105, 115],
  [105, 117],
  [105, 119],
  [107, 119],
  [109, 115]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [109, 119],
  [111, 113],
  [111, 115],
  [111, 119],
  [111, 121],
  [111, 123],
  [113, 115],
  [113, 119],
  [115, 117],
  [115, 121],
  [115, 125],
  [117, 121],
  [117, 123],
  [119, 121],
  [119, 123],
  [119, 125],
  [123, 125],
  [127, 129],
  [127, 139],
  [127, 143]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [127, 147],
  [127, 149],
  [127, 151],
  [127, 155],
  [127, 159],
  [127, 161],
  [127, 163],
  [127, 167],
  [129, 131],
  [129, 137],
  [129, 141],
  [129, 145],
  [129, 153],
  [131, 137],
  [131, 139],
  [131, 141],
  [131, 143],
  [131, 147],
  [131, 149],
  [131, 151]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [131, 155],
  [131, 159],
  [131, 161],
  [131, 163],
  [131, 167],
  [137, 139],
  [137, 143],
  [137, 147],
  [137, 149],
  [137, 151],
  [137, 155],
  [137, 159],
  [137, 161],
  [137, 163],
  [137, 167],
  [139, 141],
  [139, 145],
  [139, 149],
  [139, 151],
  [141, 143]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [141, 147],
  [141, 149],
  [141, 151],
  [141, 155],
  [141, 159],
  [141, 161],
  [141, 163],
  [141, 167],
  [143, 145],
  [143, 151],
  [145, 147],
  [145, 149],
  [145, 151],
  [145, 155],
  [145, 159],
  [145, 161],
  [145, 163],
  [145, 167],
  [149, 151],
  [149, 167]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [151, 153],
  [151, 159],
  [151, 161],
  [151, 163],
  [151, 167],
  [153, 155],
  [155, 159],
  [155, 167],
  [159, 161],
  [159, 165],
  [161, 167],
  [165, 167],
  [169, 171],
  [169, 175],
  [169, 185],
  [169, 189],
  [169, 195],
  [169, 199],
  [169, 203],
  [169, 205]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [169, 207],
  [171, 173],
  [171, 183],
  [171, 187],
  [171, 193],
  [171, 201],
  [171, 203],
  [171, 209],
  [173, 175],
  [173, 185],
  [173, 189],
  [173, 195],
  [173, 199],
  [173, 203],
  [173, 205],
  [173, 207],
  [175, 183],
  [175, 187],
  [175, 193],
  [175, 201]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [175, 203],
  [175, 209],
  [183, 185],
  [183, 189],
  [183, 195],
  [183, 199],
  [183, 203],
  [183, 205],
  [183, 207],
  [185, 187],
  [185, 193],
  [185, 201],
  [185, 203],
  [185, 209],
  [187, 189],
  [187, 195],
  [187, 199],
  [187, 205],
  [187, 207],
  [189, 193]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [189, 201],
  [189, 203],
  [189, 209],
  [193, 195],
  [193, 199],
  [193, 203],
  [193, 205],
  [193, 207],
  [195, 201],
  [195, 203],
  [195, 209],
  [197, 203],
  [199, 201],
  [199, 203],
  [199, 209],
  [201, 203],
  [201, 205],
  [201, 207],
  [203, 205],
  [203, 209]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [205, 209],
  [207, 209],
  [253, 255],
  [253, 259],
  [253, 263],
  [253, 273],
  [253, 281],
  [253, 283],
  [253, 287],
  [253, 289],
  [253, 291],
  [255, 257],
  [255, 259],
  [255, 261],
  [255, 263],
  [255, 271],
  [255, 273],
  [255, 275],
  [255, 277],
  [255, 281]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [255, 283],
  [255, 287],
  [255, 289],
  [255, 291],
  [255, 293],
  [257, 259],
  [257, 263],
  [257, 273],
  [257, 283],
  [259, 261],
  [259, 263],
  [259, 271],
  [259, 275],
  [259, 277],
  [259, 281],
  [259, 287],
  [259, 289],
  [259, 291],
  [261, 263],
  [261, 273]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [261, 283],
  [263, 271],
  [263, 273],
  [263, 275],
  [263, 277],
  [263, 279],
  [263, 281],
  [263, 283],
  [263, 287],
  [263, 289],
  [263, 291],
  [263, 293],
  [271, 273],
  [271, 281],
  [271, 283],
  [271, 287],
  [271, 291],
  [273, 275],
  [273, 277],
  [273, 281]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [273, 287],
  [273, 289],
  [273, 291],
  [275, 281],
  [275, 283],
  [275, 287],
  [275, 289],
  [275, 291],
  [277, 281],
  [277, 283],
  [277, 287],
  [277, 289],
  [277, 291],
  [279, 281],
  [279, 289],
  [281, 283],
  [281, 287],
  [281, 289],
  [281, 291],
  [283, 287]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [283, 289],
  [283, 291],
  [285, 287],
  [285, 291],
  [287, 289],
  [287, 293],
  [289, 291],
  [291, 293],
  [295, 297],
  [295, 301],
  [295, 307],
  [295, 315],
  [295, 317],
  [295, 319],
  [295, 321],
  [295, 323],
  [295, 325],
  [295, 329],
  [295, 331],
  [295, 333]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [295, 335],
  [297, 299],
  [297, 303],
  [297, 307],
  [297, 317],
  [297, 323],
  [297, 329],
  [297, 333],
  [299, 301],
  [299, 307],
  [299, 315],
  [299, 317],
  [299, 319],
  [299, 321],
  [299, 323],
  [299, 325],
  [299, 329],
  [299, 331],
  [299, 333],
  [299, 335]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [301, 303],
  [301, 307],
  [301, 333],
  [303, 315],
  [303, 317],
  [303, 319],
  [303, 321],
  [303, 323],
  [303, 329],
  [303, 331],
  [303, 333],
  [303, 335],
  [307, 315],
  [307, 317],
  [307, 319],
  [307, 321],
  [307, 323],
  [307, 329],
  [307, 331],
  [307, 333]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [307, 335],
  [315, 317],
  [315, 323],
  [315, 329],
  [315, 333],
  [317, 319],
  [317, 327],
  [317, 331],
  [317, 335],
  [319, 323],
  [319, 329],
  [319, 333],
  [321, 333],
  [323, 327],
  [323, 331],
  [323, 335],
  [327, 329],
  [327, 333],
  [329, 331],
  [329, 335]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [331, 333],
  [333, 335],
  [337, 339],
  [337, 343],
  [337, 347],
  [337, 351],
  [337, 357],
  [337, 363],
  [337, 365],
  [337, 367],
  [337, 371],
  [337, 375],
  [339, 341],
  [339, 345],
  [339, 349],
  [339, 361],
  [339, 369],
  [339, 377],
  [341, 343],
  [341, 347]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [341, 351],
  [341, 357],
  [341, 363],
  [341, 365],
  [341, 367],
  [341, 371],
  [341, 375],
  [343, 345],
  [343, 349],
  [343, 361],
  [343, 369],
  [343, 377],
  [345, 347],
  [345, 351],
  [345, 357],
  [345, 365],
  [345, 367],
  [345, 371],
  [345, 375],
  [345, 377]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [347, 349],
  [347, 361],
  [347, 369],
  [347, 377],
  [349, 351],
  [349, 357],
  [349, 363],
  [349, 365],
  [349, 367],
  [349, 371],
  [349, 375],
  [351, 361],
  [351, 369],
  [351, 377],
  [357, 361],
  [357, 369],
  [357, 377],
  [359, 361],
  [359, 363],
  [361, 365]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [361, 367],
  [361, 371],
  [361, 375],
  [361, 377],
  [363, 369],
  [363, 377],
  [365, 369],
  [365, 377],
  [367, 369],
  [367, 377],
  [369, 371],
  [369, 375],
  [371, 377],
  [375, 377],
  [425, 427],
  [425, 431],
  [425, 435],
  [425, 439],
  [425, 447],
  [425, 449]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [425, 451],
  [425, 461],
  [427, 435],
  [427, 439],
  [427, 443],
  [427, 445],
  [427, 447],
  [427, 449],
  [427, 451],
  [427, 453],
  [427, 459],
  [427, 461],
  [429, 435],
  [429, 439],
  [429, 461],
  [431, 443],
  [431, 445],
  [431, 447],
  [431, 449],
  [431, 453]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [431, 459],
  [431, 461],
  [433, 435],
  [433, 439],
  [435, 443],
  [435, 445],
  [435, 447],
  [435, 449],
  [435, 451],
  [435, 453],
  [435, 459],
  [435, 461],
  [439, 443],
  [439, 445],
  [439, 447],
  [439, 449],
  [439, 451],
  [439, 453],
  [439, 459],
  [439, 461]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [443, 445],
  [443, 447],
  [443, 451],
  [443, 453],
  [443, 459],
  [443, 461],
  [445, 447],
  [445, 449],
  [445, 451],
  [445, 453],
  [445, 461],
  [447, 449],
  [447, 451],
  [447, 453],
  [447, 455],
  [447, 459],
  [447, 461],
  [449, 451],
  [449, 453],
  [449, 459]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [449, 461],
  [451, 453],
  [451, 459],
  [451, 461],
  [453, 455],
  [453, 459],
  [455, 461],
  [459, 461],
  [589, 597],
  [589, 599],
  [589, 601],
  [589, 603],
  [589, 605],
  [589, 609],
  [589, 611],
  [589, 613],
  [589, 615],
  [589, 619],
  [589, 621],
  [589, 623]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [589, 625],
  [589, 627],
  [597, 603],
  [597, 607],
  [597, 611],
  [597, 613],
  [597, 615],
  [597, 621],
  [597, 623],
  [597, 627],
  [597, 629],
  [599, 603],
  [599, 607],
  [599, 613],
  [599, 615],
  [599, 619],
  [599, 621],
  [599, 629],
  [601, 603],
  [601, 607]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [601, 611],
  [601, 613],
  [601, 615],
  [601, 621],
  [601, 627],
  [601, 629],
  [603, 605],
  [603, 609],
  [603, 613],
  [603, 615],
  [603, 619],
  [603, 623],
  [603, 625],
  [603, 627],
  [605, 607],
  [605, 611],
  [605, 613],
  [605, 615],
  [605, 621],
  [605, 627]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [605, 629],
  [607, 609],
  [607, 611],
  [607, 613],
  [607, 619],
  [607, 621],
  [607, 623],
  [607, 625],
  [607, 627],
  [609, 611],
  [609, 613],
  [609, 615],
  [609, 621],
  [609, 627],
  [609, 629],
  [611, 613],
  [611, 615],
  [611, 623],
  [611, 625],
  [611, 627]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [611, 629],
  [613, 615],
  [613, 619],
  [613, 621],
  [613, 625],
  [613, 629],
  [615, 619],
  [615, 621],
  [615, 623],
  [615, 625],
  [619, 621],
  [619, 623],
  [619, 627],
  [621, 623],
  [621, 625],
  [621, 627],
  [623, 629],
  [625, 627],
  [625, 629],
  [627, 629]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [631, 633],
  [631, 643],
  [631, 645],
  [631, 647],
  [631, 649],
  [631, 651],
  [631, 653],
  [631, 659],
  [631, 663],
  [631, 665],
  [631, 667],
  [631, 669],
  [631, 671],
  [633, 635],
  [633, 645],
  [633, 649],
  [633, 655],
  [633, 657],
  [633, 665],
  [635, 643]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [635, 645],
  [635, 647],
  [635, 649],
  [635, 651],
  [635, 653],
  [635, 657],
  [635, 659],
  [635, 663],
  [635, 665],
  [635, 667],
  [635, 669],
  [635, 671],
  [643, 645],
  [643, 649],
  [643, 655],
  [643, 663],
  [643, 671],
  [645, 647],
  [645, 649],
  [645, 651]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [645, 653],
  [645, 659],
  [645, 663],
  [645, 665],
  [645, 667],
  [645, 669],
  [645, 671],
  [647, 649],
  [647, 655],
  [647, 663],
  [647, 671],
  [649, 651],
  [649, 653],
  [649, 655],
  [649, 659],
  [649, 663],
  [649, 665],
  [649, 667],
  [649, 669],
  [649, 671]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [653, 655],
  [653, 663],
  [653, 671],
  [655, 657],
  [655, 663],
  [655, 665],
  [655, 669],
  [655, 671],
  [657, 663],
  [657, 671],
  [663, 665],
  [663, 669],
  [665, 671],
  [669, 671],
  [715, 717],
  [715, 721],
  [715, 731],
  [715, 735],
  [715, 739],
  [715, 741]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [715, 743],
  [715, 745],
  [715, 747],
  [715, 751],
  [717, 719],
  [717, 723],
  [717, 731],
  [717, 733],
  [717, 739],
  [717, 751],
  [719, 721],
  [719, 731],
  [719, 735],
  [719, 739],
  [719, 741],
  [719, 743],
  [719, 745],
  [719, 747],
  [719, 751],
  [721, 723]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [721, 733],
  [723, 731],
  [723, 735],
  [723, 739],
  [723, 741],
  [723, 743],
  [723, 745],
  [723, 747],
  [723, 751],
  [731, 733],
  [731, 741],
  [731, 743],
  [731, 745],
  [731, 747],
  [731, 755],
  [733, 735],
  [733, 739],
  [733, 741],
  [733, 743],
  [733, 745]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [733, 747],
  [733, 751],
  [737, 739],
  [739, 741],
  [739, 743],
  [739, 745],
  [739, 747],
  [739, 751],
  [739, 755],
  [741, 751],
  [741, 753],
  [743, 751],
  [745, 751],
  [747, 751],
  [747, 753],
  [751, 755],
  [753, 755],
  [86, 96, 100, 104, 108, 110, 112, 116, 120, 124],
  [170, 174, 184, 188, 194, 198, 202, 204, 206],
  [254, 258, 262, 272, 280, 282, 286, 288, 290]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [338, 342, 346, 350, 356, 358, 364, 366, 370, 374, 376],
  [426, 430, 434, 438, 442, 444, 448, 450, 454, 458, 460],
  [426, 434, 438, 444, 446, 450, 452, 460, 634, 642, 646, 650, 652, 658, 664, 666, 668],
  [126, 130, 136, 138, 140, 144, 148, 152, 158, 160, 166],
  [126, 130, 136, 140, 144, 150, 154, 160, 164, 166],
  [126, 130, 136, 140, 144, 148, 150, 154, 160, 164],
  [630, 634, 644, 648, 652, 656, 662, 664, 670],
  [426, 430, 434, 438, 442, 446, 448, 450, 452, 460],
  [126, 130, 136, 140, 144, 150, 158, 166],
  [258, 262, 270, 272, 282, 286, 288, 290, 292, 424, 428, 432, 442, 444, 446, 448, 452],
  [254, 258, 262, 270, 272, 280, 282, 284, 288, 292],
  [294, 298, 302, 306, 316, 322, 328, 332],
  [294, 298, 302, 306, 318, 326, 330, 334],
  [254, 258, 262, 272, 274, 278, 280, 282, 286, 290, 336, 340, 344, 348, 360, 368, 376],
  [338, 342, 346, 350, 356, 360, 362, 364, 366, 370, 374],
  [254, 258, 262, 270, 272, 276, 278, 282, 286, 288, 290],
  [426, 430, 434, 438, 444, 446, 450, 452, 460],
  [630, 634, 644, 648, 654, 662, 670],
  [86, 100, 104, 106, 110, 112, 114, 120, 122, 168, 172, 182, 186, 192, 200, 202, 208],
  [86, 94, 96, 100, 104, 110, 114, 118, 120, 122]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [170, 174, 188, 194, 196, 198, 200, 208, 252, 256, 260, 270, 274, 276, 286, 288, 290],
  [424, 426, 428, 430, 434, 438, 442, 444, 446, 448, 450, 454, 458],
  [136, 138, 140, 142, 146, 158, 160, 162, 424, 426, 438, 442, 444, 446, 448, 458, 460],
  [86, 94, 96, 100, 104, 112, 114, 118, 120, 122],
  [94, 96, 98, 110, 114, 116, 118, 294, 296, 298, 314, 316, 318, 322, 330, 332, 334],
  [200, 252, 254, 256, 258, 260, 270, 272, 274, 276, 278, 280, 282, 286, 288, 290, 292],
  [424, 426, 442, 444, 446, 448, 450, 458, 642, 644, 646, 648, 650, 662, 664, 666, 670],
  [438, 444, 446, 448, 458, 460, 596, 598, 600, 602, 604, 608, 610, 618, 620, 622, 624],
  [588, 598, 602, 606, 610, 612, 614, 618, 620, 622, 628],
  [630, 634, 648, 652, 664, 668, 670, 716, 720, 730, 734, 738, 740, 742, 744, 746, 750],
  [714, 718, 722, 732, 738, 740, 746, 754],
  [630, 634, 644, 648, 652, 654, 656, 664, 668],
  [588, 596, 598, 602, 606, 610, 614, 618, 620, 628],
  [434, 438, 442, 448, 452, 460, 596, 598, 600, 604, 608, 612, 614, 618, 622, 624, 626],
  [94, 96, 98, 100, 102, 104, 110, 114, 116, 118, 120, 124, 424, 442, 444, 448, 458],
  [588, 602, 606, 612, 614, 618, 620, 628, 632, 642, 646, 650, 652, 658, 664, 666, 668],
  [296, 300, 306, 314, 320, 324, 328, 330, 332, 630, 634, 644, 652, 654, 658, 662, 670],
  [714, 718, 722, 730, 732, 738, 750, 752],
  [126, 130, 136, 138, 140, 150, 158, 160, 166, 296, 300, 314, 316, 320, 322, 330, 332],
  [128, 138, 142, 146, 148, 154, 158, 162, 166, 588, 598, 602, 606, 612, 614, 622, 626]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [714, 718, 722, 732, 736, 740, 746, 754],
  [453, 458, 460, 596, 598, 600, 602, 604, 608, 610, 618, 620, 622, 624],
  [444, 450, 438, 448, 458, 460, 596, 598, 600, 602, 604, 608, 610, 618, 620, 622, 624],
  [450, 448, 438, 460, 458, 596, 598, 600, 602, 604, 608, 610, 618, 620, 622, 624],
  [633, 644, 648, 652, 656, 662, 664, 670],
  [644, 646, 652, 656, 662, 664, 670, 602, 612, 614, 618, 620, 628, 588, 606, 648, 650, 658, 666, 668],
  [653],
  [427, 596, 598, 624, 600, 602, 604, 608, 610, 618, 620, 622],
  [460, 450, 448, 438, 612, 598, 600, 596, 604, 608, 614, 618, 622, 624, 626, 602, 610, 620],
  [450, 438, 444, 448, 612, 598, 600, 596, 604, 608, 614, 618, 622, 624, 626, 602, 610, 620],
  [438, 448, 598, 444, 596, 624, 600, 602, 604, 608, 610, 618, 620, 622, 612, 614, 626],
  [448, 444, 642, 644, 646, 648, 650, 662, 664, 666, 670, 598, 596, 624, 600, 602, 604, 608, 610, 618, 620, 622, 612, 614, 626],
  [444, 598, 644, 646, 648, 650, 662, 664, 666, 670, 642, 596, 624, 600, 602, 604, 608, 610, 618, 620, 622, 612, 614, 626],
  [589, 612, 614, 618, 602, 620, 644, 646, 648, 650, 662, 664, 666, 670, 642],
  [445],
  [430, 434, 446, 450, 426, 448, 438, 460],
  [643],
  [631, 664, 448, 450, 442, 446, 424, 458, 648, 644, 662, 426, 670],
  [647],
  [425]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [635, 458, 448, 446, 450, 426, 648, 644, 662, 664, 442, 670],
  [435, 450, 644, 662, 670, 664, 448, 446, 648, 426],
  [450, 448, 644, 662, 670, 664, 648, 446, 426, 438, 460],
  [630, 634, 644, 648, 662, 670, 664],
  [599, 602, 658, 662, 670, 664, 650, 656, 618, 620, 648, 644, 666, 668],
  [607, 612, 448, 598, 602, 618, 620, 438, 614],
  [612, 614, 448, 602, 618, 620, 438, 656, 658, 662, 670, 664, 650, 648, 644, 666, 668],
  [614, 602, 618, 620, 448, 438, 656, 658, 662, 670, 664, 650, 648, 644, 666, 668],
  [602, 618, 458, 446, 438, 460, 448, 620, 656, 658, 662, 670, 664, 650, 648, 644, 666, 668],
  [618, 620, 452, 438, 448, 434, 442, 458, 446, 460, 656, 658, 662, 670, 664, 650, 648, 644, 666, 668],
  [294, 298, 306, 318, 326, 330, 302, 316, 322, 328],
  [258, 262, 272, 282, 286, 288, 290, 270, 428, 432, 442, 446, 448, 452, 280],
  [259, 170, 194, 188, 198, 200, 208, 196, 174],
  [253],
  [201],
  [263],
  [272, 254, 258, 282, 286, 288, 290],
  [209],
  [273, 276, 198, 188, 174, 170, 194, 270, 196, 286, 288, 290],
  [275]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [255, 276, 188, 174, 170, 194, 196, 270, 198, 286, 288, 290],
  [276, 270, 188, 174, 170, 194, 196, 198, 286, 288, 290, 272],
  [277],
  [459],
  [183, 184, 188, 194, 198, 174, 204, 202],
  [187, 184, 188, 194, 198, 174, 204, 202],
  [272, 196, 288, 290, 286, 174, 188, 194, 198, 170],
  [291],
  [287],
  [449],
  [443],
  [645, 450, 446, 438, 426, 460, 434, 452],
  [669],
  [649, 434, 438, 426, 460, 450, 452, 634, 664, 446],
  [295, 630, 670, 634, 644, 654, 658, 662],
  [315],
  [322, 316, 306, 318, 330, 298, 302, 294, 328],
  [297],
  [654, 662, 644, 634, 630, 670, 306, 332, 328, 330, 300, 320, 324],
  [662, 630, 634, 644, 670, 306, 332, 328, 330, 300, 320, 324]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [127, 138, 142, 148, 158, 162, 588, 598, 602, 606, 612, 614, 622, 626],
  [161],
  [154, 626, 130, 148, 126, 140, 142, 138, 158, 146, 162, 166, 588, 598, 602, 606, 612, 614, 622, 136],
  [155, 166, 158, 138, 148, 130, 126, 140, 136],
  [144, 166, 136, 130, 126, 158, 140, 138, 148],
  [589, 610, 622, 427, 602, 598, 618, 620],
  [610, 620, 622, 427, 602, 618, 598, 612, 614],
  [611, 618, 438, 452, 460, 598, 434, 614, 612, 622, 626],
  [618, 427, 460, 598, 612, 622, 626, 614, 602],
  [140, 606, 148, 126, 626, 142, 138, 158, 130, 162, 166, 588, 598, 602, 612, 614, 622, 136],
  [619, 626, 138, 148, 158, 142, 162, 166, 598, 602, 612, 614, 622, 126, 130, 136],
  [602, 612, 618, 598, 622, 427, 614, 460],
  [612, 614, 618, 460, 598, 622, 427],
  [613, 460, 438, 450],
  [622, 598, 618, 460, 427],
  [598, 618, 460, 427],
  [631, 618, 602, 620, 606, 614, 588, 612, 628],
  [633],
  [648, 662, 602, 670, 664, 599, 618, 620, 644, 630],
  [662, 670, 618, 602, 620, 614, 612, 664, 599, 644]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [663],
  [671],
  [439, 644, 648, 666, 650, 664],
  [451, 598, 618, 626, 614, 608, 604, 624, 596, 600, 612, 622],
  [460, 598, 618, 626, 614, 608, 596, 600, 612, 622, 624, 604, 648, 644, 666, 650, 664],
  [621, 644, 648, 666, 650, 664],
  [461, 644, 664, 648, 666, 650],
  [166, 158, 148, 142, 162, 138, 612, 154, 619, 126, 130],
  [167],
  [151, 598, 622, 626, 606, 588, 602, 612, 614],
  [158, 142, 138, 162, 148, 612, 154, 136, 619],
  [159],
  [143],
  [317],
  [302, 298, 330, 318, 306, 294, 326],
  [747],
  [732, 722, 714, 718, 730, 738, 750],
  [329],
  [322, 298, 330, 306, 294, 302],
  [298, 294, 330, 306, 302]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [299, 630, 634, 644],
  [603, 666, 644, 664, 648, 650],
  [162, 138, 619, 148, 130, 612, 602, 126],
  [138, 130, 126, 322, 320, 300, 330, 332, 619, 148, 612, 602],
  [130, 148, 322, 320, 300, 330, 332, 619, 126, 612, 602],
  [148, 126, 619, 322, 320, 300, 330, 332, 612, 602],
  [126, 322, 619, 320, 300, 330, 332, 612, 602],
  [127, 588, 598, 602, 606, 612, 614, 622, 626],
  [162, 138, 148, 602, 612, 619],
  [163],
  [139],
  [323],
  [301],
  [321],
  [333],
  [115, 120, 86, 108, 96, 110, 104, 100, 124],
  [120, 122, 106, 86, 110, 104, 100, 168, 172, 182, 186, 192, 202, 94, 96, 108, 124],
  [119, 110, 86, 106, 120, 100, 168, 172, 182, 186, 192, 202, 94, 96, 108, 124],
  [97, 202, 192, 186, 168, 172, 182],
  [122, 124, 100, 86, 104, 114, 120, 106, 168, 172, 182, 186, 192, 202, 108, 110]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [124, 108, 104, 110, 118, 114, 120, 86, 106, 168, 172, 182, 186, 192, 202, 100],
  [125, 104, 100, 86, 110, 96, 114, 120, 118],
  [94, 104, 100, 96, 110, 118, 114, 120, 86],
  [104, 86, 100, 114, 120, 168, 172, 182, 186, 192, 202, 110, 118],
  [105, 118, 110, 96, 114, 294, 298, 318, 330, 334],
  [118, 100, 110, 294, 298, 318, 330, 334, 114, 120, 168, 172, 182, 186, 192, 202],
  [100, 110, 120, 168, 172, 182, 186, 192, 202, 294, 298, 318, 330, 334, 114],
  [110, 114, 294, 298, 318, 330, 334, 120, 168, 172, 182, 186, 192, 202],
  [114, 120, 294, 298, 318, 330, 334, 168, 172, 182, 186, 192, 202],
  [120, 168, 298, 318, 330, 334, 294, 172, 182, 186, 192, 202],
  [205, 298, 294, 318, 330, 334],
  [121, 110, 114, 96, 294, 298, 318, 330, 334],
  [169],
  [193],
  [173],
  [335],
  [319],
  [185, 298, 294, 330],
  [121, 298, 330, 294],
  [183]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [298, 294, 330, 202],
  [635, 330, 612, 434, 438, 446, 452, 460],
  [603, 438, 452, 460, 434],
  [598, 602, 612, 427],
  [331],
  [664, 599],
  [599],
  [665],
  [136, 130, 606, 438, 612, 614, 622, 588, 626, 446, 460, 602],
  [137, 438, 606, 602, 612, 614, 622, 588, 626, 446, 460],
  [438, 460, 606, 612, 614, 622, 588, 626, 446, 602],
  [621, 588, 612, 614, 622, 438, 460, 446, 602],
  [447],
  [426, 450, 438, 434, 460],
  [450, 434, 460, 438],
  [619, 614, 612, 438, 622, 460, 602],
  [623],
  [588, 460, 602, 618, 438, 612, 614],
  [589, 438],
  [461]
]

def rowsAtPart47 : Array (List ℕ) := #[
  [612, 614, 438, 602],
  [613, 438],
  [602, 438],
  [357, 272, 258, 254, 278, 280, 282],
  [360, 340, 258, 254, 278, 280, 282, 348, 336, 344, 368, 272],
  [361],
  [366, 338, 342, 350, 346, 364, 356, 370, 374, 376],
  [435, 258, 270, 288, 282, 272, 280],
  [438, 434],
  [255],
  [288, 198, 188, 174, 194, 170, 196],
  [337],
  [375, 280, 258, 282, 278, 272],
  [351, 280, 258, 282, 278, 272],
  [369],
  [339, 258, 282, 280, 272],
  [341, 338, 350, 370, 366, 356, 346, 374, 376],
  [258, 282, 350, 370, 366, 356, 346, 376, 280, 374, 344, 272],
  [281],
  [346, 366, 370, 376, 282, 258, 272]
]

def rowsAtPart48 : Array (List ℕ) := #[
  [347, 258, 282, 272],
  [371, 258, 282, 272],
  [349],
  [341],
  [258, 282, 272, 346, 370, 366],
  [743],
  [733, 634, 630, 648],
  [717],
  [715, 720, 730, 738, 648, 634, 630, 750],
  [745],
  [719, 630, 738, 648, 634, 730, 750],
  [630, 634, 738, 648, 730, 750, 732, 714],
  [631],
  [635],
  [750, 738, 730, 648],
  [751],
  [739],
  [722, 732, 714, 718],
  [203],
  [649]
]

def rowsAtPart49 : Array (List ℕ) := #[
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 500 then (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])))) else (if i < 360 then (if i < 300 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))) else (if i < 420 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []))))) else (if i < 740 then (if i < 620 then (if i < 560 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 580 then rowsAtPart28[i-560]?.getD [] else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD []))) else (if i < 680 then (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD [])) else (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD [])))) else (if i < 860 then (if i < 800 then (if i < 760 then rowsAtPart37[i-740]?.getD [] else (if i < 780 then rowsAtPart38[i-760]?.getD [] else rowsAtPart39[i-780]?.getD [])) else (if i < 820 then rowsAtPart40[i-800]?.getD [] else (if i < 840 then rowsAtPart41[i-820]?.getD [] else rowsAtPart42[i-840]?.getD []))) else (if i < 920 then (if i < 880 then rowsAtPart43[i-860]?.getD [] else (if i < 900 then rowsAtPart44[i-880]?.getD [] else rowsAtPart45[i-900]?.getD [])) else (if i < 960 then (if i < 940 then rowsAtPart46[i-920]?.getD [] else rowsAtPart47[i-940]?.getD []) else (if i < 980 then rowsAtPart48[i-960]?.getD [] else rowsAtPart49[i-980]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 13),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 11),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 5, 17),
  (1, 2, 5, 18),
  (1, 2, 5, 19),
  (1, 2, 5, 20),
  (1, 2, 6, 8),
  (1, 2, 6, 10),
  (1, 2, 6, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 15),
  (1, 2, 6, 18),
  (1, 2, 6, 19),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 18),
  (1, 2, 7, 19),
  (1, 2, 8, 13),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17),
  (1, 2, 9, 19),
  (1, 2, 10, 13),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 11, 17),
  (1, 2, 12, 15)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 12, 17),
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 19),
  (1, 2, 14, 15),
  (1, 2, 14, 17),
  (1, 2, 15, 16),
  (1, 2, 15, 18),
  (1, 2, 15, 20),
  (1, 2, 16, 18),
  (1, 2, 16, 19),
  (1, 2, 17, 18),
  (1, 2, 17, 19),
  (1, 2, 17, 20),
  (1, 2, 19, 20),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 8)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 14),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 0, 18),
  (1, 3, 0, 20),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 13),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 2, 14),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 20),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 14),
  (1, 3, 5, 16),
  (1, 3, 5, 17),
  (1, 3, 5, 18),
  (1, 3, 5, 20),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 7, 8)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 14),
  (1, 3, 7, 16),
  (1, 3, 7, 17),
  (1, 3, 7, 18),
  (1, 3, 7, 20),
  (1, 3, 8, 9),
  (1, 3, 8, 12),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 14),
  (1, 3, 9, 16),
  (1, 3, 9, 17),
  (1, 3, 9, 18),
  (1, 3, 9, 20),
  (1, 3, 11, 12),
  (1, 3, 11, 20)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 12, 13),
  (1, 3, 12, 16),
  (1, 3, 12, 17),
  (1, 3, 12, 18),
  (1, 3, 12, 20),
  (1, 3, 13, 14),
  (1, 3, 14, 16),
  (1, 3, 14, 20),
  (1, 3, 16, 17),
  (1, 3, 16, 19),
  (1, 3, 17, 20),
  (1, 3, 19, 20),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 13),
  (1, 4, 0, 15),
  (1, 4, 0, 17),
  (1, 4, 0, 18)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 0, 19),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 12),
  (1, 4, 1, 16),
  (1, 4, 1, 17),
  (1, 4, 1, 20),
  (1, 4, 2, 3),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 2, 15),
  (1, 4, 2, 17),
  (1, 4, 2, 18),
  (1, 4, 2, 19),
  (1, 4, 3, 7),
  (1, 4, 3, 9),
  (1, 4, 3, 12),
  (1, 4, 3, 16)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 3, 17),
  (1, 4, 3, 20),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 7, 15),
  (1, 4, 7, 17),
  (1, 4, 7, 18),
  (1, 4, 7, 19),
  (1, 4, 8, 9),
  (1, 4, 8, 12),
  (1, 4, 8, 16),
  (1, 4, 8, 17),
  (1, 4, 8, 20),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 9, 15),
  (1, 4, 9, 18),
  (1, 4, 9, 19),
  (1, 4, 10, 12)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 10, 16),
  (1, 4, 10, 17),
  (1, 4, 10, 20),
  (1, 4, 12, 13),
  (1, 4, 12, 15),
  (1, 4, 12, 17),
  (1, 4, 12, 18),
  (1, 4, 12, 19),
  (1, 4, 13, 16),
  (1, 4, 13, 17),
  (1, 4, 13, 20),
  (1, 4, 14, 17),
  (1, 4, 15, 16),
  (1, 4, 15, 17),
  (1, 4, 15, 20),
  (1, 4, 16, 17),
  (1, 4, 16, 18),
  (1, 4, 16, 19),
  (1, 4, 17, 18),
  (1, 4, 17, 20)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 18, 20),
  (1, 4, 19, 20),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 10),
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 0, 17),
  (1, 6, 0, 18),
  (1, 6, 0, 19),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 1, 15),
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 10),
  (1, 6, 2, 15),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 14),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 19),
  (1, 6, 4, 5),
  (1, 6, 4, 10)
]

def keysAtPart12 : Array (Key) := #[
  (1, 6, 4, 15),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 9, 10),
  (1, 6, 9, 14),
  (1, 6, 9, 15),
  (1, 6, 9, 17),
  (1, 6, 9, 19),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 10, 17),
  (1, 6, 10, 18),
  (1, 6, 10, 19),
  (1, 6, 11, 14),
  (1, 6, 11, 15),
  (1, 6, 11, 17),
  (1, 6, 11, 18),
  (1, 6, 11, 19),
  (1, 6, 12, 14),
  (1, 6, 12, 15),
  (1, 6, 12, 17),
  (1, 6, 12, 18),
  (1, 6, 12, 19),
  (1, 6, 13, 14),
  (1, 6, 13, 18),
  (1, 6, 14, 15),
  (1, 6, 14, 17),
  (1, 6, 14, 18),
  (1, 6, 14, 19),
  (1, 6, 15, 17)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 15, 18),
  (1, 6, 15, 19),
  (1, 6, 16, 17),
  (1, 6, 16, 19),
  (1, 6, 17, 18),
  (1, 6, 17, 20),
  (1, 6, 18, 19),
  (1, 6, 19, 20),
  (1, 7, 0, 1),
  (1, 7, 0, 3),
  (1, 7, 0, 6),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 0, 15),
  (1, 7, 0, 17),
  (1, 7, 0, 18),
  (1, 7, 0, 19)
]

def keysAtPart15 : Array (Key) := #[
  (1, 7, 0, 20),
  (1, 7, 1, 2),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 11),
  (1, 7, 1, 14),
  (1, 7, 1, 17),
  (1, 7, 1, 19),
  (1, 7, 2, 3),
  (1, 7, 2, 6),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 2, 15),
  (1, 7, 2, 17),
  (1, 7, 2, 18),
  (1, 7, 2, 19),
  (1, 7, 2, 20)
]

def keysAtPart16 : Array (Key) := #[
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 19),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 14),
  (1, 7, 4, 17),
  (1, 7, 4, 18),
  (1, 7, 4, 19),
  (1, 7, 4, 20),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 6, 17),
  (1, 7, 6, 18),
  (1, 7, 6, 19)
]

def keysAtPart17 : Array (Key) := #[
  (1, 7, 6, 20),
  (1, 7, 10, 11),
  (1, 7, 10, 14),
  (1, 7, 10, 17),
  (1, 7, 10, 19),
  (1, 7, 11, 12),
  (1, 7, 11, 16),
  (1, 7, 11, 18),
  (1, 7, 11, 20),
  (1, 7, 12, 14),
  (1, 7, 12, 17),
  (1, 7, 12, 19),
  (1, 7, 13, 19),
  (1, 7, 14, 16),
  (1, 7, 14, 18),
  (1, 7, 14, 20),
  (1, 7, 16, 17),
  (1, 7, 16, 19),
  (1, 7, 17, 18),
  (1, 7, 17, 20)
]

def keysAtPart18 : Array (Key) := #[
  (1, 7, 18, 19),
  (1, 7, 19, 20),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 10),
  (1, 8, 0, 13),
  (1, 8, 0, 14),
  (1, 8, 0, 15),
  (1, 8, 0, 17),
  (1, 8, 0, 19),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 6),
  (1, 8, 1, 12),
  (1, 8, 1, 16),
  (1, 8, 1, 20),
  (1, 8, 2, 3),
  (1, 8, 2, 5)
]

def keysAtPart19 : Array (Key) := #[
  (1, 8, 2, 7),
  (1, 8, 2, 10),
  (1, 8, 2, 13),
  (1, 8, 2, 14),
  (1, 8, 2, 15),
  (1, 8, 2, 17),
  (1, 8, 2, 19),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 12),
  (1, 8, 3, 16),
  (1, 8, 3, 20),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 4, 14),
  (1, 8, 4, 15),
  (1, 8, 4, 17),
  (1, 8, 4, 19),
  (1, 8, 4, 20)
]

def keysAtPart20 : Array (Key) := #[
  (1, 8, 5, 6),
  (1, 8, 5, 12),
  (1, 8, 5, 16),
  (1, 8, 5, 20),
  (1, 8, 6, 7),
  (1, 8, 6, 10),
  (1, 8, 6, 13),
  (1, 8, 6, 14),
  (1, 8, 6, 15),
  (1, 8, 6, 17),
  (1, 8, 6, 19),
  (1, 8, 7, 12),
  (1, 8, 7, 16),
  (1, 8, 7, 20),
  (1, 8, 10, 12),
  (1, 8, 10, 16),
  (1, 8, 10, 20),
  (1, 8, 11, 12),
  (1, 8, 11, 13),
  (1, 8, 12, 14)
]

def keysAtPart21 : Array (Key) := #[
  (1, 8, 12, 15),
  (1, 8, 12, 17),
  (1, 8, 12, 19),
  (1, 8, 12, 20),
  (1, 8, 13, 16),
  (1, 8, 13, 20),
  (1, 8, 14, 16),
  (1, 8, 14, 20),
  (1, 8, 15, 16),
  (1, 8, 15, 20),
  (1, 8, 16, 17),
  (1, 8, 16, 19),
  (1, 8, 17, 20),
  (1, 8, 19, 20),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 13),
  (1, 10, 2, 14)
]

def keysAtPart22 : Array (Key) := #[
  (1, 10, 2, 15),
  (1, 10, 2, 20),
  (1, 10, 3, 7),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 15),
  (1, 10, 3, 16),
  (1, 10, 3, 19),
  (1, 10, 3, 20),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 20),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 16)
]

def keysAtPart23 : Array (Key) := #[
  (1, 10, 5, 19),
  (1, 10, 5, 20),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 7, 19),
  (1, 10, 7, 20),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 16),
  (1, 10, 9, 19),
  (1, 10, 9, 20)
]

def keysAtPart24 : Array (Key) := #[
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 15),
  (1, 10, 11, 16),
  (1, 10, 11, 19),
  (1, 10, 11, 20),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 12, 16),
  (1, 10, 12, 20),
  (1, 10, 13, 14),
  (1, 10, 13, 15),
  (1, 10, 13, 16),
  (1, 10, 13, 17),
  (1, 10, 13, 19),
  (1, 10, 13, 20),
  (1, 10, 14, 15),
  (1, 10, 14, 16),
  (1, 10, 14, 19)
]

def keysAtPart25 : Array (Key) := #[
  (1, 10, 14, 20),
  (1, 10, 15, 16),
  (1, 10, 15, 19),
  (1, 10, 15, 20),
  (1, 10, 16, 17),
  (1, 10, 16, 19),
  (1, 10, 17, 20),
  (1, 10, 19, 20),
  (1, 14, 0, 4),
  (1, 14, 0, 5),
  (1, 14, 0, 6),
  (1, 14, 0, 7),
  (1, 14, 0, 8),
  (1, 14, 0, 10),
  (1, 14, 0, 11),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 0, 15),
  (1, 14, 0, 16),
  (1, 14, 0, 17)
]

def keysAtPart26 : Array (Key) := #[
  (1, 14, 0, 18),
  (1, 14, 0, 19),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 4, 12),
  (1, 14, 4, 13),
  (1, 14, 4, 16),
  (1, 14, 4, 17),
  (1, 14, 4, 19),
  (1, 14, 4, 20),
  (1, 14, 5, 7),
  (1, 14, 5, 9),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 5, 15),
  (1, 14, 5, 16),
  (1, 14, 5, 20),
  (1, 14, 6, 7),
  (1, 14, 6, 9)
]

def keysAtPart27 : Array (Key) := #[
  (1, 14, 6, 11),
  (1, 14, 6, 12),
  (1, 14, 6, 13),
  (1, 14, 6, 16),
  (1, 14, 6, 19),
  (1, 14, 6, 20),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 7, 15),
  (1, 14, 7, 17),
  (1, 14, 7, 18),
  (1, 14, 7, 19),
  (1, 14, 8, 9),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 13),
  (1, 14, 8, 16),
  (1, 14, 8, 19)
]

def keysAtPart28 : Array (Key) := #[
  (1, 14, 8, 20),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 9, 15),
  (1, 14, 9, 16),
  (1, 14, 9, 17),
  (1, 14, 9, 18),
  (1, 14, 9, 19),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 10, 16),
  (1, 14, 10, 19),
  (1, 14, 10, 20),
  (1, 14, 11, 12),
  (1, 14, 11, 13),
  (1, 14, 11, 17),
  (1, 14, 11, 18),
  (1, 14, 11, 19)
]

def keysAtPart29 : Array (Key) := #[
  (1, 14, 11, 20),
  (1, 14, 12, 13),
  (1, 14, 12, 15),
  (1, 14, 12, 16),
  (1, 14, 12, 18),
  (1, 14, 12, 20),
  (1, 14, 13, 15),
  (1, 14, 13, 16),
  (1, 14, 13, 17),
  (1, 14, 13, 18),
  (1, 14, 15, 16),
  (1, 14, 15, 17),
  (1, 14, 15, 19),
  (1, 14, 16, 17),
  (1, 14, 16, 18),
  (1, 14, 16, 19),
  (1, 14, 17, 20),
  (1, 14, 18, 19),
  (1, 14, 18, 20),
  (1, 14, 19, 20)
]

def keysAtPart30 : Array (Key) := #[
  (1, 15, 0, 1),
  (1, 15, 0, 6),
  (1, 15, 0, 7),
  (1, 15, 0, 8),
  (1, 15, 0, 9),
  (1, 15, 0, 10),
  (1, 15, 0, 11),
  (1, 15, 0, 14),
  (1, 15, 0, 16),
  (1, 15, 0, 17),
  (1, 15, 0, 18),
  (1, 15, 0, 19),
  (1, 15, 0, 20),
  (1, 15, 1, 2),
  (1, 15, 1, 7),
  (1, 15, 1, 9),
  (1, 15, 1, 12),
  (1, 15, 1, 13),
  (1, 15, 1, 17),
  (1, 15, 2, 6)
]

def keysAtPart31 : Array (Key) := #[
  (1, 15, 2, 7),
  (1, 15, 2, 8),
  (1, 15, 2, 9),
  (1, 15, 2, 10),
  (1, 15, 2, 11),
  (1, 15, 2, 13),
  (1, 15, 2, 14),
  (1, 15, 2, 16),
  (1, 15, 2, 17),
  (1, 15, 2, 18),
  (1, 15, 2, 19),
  (1, 15, 2, 20),
  (1, 15, 6, 7),
  (1, 15, 6, 9),
  (1, 15, 6, 12),
  (1, 15, 6, 16),
  (1, 15, 6, 20),
  (1, 15, 7, 8),
  (1, 15, 7, 9),
  (1, 15, 7, 10)
]

def keysAtPart32 : Array (Key) := #[
  (1, 15, 7, 11),
  (1, 15, 7, 14),
  (1, 15, 7, 16),
  (1, 15, 7, 17),
  (1, 15, 7, 18),
  (1, 15, 7, 19),
  (1, 15, 7, 20),
  (1, 15, 8, 9),
  (1, 15, 8, 12),
  (1, 15, 8, 16),
  (1, 15, 8, 20),
  (1, 15, 9, 10),
  (1, 15, 9, 11),
  (1, 15, 9, 12),
  (1, 15, 9, 14),
  (1, 15, 9, 16),
  (1, 15, 9, 17),
  (1, 15, 9, 18),
  (1, 15, 9, 19),
  (1, 15, 9, 20)
]

def keysAtPart33 : Array (Key) := #[
  (1, 15, 11, 12),
  (1, 15, 11, 16),
  (1, 15, 11, 20),
  (1, 15, 12, 13),
  (1, 15, 12, 16),
  (1, 15, 12, 17),
  (1, 15, 12, 19),
  (1, 15, 12, 20),
  (1, 15, 13, 16),
  (1, 15, 13, 20),
  (1, 15, 16, 17),
  (1, 15, 16, 19),
  (1, 15, 17, 20),
  (1, 15, 19, 20),
  (1, 17, 0, 1),
  (1, 17, 0, 3),
  (1, 17, 0, 8),
  (1, 17, 0, 10),
  (1, 17, 0, 12),
  (1, 17, 0, 13)
]

def keysAtPart34 : Array (Key) := #[
  (1, 17, 0, 14),
  (1, 17, 0, 15),
  (1, 17, 0, 16),
  (1, 17, 0, 18),
  (1, 17, 1, 2),
  (1, 17, 1, 4),
  (1, 17, 1, 8),
  (1, 17, 1, 9),
  (1, 17, 1, 12),
  (1, 17, 1, 18),
  (1, 17, 2, 3),
  (1, 17, 2, 8),
  (1, 17, 2, 10),
  (1, 17, 2, 12),
  (1, 17, 2, 13),
  (1, 17, 2, 14),
  (1, 17, 2, 15),
  (1, 17, 2, 16),
  (1, 17, 2, 18),
  (1, 17, 3, 4)
]

def keysAtPart35 : Array (Key) := #[
  (1, 17, 3, 9),
  (1, 17, 4, 8),
  (1, 17, 4, 10),
  (1, 17, 4, 12),
  (1, 17, 4, 13),
  (1, 17, 4, 14),
  (1, 17, 4, 15),
  (1, 17, 4, 16),
  (1, 17, 4, 18),
  (1, 17, 8, 9),
  (1, 17, 8, 13),
  (1, 17, 8, 14),
  (1, 17, 8, 15),
  (1, 17, 8, 16),
  (1, 17, 8, 20),
  (1, 17, 9, 10),
  (1, 17, 9, 12),
  (1, 17, 9, 13),
  (1, 17, 9, 14),
  (1, 17, 9, 15)
]

def keysAtPart36 : Array (Key) := #[
  (1, 17, 9, 16),
  (1, 17, 9, 18),
  (1, 17, 11, 12),
  (1, 17, 12, 13),
  (1, 17, 12, 14),
  (1, 17, 12, 15),
  (1, 17, 12, 16),
  (1, 17, 12, 18),
  (1, 17, 12, 20),
  (1, 17, 13, 18),
  (1, 17, 13, 19),
  (1, 17, 14, 18),
  (1, 17, 15, 18),
  (1, 17, 16, 18),
  (1, 17, 16, 19),
  (1, 17, 18, 20),
  (1, 17, 19, 20),
  (2, 1406298, 0, 0),
  (2, 1137301, 0, 0),
  (2, 1129045, 0, 0)
]

def keysAtPart37 : Array (Key) := #[
  (2, 78165, 0, 0),
  (2, 337236, 0, 0),
  (2, 1159819, 0, 0),
  (2, 1288949, 0, 0),
  (2, 339274, 0, 0),
  (2, 1385802, 0, 0),
  (2, 1256117, 0, 0),
  (2, 1174187, 0, 0),
  (2, 1151669, 0, 0),
  (2, 96343, 0, 0),
  (2, 1427370, 0, 0),
  (2, 1422506, 0, 0),
  (2, 1381205, 0, 0),
  (2, 1380949, 0, 0),
  (2, 1116501, 0, 0),
  (2, 1132629, 0, 0),
  (2, 1159851, 0, 0),
  (2, 1118901, 0, 0),
  (2, 1250021, 0, 0),
  (2, 1137285, 0, 0)
]

def keysAtPart38 : Array (Key) := #[
  (2, 1172586, 0, 0),
  (2, 1377600, 0, 0),
  (2, 493040, 0, 0),
  (2, 1129093, 0, 0),
  (2, 237816, 0, 0),
  (2, 65632, 0, 0),
  (2, 1509360, 0, 0),
  (2, 495100, 0, 0),
  (2, 1292973, 0, 0),
  (2, 390602, 0, 0),
  (2, 1127125, 0, 0),
  (2, 1426762, 0, 0),
  (2, 1157821, 0, 0),
  (2, 1133187, 0, 0),
  (2, 1550328, 0, 0),
  (2, 1159821, 0, 0),
  (2, 1136821, 0, 0),
  (2, 1305642, 0, 0),
  (2, 1282293, 0, 0),
  (2, 1428818, 0, 0)
]

def keysAtPart39 : Array (Key) := #[
  (2, 1125077, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 400 then (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)))))) else (if i < 600 then (if i < 500 then (if i < 440 then (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)))) else (if i < 540 then (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0)) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))))) else (if i < 700 then (if i < 640 then (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0)))) else (if i < 740 then (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else keysAtPart36[i-720]?.getD (3,0,0,0)) else (if i < 760 then keysAtPart37[i-740]?.getD (3,0,0,0) else (if i < 780 then keysAtPart38[i-760]?.getD (3,0,0,0) else keysAtPart39[i-780]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(477, 439), (489, 445), (493, 447), (498, 449), (767, 0)],
  [(767, 446), (446, 427), (457, 431), (466, 435), (481, 443), (494, 455), (741, 0)],
  [(781, 453), (782, 444), (445, 427), (456, 431), (465, 435), (480, 443), (486, 447), (747, 0)],
  [(600, 631), (613, 635), (746, 0)],
  [(784, 633), (775, 642), (601, 631), (619, 635), (746, 0)],
  [(606, 631), (624, 635), (640, 645), (652, 649), (660, 655), (661, 663), (662, 671), (757, 0)],
  [(443, 439), (445, 445), (446, 447), (447, 449), (450, 459), (451, 461), (767, 0)],
  [(783, 458), (470, 435), (484, 443), (505, 453), (773, 0)],
  [(787, 427), (788, 460), (441, 425), (454, 429), (461, 431), (471, 435), (485, 443), (496, 447), (506, 455), (507, 459), (761, 0)],
  [(789, 450), (468, 435), (482, 443), (501, 453), (503, 461), (773, 0)],
  [(787, 427), (790, 438), (437, 425), (472, 443), (474, 447), (476, 451), (478, 459), (766, 0)],
  [(787, 427), (791, 448), (458, 431), (467, 435), (475, 439), (491, 447), (497, 451), (498, 453), (500, 461), (756, 0)],
  [(508, 597), (509, 599), (510, 601), (512, 605), (513, 609), (514, 611), (519, 623), (520, 625), (521, 627), (792, 444), (473, 439), (487, 449), (488, 451), (490, 461), (788, 0)],
  [(445, 427), (456, 431), (465, 435), (473, 439), (480, 443), (486, 447), (487, 449), (488, 451), (489, 453), (490, 461), (747, 0)],
  [(794, 445), (756, 452), (483, 443), (504, 455), (505, 459), (741, 0)],
  [(601, 631), (619, 635), (632, 645), (633, 649), (634, 655), (635, 663), (636, 671), (757, 0)],
  [(794, 445), (796, 643), (603, 647), (605, 651), (610, 667), (766, 0)],
  [(603, 631), (621, 635), (637, 645), (647, 649), (648, 655), (649, 663), (650, 671), (757, 0)],
  [(434, 427), (435, 431), (436, 435), (437, 439), (438, 447), (439, 449), (440, 451), (441, 461), (795, 0)],
  [(794, 445), (796, 643), (798, 647), (799, 425), (623, 651), (629, 667), (766, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(786, 653), (799, 425), (464, 443), (470, 459), (797, 631), (800, 635), (746, 656), (757, 654), (663, 0)],
  [(786, 653), (799, 425), (801, 435), (795, 430), (455, 443), (460, 459), (797, 631), (800, 635), (746, 656), (757, 654), (663, 0)],
  [(786, 653), (757, 654), (746, 656), (663, 0)],
  [(786, 653), (798, 647), (509, 589), (532, 607), (533, 613), (534, 615), (537, 629), (785, 0)],
  [(794, 445), (523, 597), (539, 601), (554, 605), (561, 609), (562, 611), (566, 623), (567, 625), (568, 627), (790, 0)],
  [(786, 653), (794, 445), (796, 643), (798, 647), (804, 599), (784, 633), (793, 589), (805, 607), (775, 628), (530, 597), (545, 601), (560, 605), (574, 609), (580, 611), (596, 623), (598, 625), (599, 627), (790, 0)],
  [(804, 599), (806, 612), (515, 589), (525, 597), (563, 607), (575, 611), (585, 629), (772, 0)],
  [(794, 445), (804, 599), (807, 614), (526, 597), (542, 601), (557, 605), (571, 609), (576, 611), (588, 623), (589, 625), (767, 0)],
  [(808, 602), (522, 597), (531, 599), (538, 601), (546, 605), (547, 609), (548, 613), (549, 615), (551, 623), (552, 625), (553, 627), (773, 0)],
  [(752, 334), (751, 332), (361, 0)],
  [(794, 445), (799, 425), (739, 254), (749, 292), (224, 0)],
  [(203, 253), (225, 257), (229, 261), (231, 271), (232, 275), (233, 277), (235, 287), (236, 289), (237, 291), (760, 0)],
  [(202, 255), (203, 259), (204, 263), (205, 273), (206, 281), (207, 283), (208, 287), (209, 289), (210, 291), (739, 0)],
  [(145, 171), (159, 175), (171, 185), (180, 189), (188, 195), (192, 199), (195, 203), (196, 205), (197, 207), (738, 0)],
  [(813, 253), (814, 201), (214, 255), (226, 257), (230, 259), (238, 261), (241, 271), (242, 273), (243, 275), (244, 277), (245, 279), (246, 281), (247, 283), (248, 287), (249, 289), (250, 291), (251, 293), (765, 0)],
  [(815, 263), (739, 280), (253, 271), (268, 277), (273, 279), (755, 0)],
  [(147, 171), (161, 175), (173, 185), (182, 189), (190, 195), (194, 199), (199, 203), (200, 205), (201, 207), (738, 0)],
  [(813, 253), (814, 201), (817, 209), (227, 257), (239, 261), (257, 275), (760, 0)],
  [(815, 263), (217, 255), (232, 259), (257, 273), (263, 281), (264, 283), (265, 287), (266, 289), (267, 291), (739, 0)],
  [(813, 253), (814, 201), (817, 209), (819, 275), (211, 257), (213, 261), (760, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(813, 253), (814, 201), (817, 209), (819, 275), (820, 255), (812, 259), (816, 282), (228, 257), (240, 261), (760, 0)],
  [(815, 263), (218, 255), (233, 259), (258, 273), (268, 281), (269, 283), (270, 287), (271, 289), (272, 291), (739, 0)],
  [(450, 427), (460, 431), (470, 435), (478, 439), (495, 447), (499, 449), (502, 451), (507, 461), (795, 0)],
  [(142, 171), (168, 207), (738, 0)],
  [(143, 171), (178, 207), (738, 0)],
  [(814, 201), (817, 209), (822, 277), (812, 259), (821, 270), (215, 255), (254, 283), (816, 0)],
  [(815, 263), (223, 255), (237, 259), (256, 271), (262, 273), (278, 281), (281, 283), (283, 285), (286, 289), (287, 293), (750, 0)],
  [(815, 263), (221, 255), (235, 259), (255, 271), (260, 273), (276, 281), (279, 283), (282, 285), (284, 289), (285, 293), (750, 0)],
  [(794, 445), (447, 427), (458, 431), (467, 435), (475, 439), (491, 447), (497, 451), (498, 453), (500, 461), (756, 0)],
  [(829, 449), (444, 427), (455, 431), (464, 435), (472, 439), (481, 447), (482, 451), (485, 461), (795, 0)],
  [(786, 653), (794, 445), (796, 643), (798, 647), (620, 635), (639, 651), (641, 659), (643, 665), (644, 667), (645, 669), (742, 0)],
  [(611, 631), (630, 635), (645, 645), (658, 649), (666, 655), (671, 663), (673, 671), (757, 0)],
  [(786, 653), (794, 445), (796, 643), (798, 647), (832, 669), (651, 651), (654, 659), (657, 667), (742, 0)],
  [(786, 653), (288, 297), (289, 301), (290, 307), (291, 315), (294, 321), (296, 325), (297, 329), (298, 331), (299, 333), (776, 0)],
  [(291, 295), (310, 299), (323, 303), (332, 307), (341, 317), (342, 323), (343, 329), (344, 333), (751, 0)],
  [(751, 332), (810, 326), (357, 0)],
  [(288, 295), (301, 299), (302, 303), (303, 307), (304, 317), (305, 323), (306, 329), (307, 333), (751, 0)],
  [(786, 653), (835, 315), (837, 297), (757, 648), (776, 658), (654, 0)],
  [(838, 654), (653, 649), (665, 665), (803, 0)],
  [(57, 129), (60, 147), (63, 155), (67, 167), (779, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(65, 127), (82, 131), (92, 137), (105, 141), (115, 145), (122, 151), (128, 159), (130, 167), (748, 0)],
  [(841, 161), (779, 128), (71, 145), (72, 153), (743, 0)],
  [(841, 161), (113, 145), (125, 153), (743, 0)],
  [(841, 161), (748, 150), (743, 152), (120, 0)],
  [(508, 597), (510, 601), (512, 605), (513, 609), (520, 625), (787, 0)],
  [(794, 445), (823, 459), (829, 449), (443, 439), (446, 447), (451, 461), (845, 589), (805, 607), (768, 628), (530, 597), (545, 601), (560, 605), (574, 609), (598, 625), (767, 0)],
  [(829, 449), (830, 443), (524, 597), (540, 601), (555, 605), (569, 609), (578, 625), (773, 0)],
  [(829, 449), (830, 443), (442, 435), (443, 439), (449, 453), (847, 611), (846, 620), (527, 597), (543, 601), (558, 605), (572, 609), (594, 625), (773, 0)],
  [(843, 155), (844, 144), (842, 146), (110, 0)],
  [(517, 589), (564, 607), (849, 140), (70, 129), (100, 147), (103, 155), (779, 0)],
  [(848, 626), (579, 611), (595, 621), (846, 0)],
  [(829, 449), (830, 443), (442, 435), (443, 439), (449, 453), (851, 602), (522, 597), (538, 601), (546, 605), (547, 609), (552, 625), (553, 627), (773, 0)],
  [(515, 589), (525, 597), (533, 599), (548, 603), (563, 607), (575, 611), (581, 615), (582, 619), (583, 621), (585, 629), (772, 0)],
  [(794, 445), (823, 459), (829, 449), (443, 439), (446, 447), (448, 451), (853, 613), (852, 614), (526, 597), (542, 601), (549, 603), (557, 605), (571, 609), (576, 611), (587, 621), (589, 625), (767, 0)],
  [(854, 622), (519, 589), (528, 597), (551, 603), (566, 607), (577, 611), (588, 615), (593, 621), (596, 629), (772, 0)],
  [(786, 653), (796, 643), (798, 647), (832, 669), (600, 633), (605, 651), (607, 659), (609, 665), (610, 667), (775, 0)],
  [(786, 653), (832, 669), (600, 631), (613, 635), (614, 645), (615, 649), (616, 655), (617, 657), (618, 665), (771, 0)],
  [(786, 653), (796, 643), (798, 647), (832, 669), (857, 633), (509, 589), (532, 607), (533, 613), (534, 615), (537, 629), (803, 634), (623, 651), (626, 659), (629, 667), (775, 0)],
  [(786, 653), (796, 643), (798, 647), (832, 669), (857, 633), (509, 589), (532, 607), (537, 629), (856, 631), (858, 648), (651, 651), (654, 659), (657, 667), (775, 0)],
  [(786, 653), (832, 669), (608, 631), (627, 635), (642, 645), (655, 649), (664, 655), (668, 657), (670, 665), (771, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(786, 653), (832, 669), (612, 631), (631, 635), (646, 645), (659, 649), (667, 655), (669, 657), (672, 665), (771, 0)],
  [(794, 445), (796, 643), (798, 647), (799, 425), (823, 459), (829, 449), (830, 443), (860, 663), (861, 671), (443, 427), (474, 447), (476, 451), (766, 0)],
  [(829, 449), (830, 443), (468, 435), (476, 439), (501, 453), (503, 461), (773, 0)],
  [(794, 445), (796, 643), (798, 647), (799, 425), (823, 459), (829, 449), (830, 443), (860, 663), (861, 671), (855, 427), (863, 451), (862, 439), (766, 446), (457, 431), (466, 435), (494, 455), (741, 0)],
  [(794, 445), (796, 643), (798, 647), (799, 425), (823, 459), (829, 449), (830, 443), (860, 663), (861, 671), (527, 597), (536, 599), (543, 601), (558, 605), (572, 609), (583, 613), (587, 615), (590, 619), (593, 623), (594, 625), (595, 627), (863, 451), (864, 460), (451, 427), (496, 447), (766, 0)],
  [(794, 445), (796, 643), (798, 647), (799, 425), (823, 459), (829, 449), (830, 443), (860, 663), (861, 671), (451, 427), (496, 447), (503, 451), (766, 0)],
  [(517, 589), (535, 599), (550, 603), (564, 607), (586, 615), (591, 623), (592, 627), (850, 136), (69, 129), (87, 147), (779, 0)],
  [(841, 161), (67, 127), (84, 131), (94, 137), (107, 141), (117, 145), (119, 149), (124, 151), (127, 155), (131, 165), (745, 0)],
  [(868, 167), (62, 127), (79, 131), (89, 137), (98, 139), (102, 141), (112, 145), (118, 149), (121, 159), (844, 0)],
  [(868, 167), (517, 589), (535, 599), (550, 603), (564, 607), (586, 615), (591, 623), (592, 627), (840, 127), (850, 130), (68, 129), (77, 147), (779, 0)],
  [(841, 161), (868, 167), (64, 127), (81, 131), (91, 137), (104, 141), (114, 145), (121, 151), (126, 155), (129, 165), (744, 0)],
  [(868, 167), (871, 159), (59, 127), (76, 131), (86, 137), (99, 141), (108, 145), (109, 151), (748, 0)],
  [(292, 295), (311, 299), (324, 303), (333, 307), (345, 319), (346, 327), (347, 331), (348, 335), (752, 0)],
  [(873, 317), (752, 334), (355, 323), (359, 329), (810, 0)],
  [(682, 715), (697, 719), (707, 723), (713, 731), (720, 733), (726, 739), (733, 751), (734, 753), (777, 0)],
  [(875, 747), (777, 752), (730, 741), (736, 755), (770, 0)],
  [(297, 295), (316, 299), (328, 303), (337, 307), (350, 319), (356, 327), (358, 331), (874, 0)],
  [(873, 317), (877, 329), (751, 332), (836, 318), (351, 0)],
  [(878, 322), (349, 319), (353, 327), (874, 0)],
  [(860, 663), (861, 671), (877, 329), (308, 301), (309, 307), (313, 321), (315, 325), (317, 331), (318, 333), (839, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(522, 597), (531, 599), (538, 601), (546, 605), (547, 609), (548, 613), (549, 615), (550, 619), (551, 623), (552, 625), (553, 627), (866, 461), (864, 0)],
  [(868, 167), (871, 159), (872, 143), (535, 599), (586, 615), (591, 623), (592, 627), (867, 154), (850, 136), (90, 0)],
  [(835, 315), (837, 297), (841, 161), (868, 167), (871, 159), (873, 317), (517, 589), (535, 599), (564, 607), (586, 615), (591, 623), (592, 627), (882, 162), (869, 151), (93, 137), (106, 141), (778, 0)],
  [(868, 167), (871, 159), (517, 589), (535, 599), (564, 607), (586, 615), (591, 623), (592, 627), (883, 138), (869, 151), (85, 137), (95, 141), (96, 145), (748, 0)],
  [(868, 167), (871, 159), (872, 143), (517, 589), (535, 599), (564, 607), (586, 615), (591, 623), (592, 627), (884, 130), (68, 129), (74, 139), (77, 147), (80, 155), (83, 163), (779, 0)],
  [(835, 315), (837, 297), (841, 161), (868, 167), (871, 159), (873, 317), (517, 589), (535, 599), (564, 607), (586, 615), (591, 623), (592, 627), (885, 148), (869, 151), (78, 131), (88, 137), (97, 139), (101, 141), (778, 0)],
  [(871, 159), (872, 143), (58, 139), (61, 149), (66, 163), (840, 0)],
  [(871, 159), (872, 143), (517, 589), (535, 599), (564, 607), (586, 615), (591, 623), (592, 627), (840, 127), (882, 130), (73, 137), (80, 155), (870, 0)],
  [(868, 167), (871, 159), (66, 127), (83, 131), (93, 137), (106, 141), (116, 145), (123, 151), (748, 0)],
  [(868, 167), (871, 159), (58, 127), (74, 131), (85, 137), (95, 141), (96, 145), (98, 151), (748, 0)],
  [(295, 295), (314, 299), (327, 303), (336, 307), (354, 331), (879, 0)],
  [(873, 317), (877, 329), (891, 323), (289, 295), (308, 299), (320, 303), (321, 307), (322, 333), (751, 0)],
  [(873, 317), (877, 329), (891, 323), (294, 295), (313, 299), (326, 303), (335, 307), (352, 333), (751, 0)],
  [(891, 323), (299, 295), (318, 299), (330, 303), (339, 307), (360, 331), (878, 0)],
  [(46, 113), (48, 117), (737, 0)],
  [(814, 201), (817, 209), (895, 115), (758, 112), (759, 118), (47, 0)],
  [(37, 105), (54, 123), (896, 0)],
  [(814, 201), (817, 209), (1, 87), (17, 101), (18, 105), (19, 107), (20, 111), (21, 113), (22, 115), (23, 121), (24, 123), (758, 0)],
  [(814, 201), (817, 209), (898, 97), (758, 112), (896, 94), (12, 0)],
  [(794, 445), (799, 425), (823, 459), (829, 449), (830, 443), (898, 97), (899, 122), (15, 95), (28, 99), (33, 103), (52, 117), (774, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(16, 95), (56, 123), (759, 0)],
  [(794, 445), (799, 425), (823, 459), (829, 449), (830, 443), (759, 122), (901, 125), (28, 99), (33, 103), (52, 117), (774, 0)],
  [(898, 97), (901, 125), (902, 94), (9, 107), (10, 109), (900, 0)],
  [(835, 315), (837, 297), (873, 317), (891, 323), (894, 333), (8, 95), (26, 99), (36, 117), (764, 0)],
  [(835, 315), (837, 297), (873, 317), (891, 323), (894, 333), (898, 97), (904, 105), (903, 86), (0, 95), (2, 99), (5, 117), (764, 0)],
  [(898, 97), (905, 118), (6, 87), (13, 95), (38, 107), (40, 109), (55, 125), (897, 0)],
  [(835, 315), (837, 297), (873, 317), (891, 323), (894, 333), (898, 97), (906, 100), (7, 95), (25, 99), (31, 117), (32, 119), (764, 0)],
  [(898, 97), (907, 110), (3, 87), (11, 95), (29, 101), (34, 105), (41, 113), (43, 119), (45, 123), (763, 0)],
  [(898, 97), (908, 114), (4, 87), (30, 101), (35, 105), (39, 109), (42, 111), (50, 125), (895, 0)],
  [(835, 315), (837, 297), (873, 317), (891, 323), (894, 333), (139, 169), (154, 173), (167, 183), (177, 187), (186, 193), (198, 203), (898, 97), (909, 120), (14, 95), (27, 99), (44, 111), (49, 115), (51, 117), (53, 119), (764, 0)],
  [(835, 315), (837, 297), (873, 317), (891, 323), (894, 333), (14, 95), (27, 99), (51, 117), (53, 119), (764, 0)],
  [(132, 171), (133, 175), (134, 185), (135, 189), (136, 195), (137, 199), (138, 203), (139, 205), (140, 207), (738, 0)],
  [(144, 171), (158, 175), (170, 185), (179, 189), (183, 195), (184, 199), (185, 203), (186, 205), (187, 207), (738, 0)],
  [(141, 171), (148, 175), (149, 185), (150, 189), (151, 195), (152, 199), (153, 203), (154, 205), (155, 207), (738, 0)],
  [(873, 317), (877, 329), (891, 323), (894, 333), (300, 295), (319, 299), (331, 303), (340, 307), (751, 0)],
  [(873, 317), (877, 329), (891, 323), (894, 333), (293, 295), (312, 299), (325, 303), (334, 307), (751, 0)],
  [(912, 169), (913, 193), (914, 173), (915, 335), (916, 319), (162, 183), (169, 187), (172, 203), (898, 97), (909, 120), (44, 111), (49, 115), (911, 0)],
  [(915, 335), (916, 319), (23, 97), (44, 111), (49, 115), (911, 0)],
  [(156, 175), (162, 185), (163, 189), (164, 195), (165, 199), (166, 203), (167, 205), (824, 0)],
  [(912, 169), (913, 193), (914, 173), (915, 335), (916, 319), (919, 183), (917, 185), (918, 121), (910, 205), (909, 186), (157, 175), (174, 189), (175, 195), (176, 199), (825, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(823, 459), (829, 449), (830, 443), (832, 669), (860, 663), (861, 671), (891, 323), (892, 301), (893, 321), (894, 333), (620, 645), (622, 649), (623, 651), (625, 657), (626, 659), (628, 665), (629, 667), (865, 621), (881, 603), (809, 618), (517, 589), (535, 599), (564, 607), (586, 615), (591, 623), (592, 627), (886, 126), (887, 0)],
  [(829, 449), (830, 443), (522, 597), (531, 599), (538, 601), (546, 605), (547, 609), (548, 613), (549, 615), (550, 619), (551, 623), (552, 625), (553, 627), (773, 0)],
  [(868, 167), (871, 159), (889, 163), (890, 139), (451, 461), (855, 618), (517, 589), (564, 607), (586, 615), (591, 623), (592, 627), (888, 148), (869, 151), (887, 127), (78, 131), (88, 137), (101, 141), (111, 145), (748, 0)],
  [(873, 317), (877, 329), (891, 323), (894, 333), (298, 295), (317, 299), (329, 303), (338, 307), (751, 0)],
  [(786, 653), (796, 643), (798, 647), (832, 669), (857, 633), (860, 663), (861, 671), (509, 589), (531, 603), (532, 607), (533, 613), (534, 615), (535, 619), (536, 621), (537, 629), (859, 644), (639, 651), (641, 659), (644, 667), (775, 0)],
  [(860, 663), (861, 671), (509, 589), (531, 603), (532, 607), (533, 613), (534, 615), (535, 619), (536, 621), (537, 629), (925, 664), (856, 631), (628, 635), (643, 645), (656, 649), (665, 655), (757, 0)],
  [(860, 663), (861, 671), (609, 631), (628, 635), (643, 645), (656, 649), (665, 655), (757, 0)],
  [(835, 315), (837, 297), (841, 161), (868, 167), (871, 159), (872, 143), (873, 317), (889, 163), (890, 139), (891, 323), (892, 301), (893, 321), (894, 333), (924, 331), (926, 599), (869, 151), (887, 127), (778, 140), (70, 129), (100, 147), (101, 149), (103, 155), (779, 0)],
  [(868, 167), (871, 159), (872, 143), (889, 163), (890, 139), (926, 599), (69, 129), (87, 147), (88, 149), (90, 155), (779, 0)],
  [(794, 445), (799, 425), (823, 459), (829, 449), (830, 443), (841, 161), (871, 159), (872, 143), (889, 163), (890, 139), (926, 599), (929, 137), (923, 427), (928, 130), (75, 141), (77, 147), (762, 0)],
  [(565, 607), (595, 627), (930, 0)],
  [(794, 445), (823, 459), (829, 449), (830, 443), (446, 427), (457, 431), (466, 435), (474, 439), (492, 451), (494, 455), (496, 461), (741, 0)],
  [(829, 449), (860, 663), (861, 671), (924, 331), (927, 665), (932, 447), (853, 613), (795, 430), (459, 453), (831, 645), (921, 635), (802, 648), (833, 0)],
  [(926, 599), (853, 613), (933, 426), (449, 453), (923, 602), (922, 0)],
  [(932, 447), (517, 589), (564, 607), (592, 627), (930, 0)],
  [(926, 599), (519, 589), (528, 597), (551, 603), (566, 607), (577, 611), (588, 615), (591, 619), (593, 621), (596, 629), (772, 0)],
  [(794, 445), (823, 459), (829, 449), (926, 599), (932, 447), (936, 623), (931, 621), (805, 607), (930, 626), (529, 597), (544, 601), (559, 605), (573, 609), (579, 611), (597, 625), (767, 0)],
  [(794, 445), (829, 449), (926, 599), (936, 623), (508, 597), (510, 601), (511, 603), (512, 605), (513, 609), (514, 611), (515, 613), (516, 615), (517, 619), (518, 621), (520, 625), (521, 627), (790, 0)],
  [(794, 445), (799, 425), (823, 459), (829, 449), (830, 443), (932, 447), (451, 427), (454, 429), (461, 431), (471, 435), (479, 439), (503, 451), (506, 455), (761, 0)],
  [(936, 623), (939, 461), (938, 589), (935, 619), (937, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(794, 445), (823, 459), (829, 449), (926, 599), (932, 447), (936, 623), (939, 461), (525, 597), (541, 601), (548, 603), (556, 605), (570, 609), (575, 611), (582, 619), (583, 621), (584, 625), (767, 0)],
  [(794, 445), (823, 459), (829, 449), (926, 599), (932, 447), (936, 623), (939, 461), (941, 613), (940, 614), (526, 597), (542, 601), (557, 605), (571, 609), (576, 611), (586, 619), (587, 621), (589, 625), (767, 0)],
  [(815, 263), (819, 275), (827, 291), (828, 287), (366, 337), (381, 341), (394, 345), (405, 349), (414, 361), (415, 369), (416, 377), (753, 0)],
  [(815, 263), (819, 275), (827, 291), (828, 287), (943, 357), (753, 376), (377, 339), (391, 343), (403, 347), (413, 351), (425, 363), (427, 365), (429, 367), (432, 371), (433, 375), (754, 0)],
  [(375, 339), (389, 343), (401, 347), (411, 351), (414, 357), (417, 359), (419, 365), (420, 367), (421, 371), (422, 375), (423, 377), (740, 0)],
  [(945, 361), (740, 358), (754, 362), (418, 0)],
  [(815, 263), (827, 291), (828, 287), (829, 449), (830, 443), (932, 447), (452, 429), (462, 433), (469, 453), (811, 0)],
  [(939, 461), (942, 602), (934, 450), (922, 452), (501, 0)],
  [(794, 445), (799, 425), (815, 263), (827, 291), (828, 287), (829, 449), (830, 443), (932, 447), (212, 259), (215, 271), (216, 273), (219, 281), (220, 283), (222, 289), (224, 293), (947, 435), (948, 438), (453, 429), (463, 433), (477, 453), (749, 0)],
  [(822, 277), (827, 291), (828, 287), (826, 272), (252, 271), (818, 0)],
  [(945, 361), (362, 339), (363, 343), (364, 347), (365, 351), (366, 357), (367, 363), (368, 365), (369, 367), (370, 371), (371, 375), (754, 0)],
  [(945, 361), (949, 255), (951, 337), (386, 341), (398, 345), (410, 349), (431, 369), (944, 0)],
  [(945, 361), (949, 255), (951, 337), (380, 341), (393, 345), (404, 349), (412, 369), (944, 0)],
  [(945, 361), (376, 339), (390, 343), (402, 347), (412, 351), (415, 357), (424, 363), (426, 365), (428, 367), (430, 371), (431, 375), (754, 0)],
  [(815, 263), (827, 291), (828, 287), (945, 361), (949, 255), (951, 337), (954, 369), (372, 341), (373, 345), (374, 349), (739, 288), (944, 278), (274, 0)],
  [(378, 343), (383, 365), (946, 0)],
  [(815, 263), (819, 275), (827, 291), (828, 287), (945, 361), (949, 255), (951, 337), (954, 369), (955, 339), (739, 288), (956, 341), (274, 279), (753, 348), (388, 343), (407, 365), (946, 0)],
  [(815, 263), (822, 277), (827, 291), (828, 287), (949, 255), (234, 259), (253, 271), (259, 273), (273, 279), (275, 283), (277, 289), (755, 0)],
  [(827, 291), (828, 287), (949, 255), (958, 281), (816, 288), (955, 339), (274, 279), (943, 357), (952, 375), (953, 351), (957, 344), (387, 343), (395, 365), (946, 0)],
  [(827, 291), (828, 287), (945, 361), (949, 255), (951, 337), (954, 369), (958, 281), (379, 341), (392, 345), (400, 349), (816, 288), (944, 278), (274, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(827, 291), (828, 287), (945, 361), (949, 255), (951, 337), (954, 369), (958, 281), (385, 341), (397, 345), (409, 349), (816, 288), (944, 278), (274, 0)],
  [(945, 361), (374, 339), (388, 343), (400, 347), (404, 351), (405, 357), (406, 363), (407, 365), (408, 367), (409, 371), (410, 375), (754, 0)],
  [(945, 361), (372, 339), (378, 343), (379, 347), (380, 351), (381, 357), (382, 363), (383, 365), (384, 367), (385, 371), (386, 375), (754, 0)],
  [(827, 291), (828, 287), (945, 361), (949, 255), (951, 337), (954, 369), (958, 281), (962, 349), (963, 341), (959, 376), (816, 288), (399, 345), (274, 279), (944, 0)],
  [(680, 715), (695, 719), (705, 723), (711, 731), (718, 733), (724, 739), (731, 751), (876, 0)],
  [(786, 653), (832, 669), (861, 671), (875, 747), (927, 665), (965, 743), (687, 717), (700, 721), (709, 731), (715, 735), (716, 739), (717, 741), (719, 745), (721, 751), (769, 0)],
  [(674, 715), (684, 719), (685, 723), (686, 731), (687, 733), (688, 739), (689, 751), (876, 0)],
  [(786, 653), (832, 669), (861, 671), (875, 747), (927, 665), (965, 743), (967, 717), (677, 735), (679, 741), (681, 745), (769, 0)],
  [(681, 715), (696, 719), (706, 723), (712, 731), (719, 733), (725, 739), (732, 751), (876, 0)],
  [(786, 653), (832, 669), (861, 671), (875, 747), (927, 665), (965, 743), (967, 717), (969, 745), (690, 721), (692, 735), (694, 741), (769, 0)],
  [(786, 653), (832, 669), (861, 671), (875, 747), (927, 665), (965, 743), (967, 717), (969, 745), (970, 719), (876, 722), (699, 721), (702, 735), (704, 741), (769, 0)],
  [(927, 665), (602, 645), (604, 649), (605, 651), (610, 667), (862, 439), (881, 603), (942, 0)],
  [(927, 665), (620, 645), (622, 649), (623, 651), (629, 667), (862, 439), (881, 603), (942, 0)],
  [(972, 631), (973, 635), (966, 733), (971, 714), (675, 721), (968, 0)],
  [(875, 747), (683, 715), (698, 719), (708, 723), (721, 733), (727, 739), (729, 741), (735, 755), (770, 0)],
  [(875, 747), (678, 715), (693, 719), (703, 723), (716, 733), (722, 737), (723, 741), (728, 755), (780, 0)],
  [(875, 747), (975, 751), (976, 739), (876, 730), (710, 741), (714, 755), (770, 0)],
  [(814, 201), (817, 209), (945, 361), (949, 255), (951, 337), (954, 369), (958, 281), (962, 349), (963, 341), (146, 171), (160, 175), (181, 189), (189, 195), (191, 197), (193, 199), (812, 259), (950, 288), (261, 273), (274, 279), (280, 283), (944, 344), (960, 347), (961, 371), (396, 367), (964, 0)],
  [(860, 663), (861, 671), (924, 331), (972, 631), (973, 635), (978, 203), (638, 645), (653, 655), (654, 659), (880, 299), (834, 295), (920, 0)],
  [(972, 631), (973, 635), (975, 751), (976, 739), (979, 649), (966, 733), (974, 730), (676, 715), (691, 719), (701, 723), (977, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 881 then (if i < 821 then (if i < 801 then hintsAtPart0[i-781]?.getD [] else hintsAtPart1[i-801]?.getD []) else (if i < 841 then hintsAtPart2[i-821]?.getD [] else (if i < 861 then hintsAtPart3[i-841]?.getD [] else hintsAtPart4[i-861]?.getD []))) else (if i < 921 then (if i < 901 then hintsAtPart5[i-881]?.getD [] else hintsAtPart6[i-901]?.getD []) else (if i < 941 then hintsAtPart7[i-921]?.getD [] else (if i < 961 then hintsAtPart8[i-941]?.getD [] else hintsAtPart9[i-961]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (781+i)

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
theorem allSeedsChunk768 : (List.range' 768 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 781) : testSeed i = true := by
  have partition : List.range 781 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 13) := by decide +kernel
  have all : (List.range 781).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736, allSeedsChunk752, allSeedsChunk768]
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
theorem allRupChunk168 : (List.range' 168 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk180 : (List.range' 180 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk192 : (List.range' 192 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 200) : testRup i = true := by
  have partition : List.range 200 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 8) := by decide +kernel
  have all : (List.range 200).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 781 980 allSeeds
  · intro j lo hi
    have check := allRup (j-781) (by omega)
    have e : 781+(j-781) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30656_aux

theorem PEqualNP.Outside.L_lib_30656 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 15], [5, 6], [16, 17], [7, 8], [8, 9], [9, 18], [19, 20], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5], [6, 7, 17], [6, 7], [9, 10], [0, 10, 20], [0, 10]]
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 19 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30656_aux.verified M hM
