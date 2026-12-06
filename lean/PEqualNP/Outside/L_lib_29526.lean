import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29526_aux
def base : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 5], [5, 14], [6, 7], [7, 8], [8, 9], [9, 15], [10, 16], [0, 1], [1, 2, 12], [1, 2], [3, 4], [5, 6], [9, 10], [0, 10]]
def n : ℕ := 17
def s : ℕ := 2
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
  [35, 43],
  [35, 45],
  [35, 47],
  [35, 49],
  [35, 53],
  [35, 55],
  [35, 57],
  [35, 59],
  [35, 61],
  [35, 63],
  [35, 65],
  [35, 67],
  [43, 53],
  [43, 57],
  [43, 59],
  [43, 67],
  [45, 47],
  [45, 53],
  [45, 57],
  [45, 59]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [45, 61],
  [45, 65],
  [45, 67],
  [47, 49],
  [47, 53],
  [47, 57],
  [47, 67],
  [49, 53],
  [49, 57],
  [49, 59],
  [49, 61],
  [49, 65],
  [49, 67],
  [53, 55],
  [53, 57],
  [53, 59],
  [53, 61],
  [53, 63],
  [53, 65],
  [53, 67]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [55, 67],
  [57, 59],
  [57, 61],
  [57, 63],
  [57, 67],
  [59, 61],
  [59, 67],
  [61, 67],
  [63, 67],
  [65, 67],
  [103, 105],
  [103, 107],
  [103, 115],
  [103, 117],
  [103, 119],
  [103, 121],
  [103, 123],
  [103, 127],
  [103, 129],
  [103, 131]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [103, 133],
  [103, 135],
  [105, 107],
  [105, 121],
  [105, 129],
  [105, 135],
  [107, 115],
  [107, 117],
  [107, 119],
  [107, 121],
  [107, 123],
  [107, 125],
  [107, 131],
  [107, 133],
  [107, 135],
  [115, 117],
  [115, 121],
  [115, 125],
  [115, 127],
  [115, 129]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [115, 135],
  [117, 119],
  [117, 121],
  [117, 123],
  [117, 125],
  [117, 127],
  [117, 129],
  [117, 131],
  [117, 133],
  [117, 135],
  [119, 121],
  [119, 125],
  [119, 127],
  [119, 129],
  [119, 135],
  [121, 123],
  [121, 125],
  [121, 127],
  [121, 129],
  [121, 131]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [121, 133],
  [121, 135],
  [123, 125],
  [123, 127],
  [123, 129],
  [123, 135],
  [125, 127],
  [125, 129],
  [125, 131],
  [125, 133],
  [125, 135],
  [127, 131],
  [127, 133],
  [127, 135],
  [129, 131],
  [129, 133],
  [129, 135],
  [131, 135],
  [133, 135],
  [171, 173]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [171, 175],
  [171, 177],
  [171, 179],
  [171, 187],
  [171, 189],
  [171, 191],
  [171, 193],
  [171, 195],
  [171, 197],
  [171, 199],
  [171, 201],
  [171, 203],
  [173, 175],
  [173, 179],
  [173, 189],
  [173, 195],
  [173, 197],
  [173, 199],
  [173, 203],
  [175, 177]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [175, 187],
  [175, 189],
  [175, 191],
  [175, 193],
  [175, 201],
  [175, 203],
  [177, 179],
  [177, 189],
  [177, 195],
  [177, 197],
  [177, 199],
  [177, 203],
  [179, 187],
  [179, 189],
  [179, 191],
  [179, 193],
  [179, 201],
  [179, 203],
  [187, 189],
  [187, 193]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [187, 195],
  [187, 197],
  [187, 199],
  [187, 203],
  [189, 191],
  [189, 193],
  [189, 195],
  [189, 197],
  [189, 199],
  [189, 201],
  [189, 203],
  [191, 195],
  [191, 197],
  [191, 199],
  [191, 203],
  [193, 195],
  [193, 197],
  [193, 199],
  [193, 201],
  [193, 203]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [195, 201],
  [195, 203],
  [197, 201],
  [197, 203],
  [199, 201],
  [199, 203],
  [201, 203],
  [205, 207],
  [205, 211],
  [205, 215],
  [205, 225],
  [205, 235],
  [207, 211],
  [207, 215],
  [207, 223],
  [207, 225],
  [207, 227],
  [207, 229],
  [207, 235],
  [207, 237]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [211, 215],
  [211, 223],
  [211, 225],
  [211, 227],
  [211, 229],
  [211, 235],
  [211, 237],
  [215, 223],
  [215, 225],
  [215, 227],
  [215, 229],
  [215, 235],
  [215, 237],
  [223, 225],
  [223, 235],
  [225, 227],
  [225, 229],
  [225, 235],
  [225, 237],
  [227, 235]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [229, 235],
  [235, 237],
  [239, 241],
  [239, 245],
  [239, 249],
  [239, 251],
  [239, 259],
  [239, 269],
  [239, 271],
  [241, 247],
  [241, 251],
  [241, 259],
  [241, 261],
  [241, 263],
  [241, 265],
  [241, 267],
  [241, 269],
  [241, 271],
  [245, 247],
  [245, 251]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [245, 261],
  [245, 263],
  [245, 265],
  [245, 267],
  [245, 271],
  [247, 249],
  [247, 259],
  [247, 269],
  [247, 271],
  [249, 251],
  [249, 259],
  [249, 261],
  [249, 263],
  [249, 265],
  [249, 267],
  [249, 271],
  [251, 259],
  [251, 263],
  [251, 269],
  [251, 271]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [259, 261],
  [259, 263],
  [259, 265],
  [259, 267],
  [259, 269],
  [259, 271],
  [261, 269],
  [261, 271],
  [263, 269],
  [263, 271],
  [265, 269],
  [267, 269],
  [267, 271],
  [269, 271],
  [307, 309],
  [307, 313],
  [307, 317],
  [307, 323],
  [307, 337],
  [309, 311]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [309, 313],
  [309, 315],
  [309, 319],
  [309, 323],
  [309, 329],
  [309, 331],
  [309, 333],
  [309, 335],
  [309, 337],
  [311, 313],
  [311, 317],
  [311, 323],
  [311, 337],
  [313, 315],
  [313, 319],
  [313, 323],
  [313, 329],
  [313, 331],
  [313, 333],
  [313, 335]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [313, 337],
  [315, 317],
  [315, 323],
  [315, 337],
  [317, 319],
  [317, 323],
  [317, 329],
  [317, 331],
  [317, 333],
  [317, 335],
  [317, 337],
  [319, 323],
  [319, 337],
  [323, 329],
  [323, 331],
  [323, 333],
  [323, 335],
  [329, 337],
  [331, 337],
  [333, 337]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [335, 337],
  [345, 347],
  [345, 351],
  [345, 355],
  [345, 357],
  [345, 359],
  [345, 363],
  [345, 373],
  [347, 351],
  [347, 353],
  [347, 357],
  [347, 359],
  [347, 363],
  [347, 373],
  [351, 359],
  [351, 363],
  [351, 365],
  [351, 367],
  [351, 373],
  [355, 357]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [355, 359],
  [355, 363],
  [355, 365],
  [355, 367],
  [355, 373],
  [357, 359],
  [357, 363],
  [357, 365],
  [357, 373],
  [359, 363],
  [359, 365],
  [359, 367],
  [359, 371],
  [363, 365],
  [363, 373],
  [365, 373],
  [367, 373],
  [371, 373],
  [409, 417],
  [409, 421]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [409, 435],
  [409, 437],
  [415, 417],
  [415, 419],
  [415, 421],
  [415, 423],
  [415, 427],
  [415, 429],
  [415, 431],
  [415, 435],
  [415, 437],
  [415, 439],
  [415, 441],
  [417, 419],
  [417, 423],
  [417, 427],
  [417, 429],
  [417, 431],
  [417, 439],
  [417, 441]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [419, 421],
  [419, 423],
  [419, 429],
  [419, 431],
  [419, 435],
  [419, 437],
  [419, 439],
  [421, 423],
  [421, 427],
  [421, 429],
  [421, 431],
  [421, 439],
  [421, 441],
  [423, 429],
  [423, 431],
  [423, 435],
  [423, 437],
  [423, 439],
  [427, 429],
  [427, 431]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [427, 435],
  [427, 437],
  [427, 439],
  [429, 431],
  [429, 435],
  [429, 437],
  [429, 441],
  [431, 435],
  [431, 437],
  [431, 439],
  [431, 441],
  [435, 439],
  [435, 441],
  [437, 439],
  [437, 441],
  [439, 441],
  [511, 519],
  [511, 523],
  [511, 527],
  [511, 539]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [513, 519],
  [513, 523],
  [513, 527],
  [513, 539],
  [513, 543],
  [515, 519],
  [515, 523],
  [515, 527],
  [515, 539],
  [517, 519],
  [517, 523],
  [517, 527],
  [517, 539],
  [517, 543],
  [519, 521],
  [519, 525],
  [519, 533],
  [519, 535],
  [519, 537],
  [519, 543]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [521, 523],
  [521, 527],
  [521, 539],
  [521, 543],
  [523, 525],
  [523, 533],
  [523, 535],
  [523, 537],
  [523, 543],
  [525, 527],
  [525, 539],
  [525, 543],
  [527, 533],
  [527, 535],
  [527, 537],
  [527, 543],
  [533, 539],
  [535, 539],
  [535, 543],
  [537, 539]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [539, 543],
  [547, 549],
  [547, 551],
  [547, 553],
  [547, 557],
  [547, 561],
  [547, 567],
  [547, 569],
  [547, 571],
  [547, 573],
  [547, 575],
  [549, 553],
  [549, 557],
  [549, 561],
  [549, 569],
  [549, 571],
  [549, 573],
  [549, 575],
  [551, 553],
  [551, 557]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [551, 561],
  [551, 569],
  [551, 571],
  [551, 573],
  [551, 575],
  [553, 555],
  [553, 559],
  [553, 561],
  [553, 567],
  [553, 569],
  [553, 571],
  [553, 575],
  [555, 557],
  [555, 561],
  [555, 571],
  [555, 573],
  [555, 575],
  [557, 559],
  [557, 561],
  [557, 567]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [557, 569],
  [557, 571],
  [557, 575],
  [559, 561],
  [559, 571],
  [559, 573],
  [559, 575],
  [561, 567],
  [561, 569],
  [561, 571],
  [561, 573],
  [567, 569],
  [567, 571],
  [567, 573],
  [567, 575],
  [569, 571],
  [569, 573],
  [569, 575],
  [571, 573],
  [571, 575]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [573, 575],
  [206, 210, 214, 224, 234],
  [414, 418, 422, 426, 430, 440, 552, 556, 560, 568, 570, 572, 574],
  [106, 114, 116, 120, 126, 128, 130, 134, 546, 550, 560, 566, 574],
  [102, 106, 124, 126, 128, 130, 134, 172, 176, 186, 188, 190, 200],
  [102, 106, 114, 116, 120, 124, 128, 130, 134],
  [170, 174, 178, 188, 192, 194, 196, 198, 202],
  [102, 106, 116, 120, 124, 126, 128, 134],
  [170, 174, 178, 188, 192, 194, 196, 198, 308, 312, 316, 322, 336],
  [170, 174, 178, 192, 194, 196, 198, 240, 244, 248, 258, 268, 270],
  [214, 222, 234, 306, 308, 310, 312, 314, 318, 328, 330, 332, 334],
  [106, 114, 126, 128, 130, 204, 206, 210, 222, 224, 226, 234, 236],
  [102, 106, 120, 124, 126, 128, 130, 134, 172, 176, 186, 190, 200],
  [102, 106, 116, 120, 126, 128, 130, 134],
  [210, 214, 222, 306, 308, 310, 314, 318, 328, 330, 332, 334, 336],
  [186, 188, 198, 200, 306, 308, 310, 312, 314, 316, 328, 330, 332],
  [106, 126, 128, 130, 170, 172, 176, 186, 188, 190, 192, 200, 202],
  [42, 46, 58, 60, 62, 204, 206, 214, 222, 224, 226, 234, 236],
  [34, 44, 48, 52, 56, 58, 66],
  [34, 42, 44, 56, 58, 60, 62, 172, 186, 188, 190, 200, 202]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [34, 42, 44, 46, 48, 52, 58, 60, 62, 66],
  [34, 52, 56, 58, 66, 104, 114, 116, 118, 122, 128, 130, 132],
  [204, 206, 210, 214, 222, 226, 236, 346, 350, 354, 356, 358, 362, 372],
  [206, 210, 214, 222, 306, 310, 314, 318, 328, 330, 332, 334, 336],
  [344, 346, 350, 354, 358, 362, 364, 372],
  [344, 346, 350, 354, 358, 362, 372, 408, 414, 418, 422, 426, 430, 440],
  [204, 222, 224, 228, 234, 236, 414, 416, 418, 420, 430, 434, 436],
  [204, 222, 224, 226, 228, 234, 236, 414, 416, 418, 420, 434, 436],
  [204, 210, 214, 222, 224, 228, 234, 236, 416, 420, 430, 434, 436],
  [58, 60, 102, 104, 114, 116, 118, 120, 122, 124, 130, 132, 134],
  [34, 42, 44, 48, 52, 56, 60, 66],
  [34, 56, 58, 66, 104, 114, 116, 118, 120, 122, 128, 130, 132],
  [210, 214, 222, 236, 546, 548, 552, 556, 566, 568, 570, 572, 574],
  [246, 250, 264, 266, 270, 546, 548, 550, 554, 558, 566, 568, 574],
  [238, 246, 250, 258, 260, 262, 264, 266, 268, 270, 414, 418, 422],
  [238, 246, 250, 262, 264, 266, 270, 414, 418, 422, 428, 430, 438],
  [114, 116, 118, 120, 130, 132, 306, 308, 310, 312, 328, 330, 332],
  [204, 214, 222, 228, 236, 414, 416, 420, 428, 430, 434, 436, 438],
  [44, 48, 52, 56, 60, 66, 546, 552, 556, 560, 568, 572, 574],
  [204, 210, 214, 222, 228, 236, 416, 420, 428, 430, 434, 436, 438]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [170, 174, 178, 192, 194, 196, 198, 202, 240, 244, 248, 258, 268],
  [222, 234, 236, 546, 548, 550, 552, 554, 556, 566, 568, 570, 572],
  [174, 178, 192, 196, 198, 238, 240, 244, 248, 258, 262, 268, 270],
  [170, 174, 178, 188, 194, 196, 198, 202],
  [238, 246, 250, 260, 262, 266, 268, 270, 414, 418, 422, 428, 434],
  [238, 246, 250, 260, 262, 266, 270, 414, 418, 422, 428, 434, 438],
  [204, 206, 210, 214, 222, 228, 236, 346, 350, 354, 356, 358, 364, 372],
  [114, 116, 118, 122, 130, 132, 344, 346, 358, 362, 364, 366, 372],
  [246, 250, 258, 266, 270, 344, 346, 350, 354, 362, 364, 366, 370, 518, 522, 526, 538, 542],
  [510, 512, 514, 516, 518, 520, 524, 532, 534, 536, 538, 542],
  [510, 512, 514, 516, 520, 524, 532, 534, 536, 542],
  [206, 210, 214, 222, 224, 228, 512, 516, 520, 524, 526, 534],
  [42, 44, 46, 48, 52, 58, 60, 62, 306, 308, 322, 328, 336],
  [306, 314, 318, 322, 330, 334, 336, 414, 418, 422, 426, 430, 434],
  [102, 106, 124, 126, 128, 130, 172, 176, 186, 188, 190, 200, 202],
  [44, 48, 52, 58, 60, 66, 546, 552, 556, 560, 566, 572, 574],
  [206, 210, 214, 222, 228, 234, 236, 548, 552, 556, 566, 570, 572],
  [206, 210, 214, 222, 224, 236, 512, 516, 520, 524, 526, 542],
  [206, 210, 214, 222, 228, 236, 548, 552, 556, 566, 570, 572, 574],
  [268, 270, 546, 548, 550, 552, 554, 556, 558, 566, 568, 570, 572]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [114, 116, 118, 120, 130, 132, 134, 546, 548, 550, 566, 568, 570],
  [42, 44, 46, 48, 52, 56, 60, 62, 66, 546, 560, 568, 574],
  [414, 418, 422, 426, 428, 440, 512, 514, 516, 520, 524, 542],
  [306, 314, 318, 322, 330, 332, 334, 336, 414, 418, 422, 426, 430],
  [42, 44, 48, 54, 58, 60, 62, 64, 238, 240, 250, 260, 270, 352, 356, 358, 362, 372],
  [119],
  [417, 574, 556, 560, 552, 568, 570, 572],
  [223],
  [415, 204, 214, 210, 416, 228, 236, 430, 434, 436],
  [133],
  [553, 114, 116, 134, 566, 130, 120, 550, 568, 570],
  [547, 552, 560, 556, 422, 426, 430, 418, 568, 570, 440, 414],
  [114, 422, 560, 556, 414, 426, 430, 418, 568, 570, 440, 120, 116, 134, 566, 130, 550],
  [115],
  [128, 106, 116, 120, 130, 102, 134, 546, 550, 560, 566, 574],
  [237],
  [441, 204, 214, 228, 210],
  [421, 440, 414, 560, 430, 556, 568, 570, 120, 116, 134, 566, 130, 550],
  [427, 204, 214, 228, 210],
  [439, 440, 414, 560, 430, 556, 568, 570, 426, 120, 116, 134, 566, 130, 550]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [419, 204, 214, 228, 210],
  [235, 414, 214, 210, 430, 556, 416, 560, 568, 570, 120, 116, 134, 566, 130, 550],
  [205],
  [229],
  [60, 66, 56, 102, 104, 116, 120, 122, 124, 130, 134],
  [66, 56, 102, 104, 116, 120, 122, 124, 130, 134],
  [67, 104, 102, 116, 120, 122, 124, 130, 134],
  [129, 102, 552, 556, 560, 566, 572, 574, 546, 116, 120, 130, 134],
  [102, 546, 552, 556, 560, 566, 572, 574, 116, 120, 130, 134, 550],
  [571, 566, 120, 130, 134, 550, 560, 116],
  [57],
  [574, 546, 60, 46, 42, 62, 44, 48, 52, 560, 66, 116, 128, 120, 130, 134, 106, 566, 126],
  [546, 566, 116, 134, 130, 120, 60, 46, 42, 62, 44, 48, 52, 560, 66, 128, 106, 126],
  [210, 214, 418, 430, 434, 436, 556, 560, 570, 568, 120, 116, 134, 566, 130, 550, 414, 572, 552, 548, 574],
  [215, 106, 130, 128, 126],
  [436, 434, 414, 234, 214, 210, 556, 560, 570, 568, 120, 116, 134, 566, 130, 550, 572, 552, 548, 574],
  [437, 547, 560],
  [414, 430, 547, 560, 234, 214, 210, 120, 116, 134, 566, 130],
  [430, 547, 214, 210, 560, 234, 120, 116, 134, 566, 130],
  [566, 560, 210, 234, 120, 116, 134, 130, 60, 46, 42, 62, 44, 48, 52, 66, 128, 106, 126]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [560, 234, 60, 44, 48, 52, 210, 66, 120, 116, 134, 130, 46, 42, 62, 128, 106, 126],
  [561, 130, 134, 120, 116],
  [215, 420, 434, 416, 418, 414, 436],
  [571, 130, 120, 134, 116],
  [431, 224, 226, 234],
  [418, 414, 572, 560, 570, 574, 568, 556, 552, 224, 226, 434, 234, 436],
  [414, 434, 214, 436, 572, 560, 570, 574, 568, 556, 552, 224, 226, 234],
  [59],
  [47],
  [434, 436, 210, 214, 572, 560, 570, 574, 568, 556, 552, 224, 226, 234],
  [560, 48, 574, 568, 556, 552, 214, 224, 226, 234, 66, 60, 42, 44, 570, 52],
  [48, 52, 552, 570, 556, 568, 574, 224, 226, 234, 66, 60, 42, 44, 214],
  [435, 572, 430, 440, 560, 570, 574, 418, 568, 556, 426, 552],
  [175, 186, 130, 126, 106, 128, 188, 190, 192],
  [186, 188, 130, 126, 106, 128, 190, 192, 196, 198, 238, 240, 244, 248, 258, 262, 268, 270],
  [188, 190, 194, 196, 198, 130, 126, 106, 128, 192, 238, 240, 244, 248, 258, 262, 268, 270],
  [189, 192, 194, 196, 198, 240, 244, 248, 258, 268, 270],
  [192, 194, 196, 198, 240, 244, 248, 258, 268, 270, 130, 126, 106, 128, 238, 262],
  [194, 248, 198, 240, 244, 196, 258, 268, 270, 130, 126, 106, 128, 238, 262],
  [195, 128, 130, 126, 106]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [201],
  [197, 202, 128, 106, 170, 126, 188, 192, 130],
  [202, 126, 128, 106, 170, 130, 188, 192, 198, 194, 174],
  [102, 134, 130, 106, 126, 128, 172, 186, 188, 190, 176],
  [430, 414, 214, 434, 440, 572, 560, 570, 574, 418, 568, 556, 426, 552],
  [66, 234, 116, 120, 210, 134, 130, 128, 106, 126, 122, 104],
  [345, 206, 214, 210, 226],
  [557, 120, 134, 130, 116],
  [227],
  [430, 574, 210, 572, 560, 570, 214, 568, 556, 552],
  [123],
  [102, 106, 130, 120, 134, 128, 116],
  [307, 316, 188, 192, 194, 170, 174, 178, 196, 198, 322, 336],
  [329, 198, 188, 192, 194, 170, 174, 178, 196],
  [309, 336, 194, 170, 174, 178, 196, 198, 322, 210, 206, 188, 192, 60, 48, 52, 42, 62, 44, 214],
  [336, 322, 192, 194, 170, 174, 178, 196, 198, 188, 60, 48, 52, 42, 62, 44, 210, 206, 214],
  [337, 198, 188, 186],
  [203, 186, 188, 194, 196, 60, 48, 52, 42, 62, 44, 210, 206, 214],
  [187, 106, 128, 126, 130],
  [197, 106, 128, 130, 126]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [323, 234, 214],
  [306, 308, 214, 234, 328, 48, 52, 42, 62, 44, 60],
  [261, 198, 192, 194, 170, 174, 178, 196],
  [269, 438, 434, 414, 418, 422, 428],
  [267, 248, 198, 194, 170, 192, 178, 196, 174, 270, 240, 268],
  [245, 266, 270, 260, 268, 238, 250, 414, 418, 422, 428, 434],
  [248, 240, 270, 260, 238, 250, 414, 418, 422, 428, 434, 198, 194, 170, 192, 178, 196, 174, 268],
  [249, 250, 270, 260, 238, 268, 414, 418, 422, 428, 434],
  [107, 66],
  [129, 60],
  [102, 60, 134, 120, 116, 130],
  [199, 128, 130, 126, 106],
  [251, 258, 128, 270, 126, 130, 268, 106, 238, 262],
  [175, 126, 130, 106, 128],
  [67, 190, 188, 202, 172, 186],
  [207, 431],
  [61],
  [239, 189, 198, 194, 196],
  [414, 434, 430, 214, 268, 270, 260, 246, 258, 266, 238, 250, 262, 418, 264],
  [434, 430, 210, 214, 268, 270, 260, 246, 258, 266, 238, 250, 262, 264]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [567, 52, 48, 66, 44],
  [134, 116, 130, 120, 206, 66],
  [211, 62, 42],
  [573, 52, 66, 42, 44, 62, 48],
  [569, 214, 206, 210],
  [547, 214, 206, 210],
  [574, 214, 568, 52, 66, 42, 44, 48, 62, 546],
  [193],
  [130, 190, 170, 186, 202, 188, 176, 172],
  [197],
  [131],
  [575, 234],
  [552, 570, 48, 44, 572, 52, 556, 224, 234, 66, 42, 214],
  [553, 52, 214, 66, 42, 44, 48, 62],
  [569, 48, 44, 214, 52, 42, 224, 234, 66],
  [66, 203, 214, 104, 120, 116],
  [307, 170, 188, 194, 174, 178, 198],
  [435, 314, 322, 306, 332, 334, 336, 318, 330],
  [423, 210, 214, 224, 234],
  [170, 188, 102, 106, 126]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [188, 102, 126, 106],
  [35, 224, 214, 234],
  [251, 126, 106],
  [417, 262, 422, 238, 250, 270, 418, 434, 170, 178, 198, 174, 194, 268],
  [271, 202, 198, 194, 174, 178, 170],
  [117],
  [435, 556, 572, 574, 568, 560, 552, 570],
  [53, 211],
  [211, 104],
  [555, 548, 210, 568, 546, 574, 572, 566, 214],
  [549, 572, 238, 250, 170, 178, 198, 174, 194, 210, 270, 574, 214, 568],
  [434, 246, 270, 238, 260, 250, 266, 262, 210, 214, 268, 258, 264],
  [241, 210, 214],
  [267, 198, 194, 170, 174, 178],
  [265, 202, 198, 194, 174, 178, 170],
  [435, 422, 238, 270, 264, 262, 250, 418, 430, 414, 246, 266],
  [207, 416, 420, 434, 436],
  [559, 572, 430, 568, 574, 422, 418, 414, 426, 440],
  [572, 566, 430, 568, 574, 418, 414, 426, 440, 250, 270, 264, 246, 422, 546, 210, 214, 238, 170, 178, 198, 174, 194],
  [566, 574, 250, 270, 264, 246, 546, 568, 430, 418, 414, 426, 440, 422, 210, 214, 238, 170, 178, 198, 174, 194]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [574, 568, 430, 422, 418, 414, 426, 440, 250, 270, 264, 246, 546, 210, 214, 238, 170, 178, 198, 174, 194],
  [210, 422, 268, 430, 270, 418, 414, 426, 440, 250, 264, 246, 214, 238, 170, 178, 198, 174, 194, 206],
  [422, 414, 418, 268, 430, 270, 250, 264, 246, 238, 170, 178, 198, 174, 194, 262, 240, 248],
  [414, 418, 430, 268, 270, 250, 264, 246, 238, 170, 178, 198, 174, 194, 262, 240, 248],
  [105],
  [415, 214],
  [526, 520, 224, 206, 512, 516, 524, 214],
  [520, 524, 516, 512, 224, 206, 214],
  [351],
  [175],
  [195],
  [173],
  [199],
  [202, 188, 170],
  [313, 214],
  [310, 332, 328, 214, 308, 330, 306, 334, 314, 188, 186],
  [311, 188, 170],
  [316, 312, 308, 188, 170],
  [312, 308, 188, 170],
  [127]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [107],
  [170, 188],
  [188],
  [357],
  [364, 346, 362, 344, 372, 358],
  [346, 358, 362, 344, 372],
  [247],
  [430, 574, 546, 568],
  [431],
  [35, 352, 358, 362, 372],
  [65],
  [539],
  [259],
  [263],
  [268],
  [435],
  [359, 526, 542, 522, 518],
  [519],
  [523],
  [344, 346, 362, 526, 542]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [207, 512, 514, 520, 524, 516, 542],
  [512, 524, 520, 516, 514, 542],
  [67, 352, 358, 372, 362],
  [362, 344, 526, 542],
  [206, 526, 542],
  [429, 207],
  [207],
  [542],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 380 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))))) else (if i < 580 then (if i < 480 then (if i < 420 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])))) else (if i < 680 then (if i < 620 then (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD []) else (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []))) else (if i < 720 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []) else (if i < 740 then rowsAtPart36[i-720]?.getD [] else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 16),
  (1, 1, 5, 6),
  (1, 1, 5, 9),
  (1, 1, 5, 11),
  (1, 1, 5, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 5, 13),
  (1, 1, 5, 15),
  (1, 1, 5, 16),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 16),
  (1, 1, 7, 9),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 15),
  (1, 1, 7, 16),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 9, 16)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 10, 16),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 11, 16),
  (1, 1, 12, 13),
  (1, 1, 12, 16),
  (1, 1, 13, 16),
  (1, 1, 14, 16),
  (1, 1, 15, 16),
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 0, 15),
  (1, 3, 0, 16),
  (1, 3, 1, 2),
  (1, 3, 1, 9),
  (1, 3, 1, 13),
  (1, 3, 1, 16),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 6, 16),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 16),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 16),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 10, 16),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 11, 15),
  (1, 3, 11, 16),
  (1, 3, 12, 14),
  (1, 3, 12, 15),
  (1, 3, 12, 16),
  (1, 3, 13, 14),
  (1, 3, 13, 15),
  (1, 3, 13, 16),
  (1, 3, 14, 16),
  (1, 3, 15, 16),
  (1, 5, 0, 1)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 0, 2),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 0, 16),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 1, 13),
  (1, 5, 1, 14),
  (1, 5, 1, 16),
  (1, 5, 2, 3)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 15),
  (1, 5, 2, 16),
  (1, 5, 3, 4),
  (1, 5, 3, 9),
  (1, 5, 3, 12),
  (1, 5, 3, 13),
  (1, 5, 3, 14),
  (1, 5, 3, 16),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 15),
  (1, 5, 4, 16),
  (1, 5, 8, 9),
  (1, 5, 8, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 8, 16),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 16),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 10, 16),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 11, 14),
  (1, 5, 11, 15),
  (1, 5, 11, 16)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 12, 15),
  (1, 5, 12, 16),
  (1, 5, 13, 15),
  (1, 5, 13, 16),
  (1, 5, 14, 15),
  (1, 5, 14, 16),
  (1, 5, 15, 16),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 10),
  (1, 6, 0, 15),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 15),
  (1, 6, 1, 16)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 3, 5),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 15),
  (1, 6, 5, 16),
  (1, 6, 9, 10),
  (1, 6, 9, 15),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 15),
  (1, 6, 10, 16),
  (1, 6, 11, 15)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 12, 15),
  (1, 6, 15, 16),
  (1, 7, 0, 1),
  (1, 7, 0, 3),
  (1, 7, 0, 5),
  (1, 7, 0, 6),
  (1, 7, 0, 10),
  (1, 7, 0, 15),
  (1, 7, 0, 16),
  (1, 7, 1, 4),
  (1, 7, 1, 6),
  (1, 7, 1, 10),
  (1, 7, 1, 11),
  (1, 7, 1, 12),
  (1, 7, 1, 13),
  (1, 7, 1, 14),
  (1, 7, 1, 15),
  (1, 7, 1, 16),
  (1, 7, 3, 4),
  (1, 7, 3, 6)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 3, 14),
  (1, 7, 3, 16),
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 15),
  (1, 7, 4, 16),
  (1, 7, 5, 6),
  (1, 7, 5, 10),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 5, 14),
  (1, 7, 5, 16),
  (1, 7, 6, 10),
  (1, 7, 6, 12),
  (1, 7, 6, 15),
  (1, 7, 6, 16)
]

def keysAtPart13 : Array (Key) := #[
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 11, 15),
  (1, 7, 11, 16),
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 13, 15),
  (1, 7, 14, 15),
  (1, 7, 14, 16),
  (1, 7, 15, 16),
  (1, 9, 0, 1),
  (1, 9, 0, 3),
  (1, 9, 0, 5),
  (1, 9, 0, 8),
  (1, 9, 0, 15),
  (1, 9, 1, 2)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 1, 3),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 11),
  (1, 9, 1, 12),
  (1, 9, 1, 13),
  (1, 9, 1, 14),
  (1, 9, 1, 15),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 8),
  (1, 9, 2, 15),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 3, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 3, 15),
  (1, 9, 4, 5),
  (1, 9, 4, 8),
  (1, 9, 4, 15),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 5, 14),
  (1, 9, 5, 15),
  (1, 9, 6, 8),
  (1, 9, 6, 15),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 11, 15),
  (1, 9, 12, 15),
  (1, 9, 13, 15)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 14, 15),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 8),
  (1, 10, 2, 9),
  (1, 10, 2, 11),
  (1, 10, 2, 16),
  (1, 10, 3, 5),
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 16),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 16),
  (1, 10, 7, 8)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 16),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 16),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 15),
  (1, 10, 11, 12),
  (1, 10, 11, 16),
  (1, 10, 12, 16),
  (1, 10, 13, 16),
  (1, 10, 15, 16),
  (1, 12, 0, 4),
  (1, 12, 0, 6)
]

def keysAtPart18 : Array (Key) := #[
  (1, 12, 0, 13),
  (1, 12, 0, 14),
  (1, 12, 3, 4),
  (1, 12, 3, 5),
  (1, 12, 3, 6),
  (1, 12, 3, 7),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 3, 15),
  (1, 12, 3, 16),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 9),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 15),
  (1, 12, 4, 16)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 5, 6),
  (1, 12, 5, 7),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 5, 13),
  (1, 12, 5, 14),
  (1, 12, 5, 15),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 15),
  (1, 12, 6, 16),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 13),
  (1, 12, 7, 14),
  (1, 12, 7, 15),
  (1, 12, 9, 10),
  (1, 12, 9, 11)
]

def keysAtPart20 : Array (Key) := #[
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 9, 15),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 16),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 13, 15),
  (1, 12, 13, 16),
  (1, 12, 14, 15),
  (1, 12, 14, 16),
  (1, 12, 15, 16),
  (1, 15, 0, 4),
  (1, 15, 0, 6),
  (1, 15, 0, 8),
  (1, 15, 0, 14)
]

def keysAtPart21 : Array (Key) := #[
  (1, 15, 1, 4),
  (1, 15, 1, 6),
  (1, 15, 1, 8),
  (1, 15, 1, 14),
  (1, 15, 1, 16),
  (1, 15, 2, 4),
  (1, 15, 2, 6),
  (1, 15, 2, 8),
  (1, 15, 2, 14),
  (1, 15, 3, 4),
  (1, 15, 3, 6),
  (1, 15, 3, 8),
  (1, 15, 3, 14),
  (1, 15, 3, 16),
  (1, 15, 4, 5),
  (1, 15, 4, 7),
  (1, 15, 4, 11),
  (1, 15, 4, 12),
  (1, 15, 4, 13),
  (1, 15, 4, 16)
]

def keysAtPart22 : Array (Key) := #[
  (1, 15, 5, 6),
  (1, 15, 5, 8),
  (1, 15, 5, 14),
  (1, 15, 5, 16),
  (1, 15, 6, 7),
  (1, 15, 6, 11),
  (1, 15, 6, 12),
  (1, 15, 6, 13),
  (1, 15, 6, 16),
  (1, 15, 7, 8),
  (1, 15, 7, 14),
  (1, 15, 7, 16),
  (1, 15, 8, 11),
  (1, 15, 8, 12),
  (1, 15, 8, 13),
  (1, 15, 8, 16),
  (1, 15, 11, 14),
  (1, 15, 12, 14),
  (1, 15, 12, 16),
  (1, 15, 13, 14)
]

def keysAtPart23 : Array (Key) := #[
  (1, 15, 14, 16),
  (1, 16, 1, 2),
  (1, 16, 1, 3),
  (1, 16, 1, 4),
  (1, 16, 1, 6),
  (1, 16, 1, 8),
  (1, 16, 1, 11),
  (1, 16, 1, 12),
  (1, 16, 1, 13),
  (1, 16, 1, 14),
  (1, 16, 1, 15),
  (1, 16, 2, 4),
  (1, 16, 2, 6),
  (1, 16, 2, 8),
  (1, 16, 2, 12),
  (1, 16, 2, 13),
  (1, 16, 2, 14),
  (1, 16, 2, 15),
  (1, 16, 3, 4),
  (1, 16, 3, 6)
]

def keysAtPart24 : Array (Key) := #[
  (1, 16, 3, 8),
  (1, 16, 3, 12),
  (1, 16, 3, 13),
  (1, 16, 3, 14),
  (1, 16, 3, 15),
  (1, 16, 4, 5),
  (1, 16, 4, 7),
  (1, 16, 4, 8),
  (1, 16, 4, 11),
  (1, 16, 4, 12),
  (1, 16, 4, 13),
  (1, 16, 4, 15),
  (1, 16, 5, 6),
  (1, 16, 5, 8),
  (1, 16, 5, 13),
  (1, 16, 5, 14),
  (1, 16, 5, 15),
  (1, 16, 6, 7),
  (1, 16, 6, 8),
  (1, 16, 6, 11)
]

def keysAtPart25 : Array (Key) := #[
  (1, 16, 6, 12),
  (1, 16, 6, 13),
  (1, 16, 6, 15),
  (1, 16, 7, 8),
  (1, 16, 7, 13),
  (1, 16, 7, 14),
  (1, 16, 7, 15),
  (1, 16, 8, 11),
  (1, 16, 8, 12),
  (1, 16, 8, 13),
  (1, 16, 8, 14),
  (1, 16, 11, 12),
  (1, 16, 11, 13),
  (1, 16, 11, 14),
  (1, 16, 11, 15),
  (1, 16, 12, 13),
  (1, 16, 12, 14),
  (1, 16, 12, 15),
  (1, 16, 13, 14),
  (1, 16, 13, 15)
]

def keysAtPart26 : Array (Key) := #[
  (1, 16, 14, 15),
  (2, 96853, 0, 0),
  (2, 68270, 0, 0),
  (2, 94964, 0, 0),
  (2, 96309, 0, 0),
  (2, 92917, 0, 0),
  (2, 96981, 0, 0),
  (2, 80565, 0, 0),
  (2, 31445, 0, 0),
  (2, 30933, 0, 0),
  (2, 97375, 0, 0),
  (2, 28788, 0, 0),
  (2, 96821, 0, 0),
  (2, 94901, 0, 0),
  (2, 130135, 0, 0),
  (2, 80959, 0, 0),
  (2, 28724, 0, 0),
  (2, 28764, 0, 0),
  (2, 72365, 0, 0),
  (2, 30781, 0, 0)
]

def keysAtPart27 : Array (Key) := #[
  (2, 94973, 0, 0),
  (2, 72205, 0, 0),
  (2, 62548, 0, 0),
  (2, 130133, 0, 0),
  (2, 72367, 0, 0),
  (2, 68271, 0, 0),
  (2, 26750, 0, 0),
  (2, 24702, 0, 0),
  (2, 26710, 0, 0),
  (2, 12300, 0, 0),
  (2, 76477, 0, 0),
  (2, 71693, 0, 0),
  (2, 64599, 0, 0),
  (2, 40111, 0, 0),
  (2, 174, 0, 0),
  (2, 36014, 0, 0),
  (2, 80911, 0, 0),
  (2, 60510, 0, 0),
  (2, 76460, 0, 0),
  (2, 60502, 0, 0)
]

def keysAtPart28 : Array (Key) := #[
  (2, 96469, 0, 0),
  (2, 31871, 0, 0),
  (2, 26836, 0, 0),
  (2, 94933, 0, 0),
  (2, 9390, 0, 0),
  (2, 42158, 0, 0),
  (2, 60500, 0, 0),
  (2, 80399, 0, 0),
  (2, 47279, 0, 0),
  (2, 97983, 0, 0),
  (2, 81583, 0, 0),
  (2, 125013, 0, 0),
  (2, 29436, 0, 0),
  (2, 10926, 0, 0),
  (2, 30773, 0, 0),
  (2, 78508, 0, 0),
  (2, 27733, 0, 0),
  (2, 63573, 0, 0),
  (2, 60501, 0, 0),
  (2, 31999, 0, 0)
]

def keysAtPart29 : Array (Key) := #[
  (2, 15375, 0, 0),
  (2, 92924, 0, 0),
  (2, 67246, 0, 0),
  (2, 2734, 0, 0),
  (2, 62652, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))))) else (if i < 440 then (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0)))) else (if i < 520 then (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))) else (if i < 560 then (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0)) else (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(54, 103), (68, 107), (81, 117), (90, 121), (91, 125), (92, 127), (93, 129), (94, 135), (527, 0)],
  [(362, 415), (373, 419), (374, 423), (375, 427), (377, 431), (379, 441), (522, 0)],
  [(194, 207), (201, 211), (207, 215), (213, 225), (214, 235), (521, 0)],
  [(587, 223), (364, 421), (367, 429), (371, 439), (559, 0)],
  [(60, 103), (73, 107), (88, 117), (100, 121), (109, 125), (112, 127), (115, 129), (118, 135), (527, 0)],
  [(585, 119), (589, 133), (463, 547), (471, 549), (580, 0)],
  [(469, 573), (470, 575), (522, 0)],
  [(585, 119), (589, 133), (590, 553), (591, 547), (580, 548), (476, 573), (477, 575), (522, 0)],
  [(52, 103), (66, 107), (75, 117), (76, 121), (77, 125), (78, 127), (79, 129), (80, 135), (527, 0)],
  [(593, 115), (533, 126), (525, 124), (106, 0)],
  [(199, 207), (206, 211), (212, 215), (218, 225), (221, 235), (521, 0)],
  [(587, 223), (595, 237), (372, 415), (379, 417), (392, 421), (406, 429), (410, 431), (412, 435), (414, 437), (415, 439), (557, 0)],
  [(593, 115), (380, 419), (387, 423), (388, 427), (592, 0)],
  [(587, 223), (595, 237), (366, 415), (375, 417), (388, 421), (398, 429), (399, 431), (400, 435), (401, 437), (402, 439), (557, 0)],
  [(593, 115), (386, 419), (397, 423), (592, 0)],
  [(587, 223), (595, 237), (363, 415), (373, 417), (380, 421), (382, 429), (383, 431), (384, 435), (385, 437), (386, 439), (557, 0)],
  [(587, 223), (593, 115), (595, 237), (191, 205), (220, 229), (596, 441), (598, 427), (600, 419), (597, 421), (599, 439), (592, 422), (393, 429), (395, 435), (396, 437), (557, 0)],
  [(187, 207), (188, 211), (189, 215), (190, 225), (191, 235), (521, 0)],
  [(197, 207), (204, 211), (210, 215), (216, 225), (220, 235), (521, 0)],
  [(585, 119), (589, 133), (593, 115), (549, 58), (7, 35), (14, 43), (19, 45), (29, 49), (35, 53), (550, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(604, 60), (8, 35), (20, 45), (30, 49), (36, 53), (45, 59), (538, 0)],
  [(585, 119), (589, 133), (593, 115), (46, 59), (47, 61), (549, 0)],
  [(585, 119), (589, 133), (593, 115), (64, 105), (104, 123), (107, 125), (606, 67), (605, 56), (41, 59), (42, 61), (549, 0)],
  [(585, 119), (589, 133), (593, 115), (607, 129), (594, 106), (62, 105), (70, 123), (71, 125), (606, 67), (605, 56), (41, 59), (42, 61), (549, 0)],
  [(593, 115), (468, 547), (490, 553), (501, 557), (518, 573), (519, 575), (608, 102), (51, 107), (57, 127), (58, 129), (523, 0)],
  [(6, 35), (13, 43), (18, 45), (25, 47), (28, 49), (34, 53), (41, 59), (42, 61), (43, 63), (44, 67), (540, 0)],
  [(593, 115), (610, 57), (523, 550), (581, 568), (481, 0)],
  [(585, 119), (589, 133), (593, 115), (611, 574), (477, 549), (484, 551), (517, 569), (519, 571), (580, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (586, 417), (578, 206), (596, 441), (601, 235), (195, 225), (597, 421), (546, 0)],
  [(587, 223), (593, 115), (595, 237), (602, 205), (193, 207), (200, 211), (208, 225), (209, 227), (211, 235), (531, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (586, 417), (576, 206), (600, 419), (195, 225), (196, 227), (613, 430), (547, 420), (390, 0)],
  [(370, 415), (385, 419), (396, 423), (401, 427), (408, 431), (414, 441), (463, 553), (464, 557), (467, 569), (468, 571), (591, 0)],
  [(602, 205), (603, 229), (461, 549), (462, 551), (463, 553), (464, 557), (467, 569), (468, 571), (469, 573), (470, 575), (616, 437), (596, 441), (598, 427), (600, 419), (615, 434), (522, 422), (395, 0)],
  [(595, 237), (602, 205), (603, 229), (463, 553), (464, 557), (467, 569), (468, 571), (469, 573), (470, 575), (616, 437), (617, 414), (586, 417), (369, 435), (588, 0)],
  [(612, 546), (614, 215), (461, 549), (462, 551), (463, 553), (464, 557), (467, 569), (468, 571), (469, 573), (470, 575), (616, 437), (618, 430), (368, 415), (407, 435), (615, 0)],
  [(610, 57), (619, 566), (466, 547), (511, 569), (514, 575), (581, 0)],
  [(585, 119), (589, 133), (593, 115), (465, 547), (473, 549), (480, 551), (507, 567), (508, 569), (509, 571), (580, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (208, 225), (209, 227), (211, 235), (547, 0)],
  [(482, 551), (509, 561), (512, 567), (609, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (368, 415), (377, 417), (383, 419), (390, 421), (407, 435), (408, 437), (547, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(587, 223), (595, 237), (602, 205), (603, 229), (586, 417), (624, 431), (547, 420), (387, 423), (388, 427), (392, 441), (522, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (586, 417), (624, 431), (625, 418), (380, 421), (382, 429), (386, 439), (557, 0)],
  [(610, 57), (7, 35), (14, 43), (19, 45), (29, 49), (35, 53), (45, 61), (46, 67), (550, 0)],
  [(610, 57), (627, 59), (2, 35), (16, 45), (23, 49), (24, 53), (26, 67), (538, 0)],
  [(595, 237), (602, 205), (603, 229), (586, 417), (624, 431), (626, 414), (588, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (610, 57), (627, 59), (628, 47), (624, 431), (550, 34), (9, 63), (537, 206), (581, 546), (192, 211), (469, 573), (616, 437), (596, 441), (598, 427), (600, 419), (629, 434), (369, 415), (395, 423), (522, 0)],
  [(587, 223), (595, 237), (630, 560), (465, 547), (473, 549), (480, 551), (493, 555), (507, 567), (510, 573), (561, 0)],
  [(369, 415), (395, 423), (522, 0)],
  [(120, 171), (132, 173), (139, 177), (144, 201), (145, 203), (536, 0)],
  [(633, 175), (562, 178), (122, 171), (133, 173), (146, 177), (156, 201), (157, 203), (536, 0)],
  [(634, 186), (123, 171), (140, 175), (152, 179), (529, 0)],
  [(124, 171), (141, 175), (153, 179), (529, 0)],
  [(636, 189), (635, 190), (125, 171), (142, 175), (154, 179), (529, 0)],
  [(637, 192), (126, 171), (143, 175), (155, 179), (165, 189), (179, 203), (563, 0)],
  [(127, 171), (135, 173), (148, 177), (160, 187), (166, 189), (171, 191), (175, 193), (180, 201), (181, 203), (536, 0)],
  [(130, 171), (144, 175), (156, 179), (169, 189), (178, 193), (180, 195), (182, 197), (184, 199), (186, 203), (526, 0)],
  [(640, 201), (136, 173), (149, 177), (161, 187), (172, 191), (536, 0)],
  [(640, 201), (641, 197), (526, 178), (133, 173), (146, 177), (152, 187), (154, 191), (536, 0)],
  [(640, 201), (524, 124), (84, 117), (96, 121), (533, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (522, 422), (586, 417), (387, 421), (393, 429), (396, 437), (397, 439), (557, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(585, 119), (589, 133), (593, 115), (610, 57), (627, 59), (628, 47), (621, 561), (551, 34), (0, 43), (1, 45), (3, 49), (4, 53), (8, 61), (9, 63), (620, 0)],
  [(587, 223), (595, 237), (602, 205), (321, 347), (322, 351), (323, 355), (324, 357), (325, 359), (326, 363), (327, 373), (542, 0)],
  [(585, 119), (589, 133), (593, 115), (464, 547), (472, 549), (479, 551), (499, 567), (500, 569), (501, 571), (580, 0)],
  [(196, 207), (203, 211), (209, 215), (215, 225), (219, 235), (521, 0)],
  [(595, 237), (602, 205), (603, 229), (586, 417), (596, 441), (598, 427), (600, 419), (632, 435), (644, 414), (370, 437), (588, 0)],
  [(56, 103), (70, 107), (83, 117), (95, 121), (102, 125), (103, 127), (104, 129), (105, 135), (527, 0)],
  [(593, 115), (533, 126), (525, 124), (106, 0)],
  [(274, 309), (275, 313), (528, 0)],
  [(284, 309), (296, 313), (306, 317), (313, 323), (317, 337), (528, 0)],
  [(587, 223), (274, 307), (279, 311), (281, 315), (282, 319), (284, 329), (285, 331), (286, 333), (287, 335), (543, 0)],
  [(627, 59), (628, 47), (653, 329), (654, 309), (572, 306), (276, 317), (652, 0)],
  [(640, 201), (278, 307), (288, 309), (292, 311), (300, 313), (303, 315), (310, 317), (317, 329), (318, 331), (319, 333), (535, 0)],
  [(640, 201), (131, 171), (145, 175), (157, 179), (179, 193), (185, 199), (653, 329), (656, 337), (655, 322), (277, 307), (283, 309), (291, 311), (295, 313), (302, 315), (305, 317), (314, 331), (315, 333), (535, 0)],
  [(123, 171), (140, 175), (152, 179), (158, 189), (159, 193), (160, 195), (161, 197), (162, 199), (163, 203), (526, 0)],
  [(640, 201), (128, 171), (136, 173), (149, 177), (161, 187), (167, 189), (172, 191), (176, 193), (183, 203), (536, 0)],
  [(587, 223), (277, 307), (283, 309), (291, 311), (295, 313), (302, 315), (311, 319), (313, 329), (314, 331), (315, 333), (316, 335), (530, 0)],
  [(587, 223), (627, 59), (628, 47), (660, 323), (572, 336), (292, 311), (300, 313), (303, 315), (312, 319), (318, 331), (319, 333), (320, 335), (530, 0)],
  [(232, 241), (240, 245), (251, 249), (260, 259), (266, 269), (267, 271), (529, 0)],
  [(227, 239), (247, 247), (258, 251), (266, 261), (268, 263), (271, 267), (273, 271), (565, 0)],
  [(243, 245), (263, 259), (529, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(238, 247), (241, 263), (564, 0)],
  [(664, 267), (665, 245), (529, 258), (246, 247), (261, 263), (564, 0)],
  [(245, 247), (252, 263), (254, 267), (564, 0)],
  [(610, 57), (650, 123), (51, 103), (62, 105), (67, 117), (69, 121), (71, 125), (72, 131), (74, 135), (605, 0)],
  [(585, 119), (589, 133), (593, 115), (627, 59), (650, 123), (58, 103), (64, 105), (86, 117), (98, 121), (107, 125), (114, 131), (116, 135), (549, 0)],
  [(585, 119), (589, 133), (593, 115), (627, 59), (650, 123), (669, 129), (651, 106), (62, 105), (71, 125), (549, 0)],
  [(640, 201), (129, 171), (137, 173), (150, 177), (162, 187), (168, 189), (173, 191), (177, 193), (185, 203), (536, 0)],
  [(230, 241), (239, 245), (249, 249), (639, 195), (659, 197), (671, 199), (638, 0)],
  [(140, 187), (141, 189), (142, 191), (143, 193), (633, 0)],
  [(610, 57), (627, 59), (640, 201), (11, 35), (15, 43), (22, 45), (47, 61), (48, 63), (539, 0)],
  [(648, 227), (195, 225), (198, 235), (624, 0)],
  [(610, 57), (627, 59), (8, 35), (20, 45), (30, 49), (36, 53), (47, 67), (538, 0)],
  [(222, 241), (223, 245), (224, 249), (226, 259), (227, 269), (228, 271), (165, 193), (636, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (554, 422), (374, 417), (387, 421), (393, 429), (396, 437), (397, 439), (557, 0)],
  [(595, 237), (602, 205), (603, 229), (600, 419), (678, 414), (362, 417), (370, 437), (588, 0)],
  [(610, 57), (676, 61), (466, 547), (488, 553), (499, 557), (507, 561), (511, 569), (513, 573), (514, 575), (558, 0)],
  [(585, 119), (587, 223), (589, 133), (593, 115), (595, 237), (602, 205), (603, 229), (610, 57), (627, 59), (628, 47), (648, 227), (650, 123), (676, 61), (621, 561), (623, 571), (647, 557), (668, 107), (669, 129), (670, 102), (50, 105), (57, 127), (551, 34), (614, 215), (0, 43), (1, 45), (3, 49), (4, 53), (9, 63), (680, 567), (612, 546), (461, 549), (463, 553), (469, 573), (470, 575), (578, 210), (202, 225), (205, 235), (537, 0)],
  [(587, 223), (595, 237), (602, 205), (627, 59), (628, 47), (648, 227), (676, 61), (192, 207), (200, 215), (202, 225), (205, 235), (537, 0)],
  [(610, 57), (628, 47), (676, 61), (469, 547), (510, 561), (516, 569), (520, 575), (581, 0)],
  [(587, 223), (595, 237), (603, 229), (474, 549), (489, 553), (500, 557), (511, 567), (515, 571), (516, 573), (517, 575), (578, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(587, 223), (595, 237), (603, 229), (461, 549), (463, 553), (464, 557), (466, 567), (468, 571), (469, 573), (470, 575), (578, 0)],
  [(587, 223), (595, 237), (610, 57), (628, 47), (676, 61), (680, 567), (682, 211), (683, 573), (581, 560), (473, 549), (487, 553), (498, 557), (509, 571), (552, 0)],
  [(126, 171), (143, 175), (155, 179), (165, 189), (175, 195), (176, 197), (177, 199), (179, 203), (563, 0)],
  [(640, 201), (676, 61), (687, 193), (674, 67), (669, 129), (668, 107), (536, 126), (57, 103), (85, 117), (97, 121), (113, 135), (651, 0)],
  [(676, 61), (128, 171), (136, 173), (149, 177), (161, 187), (167, 189), (172, 191), (183, 203), (669, 129), (674, 67), (688, 130), (668, 107), (59, 103), (87, 117), (99, 121), (108, 125), (111, 127), (117, 135), (527, 0)],
  [(59, 103), (72, 107), (87, 117), (99, 121), (108, 125), (111, 127), (114, 129), (117, 135), (527, 0)],
  [(587, 223), (595, 237), (470, 547), (477, 549), (484, 551), (491, 553), (496, 555), (502, 557), (514, 567), (517, 569), (519, 571), (520, 573), (561, 0)],
  [(627, 59), (648, 227), (676, 61), (691, 575), (680, 567), (631, 568), (467, 547), (508, 561), (575, 0)],
  [(610, 57), (628, 47), (676, 61), (463, 547), (487, 561), (489, 569), (491, 575), (581, 0)],
  [(489, 553), (500, 557), (515, 571), (516, 573), (692, 0)],
  [(585, 119), (589, 133), (593, 115), (610, 57), (627, 59), (648, 227), (650, 123), (676, 61), (689, 197), (690, 131), (163, 187), (170, 189), (181, 195), (669, 129), (551, 34), (0, 43), (1, 45), (3, 49), (4, 53), (9, 63), (682, 211), (693, 553), (657, 206), (195, 225), (198, 235), (691, 575), (694, 569), (686, 546), (464, 557), (468, 571), (631, 0)],
  [(687, 193), (689, 197), (274, 309), (275, 313), (276, 317), (277, 323), (278, 337), (528, 0)],
  [(369, 415), (384, 419), (395, 423), (400, 427), (407, 431), (583, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (365, 415), (374, 417), (381, 419), (387, 421), (394, 431), (395, 435), (396, 437), (546, 0)],
  [(595, 237), (602, 205), (603, 229), (676, 61), (687, 193), (689, 197), (690, 131), (669, 129), (614, 215), (639, 195), (658, 187), (671, 199), (673, 175), (656, 337), (642, 202), (138, 173), (151, 177), (157, 179), (174, 191), (653, 329), (696, 307), (643, 134), (65, 105), (89, 117), (101, 121), (695, 66), (15, 43), (22, 45), (32, 49), (39, 53), (48, 63), (682, 211), (598, 427), (600, 419), (657, 206), (195, 225), (198, 235), (675, 431), (660, 323), (661, 308), (698, 423), (281, 315), (282, 319), (285, 331), (286, 333), (287, 335), (583, 414), (697, 435), (362, 417), (370, 437), (588, 0)],
  [(640, 201), (676, 61), (690, 131), (699, 170), (669, 129), (119, 173), (121, 177), (123, 187), (125, 191), (131, 203), (643, 134), (574, 124), (110, 0)],
  [(648, 227), (676, 61), (0, 43), (1, 45), (3, 49), (4, 53), (9, 63), (11, 67), (691, 575), (693, 553), (694, 569), (686, 546), (464, 557), (468, 571), (631, 0)],
  [(676, 61), (690, 131), (225, 239), (256, 259), (257, 263), (258, 269), (259, 271), (669, 129), (672, 0)],
  [(687, 193), (689, 197), (362, 415), (376, 429), (662, 261), (667, 249), (666, 240), (229, 247), (235, 267), (564, 0)],
  [(687, 193), (689, 197), (237, 241), (244, 245), (255, 249), (265, 259), (273, 269), (560, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(640, 201), (690, 131), (53, 103), (67, 107), (82, 121), (84, 125), (85, 127), (86, 129), (89, 135), (700, 188), (658, 187), (134, 173), (147, 177), (164, 191), (532, 0)],
  [(369, 415), (384, 419), (395, 423), (400, 427), (407, 431), (412, 441), (522, 0)],
  [(12, 43), (37, 63), (682, 0)],
  [(585, 119), (587, 223), (589, 133), (593, 115), (595, 237), (602, 205), (610, 57), (627, 59), (628, 47), (648, 227), (650, 123), (676, 61), (690, 131), (705, 117), (192, 207), (200, 215), (202, 225), (205, 235), (707, 53), (669, 129), (701, 35), (541, 66), (15, 43), (48, 63), (537, 0)],
  [(587, 223), (595, 237), (485, 553), (492, 557), (494, 571), (552, 0)],
  [(602, 205), (603, 229), (687, 193), (689, 197), (471, 553), (472, 557), (473, 561), (475, 571), (600, 419), (662, 261), (649, 430), (706, 435), (368, 415), (394, 423), (403, 429), (409, 439), (663, 269), (667, 249), (666, 240), (229, 247), (233, 263), (235, 267), (564, 0)],
  [(602, 205), (603, 229), (679, 430), (600, 419), (368, 415), (394, 423), (554, 0)],
  [(602, 205), (603, 229), (222, 239), (229, 247), (230, 251), (231, 259), (232, 261), (233, 263), (234, 265), (235, 267), (236, 269), (237, 271), (600, 419), (711, 434), (369, 415), (395, 423), (554, 0)],
  [(687, 193), (689, 197), (235, 241), (243, 245), (254, 249), (263, 259), (271, 269), (272, 271), (529, 0)],
  [(687, 193), (689, 197), (234, 241), (242, 245), (253, 249), (262, 259), (270, 269), (560, 0)],
  [(404, 429), (411, 439), (555, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (192, 211), (193, 215), (195, 225), (198, 235), (675, 431), (548, 0)],
  [(486, 553), (497, 557), (503, 561), (504, 571), (522, 0)],
  [(587, 223), (595, 237), (717, 559), (710, 549), (713, 267), (709, 555), (553, 550), (478, 553), (479, 557), (482, 571), (552, 0)],
  [(713, 267), (718, 572), (476, 549), (483, 551), (495, 555), (505, 559), (553, 0)],
  [(719, 566), (488, 553), (499, 557), (507, 561), (512, 571), (513, 573), (522, 0)],
  [(684, 569), (685, 547), (720, 574), (477, 549), (484, 551), (491, 553), (496, 555), (502, 557), (506, 559), (514, 567), (519, 571), (520, 573), (579, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (687, 193), (689, 197), (713, 267), (662, 261), (715, 435), (564, 428), (703, 417), (389, 421), (398, 427), (405, 437), (406, 441), (622, 215), (716, 207), (721, 210), (202, 225), (205, 235), (546, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (722, 422), (374, 417), (387, 421), (393, 429), (395, 435), (396, 437), (397, 439), (622, 215), (557, 0)],
  [(676, 61), (690, 131), (705, 117), (50, 103), (63, 121), (65, 135), (670, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(595, 237), (602, 205), (603, 229), (724, 105), (362, 417), (368, 431), (369, 435), (370, 437), (708, 211), (588, 0)],
  [(587, 223), (595, 237), (603, 229), (724, 105), (708, 211), (571, 534), (577, 542), (458, 0)],
  [(726, 526), (418, 511), (427, 515), (452, 533), (453, 535), (454, 537), (455, 543), (570, 0)],
  [(585, 119), (589, 133), (593, 115), (650, 123), (690, 131), (705, 117), (322, 345), (328, 347), (334, 359), (335, 363), (336, 365), (337, 367), (338, 373), (567, 0)],
  [(690, 131), (120, 171), (132, 173), (139, 177), (140, 187), (141, 189), (142, 191), (145, 203), (688, 0)],
  [(690, 131), (127, 171), (135, 173), (148, 177), (160, 187), (166, 189), (171, 191), (181, 203), (688, 0)],
  [(687, 193), (689, 197), (729, 175), (730, 195), (119, 171), (133, 179), (134, 189), (137, 199), (138, 203), (526, 0)],
  [(690, 131), (731, 173), (129, 171), (150, 177), (162, 187), (168, 189), (173, 191), (185, 203), (688, 0)],
  [(687, 193), (689, 197), (690, 131), (729, 175), (730, 195), (731, 173), (732, 199), (526, 178), (146, 177), (152, 187), (154, 191), (688, 0)],
  [(587, 223), (724, 105), (275, 307), (280, 309), (289, 311), (293, 315), (294, 319), (296, 329), (297, 331), (298, 333), (299, 335), (300, 337), (708, 211), (534, 0)],
  [(587, 223), (640, 201), (724, 105), (732, 199), (734, 313), (708, 211), (656, 337), (535, 316), (534, 318), (304, 0)],
  [(687, 193), (689, 197), (729, 175), (730, 195), (732, 199), (279, 309), (289, 313), (290, 317), (291, 323), (292, 337), (733, 202), (528, 178), (157, 0)],
  [(640, 201), (687, 193), (689, 197), (729, 175), (730, 195), (732, 199), (733, 202), (736, 311), (157, 179), (163, 187), (653, 329), (696, 307), (656, 337), (528, 322), (302, 315), (314, 331), (315, 333), (535, 0)],
  [(585, 119), (589, 133), (593, 115), (676, 61), (690, 131), (705, 117), (733, 202), (736, 311), (737, 316), (669, 129), (163, 187), (276, 307), (301, 315), (306, 329), (307, 331), (308, 333), (309, 335), (556, 120), (735, 214), (69, 107), (97, 127), (614, 0)],
  [(676, 61), (690, 131), (705, 117), (57, 103), (97, 121), (113, 135), (670, 0)],
  [(676, 61), (690, 131), (705, 117), (51, 103), (69, 121), (74, 135), (670, 0)],
  [(602, 205), (603, 229), (676, 61), (689, 197), (690, 131), (705, 117), (724, 105), (729, 175), (730, 195), (732, 199), (739, 127), (740, 107), (733, 202), (669, 129), (708, 211), (699, 102), (157, 179), (163, 187), (614, 215), (55, 121), (696, 307), (656, 337), (598, 427), (600, 419), (725, 415), (734, 313), (695, 66), (738, 308), (15, 43), (22, 45), (32, 49), (39, 53), (48, 63), (281, 315), (282, 319), (283, 323), (285, 331), (286, 333), (287, 335), (657, 206), (697, 435), (195, 225), (198, 235), (675, 431), (698, 423), (573, 0)],
  [(650, 123), (676, 61), (690, 131), (705, 117), (724, 105), (731, 173), (739, 127), (740, 107), (741, 170), (669, 129), (708, 211), (700, 102), (123, 187), (125, 191), (131, 203), (55, 121), (61, 135), (674, 67), (645, 234), (681, 206), (198, 0)],
  [(728, 351), (324, 345), (330, 347), (339, 355), (345, 359), (346, 363), (347, 365), (348, 373), (544, 0)],
  [(585, 119), (589, 133), (593, 115), (650, 123), (690, 131), (705, 117), (728, 351), (567, 366), (544, 354), (343, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(587, 223), (595, 237), (602, 205), (603, 229), (648, 227), (676, 61), (690, 131), (724, 105), (728, 351), (739, 127), (740, 107), (743, 357), (744, 364), (669, 129), (708, 211), (342, 355), (614, 215), (542, 206), (596, 441), (598, 427), (600, 419), (725, 415), (195, 225), (198, 235), (675, 431), (698, 423), (545, 408), (358, 417), (359, 421), (360, 435), (361, 437), (546, 0)],
  [(687, 193), (689, 197), (730, 195), (732, 199), (742, 188), (229, 241), (238, 245), (245, 249), (246, 259), (247, 269), (248, 271), (636, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (676, 61), (689, 197), (690, 131), (724, 105), (729, 175), (730, 195), (732, 199), (739, 127), (740, 107), (742, 188), (746, 247), (669, 129), (708, 211), (702, 251), (124, 171), (153, 179), (170, 203), (677, 239), (614, 215), (704, 271), (714, 265), (596, 441), (598, 427), (600, 419), (725, 415), (720, 422), (374, 417), (387, 421), (393, 429), (395, 435), (396, 437), (397, 439), (557, 0)],
  [(687, 193), (689, 197), (724, 105), (729, 175), (730, 195), (732, 199), (739, 127), (740, 107), (742, 188), (368, 415), (377, 417), (383, 419), (390, 421), (394, 423), (403, 429), (407, 435), (408, 437), (409, 439), (708, 211), (702, 251), (124, 171), (153, 179), (170, 203), (677, 239), (622, 215), (663, 269), (662, 261), (704, 271), (712, 241), (667, 249), (666, 0)],
  [(627, 59), (676, 61), (687, 193), (689, 197), (690, 131), (724, 105), (729, 175), (730, 195), (732, 199), (739, 127), (740, 107), (742, 188), (743, 357), (0, 43), (1, 45), (3, 49), (5, 55), (9, 63), (10, 65), (669, 129), (708, 211), (702, 251), (124, 171), (153, 179), (170, 203), (677, 239), (614, 215), (662, 261), (704, 271), (712, 241), (584, 0)],
  [(610, 57), (627, 59), (10, 35), (21, 45), (31, 49), (38, 53), (49, 67), (538, 0)],
  [(419, 511), (423, 513), (428, 515), (432, 517), (442, 521), (450, 525), (456, 533), (457, 535), (459, 537), (460, 543), (570, 0)],
  [(602, 205), (603, 229), (676, 61), (690, 131), (724, 105), (729, 175), (730, 195), (732, 199), (739, 127), (740, 107), (742, 188), (746, 247), (748, 431), (226, 239), (231, 241), (250, 249), (256, 251), (261, 263), (262, 265), (264, 269), (265, 271), (669, 129), (708, 211), (124, 171), (153, 179), (614, 215), (600, 419), (725, 415), (723, 0)],
  [(687, 193), (689, 197), (730, 195), (732, 199), (742, 188), (752, 259), (233, 241), (241, 245), (252, 249), (268, 269), (269, 271), (636, 0)],
  [(602, 205), (603, 229), (676, 61), (687, 193), (689, 197), (690, 131), (724, 105), (729, 175), (730, 195), (732, 199), (739, 127), (740, 107), (742, 188), (746, 247), (748, 431), (752, 259), (753, 263), (669, 129), (708, 211), (702, 251), (124, 171), (153, 179), (170, 203), (677, 239), (614, 215), (662, 261), (713, 267), (704, 271), (714, 265), (600, 419), (725, 415), (679, 434), (554, 422), (395, 0)],
  [(689, 197), (730, 195), (732, 199), (739, 127), (740, 107), (742, 188), (746, 247), (748, 431), (753, 263), (754, 268), (369, 415), (384, 419), (395, 423), (404, 429), (411, 439), (702, 251), (677, 239), (270, 265), (271, 267), (273, 271), (555, 0)],
  [(728, 351), (739, 127), (740, 107), (746, 247), (751, 539), (752, 259), (754, 268), (325, 345), (331, 347), (340, 355), (349, 363), (350, 365), (351, 367), (352, 371), (702, 251), (271, 267), (273, 271), (568, 0)],
  [(416, 511), (420, 513), (425, 515), (429, 517), (434, 521), (435, 525), (436, 533), (437, 535), (438, 537), (439, 543), (570, 0)],
  [(751, 539), (757, 519), (417, 511), (421, 513), (426, 515), (430, 517), (440, 521), (444, 525), (445, 533), (446, 535), (447, 537), (448, 543), (569, 0)],
  [(728, 351), (739, 127), (740, 107), (746, 247), (751, 539), (752, 259), (754, 268), (757, 519), (758, 523), (702, 251), (271, 267), (273, 271), (756, 359), (745, 372), (344, 355), (355, 365), (356, 367), (357, 371), (568, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (748, 431), (755, 435), (192, 211), (193, 215), (195, 225), (198, 235), (596, 441), (598, 427), (600, 419), (725, 415), (698, 423), (582, 428), (376, 417), (389, 421), (405, 437), (546, 0)],
  [(676, 61), (690, 131), (724, 105), (739, 127), (740, 107), (748, 431), (760, 207), (669, 129), (708, 211), (614, 215), (684, 569), (685, 547), (727, 224), (747, 574), (217, 235), (691, 0)],
  [(627, 59), (676, 61), (689, 197), (730, 195), (732, 199), (739, 127), (740, 107), (742, 188), (743, 357), (750, 65), (754, 268), (15, 43), (22, 45), (32, 49), (40, 55), (48, 63), (702, 251), (677, 239), (236, 241), (266, 261), (273, 271), (584, 0)],
  [(585, 119), (589, 133), (593, 115), (610, 57), (627, 59), (650, 123), (676, 61), (689, 197), (690, 131), (705, 117), (724, 105), (730, 195), (732, 199), (739, 127), (740, 107), (742, 188), (743, 357), (750, 65), (754, 268), (757, 519), (758, 523), (759, 346), (669, 129), (702, 251), (677, 239), (236, 241), (266, 261), (273, 271), (756, 359), (329, 353), (333, 373), (749, 35), (762, 67), (541, 52), (12, 43), (17, 45), (27, 49), (33, 55), (37, 63), (584, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (648, 227), (676, 61), (690, 131), (724, 105), (728, 351), (739, 127), (740, 107), (743, 357), (757, 519), (758, 523), (669, 129), (708, 211), (756, 359), (614, 215), (646, 345), (763, 362), (332, 347), (341, 355), (353, 365), (354, 373), (566, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(755, 435), (376, 417), (389, 421), (405, 437), (716, 0)],
  [(587, 223), (595, 237), (602, 205), (603, 229), (689, 197), (730, 195), (732, 199), (739, 127), (740, 107), (742, 188), (746, 247), (748, 431), (753, 263), (754, 268), (755, 435), (192, 211), (193, 215), (195, 225), (198, 235), (765, 429), (702, 251), (677, 239), (270, 265), (271, 267), (273, 271), (600, 419), (725, 415), (698, 423), (555, 438), (378, 417), (391, 421), (413, 437), (546, 0)],
  [(766, 207), (764, 526), (422, 513), (427, 515), (431, 517), (441, 521), (449, 525), (761, 0)],
  [(587, 223), (603, 229), (676, 61), (690, 131), (724, 105), (739, 127), (740, 107), (748, 431), (766, 207), (767, 542), (669, 129), (708, 211), (424, 513), (433, 517), (443, 521), (451, 525), (455, 527), (458, 535), (614, 215), (571, 224), (684, 569), (685, 547), (217, 235), (747, 574), (691, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 685 then (if i < 625 then (if i < 605 then hintsAtPart0[i-585]?.getD [] else hintsAtPart1[i-605]?.getD []) else (if i < 645 then hintsAtPart2[i-625]?.getD [] else (if i < 665 then hintsAtPart3[i-645]?.getD [] else hintsAtPart4[i-665]?.getD []))) else (if i < 725 then (if i < 705 then hintsAtPart5[i-685]?.getD [] else hintsAtPart6[i-705]?.getD []) else (if i < 745 then hintsAtPart7[i-725]?.getD [] else (if i < 765 then hintsAtPart8[i-745]?.getD [] else hintsAtPart9[i-765]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (585+i)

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
theorem allSeedsChunk576 : (List.range' 576 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 585) : testSeed i = true := by
  have partition : List.range 585 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 9) := by decide +kernel
  have all : (List.range 585).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576]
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
theorem allRupChunk180 : (List.range' 180 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 184) : testRup i = true := by
  have partition : List.range 184 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 4) := by decide +kernel
  have all : (List.range 184).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 585 768 allSeeds
  · intro j lo hi
    have check := allRup (j-585) (by omega)
    have e : 585+(j-585) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29526_aux

theorem PEqualNP.Outside.L_lib_29526 :
    let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 5], [5, 14], [6, 7], [7, 8], [8, 9], [9, 15], [10, 16], [0, 1], [1, 2, 12], [1, 2], [3, 4], [5, 6], [9, 10], [0, 10]]
    ∀ M : List (List ℕ), M.length = 17 →
      (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29526_aux.verified M hM
