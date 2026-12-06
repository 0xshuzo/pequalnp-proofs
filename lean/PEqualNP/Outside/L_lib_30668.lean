import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30668_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 17], [18, 19], [7, 20], [8, 9], [21, 22], [0, 10], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [5, 6], [6, 7, 19], [6, 7], [7, 8], [9, 10, 22], [9, 10], [0, 1]]
def n : ℕ := 24
def s : ℕ := 14
def t : ℕ := 21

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
  [97, 99],
  [97, 109],
  [97, 113],
  [97, 117],
  [97, 131],
  [97, 137],
  [97, 143],
  [99, 107],
  [99, 109],
  [99, 111],
  [99, 113],
  [99, 115],
  [99, 117],
  [99, 119],
  [99, 121],
  [99, 123],
  [99, 125],
  [99, 127],
  [99, 129],
  [99, 131]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [99, 133],
  [99, 135],
  [99, 137],
  [99, 139],
  [99, 141],
  [99, 143],
  [107, 109],
  [107, 113],
  [107, 117],
  [107, 131],
  [107, 137],
  [107, 143],
  [109, 111],
  [109, 115],
  [109, 117],
  [109, 119],
  [109, 121],
  [109, 123],
  [109, 125],
  [109, 127]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [109, 129],
  [109, 131],
  [109, 133],
  [109, 135],
  [109, 139],
  [109, 143],
  [111, 113],
  [111, 117],
  [111, 131],
  [111, 137],
  [111, 143],
  [113, 115],
  [113, 117],
  [113, 119],
  [113, 121],
  [113, 123],
  [113, 125],
  [113, 127],
  [113, 129],
  [113, 131]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [113, 133],
  [113, 135],
  [113, 137],
  [113, 139],
  [113, 143],
  [115, 117],
  [115, 121],
  [115, 123],
  [115, 137],
  [115, 143],
  [117, 119],
  [117, 121],
  [117, 123],
  [117, 125],
  [117, 127],
  [117, 129],
  [117, 131],
  [117, 133],
  [117, 135],
  [117, 137]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [117, 139],
  [117, 141],
  [119, 121],
  [119, 125],
  [119, 129],
  [119, 131],
  [119, 137],
  [119, 143],
  [121, 125],
  [121, 131],
  [121, 133],
  [121, 137],
  [121, 141],
  [121, 143],
  [123, 125],
  [123, 129],
  [123, 131],
  [123, 133],
  [123, 137],
  [123, 141]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [123, 143],
  [125, 127],
  [125, 137],
  [125, 139],
  [125, 141],
  [125, 143],
  [127, 129],
  [127, 131],
  [127, 135],
  [127, 137],
  [127, 141],
  [127, 143],
  [129, 131],
  [129, 137],
  [129, 139],
  [129, 141],
  [129, 143],
  [131, 137],
  [131, 139],
  [131, 143]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [133, 137],
  [133, 143],
  [135, 137],
  [135, 143],
  [137, 139],
  [137, 141],
  [137, 143],
  [139, 141],
  [139, 143],
  [141, 143],
  [193, 195],
  [193, 199],
  [193, 205],
  [193, 209],
  [193, 213],
  [193, 219],
  [193, 223],
  [193, 233],
  [193, 235],
  [193, 239]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [195, 197],
  [195, 207],
  [195, 211],
  [195, 215],
  [195, 217],
  [195, 221],
  [195, 225],
  [195, 229],
  [195, 231],
  [195, 235],
  [195, 237],
  [197, 199],
  [197, 205],
  [197, 209],
  [197, 213],
  [197, 219],
  [197, 223],
  [197, 233],
  [197, 239],
  [199, 207]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [199, 211],
  [199, 215],
  [199, 217],
  [199, 221],
  [199, 223],
  [199, 225],
  [199, 229],
  [199, 231],
  [199, 235],
  [199, 237],
  [205, 207],
  [205, 211],
  [205, 213],
  [205, 215],
  [205, 217],
  [205, 219],
  [205, 221],
  [205, 225],
  [205, 229],
  [205, 231]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [205, 235],
  [205, 237],
  [207, 209],
  [207, 213],
  [207, 219],
  [207, 221],
  [207, 223],
  [207, 233],
  [207, 235],
  [207, 239],
  [209, 211],
  [209, 215],
  [209, 217],
  [209, 221],
  [209, 225],
  [209, 229],
  [209, 231],
  [209, 235],
  [209, 237],
  [211, 213]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [211, 215],
  [211, 219],
  [211, 223],
  [211, 225],
  [211, 233],
  [211, 235],
  [211, 239],
  [213, 215],
  [213, 217],
  [213, 221],
  [213, 225],
  [213, 229],
  [213, 231],
  [213, 235],
  [213, 237],
  [215, 221],
  [215, 223],
  [215, 225],
  [215, 229],
  [215, 233]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [215, 237],
  [215, 239],
  [217, 219],
  [217, 223],
  [217, 233],
  [217, 235],
  [217, 239],
  [219, 221],
  [219, 229],
  [219, 231],
  [219, 237],
  [221, 225],
  [221, 229],
  [221, 233],
  [221, 235],
  [221, 239],
  [223, 225],
  [223, 229],
  [223, 231],
  [223, 235]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [223, 237],
  [225, 229],
  [225, 231],
  [225, 233],
  [225, 237],
  [225, 239],
  [229, 231],
  [229, 233],
  [229, 237],
  [229, 239],
  [231, 233],
  [231, 235],
  [231, 239],
  [233, 235],
  [233, 237],
  [235, 237],
  [235, 239],
  [237, 239],
  [289, 291],
  [289, 295]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [289, 299],
  [289, 305],
  [289, 309],
  [289, 315],
  [289, 319],
  [289, 321],
  [289, 325],
  [289, 335],
  [291, 293],
  [291, 305],
  [291, 307],
  [291, 311],
  [291, 313],
  [291, 317],
  [291, 327],
  [291, 331],
  [293, 295],
  [293, 299],
  [293, 305],
  [293, 309]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [293, 311],
  [293, 315],
  [293, 319],
  [293, 321],
  [293, 325],
  [293, 335],
  [295, 305],
  [295, 307],
  [295, 311],
  [295, 313],
  [295, 317],
  [295, 327],
  [295, 331],
  [299, 305],
  [299, 307],
  [299, 311],
  [299, 313],
  [299, 317],
  [299, 327],
  [299, 331]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [299, 333],
  [305, 307],
  [305, 309],
  [305, 311],
  [305, 313],
  [305, 315],
  [305, 317],
  [305, 321],
  [305, 325],
  [305, 327],
  [305, 331],
  [305, 333],
  [305, 335],
  [307, 309],
  [307, 311],
  [307, 315],
  [307, 319],
  [307, 325],
  [307, 331],
  [307, 333]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [307, 335],
  [309, 311],
  [309, 313],
  [309, 317],
  [309, 327],
  [309, 331],
  [311, 313],
  [311, 315],
  [311, 319],
  [311, 321],
  [311, 325],
  [311, 327],
  [311, 333],
  [311, 335],
  [313, 315],
  [313, 319],
  [313, 325],
  [313, 335],
  [315, 317],
  [315, 327]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [315, 333],
  [317, 319],
  [317, 321],
  [317, 325],
  [317, 327],
  [317, 331],
  [317, 335],
  [319, 327],
  [319, 331],
  [321, 327],
  [321, 331],
  [321, 333],
  [325, 327],
  [325, 331],
  [325, 333],
  [327, 333],
  [327, 335],
  [331, 333],
  [331, 335],
  [337, 349]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [337, 361],
  [337, 371],
  [337, 375],
  [337, 377],
  [337, 381],
  [341, 349],
  [341, 361],
  [341, 371],
  [341, 375],
  [341, 377],
  [341, 379],
  [341, 381],
  [345, 361],
  [345, 365],
  [345, 375],
  [345, 377],
  [345, 379],
  [345, 381],
  [349, 361],
  [349, 365]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [349, 377],
  [349, 379],
  [349, 381],
  [359, 361],
  [359, 365],
  [359, 367],
  [359, 369],
  [359, 375],
  [359, 377],
  [359, 381],
  [361, 365],
  [361, 369],
  [361, 371],
  [361, 375],
  [361, 377],
  [361, 379],
  [361, 381],
  [363, 381],
  [365, 367],
  [365, 371]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [365, 377],
  [365, 379],
  [367, 369],
  [367, 375],
  [367, 377],
  [367, 381],
  [371, 377],
  [371, 379],
  [371, 381],
  [375, 377],
  [375, 381],
  [377, 379],
  [377, 381],
  [379, 381],
  [435, 437],
  [435, 441],
  [435, 445],
  [435, 449],
  [435, 455],
  [435, 457]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [435, 463],
  [435, 467],
  [435, 473],
  [437, 439],
  [437, 441],
  [437, 443],
  [437, 445],
  [437, 449],
  [437, 455],
  [437, 457],
  [437, 459],
  [437, 461],
  [437, 463],
  [437, 465],
  [437, 467],
  [437, 471],
  [437, 473],
  [437, 475],
  [437, 477],
  [437, 479]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [439, 441],
  [439, 445],
  [439, 449],
  [439, 455],
  [439, 457],
  [439, 463],
  [439, 467],
  [439, 473],
  [441, 443],
  [441, 445],
  [441, 449],
  [441, 455],
  [441, 457],
  [441, 459],
  [441, 461],
  [441, 463],
  [441, 465],
  [441, 473],
  [441, 475],
  [441, 477]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [441, 479],
  [443, 445],
  [443, 449],
  [443, 455],
  [443, 463],
  [443, 467],
  [443, 473],
  [445, 447],
  [445, 449],
  [445, 455],
  [445, 457],
  [445, 459],
  [445, 461],
  [445, 463],
  [445, 465],
  [445, 467],
  [445, 469],
  [445, 471],
  [445, 473],
  [445, 475]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [445, 477],
  [445, 479],
  [447, 449],
  [449, 455],
  [449, 457],
  [449, 459],
  [449, 461],
  [449, 463],
  [449, 465],
  [449, 467],
  [449, 469],
  [449, 471],
  [449, 475],
  [449, 477],
  [449, 479],
  [455, 457],
  [455, 459],
  [455, 463],
  [455, 465],
  [455, 467]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [455, 471],
  [455, 473],
  [455, 475],
  [455, 479],
  [457, 461],
  [457, 465],
  [457, 467],
  [457, 473],
  [457, 475],
  [457, 477],
  [457, 479],
  [459, 461],
  [459, 467],
  [459, 473],
  [459, 477],
  [461, 463],
  [461, 467],
  [461, 471],
  [461, 473],
  [461, 475]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [461, 479],
  [463, 465],
  [463, 467],
  [463, 473],
  [463, 475],
  [463, 477],
  [463, 479],
  [465, 467],
  [465, 473],
  [467, 473],
  [467, 475],
  [467, 477],
  [467, 479],
  [469, 473],
  [471, 473],
  [471, 477],
  [473, 475],
  [473, 477],
  [473, 479],
  [475, 477]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [477, 479],
  [583, 585],
  [583, 589],
  [583, 593],
  [583, 597],
  [583, 607],
  [583, 609],
  [583, 611],
  [583, 615],
  [583, 617],
  [583, 621],
  [583, 623],
  [585, 587],
  [585, 591],
  [585, 595],
  [585, 599],
  [585, 603],
  [585, 605],
  [585, 609],
  [585, 613]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [587, 589],
  [587, 593],
  [587, 597],
  [587, 599],
  [587, 607],
  [587, 611],
  [587, 617],
  [587, 619],
  [587, 621],
  [587, 623],
  [589, 591],
  [589, 595],
  [589, 599],
  [589, 603],
  [589, 605],
  [589, 609],
  [589, 613],
  [591, 593],
  [591, 597],
  [591, 607]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [591, 611],
  [591, 615],
  [591, 617],
  [591, 621],
  [591, 623],
  [593, 595],
  [593, 599],
  [593, 603],
  [593, 605],
  [593, 609],
  [593, 613],
  [595, 597],
  [595, 599],
  [595, 607],
  [595, 611],
  [595, 617],
  [595, 619],
  [595, 621],
  [595, 623],
  [597, 599]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [597, 603],
  [597, 605],
  [597, 609],
  [597, 613],
  [599, 605],
  [599, 607],
  [599, 613],
  [599, 617],
  [599, 621],
  [599, 623],
  [603, 605],
  [603, 607],
  [603, 609],
  [603, 611],
  [603, 615],
  [603, 617],
  [603, 621],
  [603, 623],
  [605, 607],
  [605, 611]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [605, 617],
  [605, 619],
  [605, 621],
  [605, 623],
  [607, 609],
  [607, 613],
  [609, 617],
  [609, 621],
  [609, 623],
  [611, 613],
  [613, 617],
  [613, 619],
  [613, 621],
  [613, 623],
  [817, 819],
  [817, 823],
  [817, 863],
  [819, 821],
  [819, 831],
  [819, 833]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [819, 835],
  [819, 837],
  [819, 839],
  [819, 841],
  [819, 843],
  [819, 849],
  [819, 853],
  [819, 855],
  [819, 857],
  [819, 859],
  [819, 861],
  [821, 823],
  [821, 863],
  [823, 831],
  [823, 833],
  [823, 835],
  [823, 837],
  [823, 839],
  [823, 841],
  [823, 843]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [823, 849],
  [823, 853],
  [823, 855],
  [823, 857],
  [823, 859],
  [823, 861],
  [831, 833],
  [831, 835],
  [831, 837],
  [831, 839],
  [831, 847],
  [831, 857],
  [831, 863],
  [833, 835],
  [833, 841],
  [833, 843],
  [833, 849],
  [833, 853],
  [833, 855],
  [833, 859]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [833, 863],
  [835, 837],
  [835, 841],
  [835, 843],
  [835, 847],
  [835, 853],
  [835, 857],
  [835, 859],
  [835, 863],
  [837, 841],
  [837, 843],
  [837, 849],
  [837, 853],
  [837, 855],
  [837, 859],
  [837, 861],
  [837, 863],
  [839, 849],
  [839, 853],
  [839, 863]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [841, 845],
  [841, 847],
  [841, 857],
  [841, 861],
  [841, 863],
  [843, 845],
  [843, 847],
  [843, 849],
  [843, 853],
  [843, 857],
  [843, 861],
  [843, 863],
  [845, 855],
  [845, 859],
  [847, 849],
  [847, 853],
  [847, 855],
  [847, 859],
  [849, 855],
  [849, 857]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [849, 859],
  [849, 863],
  [853, 855],
  [853, 857],
  [853, 859],
  [853, 863],
  [855, 857],
  [855, 861],
  [855, 863],
  [857, 859],
  [857, 863],
  [859, 861],
  [859, 863],
  [861, 863],
  [98, 108, 112, 116, 118, 122, 126, 130, 136, 138, 140, 142],
  [194, 198, 204, 208, 212, 220, 222, 224, 228, 232, 236, 238],
  [290, 294, 298, 304, 306, 308, 314, 318, 320, 324, 326, 330, 332, 334],
  [436, 440, 444, 448, 454, 456, 460, 462, 466, 472, 476],
  [818, 822, 832, 836, 844, 846, 848, 852, 856, 860, 862],
  [582, 584, 588, 592, 596, 602, 604, 608, 610, 614, 616, 620, 622]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [584, 588, 592, 596, 604, 608, 610, 614, 616, 620, 622],
  [340, 344, 348, 360, 364, 370, 376, 380, 434, 438, 442, 446, 454, 458, 462, 464, 468, 470, 474, 478],
  [336, 340, 344, 348, 358, 364, 368, 370, 374, 376, 380],
  [336, 340, 344, 348, 358, 366, 370, 376, 378, 380],
  [336, 340, 344, 348, 360, 364, 368, 370, 374, 376, 380],
  [436, 440, 444, 448, 454, 460, 466, 472, 476],
  [194, 198, 204, 208, 212, 216, 220, 224, 228, 230, 232, 236, 238],
  [290, 294, 298, 304, 308, 316, 318, 320, 324, 332, 334],
  [194, 198, 204, 208, 212, 218, 224, 228, 230, 232, 234, 236, 238],
  [290, 294, 298, 304, 308, 310, 314, 318, 324, 330, 334],
  [194, 198, 204, 208, 212, 214, 220, 222, 228, 230, 232, 236, 238],
  [436, 440, 444, 448, 456, 458, 462, 466, 470, 472, 474, 478],
  [98, 108, 112, 116, 120, 122, 126, 128, 136, 138, 142, 192, 196, 206, 210, 214, 220, 228, 230, 236],
  [194, 198, 204, 208, 212, 214, 218, 222, 224, 228, 232, 234, 238],
  [98, 112, 116, 120, 122, 128, 138, 142, 192, 196, 204, 206, 210, 214, 220, 222, 228, 230, 232, 236],
  [98, 106, 108, 110, 112, 114, 120, 122, 124, 126, 128, 130, 132, 134, 136, 140, 436, 454, 474, 478],
  [584, 588, 592, 596, 598, 602, 610, 616, 618, 622],
  [98, 124, 126, 130, 816, 820, 830, 832, 834, 836, 838, 840, 842, 848, 852, 854, 856, 858, 860, 862],
  [336, 340, 344, 348, 358, 360, 362, 366, 370, 374, 376, 378],
  [440, 444, 448, 456, 462, 466, 470, 472, 474, 476, 478, 582, 586, 590, 594, 598, 602, 604, 608, 612]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [436, 440, 448, 454, 460, 462, 466, 472, 476, 818, 822, 830, 834, 840, 842, 848, 852, 854, 858, 862],
  [194, 198, 204, 208, 212, 214, 218, 220, 222, 224, 230, 232, 236, 238],
  [98, 108, 112, 116, 124, 126, 128, 130, 136, 140, 142],
  [124, 126, 128, 192, 194, 196, 204, 206, 208, 210, 212, 214, 216, 218, 228, 230, 232, 234, 236, 238],
  [106, 108, 110, 112, 114, 124, 126, 128, 130, 132, 134, 136, 140, 434, 436, 454, 456, 458, 474, 478],
  [818, 822, 830, 832, 836, 840, 842, 846, 848, 852, 854, 856, 858, 862],
  [306, 324, 330, 434, 436, 438, 440, 442, 444, 448, 454, 456, 458, 460, 462, 464, 466, 470, 476, 478],
  [106, 110, 114, 124, 126, 128, 130, 132, 134, 434, 436, 444, 448, 454, 456, 458, 472, 474, 476, 478],
  [98, 108, 112, 116, 120, 124, 126, 130, 140, 142, 288, 292, 298, 306, 310, 314, 320, 324, 326, 330],
  [98, 106, 108, 116, 122, 126, 128, 130, 132, 138, 142, 288, 292, 304, 306, 310, 312, 316, 326, 332],
  [98, 108, 112, 116, 124, 128, 130, 134, 136, 140, 142],
  [348, 370, 374, 376, 378, 434, 436, 438, 440, 442, 446, 454, 456, 458, 460, 462, 464, 468, 476, 478],
  [98, 106, 108, 110, 116, 118, 122, 126, 128, 130, 132, 134, 136, 138, 142, 336, 340, 360, 364, 380],
  [376, 378, 434, 436, 438, 440, 442, 444, 446, 454, 456, 458, 460, 462, 464, 466, 468, 470, 476, 478],
  [290, 294, 298, 308, 312, 314, 320, 324, 330, 334, 336, 340, 344, 348, 358, 364, 366, 370, 374, 380],
  [304, 306, 326, 330, 434, 436, 438, 440, 442, 444, 454, 456, 458, 460, 462, 464, 466, 468, 476, 478],
  [192, 206, 210, 214, 216, 224, 228, 230, 234, 582, 584, 588, 592, 596, 602, 604, 606, 616, 620, 622],
  [818, 822, 832, 836, 838, 842, 846, 854, 856, 858, 862],
  [98, 124, 126, 130, 142, 816, 820, 830, 832, 834, 836, 838, 840, 842, 848, 852, 854, 856, 858, 860],
  [381]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [367, 336, 360, 344, 348, 370, 376, 340],
  [336, 348, 360, 344, 376, 370, 340, 378],
  [469, 466, 436, 454, 456, 460, 444, 462, 440, 476],
  [348, 370, 376, 360, 378, 468, 434, 436, 438, 440, 442, 446, 454, 456, 458, 460, 462, 464, 476, 478],
  [477],
  [455, 466, 436, 456, 458, 440, 462, 448, 444, 472, 478],
  [466, 444, 436, 456, 458, 440, 462, 448, 472, 478],
  [379, 468, 442, 446, 434, 438, 454, 458, 462, 464, 470, 474, 478],
  [361],
  [461],
  [465],
  [435],
  [439],
  [143, 106, 110, 126, 128, 130, 134, 436, 444, 448, 454, 456, 458, 472, 474, 478],
  [205, 236, 108, 126, 116, 98, 128, 136, 138, 142, 120, 122, 196, 192, 214, 112],
  [230, 228, 124, 192, 196, 126, 206, 210, 214, 216, 218, 128, 236, 112, 108, 116, 98, 136, 138, 142, 120, 122],
  [229],
  [211, 238, 208, 220, 212, 194, 232, 236, 204],
  [222, 238, 230, 208, 126, 204, 212, 214, 218, 194, 232, 236, 128, 112, 220, 138, 142, 116, 122, 98],
  [238, 232, 208, 212, 220, 194, 230, 204, 236, 126, 214, 218, 128, 112, 138, 142, 116, 122, 98]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [121, 122, 108, 126, 116, 98, 112, 136, 138, 142],
  [239, 122, 108, 126, 112, 220, 128, 136, 138, 142, 98, 116, 230, 214, 236],
  [219, 210, 108, 126, 112, 220, 128, 136, 138, 142, 98, 116, 122, 214, 230, 236],
  [197, 218, 204, 238, 214, 220, 230, 236],
  [233, 210, 108, 126, 112, 220, 128, 136, 138, 142, 98, 116, 122, 214, 230, 196, 236],
  [193, 218, 238, 220, 232, 230, 204, 236, 126, 214, 128, 112, 138, 142, 116, 122, 98],
  [210, 122, 230, 204, 236, 126, 214, 128, 112, 138, 142, 116, 220, 98, 108, 136],
  [122, 116, 236, 204, 230, 126, 214, 128, 112, 138, 142, 220, 98, 108, 136],
  [116, 98, 108, 126, 112, 128, 136, 142, 236, 204, 230, 214, 138, 220],
  [475],
  [454, 436, 448, 126, 112, 110, 120, 114, 124, 98, 128, 106, 132, 134, 136, 140, 122, 130, 108],
  [436, 448, 126, 112, 110, 120, 114, 124, 98, 128, 106, 132, 134, 136, 140, 122, 130, 108],
  [617, 440, 448, 472, 456, 462, 444, 478, 466, 470],
  [587, 582, 214, 216, 192, 210, 230, 234, 206, 616, 602, 604, 224],
  [607, 440, 448, 472, 456, 462, 444, 478, 466, 470],
  [595, 582, 214, 216, 192, 210, 230, 234, 206, 616, 606, 602, 604, 224],
  [585, 440, 448, 472, 456, 462, 444, 478, 466, 470],
  [613, 582, 214, 216, 192, 210, 230, 234, 206, 616, 606, 584, 602, 604, 224],
  [621, 440, 448, 472, 456, 462, 444, 478, 466, 470],
  [608, 598, 604, 582, 440, 448, 472, 456, 462, 444, 478, 466, 470, 586, 594, 612, 602]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [609, 582, 214, 216, 192, 210, 230, 234, 206, 616, 606, 584, 620, 604, 602, 224],
  [582, 602, 604, 440, 448, 472, 456, 462, 444, 478, 466, 470, 214, 216, 192, 210, 230, 234, 206, 224],
  [583, 604, 96, 110, 114, 122, 126, 128, 118, 138, 106, 120, 616, 132, 620],
  [604, 440, 96, 110, 114, 122, 126, 128, 118, 138, 106, 120, 132, 448, 472, 456, 462, 444, 478, 466, 470, 214, 216, 192, 210, 230, 234, 206, 224],
  [448, 96, 110, 114, 122, 126, 128, 118, 138, 106, 120, 132, 214, 216, 192, 210, 230, 234, 206, 224, 112, 124, 98, 134, 136, 140, 130, 108],
  [117, 98, 112, 124, 126, 128, 138, 214, 216, 192, 210, 230, 234, 206, 224],
  [605],
  [457],
  [466, 440, 436, 448, 444, 472],
  [225],
  [211],
  [207, 212, 214, 220, 208, 204, 230, 232],
  [194, 238, 220, 208, 198, 204, 232, 236, 212, 230],
  [215],
  [198, 208, 204, 238, 232, 230, 194, 212, 236],
  [127],
  [129],
  [204, 236, 230, 194, 212, 238, 112, 108, 136, 142, 98, 116, 138],
  [140, 130, 108, 116, 98, 112, 136, 138, 142],
  [141, 206, 230, 192, 196, 108, 236, 112, 116, 218, 98, 136, 138, 142, 216]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [236, 212, 108, 112, 116, 98, 136, 138, 142, 194, 230, 238],
  [212, 138, 194, 108, 112, 116, 98, 136, 238, 142, 230],
  [138, 230, 108, 136, 142, 98, 116, 112, 194, 238],
  [139, 116, 108, 98, 112, 136, 142],
  [195, 236, 136, 108, 116, 120, 142, 98, 122, 230, 112],
  [236, 230, 112, 116, 136, 142, 98, 122, 108, 120],
  [230, 122, 136, 142, 98, 116, 112, 108, 120],
  [231],
  [217],
  [193],
  [207],
  [333, 466, 436, 440, 442, 444, 454, 458, 462, 468, 478],
  [307],
  [443],
  [462, 458, 436, 440, 444, 326, 454, 466, 304, 330, 478],
  [463],
  [459],
  [330, 448, 440, 466, 444, 468, 436],
  [448, 468, 466, 444, 440, 436],
  [331]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [449, 326, 304],
  [448, 466, 444, 440, 436],
  [304, 449, 332],
  [466, 440, 444, 436, 332],
  [109, 124, 106, 114, 132, 110, 448, 436, 454, 444, 472, 478],
  [143, 478, 444, 436, 472, 448, 454],
  [133],
  [117, 124, 130, 448, 436, 454, 444, 472, 478],
  [115],
  [98, 112, 142, 136, 116, 108, 138, 130],
  [112, 138, 136, 108, 130, 454, 478, 142, 116, 436],
  [444, 110, 436, 130, 448, 124, 454, 106, 134, 478],
  [340, 336, 134, 124, 106, 108, 110, 376, 130, 378, 136, 138, 118, 98, 116, 142, 122],
  [341, 468, 454, 478, 436, 440, 446],
  [376, 378, 468, 436, 440, 446, 454, 478, 108, 130, 136, 138, 116, 142],
  [138, 136, 116, 142, 108, 130, 436, 454, 478, 448],
  [136, 142, 116, 108, 130, 436, 454, 478, 448],
  [327],
  [313],
  [311, 304, 294, 318, 298, 324, 334]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [112, 138, 314, 130, 98, 116, 108, 142, 298, 288, 320, 324, 310, 292],
  [479],
  [455],
  [109, 444, 436, 448, 472],
  [130, 136, 436, 444, 472, 448],
  [136, 444, 436, 472, 448],
  [444, 440, 436, 448],
  [291, 314, 130, 98, 116, 108, 142, 138, 298, 320, 324, 310, 112],
  [315, 122, 106, 130, 138, 98, 116, 142, 108],
  [316, 292, 98, 116, 108, 142, 138, 310, 304, 112, 122, 106, 288, 130],
  [293, 130, 98, 116, 108, 142, 138, 112],
  [310, 320, 98, 116, 108, 142, 138, 298, 324, 130, 304, 316, 112, 122, 106],
  [321, 98, 116, 108, 142, 138, 130, 106, 112, 122],
  [310, 130, 98, 116, 108, 142, 138, 304, 316, 112, 122, 106],
  [311],
  [235],
  [143, 448],
  [112, 136, 98, 142, 130, 108, 138],
  [136, 138, 448, 130, 108, 98],
  [437, 96, 122, 118, 138, 106, 120, 110]
]

def rowsAtPart45 : Array (List ℕ) := #[
  [317],
  [837, 436, 472, 448, 440, 466],
  [830, 862, 98, 124, 852, 834, 840, 842, 848, 854, 858, 436, 472, 448, 440, 466, 818, 130],
  [862, 858, 842, 854, 818, 98, 124, 852, 834, 840, 848, 436, 472, 448, 440, 466, 130],
  [858, 848, 98, 124, 852, 834, 840, 842, 130, 854, 818, 436, 472, 448, 440, 466],
  [848, 834, 818, 98, 124, 852, 840, 842, 130, 854, 436, 472, 448, 440, 466],
  [849],
  [125],
  [854, 858, 832, 822, 840, 842, 852, 818, 856, 836, 862, 98, 130, 436, 448, 440],
  [855, 860, 852, 822, 832, 818, 856, 836, 862],
  [854, 822, 832, 840, 842, 852, 818, 856, 836, 862, 98, 130, 436, 448, 440],
  [822, 440, 832, 818, 856, 836, 862, 840, 842, 98, 130, 436, 448, 852],
  [440, 436, 852, 840, 818, 130, 842, 98, 448, 832, 856, 836, 862],
  [436, 832, 448, 852, 840, 818, 842, 98, 130, 856, 836, 862],
  [137, 437],
  [139],
  [109, 437],
  [437, 98],
  [131],
  [449]
]

def rowsAtPart46 : Array (List ℕ) := #[
  [108, 98],
  [862, 854, 832, 98, 840, 842, 852, 856, 436],
  [854, 840, 852, 832, 98, 842, 856, 436],
  [855],
  [843, 818, 852, 832, 836, 856, 860, 862],
  [818, 860, 856, 832, 852, 98, 862],
  [860, 862, 98, 832, 852, 856],
  [862, 856, 832, 98, 852],
  [863, 98],
  [835, 98],
  [857, 436, 440, 466, 472],
  [852, 98],
  [98],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 460 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 340 then (if i < 280 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))) else (if i < 400 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []))))) else (if i < 700 then (if i < 580 then (if i < 520 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []))) else (if i < 640 then (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD [])) else (if i < 660 then rowsAtPart32[i-640]?.getD [] else (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD [])))) else (if i < 820 then (if i < 760 then (if i < 720 then rowsAtPart35[i-700]?.getD [] else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD [])) else (if i < 780 then rowsAtPart38[i-760]?.getD [] else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD []))) else (if i < 880 then (if i < 840 then rowsAtPart41[i-820]?.getD [] else (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD [])) else (if i < 900 then rowsAtPart44[i-880]?.getD [] else (if i < 920 then rowsAtPart45[i-900]?.getD [] else rowsAtPart46[i-920]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 17),
  (1, 2, 0, 20),
  (1, 2, 0, 23),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 1, 16),
  (1, 2, 1, 17)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 1, 21),
  (1, 2, 1, 22),
  (1, 2, 1, 23),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 17),
  (1, 2, 5, 20),
  (1, 2, 5, 23),
  (1, 2, 6, 7),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 6, 15)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 6, 16),
  (1, 2, 6, 17),
  (1, 2, 6, 18),
  (1, 2, 6, 19),
  (1, 2, 6, 21),
  (1, 2, 6, 23),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 17),
  (1, 2, 7, 20),
  (1, 2, 7, 23),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 8, 15),
  (1, 2, 8, 16),
  (1, 2, 8, 17)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 8, 18),
  (1, 2, 8, 19),
  (1, 2, 8, 20),
  (1, 2, 8, 21),
  (1, 2, 8, 23),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 20),
  (1, 2, 9, 23),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 10, 15),
  (1, 2, 10, 16),
  (1, 2, 10, 17),
  (1, 2, 10, 18),
  (1, 2, 10, 19),
  (1, 2, 10, 20)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 10, 21),
  (1, 2, 10, 22),
  (1, 2, 11, 12),
  (1, 2, 11, 14),
  (1, 2, 11, 16),
  (1, 2, 11, 17),
  (1, 2, 11, 20),
  (1, 2, 11, 23),
  (1, 2, 12, 14),
  (1, 2, 12, 17),
  (1, 2, 12, 18),
  (1, 2, 12, 20),
  (1, 2, 12, 22),
  (1, 2, 12, 23),
  (1, 2, 13, 14),
  (1, 2, 13, 16),
  (1, 2, 13, 17),
  (1, 2, 13, 18),
  (1, 2, 13, 20),
  (1, 2, 13, 22)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 13, 23),
  (1, 2, 14, 15),
  (1, 2, 14, 20),
  (1, 2, 14, 21),
  (1, 2, 14, 22),
  (1, 2, 14, 23),
  (1, 2, 15, 16),
  (1, 2, 15, 17),
  (1, 2, 15, 19),
  (1, 2, 15, 20),
  (1, 2, 15, 22),
  (1, 2, 15, 23),
  (1, 2, 16, 17),
  (1, 2, 16, 20),
  (1, 2, 16, 21),
  (1, 2, 16, 22),
  (1, 2, 16, 23),
  (1, 2, 17, 20),
  (1, 2, 17, 21),
  (1, 2, 17, 23)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 18, 20),
  (1, 2, 18, 23),
  (1, 2, 19, 20),
  (1, 2, 19, 23),
  (1, 2, 20, 21),
  (1, 2, 20, 22),
  (1, 2, 20, 23),
  (1, 2, 21, 22),
  (1, 2, 21, 23),
  (1, 2, 22, 23),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 13),
  (1, 4, 0, 15),
  (1, 4, 0, 20),
  (1, 4, 0, 21),
  (1, 4, 0, 23)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 14),
  (1, 4, 1, 16),
  (1, 4, 1, 18),
  (1, 4, 1, 19),
  (1, 4, 1, 21),
  (1, 4, 1, 22),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 2, 15),
  (1, 4, 2, 20),
  (1, 4, 2, 23),
  (1, 4, 3, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 3, 18),
  (1, 4, 3, 19),
  (1, 4, 3, 21),
  (1, 4, 3, 22),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 6, 16),
  (1, 4, 6, 18),
  (1, 4, 6, 19)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 6, 21),
  (1, 4, 6, 22),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 7, 15),
  (1, 4, 7, 20),
  (1, 4, 7, 21),
  (1, 4, 7, 23),
  (1, 4, 8, 9),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 14),
  (1, 4, 8, 16),
  (1, 4, 8, 18),
  (1, 4, 8, 19),
  (1, 4, 8, 21),
  (1, 4, 8, 22),
  (1, 4, 9, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 9, 11),
  (1, 4, 9, 13),
  (1, 4, 9, 15),
  (1, 4, 9, 16),
  (1, 4, 9, 20),
  (1, 4, 9, 21),
  (1, 4, 9, 23),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 14),
  (1, 4, 10, 16),
  (1, 4, 10, 18),
  (1, 4, 10, 19),
  (1, 4, 10, 21),
  (1, 4, 10, 22),
  (1, 4, 11, 14),
  (1, 4, 11, 15),
  (1, 4, 11, 16),
  (1, 4, 11, 18),
  (1, 4, 11, 20)
]

def keysAtPart11 : Array (Key) := #[
  (1, 4, 11, 22),
  (1, 4, 11, 23),
  (1, 4, 12, 13),
  (1, 4, 12, 15),
  (1, 4, 12, 20),
  (1, 4, 12, 21),
  (1, 4, 12, 23),
  (1, 4, 13, 14),
  (1, 4, 13, 18),
  (1, 4, 13, 19),
  (1, 4, 13, 22),
  (1, 4, 14, 16),
  (1, 4, 14, 18),
  (1, 4, 14, 20),
  (1, 4, 14, 21),
  (1, 4, 14, 23),
  (1, 4, 15, 16),
  (1, 4, 15, 18),
  (1, 4, 15, 19),
  (1, 4, 15, 21)
]

def keysAtPart12 : Array (Key) := #[
  (1, 4, 15, 22),
  (1, 4, 16, 18),
  (1, 4, 16, 19),
  (1, 4, 16, 20),
  (1, 4, 16, 22),
  (1, 4, 16, 23),
  (1, 4, 18, 19),
  (1, 4, 18, 20),
  (1, 4, 18, 22),
  (1, 4, 18, 23),
  (1, 4, 19, 20),
  (1, 4, 19, 21),
  (1, 4, 19, 23),
  (1, 4, 20, 21),
  (1, 4, 20, 22),
  (1, 4, 21, 22),
  (1, 4, 21, 23),
  (1, 4, 22, 23),
  (1, 6, 0, 1),
  (1, 6, 0, 3)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 10),
  (1, 6, 0, 13),
  (1, 6, 0, 15),
  (1, 6, 0, 16),
  (1, 6, 0, 18),
  (1, 6, 0, 23),
  (1, 6, 1, 2),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 14),
  (1, 6, 1, 19),
  (1, 6, 1, 21),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 10)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 2, 11),
  (1, 6, 2, 13),
  (1, 6, 2, 15),
  (1, 6, 2, 16),
  (1, 6, 2, 18),
  (1, 6, 2, 23),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 14),
  (1, 6, 3, 19),
  (1, 6, 3, 21),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 14),
  (1, 6, 5, 19),
  (1, 6, 5, 21)
]

def keysAtPart15 : Array (Key) := #[
  (1, 6, 5, 22),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 8, 14),
  (1, 6, 8, 16),
  (1, 6, 8, 18),
  (1, 6, 8, 19),
  (1, 6, 8, 21),
  (1, 6, 8, 22),
  (1, 6, 8, 23),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 6, 9, 15),
  (1, 6, 9, 18),
  (1, 6, 9, 21),
  (1, 6, 9, 22)
]

def keysAtPart16 : Array (Key) := #[
  (1, 6, 9, 23),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 14),
  (1, 6, 10, 19),
  (1, 6, 10, 21),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 15),
  (1, 6, 11, 16),
  (1, 6, 11, 18),
  (1, 6, 11, 19),
  (1, 6, 11, 22),
  (1, 6, 11, 23),
  (1, 6, 12, 13),
  (1, 6, 12, 15),
  (1, 6, 12, 18),
  (1, 6, 12, 23),
  (1, 6, 13, 14),
  (1, 6, 13, 19)
]

def keysAtPart17 : Array (Key) := #[
  (1, 6, 13, 22),
  (1, 6, 14, 15),
  (1, 6, 14, 16),
  (1, 6, 14, 18),
  (1, 6, 14, 19),
  (1, 6, 14, 21),
  (1, 6, 14, 23),
  (1, 6, 15, 19),
  (1, 6, 15, 21),
  (1, 6, 16, 19),
  (1, 6, 16, 21),
  (1, 6, 16, 22),
  (1, 6, 18, 19),
  (1, 6, 18, 21),
  (1, 6, 18, 22),
  (1, 6, 19, 22),
  (1, 6, 19, 23),
  (1, 6, 21, 22),
  (1, 6, 21, 23),
  (1, 7, 0, 6)
]

def keysAtPart18 : Array (Key) := #[
  (1, 7, 0, 12),
  (1, 7, 0, 17),
  (1, 7, 0, 19),
  (1, 7, 0, 20),
  (1, 7, 0, 22),
  (1, 7, 2, 6),
  (1, 7, 2, 12),
  (1, 7, 2, 17),
  (1, 7, 2, 19),
  (1, 7, 2, 20),
  (1, 7, 2, 21),
  (1, 7, 2, 22),
  (1, 7, 4, 12),
  (1, 7, 4, 14),
  (1, 7, 4, 19),
  (1, 7, 4, 20),
  (1, 7, 4, 21),
  (1, 7, 4, 22),
  (1, 7, 6, 12),
  (1, 7, 6, 14)
]

def keysAtPart19 : Array (Key) := #[
  (1, 7, 6, 20),
  (1, 7, 6, 21),
  (1, 7, 6, 22),
  (1, 7, 11, 12),
  (1, 7, 11, 14),
  (1, 7, 11, 15),
  (1, 7, 11, 16),
  (1, 7, 11, 19),
  (1, 7, 11, 20),
  (1, 7, 11, 22),
  (1, 7, 12, 14),
  (1, 7, 12, 16),
  (1, 7, 12, 17),
  (1, 7, 12, 19),
  (1, 7, 12, 20),
  (1, 7, 12, 21),
  (1, 7, 12, 22),
  (1, 7, 13, 22),
  (1, 7, 14, 15),
  (1, 7, 14, 17)
]

def keysAtPart20 : Array (Key) := #[
  (1, 7, 14, 20),
  (1, 7, 14, 21),
  (1, 7, 15, 16),
  (1, 7, 15, 19),
  (1, 7, 15, 20),
  (1, 7, 15, 22),
  (1, 7, 17, 20),
  (1, 7, 17, 21),
  (1, 7, 17, 22),
  (1, 7, 19, 20),
  (1, 7, 19, 22),
  (1, 7, 20, 21),
  (1, 7, 20, 22),
  (1, 7, 21, 22),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 11),
  (1, 9, 1, 12)
]

def keysAtPart21 : Array (Key) := #[
  (1, 9, 1, 15),
  (1, 9, 1, 17),
  (1, 9, 1, 20),
  (1, 9, 2, 3),
  (1, 9, 2, 4),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 2, 15),
  (1, 9, 2, 16),
  (1, 9, 2, 17),
  (1, 9, 2, 19),
  (1, 9, 2, 20),
  (1, 9, 2, 21),
  (1, 9, 2, 22),
  (1, 9, 2, 23)
]

def keysAtPart22 : Array (Key) := #[
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 15),
  (1, 9, 3, 17),
  (1, 9, 3, 20),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 8),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 15),
  (1, 9, 4, 16),
  (1, 9, 4, 20),
  (1, 9, 4, 21),
  (1, 9, 4, 22)
]

def keysAtPart23 : Array (Key) := #[
  (1, 9, 4, 23),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 11),
  (1, 9, 5, 15),
  (1, 9, 5, 17),
  (1, 9, 5, 20),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 15),
  (1, 9, 6, 16),
  (1, 9, 6, 17),
  (1, 9, 6, 18),
  (1, 9, 6, 19),
  (1, 9, 6, 20),
  (1, 9, 6, 21)
]

def keysAtPart24 : Array (Key) := #[
  (1, 9, 6, 22),
  (1, 9, 6, 23),
  (1, 9, 7, 8),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 15),
  (1, 9, 8, 16),
  (1, 9, 8, 17),
  (1, 9, 8, 18),
  (1, 9, 8, 19),
  (1, 9, 8, 21),
  (1, 9, 8, 22),
  (1, 9, 8, 23),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 15),
  (1, 9, 11, 16),
  (1, 9, 11, 17)
]

def keysAtPart25 : Array (Key) := #[
  (1, 9, 11, 19),
  (1, 9, 11, 20),
  (1, 9, 11, 21),
  (1, 9, 11, 23),
  (1, 9, 12, 14),
  (1, 9, 12, 16),
  (1, 9, 12, 17),
  (1, 9, 12, 20),
  (1, 9, 12, 21),
  (1, 9, 12, 22),
  (1, 9, 12, 23),
  (1, 9, 13, 14),
  (1, 9, 13, 17),
  (1, 9, 13, 20),
  (1, 9, 13, 22),
  (1, 9, 14, 15),
  (1, 9, 14, 17),
  (1, 9, 14, 19),
  (1, 9, 14, 20),
  (1, 9, 14, 21)
]

def keysAtPart26 : Array (Key) := #[
  (1, 9, 14, 23),
  (1, 9, 15, 16),
  (1, 9, 15, 17),
  (1, 9, 15, 20),
  (1, 9, 15, 21),
  (1, 9, 15, 22),
  (1, 9, 15, 23),
  (1, 9, 16, 17),
  (1, 9, 16, 20),
  (1, 9, 17, 20),
  (1, 9, 17, 21),
  (1, 9, 17, 22),
  (1, 9, 17, 23),
  (1, 9, 18, 20),
  (1, 9, 19, 20),
  (1, 9, 19, 22),
  (1, 9, 20, 21),
  (1, 9, 20, 22),
  (1, 9, 20, 23),
  (1, 9, 21, 22)
]

def keysAtPart27 : Array (Key) := #[
  (1, 9, 22, 23),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 15),
  (1, 12, 3, 16),
  (1, 12, 3, 17),
  (1, 12, 3, 19),
  (1, 12, 3, 20),
  (1, 12, 3, 22),
  (1, 12, 3, 23),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 9),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 16),
  (1, 12, 4, 18)
]

def keysAtPart28 : Array (Key) := #[
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 5, 15),
  (1, 12, 5, 17),
  (1, 12, 5, 20),
  (1, 12, 5, 21),
  (1, 12, 5, 22),
  (1, 12, 5, 23),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 16),
  (1, 12, 6, 18),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 15)
]

def keysAtPart29 : Array (Key) := #[
  (1, 12, 7, 17),
  (1, 12, 7, 19),
  (1, 12, 7, 20),
  (1, 12, 7, 22),
  (1, 12, 7, 23),
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 16),
  (1, 12, 8, 18),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 9, 15),
  (1, 12, 9, 17),
  (1, 12, 9, 20),
  (1, 12, 9, 21),
  (1, 12, 9, 22),
  (1, 12, 9, 23),
  (1, 12, 10, 11)
]

def keysAtPart30 : Array (Key) := #[
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 16),
  (1, 12, 10, 18),
  (1, 12, 11, 14),
  (1, 12, 11, 15),
  (1, 12, 11, 18),
  (1, 12, 11, 20),
  (1, 12, 11, 22),
  (1, 12, 11, 23),
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 16),
  (1, 12, 13, 17),
  (1, 12, 13, 19),
  (1, 12, 13, 20),
  (1, 12, 13, 22),
  (1, 12, 13, 23),
  (1, 12, 14, 15),
  (1, 12, 14, 17)
]

def keysAtPart31 : Array (Key) := #[
  (1, 12, 14, 20),
  (1, 12, 14, 21),
  (1, 12, 14, 22),
  (1, 12, 14, 23),
  (1, 12, 15, 16),
  (1, 12, 15, 18),
  (1, 12, 16, 20),
  (1, 12, 16, 22),
  (1, 12, 16, 23),
  (1, 12, 17, 18),
  (1, 12, 18, 20),
  (1, 12, 18, 21),
  (1, 12, 18, 22),
  (1, 12, 18, 23),
  (1, 17, 0, 1),
  (1, 17, 0, 3),
  (1, 17, 0, 23),
  (1, 17, 1, 2),
  (1, 17, 1, 7),
  (1, 17, 1, 8)
]

def keysAtPart32 : Array (Key) := #[
  (1, 17, 1, 9),
  (1, 17, 1, 10),
  (1, 17, 1, 11),
  (1, 17, 1, 12),
  (1, 17, 1, 13),
  (1, 17, 1, 16),
  (1, 17, 1, 18),
  (1, 17, 1, 19),
  (1, 17, 1, 20),
  (1, 17, 1, 21),
  (1, 17, 1, 22),
  (1, 17, 2, 3),
  (1, 17, 2, 23),
  (1, 17, 3, 7),
  (1, 17, 3, 8),
  (1, 17, 3, 9),
  (1, 17, 3, 10),
  (1, 17, 3, 11),
  (1, 17, 3, 12),
  (1, 17, 3, 13)
]

def keysAtPart33 : Array (Key) := #[
  (1, 17, 3, 16),
  (1, 17, 3, 18),
  (1, 17, 3, 19),
  (1, 17, 3, 20),
  (1, 17, 3, 21),
  (1, 17, 3, 22),
  (1, 17, 7, 8),
  (1, 17, 7, 9),
  (1, 17, 7, 10),
  (1, 17, 7, 11),
  (1, 17, 7, 15),
  (1, 17, 7, 20),
  (1, 17, 7, 23),
  (1, 17, 8, 9),
  (1, 17, 8, 12),
  (1, 17, 8, 13),
  (1, 17, 8, 16),
  (1, 17, 8, 18),
  (1, 17, 8, 19),
  (1, 17, 8, 21)
]

def keysAtPart34 : Array (Key) := #[
  (1, 17, 8, 23),
  (1, 17, 9, 10),
  (1, 17, 9, 12),
  (1, 17, 9, 13),
  (1, 17, 9, 15),
  (1, 17, 9, 18),
  (1, 17, 9, 20),
  (1, 17, 9, 21),
  (1, 17, 9, 23),
  (1, 17, 10, 12),
  (1, 17, 10, 13),
  (1, 17, 10, 16),
  (1, 17, 10, 18),
  (1, 17, 10, 19),
  (1, 17, 10, 21),
  (1, 17, 10, 22),
  (1, 17, 10, 23),
  (1, 17, 11, 16),
  (1, 17, 11, 18),
  (1, 17, 11, 23)
]

def keysAtPart35 : Array (Key) := #[
  (1, 17, 12, 14),
  (1, 17, 12, 15),
  (1, 17, 12, 20),
  (1, 17, 12, 22),
  (1, 17, 12, 23),
  (1, 17, 13, 14),
  (1, 17, 13, 15),
  (1, 17, 13, 16),
  (1, 17, 13, 18),
  (1, 17, 13, 20),
  (1, 17, 13, 22),
  (1, 17, 13, 23),
  (1, 17, 14, 19),
  (1, 17, 14, 21),
  (1, 17, 15, 16),
  (1, 17, 15, 18),
  (1, 17, 15, 19),
  (1, 17, 15, 21),
  (1, 17, 16, 19),
  (1, 17, 16, 20)
]

def keysAtPart36 : Array (Key) := #[
  (1, 17, 16, 21),
  (1, 17, 16, 23),
  (1, 17, 18, 19),
  (1, 17, 18, 20),
  (1, 17, 18, 21),
  (1, 17, 18, 23),
  (1, 17, 19, 20),
  (1, 17, 19, 22),
  (1, 17, 19, 23),
  (1, 17, 20, 21),
  (1, 17, 20, 23),
  (1, 17, 21, 22),
  (1, 17, 21, 23),
  (1, 17, 22, 23),
  (2, 873125, 0, 0),
  (2, 14140778, 0, 0),
  (2, 153685, 0, 0),
  (2, 5430613, 0, 0),
  (2, 14009706, 0, 0),
  (2, 14378334, 0, 0)
]

def keysAtPart37 : Array (Key) := #[
  (2, 14370134, 0, 0),
  (2, 5395284, 0, 0),
  (2, 5983061, 0, 0),
  (2, 9270442, 0, 0),
  (2, 5985109, 0, 0),
  (2, 5393749, 0, 0),
  (2, 14636394, 0, 0),
  (2, 14009770, 0, 0),
  (2, 55957, 0, 0),
  (2, 4936277, 0, 0),
  (2, 14601578, 0, 0),
  (2, 4541098, 0, 0),
  (2, 5130917, 0, 0),
  (2, 4739733, 0, 0),
  (2, 6212325, 0, 0),
  (2, 6288378, 0, 0),
  (2, 5100201, 0, 0),
  (2, 180250, 0, 0),
  (2, 12928170, 0, 0),
  (2, 354990, 0, 0)
]

def keysAtPart38 : Array (Key) := #[
  (2, 5426453, 0, 0),
  (2, 14413162, 0, 0),
  (2, 13878618, 0, 0),
  (2, 114712, 0, 0),
  (2, 6276088, 0, 0),
  (2, 4344341, 0, 0),
  (2, 13368703, 0, 0),
  (2, 1032888, 0, 0),
  (2, 12768602, 0, 0),
  (2, 5790597, 0, 0),
  (2, 14370138, 0, 0),
  (2, 12975295, 0, 0),
  (2, 4215557, 0, 0),
  (2, 13630719, 0, 0),
  (2, 4901717, 0, 0),
  (2, 13106303, 0, 0),
  (2, 13690206, 0, 0),
  (2, 4674197, 0, 0),
  (2, 8568858, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 380 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 280 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))) else (if i < 320 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))))) else (if i < 580 then (if i < 480 then (if i < 420 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)))) else (if i < 520 then (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0))))) else (if i < 680 then (if i < 620 then (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0)) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else keysAtPart33[i-660]?.getD (3,0,0,0)))) else (if i < 720 then (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else keysAtPart35[i-700]?.getD (3,0,0,0)) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else (if i < 760 then keysAtPart37[i-740]?.getD (3,0,0,0) else keysAtPart38[i-760]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(364, 337), (371, 341), (377, 345), (382, 349), (389, 359), (396, 361), (397, 363), (405, 367), (408, 371), (410, 375), (412, 377), (413, 379), (758, 0)],
  [(779, 381), (385, 359), (398, 365), (402, 369), (403, 375), (742, 0)],
  [(779, 381), (780, 367), (743, 358), (384, 365), (386, 369), (387, 375), (744, 0)],
  [(490, 449), (533, 473), (737, 0)],
  [(771, 374), (362, 337), (368, 341), (374, 345), (781, 0)],
  [(438, 437), (459, 441), (480, 445), (493, 449), (509, 457), (514, 459), (525, 463), (531, 467), (535, 471), (537, 473), (539, 475), (540, 479), (751, 0)],
  [(500, 471), (502, 475), (751, 0)],
  [(784, 477), (785, 455), (737, 460), (517, 471), (519, 475), (751, 0)],
  [(779, 381), (370, 341), (376, 345), (381, 349), (395, 361), (401, 365), (407, 371), (411, 377), (741, 0)],
  [(779, 381), (360, 337), (366, 341), (372, 345), (378, 349), (383, 359), (390, 365), (391, 369), (392, 371), (393, 375), (394, 377), (742, 0)],
  [(431, 437), (454, 441), (472, 445), (486, 449), (504, 457), (511, 459), (515, 463), (516, 467), (518, 473), (520, 479), (786, 0)],
  [(784, 477), (789, 461), (433, 437), (456, 441), (474, 445), (488, 449), (498, 455), (505, 457), (521, 463), (527, 467), (528, 473), (737, 0)],
  [(784, 477), (789, 461), (414, 437), (415, 441), (416, 445), (417, 449), (418, 455), (419, 457), (420, 463), (421, 467), (422, 473), (737, 0)],
  [(784, 477), (789, 461), (423, 437), (440, 441), (441, 445), (442, 449), (443, 455), (444, 457), (445, 463), (446, 467), (447, 473), (737, 0)],
  [(784, 477), (791, 435), (69, 115), (105, 125), (121, 133), (767, 0)],
  [(170, 207), (171, 211), (176, 221), (178, 229), (179, 231), (752, 0)],
  [(752, 220), (794, 205), (145, 195), (163, 199), (193, 209), (209, 213), (231, 225), (233, 233), (234, 235), (235, 239), (748, 0)],
  [(147, 195), (166, 199), (178, 205), (195, 209), (211, 213), (218, 215), (228, 219), (232, 221), (237, 223), (241, 225), (246, 231), (247, 233), (248, 237), (249, 239), (761, 0)],
  [(796, 229), (160, 199), (202, 223), (203, 225), (735, 0)],
  [(796, 229), (797, 211), (750, 198), (131, 193), (151, 197), (159, 207), (162, 217), (168, 235), (754, 120), (763, 124), (88, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(796, 229), (798, 222), (164, 199), (223, 217), (236, 225), (746, 0)],
  [(82, 119), (89, 131), (92, 141), (734, 0)],
  [(796, 229), (139, 193), (158, 197), (189, 207), (206, 211), (800, 121), (752, 0)],
  [(796, 229), (135, 193), (155, 197), (184, 207), (800, 121), (752, 0)],
  [(796, 229), (140, 195), (151, 199), (153, 209), (154, 213), (156, 223), (157, 233), (750, 0)],
  [(796, 229), (137, 193), (187, 207), (800, 121), (752, 0)],
  [(130, 195), (133, 209), (134, 213), (799, 0)],
  [(796, 229), (800, 121), (801, 239), (802, 219), (803, 197), (804, 233), (805, 193), (752, 206), (141, 195), (182, 209), (183, 213), (799, 0)],
  [(801, 239), (806, 210), (142, 195), (190, 209), (199, 213), (204, 233), (797, 0)],
  [(807, 122), (94, 125), (96, 131), (99, 141), (762, 0)],
  [(784, 477), (789, 461), (437, 437), (458, 441), (479, 445), (492, 449), (502, 455), (508, 457), (524, 463), (530, 467), (536, 473), (737, 0)],
  [(784, 477), (789, 461), (809, 475), (755, 478), (460, 441), (481, 445), (510, 457), (526, 463), (532, 467), (538, 473), (737, 0)],
  [(809, 475), (810, 454), (451, 441), (469, 445), (495, 457), (496, 459), (497, 463), (499, 467), (500, 471), (501, 473), (503, 479), (751, 0)],
  [(784, 477), (809, 475), (549, 583), (566, 587), (582, 591), (595, 595), (607, 599), (615, 603), (620, 605), (626, 609), (630, 613), (759, 0)],
  [(552, 585), (560, 589), (561, 593), (562, 597), (563, 599), (565, 611), (567, 619), (569, 623), (756, 0)],
  [(784, 477), (809, 475), (545, 583), (564, 587), (579, 591), (593, 595), (605, 599), (611, 603), (618, 605), (624, 609), (625, 613), (759, 0)],
  [(554, 585), (571, 589), (585, 593), (591, 597), (592, 599), (594, 611), (596, 619), (598, 623), (756, 0)],
  [(784, 477), (809, 475), (541, 583), (552, 587), (553, 591), (554, 595), (555, 599), (556, 603), (557, 605), (558, 609), (559, 613), (759, 0)],
  [(576, 589), (590, 593), (603, 597), (606, 599), (629, 611), (631, 619), (633, 623), (756, 0)],
  [(784, 477), (809, 475), (550, 583), (568, 587), (583, 591), (597, 595), (608, 599), (616, 603), (622, 605), (627, 609), (632, 613), (759, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(784, 477), (809, 475), (812, 617), (816, 585), (818, 621), (759, 590), (570, 589), (577, 593), (578, 597), (580, 611), (581, 615), (584, 623), (739, 0)],
  [(796, 229), (575, 589), (589, 593), (602, 597), (628, 623), (776, 0)],
  [(796, 229), (812, 617), (814, 607), (816, 585), (818, 621), (813, 587), (815, 595), (817, 613), (820, 609), (819, 598), (572, 589), (586, 593), (599, 597), (609, 623), (776, 0)],
  [(541, 585), (542, 589), (543, 593), (544, 597), (546, 609), (547, 611), (548, 615), (551, 623), (740, 0)],
  [(812, 617), (816, 585), (818, 621), (822, 583), (821, 602), (573, 589), (587, 593), (600, 597), (612, 609), (613, 611), (614, 615), (617, 623), (740, 0)],
  [(811, 436), (424, 441), (426, 445), (429, 457), (432, 463), (434, 467), (435, 471), (436, 473), (439, 479), (812, 617), (816, 585), (823, 604), (574, 589), (588, 593), (601, 597), (604, 599), (610, 603), (619, 611), (621, 619), (623, 623), (756, 0)],
  [(809, 475), (3, 97), (28, 107), (34, 109), (47, 111), (65, 115), (70, 119), (71, 121), (72, 123), (76, 131), (77, 133), (78, 135), (79, 137), (81, 141), (824, 448), (427, 437), (483, 455), (494, 479), (755, 0)],
  [(557, 585), (574, 589), (588, 593), (601, 597), (604, 599), (610, 603), (619, 611), (620, 617), (621, 619), (623, 623), (756, 0)],
  [(784, 477), (789, 461), (429, 437), (452, 441), (470, 445), (484, 449), (495, 455), (506, 467), (507, 473), (745, 0)],
  [(784, 477), (789, 461), (827, 457), (745, 454), (496, 459), (497, 463), (503, 479), (785, 0)],
  [(796, 229), (146, 195), (165, 199), (177, 205), (194, 209), (210, 213), (217, 215), (231, 221), (236, 223), (242, 231), (243, 233), (244, 237), (245, 239), (750, 0)],
  [(796, 229), (829, 225), (142, 195), (160, 199), (171, 205), (190, 209), (199, 213), (200, 215), (201, 219), (202, 223), (204, 233), (205, 235), (206, 239), (753, 0)],
  [(796, 229), (829, 225), (141, 195), (159, 199), (184, 219), (186, 223), (188, 235), (189, 239), (753, 0)],
  [(796, 229), (829, 225), (735, 222), (746, 216), (223, 0)],
  [(796, 229), (829, 225), (143, 195), (161, 199), (173, 205), (191, 209), (207, 213), (215, 221), (216, 223), (219, 233), (220, 237), (221, 239), (735, 0)],
  [(796, 229), (829, 225), (832, 220), (227, 219), (234, 235), (748, 0)],
  [(17, 99), (39, 109), (57, 113), (74, 117), (101, 125), (106, 129), (107, 131), (108, 135), (109, 137), (110, 141), (111, 143), (770, 0)],
  [(835, 127), (18, 99), (40, 109), (58, 113), (75, 117), (84, 119), (95, 123), (112, 131), (113, 137), (114, 139), (115, 141), (116, 143), (734, 0)],
  [(833, 215), (835, 127), (836, 129), (808, 220), (163, 199), (193, 209), (233, 233), (834, 0)],
  [(835, 127), (836, 129), (762, 124), (83, 119), (94, 123), (734, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(796, 229), (830, 211), (833, 215), (835, 127), (836, 129), (92, 121), (99, 123), (104, 125), (795, 0)],
  [(796, 229), (830, 211), (833, 215), (835, 127), (836, 129), (837, 204), (132, 193), (152, 197), (170, 207), (174, 217), (175, 219), (176, 221), (839, 141), (838, 130), (89, 121), (96, 123), (752, 0)],
  [(796, 229), (829, 225), (833, 215), (840, 236), (169, 199), (181, 205), (198, 209), (230, 219), (240, 223), (254, 233), (255, 235), (753, 0)],
  [(833, 215), (835, 127), (836, 129), (841, 212), (172, 205), (209, 221), (214, 237), (808, 0)],
  [(835, 127), (836, 129), (103, 125), (118, 131), (127, 141), (762, 0)],
  [(796, 229), (830, 211), (833, 215), (835, 127), (836, 129), (130, 193), (140, 197), (141, 207), (145, 221), (843, 139), (752, 0)],
  [(833, 215), (835, 127), (836, 129), (843, 139), (844, 195), (842, 238), (235, 221), (801, 0)],
  [(843, 139), (845, 236), (150, 195), (257, 239), (842, 0)],
  [(796, 229), (829, 225), (833, 215), (148, 195), (167, 199), (179, 205), (196, 209), (212, 213), (229, 219), (238, 223), (250, 233), (251, 235), (252, 239), (753, 0)],
  [(796, 229), (829, 225), (833, 215), (144, 195), (162, 199), (174, 205), (192, 209), (208, 213), (222, 219), (223, 223), (224, 233), (225, 235), (226, 239), (753, 0)],
  [(796, 229), (829, 225), (833, 215), (130, 195), (131, 199), (132, 205), (133, 209), (134, 213), (135, 219), (136, 223), (137, 233), (138, 235), (139, 239), (753, 0)],
  [(833, 215), (847, 231), (170, 205), (182, 209), (183, 213), (185, 221), (187, 233), (831, 0)],
  [(784, 477), (789, 461), (790, 465), (791, 435), (792, 439), (827, 457), (311, 305), (319, 307), (355, 327), (357, 331), (775, 0)],
  [(270, 291), (287, 295), (294, 299), (301, 305), (313, 309), (314, 311), (315, 315), (316, 319), (317, 325), (318, 331), (320, 335), (749, 0)],
  [(784, 477), (789, 461), (827, 457), (425, 437), (448, 441), (461, 445), (462, 449), (463, 455), (464, 463), (465, 467), (466, 473), (737, 0)],
  [(784, 477), (789, 461), (790, 465), (791, 435), (792, 439), (827, 457), (852, 307), (853, 443), (782, 469), (775, 0)],
  [(784, 477), (789, 461), (432, 437), (455, 441), (473, 445), (487, 449), (497, 455), (522, 467), (523, 473), (745, 0)],
  [(784, 477), (789, 461), (827, 457), (855, 463), (430, 437), (453, 441), (471, 445), (485, 449), (496, 455), (512, 467), (513, 473), (737, 0)],
  [(784, 477), (789, 461), (790, 465), (791, 435), (792, 439), (827, 457), (852, 307), (853, 443), (855, 463), (856, 459), (828, 472), (501, 455), (534, 471), (538, 479), (766, 324), (308, 305), (352, 327), (775, 0)],
  [(857, 330), (275, 291), (292, 295), (299, 299), (310, 305), (325, 309), (345, 317), (348, 319), (350, 321), (353, 325), (357, 333), (358, 335), (747, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(275, 291), (292, 295), (299, 299), (310, 305), (325, 309), (345, 317), (348, 319), (350, 321), (353, 325), (357, 333), (358, 335), (747, 0)],
  [(855, 463), (856, 459), (859, 331), (427, 437), (450, 441), (468, 445), (483, 455), (489, 467), (494, 479), (854, 0)],
  [(828, 472), (858, 468), (533, 0)],
  [(860, 326), (274, 291), (291, 295), (298, 299), (324, 309), (344, 317), (347, 319), (349, 321), (352, 325), (356, 335), (747, 0)],
  [(779, 381), (784, 477), (789, 461), (790, 465), (791, 435), (792, 439), (809, 475), (827, 457), (853, 443), (855, 463), (856, 459), (859, 331), (861, 448), (482, 447), (483, 455), (490, 469), (491, 471), (494, 479), (862, 304), (787, 379), (269, 291), (286, 295), (293, 299), (302, 309), (304, 313), (305, 315), (307, 321), (308, 325), (312, 335), (773, 376), (363, 337), (369, 341), (375, 345), (380, 349), (388, 359), (400, 365), (404, 367), (406, 371), (409, 375), (774, 0)],
  [(784, 477), (791, 435), (809, 475), (827, 457), (835, 127), (836, 129), (856, 459), (41, 131), (43, 135), (767, 0)],
  [(809, 475), (827, 457), (835, 127), (836, 129), (856, 459), (31, 107), (50, 111), (119, 131), (123, 135), (793, 0)],
  [(847, 231), (20, 99), (42, 109), (60, 113), (77, 117), (90, 121), (97, 123), (120, 137), (121, 143), (846, 0)],
  [(784, 477), (791, 435), (809, 475), (827, 457), (835, 127), (836, 129), (856, 459), (866, 133), (28, 107), (47, 111), (65, 115), (78, 135), (767, 0)],
  [(847, 231), (11, 99), (33, 109), (51, 113), (65, 117), (66, 121), (67, 123), (68, 137), (69, 143), (846, 0)],
  [(847, 231), (838, 140), (92, 121), (99, 123), (846, 0)],
  [(791, 435), (809, 475), (827, 457), (835, 127), (836, 129), (856, 459), (866, 133), (868, 115), (869, 98), (7, 107), (9, 111), (16, 125), (21, 135), (24, 141), (764, 0)],
  [(784, 477), (791, 435), (809, 475), (827, 457), (835, 127), (836, 129), (856, 459), (866, 133), (868, 115), (767, 472), (457, 441), (529, 467), (861, 0)],
  [(779, 381), (788, 361), (835, 127), (836, 129), (866, 133), (772, 364), (373, 345), (379, 349), (399, 371), (781, 0)],
  [(784, 477), (789, 461), (790, 465), (791, 435), (792, 439), (827, 457), (853, 443), (855, 463), (856, 459), (365, 349), (367, 371), (368, 375), (369, 377), (370, 379), (771, 0)],
  [(784, 477), (788, 361), (789, 461), (790, 465), (791, 435), (792, 439), (827, 457), (853, 443), (855, 463), (856, 459), (873, 341), (870, 112), (10, 99), (27, 107), (46, 111), (53, 119), (55, 123), (56, 125), (61, 135), (872, 336), (359, 349), (361, 371), (783, 0)],
  [(779, 381), (788, 361), (790, 465), (791, 435), (792, 439), (809, 475), (835, 127), (836, 129), (853, 443), (855, 463), (856, 459), (866, 133), (870, 112), (10, 99), (27, 107), (46, 111), (53, 119), (55, 123), (56, 125), (61, 135), (871, 444), (449, 441), (467, 447), (476, 469), (477, 471), (873, 341), (787, 379), (874, 376), (363, 337), (400, 365), (772, 0)],
  [(875, 138), (23, 99), (63, 113), (843, 0)],
  [(859, 331), (274, 291), (291, 295), (298, 299), (309, 305), (324, 309), (331, 311), (339, 315), (347, 319), (352, 325), (356, 335), (749, 0)],
  [(859, 331), (272, 291), (289, 295), (296, 299), (304, 305), (322, 309), (326, 311), (334, 315), (335, 319), (336, 325), (337, 335), (749, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(852, 307), (859, 331), (877, 327), (271, 291), (321, 309), (327, 315), (329, 321), (332, 333), (736, 0)],
  [(835, 127), (852, 307), (859, 331), (877, 327), (869, 136), (91, 121), (102, 125), (125, 141), (768, 0)],
  [(439, 437), (460, 441), (481, 445), (494, 449), (532, 467), (861, 0)],
  [(428, 437), (451, 441), (469, 445), (483, 449), (499, 467), (861, 0)],
  [(866, 133), (868, 115), (881, 479), (882, 455), (26, 107), (32, 111), (38, 125), (864, 0)],
  [(881, 479), (882, 455), (883, 109), (865, 143), (876, 116), (73, 125), (867, 0)],
  [(847, 231), (881, 479), (882, 455), (883, 109), (884, 130), (865, 143), (19, 99), (59, 113), (76, 117), (89, 121), (96, 123), (846, 0)],
  [(784, 477), (791, 435), (809, 475), (827, 457), (835, 127), (836, 129), (856, 459), (866, 133), (868, 115), (881, 479), (882, 455), (861, 466), (529, 473), (885, 136), (30, 107), (49, 111), (102, 125), (117, 131), (122, 135), (767, 0)],
  [(258, 289), (268, 293), (880, 0)],
  [(835, 127), (836, 129), (852, 307), (866, 133), (877, 327), (878, 313), (263, 289), (281, 293), (305, 305), (327, 311), (338, 317), (340, 333), (769, 0)],
  [(835, 127), (836, 129), (852, 307), (859, 331), (866, 133), (877, 327), (878, 313), (869, 136), (888, 315), (769, 332), (91, 121), (102, 125), (125, 141), (300, 299), (351, 321), (354, 325), (768, 0)],
  [(859, 331), (268, 291), (276, 295), (277, 299), (278, 305), (279, 309), (280, 311), (281, 315), (282, 319), (284, 325), (285, 335), (749, 0)],
  [(859, 331), (890, 293), (888, 315), (889, 288), (887, 291), (259, 295), (262, 309), (264, 319), (267, 335), (749, 0)],
  [(265, 289), (283, 293), (307, 305), (329, 311), (342, 317), (889, 0)],
  [(890, 293), (892, 321), (889, 288), (260, 299), (266, 325), (891, 0)],
  [(288, 295), (295, 299), (303, 305), (328, 319), (330, 325), (333, 335), (879, 0)],
  [(796, 229), (829, 225), (149, 195), (168, 199), (180, 205), (197, 209), (213, 213), (234, 221), (239, 223), (253, 233), (255, 237), (256, 239), (735, 0)],
  [(829, 225), (830, 211), (833, 215), (835, 127), (836, 129), (847, 231), (848, 217), (849, 193), (850, 207), (866, 133), (868, 115), (895, 235), (6, 97), (25, 99), (31, 107), (45, 109), (50, 111), (64, 113), (87, 119), (93, 121), (100, 123), (105, 125), (119, 131), (123, 135), (126, 137), (128, 139), (129, 141), (824, 0)],
  [(829, 225), (830, 211), (833, 215), (835, 127), (836, 129), (847, 231), (848, 217), (849, 193), (850, 207), (895, 235), (869, 116), (73, 125), (825, 0)],
  [(826, 605), (827, 457), (829, 225), (830, 211), (833, 215), (835, 127), (836, 129), (847, 231), (848, 217), (849, 193), (850, 207), (855, 463), (866, 133), (868, 115), (881, 479), (882, 455), (895, 235), (896, 143), (897, 112), (2, 97), (27, 107), (46, 111), (52, 117), (53, 119), (54, 121), (55, 123), (875, 436), (424, 441), (426, 445), (434, 467), (435, 471), (436, 473), (823, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(826, 605), (827, 457), (829, 225), (830, 211), (833, 215), (835, 127), (836, 129), (847, 231), (848, 217), (849, 193), (850, 207), (855, 463), (866, 133), (868, 115), (881, 479), (895, 235), (424, 441), (426, 445), (427, 449), (434, 467), (435, 471), (436, 473), (823, 0)],
  [(859, 331), (894, 311), (273, 291), (290, 295), (297, 299), (306, 305), (323, 309), (338, 315), (341, 319), (343, 325), (346, 335), (749, 0)],
  [(784, 477), (789, 461), (855, 463), (882, 455), (641, 819), (656, 823), (668, 831), (681, 835), (689, 841), (690, 843), (691, 849), (692, 853), (693, 855), (694, 859), (696, 863), (760, 0)],
  [(784, 477), (789, 461), (835, 127), (855, 463), (882, 455), (901, 837), (760, 822), (635, 817), (651, 821), (654, 833), (657, 839), (663, 857), (665, 861), (757, 0)],
  [(901, 837), (902, 830), (653, 823), (666, 833), (669, 839), (670, 847), (671, 857), (777, 0)],
  [(835, 127), (896, 143), (901, 837), (903, 862), (636, 817), (652, 821), (672, 831), (680, 833), (699, 839), (730, 857), (733, 861), (778, 0)],
  [(901, 837), (904, 858), (664, 823), (679, 833), (713, 845), (717, 847), (729, 857), (731, 861), (732, 863), (738, 0)],
  [(645, 819), (660, 823), (676, 833), (691, 837), (697, 839), (707, 843), (714, 847), (718, 855), (719, 857), (720, 859), (721, 863), (777, 0)],
  [(847, 231), (16, 99), (38, 109), (56, 113), (73, 117), (88, 121), (94, 123), (102, 137), (105, 143), (846, 0)],
  [(906, 849), (907, 125), (886, 444), (475, 467), (478, 473), (903, 834), (667, 831), (684, 847), (765, 0)],
  [(906, 849), (712, 845), (716, 847), (738, 0)],
  [(906, 849), (907, 125), (886, 444), (908, 858), (475, 467), (478, 473), (687, 835), (905, 0)],
  [(910, 854), (727, 861), (909, 0)],
  [(906, 849), (907, 125), (886, 444), (911, 822), (475, 467), (478, 473), (655, 835), (662, 855), (905, 0)],
  [(784, 477), (791, 435), (809, 475), (827, 457), (835, 127), (836, 129), (856, 459), (866, 133), (868, 115), (881, 479), (882, 455), (907, 125), (912, 440), (449, 445), (457, 473), (884, 136), (30, 107), (49, 111), (122, 135), (767, 0)],
  [(5, 97), (30, 107), (49, 111), (86, 119), (91, 121), (98, 123), (124, 139), (899, 0)],
  [(23, 99), (44, 109), (63, 113), (80, 117), (124, 137), (128, 143), (843, 0)],
  [(915, 139), (1, 97), (26, 107), (32, 111), (35, 119), (36, 121), (37, 123), (899, 0)],
  [(826, 605), (827, 457), (829, 225), (830, 211), (833, 215), (835, 127), (836, 129), (847, 231), (848, 217), (849, 193), (850, 207), (855, 463), (866, 133), (868, 115), (881, 479), (895, 235), (915, 139), (424, 441), (426, 445), (427, 449), (434, 467), (435, 471), (436, 473), (914, 137), (916, 109), (898, 130), (4, 97), (29, 107), (48, 111), (85, 119), (89, 121), (96, 123), (823, 0)],
  [(847, 231), (19, 99), (41, 109), (59, 113), (76, 117), (89, 121), (96, 123), (117, 137), (119, 143), (846, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(853, 443), (855, 463), (856, 459), (881, 479), (882, 455), (427, 437), (450, 441), (468, 445), (489, 467), (490, 469), (863, 332), (851, 0)],
  [(835, 127), (852, 307), (859, 331), (877, 327), (894, 311), (900, 317), (907, 125), (915, 139), (918, 131), (919, 449), (896, 143), (898, 136), (30, 107), (62, 113), (79, 117), (91, 121), (98, 123), (125, 141), (890, 293), (888, 315), (892, 321), (893, 304), (261, 289), (293, 299), (308, 325), (768, 0)],
  [(835, 127), (881, 479), (882, 455), (906, 849), (907, 125), (918, 131), (919, 449), (920, 108), (26, 107), (32, 111), (43, 135), (871, 444), (449, 441), (475, 467), (478, 473), (901, 837), (912, 818), (634, 817), (637, 821), (638, 831), (640, 835), (642, 839), (649, 859), (650, 861), (757, 0)],
  [(835, 127), (906, 849), (907, 125), (918, 131), (919, 449), (921, 862), (896, 143), (636, 817), (652, 821), (672, 831), (688, 835), (696, 837), (699, 839), (732, 859), (733, 861), (778, 0)],
  [(906, 849), (647, 819), (662, 823), (678, 833), (693, 837), (712, 845), (716, 847), (722, 853), (726, 857), (727, 861), (728, 863), (738, 0)],
  [(906, 849), (659, 823), (705, 845), (706, 847), (738, 0)],
  [(881, 479), (882, 455), (906, 849), (907, 125), (918, 131), (919, 449), (917, 437), (920, 108), (26, 107), (32, 111), (43, 135), (871, 444), (449, 441), (475, 467), (478, 473), (901, 837), (924, 843), (912, 840), (658, 823), (700, 845), (701, 847), (738, 0)],
  [(923, 855), (917, 437), (925, 818), (643, 841), (644, 843), (921, 0)],
  [(918, 131), (919, 449), (917, 437), (926, 860), (650, 819), (695, 837), (703, 841), (710, 843), (913, 0)],
  [(923, 855), (680, 833), (704, 841), (711, 843), (725, 853), (730, 857), (917, 437), (922, 0)],
  [(923, 855), (673, 833), (682, 841), (683, 843), (685, 853), (686, 857), (917, 437), (922, 0)],
  [(784, 477), (789, 461), (855, 463), (882, 455), (906, 849), (919, 449), (923, 855), (648, 819), (663, 823), (671, 831), (686, 835), (702, 841), (709, 843), (723, 853), (729, 859), (730, 863), (760, 0)],
  [(881, 479), (882, 455), (906, 849), (907, 125), (918, 131), (919, 449), (923, 855), (917, 437), (920, 108), (928, 863), (929, 835), (26, 107), (32, 111), (43, 135), (871, 444), (449, 441), (475, 467), (478, 473), (930, 857), (927, 832), (639, 819), (674, 841), (675, 843), (905, 0)],
  [(923, 855), (928, 863), (931, 852), (646, 819), (661, 823), (677, 833), (692, 837), (698, 839), (708, 843), (715, 847), (723, 857), (724, 859), (777, 0)],
  [(881, 479), (882, 455), (915, 139), (918, 131), (919, 449), (932, 98), (896, 143), (0, 97), (7, 107), (8, 109), (9, 111), (10, 113), (12, 117), (13, 119), (14, 121), (15, 123), (22, 137), (899, 437), (870, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 859 then (if i < 819 then (if i < 799 then hintsAtPart0[i-779]?.getD [] else hintsAtPart1[i-799]?.getD []) else (if i < 839 then hintsAtPart2[i-819]?.getD [] else hintsAtPart3[i-839]?.getD [])) else (if i < 899 then (if i < 879 then hintsAtPart4[i-859]?.getD [] else hintsAtPart5[i-879]?.getD []) else (if i < 919 then hintsAtPart6[i-899]?.getD [] else hintsAtPart7[i-919]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (779+i)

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
theorem allSeedsChunk768 : (List.range' 768 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 779) : testSeed i = true := by
  have partition : List.range 779 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 16) ++ (List.range' 752 16) ++ (List.range' 768 11) := by decide +kernel
  have all : (List.range 779).all testSeed = true := by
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
theorem allRupChunk144 : (List.range' 144 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 155) : testRup i = true := by
  have partition : List.range 155 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 11) := by decide +kernel
  have all : (List.range 155).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 779 933 allSeeds
  · intro j lo hi
    have check := allRup (j-779) (by omega)
    have e : 779+(j-779) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30668_aux

theorem PEqualNP.Outside.L_lib_30668 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [15, 16], [5, 17], [18, 19], [7, 20], [8, 9], [21, 22], [0, 10], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [4, 5, 16], [4, 5], [5, 6], [6, 7, 19], [6, 7], [7, 8], [9, 10, 22], [9, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 24 →
      (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 14 ∧ q 0 = 21 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30668_aux.verified M hM
