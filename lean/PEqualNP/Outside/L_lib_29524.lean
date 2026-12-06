import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29524_aux
def base : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [4, 5], [5, 6], [6, 7], [7, 8], [8, 15], [0, 16], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [0, 8], [0, 1]]
def n : ℕ := 17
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
  [71, 75],
  [71, 91],
  [71, 101],
  [75, 77],
  [75, 81],
  [75, 85],
  [75, 89],
  [75, 91],
  [75, 93],
  [75, 101],
  [77, 91],
  [81, 91],
  [85, 91],
  [87, 91],
  [89, 101],
  [91, 93],
  [91, 101],
  [103, 105],
  [103, 115],
  [103, 119]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [103, 121],
  [103, 125],
  [103, 127],
  [103, 129],
  [103, 135],
  [105, 107],
  [105, 117],
  [105, 121],
  [105, 129],
  [105, 133],
  [107, 115],
  [107, 119],
  [107, 123],
  [107, 125],
  [107, 127],
  [107, 129],
  [107, 135],
  [115, 117],
  [115, 121],
  [115, 129]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [115, 133],
  [117, 119],
  [117, 121],
  [117, 125],
  [117, 127],
  [117, 129],
  [117, 135],
  [119, 121],
  [119, 129],
  [119, 133],
  [121, 123],
  [121, 125],
  [121, 127],
  [121, 129],
  [121, 133],
  [121, 135],
  [123, 129],
  [125, 127],
  [125, 129],
  [125, 133]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [127, 129],
  [127, 133],
  [129, 133],
  [129, 135],
  [133, 135],
  [137, 143],
  [139, 143],
  [139, 151],
  [139, 153],
  [139, 161],
  [139, 163],
  [139, 167],
  [139, 169],
  [143, 151],
  [143, 153],
  [143, 157],
  [143, 161],
  [143, 167],
  [143, 169],
  [151, 159]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [151, 169],
  [153, 161],
  [153, 167],
  [153, 169],
  [157, 161],
  [157, 167],
  [157, 169],
  [159, 161],
  [159, 167],
  [159, 169],
  [161, 169],
  [163, 169],
  [167, 169],
  [205, 207],
  [205, 211],
  [205, 215],
  [205, 227],
  [205, 237],
  [207, 209],
  [207, 213]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [207, 223],
  [207, 225],
  [207, 227],
  [207, 229],
  [207, 231],
  [207, 233],
  [207, 235],
  [207, 237],
  [209, 211],
  [209, 215],
  [209, 227],
  [209, 237],
  [211, 213],
  [211, 223],
  [211, 225],
  [211, 227],
  [211, 229],
  [211, 231],
  [211, 233],
  [211, 235]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [211, 237],
  [213, 215],
  [213, 223],
  [213, 227],
  [213, 237],
  [215, 223],
  [215, 225],
  [215, 227],
  [215, 229],
  [215, 231],
  [215, 233],
  [215, 235],
  [215, 237],
  [223, 225],
  [223, 227],
  [223, 231],
  [223, 233],
  [223, 235],
  [223, 237],
  [225, 227]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [225, 237],
  [227, 229],
  [227, 233],
  [227, 235],
  [227, 237],
  [229, 237],
  [231, 237],
  [233, 237],
  [235, 237],
  [275, 277],
  [275, 279],
  [275, 281],
  [275, 283],
  [275, 285],
  [275, 293],
  [275, 297],
  [275, 301],
  [275, 303],
  [277, 279],
  [277, 283]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [277, 287],
  [277, 291],
  [277, 295],
  [277, 303],
  [279, 281],
  [279, 285],
  [279, 287],
  [279, 291],
  [279, 293],
  [279, 295],
  [279, 297],
  [279, 301],
  [279, 303],
  [281, 283],
  [281, 287],
  [281, 303],
  [283, 285],
  [283, 287],
  [283, 291],
  [283, 293]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [283, 295],
  [283, 297],
  [283, 299],
  [283, 301],
  [283, 303],
  [285, 287],
  [285, 303],
  [287, 293],
  [287, 295],
  [287, 297],
  [287, 299],
  [287, 301],
  [291, 293],
  [291, 297],
  [291, 299],
  [291, 301],
  [291, 303],
  [293, 303],
  [295, 297],
  [295, 301]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [295, 303],
  [297, 303],
  [299, 303],
  [301, 303],
  [409, 417],
  [409, 427],
  [409, 431],
  [409, 435],
  [409, 437],
  [417, 419],
  [417, 423],
  [417, 439],
  [419, 427],
  [419, 431],
  [419, 435],
  [419, 437],
  [423, 427],
  [423, 431],
  [423, 435],
  [423, 437]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [427, 429],
  [427, 431],
  [427, 435],
  [427, 439],
  [429, 431],
  [429, 435],
  [429, 437],
  [431, 435],
  [431, 439],
  [435, 437],
  [435, 439],
  [437, 439],
  [549, 551],
  [549, 555],
  [549, 559],
  [549, 575],
  [551, 553],
  [551, 559],
  [551, 563],
  [551, 565]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [551, 567],
  [551, 569],
  [551, 573],
  [551, 575],
  [553, 555],
  [553, 559],
  [553, 563],
  [553, 569],
  [553, 575],
  [555, 563],
  [555, 565],
  [555, 567],
  [555, 569],
  [555, 571],
  [555, 573],
  [559, 563],
  [559, 565],
  [559, 567],
  [559, 569],
  [559, 571]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [559, 573],
  [563, 565],
  [563, 567],
  [563, 571],
  [563, 575],
  [565, 569],
  [565, 575],
  [567, 569],
  [567, 575],
  [569, 571],
  [569, 575],
  [571, 575],
  [573, 575],
  [138, 142, 152, 156, 158, 168],
  [206, 210, 214, 222, 226, 236],
  [550, 554, 558, 562, 568, 574],
  [138, 142, 156, 158, 162, 204, 208, 212, 222, 228, 232, 234, 236],
  [206, 210, 214, 224, 226, 230, 234, 236],
  [138, 142, 150, 152, 156, 160, 168],
  [102, 106, 116, 120, 124, 128, 132]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [204, 206, 208, 210, 212, 222, 224, 226, 228, 230, 232, 234, 236],
  [136, 138, 150, 152, 156, 160, 166, 168, 416, 426, 430, 434, 436],
  [408, 418, 422, 428, 430, 434, 438],
  [102, 104, 114, 116, 118, 122, 126, 128, 132, 134, 426, 430, 436],
  [138, 142, 160, 168, 204, 208, 212, 222, 224, 226, 230, 232, 234],
  [206, 210, 214, 222, 226, 228, 230, 276, 280, 284, 292, 300, 302],
  [274, 278, 282, 286, 292, 296, 298, 302],
  [214, 274, 276, 278, 280, 284, 290, 292, 294, 296, 298, 300, 302],
  [274, 278, 282, 286, 290, 296, 302],
  [210, 214, 230, 274, 276, 280, 284, 290, 292, 294, 296, 300, 302],
  [102, 106, 116, 120, 126, 128, 132],
  [408, 418, 422, 428, 434, 438],
  [204, 206, 210, 214, 222, 224, 228, 234, 236],
  [408, 418, 422, 426, 434, 438],
  [70, 76, 80, 84, 88, 90, 92, 100, 408, 418, 422, 426, 438],
  [70, 74, 88, 90, 102, 106, 114, 116, 118, 120, 126, 132, 134],
  [70, 74, 76, 80, 84, 86, 92, 100],
  [274, 278, 282, 286, 290, 294, 302],
  [74, 90, 102, 104, 106, 114, 116, 118, 120, 122, 126, 132, 134],
  [142, 150, 152, 160, 162, 166, 274, 276, 280, 290, 292, 294, 300]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [104, 114, 118, 120, 126, 128, 134, 408, 422, 428, 430, 436, 438],
  [142, 152, 162, 168, 548, 552, 558, 562, 564, 566, 568, 572, 574],
  [550, 554, 558, 564, 566, 570, 574],
  [150, 152, 166, 168, 548, 550, 552, 562, 564, 566, 568, 570, 572],
  [125],
  [115],
  [90, 92, 100, 408, 418, 422, 426, 438, 102, 104, 106, 116, 118, 120, 122, 126, 132, 134],
  [92, 100, 408, 418, 422, 426, 438, 102, 104, 106, 116, 118, 120, 122, 126, 132, 134],
  [100, 408, 418, 422, 426, 438, 102, 104, 106, 116, 118, 120, 122, 126, 132, 134],
  [101, 106, 102, 116, 118, 120, 126, 132, 134],
  [408, 418, 422, 438, 102, 104, 106, 116, 118, 120, 122, 126, 132, 134],
  [427],
  [105],
  [107, 430, 128, 102, 132, 126, 116, 436],
  [430, 126, 128, 102, 132, 116, 436],
  [431],
  [121, 436],
  [167],
  [138, 152, 142, 156, 168],
  [565]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [551, 562, 168, 152, 162, 150, 142, 568, 574],
  [553],
  [555, 150, 152, 562, 550, 168, 568],
  [150, 152, 168, 562, 550, 568, 574],
  [235],
  [236, 206, 210, 222, 226],
  [237, 160, 168, 138, 142],
  [213],
  [550, 562, 152, 168, 150, 568],
  [562, 568, 168, 162, 150, 142, 152],
  [563],
  [569],
  [233],
  [211, 168, 142, 160, 138],
  [226, 222, 142, 160, 138, 168],
  [222, 142, 160, 138, 168],
  [223],
  [169, 208, 228, 204, 236],
  [119],
  [437]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [422, 408, 128, 126, 134, 438, 418],
  [143, 416, 434],
  [161],
  [142, 168],
  [434, 168],
  [127],
  [128, 422, 408, 438, 418],
  [435],
  [207],
  [229],
  [211],
  [236],
  [302, 276, 282, 292, 296, 298, 284, 280, 278],
  [276, 294, 292, 280, 282, 296, 298, 284, 278],
  [277],
  [287],
  [278, 296, 280, 282, 298, 292, 274],
  [279],
  [301],
  [282, 296, 302, 274, 292]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [283],
  [297],
  [302, 292],
  [292],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 1, 3),
  (1, 2, 1, 11),
  (1, 2, 1, 16),
  (1, 2, 3, 4),
  (1, 2, 3, 6),
  (1, 2, 3, 8),
  (1, 2, 3, 10),
  (1, 2, 3, 11),
  (1, 2, 3, 12),
  (1, 2, 3, 16),
  (1, 2, 4, 11),
  (1, 2, 6, 11),
  (1, 2, 8, 11),
  (1, 2, 9, 11),
  (1, 2, 10, 16),
  (1, 2, 11, 12),
  (1, 2, 11, 16),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 16),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 13),
  (1, 3, 1, 15),
  (1, 3, 2, 6),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 16),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 6, 15),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 16),
  (1, 3, 8, 9),
  (1, 3, 8, 13),
  (1, 3, 8, 15),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 10, 13),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 15)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 12, 13),
  (1, 3, 12, 15),
  (1, 3, 13, 15),
  (1, 3, 13, 16),
  (1, 3, 15, 16),
  (1, 4, 0, 3),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 10),
  (1, 4, 3, 12),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 7, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 7, 16),
  (1, 4, 8, 12),
  (1, 4, 8, 15),
  (1, 4, 8, 16),
  (1, 4, 10, 12),
  (1, 4, 10, 15),
  (1, 4, 10, 16),
  (1, 4, 11, 12),
  (1, 4, 11, 15),
  (1, 4, 11, 16),
  (1, 4, 12, 16),
  (1, 4, 13, 16),
  (1, 4, 15, 16),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 11),
  (1, 6, 0, 16),
  (1, 6, 1, 2),
  (1, 6, 1, 4)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 14),
  (1, 6, 1, 15),
  (1, 6, 1, 16),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 11),
  (1, 6, 2, 16),
  (1, 6, 3, 4),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 3, 15)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 3, 16),
  (1, 6, 4, 5),
  (1, 6, 4, 9),
  (1, 6, 4, 11),
  (1, 6, 4, 16),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 16),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 6, 9, 14),
  (1, 6, 9, 15),
  (1, 6, 9, 16),
  (1, 6, 10, 11)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 10, 16),
  (1, 6, 11, 12),
  (1, 6, 11, 14),
  (1, 6, 11, 15),
  (1, 6, 11, 16),
  (1, 6, 12, 16),
  (1, 6, 13, 16),
  (1, 6, 14, 16),
  (1, 6, 15, 16),
  (1, 8, 1, 2),
  (1, 8, 1, 3),
  (1, 8, 1, 4),
  (1, 8, 1, 5),
  (1, 8, 1, 6),
  (1, 8, 1, 10),
  (1, 8, 1, 12),
  (1, 8, 1, 14),
  (1, 8, 1, 15),
  (1, 8, 2, 3),
  (1, 8, 2, 5)
]

def keysAtPart8 : Array (Key) := #[
  (1, 8, 2, 7),
  (1, 8, 2, 9),
  (1, 8, 2, 11),
  (1, 8, 2, 15),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 9),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 14),
  (1, 8, 3, 15),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 15),
  (1, 8, 5, 6),
  (1, 8, 5, 7),
  (1, 8, 5, 9),
  (1, 8, 5, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 5, 15),
  (1, 8, 6, 7),
  (1, 8, 6, 15),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 9, 10),
  (1, 8, 9, 12),
  (1, 8, 9, 13),
  (1, 8, 9, 14),
  (1, 8, 9, 15),
  (1, 8, 10, 15),
  (1, 8, 11, 12),
  (1, 8, 11, 14)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 11, 15),
  (1, 8, 12, 15),
  (1, 8, 13, 15),
  (1, 8, 14, 15),
  (1, 12, 0, 4),
  (1, 12, 0, 9),
  (1, 12, 0, 11),
  (1, 12, 0, 13),
  (1, 12, 0, 14),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 15),
  (1, 12, 5, 9),
  (1, 12, 5, 11),
  (1, 12, 5, 13),
  (1, 12, 5, 14),
  (1, 12, 7, 9),
  (1, 12, 7, 11),
  (1, 12, 7, 13),
  (1, 12, 7, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 9, 13),
  (1, 12, 9, 15),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 13),
  (1, 12, 11, 15),
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 14, 15),
  (1, 16, 2, 3),
  (1, 16, 2, 5),
  (1, 16, 2, 7),
  (1, 16, 2, 15),
  (1, 16, 3, 4),
  (1, 16, 3, 7),
  (1, 16, 3, 9),
  (1, 16, 3, 10)
]

def keysAtPart12 : Array (Key) := #[
  (1, 16, 3, 11),
  (1, 16, 3, 12),
  (1, 16, 3, 14),
  (1, 16, 3, 15),
  (1, 16, 4, 5),
  (1, 16, 4, 7),
  (1, 16, 4, 9),
  (1, 16, 4, 12),
  (1, 16, 4, 15),
  (1, 16, 5, 9),
  (1, 16, 5, 10),
  (1, 16, 5, 11),
  (1, 16, 5, 12),
  (1, 16, 5, 13),
  (1, 16, 5, 14),
  (1, 16, 7, 9),
  (1, 16, 7, 10),
  (1, 16, 7, 11),
  (1, 16, 7, 12),
  (1, 16, 7, 13)
]

def keysAtPart13 : Array (Key) := #[
  (1, 16, 7, 14),
  (1, 16, 9, 10),
  (1, 16, 9, 11),
  (1, 16, 9, 13),
  (1, 16, 9, 15),
  (1, 16, 10, 12),
  (1, 16, 10, 15),
  (1, 16, 11, 12),
  (1, 16, 11, 15),
  (1, 16, 12, 13),
  (1, 16, 12, 15),
  (1, 16, 13, 15),
  (1, 16, 14, 15),
  (2, 68970, 0, 0),
  (2, 68522, 0, 0),
  (2, 37547, 0, 0),
  (2, 11370, 0, 0),
  (2, 109994, 0, 0),
  (2, 71146, 0, 0),
  (2, 43701, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 96, 0, 0),
  (2, 103907, 0, 0),
  (2, 44205, 0, 0),
  (2, 112115, 0, 0),
  (2, 69738, 0, 0),
  (2, 15274, 0, 0),
  (2, 111787, 0, 0),
  (2, 416, 0, 0),
  (2, 103083, 0, 0),
  (2, 8616, 0, 0),
  (2, 45749, 0, 0),
  (2, 42157, 0, 0),
  (2, 104363, 0, 0),
  (2, 41645, 0, 0),
  (2, 33453, 0, 0),
  (2, 103413, 0, 0),
  (2, 36005, 0, 0),
  (2, 101035, 0, 0),
  (2, 104439, 0, 0),
  (2, 45544, 0, 0)
]

def keysAtPart15 : Array (Key) := #[
  (2, 78706, 0, 0),
  (2, 74088, 0, 0),
  (2, 44203, 0, 0),
  (2, 98784, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(21, 103), (33, 107), (43, 117), (51, 121), (57, 127), (58, 129), (59, 133), (290, 0)],
  [(304, 125), (18, 103), (30, 107), (37, 117), (38, 121), (39, 129), (40, 133), (279, 0)],
  [(305, 115), (298, 74), (0, 71), (3, 77), (4, 81), (5, 85), (6, 89), (294, 0)],
  [(306, 90), (1, 71), (7, 75), (10, 77), (11, 81), (12, 85), (13, 87), (296, 0)],
  [(305, 115), (307, 92), (8, 75), (15, 91), (298, 0)],
  [(305, 115), (2, 71), (9, 75), (14, 89), (16, 91), (295, 0)],
  [(309, 101), (308, 426), (220, 429), (222, 435), (291, 0)],
  [(205, 409), (212, 419), (216, 423), (220, 429), (221, 431), (222, 435), (223, 439), (282, 0)],
  [(304, 125), (17, 103), (25, 107), (26, 117), (27, 121), (28, 129), (29, 133), (279, 0)],
  [(305, 115), (311, 427), (312, 105), (31, 119), (32, 123), (36, 135), (283, 0)],
  [(304, 125), (305, 115), (311, 427), (312, 105), (313, 107), (279, 120), (47, 119), (50, 123), (55, 135), (283, 0)],
  [(206, 409), (213, 419), (217, 423), (224, 429), (227, 435), (228, 439), (291, 0)],
  [(315, 431), (20, 103), (42, 117), (52, 127), (53, 129), (54, 133), (314, 0)],
  [(71, 139), (77, 143), (82, 153), (85, 157), (88, 159), (92, 169), (273, 0)],
  [(273, 158), (79, 151), (87, 161), (278, 0)],
  [(239, 551), (250, 555), (256, 559), (261, 563), (265, 569), (266, 575), (275, 0)],
  [(319, 565), (232, 549), (236, 553), (237, 559), (240, 567), (242, 573), (301, 0)],
  [(236, 551), (244, 555), (245, 559), (246, 563), (247, 569), (248, 575), (275, 0)],
  [(317, 167), (319, 565), (321, 553), (233, 549), (251, 567), (253, 571), (254, 573), (303, 0)],
  [(317, 167), (319, 565), (321, 553), (322, 555), (275, 558), (234, 549), (257, 567), (259, 571), (260, 573), (303, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(106, 207), (119, 211), (131, 215), (137, 223), (143, 227), (148, 237), (274, 0)],
  [(324, 235), (274, 214), (95, 205), (109, 209), (121, 213), (126, 225), (128, 229), (129, 231), (130, 233), (280, 0)],
  [(324, 235), (97, 205), (111, 209), (124, 213), (138, 223), (140, 225), (144, 227), (146, 231), (147, 233), (284, 0)],
  [(99, 207), (112, 211), (121, 215), (122, 223), (123, 227), (124, 237), (274, 0)],
  [(317, 167), (319, 565), (321, 553), (323, 574), (235, 549), (268, 567), (271, 571), (272, 573), (303, 0)],
  [(328, 550), (243, 575), (320, 0)],
  [(319, 565), (238, 551), (249, 555), (255, 559), (262, 567), (263, 571), (264, 575), (302, 0)],
  [(319, 565), (241, 551), (252, 555), (258, 559), (267, 567), (269, 571), (270, 575), (302, 0)],
  [(105, 207), (118, 211), (130, 215), (136, 223), (142, 227), (147, 237), (274, 0)],
  [(324, 235), (327, 213), (332, 233), (94, 205), (108, 209), (113, 223), (114, 225), (115, 227), (117, 231), (284, 0)],
  [(324, 235), (327, 213), (332, 233), (326, 237), (333, 211), (325, 206), (93, 205), (98, 209), (101, 225), (104, 231), (284, 0)],
  [(324, 235), (326, 237), (333, 211), (334, 226), (96, 205), (102, 207), (127, 215), (139, 225), (141, 229), (292, 0)],
  [(324, 235), (100, 207), (113, 211), (125, 215), (133, 225), (134, 227), (135, 231), (138, 237), (277, 0)],
  [(324, 235), (327, 213), (332, 233), (336, 223), (72, 139), (78, 143), (86, 157), (89, 159), (91, 163), (276, 0)],
  [(304, 125), (19, 103), (31, 107), (41, 117), (47, 121), (48, 129), (49, 133), (279, 0)],
  [(315, 431), (208, 409), (215, 419), (219, 423), (226, 429), (229, 435), (231, 439), (282, 0)],
  [(305, 115), (311, 427), (312, 105), (315, 431), (338, 119), (339, 437), (293, 434), (316, 121), (225, 429), (300, 0)],
  [(311, 427), (315, 431), (317, 167), (339, 437), (65, 137), (66, 139), (73, 151), (74, 153), (75, 157), (76, 161), (78, 169), (281, 0)],
  [(69, 139), (76, 143), (81, 153), (84, 157), (90, 169), (318, 0)],
  [(330, 563), (331, 569), (336, 223), (342, 161), (335, 138), (67, 151), (68, 153), (70, 163), (329, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(311, 427), (343, 142), (341, 416), (204, 409), (209, 419), (210, 423), (211, 439), (293, 0)],
  [(304, 125), (22, 103), (34, 107), (44, 117), (52, 121), (60, 129), (61, 133), (279, 0)],
  [(304, 125), (339, 437), (345, 127), (316, 121), (340, 134), (24, 103), (36, 107), (46, 117), (64, 133), (279, 0)],
  [(312, 105), (338, 119), (339, 437), (345, 127), (207, 409), (214, 419), (218, 423), (230, 439), (316, 121), (346, 128), (23, 103), (35, 107), (45, 117), (56, 123), (62, 133), (63, 135), (310, 0)],
  [(347, 435), (93, 205), (98, 209), (103, 229), (107, 237), (344, 168), (337, 0)],
  [(336, 223), (348, 207), (116, 211), (128, 215), (141, 227), (145, 237), (274, 0)],
  [(347, 435), (349, 229), (94, 205), (108, 209), (120, 237), (344, 168), (337, 0)],
  [(324, 235), (327, 213), (332, 233), (336, 223), (347, 435), (348, 207), (349, 229), (350, 211), (344, 168), (325, 226), (72, 139), (78, 143), (86, 157), (89, 159), (91, 163), (96, 205), (110, 209), (276, 0)],
  [(336, 223), (348, 207), (349, 229), (350, 211), (351, 236), (132, 215), (144, 227), (146, 231), (285, 300), (156, 275), (191, 287), (286, 0)],
  [(317, 167), (342, 161), (347, 435), (352, 302), (344, 168), (157, 275), (196, 291), (203, 301), (78, 143), (80, 151), (83, 153), (91, 163), (299, 0)],
  [(149, 275), (158, 279), (159, 283), (160, 287), (161, 291), (162, 295), (163, 303), (297, 0)],
  [(354, 277), (166, 279), (174, 281), (177, 283), (185, 285), (187, 293), (188, 295), (189, 297), (190, 299), (353, 0)],
  [(354, 277), (355, 287), (286, 302), (186, 285), (200, 295), (353, 0)],
  [(350, 211), (351, 236), (354, 277), (150, 275), (164, 281), (165, 285), (167, 291), (168, 293), (169, 295), (170, 297), (171, 301), (172, 303), (132, 215), (146, 231), (289, 0)],
  [(355, 287), (357, 279), (156, 275), (183, 283), (195, 291), (199, 295), (203, 303), (297, 0)],
  [(355, 287), (357, 279), (286, 298), (288, 290), (194, 0)],
  [(351, 236), (354, 277), (357, 279), (358, 301), (152, 275), (173, 281), (176, 285), (178, 291), (179, 293), (180, 295), (181, 297), (182, 299), (184, 303), (132, 215), (287, 0)],
  [(355, 287), (357, 279), (360, 283), (155, 275), (193, 291), (198, 295), (201, 303), (297, 0)],
  [(336, 223), (348, 207), (349, 229), (350, 211), (351, 236), (354, 277), (358, 301), (360, 283), (361, 297), (132, 215), (144, 227), (146, 231), (359, 274), (151, 281), (153, 285), (285, 0)],
  [(357, 279), (360, 283), (361, 297), (362, 302), (157, 275), (175, 281), (202, 299), (356, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(355, 287), (357, 279), (360, 283), (361, 297), (363, 292), (154, 275), (192, 291), (197, 303), (288, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 344 then (if i < 324 then hintsAtPart0[i-304]?.getD [] else hintsAtPart1[i-324]?.getD []) else (if i < 364 then hintsAtPart2[i-344]?.getD [] else hintsAtPart3[i-364]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (304+i)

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
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 304) : testSeed i = true := by
  have partition : List.range 304 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) := by decide +kernel
  have all : (List.range 304).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288]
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
theorem allRupChunk60 : (List.range' 60 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 61) : testRup i = true := by
  have partition : List.range 61 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 1) := by decide +kernel
  have all : (List.range 61).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 304 364 allSeeds
  · intro j lo hi
    have check := allRup (j-304) (by omega)
    have e : 304+(j-304) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29524_aux

theorem PEqualNP.Outside.L_lib_29524 :
    let N : List (List ℕ) := [[9, 10], [11, 12], [13, 14], [4, 5], [5, 6], [6, 7], [7, 8], [8, 15], [0, 16], [1, 2, 10], [1, 2], [2, 3, 12], [2, 3], [3, 4, 14], [3, 4], [0, 8], [0, 1]]
    ∀ M : List (List ℕ), M.length = 17 →
      (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29524_aux.verified M hM
