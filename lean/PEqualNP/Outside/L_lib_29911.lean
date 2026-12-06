import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29911_aux
def base : List (List ℕ) := [[1, 6], [3, 4], [0, 14], [4, 5], [5, 10], [7, 12], [1, 8], [0, 2], [3, 9], [1, 3], [5, 11], [5, 7], [7, 13], [2, 7], [0, 1]]
def n : ℕ := 15
def s : ℕ := 2
def t : ℕ := 6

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
  [7, 9],
  [7, 15],
  [7, 17],
  [7, 19],
  [7, 21],
  [7, 23],
  [7, 29],
  [9, 11],
  [9, 17],
  [9, 19],
  [9, 25],
  [9, 27],
  [11, 15],
  [11, 17],
  [11, 19],
  [11, 21],
  [11, 23],
  [11, 29],
  [15, 17],
  [15, 19]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [15, 25],
  [15, 27],
  [17, 19],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [17, 29],
  [19, 21],
  [19, 23],
  [19, 25],
  [19, 29],
  [21, 25],
  [21, 27],
  [23, 25],
  [23, 27],
  [25, 29],
  [27, 29],
  [31, 35],
  [31, 41]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [31, 43],
  [31, 45],
  [31, 47],
  [31, 49],
  [31, 51],
  [31, 53],
  [31, 55],
  [31, 57],
  [31, 59],
  [35, 43],
  [35, 47],
  [41, 43],
  [41, 45],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 53],
  [43, 45],
  [43, 47],
  [43, 49]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [43, 51],
  [43, 53],
  [43, 55],
  [43, 57],
  [43, 59],
  [45, 47],
  [45, 51],
  [45, 53],
  [47, 51],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [49, 51],
  [49, 53],
  [51, 53],
  [91, 93],
  [91, 95],
  [91, 119],
  [93, 95]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [93, 105],
  [93, 107],
  [93, 109],
  [93, 111],
  [93, 113],
  [93, 115],
  [93, 117],
  [93, 119],
  [95, 103],
  [95, 105],
  [95, 107],
  [95, 109],
  [95, 111],
  [95, 113],
  [95, 115],
  [95, 117],
  [105, 119],
  [109, 115],
  [109, 119],
  [111, 115]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [111, 117],
  [111, 119],
  [113, 115],
  [113, 117],
  [113, 119],
  [115, 117],
  [115, 119],
  [117, 119],
  [121, 123],
  [121, 125],
  [121, 127],
  [121, 133],
  [121, 135],
  [121, 137],
  [121, 143],
  [121, 145],
  [121, 147],
  [121, 149],
  [123, 127],
  [123, 133]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [123, 135],
  [123, 137],
  [123, 143],
  [125, 127],
  [125, 133],
  [125, 135],
  [125, 137],
  [125, 143],
  [127, 135],
  [127, 143],
  [127, 145],
  [127, 147],
  [127, 149],
  [133, 135],
  [133, 143],
  [133, 145],
  [133, 147],
  [133, 149],
  [135, 137],
  [135, 145]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [135, 147],
  [135, 149],
  [137, 143],
  [137, 145],
  [137, 147],
  [137, 149],
  [139, 143],
  [143, 145],
  [143, 147],
  [143, 149],
  [151, 153],
  [151, 155],
  [151, 159],
  [151, 169],
  [151, 171],
  [151, 173],
  [151, 177],
  [151, 179],
  [153, 157],
  [153, 163]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [153, 167],
  [153, 169],
  [155, 157],
  [155, 163],
  [155, 167],
  [155, 169],
  [155, 177],
  [157, 159],
  [157, 171],
  [157, 173],
  [157, 177],
  [157, 179],
  [159, 163],
  [159, 167],
  [159, 169],
  [163, 169],
  [163, 171],
  [163, 173],
  [163, 177],
  [163, 179]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [167, 169],
  [167, 171],
  [167, 173],
  [167, 177],
  [167, 179],
  [169, 171],
  [169, 173],
  [169, 179],
  [173, 177],
  [213, 217],
  [213, 221],
  [213, 227],
  [213, 229],
  [213, 235],
  [213, 237],
  [213, 239],
  [217, 219],
  [217, 229],
  [217, 231],
  [217, 233]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [217, 235],
  [217, 237],
  [217, 239],
  [219, 227],
  [219, 229],
  [219, 237],
  [221, 231],
  [221, 239],
  [227, 231],
  [227, 233],
  [227, 239],
  [229, 231],
  [229, 233],
  [229, 235],
  [229, 237],
  [229, 239],
  [231, 235],
  [231, 237],
  [231, 239],
  [233, 237]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [235, 239],
  [237, 239],
  [271, 299],
  [275, 279],
  [275, 283],
  [275, 287],
  [275, 291],
  [275, 293],
  [279, 281],
  [279, 295],
  [279, 297],
  [279, 299],
  [281, 283],
  [281, 287],
  [281, 293],
  [281, 299],
  [283, 295],
  [283, 297],
  [285, 287],
  [285, 299]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [287, 291],
  [287, 293],
  [287, 295],
  [287, 297],
  [287, 299],
  [291, 293],
  [291, 297],
  [291, 299],
  [293, 295],
  [293, 297],
  [293, 299],
  [295, 299],
  [301, 303],
  [301, 305],
  [301, 307],
  [301, 313],
  [301, 317],
  [301, 319],
  [301, 325],
  [301, 327]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [301, 329],
  [303, 307],
  [303, 313],
  [303, 315],
  [303, 317],
  [305, 307],
  [305, 313],
  [305, 315],
  [305, 317],
  [307, 315],
  [307, 325],
  [307, 327],
  [307, 329],
  [313, 315],
  [313, 325],
  [313, 327],
  [313, 329],
  [315, 317],
  [315, 325],
  [315, 327]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [315, 329],
  [317, 325],
  [317, 327],
  [317, 329],
  [331, 333],
  [331, 335],
  [331, 337],
  [331, 343],
  [331, 347],
  [331, 349],
  [331, 355],
  [331, 357],
  [331, 359],
  [333, 337],
  [333, 343],
  [333, 347],
  [335, 337],
  [335, 343],
  [335, 347],
  [337, 343]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [337, 349],
  [337, 355],
  [337, 357],
  [337, 359],
  [343, 349],
  [343, 355],
  [343, 357],
  [343, 359],
  [347, 349],
  [347, 355],
  [347, 357],
  [347, 359],
  [349, 355],
  [349, 359],
  [361, 363],
  [361, 365],
  [361, 369],
  [361, 381],
  [361, 383],
  [361, 389]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [363, 367],
  [363, 373],
  [363, 377],
  [363, 379],
  [365, 367],
  [365, 373],
  [365, 377],
  [365, 379],
  [367, 369],
  [367, 381],
  [367, 383],
  [367, 389],
  [369, 373],
  [369, 377],
  [369, 379],
  [373, 381],
  [373, 383],
  [373, 389],
  [377, 381],
  [377, 383]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [377, 389],
  [379, 381],
  [379, 383],
  [379, 389],
  [391, 393],
  [391, 399],
  [391, 411],
  [391, 413],
  [391, 419],
  [393, 397],
  [393, 399],
  [393, 407],
  [393, 409],
  [393, 411],
  [393, 413],
  [393, 419],
  [397, 399],
  [397, 411],
  [397, 413],
  [397, 419]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [399, 407],
  [399, 409],
  [399, 419],
  [407, 411],
  [407, 413],
  [407, 419],
  [409, 411],
  [409, 413],
  [409, 419],
  [411, 419],
  [413, 419],
  [425, 433],
  [427, 433],
  [429, 433],
  [429, 437],
  [429, 439],
  [431, 433],
  [433, 435],
  [433, 439],
  [433, 441]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [433, 443],
  [433, 445],
  [433, 447],
  [435, 437],
  [435, 439],
  [437, 441],
  [437, 443],
  [439, 441],
  [439, 443],
  [92, 94, 110, 114, 116, 118],
  [274, 278, 280, 284, 290, 292, 294, 296, 298],
  [152, 154, 158, 168, 170, 172, 176, 178],
  [362, 364, 368, 380, 382, 388],
  [392, 398, 410, 412, 418],
  [8, 14, 16, 18, 20, 22, 216, 220, 234, 236, 238],
  [6, 8, 14, 16, 18, 20, 22, 220, 234, 236, 238],
  [40, 42, 44, 46, 48, 50, 52, 212, 234, 236, 238],
  [16, 18, 30, 34, 40, 44, 50, 52, 54, 56, 58],
  [30, 42, 44, 46, 48, 50, 52],
  [30, 34, 40, 44, 46, 48, 50, 52, 54, 56, 58]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [8, 14, 20, 22, 216, 220, 226, 228, 234, 236, 238],
  [34, 40, 44, 50, 52, 54, 56, 58, 432, 436, 438],
  [428, 432, 434, 440, 442],
  [212, 218, 228, 230, 232, 234, 236, 238, 336, 342, 346],
  [6, 90, 94, 104, 106, 108, 110, 112, 114, 116, 118, 282],
  [274, 278, 280, 290, 294, 296, 298],
  [42, 46, 48, 120, 122, 124, 134, 142, 144, 146, 148],
  [300, 306, 312, 314, 316],
  [92, 94, 108, 110, 116, 118, 150, 156, 162, 166, 172],
  [92, 94, 110, 118, 150, 156, 162, 166, 168, 172, 176],
  [150, 152, 154, 158, 170, 172, 176, 178],
  [92, 94, 110, 112, 114, 118, 360, 366, 372, 376, 378],
  [40, 42, 44, 46, 50, 52, 54, 56, 212, 228, 238],
  [8, 14, 16, 18, 20, 22, 28, 216, 220, 234, 236],
  [42, 46, 48, 50, 300, 302, 304, 314, 324, 326, 328],
  [30, 40, 42, 44, 46, 50, 52],
  [8, 14, 20, 22, 28, 216, 220, 226, 228, 234, 236],
  [30, 42, 46, 48, 122, 124, 134, 142, 144, 146, 148],
  [30, 42, 46, 50, 302, 304, 314, 318, 324, 326, 328],
  [30, 42, 44, 46, 48, 50, 302, 304, 324, 326, 328]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [30, 42, 44, 46, 48, 52, 122, 124, 144, 146, 148],
  [390, 392, 398, 408, 410, 412, 424, 428, 434, 438, 440, 442],
  [126, 132, 136, 138, 144, 146, 390, 392, 398, 412, 418],
  [92, 94, 114, 116, 118],
  [42, 46, 50, 52, 330, 332, 334, 348, 354, 356, 358],
  [330, 336, 342, 346, 348],
  [330, 336, 342, 346, 354],
  [6, 10, 16, 18, 24, 26, 390, 398, 410, 412, 418],
  [40, 42, 46, 50, 52, 54, 56, 390, 392, 408, 418],
  [30, 42, 46, 50, 52, 332, 334, 348, 354, 356, 358],
  [274, 280, 294, 296, 298],
  [120, 126, 132, 134, 136, 142],
  [92, 94, 110, 112, 118, 150, 156, 162, 166, 168, 176],
  [90, 102, 104, 106, 108, 110, 112, 114, 274, 296, 298],
  [270, 274, 278, 280, 284, 290, 292, 294, 296, 424, 426, 428, 430, 434, 440, 442, 444, 446],
  [90, 92, 94, 104, 108, 110, 112, 114, 116, 424, 428, 430, 434, 438, 440, 442, 444, 446],
  [8, 10, 14, 20, 22, 24, 92, 102, 104, 110, 112, 114, 216, 226, 228, 236, 238],
  [126, 132, 136, 142, 144, 146, 390, 392, 398, 408, 418],
  [8, 10, 18, 20, 22, 24, 26, 92, 102, 108, 110, 112, 114, 116, 390, 396, 406, 418],
  [6, 8, 16, 20, 22, 278, 282, 286, 290, 292, 330, 334, 348, 354, 356, 358]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [212, 218, 230, 232, 238, 336, 342, 346, 348, 354, 356],
  [7, 216, 220, 234, 236, 238],
  [19, 14, 216, 220, 226, 228, 234, 236, 238],
  [25, 236, 234, 220, 216],
  [17, 216, 220, 226, 228, 234, 236],
  [135, 44, 30, 48, 52, 42, 46],
  [53, 300, 302, 304, 314, 324, 326, 328],
  [125],
  [121, 30, 48, 52, 42, 46, 44],
  [149],
  [143, 42, 52, 48, 46, 44, 30],
  [145],
  [137, 42, 46, 120, 134, 142, 48],
  [123],
  [43],
  [134, 120, 142, 46, 48],
  [439],
  [432, 44, 52, 34, 56, 58, 40, 50, 54],
  [337, 50, 52, 46],
  [359]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [347, 50, 52, 46],
  [50, 52, 46, 330, 348, 336],
  [52, 46, 330, 348, 336],
  [213, 58, 56, 54, 30, 34, 40, 44, 50, 52],
  [231, 19],
  [279],
  [433, 296, 274, 294, 280],
  [47, 432],
  [41],
  [237, 44, 46, 52, 50],
  [317, 48, 46, 50],
  [11, 234, 236, 220, 216],
  [390, 398, 16, 6, 18, 10, 26, 24, 418, 142, 136, 126, 146, 132, 408],
  [398, 418, 16, 6, 18, 10, 26, 24, 142, 136, 126, 146, 132, 408],
  [418, 408, 46, 54, 56, 50, 52, 16, 6, 18, 10, 26, 24, 142, 136, 126, 146, 132],
  [408, 136, 428, 434, 440, 442, 46, 54, 56, 50, 52, 16, 6, 18, 10, 26, 24, 142, 424, 126, 146, 132],
  [135, 142, 434, 440, 442, 46, 54, 56, 50, 52, 16, 6, 18, 10, 26, 24, 428, 424],
  [142, 6, 434, 440, 442, 46, 54, 56, 50, 52, 16, 428, 18, 10, 26, 24, 424, 48],
  [418, 390, 126, 146, 138, 132, 398, 392, 136, 52, 46, 54, 56, 50],
  [390, 392, 398, 424, 428, 434, 440, 442, 126, 146, 138, 132, 136, 52, 46, 54, 56, 50]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [392, 398, 424, 428, 434, 440, 442, 126, 146, 138, 132, 136, 52, 46, 54, 56, 50],
  [398, 6, 16, 24, 18, 10, 26, 424, 428, 434, 440, 442, 126, 146, 138, 132, 136, 52, 46, 54, 56, 50],
  [399, 54, 46, 52, 56, 50],
  [239, 8, 18, 16, 14, 28, 20, 22],
  [234, 14, 18, 6, 16, 8, 20, 238, 22, 46, 44, 52, 50],
  [27, 6, 46, 44, 50, 18, 52, 16],
  [235, 44, 46, 52, 50],
  [18, 16, 6, 10, 24, 46, 44, 50, 52],
  [238, 44, 46, 50, 52],
  [19, 236, 216, 220, 228, 226, 234],
  [44, 46, 50, 52],
  [343, 46, 52],
  [217, 336, 346, 342],
  [348, 46, 52, 50],
  [46, 50, 52],
  [349],
  [155, 110, 112, 118, 92, 94],
  [167],
  [163],
  [179, 110, 118, 94, 176, 172, 168, 92]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [151],
  [397],
  [47, 16, 18],
  [52, 46],
  [283, 433],
  [111],
  [274, 296, 433, 108, 90, 106, 112, 104, 102, 114],
  [168, 172, 176, 118, 94, 92, 112],
  [172, 176, 118, 94, 92, 112],
  [176, 112, 118, 94, 92],
  [377],
  [363, 114, 118, 94, 112, 92],
  [373],
  [115],
  [389, 94, 112, 118, 92],
  [367],
  [365, 94, 92, 118, 112],
  [379],
  [94, 118, 364, 112, 92, 388],
  [7, 47]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [93, 6, 282],
  [113],
  [347, 330, 22, 6, 20, 282, 286, 292, 8, 290, 16],
  [330, 336, 22, 6, 20, 282, 286, 292, 8, 290, 16],
  [237, 336, 346, 354, 356, 342],
  [297, 356, 22, 6, 20, 16, 330, 354, 8, 334],
  [337, 22, 16, 6, 20, 282, 8, 433, 108, 90, 106, 104, 102],
  [307, 46],
  [313, 46],
  [314, 46],
  [46],
  [287],
  [293],
  [117],
  [95, 274, 296],
  [94],
  [393, 18],
  [407],
  [391],
  [18, 418]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [239, 19],
  [291],
  [227, 336, 356, 354, 342, 346],
  [19],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 480 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD [])) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 3, 4),
  (1, 0, 3, 7),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 3, 11),
  (1, 0, 3, 14),
  (1, 0, 4, 5),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 5, 7),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 5, 11),
  (1, 0, 5, 14),
  (1, 0, 7, 8),
  (1, 0, 7, 9)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 14),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 0, 12, 14),
  (1, 0, 13, 14),
  (1, 1, 0, 2),
  (1, 1, 0, 5)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 2, 6),
  (1, 1, 2, 8),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 6, 10),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 6, 14),
  (1, 1, 7, 8),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 10, 11),
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 14),
  (1, 3, 1, 2)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 10),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 1, 14),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 7, 14),
  (1, 3, 9, 12),
  (1, 3, 9, 14),
  (1, 3, 10, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 10, 13),
  (1, 3, 10, 14),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 3, 13, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 11),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 1, 3),
  (1, 4, 1, 6)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 11),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 7),
  (1, 4, 2, 8),
  (1, 4, 2, 11),
  (1, 4, 3, 7),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 6, 7),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 7, 8),
  (1, 4, 7, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 9, 11),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 5, 0, 1),
  (1, 5, 0, 2),
  (1, 5, 0, 4),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 1, 3),
  (1, 5, 1, 6)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 2, 3),
  (1, 5, 2, 6),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 13),
  (1, 5, 3, 4),
  (1, 5, 3, 10),
  (1, 5, 3, 11),
  (1, 5, 3, 13),
  (1, 5, 3, 14),
  (1, 5, 4, 6),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 6, 9),
  (1, 5, 6, 10),
  (1, 5, 6, 11),
  (1, 5, 6, 13),
  (1, 5, 6, 14)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 8, 9),
  (1, 5, 8, 10),
  (1, 5, 8, 11),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 14),
  (1, 5, 11, 13),
  (1, 7, 1, 3),
  (1, 7, 1, 5),
  (1, 7, 1, 8),
  (1, 7, 1, 9),
  (1, 7, 1, 12),
  (1, 7, 1, 13),
  (1, 7, 1, 14),
  (1, 7, 3, 4),
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 3, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 3, 14),
  (1, 7, 4, 8),
  (1, 7, 4, 9),
  (1, 7, 4, 13),
  (1, 7, 5, 10),
  (1, 7, 5, 14),
  (1, 7, 8, 10),
  (1, 7, 8, 11),
  (1, 7, 8, 14),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 11, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 12, 14),
  (1, 7, 13, 14),
  (1, 9, 0, 14),
  (1, 9, 2, 4),
  (1, 9, 2, 6),
  (1, 9, 2, 8),
  (1, 9, 2, 10),
  (1, 9, 2, 11),
  (1, 9, 4, 5),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 11),
  (1, 9, 5, 14),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 7, 8),
  (1, 9, 7, 14)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 10, 11),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 14),
  (1, 10, 0, 1),
  (1, 10, 0, 2),
  (1, 10, 0, 3),
  (1, 10, 0, 6),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 12),
  (1, 10, 0, 13)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 0, 14),
  (1, 10, 1, 3),
  (1, 10, 1, 6),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 2, 3),
  (1, 10, 2, 6),
  (1, 10, 2, 7),
  (1, 10, 2, 8),
  (1, 10, 3, 7),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 6, 7),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 7, 8),
  (1, 10, 7, 12),
  (1, 10, 7, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 7, 14),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 11, 0, 1),
  (1, 11, 0, 2),
  (1, 11, 0, 3),
  (1, 11, 0, 6),
  (1, 11, 0, 8),
  (1, 11, 0, 9),
  (1, 11, 0, 12),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 1, 3),
  (1, 11, 1, 6),
  (1, 11, 1, 8),
  (1, 11, 2, 3),
  (1, 11, 2, 6),
  (1, 11, 2, 8),
  (1, 11, 3, 6)
]

def keysAtPart15 : Array (Key) := #[
  (1, 11, 3, 9),
  (1, 11, 3, 12),
  (1, 11, 3, 13),
  (1, 11, 3, 14),
  (1, 11, 6, 9),
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 6, 14),
  (1, 11, 8, 9),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 9, 12),
  (1, 11, 9, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 2),
  (1, 12, 0, 4),
  (1, 12, 0, 10),
  (1, 12, 0, 11),
  (1, 12, 0, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 1, 3),
  (1, 12, 1, 6),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 2, 3),
  (1, 12, 2, 6),
  (1, 12, 2, 8),
  (1, 12, 2, 9),
  (1, 12, 3, 4),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 14),
  (1, 12, 4, 6),
  (1, 12, 4, 8),
  (1, 12, 4, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 14),
  (1, 12, 8, 10),
  (1, 12, 8, 11)
]

def keysAtPart17 : Array (Key) := #[
  (1, 12, 8, 14),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 9, 14),
  (1, 13, 0, 1),
  (1, 13, 0, 4),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 0, 14),
  (1, 13, 1, 3),
  (1, 13, 1, 4),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 11),
  (1, 13, 1, 14),
  (1, 13, 3, 4),
  (1, 13, 3, 10),
  (1, 13, 3, 11),
  (1, 13, 3, 14)
]

def keysAtPart18 : Array (Key) := #[
  (1, 13, 4, 8),
  (1, 13, 4, 9),
  (1, 13, 4, 14),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 8, 14),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 9, 14),
  (1, 13, 10, 14),
  (1, 13, 11, 14),
  (1, 14, 2, 6),
  (1, 14, 3, 6),
  (1, 14, 4, 6),
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 5, 6),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 10)
]

def keysAtPart19 : Array (Key) := #[
  (1, 14, 6, 11),
  (1, 14, 6, 12),
  (1, 14, 6, 13),
  (1, 14, 7, 8),
  (1, 14, 7, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (2, 29750, 0, 0),
  (2, 31934, 0, 0),
  (2, 32406, 0, 0),
  (2, 27798, 0, 0),
  (2, 19606, 0, 0),
  (2, 28717, 0, 0),
  (2, 28709, 0, 0),
  (2, 28679, 0, 0),
  (2, 31933, 0, 0),
  (2, 28710, 0, 0),
  (2, 32701, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 29485, 0, 0),
  (2, 31932, 0, 0),
  (2, 29484, 0, 0),
  (2, 32279, 0, 0),
  (2, 32693, 0, 0),
  (2, 29758, 0, 0),
  (2, 31911, 0, 0),
  (2, 30230, 0, 0),
  (2, 26166, 0, 0),
  (2, 17462, 0, 0),
  (2, 31895, 0, 0),
  (2, 23606, 0, 0),
  (2, 16903, 0, 0),
  (2, 12333, 0, 0),
  (2, 30887, 0, 0),
  (2, 29190, 0, 0),
  (2, 13101, 0, 0),
  (2, 31910, 0, 0),
  (2, 31398, 0, 0),
  (2, 30758, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 29734, 0, 0),
  (2, 3735, 0, 0),
  (2, 18583, 0, 0),
  (2, 28726, 0, 0),
  (2, 29351, 0, 0),
  (2, 31766, 0, 0),
  (2, 28182, 0, 0),
  (2, 19605, 0, 0),
  (2, 17031, 0, 0),
  (2, 29350, 0, 0),
  (2, 28718, 0, 0),
  (2, 29206, 0, 0),
  (2, 19510, 0, 0),
  (2, 24590, 0, 0),
  (2, 15551, 0, 0),
  (2, 16055, 0, 0),
  (2, 25357, 0, 0),
  (2, 17047, 0, 0),
  (2, 16781, 0, 0),
  (2, 29349, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 19479, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 340 then (if i < 280 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))) else (if i < 400 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(0, 9), (1, 15), (2, 17), (3, 19), (4, 21), (5, 23), (394, 0)],
  [(9, 9), (28, 21), (29, 23), (400, 0)],
  [(10, 9), (20, 15), (25, 17), (30, 19), (32, 21), (34, 23), (36, 29), (413, 0)],
  [(8, 9), (18, 15), (23, 21), (24, 23), (27, 29), (416, 0)],
  [(120, 123), (125, 125), (139, 145), (140, 147), (141, 149), (420, 0)],
  [(61, 43), (69, 47), (74, 49), (75, 51), (414, 0)],
  [(109, 121), (123, 127), (124, 133), (125, 135), (126, 137), (127, 143), (431, 0)],
  [(447, 125), (108, 123), (112, 135), (114, 143), (115, 145), (116, 147), (117, 149), (417, 0)],
  [(117, 121), (132, 127), (137, 133), (141, 135), (145, 137), (149, 143), (431, 0)],
  [(447, 125), (449, 149), (122, 123), (147, 145), (148, 147), (420, 0)],
  [(115, 121), (130, 127), (135, 133), (139, 135), (143, 137), (147, 143), (431, 0)],
  [(447, 125), (449, 149), (451, 145), (121, 123), (144, 147), (406, 0)],
  [(108, 121), (118, 127), (119, 133), (120, 135), (121, 137), (122, 143), (431, 0)],
  [(40, 31), (49, 35), (51, 41), (57, 45), (58, 47), (59, 49), (60, 51), (61, 53), (62, 55), (63, 57), (64, 59), (399, 0)],
  [(447, 125), (449, 149), (451, 145), (453, 123), (454, 43), (406, 146), (452, 137), (131, 127), (136, 133), (431, 0)],
  [(375, 429), (378, 433), (384, 435), (387, 441), (388, 443), (402, 0)],
  [(456, 439), (401, 436), (374, 429), (383, 435), (385, 441), (386, 443), (402, 0)],
  [(454, 43), (286, 331), (293, 333), (296, 335), (300, 349), (301, 355), (302, 357), (303, 359), (424, 0)],
  [(292, 331), (303, 337), (307, 343), (311, 347), (313, 349), (425, 0)],
  [(454, 43), (459, 359), (288, 331), (295, 333), (298, 335), (308, 349), (309, 355), (310, 357), (424, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(454, 43), (459, 359), (460, 347), (425, 342), (294, 333), (297, 335), (305, 355), (306, 357), (424, 0)],
  [(454, 43), (461, 50), (44, 31), (66, 45), (73, 49), (445, 135), (448, 121), (450, 143), (455, 0)],
  [(189, 217), (190, 221), (191, 227), (192, 229), (193, 235), (194, 237), (195, 239), (444, 17), (397, 18), (19, 15), (442, 0)],
  [(198, 217), (206, 221), (208, 227), (211, 229), (216, 235), (217, 237), (218, 239), (19, 15), (442, 0)],
  [(223, 275), (228, 281), (229, 295), (230, 297), (231, 299), (430, 0)],
  [(465, 279), (371, 425), (372, 427), (373, 429), (376, 431), (377, 435), (379, 441), (380, 443), (381, 445), (382, 447), (430, 298), (222, 271), (239, 285), (247, 291), (250, 293), (434, 0)],
  [(50, 35), (53, 41), (65, 45), (68, 51), (69, 53), (70, 55), (71, 57), (72, 59), (457, 0)],
  [(454, 43), (39, 31), (52, 45), (53, 47), (54, 49), (55, 51), (56, 53), (398, 0)],
  [(454, 43), (468, 41), (194, 213), (214, 229), (221, 239), (415, 30), (46, 55), (47, 57), (412, 0)],
  [(454, 43), (256, 301), (264, 303), (268, 305), (277, 315), (281, 325), (282, 327), (283, 329), (414, 0)],
  [(7, 9), (12, 15), (13, 17), (14, 19), (15, 21), (16, 23), (17, 29), (413, 0)],
  [(451, 145), (437, 392), (353, 411), (354, 413), (427, 0)],
  [(472, 390), (344, 393), (346, 411), (347, 413), (393, 0)],
  [(454, 43), (468, 41), (473, 398), (345, 391), (350, 393), (428, 0)],
  [(456, 439), (474, 418), (348, 391), (355, 393), (362, 399), (369, 411), (370, 413), (421, 0)],
  [(128, 127), (133, 133), (138, 137), (140, 147), (475, 408), (352, 393), (361, 399), (366, 411), (367, 413), (368, 419), (393, 0)],
  [(476, 135), (455, 120), (110, 127), (111, 133), (113, 137), (116, 147), (475, 408), (352, 393), (361, 399), (366, 411), (367, 413), (368, 419), (393, 0)],
  [(451, 145), (454, 43), (468, 41), (422, 412), (428, 408), (367, 0)],
  [(456, 439), (478, 418), (368, 409), (369, 411), (370, 413), (421, 0)],
  [(479, 390), (346, 411), (347, 413), (348, 419), (393, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(480, 392), (344, 391), (353, 411), (354, 413), (355, 419), (427, 0)],
  [(454, 43), (468, 41), (345, 391), (350, 393), (361, 409), (362, 419), (428, 0)],
  [(202, 217), (207, 221), (220, 235), (221, 237), (413, 0)],
  [(454, 43), (468, 41), (469, 237), (415, 30), (395, 220), (43, 49), (190, 213), (396, 0)],
  [(454, 43), (468, 41), (11, 9), (21, 15), (33, 21), (35, 23), (37, 29), (415, 30), (483, 239), (46, 55), (47, 57), (484, 234), (193, 213), (213, 229), (412, 0)],
  [(454, 43), (468, 41), (193, 213), (213, 229), (220, 239), (415, 30), (46, 55), (47, 57), (412, 0)],
  [(454, 43), (468, 41), (485, 27), (415, 30), (38, 35), (43, 49), (46, 55), (47, 57), (48, 59), (482, 399), (457, 432), (371, 425), (373, 429), (377, 435), (379, 441), (380, 443), (477, 142), (129, 127), (134, 133), (142, 137), (146, 139), (148, 147), (481, 0)],
  [(454, 43), (468, 41), (469, 237), (486, 235), (415, 30), (43, 49), (396, 212), (189, 217), (190, 221), (191, 227), (192, 229), (441, 7), (443, 25), (471, 11), (444, 17), (487, 18), (19, 15), (442, 0)],
  [(9, 9), (19, 15), (28, 21), (29, 23), (31, 29), (416, 0)],
  [(469, 237), (486, 235), (488, 238), (202, 217), (207, 221), (210, 227), (215, 229), (443, 25), (471, 11), (444, 17), (489, 19), (487, 6), (0, 9), (1, 15), (4, 21), (5, 23), (6, 29), (413, 0)],
  [(287, 331), (299, 337), (304, 349), (462, 0)],
  [(189, 213), (196, 219), (197, 229), (198, 231), (199, 233), (200, 235), (201, 237), (202, 239), (403, 0)],
  [(454, 43), (459, 359), (458, 337), (490, 44), (461, 330), (41, 31), (284, 333), (285, 335), (290, 355), (291, 357), (429, 0)],
  [(458, 337), (460, 347), (491, 343), (493, 348), (289, 331), (312, 355), (426, 0)],
  [(289, 331), (300, 337), (304, 343), (308, 347), (312, 355), (426, 0)],
  [(151, 151), (162, 157), (163, 163), (164, 167), (165, 169), (166, 177), (432, 0)],
  [(160, 153), (164, 155), (173, 159), (180, 169), (181, 171), (182, 173), (183, 177), (184, 179), (391, 0)],
  [(159, 153), (163, 155), (172, 159), (175, 169), (176, 171), (177, 173), (178, 177), (179, 179), (391, 0)],
  [(497, 167), (498, 163), (157, 151), (171, 157), (409, 0)],
  [(150, 153), (151, 155), (152, 159), (153, 169), (154, 171), (155, 173), (156, 177), (157, 179), (391, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(349, 393), (356, 399), (357, 411), (358, 413), (359, 419), (393, 0)],
  [(468, 41), (42, 31), (50, 35), (65, 45), (68, 51), (69, 53), (70, 55), (71, 57), (72, 59), (397, 0)],
  [(454, 43), (494, 50), (44, 31), (66, 45), (73, 49), (445, 135), (448, 121), (450, 143), (455, 0)],
  [(224, 275), (232, 281), (236, 295), (237, 297), (466, 0)],
  [(83, 93), (92, 95), (99, 115), (100, 117), (101, 119), (423, 0)],
  [(505, 111), (433, 298), (235, 281), (251, 295), (466, 0)],
  [(497, 167), (498, 163), (500, 151), (505, 111), (409, 156), (496, 155), (499, 179), (158, 153), (167, 159), (168, 171), (391, 0)],
  [(500, 151), (505, 111), (507, 168), (496, 155), (161, 153), (174, 159), (185, 171), (187, 179), (410, 0)],
  [(497, 167), (498, 163), (500, 151), (505, 111), (508, 172), (169, 157), (186, 169), (432, 0)],
  [(322, 363), (326, 365), (333, 369), (338, 381), (339, 383), (340, 389), (392, 0)],
  [(505, 111), (510, 377), (314, 361), (320, 367), (321, 373), (323, 379), (411, 0)],
  [(321, 363), (325, 365), (332, 369), (335, 381), (336, 383), (337, 389), (392, 0)],
  [(497, 167), (498, 163), (500, 151), (505, 111), (85, 93), (94, 95), (97, 109), (102, 113), (105, 117), (106, 119), (509, 176), (170, 157), (188, 173), (408, 0)],
  [(505, 111), (510, 377), (512, 373), (513, 115), (319, 361), (331, 367), (343, 379), (411, 0)],
  [(320, 363), (324, 365), (328, 369), (329, 381), (330, 383), (331, 389), (392, 0)],
  [(505, 111), (510, 377), (512, 373), (513, 115), (515, 367), (315, 361), (327, 379), (411, 0)],
  [(323, 363), (327, 365), (334, 369), (341, 381), (342, 383), (343, 389), (392, 0)],
  [(505, 111), (510, 377), (512, 373), (513, 115), (515, 367), (517, 379), (511, 363), (411, 360), (316, 369), (317, 381), (318, 383), (392, 0)],
  [(2, 17), (3, 19), (502, 0)],
  [(505, 111), (513, 115), (76, 91), (79, 95), (80, 105), (81, 107), (82, 109), (84, 113), (86, 117), (87, 119), (404, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(505, 111), (513, 115), (84, 93), (93, 95), (103, 117), (104, 119), (389, 0)],
  [(459, 359), (465, 279), (495, 349), (298, 335), (309, 355), (310, 357), (439, 0)],
  [(459, 359), (465, 279), (495, 349), (522, 347), (425, 342), (297, 335), (305, 355), (306, 357), (439, 0)],
  [(495, 349), (194, 213), (205, 219), (217, 231), (219, 233), (221, 239), (440, 0)],
  [(459, 359), (465, 279), (495, 349), (237, 283), (243, 287), (246, 291), (249, 293), (439, 0)],
  [(459, 359), (465, 279), (495, 349), (513, 115), (521, 113), (286, 331), (296, 335), (301, 355), (302, 357), (525, 297), (506, 274), (225, 287), (226, 291), (227, 293), (439, 0)],
  [(254, 301), (261, 303), (265, 305), (269, 315), (270, 325), (271, 327), (272, 329), (503, 52), (446, 0)],
  [(255, 301), (262, 303), (266, 305), (273, 315), (274, 325), (275, 327), (276, 329), (503, 52), (446, 0)],
  [(454, 43), (503, 52), (527, 307), (528, 313), (45, 31), (74, 49), (75, 51), (470, 317), (407, 300), (252, 303), (253, 305), (257, 319), (258, 325), (259, 327), (260, 329), (418, 0)],
  [(454, 43), (503, 52), (529, 314), (45, 31), (67, 45), (74, 49), (75, 51), (263, 303), (267, 305), (278, 325), (279, 327), (280, 329), (419, 0)],
  [(465, 279), (225, 275), (233, 281), (238, 285), (240, 291), (241, 293), (242, 295), (243, 297), (244, 299), (390, 0)],
  [(465, 279), (227, 275), (234, 281), (245, 291), (248, 295), (249, 297), (250, 299), (405, 0)],
  [(521, 113), (86, 93), (95, 95), (107, 119), (514, 389), (516, 365), (518, 0)],
  [(513, 115), (521, 113), (530, 46), (77, 91), (88, 103), (89, 105), (90, 107), (91, 109), (467, 432), (506, 0)],
  [(456, 439), (505, 111), (513, 115), (521, 113), (530, 46), (533, 117), (467, 432), (519, 7), (371, 425), (373, 429), (376, 431), (377, 435), (379, 441), (380, 443), (381, 445), (382, 447), (504, 283), (520, 93), (389, 118), (78, 91), (96, 105), (98, 109), (435, 0)],
  [(501, 397), (505, 111), (513, 115), (521, 113), (530, 46), (533, 117), (535, 94), (344, 391), (351, 407), (355, 419), (502, 16), (79, 93), (88, 103), (91, 109), (8, 9), (13, 11), (23, 21), (24, 23), (25, 25), (26, 27), (438, 0)],
  [(351, 393), (360, 399), (363, 411), (364, 413), (365, 419), (393, 0)],
  [(344, 393), (345, 399), (346, 411), (347, 413), (348, 419), (393, 0)],
  [(501, 397), (505, 111), (513, 115), (521, 113), (530, 46), (533, 117), (535, 94), (537, 407), (538, 391), (502, 16), (79, 93), (88, 103), (91, 109), (8, 9), (13, 11), (23, 21), (24, 23), (25, 25), (26, 27), (438, 0)],
  [(202, 217), (207, 221), (210, 227), (215, 229), (220, 235), (221, 237), (489, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(535, 94), (226, 275), (246, 297), (534, 0)],
  [(495, 349), (191, 213), (203, 219), (208, 231), (209, 233), (210, 239), (440, 0)],
  [(468, 41), (495, 349), (505, 111), (513, 115), (521, 113), (530, 46), (531, 287), (532, 293), (535, 94), (541, 291), (3, 7), (9, 9), (14, 11), (19, 15), (22, 17), (28, 21), (29, 23), (30, 25), (464, 231), (540, 239), (42, 31), (50, 35), (65, 45), (68, 51), (69, 53), (70, 55), (71, 57), (72, 59), (467, 432), (77, 91), (79, 93), (88, 103), (89, 105), (90, 107), (91, 109), (463, 213), (504, 283), (526, 337), (523, 330), (287, 343), (288, 347), (290, 355), (291, 357), (492, 217), (524, 237), (542, 227), (436, 228), (204, 219), (212, 233), (440, 0)],
  [(456, 439), (530, 46), (538, 391), (543, 19), (467, 432), (536, 393), (539, 418), (371, 425), (373, 429), (377, 435), (379, 441), (380, 443), (362, 399), (368, 409), (369, 411), (370, 413), (421, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 501 then (if i < 461 then hintsAtPart0[i-441]?.getD [] else (if i < 481 then hintsAtPart1[i-461]?.getD [] else hintsAtPart2[i-481]?.getD [])) else (if i < 521 then hintsAtPart3[i-501]?.getD [] else (if i < 541 then hintsAtPart4[i-521]?.getD [] else hintsAtPart5[i-541]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (441+i)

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
theorem allSeedsChunk432 : (List.range' 432 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 441) : testSeed i = true := by
  have partition : List.range 441 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 9) := by decide +kernel
  have all : (List.range 441).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432]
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
theorem allRupChunk96 : (List.range' 96 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 104) : testRup i = true := by
  have partition : List.range 104 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 8) := by decide +kernel
  have all : (List.range 104).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 441 544 allSeeds
  · intro j lo hi
    have check := allRup (j-441) (by omega)
    have e : 441+(j-441) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29911_aux

theorem PEqualNP.Outside.L_lib_29911 :
    let N : List (List ℕ) := [[1, 6], [3, 4], [0, 14], [4, 5], [5, 10], [7, 12], [1, 8], [0, 2], [3, 9], [1, 3], [5, 11], [5, 7], [7, 13], [2, 7], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29911_aux.verified M hM
