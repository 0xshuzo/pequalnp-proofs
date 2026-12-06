import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29915_aux
def base : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [13, 14], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1, 14], [0, 1]]
def n : ℕ := 15
def s : ℕ := 7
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
  [3, 5],
  [3, 9],
  [3, 13],
  [3, 21],
  [3, 23],
  [3, 29],
  [13, 29],
  [27, 29],
  [31, 39],
  [31, 41],
  [31, 47],
  [31, 49],
  [31, 51],
  [31, 53],
  [31, 55],
  [31, 59],
  [39, 41],
  [39, 45],
  [39, 47],
  [39, 51]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [39, 55],
  [39, 59],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 55],
  [41, 57],
  [41, 59],
  [43, 45],
  [43, 47],
  [43, 59],
  [45, 49],
  [45, 51],
  [45, 53],
  [45, 55],
  [45, 57],
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 55]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [47, 57],
  [47, 59],
  [49, 59],
  [51, 55],
  [51, 59],
  [53, 55],
  [53, 59],
  [55, 59],
  [57, 59],
  [91, 93],
  [91, 103],
  [91, 105],
  [91, 113],
  [91, 119],
  [93, 95],
  [93, 105],
  [93, 107],
  [93, 111],
  [93, 115],
  [95, 103]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [95, 105],
  [95, 113],
  [95, 117],
  [95, 119],
  [103, 107],
  [103, 111],
  [103, 115],
  [105, 107],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115],
  [107, 113],
  [107, 119],
  [111, 113],
  [111, 117],
  [111, 119],
  [113, 115],
  [115, 119],
  [151, 153]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [151, 169],
  [151, 177],
  [153, 155],
  [153, 159],
  [153, 165],
  [153, 167],
  [153, 171],
  [153, 173],
  [155, 169],
  [155, 177],
  [159, 169],
  [159, 177],
  [159, 179],
  [165, 169],
  [167, 169],
  [167, 177],
  [169, 171],
  [169, 173],
  [169, 177],
  [171, 177]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [171, 179],
  [173, 177],
  [173, 179],
  [177, 179],
  [363, 365],
  [363, 369],
  [363, 377],
  [363, 381],
  [363, 383],
  [365, 375],
  [365, 387],
  [365, 389],
  [369, 375],
  [369, 377],
  [369, 387],
  [369, 389],
  [375, 377],
  [375, 379],
  [375, 381],
  [375, 383]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [375, 387],
  [377, 381],
  [377, 383],
  [377, 387],
  [377, 389],
  [379, 389],
  [381, 387],
  [381, 389],
  [383, 387],
  [383, 389],
  [387, 389],
  [427, 435],
  [427, 437],
  [427, 445],
  [427, 447],
  [431, 435],
  [431, 437],
  [431, 447],
  [435, 439],
  [435, 445]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [435, 447],
  [437, 445],
  [445, 447],
  [364, 368, 376, 378, 380, 382, 386],
  [40, 48, 54, 362, 368, 374, 376, 380, 382, 386, 388],
  [38, 40, 48, 50, 54, 362, 374, 376, 382, 386, 388],
  [30, 40, 44, 46, 50, 54, 58],
  [30, 40, 44, 46, 54, 58],
  [30, 40, 44, 46, 58, 152, 158, 168, 170, 172, 176],
  [150, 154, 158, 166, 168, 170, 172, 178],
  [30, 38, 40, 42, 46, 48, 50, 52, 54, 56],
  [30, 38, 40, 44, 46, 50, 52, 152, 168, 176, 178],
  [150, 154, 158, 164, 166, 170, 172, 176],
  [30, 46, 48, 50, 54, 56, 92, 102, 104, 112, 118],
  [90, 94, 104, 106, 110, 114],
  [90, 94, 106, 108, 110, 112, 114],
  [48, 50, 90, 92, 102, 104, 106, 112, 114, 116, 118],
  [38, 40, 48, 50, 52, 54, 362, 374, 376, 386, 388],
  [364, 368, 374, 376, 380, 382, 388],
  [40, 46, 48, 54, 362, 368, 374, 380, 382, 386, 388]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [38, 40, 42, 48, 50, 52, 58, 434, 436, 444, 446],
  [426, 430, 434, 444],
  [38, 40, 42, 48, 50, 52, 54, 58, 434, 436, 446],
  [4, 8, 12, 20, 22, 28, 426, 430, 438, 444, 446],
  [2, 12, 26, 30, 38, 40, 48, 50, 52, 54, 58],
  [2, 28, 30, 38, 40, 42, 48, 50, 52, 54, 56],
  [112, 102, 46, 30, 50, 54, 56, 104, 92, 48],
  [113],
  [93],
  [111, 90, 104, 50, 48, 114, 106],
  [90, 48, 104, 50, 106, 114],
  [389],
  [374, 382, 376, 54, 40, 368, 380, 48, 386],
  [382, 368, 376, 380, 386, 54, 40, 48],
  [363, 382, 376, 386, 54, 40, 48],
  [375, 382, 376, 386, 54, 40, 48],
  [39],
  [30, 46, 48, 54, 40, 58],
  [382, 376, 50, 54, 40, 48, 386],
  [376, 50, 386, 48, 54, 40, 52]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [46, 58, 54, 40, 386, 48],
  [427, 50, 48, 52, 58, 40, 42],
  [2, 30, 40, 48, 50, 52, 54, 58, 42, 56],
  [435, 12, 20, 22, 4, 28, 8],
  [444, 50, 48, 52, 58, 40, 42, 434],
  [58, 386, 54, 40, 48],
  [59],
  [387],
  [176, 152, 30, 44, 52, 40, 46, 168, 50],
  [177],
  [168, 44, 52, 40, 46, 30, 50],
  [55],
  [40],
  [104],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 1, 2),
  (1, 0, 1, 4),
  (1, 0, 1, 6),
  (1, 0, 1, 10),
  (1, 0, 1, 11),
  (1, 0, 1, 14),
  (1, 0, 6, 14),
  (1, 0, 13, 14),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 14),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 4, 12),
  (1, 1, 4, 14),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 5, 14),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 14),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 8, 9),
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 14),
  (1, 1, 10, 12),
  (1, 1, 10, 14),
  (1, 1, 11, 12),
  (1, 1, 11, 14),
  (1, 1, 12, 14),
  (1, 1, 13, 14),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 11),
  (1, 3, 0, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 10),
  (1, 3, 1, 12),
  (1, 3, 2, 6)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 2, 7),
  (1, 3, 2, 11),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 6, 8),
  (1, 3, 6, 10),
  (1, 3, 6, 12),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 8, 11),
  (1, 3, 8, 14),
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 10, 14),
  (1, 3, 11, 12),
  (1, 3, 12, 14),
  (1, 5, 0, 1)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 0, 9),
  (1, 5, 0, 13),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 10),
  (1, 5, 1, 11),
  (1, 5, 2, 9),
  (1, 5, 2, 13),
  (1, 5, 4, 9),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 7, 9),
  (1, 5, 8, 9),
  (1, 5, 8, 13),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 10, 13)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 10, 14),
  (1, 5, 11, 13),
  (1, 5, 11, 14),
  (1, 5, 13, 14),
  (1, 12, 1, 2),
  (1, 12, 1, 4),
  (1, 12, 1, 8),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 2, 7),
  (1, 12, 2, 13),
  (1, 12, 2, 14),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 12, 7, 13),
  (1, 12, 8, 10),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 9, 14),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 13, 14),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 12),
  (1, 14, 3, 13),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 13),
  (1, 14, 7, 9),
  (1, 14, 7, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 14, 7, 13),
  (1, 14, 8, 12),
  (1, 14, 12, 13),
  (2, 20650, 0, 0),
  (2, 28115, 0, 0),
  (2, 27075, 0, 0),
  (2, 21933, 0, 0),
  (2, 20909, 0, 0),
  (2, 16813, 0, 0),
  (2, 8362, 0, 0),
  (2, 16514, 0, 0),
  (2, 3517, 0, 0),
  (2, 15829, 0, 0),
  (2, 18674, 0, 0),
  (2, 5557, 0, 0),
  (2, 24778, 0, 0),
  (2, 31219, 0, 0),
  (2, 25027, 0, 0),
  (2, 19925, 0, 0),
  (2, 27859, 0, 0)
]

def keysAtPart8 : Array (Key) := #[
  (2, 12675, 0, 0),
  (2, 4267, 0, 0),
  (2, 8579, 0, 0),
  (2, 19924, 0, 0),
  (2, 8642, 0, 0),
  (2, 16770, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(153, 118), (53, 91), (63, 95), (73, 107), (76, 111), (78, 115), (154, 0)],
  [(52, 91), (61, 95), (70, 105), (72, 107), (74, 111), (77, 115), (154, 0)],
  [(49, 91), (54, 95), (55, 105), (56, 107), (57, 111), (58, 115), (154, 0)],
  [(167, 113), (168, 93), (65, 103), (75, 117), (76, 119), (156, 0)],
  [(167, 113), (168, 93), (169, 111), (154, 94), (59, 103), (62, 117), (63, 119), (156, 0)],
  [(111, 365), (115, 369), (124, 377), (125, 379), (127, 381), (129, 383), (130, 387), (143, 0)],
  [(171, 389), (144, 362), (158, 364), (104, 0)],
  [(172, 374), (109, 365), (117, 379), (143, 0)],
  [(105, 369), (107, 381), (173, 0)],
  [(112, 369), (118, 381), (173, 0)],
  [(8, 31), (16, 41), (17, 45), (18, 47), (19, 51), (20, 55), (21, 59), (146, 0)],
  [(176, 39), (147, 44), (28, 43), (32, 51), (33, 53), (35, 57), (150, 0)],
  [(171, 389), (176, 39), (174, 363), (175, 375), (145, 0)],
  [(171, 389), (176, 39), (178, 382), (108, 363), (119, 375), (157, 0)],
  [(171, 389), (177, 30), (12, 51), (13, 53), (179, 376), (106, 363), (113, 369), (116, 375), (121, 381), (122, 383), (159, 0)],
  [(176, 39), (131, 435), (132, 437), (133, 445), (134, 447), (160, 0)],
  [(176, 39), (165, 28), (6, 13), (7, 27), (164, 0)],
  [(131, 427), (135, 431), (138, 439), (139, 445), (140, 447), (163, 0)],
  [(176, 39), (181, 427), (161, 430), (136, 437), (137, 447), (160, 0)],
  [(176, 39), (180, 46), (10, 31), (29, 43), (37, 51), (38, 53), (40, 57), (182, 2), (0, 5), (1, 9), (2, 13), (3, 21), (4, 23), (5, 29), (183, 435), (184, 444), (141, 437), (142, 447), (162, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(176, 39), (15, 31), (27, 41), (30, 43), (41, 47), (42, 49), (44, 51), (46, 53), (47, 55), (48, 57), (150, 0)],
  [(171, 389), (110, 365), (114, 369), (120, 375), (123, 377), (126, 381), (128, 383), (158, 0)],
  [(176, 39), (186, 59), (151, 178), (92, 159), (100, 171), (102, 173), (148, 0)],
  [(81, 151), (89, 155), (91, 159), (95, 167), (98, 169), (99, 171), (101, 173), (103, 179), (149, 0)],
  [(189, 177), (188, 152), (79, 151), (82, 155), (83, 159), (84, 165), (85, 167), (86, 171), (87, 173), (152, 0)],
  [(189, 177), (14, 31), (25, 41), (34, 45), (39, 47), (43, 51), (45, 53), (190, 168), (80, 151), (88, 155), (90, 159), (93, 165), (94, 167), (96, 171), (97, 173), (152, 0)],
  [(186, 59), (187, 387), (191, 55), (185, 48), (11, 31), (31, 45), (36, 47), (147, 0)],
  [(167, 113), (168, 93), (191, 55), (192, 40), (9, 31), (22, 47), (23, 49), (24, 51), (26, 57), (166, 102), (50, 91), (64, 107), (66, 115), (170, 0)],
  [(167, 113), (193, 104), (51, 91), (60, 95), (67, 107), (68, 109), (69, 111), (71, 115), (155, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 186 then hintsAtPart0[i-166]?.getD [] else hintsAtPart1[i-186]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (166+i)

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
theorem allSeedsChunk160 : (List.range' 160 6).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 166) : testSeed i = true := by
  have partition : List.range 166 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 6) := by decide +kernel
  have all : (List.range 166).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 29) : testRup i = true := by
  have partition : List.range 29 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 5) := by decide +kernel
  have all : (List.range 29).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 166 194 allSeeds
  · intro j lo hi
    have check := allRup (j-166) (by omega)
    have e : 166+(j-166) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29915_aux

theorem PEqualNP.Outside.L_lib_29915 :
    let N : List (List ℕ) := [[7, 8], [2, 3], [3, 10], [4, 5], [5, 11], [6, 12], [13, 14], [1, 8, 9], [1, 2, 9], [1, 2], [3, 4], [5, 6], [0, 6], [0, 1, 14], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29915_aux.verified M hM
