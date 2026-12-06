import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29939_aux
def base : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 13], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [5, 6], [0, 6]]
def n : ℕ := 15
def s : ℕ := 3
def t : ℕ := 10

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
  [5, 21],
  [5, 29],
  [7, 21],
  [7, 29],
  [9, 21],
  [9, 29],
  [11, 19],
  [13, 21],
  [13, 29],
  [17, 21],
  [17, 29],
  [19, 21],
  [19, 29],
  [21, 23],
  [21, 25],
  [21, 27],
  [23, 29],
  [25, 29],
  [27, 29],
  [31, 39]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [31, 43],
  [31, 47],
  [31, 49],
  [31, 53],
  [31, 55],
  [31, 57],
  [39, 41],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 53],
  [39, 55],
  [39, 57],
  [39, 59],
  [41, 43],
  [41, 47],
  [41, 49],
  [41, 53],
  [41, 55]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [41, 57],
  [43, 45],
  [43, 47],
  [43, 49],
  [43, 53],
  [43, 55],
  [43, 57],
  [43, 59],
  [45, 47],
  [45, 49],
  [45, 53],
  [45, 55],
  [45, 57],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [49, 53],
  [49, 55],
  [49, 57]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [49, 59],
  [53, 55],
  [53, 57],
  [53, 59],
  [55, 57],
  [55, 59],
  [57, 59],
  [61, 63],
  [61, 69],
  [61, 73],
  [61, 79],
  [61, 85],
  [61, 87],
  [63, 69],
  [63, 71],
  [63, 73],
  [63, 75],
  [63, 77],
  [63, 79],
  [63, 85]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [63, 87],
  [63, 89],
  [69, 71],
  [69, 75],
  [69, 77],
  [69, 79],
  [69, 85],
  [69, 89],
  [71, 73],
  [71, 77],
  [71, 79],
  [71, 85],
  [71, 87],
  [73, 75],
  [73, 77],
  [73, 79],
  [73, 89],
  [75, 85],
  [75, 87],
  [77, 79]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [77, 85],
  [77, 87],
  [79, 85],
  [79, 87],
  [79, 89],
  [85, 89],
  [87, 89],
  [121, 123],
  [121, 127],
  [121, 133],
  [121, 139],
  [123, 127],
  [123, 133],
  [123, 135],
  [123, 137],
  [123, 139],
  [123, 149],
  [127, 133],
  [127, 135],
  [127, 137]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [127, 139],
  [127, 141],
  [127, 149],
  [133, 135],
  [133, 137],
  [133, 139],
  [133, 149],
  [135, 139],
  [137, 141],
  [139, 141],
  [139, 149],
  [185, 191],
  [185, 195],
  [185, 197],
  [185, 199],
  [185, 201],
  [185, 209],
  [187, 191],
  [187, 195],
  [187, 197]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [187, 199],
  [187, 201],
  [187, 209],
  [189, 191],
  [189, 201],
  [189, 209],
  [191, 195],
  [191, 197],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 207],
  [195, 199],
  [195, 201],
  [195, 209],
  [197, 201],
  [197, 203],
  [197, 209],
  [199, 201]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [199, 203],
  [199, 209],
  [201, 203],
  [201, 205],
  [201, 207],
  [201, 209],
  [203, 209],
  [205, 209],
  [207, 209],
  [215, 229],
  [215, 231],
  [215, 239],
  [217, 231],
  [219, 229],
  [219, 231],
  [219, 239],
  [223, 231],
  [223, 239],
  [229, 231],
  [229, 233]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [229, 235],
  [229, 237],
  [229, 239],
  [231, 233],
  [231, 235],
  [231, 237],
  [233, 239],
  [235, 239],
  [237, 239],
  [271, 279],
  [271, 283],
  [271, 291],
  [271, 293],
  [271, 295],
  [271, 297],
  [277, 279],
  [277, 283],
  [277, 291],
  [277, 293],
  [277, 295]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [277, 297],
  [279, 281],
  [279, 283],
  [279, 291],
  [279, 293],
  [279, 295],
  [279, 297],
  [279, 299],
  [281, 283],
  [281, 291],
  [281, 293],
  [281, 295],
  [281, 297],
  [283, 287],
  [283, 291],
  [283, 293],
  [283, 295],
  [283, 297],
  [283, 299],
  [291, 293]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [291, 295],
  [291, 297],
  [293, 295],
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [297, 299],
  [301, 303],
  [301, 309],
  [301, 311],
  [301, 313],
  [301, 315],
  [301, 317],
  [301, 319],
  [301, 323],
  [301, 325],
  [301, 327],
  [301, 329],
  [303, 311]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [303, 315],
  [303, 317],
  [303, 329],
  [309, 311],
  [309, 315],
  [309, 317],
  [309, 329],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 323],
  [311, 325],
  [311, 327],
  [311, 329],
  [313, 315],
  [313, 317],
  [313, 329],
  [315, 319],
  [315, 323]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [315, 325],
  [315, 327],
  [315, 329],
  [317, 323],
  [317, 325],
  [317, 327],
  [317, 329],
  [319, 329],
  [323, 329],
  [325, 329],
  [327, 329],
  [331, 333],
  [331, 339],
  [331, 343],
  [331, 357],
  [333, 339],
  [333, 341],
  [333, 343],
  [333, 345],
  [333, 347]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [333, 349],
  [333, 357],
  [333, 359],
  [339, 341],
  [339, 343],
  [339, 345],
  [339, 347],
  [339, 349],
  [339, 357],
  [339, 359],
  [341, 343],
  [341, 357],
  [343, 345],
  [343, 347],
  [343, 349],
  [343, 359],
  [345, 357],
  [347, 357],
  [349, 357],
  [357, 359]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [361, 363],
  [361, 373],
  [361, 387],
  [363, 371],
  [363, 373],
  [363, 375],
  [363, 377],
  [363, 379],
  [363, 387],
  [363, 389],
  [371, 373],
  [371, 387],
  [373, 375],
  [373, 377],
  [373, 379],
  [373, 389],
  [375, 387],
  [377, 387],
  [379, 387],
  [387, 389]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [391, 393],
  [391, 395],
  [391, 397],
  [391, 411],
  [391, 419],
  [393, 395],
  [393, 397],
  [393, 405],
  [393, 407],
  [393, 409],
  [393, 419],
  [395, 405],
  [395, 407],
  [395, 409],
  [395, 411],
  [395, 419],
  [397, 405],
  [397, 407],
  [397, 409],
  [397, 411]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [397, 419],
  [405, 411],
  [405, 419],
  [407, 411],
  [407, 419],
  [409, 411],
  [409, 419],
  [411, 419],
  [423, 427],
  [425, 427],
  [425, 431],
  [425, 435],
  [425, 437],
  [425, 439],
  [427, 429],
  [427, 431],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 441]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [427, 443],
  [427, 445],
  [427, 447],
  [429, 431],
  [429, 435],
  [429, 437],
  [429, 439],
  [431, 435],
  [431, 437],
  [431, 443],
  [431, 445],
  [431, 447],
  [435, 437],
  [435, 439],
  [435, 443],
  [435, 445],
  [435, 447],
  [437, 439],
  [437, 443],
  [437, 445]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [437, 447],
  [439, 443],
  [439, 445],
  [439, 447],
  [214, 218, 222, 228, 230, 232, 234, 236],
  [278, 282, 290, 292, 294, 296],
  [38, 42, 46, 48, 52, 54, 56, 186, 190, 194, 208],
  [190, 198, 200, 208, 308, 312, 314, 316, 322, 324, 326],
  [30, 40, 44, 46, 48, 58, 62, 68, 72, 84, 86],
  [184, 188, 194, 196, 198, 200, 202, 204, 206, 208, 396],
  [300, 308, 310, 314, 316, 322, 324, 328],
  [300, 310, 314, 316, 322, 324, 328],
  [30, 38, 44, 46, 48, 52, 54, 58, 122, 126, 132],
  [120, 122, 132, 134, 136, 138, 140, 148, 308, 322, 324],
  [30, 40, 44, 46, 48, 52, 54, 58, 362, 372, 386],
  [30, 40, 44, 46, 48, 52, 58, 332, 338, 342, 356],
  [308, 322, 324, 326, 390, 392, 404, 406, 408, 410, 418],
  [282, 290, 292, 296, 330, 338, 340, 344, 346, 348, 358],
  [290, 292, 330, 338, 340, 342, 344, 346, 348, 356, 358],
  [38, 42, 44, 46, 54, 56, 60, 62, 70, 78, 88, 186, 190, 198, 202, 208]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [194, 196, 198, 200, 308, 310, 312, 322, 324, 326, 328],
  [194, 200, 308, 310, 312, 316, 318, 322, 324, 326, 328],
  [60, 68, 70, 74, 76, 78, 84, 88, 282, 290, 296],
  [290, 292, 294, 360, 370, 372, 374, 376, 378, 386, 388],
  [30, 38, 44, 46, 52, 54, 58, 122, 126, 132, 138],
  [278, 290, 292, 294, 296, 390, 396, 404, 406, 408, 418],
  [30, 38, 44, 46, 48, 52, 54, 56, 58, 392, 396],
  [214, 216, 218, 222, 228, 232, 234, 236, 302, 308, 312, 316, 318, 322, 324, 326],
  [300, 308, 314, 316, 318, 322, 324, 326, 392, 410, 418],
  [30, 44, 46, 58, 62, 68, 70, 72, 78, 84, 86],
  [38, 42, 52, 54, 56, 186, 190, 194, 196, 198, 208],
  [60, 68, 70, 74, 76, 78, 84, 86, 88, 282, 290],
  [282, 290, 292, 294, 360, 370, 374, 376, 378, 386, 388],
  [60, 68, 70, 72, 74, 76, 78, 84, 86, 88, 290],
  [4, 6, 8, 12, 16, 18, 22, 24, 26, 302, 308, 312, 314, 316, 318, 322, 324, 326],
  [276, 278, 282, 292, 294, 296, 302, 308, 312, 322, 324, 326],
  [184, 188, 194, 196, 198, 200, 202, 204, 206, 396, 418],
  [120, 126, 134, 136, 138, 148, 278, 282, 290, 292, 294],
  [120, 122, 132, 134, 140, 148, 308, 316, 318, 322, 324],
  [300, 308, 314, 316, 318, 322, 324, 326, 328, 392, 410]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [60, 70, 74, 76, 78, 88, 278, 282, 290, 294, 296],
  [300, 310, 314, 316, 328],
  [278, 282, 290, 292, 296, 330, 340, 344, 346, 348, 358],
  [282, 290, 292, 294, 296, 360, 370, 374, 376, 378, 388],
  [42, 44, 46, 48, 52, 54, 56, 186, 188, 190, 208, 360, 362, 370, 388],
  [38, 42, 44, 46, 48, 56, 60, 62, 70, 84, 88, 186, 190, 202, 204, 208],
  [184, 186, 190, 202, 208, 270, 276, 280, 292, 298, 300, 302, 310, 322, 328],
  [120, 126, 132, 134, 136, 138, 148, 278, 290, 292, 294],
  [38, 42, 46, 48, 52, 56, 186, 190, 194, 204, 208, 330, 332, 340, 344, 358],
  [194, 200, 208, 308, 310, 312, 316, 318, 322, 324, 326],
  [300, 308, 312, 314, 316, 322, 324, 326, 424, 426, 428, 434, 436, 442, 444, 446],
  [190, 194, 200, 208, 308, 312, 316, 318, 322, 324, 326],
  [422, 424, 428, 434, 436, 438, 440, 442, 444, 446],
  [278, 290, 292, 294, 296, 298, 390, 396, 404, 406, 408, 426, 430, 434, 436, 438],
  [308, 316, 318, 322, 324, 326, 390, 392, 404, 410, 418],
  [38, 42, 44, 46, 48, 52, 54, 120, 122, 126, 148, 186, 190, 206, 208],
  [184, 186, 190, 208, 270, 276, 280, 298, 300, 302, 310, 328],
  [276, 280, 282, 302, 310, 312, 392, 394, 396],
  [214, 218, 230, 232, 234, 236, 238, 278, 286, 290, 292, 294, 296, 298, 390, 396, 404, 408, 426, 430, 434, 438],
  [228, 230, 238, 300, 308, 310, 312, 314, 322, 324, 326, 424, 426, 428, 430, 434, 442, 444, 446]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [18, 20, 28, 300, 308, 310, 312, 316, 322, 324, 326, 424, 426, 428, 430, 436, 442, 444, 446],
  [10, 20, 28, 300, 308, 312, 316, 318, 322, 324, 326, 424, 426, 428, 436, 438, 442, 444, 446],
  [200, 208, 312, 314, 316, 322, 324, 326, 310, 318, 328],
  [85, 44, 46, 42, 38, 54, 56, 208, 202, 186, 190, 198],
  [47, 186, 190, 194, 196, 198, 208],
  [55, 44, 52, 46, 332, 338, 342, 356],
  [209, 308, 310, 312, 316, 318, 322, 324, 326, 328],
  [185, 308, 310, 312, 316, 318, 322, 324, 326, 328],
  [201, 280, 208, 184, 300, 276, 270, 298, 302, 310, 328],
  [277],
  [281, 326, 324, 302, 308, 312, 322],
  [395, 324, 326, 322, 308],
  [392, 324, 326, 322, 308, 282, 310, 312, 302],
  [79, 42, 46, 48, 38, 44, 56, 208, 186, 190, 202, 204],
  [49, 208, 186, 190, 194, 196, 198],
  [291, 326, 324, 302, 308, 312, 322],
  [63, 30, 290, 46, 44],
  [87, 70, 46, 48, 38, 42, 56, 62, 84, 44, 186, 190, 202, 204, 208],
  [61, 30, 46, 44, 48, 58, 40],
  [68, 86, 290, 78, 84, 282, 30, 46, 44, 48, 58, 40]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [69, 44, 46, 48, 38, 42, 56, 208, 204, 202, 186, 190],
  [84, 56, 48, 38, 42, 46, 44, 186, 190, 202, 204, 208, 290, 282, 30, 58, 40],
  [357, 332, 48, 42, 52, 186, 190, 194, 204, 208, 38, 56, 46],
  [339, 332, 48, 42, 52, 186, 190, 194, 204, 208, 38, 56, 46],
  [332, 56, 48, 42, 52, 186, 190, 194, 204, 208, 38, 46, 55],
  [333, 290, 292],
  [123, 138, 282, 278, 126, 290, 292, 294],
  [138, 126, 278, 282, 290, 292, 294, 52, 46, 44, 38, 58, 30, 54],
  [139, 308, 316, 318, 322, 324],
  [132, 278, 120, 148, 134, 290, 292, 294, 122, 308, 316, 318, 322, 324],
  [387, 370, 282, 296, 290, 294, 292],
  [389, 30, 48, 44, 52, 46, 40, 54, 58],
  [372, 386, 292, 290, 294, 46, 48, 44, 52, 30, 40, 54, 58],
  [387, 294, 296, 290, 282, 292],
  [55, 208, 332, 204, 186, 190, 194],
  [45, 208, 194, 190, 186],
  [386, 294, 282, 292, 290, 54, 46, 48, 44, 40, 52, 30, 58],
  [294, 58, 290, 292, 308, 316, 318, 322, 324, 282, 52, 46, 44, 38, 30, 54, 48, 40],
  [127, 324, 322, 318, 308, 316],
  [339, 296, 292, 290, 282, 278]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [345, 40, 48, 332, 338, 52, 44, 58, 46, 30],
  [331, 40, 48, 332, 338, 52, 44, 58, 46, 30],
  [357, 296, 292, 290, 282, 278],
  [343, 344, 292, 290, 296, 278, 282, 330],
  [41, 208, 194, 190, 186],
  [59, 208, 194, 190, 186],
  [30, 38, 290, 282, 46, 48, 40, 58, 44, 52, 308, 316, 318, 322, 324, 292, 54],
  [38, 52, 48, 46, 54, 186, 190, 194, 208, 290, 282, 308, 316, 318, 322, 324, 292],
  [387, 52, 48, 44, 46, 54, 186, 188, 190, 208, 42, 56],
  [52, 290, 292, 282, 46, 48, 54, 186, 188, 190, 208, 194, 308, 316, 318, 322, 324],
  [301, 282, 292],
  [201, 186, 42, 56, 46, 44, 38, 190, 48, 208, 290, 282, 30, 58, 40, 54],
  [316, 308, 310, 194, 200, 322, 324, 328, 300],
  [308, 324, 196, 198, 310, 194, 322, 200, 328, 300],
  [324, 322, 300, 310, 328, 196, 198, 194, 200],
  [322, 194, 300, 328, 196, 198, 310, 200],
  [323],
  [31, 194, 208, 190, 186],
  [283, 201, 208, 328, 184, 300, 302, 310],
  [293, 201, 208, 328, 184, 300, 302, 310]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [194, 198, 328, 300, 310, 316],
  [295, 190, 208, 300, 186, 184, 328, 302, 310],
  [293, 190, 208, 300, 186, 184, 328, 302, 310],
  [283, 190, 208, 300, 186, 184, 328, 302, 310],
  [271, 326, 324, 312, 302, 308],
  [186, 190, 302, 308, 312, 324, 326, 300, 208, 282, 184, 310, 328],
  [187, 300, 310, 328, 316],
  [191, 300, 310, 328, 316],
  [300, 328, 310, 316],
  [85, 294, 290, 282, 296, 278],
  [77, 30, 46, 44, 58],
  [69, 278, 290, 282, 296, 294],
  [78, 70, 282, 296, 294, 290, 278, 30, 46, 44, 48, 58, 40],
  [70, 282, 46, 44, 48, 30, 296, 294, 290, 278, 58, 40],
  [282, 30, 46, 44, 48, 58, 40, 301],
  [71, 30, 46, 44, 48, 58, 40],
  [39, 292, 290, 294, 208, 186, 188, 190],
  [393, 294, 292, 296, 290, 278],
  [390, 404, 324, 326, 316, 308, 318, 418, 294, 292, 296, 290, 396, 278, 408],
  [122, 42, 48, 54, 46, 38, 52, 44, 126, 186, 190, 206, 208, 30, 58]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [123, 294, 292, 278, 290],
  [53, 198, 60, 208, 62, 204, 70, 202, 186, 190],
  [328, 310, 316],
  [292, 278, 393, 290, 294, 308, 316, 318, 324, 52, 38, 46, 44, 58, 30, 54, 48, 40],
  [278, 58, 44, 48, 30, 70, 294, 290, 46, 40, 393, 308, 316, 318, 324, 52, 38, 54],
  [187, 310, 316],
  [209, 396, 418],
  [200, 208, 316, 310],
  [293, 54, 48, 30, 40, 44, 46, 58, 393, 308, 316, 318, 324, 52, 38],
  [54, 38, 290, 308, 316, 318, 324, 52, 393, 46, 44, 58, 30, 48, 40],
  [293, 46, 44, 48, 30, 40, 58],
  [393, 310, 316],
  [431, 314, 300, 326, 324, 316, 308, 312],
  [391, 308, 316, 318, 324, 326, 300, 314],
  [411, 438, 278, 294, 296, 290, 430, 298, 292, 426, 436, 434],
  [429, 292, 278, 294, 296, 290, 392, 298, 314, 300, 316, 308, 318, 324, 326],
  [426, 438, 278, 294, 296, 290, 430, 298, 434, 436, 292, 316, 308, 318, 324, 326, 300, 314, 392],
  [438, 434, 436, 278, 294, 296, 290, 430, 298, 292, 316, 308, 318, 324, 326, 300, 314, 392],
  [434, 436, 316, 308, 312, 324, 326, 300, 314, 278, 294, 296, 290, 298, 292, 318, 392],
  [29, 326, 324, 318, 302, 308, 312, 314, 316]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [18, 6, 12, 8, 22, 316, 310, 424, 426, 436, 442, 444, 446],
  [19, 446, 300, 308, 312, 316, 318, 324, 326, 424, 426, 428, 436, 438, 442, 444],
  [435, 310, 316],
  [215, 300, 434, 308, 310, 312, 314, 324, 326, 424, 426, 428, 430, 446, 442, 444],
  [228, 230, 300, 434, 308, 310, 312, 314, 324, 326, 424, 426, 428, 430, 442, 444, 446],
  [419, 230, 214, 234, 236, 218, 278, 286, 290, 292, 294, 296, 298, 438, 232, 238, 426, 430, 434],
  [231, 326, 302, 308, 312, 316, 318, 324],
  [310, 316],
  [296, 278, 396, 292, 294, 418, 316],
  [194, 200, 396, 418, 316],
  [200, 396, 316, 418],
  [396, 418, 316],
  [418, 316],
  [316],
  [201, 298],
  [197, 283],
  [187],
  [199, 283],
  [283, 200, 208],
  [185]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [195],
  [191],
  [197],
  [282],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 500 then (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD [])) else (if i < 540 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 10),
  (1, 0, 2, 14),
  (1, 0, 3, 10),
  (1, 0, 3, 14),
  (1, 0, 4, 10),
  (1, 0, 4, 14),
  (1, 0, 5, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 14),
  (1, 0, 8, 10),
  (1, 0, 8, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 14),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 11, 14),
  (1, 0, 12, 14),
  (1, 0, 13, 14),
  (1, 1, 0, 4)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 13),
  (1, 1, 4, 14),
  (1, 1, 5, 6),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 11),
  (1, 1, 5, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 6, 14),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 9, 14),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 12, 13),
  (1, 1, 12, 14),
  (1, 1, 13, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 6),
  (1, 2, 0, 9),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 12),
  (1, 2, 4, 14),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 14),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 8, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 12, 14),
  (1, 2, 13, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 9),
  (1, 4, 1, 3),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 14),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 14),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 14),
  (1, 4, 7, 9),
  (1, 4, 8, 10),
  (1, 4, 9, 10),
  (1, 4, 9, 14),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 10),
  (1, 6, 2, 14),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 8)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 14),
  (1, 6, 4, 5),
  (1, 6, 4, 10),
  (1, 6, 4, 14),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 7, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 14),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 14),
  (1, 6, 9, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 9, 11),
  (1, 6, 9, 14),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 11, 14),
  (1, 6, 12, 14),
  (1, 6, 13, 14),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 14),
  (1, 7, 3, 10),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 14),
  (1, 7, 6, 10),
  (1, 7, 6, 14),
  (1, 7, 9, 10),
  (1, 7, 9, 11)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 11, 14),
  (1, 7, 12, 14),
  (1, 7, 13, 14),
  (1, 9, 0, 4),
  (1, 9, 0, 6),
  (1, 9, 0, 10),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 10),
  (1, 9, 3, 11),
  (1, 9, 3, 12)
]

def keysAtPart10 : Array (Key) := #[
  (1, 9, 3, 13),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 10),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 10, 11)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 13, 14),
  (1, 10, 0, 1),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 1, 5)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 1, 14),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 14),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 14),
  (1, 10, 7, 9),
  (1, 10, 7, 11)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 9, 14),
  (1, 10, 11, 14),
  (1, 10, 12, 14),
  (1, 10, 13, 14),
  (1, 11, 0, 1),
  (1, 11, 0, 4),
  (1, 11, 0, 6),
  (1, 11, 0, 13),
  (1, 11, 1, 4),
  (1, 11, 1, 5),
  (1, 11, 1, 6),
  (1, 11, 1, 7),
  (1, 11, 1, 8)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 1, 9),
  (1, 11, 1, 13),
  (1, 11, 1, 14),
  (1, 11, 4, 5),
  (1, 11, 4, 6),
  (1, 11, 4, 7),
  (1, 11, 4, 8),
  (1, 11, 4, 9),
  (1, 11, 4, 13),
  (1, 11, 4, 14),
  (1, 11, 5, 6),
  (1, 11, 5, 13),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 9),
  (1, 11, 6, 14),
  (1, 11, 7, 13),
  (1, 11, 8, 13),
  (1, 11, 9, 13),
  (1, 11, 13, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 0, 1),
  (1, 12, 0, 6),
  (1, 12, 0, 13),
  (1, 12, 1, 5),
  (1, 12, 1, 6),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 5, 6),
  (1, 12, 5, 13),
  (1, 12, 6, 7),
  (1, 12, 6, 8),
  (1, 12, 6, 9),
  (1, 12, 6, 14),
  (1, 12, 7, 13),
  (1, 12, 8, 13),
  (1, 12, 9, 13),
  (1, 12, 13, 14)
]

def keysAtPart16 : Array (Key) := #[
  (1, 13, 0, 1),
  (1, 13, 0, 2),
  (1, 13, 0, 3),
  (1, 13, 0, 10),
  (1, 13, 0, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 3),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 14),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 14),
  (1, 13, 3, 7),
  (1, 13, 3, 8),
  (1, 13, 3, 9),
  (1, 13, 3, 10)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 3, 14),
  (1, 13, 7, 10),
  (1, 13, 7, 14),
  (1, 13, 8, 10),
  (1, 13, 8, 14),
  (1, 13, 9, 10),
  (1, 13, 9, 14),
  (1, 13, 10, 14),
  (1, 14, 1, 3),
  (1, 14, 2, 3),
  (1, 14, 2, 5),
  (1, 14, 2, 7),
  (1, 14, 2, 8),
  (1, 14, 2, 9),
  (1, 14, 3, 4),
  (1, 14, 3, 5),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10)
]

def keysAtPart18 : Array (Key) := #[
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 3, 13),
  (1, 14, 4, 5),
  (1, 14, 4, 7),
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 7, 8),
  (1, 14, 7, 9),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 8, 9),
  (1, 14, 8, 11),
  (1, 14, 8, 12)
]

def keysAtPart19 : Array (Key) := #[
  (1, 14, 8, 13),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (2, 16553, 0, 0),
  (2, 17321, 0, 0),
  (2, 16555, 0, 0),
  (2, 14812, 0, 0),
  (2, 14426, 0, 0),
  (2, 104, 0, 0),
  (2, 22973, 0, 0),
  (2, 22957, 0, 0),
  (2, 8298, 0, 0),
  (2, 6172, 0, 0),
  (2, 8282, 0, 0),
  (2, 12378, 0, 0),
  (2, 14364, 0, 0),
  (2, 21433, 0, 0),
  (2, 29689, 0, 0),
  (2, 18987, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 30844, 0, 0),
  (2, 31612, 0, 0),
  (2, 23481, 0, 0),
  (2, 25593, 0, 0),
  (2, 8810, 0, 0),
  (2, 17385, 0, 0),
  (2, 106, 0, 0),
  (2, 15198, 0, 0),
  (2, 15261, 0, 0),
  (2, 14970, 0, 0),
  (2, 17323, 0, 0),
  (2, 31673, 0, 0),
  (2, 25529, 0, 0),
  (2, 31737, 0, 0),
  (2, 15326, 0, 0),
  (2, 14430, 0, 0),
  (2, 16488, 0, 0),
  (2, 25513, 0, 0),
  (2, 6940, 0, 0),
  (2, 31645, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 19369, 0, 0),
  (2, 16813, 0, 0),
  (2, 21417, 0, 0),
  (2, 17337, 0, 0),
  (2, 16443, 0, 0),
  (2, 22571, 0, 0),
  (2, 18479, 0, 0),
  (2, 25577, 0, 0),
  (2, 20651, 0, 0),
  (2, 15228, 0, 0),
  (2, 14813, 0, 0),
  (2, 15196, 0, 0),
  (2, 16424, 0, 0),
  (2, 1001, 0, 0),
  (2, 15132, 0, 0),
  (2, 24619, 0, 0),
  (2, 16431, 0, 0),
  (2, 110, 0, 0),
  (2, 745, 0, 0),
  (2, 14589, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 14717, 0, 0),
  (2, 15197, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 340 then (if i < 280 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))) else (if i < 400 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(391, 300), (229, 309), (401, 194), (146, 191), (153, 199), (387, 0)],
  [(71, 61), (79, 63), (91, 71), (102, 79), (105, 89), (399, 0)],
  [(29, 39), (42, 43), (53, 53), (54, 55), (55, 57), (410, 0)],
  [(24, 31), (39, 41), (58, 49), (65, 59), (395, 0)],
  [(155, 195), (165, 201), (401, 0)],
  [(132, 195), (135, 201), (401, 0)],
  [(141, 187), (149, 191), (436, 0)],
  [(195, 279), (196, 283), (197, 291), (198, 293), (199, 295), (200, 297), (385, 0)],
  [(201, 279), (208, 283), (209, 291), (210, 293), (211, 295), (212, 297), (385, 0)],
  [(321, 391), (325, 393), (331, 405), (332, 407), (333, 409), (334, 411), (335, 419), (396, 0)],
  [(449, 277), (451, 395), (450, 281), (437, 396), (322, 391), (336, 405), (337, 407), (338, 409), (339, 411), (340, 419), (396, 0)],
  [(70, 61), (78, 63), (90, 71), (102, 85), (104, 89), (425, 0)],
  [(30, 39), (43, 43), (57, 53), (58, 55), (59, 57), (410, 0)],
  [(449, 277), (203, 279), (214, 283), (219, 293), (220, 295), (221, 297), (415, 0)],
  [(67, 61), (73, 69), (74, 71), (75, 73), (76, 75), (77, 77), (78, 79), (79, 85), (80, 87), (81, 89), (413, 0)],
  [(72, 61), (106, 89), (425, 0)],
  [(67, 63), (68, 69), (69, 73), (71, 85), (72, 87), (388, 0)],
  [(456, 63), (458, 61), (388, 72), (88, 71), (93, 75), (94, 77), (96, 89), (411, 0)],
  [(68, 61), (73, 63), (82, 71), (86, 85), (87, 89), (425, 0)],
  [(453, 79), (460, 69), (456, 63), (459, 86), (92, 71), (457, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(274, 331), (291, 341), (296, 345), (299, 359), (428, 0)],
  [(272, 331), (283, 341), (285, 345), (289, 359), (428, 0)],
  [(462, 357), (463, 339), (51, 45), (445, 342), (273, 331), (290, 341), (292, 345), (295, 359), (428, 0)],
  [(271, 331), (275, 339), (276, 341), (277, 343), (278, 345), (279, 347), (280, 349), (281, 357), (282, 359), (398, 0)],
  [(107, 121), (113, 135), (114, 137), (116, 149), (417, 0)],
  [(466, 123), (404, 132), (109, 121), (123, 135), (124, 137), (126, 149), (417, 0)],
  [(110, 121), (115, 123), (125, 133), (127, 135), (129, 141), (130, 149), (418, 0)],
  [(418, 140), (468, 139), (121, 127), (128, 137), (427, 0)],
  [(302, 361), (316, 375), (317, 377), (318, 379), (319, 389), (423, 0)],
  [(309, 363), (315, 373), (319, 387), (394, 0)],
  [(394, 362), (471, 389), (300, 361), (303, 371), (305, 375), (306, 377), (307, 379), (403, 0)],
  [(311, 371), (470, 0)],
  [(32, 39), (45, 43), (54, 47), (58, 49), (61, 53), (64, 57), (464, 0)],
  [(28, 39), (41, 43), (48, 47), (49, 49), (50, 53), (51, 55), (52, 57), (386, 0)],
  [(471, 389), (472, 372), (301, 361), (310, 371), (312, 375), (313, 377), (314, 379), (412, 0)],
  [(468, 139), (476, 386), (473, 296), (206, 279), (467, 126), (108, 121), (111, 123), (117, 133), (118, 135), (122, 149), (469, 0)],
  [(108, 121), (111, 123), (117, 133), (118, 135), (119, 137), (120, 139), (121, 141), (122, 149), (393, 0)],
  [(272, 331), (283, 341), (285, 345), (286, 347), (287, 349), (289, 359), (422, 0)],
  [(292, 343), (296, 357), (395, 0)],
  [(273, 343), (274, 357), (395, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(274, 331), (288, 339), (291, 341), (296, 345), (297, 347), (298, 349), (299, 359), (397, 0)],
  [(284, 339), (290, 341), (293, 347), (294, 349), (295, 359), (397, 0)],
  [(26, 39), (35, 43), (36, 47), (37, 49), (38, 53), (39, 55), (40, 57), (386, 0)],
  [(34, 39), (47, 43), (56, 47), (60, 49), (63, 53), (65, 55), (66, 57), (386, 0)],
  [(465, 333), (477, 294), (205, 279), (225, 297), (479, 339), (482, 357), (480, 345), (481, 331), (395, 342), (483, 0)],
  [(475, 45), (484, 41), (485, 59), (486, 30), (20, 43), (25, 57), (386, 0)],
  [(302, 361), (308, 363), (311, 371), (319, 389), (424, 0)],
  [(465, 333), (475, 45), (484, 41), (485, 59), (487, 38), (19, 31), (27, 43), (33, 57), (488, 387), (476, 294), (205, 279), (225, 297), (479, 339), (482, 357), (480, 345), (481, 331), (395, 342), (483, 0)],
  [(228, 303), (229, 309), (230, 311), (231, 313), (232, 315), (233, 317), (234, 319), (235, 323), (236, 325), (237, 327), (238, 329), (455, 291), (446, 209), (465, 333), (442, 200), (141, 187), (144, 189), (149, 191), (154, 195), (156, 197), (159, 199), (162, 203), (163, 205), (475, 45), (484, 41), (485, 59), (444, 47), (454, 49), (474, 55), (489, 52), (23, 31), (31, 39), (44, 43), (62, 57), (443, 85), (461, 0)],
  [(159, 199), (162, 203), (163, 205), (443, 85), (461, 0)],
  [(390, 314), (255, 313), (258, 319), (261, 327), (401, 0)],
  [(492, 316), (256, 313), (265, 327), (400, 0)],
  [(493, 308), (244, 315), (245, 317), (391, 0)],
  [(494, 324), (260, 315), (264, 317), (421, 0)],
  [(235, 301), (251, 311), (259, 315), (263, 317), (268, 329), (421, 0)],
  [(19, 39), (20, 43), (21, 47), (22, 49), (23, 53), (24, 55), (25, 57), (386, 0)],
  [(449, 277), (190, 271), (208, 281), (218, 299), (448, 0)],
  [(449, 277), (192, 271), (210, 281), (224, 299), (448, 0)],
  [(496, 323), (421, 314), (240, 303), (244, 309), (255, 313), (258, 319), (260, 325), (261, 327), (492, 200), (446, 209), (447, 185), (455, 291), (141, 187), (144, 189), (149, 191), (156, 197), (163, 205), (498, 283), (499, 293), (475, 45), (484, 41), (485, 59), (497, 31), (444, 47), (454, 49), (465, 333), (474, 55), (489, 52), (31, 39), (44, 43), (62, 57), (491, 0)],
  [(449, 277), (193, 271), (211, 281), (226, 299), (436, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(449, 277), (192, 271), (210, 281), (224, 299), (436, 0)],
  [(449, 277), (190, 271), (208, 281), (218, 299), (436, 0)],
  [(189, 279), (190, 283), (191, 291), (192, 293), (193, 295), (194, 297), (385, 0)],
  [(449, 277), (496, 323), (504, 271), (501, 295), (502, 293), (450, 281), (455, 291), (436, 298), (207, 279), (227, 297), (385, 0)],
  [(138, 195), (140, 199), (500, 0)],
  [(146, 195), (148, 199), (500, 0)],
  [(496, 323), (421, 314), (506, 187), (507, 191), (240, 303), (244, 309), (255, 313), (258, 319), (260, 325), (261, 327), (446, 209), (447, 185), (503, 283), (505, 0)],
  [(71, 61), (91, 71), (97, 75), (100, 77), (102, 79), (105, 89), (420, 0)],
  [(77, 63), (84, 69), (89, 71), (94, 73), (99, 79), (100, 85), (101, 87), (409, 0)],
  [(68, 61), (82, 71), (83, 75), (84, 77), (85, 79), (87, 89), (420, 0)],
  [(509, 85), (511, 69), (510, 77), (458, 61), (459, 86), (98, 75), (106, 89), (402, 0)],
  [(456, 63), (509, 85), (511, 69), (512, 78), (95, 73), (103, 87), (388, 0)],
  [(496, 323), (228, 303), (229, 309), (231, 313), (236, 325), (237, 327), (490, 292), (455, 291), (204, 279), (222, 295), (223, 297), (456, 63), (509, 85), (511, 69), (513, 70), (88, 73), (92, 87), (388, 0)],
  [(74, 63), (82, 69), (88, 73), (91, 85), (92, 87), (388, 0)],
  [(19, 31), (26, 41), (27, 43), (28, 45), (29, 47), (30, 49), (31, 53), (32, 55), (33, 57), (34, 59), (488, 387), (471, 389), (472, 372), (301, 361), (304, 363), (310, 371), (424, 0)],
  [(320, 391), (326, 397), (327, 405), (328, 407), (329, 409), (330, 419), (405, 0)],
  [(496, 323), (517, 393), (405, 406), (434, 410), (343, 0)],
  [(392, 132), (109, 121), (126, 149), (435, 0)],
  [(107, 121), (111, 127), (112, 133), (113, 135), (114, 137), (115, 139), (116, 149), (427, 0)],
  [(23, 31), (31, 39), (38, 41), (44, 43), (50, 45), (53, 47), (57, 49), (61, 55), (62, 57), (63, 59), (443, 85), (460, 69), (425, 88), (457, 87), (96, 73), (388, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(496, 323), (508, 300), (228, 303), (229, 309), (231, 313), (232, 315), (234, 319), (236, 325), (237, 327), (478, 127), (446, 209), (455, 291), (442, 200), (141, 187), (144, 189), (149, 191), (154, 195), (156, 197), (159, 199), (162, 203), (163, 205), (164, 207), (475, 45), (484, 41), (485, 59), (497, 31), (444, 47), (454, 49), (456, 63), (458, 61), (514, 282), (515, 71), (202, 279), (215, 293), (216, 295), (217, 297), (521, 53), (465, 333), (516, 39), (520, 123), (517, 393), (474, 55), (519, 42), (46, 57), (406, 396), (322, 391), (336, 405), (337, 407), (338, 409), (339, 411), (340, 419), (396, 0)],
  [(496, 323), (517, 296), (477, 282), (217, 0)],
  [(523, 292), (215, 283), (223, 297), (513, 0)],
  [(496, 323), (137, 191), (140, 199), (141, 201), (142, 209), (522, 328), (246, 309), (257, 313), (262, 315), (269, 325), (270, 327), (387, 0)],
  [(136, 185), (145, 189), (155, 195), (158, 197), (161, 199), (165, 201), (166, 203), (167, 205), (168, 207), (416, 0)],
  [(496, 323), (522, 328), (246, 309), (257, 313), (262, 315), (267, 319), (269, 325), (270, 327), (429, 194), (146, 191), (153, 199), (387, 0)],
  [(204, 279), (219, 291), (222, 295), (515, 71), (524, 0)],
  [(496, 323), (528, 293), (486, 282), (202, 279), (216, 295), (523, 0)],
  [(204, 279), (215, 283), (219, 291), (222, 295), (223, 297), (515, 71), (513, 0)],
  [(496, 323), (326, 397), (330, 419), (522, 328), (525, 187), (526, 209), (242, 303), (246, 309), (257, 313), (267, 319), (269, 325), (270, 327), (527, 200), (455, 291), (144, 189), (149, 191), (154, 195), (156, 197), (159, 199), (162, 203), (163, 205), (475, 45), (484, 41), (485, 59), (497, 31), (444, 47), (454, 49), (456, 63), (458, 61), (515, 71), (530, 293), (521, 53), (465, 333), (474, 55), (489, 282), (529, 38), (216, 295), (516, 0)],
  [(496, 323), (350, 425), (355, 427), (363, 429), (367, 435), (368, 437), (369, 443), (370, 445), (371, 447), (430, 0)],
  [(496, 323), (320, 393), (323, 411), (324, 419), (408, 0)],
  [(323, 391), (339, 397), (341, 405), (343, 407), (345, 409), (433, 0)],
  [(496, 323), (354, 427), (363, 431), (364, 435), (365, 437), (366, 439), (533, 391), (534, 411), (408, 418), (340, 397), (342, 405), (344, 407), (346, 409), (433, 0)],
  [(496, 323), (534, 411), (533, 391), (408, 418), (340, 397), (342, 405), (344, 407), (346, 409), (433, 0)],
  [(535, 429), (536, 426), (348, 423), (349, 425), (359, 441), (360, 443), (361, 445), (362, 447), (432, 0)],
  [(496, 323), (532, 431), (535, 429), (537, 438), (353, 425), (358, 427), (381, 443), (382, 445), (383, 447), (430, 0)],
  [(496, 323), (1, 5), (3, 7), (5, 9), (8, 13), (10, 17), (12, 19), (16, 23), (17, 25), (18, 27), (414, 0)],
  [(496, 323), (522, 328), (531, 393), (238, 301), (242, 303), (246, 309), (257, 313), (262, 315), (267, 319), (269, 325), (270, 327), (452, 282), (455, 291), (532, 431), (539, 29), (202, 279), (215, 293), (216, 295), (217, 297), (218, 299), (535, 429), (440, 20), (0, 5), (9, 17), (14, 25), (15, 27), (414, 0)],
  [(496, 323), (6, 11), (11, 21), (12, 29), (441, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(496, 323), (351, 425), (356, 427), (364, 429), (367, 431), (372, 437), (373, 439), (374, 443), (375, 445), (376, 447), (522, 328), (238, 301), (242, 303), (246, 309), (257, 313), (262, 315), (267, 319), (269, 325), (270, 327), (539, 29), (541, 19), (440, 20), (2, 7), (4, 9), (7, 13), (13, 23), (540, 0)],
  [(496, 323), (169, 229), (170, 231), (171, 239), (439, 0)],
  [(496, 323), (543, 215), (439, 238), (175, 219), (177, 223), (186, 233), (187, 235), (188, 237), (384, 0)],
  [(324, 391), (340, 397), (342, 405), (346, 409), (438, 0)],
  [(496, 323), (170, 215), (172, 217), (174, 219), (176, 223), (178, 229), (183, 233), (184, 235), (185, 237), (407, 0)],
  [(496, 323), (522, 328), (531, 393), (542, 435), (238, 301), (242, 303), (246, 309), (257, 313), (262, 315), (267, 319), (269, 325), (270, 327), (452, 282), (455, 291), (532, 431), (533, 391), (546, 231), (202, 279), (213, 287), (215, 293), (216, 295), (217, 297), (218, 299), (535, 429), (538, 436), (352, 425), (357, 427), (377, 439), (378, 443), (379, 445), (380, 447), (543, 215), (544, 228), (173, 219), (179, 233), (180, 235), (181, 237), (182, 239), (545, 419), (408, 410), (339, 397), (341, 405), (345, 409), (438, 0)],
  [(496, 323), (547, 310), (230, 301), (239, 303), (243, 309), (247, 313), (248, 315), (250, 319), (252, 325), (253, 327), (455, 291), (533, 391), (517, 393), (408, 410), (341, 405), (345, 409), (518, 0)],
  [(496, 323), (526, 209), (547, 310), (243, 309), (247, 313), (250, 319), (252, 325), (253, 327), (431, 190), (131, 185), (143, 189), (147, 197), (148, 199), (150, 203), (151, 205), (152, 207), (389, 0)],
  [(496, 323), (547, 310), (526, 209), (549, 194), (243, 309), (247, 313), (248, 315), (252, 325), (253, 327), (146, 191), (153, 199), (387, 0)],
  [(496, 323), (526, 209), (547, 310), (550, 200), (239, 303), (243, 309), (247, 313), (250, 319), (252, 325), (253, 327), (141, 187), (144, 189), (149, 191), (154, 195), (156, 197), (159, 199), (162, 203), (163, 205), (455, 291), (475, 45), (484, 41), (485, 59), (497, 31), (444, 47), (454, 49), (456, 63), (458, 61), (515, 71), (530, 293), (521, 53), (465, 333), (474, 55), (489, 282), (202, 279), (216, 295), (217, 297), (548, 0)],
  [(496, 323), (547, 310), (551, 396), (230, 301), (243, 309), (248, 315), (250, 319), (252, 325), (253, 327), (326, 393), (339, 411), (408, 0)],
  [(496, 323), (547, 310), (552, 418), (230, 301), (243, 309), (248, 315), (250, 319), (252, 325), (253, 327), (254, 329), (330, 393), (347, 411), (419, 0)],
  [(553, 316), (135, 185), (141, 187), (149, 191), (165, 209), (233, 301), (241, 303), (245, 309), (249, 311), (256, 313), (264, 325), (265, 327), (266, 329), (498, 283), (505, 0)],
  [(449, 277), (496, 323), (553, 316), (133, 185), (139, 187), (147, 191), (157, 203), (158, 209), (190, 271), (208, 281), (215, 293), (218, 299), (233, 301), (241, 303), (249, 311), (266, 329), (426, 0)],
  [(496, 323), (553, 316), (138, 195), (139, 197), (140, 199), (141, 201), (233, 301), (249, 311), (266, 329), (495, 0)],
  [(449, 277), (496, 323), (553, 316), (556, 187), (134, 185), (148, 191), (160, 203), (161, 209), (190, 271), (208, 281), (215, 293), (218, 299), (233, 301), (241, 303), (249, 311), (266, 329), (426, 0)],
  [(449, 277), (496, 323), (553, 316), (556, 187), (190, 271), (208, 281), (218, 299), (555, 197), (557, 199), (233, 301), (241, 303), (245, 309), (249, 311), (256, 313), (264, 325), (265, 327), (266, 329), (400, 194), (132, 185), (146, 191), (436, 0)],
  [(496, 323), (553, 316), (132, 195), (133, 197), (134, 199), (135, 201), (233, 301), (249, 311), (266, 329), (495, 0)],
  [(553, 316), (556, 187), (559, 185), (146, 191), (154, 201), (155, 209), (233, 301), (241, 303), (245, 309), (249, 311), (256, 313), (264, 325), (265, 327), (266, 329), (558, 283), (505, 0)],
  [(496, 323), (553, 316), (560, 195), (147, 197), (148, 199), (149, 201), (233, 301), (249, 311), (266, 329), (495, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(553, 316), (556, 187), (559, 185), (561, 191), (158, 209), (555, 283), (233, 301), (241, 303), (245, 309), (249, 311), (256, 313), (264, 325), (265, 327), (266, 329), (505, 0)],
  [(496, 323), (553, 316), (556, 187), (559, 185), (561, 191), (233, 301), (241, 303), (245, 309), (249, 311), (256, 313), (264, 325), (265, 327), (266, 329), (452, 392), (505, 208), (326, 397), (330, 419), (526, 0)],
  [(496, 323), (553, 316), (560, 195), (562, 197), (563, 282), (245, 309), (249, 311), (256, 313), (264, 325), (265, 327), (266, 329), (218, 299), (557, 199), (554, 201), (400, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 502 then (if i < 462 then hintsAtPart0[i-442]?.getD [] else (if i < 482 then hintsAtPart1[i-462]?.getD [] else hintsAtPart2[i-482]?.getD [])) else (if i < 542 then (if i < 522 then hintsAtPart3[i-502]?.getD [] else hintsAtPart4[i-522]?.getD []) else (if i < 562 then hintsAtPart5[i-542]?.getD [] else hintsAtPart6[i-562]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (442+i)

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
theorem allSeedsChunk432 : (List.range' 432 10).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 442) : testSeed i = true := by
  have partition : List.range 442 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 10) := by decide +kernel
  have all : (List.range 442).all testSeed = true := by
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
theorem allRupChunk96 : (List.range' 96 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk108 : (List.range' 108 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk120 : (List.range' 120 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 123) : testRup i = true := by
  have partition : List.range 123 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 3) := by decide +kernel
  have all : (List.range 123).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 442 564 allSeeds
  · intro j lo hi
    have check := allRup (j-442) (by omega)
    have e : 442+(j-442) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29939_aux

theorem PEqualNP.Outside.L_lib_29939 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 13], [6, 14], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [5, 6], [0, 6]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29939_aux.verified M hM
