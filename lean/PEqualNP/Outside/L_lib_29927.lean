import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29927_aux
def base : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 1]]
def n : ℕ := 15
def s : ℕ := 6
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
  [5, 7],
  [5, 11],
  [5, 13],
  [5, 17],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 25],
  [5, 27],
  [5, 29],
  [7, 9],
  [7, 17],
  [7, 19],
  [7, 21],
  [7, 27],
  [7, 29],
  [9, 11],
  [9, 17],
  [9, 19],
  [9, 21]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 23],
  [9, 25],
  [9, 27],
  [9, 29],
  [11, 21],
  [11, 27],
  [11, 29],
  [13, 17],
  [17, 19],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [17, 29],
  [19, 21],
  [19, 23],
  [19, 27],
  [19, 29],
  [21, 23],
  [21, 25]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [21, 27],
  [21, 29],
  [23, 27],
  [23, 29],
  [25, 27],
  [25, 29],
  [27, 29],
  [31, 37],
  [31, 39],
  [31, 41],
  [31, 43],
  [31, 45],
  [31, 47],
  [31, 53],
  [31, 55],
  [31, 57],
  [31, 59],
  [37, 39],
  [37, 41],
  [37, 43]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [37, 45],
  [37, 47],
  [37, 49],
  [37, 57],
  [37, 59],
  [39, 41],
  [39, 45],
  [39, 47],
  [39, 53],
  [39, 55],
  [41, 43],
  [41, 45],
  [41, 47],
  [41, 53],
  [41, 55],
  [41, 57],
  [41, 59],
  [43, 45],
  [43, 47],
  [43, 53]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [43, 55],
  [45, 47],
  [45, 49],
  [45, 53],
  [45, 55],
  [45, 57],
  [45, 59],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [49, 53],
  [53, 57],
  [53, 59],
  [55, 59],
  [61, 63],
  [61, 73],
  [61, 81],
  [61, 89],
  [63, 71]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [63, 73],
  [63, 75],
  [63, 77],
  [63, 79],
  [63, 81],
  [63, 83],
  [63, 85],
  [63, 87],
  [63, 89],
  [71, 73],
  [71, 75],
  [71, 77],
  [71, 79],
  [71, 81],
  [71, 89],
  [73, 75],
  [73, 77],
  [73, 79],
  [73, 81],
  [73, 83]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [73, 85],
  [73, 87],
  [75, 81],
  [75, 83],
  [75, 85],
  [75, 87],
  [75, 89],
  [77, 81],
  [77, 83],
  [77, 85],
  [77, 87],
  [77, 89],
  [79, 81],
  [79, 83],
  [79, 85],
  [79, 89],
  [81, 83],
  [81, 85],
  [81, 87],
  [81, 89]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [83, 87],
  [83, 89],
  [85, 87],
  [85, 89],
  [87, 89],
  [91, 93],
  [91, 103],
  [91, 111],
  [91, 117],
  [91, 119],
  [93, 95],
  [93, 101],
  [93, 105],
  [93, 107],
  [93, 115],
  [95, 103],
  [95, 111],
  [95, 117],
  [95, 119],
  [101, 103]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [101, 111],
  [101, 117],
  [101, 119],
  [103, 105],
  [103, 107],
  [103, 115],
  [105, 111],
  [105, 117],
  [105, 119],
  [107, 111],
  [107, 117],
  [107, 119],
  [111, 115],
  [115, 117],
  [115, 119],
  [121, 123],
  [121, 127],
  [121, 133],
  [121, 141],
  [121, 143]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [121, 145],
  [121, 149],
  [123, 125],
  [123, 135],
  [123, 137],
  [123, 139],
  [125, 127],
  [125, 133],
  [125, 141],
  [125, 143],
  [125, 145],
  [125, 149],
  [127, 135],
  [127, 137],
  [127, 139],
  [133, 135],
  [133, 137],
  [133, 139],
  [135, 141],
  [135, 143]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [135, 145],
  [135, 149],
  [137, 141],
  [137, 143],
  [137, 145],
  [137, 149],
  [139, 141],
  [139, 143],
  [139, 145],
  [139, 149],
  [153, 155],
  [153, 159],
  [153, 165],
  [153, 169],
  [153, 177],
  [155, 165],
  [155, 169],
  [155, 171],
  [155, 179],
  [157, 159]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [157, 165],
  [157, 169],
  [157, 177],
  [159, 165],
  [159, 169],
  [159, 171],
  [159, 173],
  [159, 175],
  [159, 179],
  [165, 171],
  [165, 173],
  [165, 175],
  [165, 177],
  [165, 179],
  [169, 171],
  [169, 173],
  [169, 175],
  [169, 177],
  [169, 179],
  [171, 177]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [171, 179],
  [173, 177],
  [175, 177],
  [177, 179],
  [215, 217],
  [215, 221],
  [215, 229],
  [215, 231],
  [215, 233],
  [215, 235],
  [215, 237],
  [215, 239],
  [217, 219],
  [217, 229],
  [217, 231],
  [217, 237],
  [217, 239],
  [219, 221],
  [219, 229],
  [219, 231]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [219, 233],
  [219, 235],
  [219, 239],
  [221, 229],
  [221, 237],
  [229, 231],
  [229, 233],
  [229, 235],
  [229, 237],
  [229, 239],
  [231, 233],
  [231, 235],
  [231, 237],
  [231, 239],
  [233, 237],
  [233, 239],
  [235, 237],
  [235, 239],
  [237, 239],
  [271, 283]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [271, 299],
  [277, 279],
  [277, 283],
  [277, 287],
  [277, 291],
  [277, 297],
  [277, 299],
  [279, 283],
  [279, 287],
  [279, 291],
  [279, 293],
  [279, 295],
  [279, 299],
  [281, 283],
  [281, 287],
  [281, 299],
  [283, 285],
  [283, 287],
  [283, 291],
  [283, 293]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [283, 295],
  [283, 297],
  [283, 299],
  [285, 299],
  [287, 291],
  [287, 293],
  [287, 295],
  [287, 297],
  [287, 299],
  [291, 295],
  [291, 297],
  [291, 299],
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [297, 299],
  [301, 309],
  [301, 311],
  [301, 313]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [301, 315],
  [301, 317],
  [301, 323],
  [301, 325],
  [301, 327],
  [301, 329],
  [309, 311],
  [309, 315],
  [309, 317],
  [309, 323],
  [309, 325],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 323],
  [311, 325],
  [311, 327],
  [313, 315],
  [313, 317]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [313, 323],
  [313, 325],
  [315, 317],
  [315, 319],
  [315, 323],
  [315, 325],
  [315, 327],
  [315, 329],
  [317, 323],
  [317, 325],
  [317, 327],
  [317, 329],
  [319, 323],
  [323, 325],
  [323, 327],
  [325, 327],
  [325, 329],
  [331, 333],
  [331, 335],
  [331, 343]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [331, 347],
  [331, 349],
  [331, 351],
  [331, 357],
  [331, 359],
  [333, 335],
  [333, 341],
  [333, 345],
  [333, 347],
  [335, 341],
  [335, 343],
  [335, 345],
  [335, 349],
  [335, 351],
  [335, 357],
  [335, 359],
  [341, 343],
  [341, 347],
  [341, 349],
  [341, 351]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [341, 357],
  [341, 359],
  [343, 345],
  [343, 347],
  [345, 347],
  [345, 349],
  [345, 351],
  [345, 357],
  [345, 359],
  [347, 349],
  [347, 351],
  [347, 357],
  [347, 359],
  [361, 363],
  [361, 365],
  [361, 373],
  [361, 375],
  [361, 377],
  [361, 379],
  [361, 381]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [361, 387],
  [361, 389],
  [363, 365],
  [363, 375],
  [363, 377],
  [363, 379],
  [365, 373],
  [365, 375],
  [365, 379],
  [365, 381],
  [365, 387],
  [365, 389],
  [373, 375],
  [373, 377],
  [375, 377],
  [375, 379],
  [375, 381],
  [375, 387],
  [375, 389],
  [377, 379]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [377, 381],
  [377, 387],
  [377, 389],
  [379, 387],
  [391, 393],
  [391, 397],
  [391, 411],
  [391, 413],
  [391, 415],
  [391, 419],
  [393, 395],
  [393, 397],
  [393, 405],
  [393, 409],
  [393, 411],
  [393, 413],
  [393, 415],
  [393, 419],
  [395, 397],
  [395, 413]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [395, 415],
  [397, 405],
  [397, 409],
  [397, 411],
  [397, 415],
  [397, 419],
  [405, 411],
  [405, 413],
  [405, 415],
  [409, 411],
  [409, 413],
  [409, 415],
  [409, 419],
  [411, 413],
  [411, 415],
  [411, 419],
  [413, 415],
  [413, 419],
  [415, 419],
  [425, 433]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [425, 435],
  [425, 437],
  [425, 439],
  [427, 431],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [427, 445],
  [429, 433],
  [429, 435],
  [429, 437],
  [429, 439],
  [431, 435],
  [431, 437],
  [431, 439],
  [431, 441],
  [433, 435],
  [433, 437]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [435, 439],
  [435, 441],
  [435, 443],
  [435, 445],
  [435, 447],
  [437, 439],
  [437, 441],
  [437, 443],
  [437, 445],
  [437, 447],
  [439, 441],
  [439, 443],
  [439, 445],
  [441, 443],
  [441, 445],
  [441, 447],
  [62, 70, 72, 80, 82, 84, 86, 88],
  [122, 126, 132, 140, 142, 144, 148],
  [392, 396, 410, 412, 414, 418],
  [276, 278, 280, 282, 290, 292, 294, 296, 298]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [278, 282, 290, 296, 298],
  [62, 72, 80, 82, 84, 88, 120, 124, 134, 136, 138],
  [16, 18, 30, 36, 38, 40, 42, 52, 54, 56, 58],
  [30, 36, 40, 44, 46, 52, 54],
  [62, 72, 80, 86, 88],
  [46, 60, 62, 70, 72, 74, 78, 82, 84, 86, 88],
  [154, 158, 164, 176, 178, 216, 220, 228, 230, 232, 234],
  [154, 158, 164, 176, 216, 220, 228, 230, 232, 234, 238],
  [30, 36, 38, 40, 42, 44, 52, 54, 56, 58, 228],
  [308, 312, 326, 328, 430, 434, 436, 438, 440, 442, 444],
  [36, 38, 40, 42, 52, 54, 56, 58, 434, 436, 438],
  [152, 158, 168, 170, 176, 178, 310, 314, 316, 322, 324],
  [38, 42, 56, 58, 426, 430, 434, 436, 438, 442, 444],
  [60, 70, 74, 76, 78, 80, 82, 84, 86, 282, 298],
  [360, 364, 374, 376, 378],
  [330, 334, 340, 344, 346, 348],
  [300, 308, 310, 314, 316, 322, 324],
  [300, 310, 314, 316, 322, 324],
  [12, 20, 26, 28, 300, 308, 310, 316, 318, 322, 324],
  [4, 8, 16, 18, 26, 28, 390, 396, 410, 412, 414]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [38, 44, 46, 56, 390, 392, 396, 408, 412, 414, 418],
  [316, 322, 324, 360, 362, 372, 374, 378, 380, 386, 388],
  [4, 6, 8, 10, 16, 18, 20, 22, 24, 28, 176],
  [30, 36, 44, 46, 52, 54, 362, 372, 378, 386, 388],
  [152, 156, 164, 168, 170, 172, 174, 178, 364, 376, 386],
  [308, 316, 322, 324, 326, 390, 392, 404, 408, 410, 418],
  [330, 334, 340, 344, 346],
  [390, 392, 396, 408, 410, 412, 414, 426, 430, 432, 438, 440, 442, 444],
  [270, 276, 278, 280, 284, 286, 290, 292, 294, 424, 426, 428, 430, 434, 436, 440, 442, 444],
  [278, 282, 296, 298],
  [334, 346, 348, 356, 390, 392, 396, 404, 410, 412, 418],
  [90, 94, 100, 104, 106, 114],
  [60, 70, 74, 76, 78, 82, 84, 86, 282, 290, 298],
  [270, 276, 278, 280, 282, 290, 292, 294, 296, 424, 426, 428, 430, 432, 440, 442, 444, 446],
  [308, 310, 312, 322, 324, 326, 328, 434, 436, 438, 440],
  [308, 316, 318, 326, 390, 392, 404, 410, 412, 414, 418],
  [92, 102, 110, 116, 118, 300, 310, 314, 316, 318, 324],
  [300, 314, 316, 318, 322, 324, 362, 372, 380, 386, 388],
  [4, 6, 8, 10, 16, 18, 20, 22, 24, 176, 178],
  [4, 6, 8, 16, 18, 20, 26, 390, 412, 414, 418]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [4, 6, 10, 16, 18, 20, 22, 24, 28, 158, 176],
  [36, 38, 44, 46, 52, 56, 390, 392, 408, 414, 418],
  [16, 18, 20, 28, 300, 308, 310, 312, 322, 324, 326],
  [6, 12, 18, 20, 22, 24, 26, 28, 360, 364, 376],
  [300, 310, 314, 316, 322, 332, 342, 348, 350, 356, 358],
  [6, 10, 16, 18, 20, 22, 24, 28, 154, 158, 176],
  [214, 216, 218, 228, 230, 236, 238, 390, 404, 412, 414],
  [214, 218, 228, 230, 236, 238, 390, 396, 404, 412, 414],
  [228, 230, 238, 300, 308, 310, 312, 314, 322, 324, 326],
  [214, 216, 218, 228, 230, 232, 234, 236, 390, 404, 418],
  [214, 218, 228, 236, 390, 396, 404, 410, 412, 414, 418],
  [360, 364, 374, 376, 386],
  [6, 10, 16, 18, 22, 24, 28, 30, 38, 42, 56, 154, 158, 170, 176],
  [152, 156, 170, 172, 174, 178, 364, 374, 376, 378, 386],
  [8, 12, 26, 28, 30, 36, 40, 46, 48, 52, 54],
  [36, 46, 52, 330, 332, 340, 342, 344, 348, 356, 358],
  [158, 164, 168, 176, 214, 216, 220, 230, 232, 234, 238, 276, 280, 286, 290, 292, 294, 298],
  [30, 36, 40, 44, 46, 52, 332, 342, 348, 356, 358],
  [214, 216, 230, 232, 276, 286, 290, 292, 330, 340, 342, 344, 348, 356, 358],
  [30, 40, 42, 44, 58, 62, 76, 78, 82, 84, 86, 216, 218, 228, 232, 234, 236, 390, 394, 404, 410, 418]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [60, 70, 72, 74, 80, 82, 84, 86, 88, 214, 228],
  [164, 168, 214, 216, 218, 220, 230, 232, 234, 236, 238, 276, 278, 280, 286, 290, 292, 294, 296, 298],
  [4, 6, 8, 16, 20, 22, 26, 28, 276, 278, 284, 286, 290, 292, 296, 298, 390, 408, 414],
  [214, 216, 230, 232, 234, 276, 286, 290, 292, 294, 360, 372, 374, 378, 386, 388],
  [309],
  [313],
  [409],
  [412, 414, 324, 326, 392, 410, 418, 316],
  [117],
  [327],
  [310, 314, 118, 92, 110, 300, 316, 102, 324],
  [375, 388, 316, 322, 324, 300, 318, 372, 386, 314],
  [363],
  [365, 360, 374, 322, 324, 316, 386],
  [360, 322, 374, 316, 324, 386],
  [322, 318, 314, 324, 300, 316, 386, 374],
  [115, 310, 314, 300, 316, 324],
  [103],
  [91, 310, 314, 300, 316, 324],
  [93]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [361, 318, 316, 324, 300, 314, 322],
  [386, 322, 316, 324, 300, 318, 314],
  [311],
  [387],
  [105, 314, 316, 300, 324],
  [111],
  [300, 314, 316, 324],
  [287],
  [229, 158, 216, 214, 164, 168, 230, 232, 234, 176, 276, 280, 290, 292, 294, 298],
  [171, 232, 216, 230, 214, 234, 390, 404, 418, 178, 276, 280, 290, 292, 294, 298],
  [233, 216, 412, 230, 390, 404, 214, 414],
  [159, 374, 376, 378, 364],
  [169, 374, 376, 378, 364],
  [47, 228],
  [415, 418, 324, 322, 390, 404, 316],
  [75],
  [88, 72, 214, 80, 86, 228],
  [426, 432, 280, 284, 290, 292, 294, 278, 430, 276, 440, 442, 444, 412, 396, 390, 414, 392, 410, 270],
  [427, 328],
  [444, 442, 280, 284, 290, 292, 294, 278, 426, 430, 276, 440, 270, 412, 396, 390, 414, 392, 410]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [445, 328, 324, 322],
  [434, 436, 280, 284, 290, 292, 294, 278, 270, 276, 440, 324, 328, 322],
  [435, 440, 284, 290, 292, 294, 278, 426, 276, 444, 280, 412, 396, 390, 414, 392, 410, 270],
  [440, 328, 284, 290, 292, 294, 278, 276, 412, 396, 390, 414, 392, 410, 270, 324, 280, 322],
  [329],
  [43],
  [53, 438, 430, 436, 434, 442, 444],
  [59],
  [31, 438, 436, 430, 434, 442, 444],
  [39],
  [72, 80, 298, 228, 86, 282, 214, 290],
  [119],
  [389],
  [379],
  [295],
  [277],
  [349],
  [359],
  [291],
  [215, 314, 322, 324, 300]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [333],
  [293],
  [351],
  [323],
  [343],
  [125],
  [72, 80, 136, 134, 120, 138, 228, 214, 282, 298],
  [80, 298, 282, 136, 134, 120, 138, 228, 214],
  [298, 282, 136, 134, 120, 138, 228, 214],
  [81, 46],
  [447, 324, 284, 278, 280, 270],
  [437, 296, 270, 282, 278, 280],
  [324, 446, 270, 282, 278, 280, 296, 440, 284],
  [357],
  [325],
  [137],
  [139],
  [299],
  [441],
  [57]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [87, 120, 134],
  [77],
  [89, 282],
  [282, 62, 80, 86],
  [17, 360, 364, 376],
  [177, 230, 214, 220, 216, 278, 232, 234, 236, 238, 218, 280, 296],
  [217, 300, 314],
  [347, 230, 216, 232, 214],
  [377, 232, 234, 230, 214, 216],
  [365, 232, 234, 230, 214, 216],
  [335, 230, 216, 232, 214],
  [415, 346, 334],
  [165, 376, 364, 374],
  [410, 392, 86, 44, 78, 82, 84, 62, 30, 228, 218, 234, 236, 40, 390, 216, 284, 278, 414, 412, 232, 270, 280],
  [413, 232, 86, 44, 78, 82, 84, 62, 30, 228, 218, 234, 236, 40, 216],
  [415, 410, 86, 44, 78, 82, 84, 62, 30, 228, 218, 234, 236, 40, 390, 418, 232, 216],
  [410, 418, 86, 44, 78, 82, 84, 62, 30, 228, 218, 234, 236, 40, 390, 232, 216, 284, 278, 270, 280],
  [418, 390, 46, 44, 86, 78, 82, 84, 62, 30, 228, 218, 234, 236, 40, 232, 216, 284, 278, 270, 280],
  [390, 228, 278, 270, 280, 46, 44, 86, 78, 82, 84, 62, 30, 284, 218, 234, 236, 40, 232, 216],
  [391]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [63, 228, 214],
  [85, 228, 214],
  [83, 228, 214],
  [237, 300, 314],
  [219, 300, 314],
  [41, 414, 392, 418],
  [31, 414, 392, 418],
  [135],
  [121],
  [231, 218, 48, 44, 40, 30, 228, 232],
  [412, 316, 418, 392, 414, 46, 44],
  [316, 392, 418, 414, 46, 44],
  [365, 316],
  [171, 216, 228, 238, 220, 230, 234, 232],
  [377, 316],
  [177, 364, 376],
  [231, 404, 412, 414, 396, 418, 410],
  [221, 404, 412, 414, 396, 418, 410],
  [159, 364, 376],
  [215, 154, 176, 164, 158]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [28, 18, 16, 396, 410, 412, 414, 300],
  [315, 12, 28, 20, 26],
  [283, 22, 414, 26, 16, 28, 4, 8, 6, 20],
  [282, 80],
  [412, 410, 26, 28, 18, 8, 4, 16, 414, 418, 316],
  [410, 4, 316, 26, 28, 18, 8, 418, 16, 414],
  [411, 18, 16, 46],
  [392, 316, 418, 414, 410],
  [5],
  [9, 176, 158],
  [27, 176],
  [282],
  [415, 316],
  [418, 316, 18, 16, 28],
  [316, 28, 18, 16],
  [419, 28, 16, 18],
  [47, 18, 16],
  [36, 52, 40, 30, 16, 18],
  [179, 158, 18, 28, 30, 16, 176],
  [229, 158, 18, 28, 30, 16, 176, 404]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [45, 18, 16],
  [40, 231, 18, 30, 16, 228],
  [373],
  [41],
  [374, 229],
  [28, 18, 44, 46, 229, 30],
  [18, 178, 44, 46, 229, 30],
  [19, 414],
  [229, 46, 44, 30],
  [79, 16, 18],
  [317, 238, 230, 228],
  [419],
  [16, 228, 414, 392],
  [405],
  [239],
  [79],
  [45, 8, 12, 28, 26],
  [29, 412, 414],
  [16, 396, 412, 414, 410],
  [217, 396, 414, 412]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [214, 164, 168, 230, 220, 412, 414, 236, 396, 228],
  [228, 230, 220, 412, 414, 236, 396, 17],
  [393, 236],
  [229, 364, 18, 30],
  [228, 236, 414],
  [236, 414],
  [374, 214, 234, 230, 232, 216, 220],
  [414],
  [230],
  [347, 52, 36],
  [31],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))) else (if i < 640 then (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []))) else (if i < 680 then (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []) else (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 5),
  (1, 0, 2, 6),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 12),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 3, 4),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 3, 13),
  (1, 0, 3, 14),
  (1, 0, 4, 5),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 4, 14),
  (1, 0, 5, 10),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 6, 8),
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 10, 11),
  (1, 0, 10, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 11, 13),
  (1, 0, 11, 14),
  (1, 0, 12, 13),
  (1, 0, 12, 14),
  (1, 0, 13, 14),
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 6)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 13),
  (1, 1, 3, 14),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 5, 14),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 6, 12),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 11),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 12, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 10),
  (1, 2, 0, 14),
  (1, 2, 1, 5)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 8),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 5, 14),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 12),
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 8, 10),
  (1, 2, 8, 11),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 9, 10),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 9, 14),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 13, 14),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 10),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 12),
  (1, 3, 2, 6),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 5, 6)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 5, 10),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 12),
  (1, 3, 7, 10),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 8, 10),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 10, 12),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 10),
  (1, 4, 0, 11)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 0, 12),
  (1, 4, 0, 14),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 10),
  (1, 4, 2, 11),
  (1, 4, 2, 12),
  (1, 4, 2, 14),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 7, 12),
  (1, 4, 7, 14),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 14),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 4, 9, 14),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 9),
  (1, 5, 1, 13),
  (1, 5, 2, 7),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 14),
  (1, 5, 3, 4)
]

def keysAtPart11 : Array (Key) := #[
  (1, 5, 3, 7),
  (1, 5, 3, 9),
  (1, 5, 3, 13),
  (1, 5, 4, 7),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 14),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 10, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 5, 10, 14),
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 5, 13, 14),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 3, 4),
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 3, 13),
  (1, 7, 3, 14),
  (1, 7, 4, 5),
  (1, 7, 4, 9),
  (1, 7, 4, 10)
]

def keysAtPart13 : Array (Key) := #[
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 14),
  (1, 7, 5, 9),
  (1, 7, 5, 13),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 11, 13),
  (1, 7, 11, 14),
  (1, 7, 12, 13),
  (1, 7, 12, 14),
  (1, 7, 13, 14),
  (1, 9, 0, 6)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 0, 14),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 10),
  (1, 9, 3, 13),
  (1, 9, 3, 14),
  (1, 9, 4, 6),
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 14),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 7, 14),
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 13, 14),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 6)
]

def keysAtPart16 : Array (Key) := #[
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 6, 7),
  (1, 10, 6, 8)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 9, 11),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 11, 0, 1),
  (1, 11, 0, 2),
  (1, 11, 0, 6)
]

def keysAtPart18 : Array (Key) := #[
  (1, 11, 0, 8),
  (1, 11, 0, 9),
  (1, 11, 0, 10),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 1, 2),
  (1, 11, 1, 5),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 2, 5),
  (1, 11, 2, 6),
  (1, 11, 2, 7),
  (1, 11, 2, 9),
  (1, 11, 2, 10),
  (1, 11, 2, 13),
  (1, 11, 2, 14),
  (1, 11, 5, 6),
  (1, 11, 5, 8),
  (1, 11, 5, 9),
  (1, 11, 5, 10)
]

def keysAtPart19 : Array (Key) := #[
  (1, 11, 5, 13),
  (1, 11, 5, 14),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 7, 8),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 2),
  (1, 12, 0, 6),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 0, 10)
]

def keysAtPart20 : Array (Key) := #[
  (1, 12, 0, 13),
  (1, 12, 0, 14),
  (1, 12, 1, 2),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 2, 6),
  (1, 12, 2, 7),
  (1, 12, 2, 9),
  (1, 12, 2, 10),
  (1, 12, 2, 13),
  (1, 12, 2, 14),
  (1, 12, 6, 7),
  (1, 12, 6, 8),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 13),
  (1, 12, 7, 14),
  (1, 12, 8, 9)
]

def keysAtPart21 : Array (Key) := #[
  (1, 12, 8, 10),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 9, 13),
  (1, 13, 0, 1),
  (1, 13, 0, 3),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 0, 12),
  (1, 13, 0, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 3),
  (1, 13, 1, 7),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 1, 14),
  (1, 13, 2, 3),
  (1, 13, 2, 11)
]

def keysAtPart22 : Array (Key) := #[
  (1, 13, 2, 12),
  (1, 13, 3, 7),
  (1, 13, 3, 9),
  (1, 13, 3, 10),
  (1, 13, 3, 12),
  (1, 13, 3, 14),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 9, 14),
  (1, 13, 10, 11),
  (1, 13, 10, 12),
  (1, 13, 10, 14),
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 12, 14),
  (1, 14, 2, 6)
]

def keysAtPart23 : Array (Key) := #[
  (1, 14, 2, 7),
  (1, 14, 2, 8),
  (1, 14, 2, 9),
  (1, 14, 3, 5),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 4, 6),
  (1, 14, 4, 7),
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 9),
  (1, 14, 5, 10),
  (1, 14, 6, 7),
  (1, 14, 6, 8)
]

def keysAtPart24 : Array (Key) := #[
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 13),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (2, 31866, 0, 0),
  (2, 31850, 0, 0),
  (2, 23658, 0, 0),
  (2, 31870, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 25686, 0, 0),
  (2, 23642, 0, 0),
  (2, 31869, 0, 0),
  (2, 25170, 0, 0),
  (2, 25690, 0, 0),
  (2, 31483, 0, 0),
  (2, 24789, 0, 0),
  (2, 8405, 0, 0),
  (2, 31997, 0, 0),
  (2, 24668, 0, 0),
  (2, 31868, 0, 0),
  (2, 26195, 0, 0),
  (2, 25684, 0, 0),
  (2, 16454, 0, 0),
  (2, 31818, 0, 0),
  (2, 27722, 0, 0),
  (2, 26178, 0, 0),
  (2, 26194, 0, 0),
  (2, 25794, 0, 0),
  (2, 7273, 0, 0)
]

def keysAtPart26 : Array (Key) := #[
  (2, 23147, 0, 0),
  (2, 26355, 0, 0),
  (2, 8257, 0, 0),
  (2, 25202, 0, 0),
  (2, 24267, 0, 0),
  (2, 18147, 0, 0),
  (2, 28234, 0, 0),
  (2, 7787, 0, 0),
  (2, 25152, 0, 0),
  (2, 24662, 0, 0),
  (2, 19691, 0, 0),
  (2, 26186, 0, 0),
  (2, 17478, 0, 0),
  (2, 15487, 0, 0),
  (2, 30844, 0, 0),
  (2, 23779, 0, 0),
  (2, 27730, 0, 0),
  (2, 25714, 0, 0),
  (2, 24641, 0, 0),
  (2, 22625, 0, 0)
]

def keysAtPart27 : Array (Key) := #[
  (2, 8273, 0, 0),
  (2, 21091, 0, 0),
  (2, 14461, 0, 0),
  (2, 32458, 0, 0),
  (2, 30290, 0, 0),
  (2, 8277, 0, 0),
  (2, 6369, 0, 0),
  (2, 6377, 0, 0),
  (2, 14589, 0, 0),
  (2, 16609, 0, 0),
  (2, 23785, 0, 0),
  (2, 24138, 0, 0),
  (2, 9301, 0, 0),
  (2, 23627, 0, 0),
  (2, 24786, 0, 0),
  (2, 29427, 0, 0),
  (2, 8913, 0, 0),
  (2, 29266, 0, 0),
  (2, 29425, 0, 0),
  (2, 17637, 0, 0)
]

def keysAtPart28 : Array (Key) := #[
  (2, 31993, 0, 0),
  (2, 705, 0, 0),
  (2, 4705, 0, 0),
  (2, 25329, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 200 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))) else (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))))) else (if i < 420 then (if i < 340 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))) else (if i < 380 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)))) else (if i < 500 then (if i < 460 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0))) else (if i < 540 then (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0)) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(317, 301), (326, 311), (327, 315), (328, 317), (329, 323), (330, 325), (517, 0)],
  [(564, 309), (319, 301), (331, 311), (338, 315), (339, 317), (340, 323), (341, 325), (516, 0)],
  [(433, 393), (442, 397), (449, 411), (450, 413), (451, 415), (452, 419), (498, 0)],
  [(564, 309), (566, 409), (498, 396), (425, 391), (441, 405), (525, 322), (535, 318), (352, 0)],
  [(148, 91), (157, 95), (161, 101), (167, 105), (170, 107), (173, 115), (531, 0)],
  [(564, 309), (324, 301), (337, 311), (346, 315), (350, 317), (354, 323), (355, 325), (516, 0)],
  [(568, 117), (517, 322), (536, 318), (352, 0)],
  [(403, 363), (416, 381), (537, 0)],
  [(393, 361), (402, 365), (403, 375), (404, 377), (405, 379), (514, 0)],
  [(572, 363), (406, 373), (408, 379), (409, 381), (411, 389), (521, 0)],
  [(572, 363), (573, 365), (551, 376), (413, 373), (419, 379), (420, 381), (422, 389), (521, 0)],
  [(572, 363), (574, 360), (395, 373), (399, 381), (401, 389), (537, 0)],
  [(154, 93), (165, 103), (172, 111), (174, 119), (570, 0)],
  [(146, 91), (155, 95), (159, 101), (163, 105), (164, 107), (165, 115), (531, 0)],
  [(577, 103), (145, 93), (147, 111), (149, 119), (570, 0)],
  [(145, 91), (150, 95), (151, 101), (152, 105), (153, 107), (154, 115), (531, 0)],
  [(396, 375), (400, 387), (575, 0)],
  [(575, 374), (412, 373), (418, 389), (571, 0)],
  [(318, 301), (332, 315), (333, 317), (334, 319), (335, 323), (336, 325), (580, 361), (581, 386), (410, 365), (417, 375), (421, 377), (423, 379), (514, 0)],
  [(400, 361), (410, 365), (417, 375), (421, 377), (423, 379), (514, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(577, 103), (579, 93), (582, 311), (166, 111), (168, 119), (570, 0)],
  [(147, 91), (156, 95), (160, 101), (166, 105), (169, 107), (172, 115), (531, 0)],
  [(577, 103), (579, 93), (582, 311), (585, 111), (584, 105), (576, 115), (578, 91), (570, 118), (158, 95), (162, 101), (171, 107), (531, 0)],
  [(283, 277), (288, 279), (294, 281), (297, 283), (304, 291), (305, 293), (306, 295), (307, 297), (308, 299), (499, 0)],
  [(587, 287), (263, 221), (269, 239), (556, 0)],
  [(217, 155), (225, 159), (229, 165), (234, 169), (239, 177), (588, 229), (506, 220), (257, 219), (264, 237), (549, 0)],
  [(260, 219), (266, 229), (274, 237), (275, 239), (546, 0)],
  [(583, 387), (211, 153), (219, 157), (223, 165), (224, 169), (225, 171), (226, 173), (227, 175), (228, 179), (524, 0)],
  [(583, 387), (213, 153), (221, 157), (234, 171), (235, 173), (236, 175), (238, 179), (553, 0)],
  [(52, 31), (61, 37), (67, 39), (72, 41), (78, 43), (81, 45), (87, 53), (88, 55), (89, 57), (90, 59), (508, 0)],
  [(564, 309), (566, 409), (569, 327), (436, 393), (454, 411), (525, 0)],
  [(101, 63), (110, 71), (115, 73), (122, 81), (123, 83), (124, 85), (125, 87), (126, 89), (496, 0)],
  [(595, 75), (504, 62), (95, 61), (99, 71), (105, 83), (106, 85), (560, 0)],
  [(566, 409), (587, 287), (527, 438), (462, 425), (473, 429), (480, 435), (485, 437), (528, 0)],
  [(564, 309), (565, 313), (569, 327), (463, 431), (464, 435), (465, 437), (466, 439), (467, 441), (468, 443), (469, 445), (509, 0)],
  [(587, 287), (597, 432), (459, 425), (470, 429), (478, 435), (479, 437), (528, 0)],
  [(564, 309), (565, 313), (569, 327), (582, 311), (483, 435), (488, 437), (492, 439), (494, 441), (534, 0)],
  [(564, 309), (565, 313), (569, 327), (582, 311), (587, 287), (598, 427), (600, 445), (534, 438), (462, 425), (473, 429), (476, 431), (491, 443), (528, 0)],
  [(474, 431), (482, 443), (599, 0)],
  [(598, 427), (600, 445), (602, 435), (601, 436), (475, 431), (487, 443), (599, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(325, 301), (347, 315), (351, 317), (356, 325), (586, 0)],
  [(50, 31), (59, 37), (70, 41), (77, 45), (78, 47), (79, 53), (80, 55), (503, 0)],
  [(604, 329), (605, 43), (68, 39), (92, 57), (93, 59), (598, 427), (512, 0)],
  [(56, 31), (64, 37), (76, 41), (86, 45), (90, 47), (93, 53), (94, 55), (503, 0)],
  [(605, 43), (607, 59), (47, 37), (48, 39), (49, 41), (53, 53), (54, 55), (55, 57), (510, 0)],
  [(48, 31), (57, 37), (65, 41), (66, 45), (67, 47), (68, 53), (69, 55), (503, 0)],
  [(595, 75), (596, 88), (98, 61), (114, 71), (131, 77), (135, 79), (141, 83), (143, 85), (513, 0)],
  [(149, 91), (158, 95), (162, 101), (168, 105), (171, 107), (174, 115), (531, 0)],
  [(583, 387), (401, 361), (411, 365), (418, 375), (422, 377), (551, 0)],
  [(583, 387), (398, 361), (408, 365), (415, 375), (419, 377), (551, 0)],
  [(291, 279), (300, 283), (309, 291), (314, 297), (315, 299), (500, 0)],
  [(281, 279), (282, 283), (284, 291), (285, 297), (286, 299), (500, 0)],
  [(361, 331), (372, 335), (378, 341), (385, 345), (389, 347), (526, 0)],
  [(616, 349), (364, 331), (375, 335), (381, 341), (388, 345), (392, 347), (515, 0)],
  [(289, 279), (298, 283), (310, 297), (311, 299), (529, 0)],
  [(564, 309), (565, 313), (569, 327), (582, 311), (246, 229), (247, 231), (251, 239), (548, 0)],
  [(616, 349), (357, 331), (365, 335), (366, 341), (367, 345), (368, 347), (515, 0)],
  [(618, 291), (290, 279), (299, 283), (312, 297), (313, 299), (500, 0)],
  [(616, 349), (362, 331), (373, 335), (379, 341), (386, 345), (390, 347), (515, 0)],
  [(577, 103), (579, 93), (582, 311), (585, 111), (611, 119), (322, 301), (344, 315), (348, 317), (353, 325), (570, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(616, 349), (359, 331), (370, 335), (376, 341), (382, 345), (383, 347), (515, 0)],
  [(182, 123), (186, 127), (187, 133), (188, 141), (189, 143), (190, 145), (191, 149), (497, 0)],
  [(618, 291), (625, 125), (610, 86), (107, 63), (140, 83), (142, 85), (144, 89), (501, 0)],
  [(595, 75), (626, 72), (96, 61), (109, 71), (116, 77), (117, 79), (119, 83), (120, 85), (121, 87), (513, 0)],
  [(595, 75), (618, 291), (627, 80), (97, 61), (113, 71), (127, 77), (132, 79), (136, 83), (137, 85), (138, 87), (532, 0)],
  [(595, 75), (97, 61), (104, 63), (113, 71), (118, 73), (132, 79), (136, 83), (137, 85), (138, 87), (139, 89), (505, 0)],
  [(604, 329), (614, 295), (615, 277), (618, 291), (621, 293), (623, 323), (484, 435), (489, 437), (495, 441), (601, 0)],
  [(614, 295), (615, 277), (618, 291), (621, 293), (461, 425), (465, 427), (472, 429), (475, 431), (479, 433), (486, 441), (487, 443), (488, 445), (489, 447), (533, 0)],
  [(604, 329), (614, 295), (615, 277), (618, 291), (621, 293), (623, 323), (631, 437), (598, 427), (600, 445), (601, 434), (460, 425), (471, 429), (474, 431), (478, 433), (482, 443), (533, 0)],
  [(616, 349), (363, 331), (374, 335), (380, 341), (387, 345), (391, 347), (515, 0)],
  [(582, 311), (616, 349), (617, 359), (620, 333), (622, 351), (623, 323), (624, 343), (633, 357), (323, 301), (345, 315), (349, 317), (544, 0)],
  [(184, 123), (193, 127), (196, 133), (202, 141), (203, 143), (204, 145), (205, 149), (497, 0)],
  [(185, 123), (194, 127), (197, 133), (206, 141), (207, 143), (208, 145), (209, 149), (497, 0)],
  [(604, 329), (605, 43), (607, 59), (609, 39), (616, 349), (617, 359), (620, 333), (623, 323), (624, 343), (633, 357), (634, 325), (280, 271), (292, 279), (295, 281), (302, 283), (303, 285), (316, 297), (598, 427), (600, 445), (630, 447), (631, 437), (632, 440), (477, 431), (481, 435), (490, 439), (493, 443), (512, 56), (606, 53), (608, 31), (63, 37), (75, 41), (85, 45), (89, 47), (557, 0)],
  [(605, 43), (607, 59), (609, 39), (616, 349), (617, 359), (620, 333), (624, 343), (633, 357), (467, 427), (477, 431), (481, 435), (486, 437), (490, 439), (493, 443), (494, 445), (512, 56), (606, 53), (608, 31), (63, 37), (75, 41), (85, 45), (89, 47), (557, 0)],
  [(616, 349), (617, 359), (620, 333), (624, 343), (633, 357), (55, 31), (63, 37), (75, 41), (85, 45), (89, 47), (92, 53), (557, 0)],
  [(625, 125), (635, 137), (636, 139), (107, 63), (121, 73), (138, 81), (140, 83), (142, 85), (144, 89), (501, 0)],
  [(102, 63), (111, 71), (116, 73), (127, 81), (128, 83), (129, 85), (130, 87), (131, 89), (496, 0)],
  [(595, 75), (637, 299), (641, 77), (98, 61), (114, 71), (135, 79), (139, 81), (141, 83), (143, 85), (144, 87), (513, 0)],
  [(595, 75), (637, 299), (641, 77), (642, 89), (504, 72), (96, 61), (109, 71), (117, 79), (119, 83), (120, 85), (513, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(11, 7), (27, 13), (28, 19), (29, 21), (30, 23), (31, 25), (32, 27), (33, 29), (543, 0)],
  [(587, 287), (614, 295), (615, 277), (618, 291), (621, 293), (637, 299), (232, 165), (237, 169), (561, 0)],
  [(564, 309), (565, 313), (569, 327), (582, 311), (623, 323), (634, 325), (253, 229), (254, 231), (256, 239), (548, 0)],
  [(587, 287), (615, 277), (616, 349), (617, 359), (618, 291), (621, 293), (624, 343), (633, 357), (360, 331), (377, 341), (384, 345), (558, 0)],
  [(583, 387), (587, 287), (612, 389), (613, 379), (614, 295), (615, 277), (618, 291), (621, 293), (397, 361), (413, 373), (414, 375), (563, 0)],
  [(583, 387), (587, 287), (612, 389), (613, 379), (614, 295), (615, 277), (618, 291), (621, 293), (394, 361), (406, 373), (407, 375), (563, 0)],
  [(587, 287), (615, 277), (616, 349), (617, 359), (618, 291), (621, 293), (624, 343), (633, 357), (358, 331), (369, 341), (371, 345), (558, 0)],
  [(616, 349), (633, 357), (428, 391), (436, 393), (444, 397), (448, 405), (454, 411), (456, 413), (458, 419), (530, 0)],
  [(583, 387), (613, 379), (212, 153), (220, 157), (229, 171), (230, 173), (231, 175), (233, 179), (553, 0)],
  [(604, 329), (605, 43), (607, 59), (614, 295), (615, 277), (618, 291), (621, 293), (623, 323), (634, 325), (638, 441), (641, 77), (603, 396), (438, 395), (441, 405), (445, 419), (559, 0)],
  [(605, 43), (607, 59), (641, 77), (427, 391), (439, 395), (447, 405), (453, 411), (457, 419), (559, 0)],
  [(605, 43), (607, 59), (641, 77), (440, 395), (448, 405), (559, 0)],
  [(605, 43), (607, 59), (641, 77), (654, 413), (655, 415), (653, 392), (430, 395), (432, 405), (559, 0)],
  [(566, 409), (609, 39), (639, 57), (654, 413), (656, 410), (434, 393), (443, 397), (454, 415), (520, 0)],
  [(604, 329), (614, 295), (615, 277), (618, 291), (621, 293), (623, 323), (634, 325), (638, 441), (654, 413), (657, 418), (437, 393), (445, 397), (455, 411), (458, 415), (603, 0)],
  [(424, 393), (425, 397), (426, 411), (427, 413), (428, 415), (429, 419), (498, 0)],
  [(595, 75), (95, 61), (99, 71), (100, 73), (104, 81), (105, 83), (106, 85), (107, 87), (108, 89), (560, 0)],
  [(106, 63), (120, 73), (137, 81), (142, 87), (143, 89), (504, 0)],
  [(105, 63), (119, 73), (136, 81), (140, 87), (141, 89), (504, 0)],
  [(564, 309), (565, 313), (569, 327), (582, 311), (623, 323), (634, 325), (268, 229), (272, 231), (278, 239), (548, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(564, 309), (565, 313), (569, 327), (582, 311), (623, 323), (634, 325), (258, 229), (259, 231), (262, 239), (548, 0)],
  [(566, 409), (609, 39), (639, 57), (659, 391), (58, 37), (71, 45), (72, 47), (73, 53), (541, 0)],
  [(566, 409), (609, 39), (639, 57), (659, 391), (47, 37), (51, 45), (52, 47), (53, 53), (541, 0)],
  [(183, 123), (192, 127), (195, 133), (198, 141), (199, 143), (200, 145), (201, 149), (497, 0)],
  [(175, 123), (176, 127), (177, 133), (178, 141), (179, 143), (180, 145), (181, 149), (497, 0)],
  [(635, 137), (636, 139), (637, 299), (659, 391), (667, 135), (668, 121), (247, 215), (254, 217), (271, 235), (272, 237), (593, 47), (640, 87), (628, 282), (660, 63), (661, 85), (662, 83), (629, 81), (279, 271), (287, 279), (293, 281), (296, 285), (658, 78), (112, 71), (117, 73), (135, 89), (496, 0)],
  [(566, 409), (569, 327), (609, 39), (634, 325), (639, 57), (659, 391), (567, 410), (520, 396), (443, 0)],
  [(564, 309), (566, 409), (569, 327), (623, 323), (634, 325), (659, 391), (670, 412), (447, 405), (453, 411), (525, 0)],
  [(583, 387), (623, 323), (634, 325), (394, 361), (407, 375), (573, 0)],
  [(217, 155), (225, 159), (229, 165), (239, 177), (507, 0)],
  [(583, 387), (623, 323), (634, 325), (397, 361), (414, 375), (574, 0)],
  [(583, 387), (214, 153), (222, 157), (232, 165), (237, 169), (239, 171), (241, 173), (242, 175), (243, 179), (524, 0)],
  [(659, 391), (247, 215), (259, 219), (265, 229), (272, 237), (550, 0)],
  [(659, 391), (245, 215), (257, 219), (263, 229), (264, 237), (550, 0)],
  [(583, 387), (211, 153), (219, 157), (223, 165), (224, 169), (225, 171), (226, 173), (227, 175), (228, 179), (524, 0)],
  [(244, 217), (245, 221), (246, 229), (247, 231), (248, 233), (249, 235), (251, 239), (507, 0)],
  [(564, 309), (565, 313), (569, 327), (582, 311), (623, 323), (634, 325), (659, 391), (542, 20), (5, 5), (19, 9), (40, 27), (519, 0)],
  [(564, 309), (582, 311), (623, 323), (634, 325), (320, 301), (342, 317), (343, 319), (518, 0)],
  [(566, 409), (587, 287), (615, 277), (618, 291), (621, 293), (637, 299), (659, 391), (287, 279), (296, 285), (301, 297), (562, 0)],
  [(595, 75), (637, 299), (641, 77), (667, 135), (668, 121), (640, 87), (643, 62), (95, 61), (99, 71), (103, 79), (105, 83), (106, 85), (513, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(569, 327), (634, 325), (659, 391), (567, 392), (519, 396), (431, 0)],
  [(564, 309), (566, 409), (569, 327), (623, 323), (634, 325), (659, 391), (684, 412), (435, 393), (447, 405), (525, 0)],
  [(566, 409), (605, 43), (607, 59), (609, 39), (639, 57), (659, 391), (434, 393), (443, 397), (453, 413), (454, 415), (455, 419), (520, 44), (665, 41), (666, 31), (60, 37), (83, 53), (84, 55), (502, 0)],
  [(564, 309), (566, 409), (569, 327), (623, 323), (634, 325), (659, 391), (567, 412), (525, 404), (447, 0)],
  [(564, 309), (565, 313), (569, 327), (582, 311), (613, 379), (623, 323), (634, 325), (0, 7), (1, 11), (2, 13), (3, 17), (4, 19), (5, 21), (6, 23), (7, 25), (8, 27), (9, 29), (542, 300), (681, 315), (321, 317), (672, 365), (674, 377), (543, 360), (675, 177), (678, 159), (396, 375), (545, 154), (592, 169), (210, 153), (217, 171), (218, 179), (511, 0)],
  [(688, 5), (10, 7), (16, 11), (17, 17), (18, 19), (19, 21), (20, 23), (21, 25), (23, 29), (540, 0)],
  [(688, 5), (14, 7), (22, 9), (25, 11), (32, 17), (36, 19), (40, 21), (42, 23), (44, 25), (46, 29), (522, 0)],
  [(595, 75), (618, 291), (637, 299), (641, 77), (667, 135), (668, 121), (683, 80), (640, 87), (97, 61), (113, 71), (132, 79), (136, 83), (137, 85), (532, 0)],
  [(623, 323), (634, 325), (659, 391), (448, 405), (458, 419), (594, 0)],
  [(605, 43), (607, 59), (609, 39), (639, 57), (688, 5), (672, 365), (674, 377), (692, 415), (675, 177), (678, 159), (690, 27), (689, 9), (685, 410), (434, 393), (686, 46), (665, 41), (666, 31), (61, 37), (87, 53), (88, 55), (502, 0)],
  [(604, 329), (614, 295), (615, 277), (618, 291), (621, 293), (623, 323), (634, 325), (638, 441), (659, 391), (691, 282), (692, 415), (693, 418), (279, 271), (287, 279), (293, 281), (296, 285), (437, 393), (445, 397), (455, 411), (457, 413), (603, 0)],
  [(445, 397), (455, 411), (457, 413), (458, 415), (694, 316), (680, 300), (321, 0)],
  [(605, 43), (607, 59), (609, 39), (639, 57), (52, 31), (61, 37), (72, 41), (87, 53), (88, 55), (502, 0)],
  [(605, 43), (607, 59), (609, 39), (616, 349), (617, 359), (620, 333), (624, 343), (633, 357), (639, 57), (696, 47), (502, 54), (557, 44), (84, 0)],
  [(564, 309), (565, 313), (569, 327), (582, 311), (605, 43), (609, 39), (623, 323), (634, 325), (639, 57), (218, 155), (240, 171), (694, 316), (321, 301), (542, 20), (13, 7), (24, 11), (38, 23), (39, 25), (552, 0)],
  [(564, 309), (565, 313), (569, 327), (582, 311), (587, 287), (605, 43), (609, 39), (614, 295), (615, 277), (618, 291), (621, 293), (623, 323), (634, 325), (637, 299), (639, 57), (659, 391), (691, 282), (246, 215), (253, 217), (263, 221), (265, 231), (266, 233), (267, 235), (269, 239), (694, 316), (695, 419), (698, 179), (293, 281), (321, 301), (589, 171), (542, 20), (13, 7), (24, 11), (38, 23), (39, 25), (552, 154), (215, 165), (216, 169), (556, 0)],
  [(51, 31), (60, 37), (71, 41), (83, 53), (697, 0)],
  [(616, 349), (617, 359), (620, 333), (624, 343), (633, 357), (259, 219), (270, 233), (696, 47), (700, 45), (669, 48), (62, 37), (91, 53), (557, 0)],
  [(613, 379), (395, 361), (406, 365), (412, 375), (413, 377), (514, 0)],
  [(572, 363), (583, 387), (612, 389), (613, 379), (702, 373), (49, 31), (58, 37), (71, 45), (72, 47), (73, 53), (74, 55), (523, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(587, 287), (613, 379), (614, 295), (615, 277), (618, 291), (621, 293), (637, 299), (691, 282), (246, 215), (253, 217), (258, 219), (263, 221), (265, 231), (266, 233), (267, 235), (268, 237), (269, 239), (287, 279), (293, 281), (301, 297), (648, 377), (649, 365), (645, 177), (591, 159), (592, 169), (652, 165), (556, 0)],
  [(691, 282), (246, 215), (253, 217), (258, 219), (263, 221), (265, 231), (266, 233), (267, 235), (268, 237), (269, 239), (704, 374), (287, 279), (293, 281), (301, 297), (647, 347), (650, 335), (648, 377), (649, 365), (396, 361), (645, 177), (651, 415), (678, 159), (644, 17), (686, 411), (695, 419), (699, 404), (432, 393), (441, 397), (447, 413), (498, 0)],
  [(688, 5), (691, 282), (246, 215), (253, 217), (258, 219), (263, 221), (265, 231), (266, 233), (267, 235), (268, 237), (269, 239), (705, 28), (287, 279), (293, 281), (301, 297), (15, 7), (23, 9), (26, 11), (33, 17), (41, 21), (43, 23), (45, 25), (645, 177), (538, 0)],
  [(688, 5), (691, 282), (12, 7), (18, 9), (28, 17), (34, 21), (35, 23), (36, 27), (37, 29), (682, 0)],
  [(587, 287), (614, 295), (615, 277), (618, 291), (621, 293), (637, 299), (691, 282), (246, 215), (253, 217), (258, 219), (263, 221), (265, 231), (266, 233), (267, 235), (268, 237), (269, 239), (287, 279), (293, 281), (301, 297), (647, 347), (650, 335), (648, 377), (649, 365), (645, 177), (651, 415), (678, 159), (707, 19), (706, 178), (233, 165), (238, 169), (556, 0)],
  [(625, 125), (635, 137), (636, 139), (667, 135), (668, 121), (103, 63), (117, 73), (132, 81), (133, 83), (134, 85), (135, 89), (501, 0)],
  [(564, 309), (565, 313), (569, 327), (582, 311), (623, 323), (634, 325), (321, 301), (342, 315), (548, 0)],
  [(604, 329), (614, 295), (615, 277), (618, 291), (621, 293), (623, 323), (634, 325), (638, 441), (659, 391), (691, 282), (437, 393), (445, 397), (455, 411), (457, 413), (458, 415), (279, 271), (287, 279), (293, 281), (296, 285), (603, 0)],
  [(623, 323), (634, 325), (659, 391), (667, 135), (668, 121), (691, 282), (703, 41), (711, 419), (593, 47), (707, 19), (640, 87), (279, 271), (287, 279), (293, 281), (296, 285), (666, 31), (686, 411), (700, 45), (709, 79), (701, 231), (687, 316), (321, 301), (342, 315), (710, 238), (619, 215), (646, 217), (663, 237), (664, 219), (275, 233), (277, 235), (660, 63), (661, 85), (662, 83), (656, 0)],
  [(711, 419), (432, 393), (441, 397), (446, 411), (447, 413), (448, 415), (498, 0)],
  [(659, 391), (711, 419), (713, 405), (251, 215), (256, 217), (262, 219), (269, 229), (273, 231), (275, 233), (277, 235), (278, 237), (549, 0)],
  [(625, 125), (635, 137), (636, 139), (667, 135), (668, 121), (103, 63), (117, 73), (132, 81), (133, 83), (134, 85), (135, 89), (501, 0)],
  [(703, 41), (51, 31), (60, 37), (81, 47), (82, 49), (83, 53), (84, 55), (554, 0)],
  [(659, 391), (688, 5), (711, 419), (15, 7), (23, 9), (33, 17), (37, 19), (41, 21), (46, 27), (539, 0)],
  [(711, 419), (707, 19), (717, 29), (680, 300), (693, 316), (321, 0)],
  [(659, 391), (713, 405), (714, 239), (244, 215), (252, 219), (253, 229), (254, 231), (255, 237), (547, 0)],
  [(587, 287), (614, 295), (615, 277), (618, 291), (621, 293), (637, 299), (659, 391), (691, 282), (713, 405), (714, 239), (719, 217), (293, 281), (547, 218), (710, 317), (590, 233), (261, 235), (672, 365), (674, 377), (675, 177), (678, 159), (556, 0)],
  [(582, 311), (613, 379), (623, 323), (634, 325), (714, 239), (707, 19), (717, 29), (719, 217), (11, 7), (27, 13), (29, 21), (30, 23), (31, 25), (32, 27), (710, 317), (681, 315), (672, 365), (674, 377), (543, 360), (675, 177), (678, 159), (396, 375), (592, 169), (652, 165), (720, 214), (248, 233), (249, 235), (679, 154), (673, 171), (210, 153), (218, 179), (511, 0)],
  [(711, 419), (713, 405), (431, 397), (434, 411), (435, 413), (436, 415), (676, 231), (677, 221), (707, 19), (717, 29), (718, 16), (719, 217), (11, 7), (27, 13), (29, 21), (30, 23), (31, 25), (32, 27), (721, 228), (246, 215), (266, 233), (267, 235), (704, 374), (648, 377), (649, 365), (396, 361), (543, 0)],
  [(246, 215), (253, 217), (265, 231), (266, 233), (267, 235), (704, 374), (648, 377), (396, 361), (644, 17), (696, 47), (700, 45), (708, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(623, 323), (634, 325), (659, 391), (667, 135), (668, 121), (691, 282), (703, 41), (711, 419), (714, 239), (715, 79), (593, 47), (722, 393), (640, 87), (279, 271), (287, 279), (293, 281), (296, 285), (666, 31), (712, 16), (17, 9), (27, 13), (29, 21), (32, 27), (33, 29), (681, 315), (716, 45), (671, 316), (321, 301), (710, 230), (619, 215), (646, 217), (664, 219), (270, 233), (271, 235), (660, 63), (661, 85), (662, 83), (657, 0)],
  [(711, 419), (722, 393), (707, 19), (724, 228), (666, 31), (246, 215), (253, 217), (265, 231), (266, 233), (267, 235), (723, 364), (649, 0)],
  [(587, 287), (613, 379), (614, 295), (615, 277), (618, 291), (621, 293), (637, 299), (691, 282), (714, 239), (648, 377), (649, 365), (293, 281), (591, 159), (592, 169), (652, 165), (675, 177), (556, 0)],
  [(711, 419), (714, 239), (707, 19), (725, 236), (250, 215), (255, 217), (264, 221), (268, 229), (272, 231), (274, 233), (276, 235), (710, 317), (648, 377), (649, 365), (726, 374), (396, 361), (644, 17), (693, 28), (712, 392), (717, 412), (435, 0)],
  [(616, 349), (623, 323), (633, 357), (634, 325), (659, 391), (711, 419), (713, 405), (714, 239), (727, 414), (436, 393), (444, 397), (454, 411), (456, 413), (594, 316), (321, 301), (342, 315), (710, 228), (619, 215), (646, 217), (266, 233), (647, 347), (650, 335), (530, 0)],
  [(616, 349), (617, 359), (620, 333), (624, 343), (633, 357), (728, 230), (360, 331), (377, 341), (384, 345), (265, 229), (555, 46), (593, 0)],
  [(616, 349), (617, 359), (620, 333), (624, 343), (633, 357), (659, 391), (711, 419), (713, 405), (727, 414), (47, 37), (52, 47), (53, 53), (436, 393), (444, 397), (454, 411), (456, 413), (729, 347), (530, 334), (358, 331), (369, 341), (371, 345), (555, 0)],
  [(605, 43), (607, 59), (616, 349), (617, 359), (620, 333), (624, 343), (633, 357), (641, 77), (659, 391), (667, 135), (668, 121), (703, 41), (711, 419), (713, 405), (715, 79), (727, 414), (728, 230), (730, 31), (640, 87), (436, 393), (440, 395), (444, 397), (454, 411), (456, 413), (247, 215), (254, 217), (259, 219), (265, 229), (270, 233), (271, 235), (272, 237), (593, 47), (660, 63), (661, 85), (662, 83), (559, 44), (60, 37), (83, 53), (729, 347), (530, 334), (358, 331), (369, 341), (371, 345), (555, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 644 then (if i < 604 then (if i < 584 then hintsAtPart0[i-564]?.getD [] else hintsAtPart1[i-584]?.getD []) else (if i < 624 then hintsAtPart2[i-604]?.getD [] else hintsAtPart3[i-624]?.getD [])) else (if i < 684 then (if i < 664 then hintsAtPart4[i-644]?.getD [] else hintsAtPart5[i-664]?.getD []) else (if i < 704 then hintsAtPart6[i-684]?.getD [] else (if i < 724 then hintsAtPart7[i-704]?.getD [] else hintsAtPart8[i-724]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (564+i)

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
theorem allSeedsChunk560 : (List.range' 560 4).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 564) : testSeed i = true := by
  have partition : List.range 564 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 4) := by decide +kernel
  have all : (List.range 564).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560]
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
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 168) : testRup i = true := by
  have partition : List.range 168 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) := by decide +kernel
  have all : (List.range 168).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 564 731 allSeeds
  · intro j lo hi
    have check := allRup (j-564) (by omega)
    have e : 564+(j-564) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29927_aux

theorem PEqualNP.Outside.L_lib_29927 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [4, 12], [4, 5], [5, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29927_aux.verified M hM
