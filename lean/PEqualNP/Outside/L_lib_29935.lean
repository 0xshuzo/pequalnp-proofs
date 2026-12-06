import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29935_aux
def base : List (List ℕ) := [[6, 10], [2, 3], [3, 4], [4, 13], [5, 14], [0, 7], [1, 11], [0, 8], [6, 9], [0, 6], [1, 6], [1, 12], [1, 2], [4, 5], [0, 5]]
def n : ℕ := 15
def s : ℕ := 5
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
  [3, 5],
  [3, 7],
  [3, 9],
  [3, 15],
  [3, 17],
  [3, 19],
  [3, 23],
  [3, 25],
  [3, 29],
  [5, 7],
  [5, 15],
  [5, 17],
  [5, 19],
  [5, 27],
  [7, 9],
  [7, 15],
  [7, 17],
  [7, 19],
  [7, 23],
  [7, 25]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [7, 29],
  [9, 15],
  [9, 17],
  [9, 19],
  [9, 23],
  [9, 25],
  [9, 27],
  [15, 23],
  [15, 25],
  [15, 27],
  [15, 29],
  [17, 23],
  [17, 25],
  [17, 27],
  [17, 29],
  [19, 23],
  [19, 25],
  [19, 27],
  [19, 29],
  [23, 27]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [23, 29],
  [25, 27],
  [25, 29],
  [27, 29],
  [31, 43],
  [31, 45],
  [31, 47],
  [31, 49],
  [31, 53],
  [31, 55],
  [39, 41],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 53],
  [39, 55],
  [39, 57],
  [41, 43],
  [41, 45]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [41, 47],
  [41, 49],
  [41, 53],
  [41, 55],
  [41, 57],
  [41, 59],
  [43, 45],
  [43, 47],
  [43, 49],
  [43, 51],
  [43, 57],
  [43, 59],
  [45, 47],
  [45, 49],
  [45, 51],
  [45, 53],
  [45, 55],
  [45, 57],
  [45, 59],
  [47, 49]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [47, 51],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [49, 51],
  [49, 53],
  [49, 55],
  [49, 57],
  [49, 59],
  [51, 53],
  [51, 55],
  [53, 55],
  [53, 57],
  [53, 59],
  [55, 57],
  [55, 59],
  [57, 59],
  [61, 63],
  [61, 73]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [61, 77],
  [61, 81],
  [61, 83],
  [61, 87],
  [61, 89],
  [63, 71],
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
  [71, 83],
  [71, 87],
  [73, 75],
  [73, 77]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [73, 79],
  [73, 81],
  [73, 87],
  [73, 89],
  [77, 81],
  [77, 87],
  [77, 89],
  [81, 83],
  [81, 87],
  [81, 89],
  [83, 89],
  [87, 89],
  [91, 95],
  [91, 101],
  [91, 105],
  [91, 107],
  [91, 109],
  [91, 113],
  [91, 115],
  [93, 95]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [93, 101],
  [93, 105],
  [93, 107],
  [93, 109],
  [93, 113],
  [93, 115],
  [95, 101],
  [95, 103],
  [95, 105],
  [95, 107],
  [95, 109],
  [95, 111],
  [95, 119],
  [101, 103],
  [101, 107],
  [101, 111],
  [101, 113],
  [101, 115],
  [101, 119],
  [103, 105]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [103, 107],
  [103, 109],
  [103, 113],
  [103, 115],
  [105, 107],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 119],
  [107, 109],
  [107, 111],
  [107, 113],
  [107, 115],
  [107, 119],
  [109, 111],
  [109, 113],
  [109, 115],
  [109, 119],
  [111, 113]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [111, 115],
  [113, 119],
  [115, 119],
  [121, 125],
  [121, 135],
  [121, 137],
  [121, 139],
  [121, 143],
  [121, 145],
  [121, 147],
  [123, 125],
  [123, 127],
  [123, 135],
  [123, 137],
  [123, 139],
  [123, 141],
  [123, 143],
  [123, 145],
  [125, 127],
  [125, 141]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [125, 147],
  [127, 135],
  [127, 137],
  [127, 139],
  [127, 141],
  [127, 143],
  [127, 145],
  [135, 139],
  [135, 141],
  [135, 147],
  [137, 139],
  [137, 141],
  [137, 147],
  [139, 141],
  [139, 147],
  [141, 143],
  [141, 145],
  [143, 147],
  [145, 147],
  [273, 275]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [273, 279],
  [273, 291],
  [273, 293],
  [273, 295],
  [273, 299],
  [275, 277],
  [275, 279],
  [275, 291],
  [275, 293],
  [275, 297],
  [275, 299],
  [277, 279],
  [277, 291],
  [277, 293],
  [277, 295],
  [277, 299],
  [279, 291],
  [279, 293],
  [279, 295],
  [279, 297]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [279, 299],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299],
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [297, 299],
  [301, 323],
  [301, 325],
  [305, 307],
  [305, 315],
  [305, 317],
  [305, 319],
  [305, 323],
  [305, 325],
  [305, 327],
  [307, 309]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [307, 315],
  [307, 317],
  [307, 319],
  [307, 323],
  [307, 325],
  [307, 329],
  [309, 315],
  [309, 317],
  [309, 319],
  [309, 323],
  [309, 325],
  [309, 327],
  [315, 317],
  [315, 319],
  [315, 323],
  [315, 325],
  [315, 327],
  [315, 329],
  [317, 323],
  [317, 325]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [317, 327],
  [317, 329],
  [319, 323],
  [319, 325],
  [319, 327],
  [319, 329],
  [323, 325],
  [323, 327],
  [323, 329],
  [325, 327],
  [325, 329],
  [327, 329],
  [331, 343],
  [331, 347],
  [335, 343],
  [335, 347],
  [337, 343],
  [337, 347],
  [339, 343],
  [339, 347]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [341, 343],
  [341, 347],
  [343, 345],
  [343, 351],
  [343, 357],
  [343, 359],
  [345, 347],
  [347, 351],
  [347, 357],
  [347, 359],
  [361, 367],
  [361, 373],
  [361, 377],
  [361, 379],
  [367, 369],
  [367, 373],
  [367, 377],
  [367, 389],
  [369, 373],
  [369, 377]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [369, 379],
  [371, 373],
  [371, 377],
  [373, 375],
  [373, 379],
  [373, 381],
  [373, 387],
  [373, 389],
  [377, 379],
  [377, 381],
  [377, 387],
  [377, 389],
  [379, 383],
  [379, 389],
  [391, 395],
  [391, 405],
  [391, 407],
  [391, 409],
  [391, 413],
  [391, 415]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [391, 419],
  [393, 395],
  [393, 405],
  [393, 407],
  [393, 409],
  [393, 413],
  [393, 415],
  [393, 419],
  [395, 397],
  [395, 405],
  [395, 407],
  [395, 409],
  [395, 411],
  [395, 419],
  [397, 405],
  [397, 407],
  [397, 409],
  [397, 413],
  [397, 415],
  [405, 409]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [405, 411],
  [405, 413],
  [405, 415],
  [405, 419],
  [407, 411],
  [407, 413],
  [407, 415],
  [407, 419],
  [409, 411],
  [409, 413],
  [409, 415],
  [409, 419],
  [411, 413],
  [411, 415],
  [411, 419],
  [413, 419],
  [415, 419],
  [423, 425],
  [423, 427],
  [423, 435]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [423, 437],
  [423, 439],
  [423, 441],
  [423, 443],
  [423, 445],
  [423, 447],
  [425, 427],
  [425, 441],
  [425, 447],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 441],
  [427, 443],
  [427, 445],
  [427, 447],
  [435, 439],
  [435, 441],
  [435, 447],
  [437, 439]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [437, 441],
  [437, 447],
  [439, 441],
  [439, 447],
  [441, 443],
  [441, 445],
  [441, 447],
  [443, 447],
  [445, 447],
  [274, 278, 290, 292, 294, 298],
  [304, 306, 308, 322, 324, 328, 434, 436, 438, 440, 446],
  [42, 52, 54, 90, 92, 100, 104, 106, 108, 110, 118],
  [30, 38, 40, 44, 46, 48, 50, 56, 58, 322, 324],
  [272, 276, 290, 292, 294, 296, 298, 394, 404, 406, 408],
  [272, 276, 290, 296, 298, 394, 404, 406, 408, 412, 414],
  [272, 276, 290, 292, 296, 298, 394, 404, 406, 408, 414],
  [330, 334, 336, 338, 340, 344, 350, 356, 358],
  [90, 94, 100, 104, 108, 110, 112, 114, 118, 306, 316],
  [38, 42, 52, 54, 56, 120, 122, 134, 136, 138, 140],
  [120, 126, 134, 136, 138, 140, 146, 304, 308, 322, 324]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [2, 4, 8, 22, 24, 120, 126, 134, 136, 138, 146],
  [42, 46, 48, 52, 54, 90, 92, 100, 104, 110, 118],
  [90, 94, 100, 104, 110, 114, 118, 306, 316, 318, 322],
  [422, 426, 438, 440, 446],
  [94, 102, 112, 114, 118, 422, 426, 434, 436, 438, 440],
  [4, 8, 22, 24, 120, 122, 126, 134, 136, 138, 146],
  [2, 6, 16, 18, 26, 390, 394, 404, 412, 414, 418],
  [60, 62, 72, 80, 86, 88, 272, 276, 278, 290, 296, 298],
  [60, 62, 70, 74, 76, 78, 80, 86, 88],
  [2, 6, 16, 18, 90, 94, 100, 104, 112, 114, 118],
  [2, 6, 14, 16, 18, 90, 94, 100, 112, 114, 118],
  [2, 22, 24, 30, 38, 40, 44, 46, 48, 56, 58],
  [4, 8, 22, 24, 28, 422, 426, 434, 436, 438, 446],
  [38, 40, 44, 46, 48, 54, 56, 58, 272, 290, 292],
  [40, 44, 46, 48, 52, 54, 56, 272, 278, 290, 298],
  [42, 46, 52, 54, 56, 390, 392, 404, 408, 410, 418],
  [100, 104, 106, 108, 272, 274, 276, 290, 292, 294, 298],
  [42, 46, 48, 52, 54, 56, 390, 392, 404, 410, 418],
  [30, 38, 40, 50, 52, 54, 56, 58, 314, 316, 318],
  [422, 426, 440, 446]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [2, 14, 16, 30, 38, 40, 48, 52, 54, 56, 58],
  [38, 40, 44, 46, 48, 54, 56, 272, 290, 292, 298],
  [120, 122, 126, 138, 140, 146],
  [2, 6, 14, 16, 18, 26, 390, 394, 412, 414, 418],
  [2, 6, 14, 16, 22, 26, 390, 394, 408, 414, 418],
  [306, 314, 316, 318, 322, 326, 390, 394, 410, 414, 418],
  [60, 62, 70, 80, 88, 390, 392, 396, 410, 418],
  [42, 44, 46, 48, 52, 54, 56, 390, 392, 410, 418],
  [94, 100, 104, 106, 108, 114, 272, 276, 290, 292, 298],
  [120, 122, 126, 134, 140, 146],
  [360, 366, 368, 370, 374, 376, 378, 380, 386, 388],
  [304, 306, 322, 324, 326, 390, 404, 406, 408, 410, 418],
  [360, 366, 368, 370, 378, 380, 386, 388],
  [272, 274, 276, 290, 292, 294, 296, 404, 406, 408, 418],
  [90, 94, 100, 104, 110, 112, 114, 118, 306, 316, 318],
  [90, 94, 100, 108, 110, 112, 114, 118, 306, 314, 316],
  [42, 44, 46, 52, 54, 90, 92, 100, 108, 110, 118],
  [134, 136, 138, 272, 274, 276, 278, 290, 292, 294, 296],
  [2, 4, 6, 8, 22, 24, 26, 28, 434, 436, 438],
  [2, 4, 6, 22, 24, 26, 390, 404, 406, 408, 418]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [40, 44, 46, 48, 52, 54, 90, 92, 102, 110, 118, 272, 278, 290, 296, 298],
  [2, 6, 8, 26, 62, 72, 80, 86, 120, 124, 134, 136, 138, 142, 144],
  [60, 62, 72, 86, 88, 272, 276, 278, 296, 298, 300, 306, 308, 326, 328],
  [272, 274, 278, 298, 300, 304, 308, 328, 360, 368, 372, 388],
  [30, 38, 40, 44, 48, 50, 54, 56, 58, 316, 322],
  [94, 100, 104, 106, 108, 112, 114, 118, 272, 276, 290],
  [94, 100, 104, 106, 108, 112, 114, 272, 276, 290, 298],
  [60, 70, 74, 78, 80, 84, 86, 88, 304, 316, 322, 372, 376, 382],
  [274, 278, 292, 294, 298],
  [30, 38, 40, 44, 48, 50, 52, 56, 58, 316, 324, 342, 346],
  [306, 316, 326, 390, 394, 404, 408, 410, 412, 414, 418],
  [62, 72, 76, 82, 86, 88, 306, 308, 316, 322, 326, 328, 424, 434, 438, 440, 444],
  [306, 314, 316, 326, 390, 394, 408, 410, 412, 414, 418],
  [306, 316, 318, 326, 390, 394, 404, 410, 412, 414, 418],
  [38, 42, 52, 54, 120, 122, 134, 136, 138, 140, 146],
  [304, 308, 316, 322, 324, 328, 426, 434, 438, 440, 446],
  [38, 42, 46, 52, 54, 58, 422, 434, 438, 440, 446],
  [60, 62, 72, 80, 124, 134, 136, 138, 142, 144, 146, 272, 276, 278, 290],
  [62, 72, 76, 86, 88, 306, 308, 316, 326, 328, 424, 434, 438, 440, 442, 444],
  [2, 6, 8, 16, 28, 62, 72, 76, 80, 88, 424, 434, 438, 442, 444, 446]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [60, 70, 74, 80, 82, 84, 86, 88, 304, 316, 318, 372, 376, 378],
  [60, 62, 72, 80, 86, 124, 134, 136, 138, 142, 144, 272, 276, 278, 290, 296],
  [293, 394, 404, 406, 408, 412, 414],
  [296, 290, 272, 276, 404, 406, 408, 418, 394, 412, 414],
  [297],
  [423, 316, 322, 324, 328, 304, 308],
  [57, 90, 52, 54, 48, 92, 100, 104, 110, 118],
  [47, 56, 50, 52, 54, 314, 316, 318],
  [87, 418, 410, 396, 390, 392],
  [29, 418, 414, 390, 394, 404, 412],
  [437],
  [57, 446, 422, 440],
  [73],
  [279, 408, 418, 404, 406, 394, 412, 414],
  [273],
  [275, 406, 408, 404, 418, 394, 412, 414],
  [277],
  [9, 26, 412, 6, 2, 414, 390, 394, 418],
  [435],
  [19, 438]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [438, 390, 2, 26, 6, 414, 412, 404, 394, 418],
  [439],
  [391],
  [443],
  [415, 418, 2, 24, 22, 26, 4, 6],
  [409, 16, 6, 2, 26, 14],
  [418, 26, 2, 24, 22, 6, 4, 16, 14],
  [135],
  [278, 124, 60, 62, 138, 142, 144, 146, 80, 136],
  [419, 298, 292, 290],
  [83, 410, 418, 392, 396],
  [41, 56, 410, 54, 46, 48, 404, 392, 418],
  [57, 38, 54, 120, 122, 138, 140, 146],
  [39, 410, 408, 418, 392, 404],
  [53, 58, 46, 38, 54, 40, 56, 290, 292],
  [58, 46, 54, 40, 56, 290, 292, 418, 408, 392, 404, 410],
  [46, 40, 408, 54, 392, 404, 410, 56, 418, 290, 292],
  [47, 54, 120, 38, 56, 122, 136, 138, 140],
  [54, 56, 410, 404, 392, 418, 408, 290, 292, 120, 122, 136, 138, 140],
  [322, 314, 316, 318, 394, 410, 414, 418, 56, 46, 48, 40, 50, 30, 58, 38, 44]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [323, 316, 394, 404, 408, 410, 412, 414, 418],
  [316, 56, 394, 404, 410, 412, 414, 418, 408, 46, 48, 40, 50, 30, 58, 38, 44],
  [56, 404, 394, 410, 412, 414, 418, 408, 392, 290, 292, 120, 122, 136, 138, 140],
  [404, 394, 122, 138, 140, 146, 120, 414, 418, 408, 290, 292, 274, 294],
  [45, 54, 120, 38, 56, 122, 136, 138, 140],
  [49, 54, 120, 38, 56, 122, 136, 138, 140],
  [54, 38, 120, 122, 138, 140, 290, 292, 298, 146],
  [317, 56, 46, 44, 48, 50, 40, 58, 38, 30],
  [325, 394, 418, 408, 410, 412, 414],
  [38, 56, 408, 410, 412, 414, 394, 120, 122, 138, 140, 290, 292, 298, 146],
  [56, 410, 392, 408, 412, 414, 394, 120, 122, 138, 140, 290, 292, 298, 146],
  [57, 122, 120, 138, 140, 146],
  [393, 122, 138, 140, 146, 120, 294, 290, 292, 274],
  [411, 122, 138, 140, 146, 120, 294, 290, 292, 274],
  [408, 394, 138, 140, 146, 120, 414, 122, 290, 292, 274, 294, 298],
  [54, 392, 410, 120, 122, 138, 140, 290, 292, 298, 146],
  [323, 394, 404, 418, 410, 412, 414],
  [394, 414, 404, 138, 140, 146, 120, 122, 290, 292, 274, 294, 298],
  [395, 294, 290, 274, 292],
  [404, 290, 274, 292, 294, 138, 140, 146, 120, 122, 298]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [122, 140, 138, 120, 146, 60, 62, 80],
  [55, 44, 56, 322, 38, 48, 324, 46],
  [44, 48, 410, 46, 56, 392, 38, 290, 292, 298, 322, 324],
  [315, 322, 120, 140, 146, 126, 136, 138, 324],
  [305, 414, 418, 394, 410],
  [322, 410, 394, 414, 418, 138, 120, 140, 146, 126, 136, 324],
  [405, 136, 126, 138, 120, 140, 146],
  [413, 294, 290, 274, 292],
  [415, 294, 290, 274, 292],
  [408, 418, 138, 120, 140, 146, 126, 136, 290, 274, 292, 294],
  [140, 60, 120, 146, 138, 62, 80],
  [411, 294, 290, 274, 292],
  [45, 314, 316, 318],
  [47, 318, 314, 316],
  [56, 318, 316, 38, 314, 410, 392, 290, 292, 298, 322, 324],
  [3, 126, 138, 122, 136, 120, 146],
  [7, 126, 138, 122, 136, 120, 146],
  [5, 418, 412, 394, 414],
  [9, 412, 418, 414, 394],
  [26, 418, 410, 136, 2, 62, 6, 80, 124, 120, 138, 142, 144, 412, 414, 394]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [60, 62, 120, 146, 138, 80],
  [137],
  [139],
  [446, 422, 28, 8, 4, 24, 22, 38, 46, 42, 52, 58, 54],
  [101, 440, 422, 426],
  [90, 92, 46, 44, 100, 54, 110, 118, 57],
  [47, 14, 2, 16],
  [292, 40, 44, 46, 38, 48, 54, 58, 56],
  [40, 58, 56, 54, 52, 48, 46, 38, 44],
  [293, 100, 108, 104, 112, 114, 94, 106],
  [298, 100, 108, 104, 112, 114, 94, 106],
  [299],
  [447, 101],
  [59, 46, 56, 54, 52, 290, 278],
  [15],
  [17],
  [419, 290],
  [419],
  [291],
  [121, 62, 278, 60, 80]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [367, 308, 278, 274, 328, 300, 304],
  [361, 304, 86, 82, 60, 80, 316, 74, 88, 84, 318, 70],
  [39, 278],
  [307, 45],
  [376, 316, 80, 70, 88, 74, 78, 84, 60, 86, 322, 304, 372, 82, 318],
  [377],
  [77, 278],
  [415, 87],
  [103, 46, 44, 57],
  [111],
  [93, 292],
  [52, 48, 46, 54, 292, 100, 118, 104, 90],
  [53, 292],
  [307, 316, 40, 38, 54, 30, 58, 50, 56, 52],
  [447, 114, 112, 94, 118, 102],
  [317, 440, 446],
  [440, 446, 104, 100, 94, 114, 118, 90, 112, 40, 38, 54, 30, 58, 50, 56, 52],
  [3, 446, 46, 422, 38, 42, 52, 58, 54],
  [118, 90, 38, 54, 100, 46, 56, 104, 40, 106, 292],
  [7, 422, 446, 426]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [24, 22, 422, 426, 4, 446, 2],
  [63, 322, 316, 304, 318],
  [57, 278, 92, 118, 90],
  [343],
  [347],
  [45, 48, 92, 100, 104, 46, 118, 90],
  [47, 446, 100, 94, 112, 114, 118, 90, 104, 38, 56],
  [41, 92, 90, 100, 104, 118],
  [49, 54, 92, 52, 108, 46, 100, 90, 118],
  [316, 40, 56, 38, 44, 58, 52, 50, 30, 48, 54],
  [54, 52, 38, 56, 108, 92, 104, 100, 118, 90, 106],
  [441, 24, 28, 4, 8, 22],
  [86, 62, 278, 308, 440, 424, 316, 306, 328, 326, 444],
  [379, 304, 274, 278, 308, 328, 300],
  [388, 368, 360, 274, 304, 278, 328, 300, 308],
  [395, 62, 80, 88, 70, 60],
  [397],
  [413, 80, 62, 88, 70, 60],
  [410, 412, 394, 323, 87],
  [60, 88, 323, 62, 394, 278, 308, 328]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [411],
  [53, 317],
  [119],
  [91],
  [57, 92, 100],
  [52, 278, 46, 108, 54, 100, 40, 44, 102, 92],
  [278, 44, 100, 114, 104, 94, 108, 112, 54, 46],
  [292, 46, 92, 108, 54, 100, 104],
  [46, 54, 104, 114, 94, 108, 112, 100],
  [47, 94, 104, 112, 114, 100, 446],
  [94, 114, 100, 112, 104, 108],
  [89, 142, 278, 144, 124],
  [23, 142, 86, 62, 124, 80, 120, 144],
  [2, 142, 86, 62, 124, 80, 120, 144, 48, 44, 46, 40, 56, 30, 38, 58],
  [427, 88, 308, 86, 76, 316, 306, 328, 326, 62],
  [147, 120, 86, 316, 306, 328, 326, 62, 446, 308, 48, 44, 46, 40, 56, 30, 38, 58, 278, 300],
  [440, 88, 308, 86, 76, 316, 306, 328, 326, 62, 446],
  [3, 88, 76, 446, 62, 424, 426, 444, 80, 422],
  [88, 22, 62, 86, 446, 48, 44, 46, 40, 56, 30, 278, 38, 58, 308, 316, 306, 328, 326, 300],
  [88, 86, 62, 278, 446, 48, 44, 46, 40, 56, 30, 38, 58, 308, 316, 306, 328, 326, 300]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [86, 278, 306, 328, 326, 62, 446, 308, 48, 44, 46, 40, 56, 30, 38, 58, 316, 300],
  [87, 316, 326, 322, 306, 314, 318],
  [279, 106, 100, 108, 104],
  [31, 106, 104, 100, 108, 92],
  [59, 278],
  [52, 46, 86, 88, 62, 108, 106, 92, 104, 100],
  [46, 86, 62, 88, 108, 106, 92, 104, 100],
  [47, 106, 108, 92, 104, 100],
  [62, 88, 323, 108, 106, 92, 104, 100],
  [88, 274, 316, 323, 108, 106, 92, 104, 100],
  [54, 106, 108, 92, 104, 100],
  [95],
  [92, 106, 316, 108, 86, 104, 100],
  [93],
  [325, 108, 100, 104],
  [107],
  [108, 104, 100],
  [325, 104, 100],
  [306, 316, 100, 104],
  [55, 322, 324]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [48, 38, 40, 322, 44, 54, 56, 316, 102, 46, 278],
  [38, 316, 100, 104],
  [316, 104, 100],
  [104, 100],
  [441, 100],
  [39, 100],
  [44, 52, 54, 100, 46],
  [323, 100],
  [306, 100],
  [100],
  [53, 322],
  [440, 58, 38, 307, 316],
  [40, 30, 38, 58, 307, 56, 316],
  [393],
  [48, 44, 52, 54, 56, 46, 38, 58],
  [307, 52, 56, 54, 38],
  [405, 326, 306, 316, 314],
  [314, 322, 54, 52, 38, 42, 58, 56, 316, 46, 50, 30, 40],
  [404, 318, 306, 316, 326, 56, 54, 52, 46, 42],
  [322, 42, 56, 54, 52, 46, 316, 38, 58, 50, 30, 40]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [49, 46, 38, 52, 54, 56, 316, 58, 50],
  [46, 58, 56, 54, 52, 38, 316, 50],
  [58, 52, 316, 38, 54, 50, 56],
  [52, 38, 56, 316, 54, 50],
  [38, 54, 56, 316, 50],
  [54, 56, 316, 50],
  [56, 50, 316],
  [315, 412, 394, 414, 42, 54, 46, 52, 38, 58],
  [422, 412, 394, 414, 42, 54, 46, 52, 38, 58],
  [325, 394, 414],
  [319, 426, 440],
  [322, 426, 440, 316, 414, 394, 314, 306],
  [57, 316],
  [316],
  [413, 56, 42],
  [49, 412, 414, 394],
  [56, 42, 414, 46, 394],
  [42, 46, 414, 394],
  [46, 414, 394],
  [3]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [415],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))) else (if i < 620 then (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD [])) else (if i < 660 then (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD []) else (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 1, 2),
  (1, 0, 1, 3),
  (1, 0, 1, 4),
  (1, 0, 1, 7),
  (1, 0, 1, 8),
  (1, 0, 1, 9),
  (1, 0, 1, 11),
  (1, 0, 1, 12),
  (1, 0, 1, 14),
  (1, 0, 2, 3),
  (1, 0, 2, 7),
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 2, 13),
  (1, 0, 3, 4),
  (1, 0, 3, 7),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 11),
  (1, 0, 3, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 3, 14),
  (1, 0, 4, 7),
  (1, 0, 4, 8),
  (1, 0, 4, 9),
  (1, 0, 4, 11),
  (1, 0, 4, 12),
  (1, 0, 4, 13),
  (1, 0, 7, 11),
  (1, 0, 7, 12),
  (1, 0, 7, 13),
  (1, 0, 7, 14),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 0, 11, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 11, 14),
  (1, 0, 12, 13),
  (1, 0, 12, 14),
  (1, 0, 13, 14),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 13),
  (1, 1, 5, 6),
  (1, 1, 5, 7)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 5, 14),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 13),
  (1, 1, 6, 14),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 8, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 12, 13),
  (1, 1, 12, 14),
  (1, 1, 13, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 6)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 11),
  (1, 2, 0, 13),
  (1, 2, 0, 14),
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
  (1, 2, 5, 6),
  (1, 2, 5, 11),
  (1, 2, 5, 13),
  (1, 2, 6, 7),
  (1, 2, 6, 8)
]

def keysAtPart6 : Array (Key) := #[
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 13),
  (1, 2, 6, 14),
  (1, 2, 8, 10),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 10, 11),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 11, 14),
  (1, 2, 13, 14),
  (1, 3, 0, 2),
  (1, 3, 0, 5),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 1, 2)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 14),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 12),
  (1, 3, 5, 14),
  (1, 3, 6, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 14),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 14),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 14),
  (1, 3, 10, 11)
]

def keysAtPart9 : Array (Key) := #[
  (1, 3, 10, 12),
  (1, 3, 11, 14),
  (1, 3, 12, 14),
  (1, 4, 0, 2),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 11),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 2, 3),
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
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 13),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 11, 13),
  (1, 4, 12, 13),
  (1, 9, 1, 2)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 1, 4),
  (1, 9, 1, 10),
  (1, 9, 1, 11),
  (1, 9, 1, 12),
  (1, 9, 1, 14),
  (1, 9, 2, 3),
  (1, 9, 2, 4),
  (1, 9, 2, 10),
  (1, 9, 2, 11),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 3, 4),
  (1, 9, 3, 10),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 14),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 4, 14),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 13, 14),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 2, 3),
  (1, 10, 2, 7),
  (1, 10, 2, 8),
  (1, 10, 2, 9),
  (1, 10, 2, 11),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 3, 4)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 14),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 11),
  (1, 10, 8, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 13, 14),
  (1, 11, 0, 6),
  (1, 11, 0, 8),
  (1, 11, 2, 6),
  (1, 11, 2, 8),
  (1, 11, 3, 6),
  (1, 11, 3, 8),
  (1, 11, 4, 6),
  (1, 11, 4, 8)
]

def keysAtPart15 : Array (Key) := #[
  (1, 11, 5, 6),
  (1, 11, 5, 8),
  (1, 11, 6, 7),
  (1, 11, 6, 10),
  (1, 11, 6, 13),
  (1, 11, 6, 14),
  (1, 11, 7, 8),
  (1, 11, 8, 10),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 12, 0, 3),
  (1, 12, 0, 6),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 14),
  (1, 12, 4, 6),
  (1, 12, 4, 8)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 4, 9),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 8, 9),
  (1, 12, 8, 10),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 9, 11),
  (1, 12, 9, 14),
  (1, 13, 0, 2),
  (1, 13, 0, 7),
  (1, 13, 0, 8),
  (1, 13, 0, 9),
  (1, 13, 0, 11),
  (1, 13, 0, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 0, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 1, 14),
  (1, 13, 2, 3),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 14),
  (1, 13, 3, 7),
  (1, 13, 3, 8),
  (1, 13, 3, 9),
  (1, 13, 3, 11),
  (1, 13, 3, 12),
  (1, 13, 7, 9)
]

def keysAtPart18 : Array (Key) := #[
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 7, 14),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 8, 12),
  (1, 13, 8, 14),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 9, 14),
  (1, 13, 10, 11),
  (1, 13, 10, 12),
  (1, 13, 10, 14),
  (1, 13, 11, 14),
  (1, 13, 12, 14),
  (1, 14, 1, 2),
  (1, 14, 1, 3),
  (1, 14, 1, 7)
]

def keysAtPart19 : Array (Key) := #[
  (1, 14, 1, 8),
  (1, 14, 1, 9),
  (1, 14, 1, 10),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 1, 13),
  (1, 14, 2, 3),
  (1, 14, 2, 10),
  (1, 14, 2, 13),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 3, 13),
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 13),
  (1, 14, 8, 9)
]

def keysAtPart20 : Array (Key) := #[
  (1, 14, 8, 10),
  (1, 14, 8, 13),
  (1, 14, 9, 10),
  (1, 14, 9, 13),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 11, 13),
  (1, 14, 12, 13),
  (2, 9130, 0, 0),
  (2, 10145, 0, 0),
  (2, 26547, 0, 0),
  (2, 26557, 0, 0),
  (2, 948, 0, 0),
  (2, 7092, 0, 0),
  (2, 5044, 0, 0),
  (2, 29887, 0, 0),
  (2, 32437, 0, 0),
  (2, 18339, 0, 0),
  (2, 26537, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 25513, 0, 0),
  (2, 25779, 0, 0),
  (2, 29877, 0, 0),
  (2, 9771, 0, 0),
  (2, 1963, 0, 0),
  (2, 25515, 0, 0),
  (2, 22709, 0, 0),
  (2, 7076, 0, 0),
  (2, 26555, 0, 0),
  (2, 30901, 0, 0),
  (2, 30773, 0, 0),
  (2, 25533, 0, 0),
  (2, 9131, 0, 0),
  (2, 29628, 0, 0),
  (2, 15276, 0, 0),
  (2, 18099, 0, 0),
  (2, 9136, 0, 0),
  (2, 17587, 0, 0),
  (2, 31805, 0, 0),
  (2, 9259, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 31293, 0, 0),
  (2, 13244, 0, 0),
  (2, 26155, 0, 0),
  (2, 22581, 0, 0),
  (2, 21045, 0, 0),
  (2, 21557, 0, 0),
  (2, 17467, 0, 0),
  (2, 17459, 0, 0),
  (2, 13236, 0, 0),
  (2, 25771, 0, 0),
  (2, 26559, 0, 0),
  (2, 18353, 0, 0),
  (2, 26175, 0, 0),
  (2, 17328, 0, 0),
  (2, 31925, 0, 0),
  (2, 32309, 0, 0),
  (2, 26163, 0, 0),
  (2, 17312, 0, 0),
  (2, 929, 0, 0),
  (2, 17329, 0, 0)
]

def keysAtPart23 : Array (Key) := #[
  (2, 7084, 0, 0),
  (2, 23461, 0, 0),
  (2, 8100, 0, 0),
  (2, 16296, 0, 0),
  (2, 30397, 0, 0),
  (2, 31668, 0, 0),
  (2, 15284, 0, 0),
  (2, 30393, 0, 0),
  (2, 10154, 0, 0),
  (2, 28349, 0, 0),
  (2, 24245, 0, 0),
  (2, 5797, 0, 0),
  (2, 24117, 0, 0),
  (2, 23733, 0, 0),
  (2, 26531, 0, 0),
  (2, 9897, 0, 0),
  (2, 9891, 0, 0),
  (2, 31652, 0, 0),
  (2, 7845, 0, 0),
  (2, 15013, 0, 0)
]

def keysAtPart24 : Array (Key) := #[
  (2, 31929, 0, 0),
  (2, 23460, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))))) else (if i < 360 then (if i < 300 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))) else (if i < 420 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))) else (if i < 460 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(222, 273), (233, 277), (241, 291), (245, 297), (246, 299), (414, 0)],
  [(414, 298), (482, 293), (230, 275), (248, 295), (453, 0)],
  [(229, 275), (239, 279), (243, 291), (245, 293), (247, 295), (249, 299), (409, 0)],
  [(378, 427), (379, 435), (381, 439), (382, 441), (385, 447), (475, 0)],
  [(70, 43), (83, 47), (421, 0)],
  [(46, 31), (53, 39), (60, 41), (84, 59), (438, 0)],
  [(103, 61), (113, 63), (117, 71), (128, 81), (131, 89), (446, 0)],
  [(8, 3), (20, 7), (34, 17), (38, 19), (43, 27), (426, 0)],
  [(380, 423), (390, 427), (399, 439), (400, 441), (401, 447), (423, 0)],
  [(57, 39), (70, 43), (83, 47), (93, 53), (95, 55), (97, 59), (439, 426), (389, 435), (391, 439), (476, 0)],
  [(99, 61), (106, 63), (115, 71), (118, 75), (119, 77), (120, 79), (121, 81), (122, 87), (123, 89), (428, 0)],
  [(484, 297), (220, 273), (231, 277), (236, 291), (483, 0)],
  [(219, 275), (220, 279), (221, 291), (222, 293), (223, 295), (224, 299), (409, 0)],
  [(484, 297), (494, 273), (225, 277), (227, 291), (483, 0)],
  [(225, 275), (231, 279), (232, 291), (233, 293), (234, 295), (235, 299), (409, 0)],
  [(21, 15), (22, 17), (23, 19), (443, 0)],
  [(379, 423), (389, 427), (396, 439), (397, 441), (398, 447), (423, 0)],
  [(490, 437), (498, 435), (5, 3), (12, 5), (17, 7), (23, 9), (35, 23), (36, 25), (37, 27), (38, 29), (458, 0)],
  [(490, 437), (498, 435), (499, 19), (489, 29), (497, 9), (426, 16), (11, 5), (31, 23), (32, 25), (458, 0)],
  [(381, 423), (391, 427), (402, 441), (403, 447), (439, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(484, 297), (494, 273), (496, 277), (334, 395), (335, 405), (336, 407), (337, 409), (338, 413), (339, 415), (340, 419), (482, 293), (483, 290), (493, 279), (495, 275), (242, 295), (244, 299), (468, 0)],
  [(501, 439), (383, 423), (393, 427), (404, 441), (407, 447), (423, 0)],
  [(502, 391), (362, 405), (366, 407), (370, 409), (459, 0)],
  [(501, 439), (502, 391), (351, 395), (359, 405), (369, 413), (370, 415), (371, 419), (500, 0)],
  [(502, 391), (504, 415), (505, 409), (444, 394), (349, 405), (350, 407), (459, 0)],
  [(184, 121), (192, 123), (201, 127), (207, 139), (208, 141), (209, 147), (442, 0)],
  [(492, 73), (494, 273), (496, 277), (507, 135), (477, 290), (227, 275), (241, 293), (242, 295), (244, 299), (468, 0)],
  [(484, 297), (494, 273), (496, 277), (353, 395), (363, 405), (367, 407), (371, 409), (376, 415), (415, 0)],
  [(502, 391), (102, 61), (111, 63), (116, 71), (127, 81), (130, 89), (446, 0)],
  [(502, 391), (58, 43), (62, 53), (437, 0)],
  [(507, 135), (70, 43), (93, 53), (442, 126), (474, 136), (202, 0)],
  [(502, 391), (51, 43), (53, 47), (55, 53), (56, 55), (57, 57), (435, 0)],
  [(494, 273), (75, 45), (86, 49), (433, 0)],
  [(494, 273), (502, 391), (513, 39), (514, 53), (435, 42), (66, 45), (68, 49), (433, 0)],
  [(502, 391), (515, 58), (71, 43), (94, 53), (435, 0)],
  [(507, 135), (67, 43), (81, 53), (418, 0)],
  [(513, 39), (517, 47), (516, 40), (61, 49), (511, 0)],
  [(502, 391), (412, 324), (264, 307), (289, 327), (445, 0)],
  [(502, 391), (263, 307), (287, 327), (470, 0)],
  [(502, 391), (520, 323), (412, 324), (264, 307), (289, 327), (470, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(513, 39), (518, 54), (49, 31), (63, 41), (76, 45), (82, 47), (87, 49), (91, 51), (96, 59), (521, 316), (278, 323), (279, 325), (412, 0)],
  [(484, 297), (494, 273), (496, 277), (442, 126), (453, 406), (202, 137), (343, 393), (364, 411), (365, 413), (513, 39), (522, 56), (95, 55), (512, 0)],
  [(507, 135), (66, 43), (75, 53), (418, 0)],
  [(507, 135), (68, 43), (86, 53), (418, 0)],
  [(494, 273), (507, 135), (442, 126), (512, 57), (202, 137), (517, 47), (524, 45), (525, 49), (441, 40), (58, 43), (62, 53), (418, 0)],
  [(278, 323), (279, 325), (412, 0)],
  [(502, 391), (264, 307), (275, 315), (279, 317), (289, 327), (472, 0)],
  [(502, 391), (509, 419), (526, 54), (528, 325), (49, 31), (63, 41), (76, 45), (82, 47), (87, 49), (91, 51), (96, 59), (412, 322), (527, 317), (263, 307), (274, 315), (287, 327), (472, 0)],
  [(502, 391), (509, 419), (529, 38), (51, 43), (52, 45), (53, 47), (54, 49), (55, 53), (56, 55), (447, 0)],
  [(57, 39), (95, 55), (512, 0)],
  [(484, 297), (494, 273), (496, 277), (342, 405), (343, 407), (344, 409), (347, 419), (453, 0)],
  [(484, 297), (494, 273), (496, 277), (360, 405), (364, 407), (368, 409), (374, 419), (453, 0)],
  [(531, 57), (532, 393), (533, 411), (509, 419), (530, 412), (523, 404), (361, 0)],
  [(502, 391), (509, 419), (526, 38), (531, 57), (51, 43), (52, 45), (53, 47), (54, 49), (55, 53), (447, 0)],
  [(502, 391), (263, 307), (278, 317), (282, 319), (287, 327), (473, 0)],
  [(531, 57), (532, 393), (533, 411), (509, 419), (534, 408), (535, 54), (369, 413), (49, 31), (56, 39), (63, 41), (76, 45), (82, 47), (87, 49), (91, 51), (96, 59), (536, 323), (527, 317), (412, 324), (275, 315), (283, 319), (519, 0)],
  [(484, 297), (494, 273), (496, 277), (349, 405), (350, 407), (351, 409), (353, 419), (453, 0)],
  [(484, 297), (494, 273), (496, 277), (538, 395), (537, 414), (366, 407), (370, 409), (413, 0)],
  [(442, 126), (198, 125), (202, 137), (205, 143), (206, 145), (508, 278), (226, 275), (236, 291), (237, 293), (238, 295), (240, 299), (538, 395), (539, 404), (359, 409), (362, 415), (534, 0)],
  [(49, 31), (63, 41), (91, 51), (96, 59), (412, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(494, 273), (502, 391), (509, 419), (541, 55), (441, 40), (58, 43), (62, 53), (447, 0)],
  [(507, 135), (253, 305), (266, 309), (419, 0)],
  [(502, 391), (252, 307), (253, 315), (254, 317), (255, 319), (256, 323), (258, 327), (445, 0)],
  [(502, 391), (507, 135), (544, 305), (543, 315), (419, 308), (259, 307), (267, 317), (268, 319), (271, 327), (445, 0)],
  [(502, 391), (349, 395), (359, 409), (360, 411), (361, 413), (362, 415), (363, 419), (528, 325), (545, 322), (263, 307), (274, 315), (278, 317), (287, 327), (472, 0)],
  [(484, 297), (494, 273), (496, 277), (361, 405), (365, 407), (369, 409), (375, 419), (453, 0)],
  [(484, 297), (494, 273), (496, 277), (362, 405), (366, 407), (370, 409), (376, 419), (453, 0)],
  [(484, 297), (494, 273), (496, 277), (546, 405), (538, 395), (547, 413), (548, 415), (453, 406), (364, 411), (528, 325), (536, 323), (545, 0)],
  [(502, 391), (540, 122), (190, 125), (191, 127), (193, 137), (196, 143), (197, 145), (546, 405), (508, 278), (226, 275), (236, 291), (237, 293), (238, 295), (240, 299), (538, 395), (547, 413), (548, 415), (509, 419), (549, 408), (368, 411), (536, 323), (545, 324), (264, 307), (275, 315), (279, 317), (283, 319), (289, 327), (445, 0)],
  [(484, 297), (494, 273), (496, 277), (360, 405), (364, 407), (368, 409), (374, 419), (453, 0)],
  [(45, 31), (52, 39), (59, 41), (74, 51), (75, 53), (76, 55), (77, 57), (78, 59), (438, 0)],
  [(80, 51), (81, 53), (82, 55), (83, 57), (487, 0)],
  [(552, 45), (553, 47), (542, 48), (47, 31), (61, 41), (85, 51), (86, 53), (87, 55), (89, 59), (438, 0)],
  [(507, 135), (0, 5), (2, 9), (6, 23), (7, 25), (425, 0)],
  [(507, 135), (1, 3), (9, 5), (14, 9), (18, 23), (19, 25), (420, 0)],
  [(502, 391), (0, 3), (9, 7), (10, 15), (11, 17), (12, 19), (13, 27), (443, 0)],
  [(502, 391), (2, 3), (14, 7), (26, 27), (497, 0)],
  [(492, 73), (501, 439), (502, 391), (507, 135), (558, 9), (500, 404), (461, 86), (342, 393), (354, 397), (488, 0)],
  [(507, 135), (550, 140), (195, 123), (199, 125), (204, 127), (211, 137), (215, 143), (216, 145), (555, 3), (556, 7), (508, 278), (226, 275), (236, 291), (237, 293), (238, 295), (240, 299), (538, 395), (547, 413), (548, 415), (551, 411), (509, 419), (557, 5), (558, 9), (559, 26), (39, 23), (41, 25), (420, 0)],
  [(185, 121), (193, 123), (202, 127), (210, 139), (211, 141), (212, 147), (442, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(507, 135), (186, 121), (194, 123), (203, 127), (213, 141), (214, 147), (449, 0)],
  [(490, 437), (498, 435), (501, 439), (432, 426), (476, 440), (392, 0)],
  [(490, 437), (498, 435), (501, 439), (146, 95), (153, 103), (156, 113), (157, 115), (158, 119), (424, 0)],
  [(70, 43), (88, 49), (93, 53), (421, 104), (456, 108), (165, 0)],
  [(46, 31), (53, 39), (60, 41), (79, 49), (81, 53), (82, 55), (83, 57), (84, 59), (440, 0)],
  [(494, 273), (433, 290), (227, 275), (236, 279), (242, 295), (244, 299), (468, 0)],
  [(494, 273), (567, 292), (237, 279), (241, 291), (246, 299), (434, 0)],
  [(494, 273), (496, 277), (241, 291), (246, 299), (466, 0)],
  [(494, 273), (496, 277), (569, 293), (466, 290), (227, 275), (236, 279), (242, 295), (468, 0)],
  [(484, 297), (494, 273), (496, 277), (507, 135), (561, 137), (562, 139), (230, 275), (240, 279), (244, 291), (246, 293), (248, 295), (457, 0)],
  [(385, 423), (395, 427), (406, 441), (564, 0)],
  [(494, 273), (571, 299), (65, 41), (78, 45), (89, 49), (434, 0)],
  [(490, 437), (498, 435), (501, 439), (3, 3), (10, 5), (15, 7), (21, 9), (27, 23), (28, 25), (29, 27), (30, 29), (458, 0)],
  [(490, 437), (498, 435), (501, 439), (4, 3), (11, 5), (16, 7), (22, 9), (31, 23), (32, 25), (33, 27), (34, 29), (458, 0)],
  [(484, 297), (494, 273), (496, 277), (571, 299), (353, 395), (363, 405), (367, 407), (371, 409), (375, 413), (376, 415), (414, 0)],
  [(571, 299), (353, 395), (363, 405), (367, 407), (371, 409), (375, 413), (376, 415), (576, 290), (482, 293), (227, 275), (236, 279), (242, 295), (468, 0)],
  [(571, 299), (227, 275), (236, 279), (241, 293), (242, 295), (468, 0)],
  [(492, 73), (494, 273), (496, 277), (507, 135), (561, 137), (562, 139), (578, 291), (183, 125), (187, 143), (188, 145), (189, 147), (477, 0)],
  [(494, 273), (571, 299), (310, 361), (314, 369), (315, 373), (317, 389), (463, 0)],
  [(311, 373), (312, 377), (313, 379), (480, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(494, 273), (571, 299), (578, 291), (50, 41), (52, 45), (53, 47), (54, 49), (55, 53), (56, 55), (57, 57), (434, 0)],
  [(260, 315), (261, 317), (262, 319), (552, 0)],
  [(467, 382), (480, 378), (332, 0)],
  [(312, 361), (316, 367), (319, 369), (322, 371), (328, 379), (329, 381), (330, 387), (331, 389), (452, 0)],
  [(484, 297), (492, 73), (494, 273), (496, 277), (571, 299), (578, 291), (100, 61), (108, 63), (124, 81), (125, 87), (126, 89), (427, 0)],
  [(502, 391), (577, 419), (346, 393), (358, 397), (373, 411), (488, 0)],
  [(494, 273), (496, 277), (571, 299), (578, 291), (147, 95), (153, 101), (159, 105), (160, 107), (161, 109), (162, 113), (163, 115), (466, 0)],
  [(494, 273), (496, 277), (571, 299), (578, 291), (151, 95), (155, 101), (166, 105), (171, 107), (175, 109), (179, 113), (180, 115), (466, 0)],
  [(494, 273), (496, 277), (571, 299), (578, 291), (139, 95), (140, 101), (141, 105), (142, 107), (143, 109), (145, 115), (448, 0)],
  [(494, 273), (571, 299), (578, 291), (589, 111), (590, 93), (421, 42), (486, 57), (51, 39), (58, 41), (66, 45), (441, 0)],
  [(494, 273), (571, 299), (578, 291), (55, 39), (62, 41), (75, 45), (81, 47), (86, 49), (92, 55), (93, 57), (441, 0)],
  [(260, 315), (262, 319), (438, 0)],
  [(490, 437), (498, 435), (501, 439), (385, 423), (395, 427), (406, 441), (424, 0)],
  [(490, 437), (498, 435), (501, 439), (254, 305), (261, 307), (267, 309), (278, 323), (279, 325), (281, 329), (410, 0)],
  [(490, 437), (498, 435), (501, 439), (589, 111), (595, 317), (593, 307), (454, 318), (255, 305), (268, 309), (282, 323), (283, 325), (285, 329), (410, 0)],
  [(0, 5), (2, 9), (6, 23), (7, 25), (8, 29), (563, 0)],
  [(490, 437), (498, 435), (501, 439), (575, 17), (589, 111), (590, 93), (592, 53), (499, 19), (591, 48), (47, 31), (68, 43), (85, 51), (89, 59), (411, 108), (150, 95), (161, 103), (176, 113), (177, 115), (594, 447), (596, 440), (382, 423), (392, 427), (597, 3), (429, 6), (9, 5), (14, 9), (18, 23), (19, 25), (20, 29), (432, 0)],
  [(490, 437), (498, 435), (501, 439), (9, 5), (14, 9), (18, 23), (19, 25), (20, 29), (432, 0)],
  [(490, 437), (498, 435), (501, 439), (574, 15), (575, 17), (577, 419), (599, 7), (506, 26), (26, 9), (43, 29), (432, 0)],
  [(585, 377), (98, 61), (105, 71), (107, 75), (109, 79), (110, 81), (111, 83), (112, 85), (113, 87), (114, 89), (581, 361), (584, 372), (315, 367), (318, 369), (321, 371), (323, 375), (324, 379), (325, 381), (326, 387), (327, 389), (450, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(484, 297), (494, 273), (571, 299), (578, 291), (589, 111), (64, 41), (77, 45), (83, 47), (88, 49), (93, 53), (95, 55), (588, 103), (460, 0)],
  [(292, 331), (294, 335), (296, 337), (298, 339), (300, 341), (302, 345), (303, 351), (304, 357), (305, 359), (416, 0)],
  [(293, 331), (295, 335), (297, 337), (299, 339), (301, 341), (306, 345), (307, 351), (308, 357), (309, 359), (416, 0)],
  [(589, 111), (66, 43), (75, 53), (76, 55), (421, 0)],
  [(490, 437), (498, 435), (501, 439), (574, 15), (575, 17), (46, 31), (60, 41), (80, 51), (81, 53), (82, 55), (84, 59), (566, 2), (596, 440), (0, 5), (2, 9), (6, 23), (7, 25), (8, 29), (382, 423), (392, 427), (432, 0)],
  [(589, 111), (58, 43), (60, 47), (61, 49), (62, 53), (63, 55), (421, 0)],
  [(589, 111), (68, 43), (73, 45), (456, 0)],
  [(603, 343), (604, 347), (464, 322), (469, 324), (286, 0)],
  [(589, 111), (607, 41), (411, 42), (66, 45), (67, 47), (68, 49), (71, 59), (568, 0)],
  [(490, 437), (498, 435), (501, 439), (382, 423), (392, 427), (406, 447), (432, 0)],
  [(484, 297), (492, 73), (494, 273), (496, 277), (498, 435), (501, 439), (503, 443), (507, 135), (561, 137), (562, 139), (578, 291), (586, 77), (478, 88), (104, 61), (129, 81), (579, 121), (560, 146), (200, 125), (217, 143), (218, 145), (481, 0)],
  [(494, 273), (571, 299), (313, 361), (320, 369), (324, 373), (333, 389), (463, 0)],
  [(494, 273), (571, 299), (585, 377), (580, 367), (613, 379), (463, 372), (321, 371), (323, 375), (325, 381), (326, 387), (450, 0)],
  [(502, 391), (577, 419), (341, 393), (348, 397), (352, 411), (446, 0)],
  [(484, 297), (494, 273), (496, 277), (571, 299), (578, 291), (348, 395), (354, 405), (355, 407), (356, 409), (357, 413), (358, 415), (414, 0)],
  [(502, 391), (577, 419), (616, 397), (345, 393), (372, 411), (446, 0)],
  [(502, 391), (577, 419), (616, 397), (263, 307), (278, 317), (282, 319), (287, 327), (587, 415), (488, 392), (473, 404), (342, 0)],
  [(484, 297), (492, 73), (494, 273), (496, 277), (571, 299), (578, 291), (250, 301), (263, 307), (287, 327), (462, 86), (117, 71), (128, 81), (587, 415), (617, 413), (618, 410), (360, 405), (364, 407), (368, 409), (414, 0)],
  [(484, 297), (494, 273), (496, 277), (571, 299), (578, 291), (352, 395), (360, 405), (364, 407), (368, 409), (372, 413), (373, 415), (414, 0)],
  [(48, 31), (55, 39), (62, 41), (75, 45), (81, 47), (86, 49), (90, 51), (93, 57), (94, 59), (527, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(494, 273), (496, 277), (571, 299), (578, 291), (152, 95), (158, 101), (169, 105), (174, 107), (178, 109), (181, 113), (182, 115), (466, 0)],
  [(494, 273), (496, 277), (578, 291), (622, 119), (132, 95), (133, 101), (134, 105), (135, 107), (136, 109), (137, 113), (138, 115), (465, 0)],
  [(589, 111), (622, 119), (623, 91), (77, 45), (83, 47), (95, 55), (565, 0)],
  [(484, 297), (494, 273), (571, 299), (578, 291), (589, 111), (622, 119), (623, 91), (460, 48), (608, 0)],
  [(571, 299), (589, 111), (622, 119), (623, 91), (582, 39), (570, 106), (142, 93), (160, 103), (565, 57), (607, 41), (625, 52), (48, 31), (86, 49), (90, 51), (94, 59), (621, 317), (417, 306), (464, 322), (263, 0)],
  [(622, 119), (623, 91), (592, 53), (591, 48), (608, 0)],
  [(571, 299), (622, 119), (623, 91), (570, 106), (142, 93), (627, 292), (237, 279), (626, 44), (73, 49), (605, 0)],
  [(622, 119), (623, 91), (53, 39), (83, 57), (606, 0)],
  [(571, 299), (589, 111), (603, 343), (604, 347), (622, 119), (623, 91), (570, 106), (142, 93), (160, 103), (607, 41), (624, 57), (594, 447), (629, 47), (628, 54), (49, 31), (56, 39), (76, 45), (87, 49), (91, 51), (92, 53), (96, 59), (527, 317), (417, 306), (469, 324), (264, 0)],
  [(484, 297), (492, 73), (494, 273), (496, 277), (507, 135), (561, 137), (562, 139), (578, 291), (104, 61), (114, 63), (129, 81), (131, 87), (481, 0)],
  [(492, 73), (507, 135), (561, 137), (562, 139), (6, 3), (18, 7), (24, 9), (39, 27), (461, 0)],
  [(492, 73), (507, 135), (561, 137), (562, 139), (632, 23), (431, 24), (19, 7), (25, 9), (41, 27), (461, 0)],
  [(492, 73), (498, 435), (501, 439), (503, 443), (386, 425), (392, 441), (394, 445), (478, 0)],
  [(484, 297), (490, 437), (492, 73), (494, 273), (496, 277), (498, 435), (501, 439), (503, 443), (571, 299), (200, 125), (217, 143), (218, 145), (586, 77), (631, 89), (462, 60), (634, 427), (101, 81), (632, 23), (633, 2), (0, 5), (2, 9), (7, 25), (8, 29), (432, 422), (611, 441), (377, 425), (384, 445), (478, 0)],
  [(492, 73), (498, 435), (501, 439), (503, 443), (634, 427), (423, 422), (377, 425), (384, 445), (478, 0)],
  [(490, 437), (498, 435), (501, 439), (0, 5), (2, 9), (6, 23), (7, 25), (8, 29), (432, 0)],
  [(484, 297), (492, 73), (494, 273), (496, 277), (498, 435), (501, 439), (503, 443), (571, 299), (575, 17), (586, 77), (462, 60), (634, 427), (636, 440), (101, 81), (382, 423), (387, 425), (405, 445), (599, 7), (637, 3), (431, 24), (25, 9), (42, 29), (479, 0)],
  [(484, 297), (492, 73), (494, 273), (496, 277), (498, 435), (501, 439), (503, 443), (571, 299), (575, 17), (586, 77), (638, 22), (462, 60), (636, 440), (6, 3), (18, 7), (24, 9), (40, 29), (101, 81), (387, 425), (405, 445), (479, 0)],
  [(562, 139), (639, 88), (104, 61), (129, 81), (579, 121), (560, 146), (635, 0)],
  [(502, 391), (577, 419), (620, 411), (103, 61), (113, 63), (117, 71), (128, 81), (131, 89), (587, 415), (615, 395), (445, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(494, 273), (496, 277), (571, 299), (578, 291), (226, 275), (237, 293), (238, 295), (436, 0)],
  [(589, 111), (622, 119), (623, 91), (44, 43), (48, 53), (49, 55), (411, 0)],
  [(494, 273), (571, 299), (578, 291), (65, 41), (78, 45), (84, 47), (89, 49), (94, 53), (96, 55), (97, 57), (434, 0)],
  [(484, 297), (492, 73), (494, 273), (496, 277), (498, 435), (501, 439), (571, 299), (603, 343), (604, 347), (622, 119), (623, 91), (624, 57), (642, 279), (643, 31), (607, 41), (582, 39), (586, 77), (644, 59), (610, 54), (76, 45), (87, 49), (91, 51), (527, 317), (469, 324), (251, 301), (264, 307), (270, 309), (286, 323), (289, 327), (290, 329), (462, 60), (639, 446), (102, 83), (388, 425), (406, 441), (408, 445), (471, 0)],
  [(492, 73), (498, 435), (501, 439), (503, 443), (622, 119), (623, 91), (624, 57), (642, 279), (643, 31), (645, 52), (607, 41), (582, 39), (586, 77), (644, 59), (75, 45), (86, 49), (90, 51), (92, 55), (621, 317), (464, 322), (250, 301), (263, 307), (269, 309), (287, 327), (288, 329), (639, 446), (388, 425), (406, 441), (408, 445), (478, 0)],
  [(589, 111), (622, 119), (623, 91), (67, 43), (81, 53), (82, 55), (411, 0)],
  [(269, 309), (288, 329), (642, 279), (647, 47), (646, 86), (103, 61), (117, 71), (128, 81), (619, 394), (615, 0)],
  [(585, 377), (250, 301), (256, 305), (269, 309), (282, 319), (288, 329), (642, 279), (648, 62), (613, 379), (98, 61), (105, 71), (107, 75), (110, 81), (111, 83), (112, 85), (113, 87), (480, 372), (581, 361), (318, 369), (327, 389), (614, 0)],
  [(622, 119), (623, 91), (624, 57), (642, 279), (643, 31), (647, 47), (607, 41), (582, 39), (644, 59), (627, 292), (610, 52), (228, 275), (75, 45), (86, 49), (90, 51), (621, 317), (464, 322), (250, 301), (263, 307), (269, 309), (287, 327), (288, 329), (649, 88), (114, 63), (131, 87), (640, 446), (388, 425), (406, 441), (408, 445), (612, 0)],
  [(603, 343), (604, 347), (622, 119), (623, 91), (139, 93), (146, 101), (148, 105), (149, 107), (150, 109), (624, 57), (607, 41), (642, 279), (643, 31), (647, 47), (650, 54), (582, 39), (644, 59), (76, 45), (87, 49), (91, 51), (92, 53), (527, 317), (469, 324), (251, 301), (257, 305), (264, 307), (270, 309), (275, 315), (283, 319), (286, 323), (289, 327), (290, 329), (601, 63), (641, 87), (640, 446), (388, 425), (406, 441), (408, 445), (612, 0)],
  [(603, 343), (604, 347), (622, 119), (623, 91), (624, 57), (642, 279), (643, 31), (647, 47), (650, 54), (607, 41), (582, 39), (644, 59), (76, 45), (87, 49), (91, 51), (92, 53), (469, 324), (251, 301), (257, 305), (264, 307), (270, 309), (283, 319), (286, 323), (289, 327), (290, 329), (601, 63), (640, 446), (388, 425), (406, 441), (408, 445), (612, 0)],
  [(494, 273), (496, 277), (578, 291), (622, 119), (651, 95), (140, 101), (141, 105), (142, 107), (143, 109), (144, 113), (145, 115), (465, 0)],
  [(589, 111), (622, 119), (623, 91), (651, 95), (653, 93), (264, 307), (275, 315), (279, 317), (283, 319), (286, 323), (289, 327), (422, 114), (641, 87), (173, 107), (652, 0)],
  [(651, 95), (154, 101), (164, 105), (170, 109), (172, 113), (173, 115), (630, 0)],
  [(603, 343), (604, 347), (622, 119), (623, 91), (653, 93), (655, 107), (654, 325), (607, 41), (624, 57), (642, 279), (643, 31), (647, 47), (650, 54), (582, 39), (644, 59), (76, 45), (87, 49), (91, 51), (92, 53), (527, 317), (469, 0)],
  [(589, 111), (622, 119), (623, 91), (651, 95), (264, 307), (279, 317), (283, 319), (286, 323), (654, 108), (422, 114), (177, 0)],
  [(490, 437), (498, 435), (501, 439), (575, 17), (589, 111), (622, 119), (623, 91), (651, 95), (656, 108), (657, 325), (499, 19), (161, 103), (176, 113), (177, 115), (454, 318), (594, 447), (255, 305), (268, 309), (282, 323), (285, 329), (410, 440), (485, 423), (392, 427), (599, 7), (429, 2), (0, 5), (2, 9), (6, 23), (7, 25), (8, 29), (432, 0)],
  [(56, 39), (76, 45), (82, 47), (87, 49), (95, 57), (541, 0)],
  [(494, 273), (571, 299), (578, 291), (644, 59), (434, 52), (48, 31), (90, 51), (464, 0)],
  [(622, 119), (623, 91), (653, 93), (655, 107), (656, 108), (657, 325), (658, 306), (607, 41), (624, 57), (161, 103), (260, 315), (262, 319), (263, 323), (583, 45), (553, 47), (659, 55), (598, 292), (237, 279), (644, 59), (660, 48), (47, 31), (85, 51), (86, 53), (438, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(589, 111), (622, 119), (623, 91), (653, 93), (661, 38), (51, 43), (53, 47), (54, 49), (55, 53), (56, 55), (421, 0)],
  [(490, 437), (498, 435), (501, 439), (575, 17), (622, 119), (623, 91), (651, 95), (656, 108), (657, 325), (662, 316), (499, 19), (161, 103), (176, 113), (177, 115), (254, 305), (261, 307), (267, 309), (278, 323), (281, 329), (594, 447), (410, 440), (382, 423), (392, 427), (599, 7), (429, 2), (0, 5), (2, 9), (6, 23), (7, 25), (8, 29), (432, 0)],
  [(490, 437), (498, 435), (501, 439), (574, 15), (575, 17), (622, 119), (623, 91), (651, 95), (382, 423), (392, 427), (406, 447), (663, 104), (499, 19), (599, 7), (167, 113), (168, 115), (430, 2), (0, 5), (2, 9), (6, 23), (7, 25), (8, 29), (432, 0)],
  [(589, 111), (622, 119), (623, 91), (653, 93), (51, 43), (52, 45), (53, 47), (55, 53), (56, 55), (663, 104), (456, 108), (165, 0)],
  [(589, 111), (622, 119), (623, 91), (653, 93), (663, 104), (665, 39), (565, 57), (165, 109), (456, 42), (608, 49), (58, 41), (71, 59), (568, 0)],
  [(589, 111), (622, 119), (623, 91), (651, 95), (263, 307), (274, 315), (278, 317), (663, 104), (165, 109), (167, 113), (168, 115), (455, 0)],
  [(490, 437), (498, 435), (501, 439), (589, 111), (622, 119), (623, 91), (651, 95), (663, 104), (664, 441), (667, 323), (159, 103), (165, 109), (167, 113), (168, 115), (594, 447), (595, 317), (455, 314), (253, 305), (266, 309), (275, 325), (277, 329), (410, 0)],
  [(653, 93), (665, 39), (667, 323), (668, 306), (624, 57), (260, 315), (261, 317), (262, 319), (264, 325), (583, 45), (553, 47), (659, 55), (666, 52), (48, 31), (62, 41), (86, 49), (90, 51), (94, 59), (412, 0)],
  [(48, 31), (55, 39), (62, 41), (75, 45), (86, 49), (90, 51), (92, 55), (93, 57), (94, 59), (621, 317), (464, 0)],
  [(498, 435), (501, 439), (669, 100), (252, 305), (259, 309), (260, 315), (262, 319), (263, 323), (264, 325), (265, 329), (572, 447), (553, 47), (670, 53), (659, 55), (485, 423), (476, 42), (491, 57), (44, 31), (58, 41), (69, 51), (438, 0)],
  [(260, 315), (262, 319), (263, 323), (264, 325), (583, 45), (553, 47), (670, 53), (659, 55), (438, 50), (568, 48), (85, 0)],
  [(484, 297), (494, 273), (496, 277), (571, 299), (578, 291), (341, 395), (342, 405), (343, 407), (344, 409), (345, 413), (346, 415), (414, 0)],
  [(502, 391), (577, 419), (620, 411), (673, 393), (568, 40), (447, 42), (58, 0)],
  [(571, 299), (578, 291), (620, 411), (673, 393), (260, 315), (261, 317), (262, 319), (263, 323), (264, 325), (583, 45), (553, 47), (554, 292), (237, 279), (573, 59), (674, 48), (47, 31), (61, 41), (672, 0)],
  [(502, 391), (577, 419), (620, 411), (349, 395), (359, 409), (361, 413), (362, 415), (472, 0)],
  [(490, 437), (498, 435), (501, 439), (502, 391), (575, 17), (577, 419), (620, 411), (669, 100), (673, 393), (675, 307), (438, 318), (499, 19), (572, 447), (255, 305), (268, 309), (283, 325), (284, 327), (285, 329), (676, 405), (410, 440), (485, 423), (435, 408), (392, 427), (597, 3), (351, 395), (369, 413), (370, 415), (599, 7), (489, 29), (557, 5), (558, 9), (426, 26), (39, 23), (41, 25), (432, 0)],
  [(502, 391), (577, 419), (620, 411), (673, 393), (435, 408), (351, 395), (369, 413), (370, 415), (473, 0)],
  [(490, 437), (498, 435), (501, 439), (502, 391), (574, 15), (575, 17), (577, 419), (669, 100), (675, 307), (677, 314), (499, 19), (572, 447), (253, 305), (266, 309), (273, 319), (275, 325), (276, 327), (277, 329), (678, 404), (410, 440), (485, 423), (349, 395), (361, 413), (362, 415), (392, 427), (597, 3), (557, 5), (599, 7), (443, 26), (39, 23), (41, 25), (600, 0)],
  [(47, 31), (61, 41), (68, 43), (679, 322), (274, 315), (282, 319), (438, 0)],
  [(680, 49), (674, 44), (45, 31), (59, 41), (66, 43), (679, 322), (274, 315), (282, 319), (438, 0)]
]

def hintsAtPart10 : Array (List (ℕ × ℕ)) := #[
  [(681, 46), (46, 31), (60, 41), (72, 45), (79, 49), (609, 0)],
  [(502, 391), (577, 419), (620, 411), (673, 393), (682, 58), (71, 43), (78, 45), (84, 47), (89, 49), (447, 0)],
  [(502, 391), (577, 419), (585, 377), (616, 397), (620, 411), (669, 100), (673, 393), (683, 52), (572, 447), (488, 87), (510, 83), (48, 31), (62, 41), (75, 45), (81, 47), (86, 49), (94, 59), (592, 292), (670, 322), (672, 307), (228, 275), (237, 279), (250, 301), (256, 305), (269, 309), (282, 319), (287, 327), (288, 329), (613, 379), (640, 62), (98, 61), (105, 71), (107, 75), (110, 81), (112, 85), (114, 89), (480, 372), (581, 361), (318, 369), (327, 389), (614, 0)],
  [(502, 391), (577, 419), (620, 411), (673, 393), (684, 38), (51, 43), (52, 45), (53, 47), (54, 49), (55, 53), (447, 0)],
  [(502, 391), (577, 419), (578, 291), (603, 343), (604, 347), (616, 397), (620, 411), (669, 100), (673, 393), (685, 54), (572, 447), (488, 87), (49, 31), (56, 39), (63, 41), (76, 45), (82, 47), (87, 49), (92, 53), (96, 59), (469, 324), (672, 307), (251, 301), (257, 305), (270, 309), (275, 315), (283, 319), (286, 323), (289, 327), (290, 329), (601, 63), (640, 278), (226, 275), (237, 293), (238, 295), (538, 395), (548, 415), (445, 0)],
  [(490, 437), (498, 435), (501, 439), (502, 391), (574, 15), (575, 17), (577, 419), (669, 100), (253, 305), (260, 307), (266, 309), (272, 317), (274, 323), (275, 325), (277, 329), (499, 19), (557, 5), (572, 447), (485, 423), (410, 440), (597, 3), (392, 427), (599, 7), (443, 26), (39, 23), (41, 25), (600, 0)],
  [(498, 435), (501, 439), (502, 391), (574, 15), (575, 17), (577, 419), (669, 100), (499, 19), (557, 5), (572, 447), (476, 440), (597, 3), (392, 427), (599, 7), (443, 26), (39, 23), (41, 25), (600, 0)],
  [(502, 391), (577, 419), (620, 411), (264, 307), (275, 315), (279, 317), (283, 319), (286, 323), (289, 327), (445, 0)],
  [(490, 437), (498, 435), (501, 439), (669, 100), (255, 305), (262, 307), (268, 309), (282, 323), (283, 325), (285, 329), (572, 447), (410, 0)],
  [(490, 437), (498, 435), (501, 439), (502, 391), (577, 419), (620, 411), (669, 100), (690, 319), (689, 325), (544, 305), (572, 447), (445, 326), (271, 309), (291, 329), (410, 0)],
  [(577, 419), (578, 291), (620, 411), (622, 119), (623, 91), (653, 93), (57, 39), (70, 43), (83, 47), (93, 53), (95, 55), (97, 59), (602, 278), (226, 275), (237, 293), (238, 295), (538, 395), (547, 413), (548, 415), (687, 315), (688, 422), (378, 427), (382, 441), (671, 307), (691, 322), (287, 327), (536, 404), (676, 0)],
  [(502, 391), (577, 419), (620, 411), (673, 393), (692, 57), (686, 50), (69, 43), (74, 45), (80, 47), (85, 49), (90, 53), (91, 55), (447, 0)],
  [(502, 391), (577, 419), (620, 411), (693, 316), (361, 405), (365, 407), (369, 409), (254, 305), (261, 307), (278, 323), (279, 325), (280, 327), (451, 0)],
  [(669, 100), (693, 316), (54, 39), (68, 43), (79, 47), (86, 53), (87, 55), (89, 59), (572, 447), (688, 422), (595, 440), (382, 0)],
  [(502, 391), (577, 419), (620, 411), (669, 100), (673, 393), (693, 316), (694, 413), (689, 325), (572, 447), (278, 323), (621, 53), (695, 49), (595, 440), (659, 55), (382, 423), (447, 44), (52, 39), (78, 59), (688, 0)],
  [(578, 291), (622, 119), (623, 91), (653, 93), (669, 100), (693, 316), (696, 56), (572, 447), (621, 53), (57, 39), (95, 55), (97, 59), (602, 278), (595, 440), (226, 275), (237, 293), (238, 295), (382, 423), (547, 413), (688, 0)],
  [(693, 316), (689, 325), (697, 42), (278, 323), (44, 31), (51, 39), (58, 41), (66, 45), (68, 49), (69, 51), (70, 57), (71, 59), (412, 0)],
  [(669, 100), (693, 316), (0, 5), (2, 9), (6, 23), (7, 25), (8, 29), (572, 447), (611, 441), (595, 0)],
  [(502, 391), (577, 419), (620, 411), (693, 316), (362, 405), (366, 407), (370, 409), (254, 305), (261, 307), (278, 323), (279, 325), (280, 327), (451, 0)],
  [(502, 391), (574, 15), (575, 17), (577, 419), (620, 411), (693, 316), (699, 3), (700, 415), (254, 305), (261, 307), (278, 323), (279, 325), (280, 327), (566, 47), (698, 394), (349, 405), (350, 407), (351, 409), (451, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 582 then (if i < 522 then (if i < 502 then hintsAtPart0[i-482]?.getD [] else hintsAtPart1[i-502]?.getD []) else (if i < 542 then hintsAtPart2[i-522]?.getD [] else (if i < 562 then hintsAtPart3[i-542]?.getD [] else hintsAtPart4[i-562]?.getD []))) else (if i < 642 then (if i < 602 then hintsAtPart5[i-582]?.getD [] else (if i < 622 then hintsAtPart6[i-602]?.getD [] else hintsAtPart7[i-622]?.getD [])) else (if i < 662 then hintsAtPart8[i-642]?.getD [] else (if i < 682 then hintsAtPart9[i-662]?.getD [] else hintsAtPart10[i-682]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (482+i)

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
theorem allSeedsChunk480 : (List.range' 480 2).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 482) : testSeed i = true := by
  have partition : List.range 482 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 2) := by decide +kernel
  have all : (List.range 482).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480]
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
theorem allRupChunk192 : (List.range' 192 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk204 : (List.range' 204 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk216 : (List.range' 216 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 220) : testRup i = true := by
  have partition : List.range 220 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 12) ++ (List.range' 204 12) ++ (List.range' 216 4) := by decide +kernel
  have all : (List.range 220).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192, allRupChunk204, allRupChunk216]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 482 701 allSeeds
  · intro j lo hi
    have check := allRup (j-482) (by omega)
    have e : 482+(j-482) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29935_aux

theorem PEqualNP.Outside.L_lib_29935 :
    let N : List (List ℕ) := [[6, 10], [2, 3], [3, 4], [4, 13], [5, 14], [0, 7], [1, 11], [0, 8], [6, 9], [0, 6], [1, 6], [1, 12], [1, 2], [4, 5], [0, 5]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 6 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29935_aux.verified M hM
