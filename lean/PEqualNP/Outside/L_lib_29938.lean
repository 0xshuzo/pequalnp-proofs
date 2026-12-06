import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29938_aux
def base : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [5, 6], [0, 1]]
def n : ℕ := 15
def s : ℕ := 6
def t : ℕ := 11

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
  [5, 9],
  [5, 11],
  [5, 13],
  [5, 19],
  [5, 21],
  [5, 23],
  [5, 27],
  [5, 29],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 21],
  [7, 23],
  [7, 25],
  [7, 27],
  [7, 29],
  [9, 11],
  [9, 17]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [9, 21],
  [9, 23],
  [11, 13],
  [11, 17],
  [11, 19],
  [11, 25],
  [11, 27],
  [11, 29],
  [13, 17],
  [13, 21],
  [13, 23],
  [17, 19],
  [17, 21],
  [17, 23],
  [17, 25],
  [17, 27],
  [17, 29],
  [19, 21],
  [19, 23],
  [19, 29]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [21, 23],
  [21, 25],
  [21, 27],
  [21, 29],
  [23, 25],
  [23, 27],
  [23, 29],
  [25, 29],
  [31, 43],
  [31, 49],
  [31, 59],
  [37, 43],
  [37, 45],
  [37, 47],
  [37, 49],
  [37, 59],
  [39, 45],
  [39, 47],
  [41, 43],
  [41, 49]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [41, 59],
  [43, 53],
  [45, 53],
  [45, 55],
  [45, 57],
  [45, 59],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [49, 53],
  [53, 59],
  [61, 63],
  [61, 69],
  [61, 81],
  [61, 85],
  [61, 87],
  [61, 89],
  [63, 69],
  [63, 71]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [63, 75],
  [63, 77],
  [63, 79],
  [63, 81],
  [63, 85],
  [63, 87],
  [63, 89],
  [69, 71],
  [69, 75],
  [69, 77],
  [69, 79],
  [69, 81],
  [69, 85],
  [69, 89],
  [71, 81],
  [71, 85],
  [71, 87],
  [71, 89],
  [75, 81],
  [75, 85]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [75, 87],
  [75, 89],
  [77, 81],
  [77, 85],
  [77, 87],
  [77, 89],
  [79, 81],
  [79, 85],
  [79, 87],
  [79, 89],
  [81, 85],
  [81, 87],
  [81, 89],
  [85, 87],
  [85, 89],
  [87, 89],
  [91, 93],
  [91, 95],
  [91, 103],
  [91, 105]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [91, 107],
  [91, 109],
  [91, 111],
  [91, 113],
  [91, 115],
  [91, 117],
  [91, 119],
  [93, 95],
  [93, 105],
  [93, 107],
  [93, 113],
  [93, 115],
  [95, 103],
  [95, 105],
  [95, 107],
  [95, 109],
  [95, 111],
  [95, 115],
  [95, 117],
  [95, 119]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [103, 105],
  [103, 107],
  [103, 113],
  [103, 115],
  [105, 107],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 117],
  [105, 119],
  [107, 109],
  [107, 111],
  [107, 113],
  [107, 115],
  [107, 117],
  [107, 119],
  [109, 113],
  [109, 115],
  [111, 113]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [111, 115],
  [113, 115],
  [113, 117],
  [113, 119],
  [115, 117],
  [115, 119],
  [121, 123],
  [121, 127],
  [121, 133],
  [121, 139],
  [121, 141],
  [121, 149],
  [123, 125],
  [123, 135],
  [123, 137],
  [123, 139],
  [123, 143],
  [123, 145],
  [125, 127],
  [125, 133]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [125, 139],
  [125, 141],
  [125, 149],
  [127, 135],
  [127, 137],
  [127, 139],
  [127, 143],
  [127, 145],
  [133, 135],
  [133, 137],
  [133, 139],
  [133, 143],
  [133, 145],
  [135, 139],
  [135, 141],
  [135, 149],
  [137, 139],
  [137, 141],
  [137, 149],
  [139, 141]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [139, 143],
  [139, 145],
  [139, 149],
  [141, 143],
  [141, 145],
  [143, 149],
  [145, 149],
  [153, 159],
  [153, 165],
  [153, 167],
  [153, 169],
  [153, 175],
  [153, 177],
  [153, 179],
  [155, 159],
  [155, 165],
  [155, 167],
  [155, 169],
  [155, 175],
  [155, 177]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [155, 179],
  [157, 159],
  [157, 165],
  [157, 167],
  [157, 169],
  [157, 175],
  [157, 177],
  [159, 165],
  [159, 167],
  [159, 169],
  [159, 171],
  [159, 177],
  [159, 179],
  [165, 167],
  [165, 169],
  [165, 171],
  [165, 175],
  [165, 177],
  [165, 179],
  [167, 169]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [167, 171],
  [167, 175],
  [167, 177],
  [167, 179],
  [169, 171],
  [169, 175],
  [169, 177],
  [169, 179],
  [171, 175],
  [171, 177],
  [171, 179],
  [175, 177],
  [175, 179],
  [177, 179],
  [215, 217],
  [215, 221],
  [215, 223],
  [215, 229],
  [215, 231],
  [215, 233]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [215, 237],
  [215, 239],
  [217, 219],
  [217, 223],
  [217, 229],
  [217, 235],
  [217, 237],
  [217, 239],
  [219, 221],
  [219, 223],
  [219, 231],
  [219, 233],
  [221, 223],
  [221, 229],
  [221, 235],
  [221, 237],
  [221, 239],
  [223, 231],
  [223, 233],
  [223, 235]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [229, 231],
  [229, 233],
  [229, 235],
  [229, 237],
  [231, 233],
  [231, 235],
  [231, 237],
  [231, 239],
  [233, 235],
  [233, 237],
  [233, 239],
  [271, 291],
  [271, 297],
  [271, 299],
  [277, 279],
  [277, 283],
  [277, 291],
  [277, 295],
  [277, 297],
  [277, 299]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [279, 281],
  [279, 283],
  [279, 285],
  [279, 287],
  [279, 291],
  [279, 293],
  [279, 295],
  [279, 297],
  [279, 299],
  [281, 283],
  [281, 291],
  [281, 295],
  [281, 297],
  [281, 299],
  [283, 285],
  [283, 287],
  [283, 291],
  [283, 293],
  [283, 295],
  [283, 297]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [283, 299],
  [285, 295],
  [285, 297],
  [285, 299],
  [287, 295],
  [287, 297],
  [287, 299],
  [291, 293],
  [291, 295],
  [291, 297],
  [291, 299],
  [293, 295],
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [297, 299],
  [301, 303],
  [301, 309],
  [301, 311]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [301, 313],
  [301, 315],
  [301, 317],
  [301, 319],
  [301, 323],
  [301, 325],
  [301, 327],
  [301, 329],
  [303, 315],
  [303, 317],
  [303, 323],
  [309, 311],
  [309, 315],
  [309, 317],
  [309, 323],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 323],
  [311, 325]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [313, 315],
  [313, 317],
  [313, 323],
  [313, 325],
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
  [323, 327],
  [323, 329],
  [361, 379],
  [361, 381],
  [363, 379],
  [363, 381]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [363, 383],
  [363, 387],
  [365, 381],
  [371, 379],
  [371, 381],
  [371, 383],
  [373, 379],
  [373, 381],
  [373, 383],
  [373, 387],
  [375, 379],
  [375, 381],
  [377, 381],
  [379, 381],
  [379, 383],
  [379, 387],
  [379, 389],
  [381, 387],
  [381, 389],
  [383, 389]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [387, 389],
  [391, 393],
  [391, 397],
  [391, 409],
  [391, 411],
  [391, 419],
  [393, 395],
  [393, 397],
  [393, 405],
  [393, 407],
  [393, 409],
  [393, 411],
  [393, 419],
  [395, 397],
  [395, 411],
  [395, 419],
  [397, 405],
  [397, 407],
  [397, 409],
  [397, 411]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [397, 415],
  [397, 419],
  [405, 409],
  [405, 411],
  [405, 419],
  [407, 411],
  [407, 419],
  [409, 411],
  [409, 419],
  [411, 419],
  [425, 427],
  [425, 431],
  [425, 433],
  [425, 435],
  [425, 441],
  [425, 447],
  [427, 431],
  [427, 433],
  [427, 435],
  [427, 437]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [427, 439],
  [427, 441],
  [427, 447],
  [429, 435],
  [429, 441],
  [431, 435],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 445],
  [431, 447],
  [433, 435],
  [433, 437],
  [433, 439],
  [433, 441],
  [433, 443],
  [435, 439],
  [435, 441],
  [435, 443]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [435, 445],
  [437, 441],
  [437, 447],
  [439, 441],
  [439, 447],
  [441, 443],
  [441, 445],
  [441, 447],
  [443, 447],
  [122, 126, 132, 138, 140, 148],
  [362, 370, 372, 378, 380, 386, 388],
  [392, 396, 408, 410, 418],
  [30, 36, 40, 44, 46, 52],
  [62, 70, 78, 80, 84, 154, 158, 164, 166, 176, 178],
  [94, 106, 108, 112, 114, 152, 156, 164, 170, 176, 178],
  [112, 114, 152, 154, 156, 164, 166, 168, 170, 176, 178],
  [60, 70, 74, 76, 78, 80, 84, 278, 282, 296, 298],
  [424, 426, 430, 434, 436, 438, 440, 442],
  [6, 12, 16, 18, 20, 26, 28, 90, 94, 112, 114],
  [214, 218, 228, 232, 234, 236, 238, 390, 396, 404, 410]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [90, 92, 102, 104, 110, 116, 118, 316, 318, 322, 324],
  [300, 308, 310, 314, 316, 322, 324],
  [90, 94, 104, 106, 112, 114],
  [62, 70, 80, 88, 154, 158, 164, 166, 168, 174, 176],
  [60, 70, 74, 80, 214, 218, 222, 228, 234, 236, 238],
  [90, 102, 104, 106, 108, 116, 276, 290, 292, 294, 298],
  [60, 70, 74, 76, 78, 278, 282, 290, 294, 296, 298],
  [300, 310, 314, 316, 322],
  [62, 70, 78, 80, 88, 154, 158, 164, 166, 174, 176],
  [90, 94, 104, 112, 114, 216, 222, 228, 230, 236, 238],
  [120, 124, 134, 136, 142, 144, 362, 372, 378, 380, 388],
  [164, 176, 178, 214, 216, 218, 220, 228, 230, 232, 234],
  [62, 68, 70, 80, 84, 86, 154, 164, 166, 168, 178],
  [152, 164, 166, 168, 170, 178, 308, 310, 322, 324, 326],
  [360, 362, 370, 372, 374, 380, 386, 388],
  [4, 6, 10, 16, 18, 20, 22, 24, 158, 176, 178],
  [4, 8, 16, 18, 22, 24, 26, 390, 396, 410, 418],
  [158, 164, 166, 168, 174, 176, 178, 276, 280, 290, 292],
  [4, 8, 12, 16, 18, 20, 26, 28, 60, 70, 84],
  [70, 84, 152, 154, 158, 164, 166, 168, 170, 176, 178]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [68, 84, 86, 390, 392, 394, 404, 406, 408, 410, 418],
  [90, 92, 102, 108, 110, 116, 118, 314, 316, 322, 324],
  [90, 92, 102, 104, 106, 108, 110, 116, 118, 322, 324],
  [4, 8, 12, 16, 18, 24, 26, 28, 60, 70, 80],
  [60, 70, 74, 76, 78, 80, 278, 282, 294, 296, 298],
  [120, 122, 126, 132, 134, 140, 148],
  [90, 102, 104, 108, 116, 118, 214, 216, 230, 232, 234, 276, 286, 290, 292, 294],
  [8, 12, 18, 20, 24, 26, 28, 300, 310, 316, 322],
  [60, 68, 70, 74, 76, 78, 84, 282, 290, 296, 298],
  [6, 12, 20, 26, 28, 90, 94, 106, 108, 112, 114],
  [62, 68, 80, 84, 86, 88, 390, 394, 404, 406, 408],
  [390, 392, 396, 404, 410, 418],
  [112, 114, 116, 152, 154, 156, 164, 166, 168, 170, 178],
  [60, 68, 70, 74, 84, 214, 222, 228, 230, 236, 238],
  [92, 102, 108, 110, 116, 118, 300, 314, 316, 322, 324],
  [270, 276, 280, 282, 298, 300, 302, 310, 312, 328, 390, 392, 394, 396, 418],
  [390, 392, 396, 404, 410, 426, 430, 432, 434, 440],
  [278, 292, 294, 296, 298, 390, 396, 404, 406, 408, 410],
  [300, 310, 312, 314, 316, 390, 394, 396, 404, 406],
  [60, 68, 70, 74, 76, 78, 80, 84, 86, 282, 298]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [152, 168, 170, 176, 178, 308, 310, 314, 316, 322, 324],
  [276, 278, 290, 292, 294, 296, 390, 404, 406, 408, 418],
  [94, 104, 106, 108, 112, 114, 152, 156, 170, 176, 178],
  [152, 164, 170, 176, 308, 310, 316, 318, 322, 324, 328, 432, 434, 440, 446],
  [270, 276, 278, 280, 290, 292, 294, 424, 426, 428, 430, 440, 442, 444],
  [102, 116, 118, 424, 426, 434, 436, 438, 440, 442, 444],
  [158, 164, 166, 168, 176, 276, 280, 290, 292, 294, 298],
  [60, 62, 70, 74, 80, 426, 430, 434, 440, 442],
  [60, 62, 70, 78, 80, 426, 430, 438, 440, 442],
  [90, 102, 104, 106, 108, 114, 116, 118, 276, 290, 292],
  [4, 6, 10, 16, 20, 22, 158, 168, 174, 176, 178, 276, 280, 284, 286, 290, 292],
  [90, 102, 104, 114, 116, 118, 214, 216, 228, 230, 232],
  [42, 44, 46, 48, 58, 60, 62, 68, 70, 84, 86, 426, 428, 430, 442, 444, 446],
  [68, 70, 84, 86, 88, 152, 154, 164, 166, 168, 170, 424, 432, 434, 436, 438, 440],
  [308, 322, 324, 326, 328, 390, 392, 404, 406, 408, 410, 430, 432, 434, 436, 438, 440],
  [36, 38, 52, 54, 56, 58, 390, 392, 404, 406, 408, 430, 432, 434, 436, 438],
  [6, 10, 16, 18, 20, 22, 62, 70, 74, 76, 78, 80, 154, 158, 174, 176, 178],
  [158, 164, 168, 174, 176, 178, 214, 216, 220, 230, 232, 276, 280, 286, 290, 292],
  [62, 70, 76, 78, 80, 154, 158, 164, 174, 176, 178, 216, 220, 228, 230, 232],
  [6, 10, 18, 20, 22, 62, 70, 74, 78, 80, 154, 158, 166, 174, 176, 178]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [68, 80, 86, 380, 382, 386, 390, 392, 394, 404, 406, 408, 414, 418],
  [300, 302, 308, 310, 312, 314, 316, 318, 326, 328, 360, 362, 364, 370, 372, 374, 376, 378, 386, 388],
  [122, 124, 126, 132, 148, 276, 280, 282, 296, 298, 302, 310, 312, 326, 328],
  [68, 80, 84, 86, 88, 390, 392, 394, 404, 406, 408, 424, 430, 432, 434, 436, 438],
  [276, 280, 282, 298, 302, 310, 312, 328, 392, 394, 396, 418],
  [71, 390, 394, 404, 406, 408],
  [309],
  [314, 152, 176, 168, 310, 178, 316, 322, 170],
  [440, 434, 176, 164, 310, 316, 152, 322, 170, 328, 318, 324, 432],
  [87, 294, 278, 282, 290, 70, 296, 298],
  [61, 86, 80, 88, 390, 394, 404, 406, 408],
  [69, 60, 70, 278, 282, 290, 294, 296, 298],
  [75, 86, 80, 68, 88, 390, 394, 404, 406, 408],
  [85, 60, 70, 74, 278, 282, 290, 294, 296, 298],
  [294, 290, 278, 282, 70, 296, 298, 80, 88, 390, 394, 404, 406, 408],
  [217, 60, 80, 70, 74],
  [239, 214, 174, 176, 178, 158, 168, 276, 216, 164, 280, 286, 290, 292],
  [233, 214, 80, 60, 74, 218, 228, 70, 238],
  [235, 214, 174, 176, 178, 158, 168, 276, 216, 164, 232, 280, 286, 290, 292],
  [221, 214, 80, 60, 74, 218, 228, 70, 238, 234]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [214, 218, 80, 60, 74, 70, 228, 164, 174, 176, 178, 158, 168, 276, 280, 286, 290, 292],
  [215, 228, 80, 62, 154, 158, 164, 174, 176, 178, 76, 78, 216, 70],
  [228, 62, 80, 70, 154, 158, 164, 174, 176, 178, 76, 78, 60, 74, 168, 276, 280, 286, 290, 292],
  [61, 390, 88, 80, 394, 404, 406, 408],
  [77, 390, 88, 80, 394, 404, 406, 408],
  [79, 84, 80, 62, 88, 390, 394, 404, 406, 408],
  [75, 390, 88, 80, 394, 404, 406, 408],
  [391],
  [291, 84, 80, 60, 76, 74, 70, 78],
  [168, 158, 280, 176, 164, 178, 174, 290, 286, 276, 292, 80, 70, 62, 76, 78, 60, 74],
  [315, 168, 164, 178, 152, 166, 170],
  [113, 292, 298, 276, 290, 294],
  [115, 292, 276, 290, 294, 298],
  [106, 90, 104, 292, 276, 290, 294, 298],
  [176, 166, 164, 168, 178, 292, 276, 280, 290, 294, 298],
  [117, 292, 276, 290, 294, 298],
  [166, 168, 164, 178, 292, 276, 280, 290, 294, 298],
  [167, 108, 112, 114, 106, 94],
  [178, 164, 108, 94, 106, 292, 276, 280, 290, 294, 298],
  [9, 16, 22, 158, 168, 174, 176, 178, 276, 280, 284, 286, 290, 292]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [23, 90, 94, 112, 114],
  [13, 6, 20, 22, 16, 158, 168, 174, 176, 178, 276, 280, 284, 286, 290, 292],
  [27, 6, 20, 22, 16, 158, 168, 174, 176, 178, 276, 280, 284, 286, 290, 292],
  [6, 16, 20, 158, 168, 174, 176, 178, 276, 280, 284, 286, 290, 292, 90, 94, 106, 108, 112, 114],
  [21, 60, 70, 80],
  [4, 284, 26, 12, 60, 70, 80, 22, 6, 158, 168, 174, 176, 178, 276, 280, 16, 286, 290, 292],
  [94, 112, 114, 176, 178, 292, 174, 158, 276, 280, 290, 168, 20, 16, 6, 12, 26, 18, 28],
  [95, 276, 290, 292],
  [113, 276, 290, 292],
  [29, 158, 16, 6, 22, 20, 176, 178],
  [175, 106, 94, 112, 114, 108, 104],
  [281, 290, 80, 88, 394, 404, 406, 408],
  [108, 106, 94, 112, 114, 176, 178, 292, 280, 158, 276, 168, 290, 174, 20, 26, 6, 12, 28],
  [279, 168, 12, 60, 70, 80, 22, 6, 158, 26, 174, 176, 178, 276, 280, 16, 4, 290, 292],
  [285, 278, 290, 80, 88, 394, 404, 406, 408],
  [168, 276, 80, 88, 394, 404, 406, 408, 26, 12, 22, 6, 158, 174, 176, 178, 290, 16, 292, 112, 94, 114],
  [287, 278, 290, 80, 88, 394, 404, 406, 408],
  [296, 294, 298, 292, 404, 406, 408, 278, 290, 276],
  [78, 282, 60, 76, 74, 80, 70, 298, 88, 176, 166, 158, 154, 164, 174],
  [79, 394, 88, 80, 404, 406, 408]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [19, 6, 286, 168, 20, 158, 174, 284, 176, 178, 276, 280, 290, 292],
  [22, 16, 88, 394, 404, 406, 408, 276, 168, 80, 6, 158, 174, 176, 178, 290, 292, 114, 284, 286],
  [7, 84, 70, 60],
  [179, 158, 76, 74, 80, 70, 78, 88, 298, 176, 282, 60, 174],
  [23, 70, 80, 60],
  [317, 104, 90, 106, 108, 110, 116, 118, 92, 102],
  [155, 276, 292, 280, 158, 178, 176, 290, 174],
  [277, 290, 80, 88, 394, 404, 406, 408],
  [290, 155, 88, 394, 404, 406, 408, 80, 158, 178, 176, 174],
  [291, 70, 60, 76, 80, 78, 74],
  [169, 158, 76, 74, 80, 70, 78, 88, 282, 298, 176, 60, 154, 174],
  [63, 298, 282],
  [287, 290, 80, 88, 394, 404, 406, 408],
  [17, 166, 22, 62, 154, 70, 74, 174, 80, 18, 158, 20, 78, 176, 178],
  [293, 278, 60, 76, 80, 78, 298, 74, 282, 70],
  [18, 8, 60, 70, 80, 62, 16, 154, 74, 76, 174, 10, 158, 78, 176, 178],
  [158, 174, 168, 286, 284, 176, 276, 280, 292, 60, 70, 80, 16, 74, 76, 10, 78, 88, 298, 282],
  [389, 386, 68, 392, 86, 80, 394, 404, 406, 408, 414, 418],
  [380, 386, 86, 68, 392, 80, 394, 404, 406, 408, 414, 418],
  [386, 310, 314, 302, 318, 326, 328, 312, 316, 300, 86, 68, 80, 394, 404, 406, 408]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [127, 380, 372, 362, 388, 378],
  [125],
  [145],
  [379],
  [143],
  [137],
  [314, 300, 310, 316, 386, 86, 68, 80, 394, 404, 406, 408],
  [159, 315],
  [79, 408, 394, 404, 406],
  [293, 60, 76, 80, 78, 74, 70],
  [104, 106, 324, 316, 90, 318, 112, 322, 94],
  [105, 300, 314, 322, 316, 324],
  [115, 324, 316, 322, 318],
  [311, 316, 112, 94, 164, 166, 178, 168, 152, 156, 170, 154],
  [316, 152, 170, 178, 168, 164, 166, 386, 86, 68, 80, 394, 404, 406, 408, 112, 94, 156, 154],
  [155, 158, 394, 404, 406, 408, 80, 88],
  [19, 168, 284, 286, 158, 292, 174, 176, 178, 276, 280, 290],
  [159, 86, 386, 68, 80, 394, 404, 406, 408, 112, 94],
  [409],
  [283, 406, 404]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [285, 88, 80, 290, 394, 404, 406],
  [139],
  [387, 134, 120],
  [395],
  [155, 280, 290, 292, 276],
  [174, 168, 70, 80, 178, 176, 158, 60, 276, 280, 284, 286, 62, 74, 76, 78, 84],
  [168, 176, 80, 70, 84, 86, 68, 178, 62, 158, 60, 276, 280, 284, 286, 74, 76, 78],
  [176, 178, 70, 62, 84, 286, 158, 80, 78, 280, 276, 76, 60, 74, 86, 68, 284],
  [178, 158, 80, 70, 84, 86, 68, 286, 62, 78, 280, 276, 76, 60, 74, 284],
  [11, 80, 70, 60],
  [441, 42, 84, 46, 60, 62, 68, 70, 44, 86, 48, 58],
  [442, 426, 80, 78, 62, 440, 430, 60, 70, 74],
  [426, 430, 410, 392, 396, 440, 404, 80, 78, 62, 60, 70, 74],
  [430, 440, 328, 324, 326, 404, 406, 410, 392, 322, 396, 80, 78, 62, 60, 70, 74],
  [48, 58, 44, 92, 102, 116, 118, 84, 441, 60, 62, 68, 70, 86, 46],
  [58, 46, 404, 406, 44, 92, 102, 116, 118, 84, 441, 60, 62, 68, 70, 86, 392],
  [46, 44, 404, 406, 92, 102, 116, 118, 84, 441, 60, 62, 68, 70, 86, 392],
  [47, 430, 404, 406, 392, 432, 434, 436, 438],
  [119],
  [103]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [117],
  [431],
  [433],
  [405],
  [407],
  [61],
  [299, 418],
  [159, 114, 112],
  [179, 298, 88, 80],
  [174, 176, 166, 158, 80, 88, 298],
  [121, 302, 276, 280, 296, 298, 328, 310, 312, 326],
  [176, 166, 298, 80, 158, 88],
  [135],
  [77],
  [166, 158, 80, 298, 88, 386],
  [158, 386, 298, 88, 80],
  [386, 298, 80, 88],
  [121],
  [159, 396, 112, 94],
  [323, 396]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [325, 396],
  [164, 168, 166, 114, 178, 280, 292, 158, 290, 176, 276],
  [90, 104, 324, 316, 322, 318, 112, 94],
  [90, 314, 324, 316, 322, 318, 112, 94],
  [176, 178, 164, 324, 314, 316, 310, 322, 280, 292, 158, 290, 276],
  [178, 164, 324, 314, 316, 310, 322, 280, 292, 158, 290, 276],
  [440, 176, 292, 278, 276, 294, 270, 290, 322, 280, 316, 310, 164, 152, 170, 328, 318, 324],
  [164, 314, 88, 316, 310, 80],
  [314, 310, 316, 88, 80],
  [91, 152, 170, 156, 176, 178],
  [63, 424, 438, 436, 434],
  [62, 168, 158, 178, 176, 174, 276, 280, 284, 286, 80, 74, 166],
  [165, 318, 280, 276, 286, 284, 80, 74, 324, 316, 322],
  [441, 63],
  [153, 114, 276, 290, 280, 292],
  [171, 114, 276, 290, 280, 292],
  [166, 176, 114, 164, 88, 80, 62],
  [176, 310, 88, 316, 80],
  [310, 316, 88, 80],
  [316, 88, 80]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [177, 322, 326, 324, 310],
  [434, 63, 392, 396, 410],
  [63, 280, 292, 278, 276, 294, 270, 290, 392, 396, 410],
  [166, 164, 170, 88, 80],
  [164, 170, 80, 88],
  [165, 74, 62, 80, 276, 280, 284, 286],
  [88, 80],
  [45, 434, 392, 436, 438],
  [93],
  [317, 440, 80, 62],
  [440, 434, 310, 179, 90, 108, 110, 80, 62],
  [434, 310, 62, 179, 90, 108, 110, 80],
  [435, 80, 62],
  [111],
  [109],
  [80, 62, 90],
  [441, 392, 84, 68, 86],
  [315, 440, 434, 438, 436, 410, 392],
  [419, 396, 324, 434, 90, 322, 84, 68, 86],
  [17, 168, 112, 114, 176, 178, 292, 280, 158, 276, 94, 290, 174, 106, 6]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [106, 178, 396, 418, 158, 410, 176, 276, 280, 284, 286, 290, 292, 6, 94, 112, 90, 294],
  [179, 298, 292, 290, 294, 280, 276],
  [229, 104, 90, 276, 286, 290, 292, 294],
  [231, 410, 396],
  [236, 228, 396, 238, 214, 410, 84, 74, 68],
  [106, 410, 418, 158, 396, 276, 280, 284, 286, 290, 292, 6, 94, 112, 90, 294],
  [237, 104, 114, 90],
  [214, 228, 90, 114, 104, 396, 410, 84, 74, 68],
  [410, 396, 90, 94, 112, 84, 74, 68, 290, 292, 418, 158],
  [317, 396, 270, 392, 276, 280, 418],
  [397, 84, 68, 86],
  [293, 68, 74, 84],
  [290, 418, 90, 84, 74, 68, 410, 396],
  [418, 410, 396, 90, 84, 74, 68],
  [291, 410, 396],
  [297, 424, 444, 442, 426, 440, 428],
  [410, 68, 74, 84, 86, 90],
  [291, 392, 396, 418, 90],
  [81, 90],
  [90]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [297],
  [165],
  [176, 292, 290, 280, 276, 178],
  [292, 280, 290, 178, 276],
  [293],
  [75],
  [80, 68, 170, 176, 152, 290],
  [434, 84, 154, 88, 152, 170, 68, 86, 168, 410, 392],
  [68, 290, 154, 152, 170, 168, 176],
  [69],
  [300, 310, 396, 392, 270, 298, 328, 276, 280, 418],
  [311],
  [81, 397],
  [80, 298],
  [298, 270, 276, 280, 300],
  [290, 280, 276],
  [280, 276, 300],
  [276, 300],
  [277],
  [290]
]

def rowsAtPart38 : Array (List ℕ) := #[
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 380 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))))) else (if i < 580 then (if i < 480 then (if i < 420 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])))) else (if i < 680 then (if i < 620 then (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD []) else (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []))) else (if i < 720 then (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD []) else (if i < 740 then rowsAtPart36[i-720]?.getD [] else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 4),
  (1, 0, 2, 5),
  (1, 0, 2, 6),
  (1, 0, 2, 9),
  (1, 0, 2, 10),
  (1, 0, 2, 11),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 10),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 3, 13),
  (1, 0, 3, 14),
  (1, 0, 4, 5),
  (1, 0, 4, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 4, 10),
  (1, 0, 4, 11),
  (1, 0, 5, 6),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 12),
  (1, 0, 5, 13),
  (1, 0, 5, 14),
  (1, 0, 6, 8),
  (1, 0, 6, 10),
  (1, 0, 6, 11),
  (1, 0, 8, 9),
  (1, 0, 8, 10),
  (1, 0, 8, 11),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 11),
  (1, 0, 9, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 13),
  (1, 0, 10, 14),
  (1, 0, 11, 12),
  (1, 0, 11, 13),
  (1, 0, 11, 14),
  (1, 0, 12, 14),
  (1, 1, 0, 6),
  (1, 1, 0, 9),
  (1, 1, 0, 14),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 14),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 5, 6),
  (1, 1, 5, 9)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 5, 14),
  (1, 1, 6, 11),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 11),
  (1, 1, 11, 14),
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 10),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 0, 14),
  (1, 2, 1, 4),
  (1, 2, 1, 5)
]

def keysAtPart4 : Array (Key) := #[
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 1, 14),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 12),
  (1, 2, 4, 14),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 7, 10),
  (1, 2, 7, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 8, 10),
  (1, 2, 8, 12),
  (1, 2, 8, 13),
  (1, 2, 8, 14),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 13, 14),
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 7)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 10, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 3, 10, 12),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 14),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 2, 3),
  (1, 4, 2, 6)
]

def keysAtPart9 : Array (Key) := #[
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 14),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 14),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 14),
  (1, 4, 9, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 4, 9, 14),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 11, 14),
  (1, 4, 12, 14),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 1, 13),
  (1, 5, 1, 14),
  (1, 5, 2, 4),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 12),
  (1, 5, 2, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 5, 2, 14),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 12),
  (1, 5, 3, 13),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 8, 9)
]

def keysAtPart12 : Array (Key) := #[
  (1, 5, 8, 10),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 9, 10),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 5, 13, 14),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 11)
]

def keysAtPart13 : Array (Key) := #[
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 9),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 3, 14),
  (1, 7, 4, 5),
  (1, 7, 4, 6),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 5, 6),
  (1, 7, 5, 9),
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 5, 14),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 13),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 14),
  (1, 9, 0, 10),
  (1, 9, 0, 13),
  (1, 9, 0, 14),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 10),
  (1, 9, 3, 12),
  (1, 9, 3, 13),
  (1, 9, 3, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 10),
  (1, 9, 5, 12),
  (1, 9, 5, 13),
  (1, 9, 5, 14),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 6, 14),
  (1, 9, 7, 12),
  (1, 9, 7, 13),
  (1, 9, 7, 14),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 13, 14),
  (1, 10, 0, 1),
  (1, 10, 0, 4),
  (1, 10, 0, 5)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 0, 6),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 1, 11),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12)
]

def keysAtPart18 : Array (Key) := #[
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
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
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 12, 0, 9),
  (1, 12, 0, 10),
  (1, 12, 1, 9),
  (1, 12, 1, 10)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 1, 11),
  (1, 12, 1, 13),
  (1, 12, 2, 10),
  (1, 12, 5, 9),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 8, 10),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 14)
]

def keysAtPart20 : Array (Key) := #[
  (1, 12, 13, 14),
  (1, 13, 0, 1),
  (1, 13, 0, 3),
  (1, 13, 0, 9),
  (1, 13, 0, 10),
  (1, 13, 0, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 3),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 14),
  (1, 13, 2, 3),
  (1, 13, 2, 10),
  (1, 13, 2, 14),
  (1, 13, 3, 7),
  (1, 13, 3, 8),
  (1, 13, 3, 9),
  (1, 13, 3, 10)
]

def keysAtPart21 : Array (Key) := #[
  (1, 13, 3, 12),
  (1, 13, 3, 14),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 14),
  (1, 13, 8, 10),
  (1, 13, 8, 14),
  (1, 13, 9, 10),
  (1, 13, 9, 14),
  (1, 13, 10, 14),
  (1, 14, 2, 3),
  (1, 14, 2, 5),
  (1, 14, 2, 6),
  (1, 14, 2, 7),
  (1, 14, 2, 10),
  (1, 14, 2, 13),
  (1, 14, 3, 5),
  (1, 14, 3, 6),
  (1, 14, 3, 7),
  (1, 14, 3, 8)
]

def keysAtPart22 : Array (Key) := #[
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 13),
  (1, 14, 4, 7),
  (1, 14, 4, 10),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 9),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 6, 7),
  (1, 14, 6, 8),
  (1, 14, 6, 9),
  (1, 14, 6, 10),
  (1, 14, 6, 11),
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 11)
]

def keysAtPart23 : Array (Key) := #[
  (1, 14, 7, 12),
  (1, 14, 8, 10),
  (1, 14, 8, 13),
  (1, 14, 9, 10),
  (1, 14, 9, 13),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 11, 13),
  (2, 26218, 0, 0),
  (2, 26234, 0, 0),
  (2, 18026, 0, 0),
  (2, 29266, 0, 0),
  (2, 25045, 0, 0),
  (2, 25803, 0, 0),
  (2, 26575, 0, 0),
  (2, 24662, 0, 0),
  (2, 28752, 0, 0),
  (2, 26570, 0, 0),
  (2, 1257, 0, 0)
]

def keysAtPart24 : Array (Key) := #[
  (2, 25843, 0, 0),
  (2, 26178, 0, 0),
  (2, 26186, 0, 0),
  (2, 13269, 0, 0),
  (2, 29526, 0, 0),
  (2, 9201, 0, 0),
  (2, 29782, 0, 0),
  (2, 30290, 0, 0),
  (2, 12757, 0, 0),
  (2, 26442, 0, 0),
  (2, 18010, 0, 0),
  (2, 24769, 0, 0),
  (2, 17349, 0, 0),
  (2, 18371, 0, 0),
  (2, 25851, 0, 0),
  (2, 24657, 0, 0),
  (2, 17513, 0, 0),
  (2, 29649, 0, 0),
  (2, 26582, 0, 0),
  (2, 26583, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 18407, 0, 0),
  (2, 26227, 0, 0),
  (2, 26611, 0, 0),
  (2, 29654, 0, 0),
  (2, 28758, 0, 0),
  (2, 25835, 0, 0),
  (2, 25329, 0, 0),
  (2, 30418, 0, 0),
  (2, 25670, 0, 0),
  (2, 25802, 0, 0),
  (2, 997, 0, 0),
  (2, 17643, 0, 0),
  (2, 18383, 0, 0),
  (2, 26438, 0, 0),
  (2, 26226, 0, 0),
  (2, 16495, 0, 0),
  (2, 1259, 0, 0),
  (2, 2025, 0, 0),
  (2, 493, 0, 0),
  (2, 16454, 0, 0)
]

def keysAtPart26 : Array (Key) := #[
  (2, 26179, 0, 0),
  (2, 17377, 0, 0),
  (2, 25675, 0, 0),
  (2, 9411, 0, 0),
  (2, 25536, 0, 0),
  (2, 24688, 0, 0),
  (2, 9169, 0, 0),
  (2, 29524, 0, 0),
  (2, 29140, 0, 0),
  (2, 29681, 0, 0),
  (2, 29265, 0, 0),
  (2, 28913, 0, 0),
  (2, 18372, 0, 0),
  (2, 1991, 0, 0),
  (2, 2019, 0, 0),
  (2, 995, 0, 0),
  (2, 28757, 0, 0),
  (2, 29393, 0, 0),
  (2, 28885, 0, 0),
  (2, 29013, 0, 0)
]

def keysAtPart27 : Array (Key) := #[
  (2, 21479, 0, 0),
  (2, 25599, 0, 0),
  (2, 24686, 0, 0),
  (2, 999, 0, 0),
  (2, 16494, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 200 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))) else (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))))) else (if i < 420 then (if i < 340 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))) else (if i < 380 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)))) else (if i < 480 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0))) else (if i < 520 then (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0)) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(79, 63), (87, 69), (94, 81), (95, 85), (96, 87), (97, 89), (510, 0)],
  [(338, 301), (351, 311), (352, 315), (353, 317), (354, 323), (487, 0)],
  [(546, 309), (487, 300), (520, 324), (345, 0)],
  [(546, 309), (523, 446), (435, 425), (442, 427), (451, 431), (462, 437), (464, 439), (468, 443), (477, 0)],
  [(76, 61), (100, 75), (104, 77), (108, 79), (486, 0)],
  [(72, 63), (73, 69), (75, 85), (510, 0)],
  [(88, 75), (89, 77), (90, 79), (486, 0)],
  [(80, 63), (99, 85), (510, 0)],
  [(103, 77), (107, 79), (486, 0)],
  [(549, 87), (550, 61), (551, 69), (552, 75), (553, 85), (510, 62), (81, 77), (82, 79), (476, 0)],
  [(254, 215), (262, 219), (263, 223), (264, 229), (265, 235), (266, 237), (267, 239), (484, 0)],
  [(276, 221), (287, 231), (290, 233), (537, 0)],
  [(278, 223), (288, 235), (289, 237), (484, 0)],
  [(274, 221), (285, 231), (537, 0)],
  [(272, 223), (275, 237), (484, 0)],
  [(555, 217), (556, 239), (557, 233), (558, 235), (559, 221), (491, 230), (277, 223), (286, 237), (484, 0)],
  [(255, 221), (258, 231), (259, 233), (538, 0)],
  [(555, 217), (561, 215), (560, 218), (268, 221), (270, 231), (271, 233), (537, 0)],
  [(76, 87), (550, 0)],
  [(81, 63), (89, 69), (103, 85), (104, 87), (510, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(90, 69), (108, 87), (510, 0)],
  [(88, 69), (100, 87), (552, 0)],
  [(401, 393), (402, 397), (403, 409), (404, 411), (405, 419), (471, 0)],
  [(304, 279), (316, 283), (329, 297), (330, 299), (476, 0)],
  [(497, 166), (555, 217), (216, 155), (562, 228), (257, 215), (273, 221), (280, 231), (281, 233), (537, 0)],
  [(546, 309), (355, 311), (365, 323), (366, 325), (367, 327), (493, 0)],
  [(123, 91), (142, 103), (147, 105), (153, 107), (157, 109), (162, 117), (485, 0)],
  [(124, 91), (143, 103), (148, 105), (154, 107), (158, 109), (164, 117), (485, 0)],
  [(571, 113), (572, 115), (482, 94), (132, 103), (135, 109), (138, 117), (485, 0)],
  [(526, 158), (571, 113), (572, 115), (207, 153), (214, 155), (221, 157), (230, 171), (475, 0)],
  [(125, 91), (149, 105), (155, 107), (573, 0)],
  [(571, 113), (572, 115), (574, 176), (575, 117), (212, 153), (219, 155), (226, 157), (249, 171), (512, 0)],
  [(209, 153), (223, 157), (233, 165), (240, 171), (242, 177), (243, 179), (474, 0)],
  [(571, 113), (572, 115), (577, 167), (576, 168), (210, 153), (224, 157), (244, 171), (246, 177), (474, 0)],
  [(1, 5), (9, 7), (18, 11), (20, 21), (530, 0)],
  [(14, 7), (30, 13), (33, 17), (38, 19), (40, 21), (45, 27), (46, 29), (478, 0)],
  [(3, 5), (22, 11), (530, 0)],
  [(7, 5), (26, 11), (530, 0)],
  [(580, 23), (581, 13), (582, 27), (509, 28), (8, 5), (27, 11), (530, 0)],
  [(5, 5), (20, 9), (29, 13), (32, 17), (37, 19), (41, 25), (42, 27), (43, 29), (503, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(584, 21), (579, 9), (530, 10), (24, 19), (25, 25), (27, 29), (503, 0)],
  [(478, 90), (119, 105), (120, 107), (121, 109), (577, 167), (497, 164), (208, 153), (222, 157), (235, 171), (522, 0)],
  [(117, 91), (132, 103), (133, 105), (134, 107), (135, 109), (137, 115), (138, 117), (139, 119), (529, 0)],
  [(123, 91), (142, 103), (147, 105), (153, 107), (157, 109), (161, 115), (162, 117), (163, 119), (529, 0)],
  [(8, 5), (27, 11), (39, 19), (47, 25), (495, 0)],
  [(211, 153), (225, 157), (236, 165), (248, 171), (251, 177), (252, 179), (474, 0)],
  [(567, 391), (300, 279), (309, 283), (311, 295), (312, 297), (313, 299), (545, 71), (554, 0)],
  [(577, 167), (509, 90), (497, 164), (119, 105), (208, 153), (222, 157), (235, 171), (522, 0)],
  [(302, 285), (303, 287), (585, 0)],
  [(567, 391), (314, 283), (321, 295), (322, 297), (323, 299), (545, 71), (554, 0)],
  [(567, 391), (591, 281), (545, 71), (563, 61), (584, 21), (589, 29), (586, 18), (4, 5), (24, 11), (593, 279), (594, 285), (530, 286), (315, 283), (324, 295), (325, 297), (326, 299), (554, 0)],
  [(567, 391), (315, 283), (324, 295), (325, 297), (326, 299), (545, 71), (554, 0)],
  [(567, 391), (521, 418), (421, 397), (429, 411), (517, 0)],
  [(488, 62), (78, 69), (84, 85), (85, 87), (519, 0)],
  [(567, 391), (82, 63), (107, 85), (565, 0)],
  [(4, 5), (24, 11), (31, 17), (38, 23), (530, 0)],
  [(567, 391), (591, 281), (587, 95), (588, 113), (545, 71), (563, 61), (584, 21), (581, 13), (582, 27), (595, 0)],
  [(0, 5), (9, 9), (10, 13), (11, 17), (12, 19), (13, 21), (16, 27), (17, 29), (498, 0)],
  [(220, 155), (238, 165), (243, 167), (598, 0)],
  [(6, 5), (21, 9), (30, 13), (33, 17), (38, 19), (44, 25), (45, 27), (46, 29), (503, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(369, 323), (370, 325), (502, 0)],
  [(215, 165), (216, 167), (217, 169), (497, 0)],
  [(567, 391), (294, 279), (295, 283), (297, 295), (298, 297), (299, 299), (545, 71), (554, 0)],
  [(567, 391), (215, 165), (216, 167), (217, 169), (591, 281), (599, 79), (607, 277), (545, 71), (563, 61), (564, 77), (566, 75), (497, 292), (305, 279), (317, 283), (331, 295), (332, 297), (333, 299), (486, 0)],
  [(304, 279), (316, 283), (328, 295), (329, 297), (330, 299), (504, 0)],
  [(234, 165), (239, 167), (598, 0)],
  [(72, 61), (78, 69), (79, 71), (80, 75), (81, 77), (82, 79), (83, 81), (84, 85), (85, 87), (519, 0)],
  [(303, 279), (596, 0)],
  [(11, 7), (23, 11), (539, 0)],
  [(327, 291), (331, 295), (332, 297), (486, 0)],
  [(584, 21), (604, 23), (536, 6), (0, 5), (10, 13), (15, 25), (16, 27), (17, 29), (503, 0)],
  [(584, 21), (604, 23), (609, 291), (603, 179), (611, 63), (579, 9), (606, 155), (615, 18), (12, 7), (600, 0)],
  [(567, 391), (398, 381), (399, 383), (540, 0)],
  [(567, 391), (617, 389), (540, 382), (380, 363), (385, 371), (388, 373), (394, 379), (470, 0)],
  [(546, 309), (567, 391), (518, 396), (407, 393), (420, 415), (421, 419), (617, 389), (618, 380), (377, 361), (379, 363), (382, 365), (384, 371), (387, 373), (391, 375), (392, 377), (393, 379), (541, 0)],
  [(167, 121), (178, 125), (183, 135), (184, 137), (186, 143), (187, 145), (490, 0)],
  [(172, 123), (178, 127), (179, 133), (180, 139), (181, 141), (182, 149), (469, 0)],
  [(177, 123), (187, 127), (192, 133), (201, 139), (204, 141), (206, 149), (469, 0)],
  [(376, 361), (378, 363), (383, 371), (386, 373), (390, 375), (393, 381), (395, 387), (396, 389), (494, 0)],
  [(176, 123), (186, 127), (191, 133), (200, 139), (203, 141), (205, 149), (469, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(174, 123), (184, 127), (189, 133), (196, 139), (197, 141), (198, 149), (469, 0)],
  [(487, 322), (350, 303), (362, 313), (373, 319), (374, 327), (375, 329), (619, 0)],
  [(207, 153), (227, 165), (228, 167), (229, 169), (230, 171), (232, 179), (570, 0)],
  [(106, 81), (109, 89), (599, 0)],
  [(305, 279), (317, 283), (333, 299), (614, 0)],
  [(482, 114), (131, 93), (143, 103), (160, 111), (164, 117), (165, 119), (480, 0)],
  [(119, 91), (128, 93), (140, 103), (145, 109), (146, 111), (149, 117), (150, 119), (501, 0)],
  [(124, 91), (137, 95), (148, 105), (154, 107), (161, 113), (630, 0)],
  [(339, 301), (355, 315), (357, 319), (358, 323), (359, 325), (631, 105), (632, 115), (512, 116), (125, 91), (155, 107), (482, 0)],
  [(546, 309), (570, 315), (633, 311), (626, 300), (344, 323), (345, 325), (346, 327), (493, 0)],
  [(567, 391), (218, 175), (219, 177), (220, 179), (628, 79), (545, 71), (563, 61), (564, 77), (566, 75), (608, 290), (609, 0)],
  [(12, 7), (37, 21), (600, 0)],
  [(207, 153), (214, 155), (221, 157), (227, 165), (228, 167), (229, 169), (230, 171), (231, 177), (232, 179), (475, 114), (634, 316), (124, 91), (131, 93), (143, 103), (148, 105), (154, 107), (158, 109), (160, 111), (164, 117), (165, 119), (605, 0)],
  [(567, 391), (410, 393), (418, 397), (422, 405), (427, 411), (428, 419), (511, 0)],
  [(638, 409), (295, 277), (301, 279), (316, 291), (317, 293), (318, 295), (319, 297), (320, 299), (597, 0)],
  [(638, 409), (302, 279), (594, 0)],
  [(169, 121), (175, 123), (185, 127), (190, 133), (193, 135), (199, 141), (202, 149), (505, 0)],
  [(621, 125), (622, 145), (623, 379), (624, 143), (625, 137), (381, 363), (389, 373), (397, 381), (400, 389), (490, 0)],
  [(638, 409), (406, 393), (413, 397), (414, 411), (415, 419), (471, 0)],
  [(214, 159), (215, 165), (216, 167), (217, 169), (218, 175), (219, 177), (220, 179), (497, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(584, 21), (604, 23), (609, 291), (629, 293), (602, 7), (569, 164), (606, 155), (636, 19), (233, 167), (539, 10), (613, 17), (2, 5), (22, 13), (26, 27), (585, 0)],
  [(568, 291), (629, 293), (645, 174), (644, 155), (236, 165), (241, 167), (473, 0)],
  [(568, 291), (629, 293), (646, 168), (644, 155), (234, 165), (239, 167), (473, 0)],
  [(568, 291), (629, 293), (647, 176), (644, 155), (237, 165), (242, 167), (246, 169), (492, 0)],
  [(2, 5), (18, 9), (22, 13), (23, 17), (24, 19), (25, 25), (26, 27), (27, 29), (503, 0)],
  [(441, 427), (444, 429), (448, 431), (465, 443), (466, 445), (467, 447), (532, 0)],
  [(528, 438), (527, 434), (457, 0)],
  [(567, 391), (651, 442), (456, 433), (459, 435), (516, 0)],
  [(546, 309), (567, 391), (638, 409), (652, 426), (437, 433), (438, 435), (439, 437), (440, 439), (534, 0)],
  [(650, 42), (48, 31), (51, 37), (58, 41), (61, 53), (472, 0)],
  [(654, 48), (49, 31), (54, 37), (59, 41), (70, 53), (472, 0)],
  [(655, 58), (50, 31), (55, 37), (60, 41), (71, 53), (472, 0)],
  [(567, 391), (638, 409), (53, 37), (57, 39), (66, 53), (67, 55), (68, 57), (69, 59), (535, 0)],
  [(126, 91), (139, 95), (150, 105), (156, 107), (163, 113), (165, 115), (482, 0)],
  [(118, 91), (132, 95), (140, 105), (141, 107), (142, 113), (143, 115), (482, 0)],
  [(125, 91), (138, 95), (149, 105), (155, 107), (162, 113), (164, 115), (482, 0)],
  [(658, 119), (659, 103), (660, 117), (431, 425), (436, 427), (445, 435), (446, 437), (447, 439), (448, 441), (449, 443), (450, 445), (525, 0)],
  [(661, 431), (432, 425), (437, 427), (452, 435), (453, 437), (454, 439), (455, 441), (456, 443), (477, 0)],
  [(638, 409), (408, 393), (416, 397), (423, 411), (424, 419), (471, 0)],
  [(638, 409), (409, 393), (417, 397), (425, 411), (426, 419), (471, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (74, 81), (77, 89), (563, 0)],
  [(567, 391), (638, 409), (663, 405), (664, 407), (299, 277), (308, 279), (330, 291), (333, 293), (335, 295), (336, 297), (521, 0)],
  [(660, 117), (207, 153), (214, 155), (221, 157), (227, 165), (228, 167), (229, 169), (230, 171), (232, 179), (512, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (220, 155), (232, 159), (238, 165), (243, 167), (252, 175), (253, 177), (545, 71), (564, 77), (566, 75), (599, 79), (639, 283), (598, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (668, 179), (545, 71), (564, 77), (566, 75), (599, 79), (635, 155), (639, 283), (584, 21), (604, 23), (649, 11), (609, 291), (629, 293), (610, 169), (611, 63), (591, 281), (607, 277), (612, 287), (640, 285), (616, 16), (636, 19), (613, 0)],
  [(641, 139), (166, 123), (167, 127), (168, 133), (170, 141), (171, 149), (469, 0)],
  [(567, 391), (621, 125), (622, 145), (623, 379), (624, 143), (625, 137), (638, 409), (643, 395), (658, 119), (659, 103), (660, 117), (663, 405), (664, 407), (665, 61), (668, 179), (669, 174), (545, 71), (564, 77), (566, 75), (599, 79), (635, 155), (639, 283), (211, 153), (225, 157), (236, 165), (245, 169), (248, 171), (609, 291), (629, 293), (499, 84), (570, 315), (591, 281), (607, 277), (92, 69), (113, 87), (526, 294), (587, 95), (588, 113), (334, 297), (475, 114), (124, 91), (131, 93), (148, 105), (154, 107), (158, 109), (160, 111), (605, 317), (633, 311), (634, 386), (547, 322), (381, 363), (389, 373), (397, 381), (400, 389), (350, 303), (362, 313), (374, 327), (375, 329), (620, 127), (670, 121), (490, 134), (173, 123), (188, 133), (195, 149), (542, 0)],
  [(641, 139), (173, 123), (183, 127), (188, 133), (194, 141), (195, 149), (469, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (102, 81), (105, 89), (564, 0)],
  [(567, 391), (638, 409), (643, 395), (658, 119), (659, 103), (660, 117), (663, 405), (664, 407), (665, 61), (673, 77), (668, 179), (671, 176), (545, 71), (566, 75), (599, 79), (635, 155), (639, 283), (212, 153), (226, 157), (237, 165), (246, 169), (249, 171), (609, 291), (629, 293), (591, 281), (607, 277), (576, 294), (587, 95), (588, 113), (306, 279), (334, 297), (512, 114), (476, 84), (124, 91), (131, 93), (148, 105), (154, 107), (158, 109), (160, 111), (92, 69), (113, 87), (605, 317), (634, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (668, 179), (674, 166), (545, 71), (566, 75), (599, 79), (639, 283), (233, 165), (239, 169), (241, 175), (242, 177), (609, 291), (629, 293), (611, 63), (591, 281), (607, 277), (612, 287), (569, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (668, 179), (675, 158), (545, 71), (566, 75), (599, 79), (639, 283), (227, 165), (228, 167), (229, 169), (231, 177), (609, 291), (629, 293), (591, 281), (607, 277), (574, 294), (587, 95), (588, 113), (306, 279), (334, 297), (476, 84), (92, 69), (113, 87), (637, 0)],
  [(641, 139), (166, 123), (167, 127), (168, 133), (170, 141), (171, 149), (469, 0)],
  [(567, 391), (643, 395), (658, 119), (659, 103), (660, 117), (663, 405), (664, 407), (207, 153), (214, 155), (221, 157), (227, 165), (228, 167), (229, 169), (230, 171), (231, 177), (232, 179), (627, 315), (667, 114), (124, 91), (131, 93), (148, 105), (154, 107), (158, 109), (160, 111), (605, 317), (633, 311), (547, 322), (344, 301), (362, 313), (518, 0)],
  [(567, 391), (643, 395), (663, 405), (664, 407), (344, 301), (358, 311), (362, 313), (365, 315), (369, 317), (518, 0)],
  [(567, 391), (643, 395), (663, 405), (664, 407), (345, 301), (359, 311), (363, 313), (366, 315), (370, 317), (518, 0)],
  [(497, 174), (588, 113), (644, 155), (211, 153), (225, 157), (248, 171), (475, 0)],
  [(658, 119), (659, 103), (660, 117), (630, 106), (129, 93), (152, 111), (480, 0)],
  [(658, 119), (659, 103), (660, 117), (682, 104), (128, 93), (145, 109), (146, 111), (501, 0)],
  [(487, 300), (587, 95), (588, 113), (343, 319), (632, 115), (683, 90), (120, 107), (121, 109), (577, 167), (681, 168), (210, 153), (224, 157), (244, 171), (474, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(546, 309), (487, 300), (684, 176), (346, 327), (212, 153), (242, 167), (246, 169), (249, 171), (493, 0)],
  [(661, 431), (662, 433), (548, 434), (433, 425), (438, 427), (443, 429), (459, 443), (460, 445), (524, 0)],
  [(567, 391), (638, 409), (643, 395), (661, 431), (662, 433), (663, 405), (664, 407), (665, 61), (672, 135), (673, 77), (677, 121), (545, 71), (566, 75), (599, 79), (642, 387), (609, 291), (629, 293), (676, 298), (591, 281), (607, 277), (293, 271), (308, 279), (335, 295), (666, 418), (587, 95), (588, 113), (644, 155), (412, 393), (421, 397), (678, 159), (679, 323), (680, 325), (487, 300), (685, 178), (343, 319), (347, 329), (213, 153), (243, 167), (247, 169), (250, 171), (252, 175), (253, 177), (483, 62), (686, 440), (78, 69), (84, 85), (85, 87), (434, 425), (458, 435), (461, 437), (463, 439), (543, 0)],
  [(672, 135), (677, 121), (687, 164), (642, 387), (208, 153), (234, 169), (235, 171), (237, 177), (238, 179), (676, 298), (547, 322), (666, 418), (679, 396), (421, 0)],
  [(117, 95), (119, 105), (120, 107), (121, 109), (123, 113), (124, 115), (522, 0)],
  [(567, 391), (638, 409), (643, 395), (661, 431), (662, 433), (663, 405), (664, 407), (665, 61), (673, 77), (78, 69), (79, 71), (80, 75), (82, 79), (83, 81), (84, 85), (85, 87), (86, 89), (639, 283), (543, 392), (519, 298), (412, 419), (666, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (545, 71), (628, 79), (584, 21), (604, 23), (649, 11), (609, 291), (629, 293), (606, 155), (636, 19), (539, 6), (613, 17), (9, 9), (615, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (208, 153), (222, 157), (227, 159), (233, 167), (234, 169), (235, 171), (236, 175), (237, 177), (238, 179), (632, 115), (545, 71), (628, 79), (689, 91), (691, 62), (584, 21), (604, 23), (609, 291), (629, 293), (84, 85), (86, 89), (587, 95), (588, 113), (636, 19), (602, 7), (683, 314), (601, 16), (341, 301), (355, 311), (19, 9), (28, 13), (34, 25), (35, 27), (36, 29), (507, 0)],
  [(434, 425), (458, 435), (461, 437), (463, 439), (690, 0)],
  [(207, 159), (208, 165), (209, 167), (210, 169), (211, 175), (212, 177), (213, 179), (497, 0)],
  [(230, 159), (235, 165), (240, 167), (244, 169), (248, 175), (249, 177), (250, 179), (497, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (545, 71), (566, 75), (599, 79), (609, 291), (629, 293), (591, 281), (607, 277), (588, 113), (644, 155), (694, 153), (695, 171), (667, 159), (488, 174), (225, 157), (245, 169), (252, 179), (475, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (672, 135), (673, 77), (677, 121), (688, 314), (545, 71), (566, 75), (599, 79), (642, 387), (364, 319), (365, 323), (366, 325), (368, 329), (627, 159), (609, 291), (629, 293), (676, 298), (632, 115), (591, 281), (607, 277), (612, 287), (640, 285), (293, 271), (308, 279), (335, 295), (694, 153), (695, 171), (692, 165), (686, 440), (693, 63), (696, 166), (239, 169), (241, 175), (243, 179), (569, 0)],
  [(546, 309), (688, 314), (697, 176), (365, 323), (366, 325), (367, 327), (212, 153), (237, 165), (242, 167), (246, 169), (249, 171), (253, 179), (493, 0)],
  [(567, 391), (638, 409), (643, 395), (658, 119), (659, 103), (660, 117), (663, 405), (664, 407), (665, 61), (673, 77), (698, 310), (545, 71), (566, 75), (599, 79), (339, 301), (355, 315), (357, 319), (358, 323), (359, 325), (609, 291), (629, 293), (631, 105), (607, 277), (587, 95), (588, 113), (682, 90), (116, 93), (121, 109), (122, 111), (514, 0)],
  [(546, 309), (212, 153), (237, 165), (242, 167), (246, 169), (249, 171), (253, 179), (493, 0)],
  [(546, 309), (567, 391), (638, 409), (661, 431), (662, 433), (663, 405), (664, 407), (83, 81), (86, 89), (693, 441), (679, 323), (680, 325), (699, 316), (516, 426), (371, 327), (372, 329), (439, 437), (440, 439), (534, 0)],
  [(661, 431), (693, 441), (701, 434), (433, 425), (438, 427), (443, 429), (459, 443), (460, 445), (524, 0)],
  [(546, 309), (567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (672, 135), (673, 77), (677, 121), (699, 316), (545, 71), (566, 75), (599, 79), (642, 387), (356, 311), (369, 323), (370, 325), (371, 327), (609, 291), (629, 293), (676, 298), (700, 177), (591, 281), (607, 277), (293, 271), (308, 279), (335, 295), (666, 418), (587, 95), (588, 113), (644, 155), (412, 393), (421, 397), (429, 411), (678, 159), (702, 63), (488, 174), (211, 153), (245, 169), (252, 179), (493, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (672, 135), (673, 77), (677, 121), (703, 166), (545, 71), (566, 75), (599, 79), (642, 387), (228, 159), (239, 169), (241, 175), (242, 177), (243, 179), (609, 291), (629, 293), (676, 298), (591, 281), (607, 277), (612, 287), (293, 271), (308, 279), (335, 295), (666, 418), (569, 62), (412, 393), (421, 397), (429, 411), (702, 0)]
]

def hintsAtPart8 : Array (List (ℕ × ℕ)) := #[
  [(227, 159), (233, 167), (234, 169), (236, 175), (237, 177), (238, 179), (691, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (672, 135), (673, 77), (677, 121), (699, 316), (545, 71), (566, 75), (599, 79), (642, 387), (356, 311), (369, 323), (370, 325), (371, 327), (609, 291), (629, 293), (676, 298), (700, 177), (591, 281), (607, 277), (612, 287), (640, 285), (293, 271), (308, 279), (335, 295), (666, 418), (587, 95), (588, 113), (644, 155), (412, 393), (421, 397), (429, 411), (678, 159), (702, 63), (705, 165), (704, 170), (240, 167), (248, 175), (488, 0)],
  [(567, 391), (638, 409), (661, 431), (662, 433), (663, 405), (664, 407), (52, 37), (56, 39), (62, 53), (63, 55), (64, 57), (65, 59), (535, 0)],
  [(116, 91), (127, 95), (128, 105), (129, 107), (130, 113), (131, 115), (482, 0)],
  [(567, 391), (638, 409), (643, 395), (661, 431), (663, 405), (664, 407), (665, 61), (673, 77), (369, 323), (370, 325), (371, 327), (372, 329), (706, 88), (545, 71), (628, 79), (639, 283), (93, 69), (101, 75), (114, 85), (115, 87), (519, 298), (666, 418), (412, 393), (421, 397), (429, 411), (653, 0)],
  [(546, 309), (567, 391), (638, 409), (643, 395), (658, 119), (659, 103), (660, 117), (661, 431), (662, 433), (663, 405), (664, 407), (665, 61), (673, 77), (708, 93), (213, 153), (238, 165), (250, 171), (253, 177), (706, 88), (709, 317), (545, 71), (628, 79), (639, 283), (93, 69), (101, 75), (114, 85), (115, 87), (519, 298), (666, 418), (412, 393), (421, 397), (429, 411), (679, 323), (680, 325), (516, 426), (501, 314), (442, 447), (364, 319), (368, 329), (523, 0)],
  [(567, 391), (638, 409), (643, 395), (658, 119), (659, 103), (660, 117), (661, 431), (662, 433), (663, 405), (664, 407), (665, 61), (673, 77), (708, 93), (706, 88), (710, 440), (545, 71), (628, 79), (639, 283), (93, 69), (101, 75), (114, 85), (115, 87), (461, 437), (463, 439), (519, 298), (666, 418), (412, 393), (657, 47), (707, 45), (656, 0)],
  [(567, 391), (638, 409), (643, 395), (661, 431), (663, 405), (664, 407), (665, 61), (438, 427), (457, 439), (458, 441), (459, 443), (545, 71), (628, 79), (528, 0)],
  [(122, 91), (136, 95), (146, 105), (152, 107), (159, 113), (160, 115), (482, 0)],
  [(121, 91), (135, 95), (145, 105), (151, 107), (157, 113), (158, 115), (482, 0)],
  [(567, 391), (638, 409), (643, 395), (658, 119), (659, 103), (660, 117), (663, 405), (664, 407), (665, 61), (672, 135), (673, 77), (677, 121), (708, 93), (713, 111), (714, 109), (706, 88), (712, 435), (545, 71), (628, 79), (639, 283), (642, 387), (93, 69), (101, 75), (114, 85), (115, 87), (609, 291), (629, 293), (519, 298), (299, 277), (313, 281), (323, 285), (326, 287), (666, 418), (587, 95), (588, 113), (421, 397), (637, 159), (679, 323), (680, 325), (648, 178), (711, 310), (355, 315), (356, 317), (501, 0)],
  [(567, 391), (638, 409), (643, 395), (658, 119), (659, 103), (660, 117), (661, 431), (662, 433), (663, 405), (664, 407), (665, 61), (708, 93), (458, 435), (461, 437), (463, 439), (693, 63), (545, 71), (657, 47), (707, 45), (656, 0)],
  [(546, 309), (567, 391), (638, 409), (661, 431), (662, 433), (663, 405), (664, 407), (365, 323), (366, 325), (367, 327), (368, 329), (534, 0)],
  [(546, 309), (567, 391), (638, 409), (658, 119), (659, 103), (660, 117), (661, 431), (662, 433), (663, 405), (664, 407), (708, 93), (713, 111), (714, 109), (412, 393), (429, 411), (716, 441), (516, 426), (439, 437), (440, 439), (717, 315), (501, 316), (371, 327), (372, 329), (534, 0)],
  [(714, 109), (28, 13), (32, 21), (35, 27), (36, 29), (592, 0)],
  [(567, 391), (714, 109), (666, 299), (572, 115), (578, 164), (580, 23), (234, 169), (236, 175), (636, 19), (719, 17), (579, 9), (583, 20), (5, 5), (41, 25), (42, 27), (496, 0)],
  [(232, 159), (238, 165), (243, 167), (247, 169), (253, 177), (526, 0)],
  [(658, 119), (659, 103), (660, 117), (714, 109), (257, 215), (264, 217), (280, 231), (281, 233), (282, 235), (506, 0)],
  [(567, 391), (663, 405), (258, 215), (270, 219), (280, 229), (284, 233), (285, 235), (286, 237), (287, 239), (479, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (723, 231), (545, 71), (513, 222), (269, 219), (278, 233), (279, 235), (479, 0)]
]

def hintsAtPart9 : Array (List (ℕ × ℕ)) := #[
  [(714, 109), (666, 299), (721, 179), (578, 164), (720, 176), (237, 0)],
  [(658, 119), (659, 103), (660, 117), (260, 215), (266, 217), (283, 229), (286, 231), (289, 233), (531, 0)],
  [(658, 119), (659, 103), (660, 117), (726, 237), (723, 231), (724, 238), (267, 217), (290, 233), (531, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (723, 231), (666, 299), (545, 71), (628, 79), (639, 283), (602, 7), (508, 296), (298, 277), (312, 281), (322, 285), (325, 287), (334, 295), (572, 115), (725, 106), (144, 105), (722, 229), (726, 237), (727, 214), (254, 217), (256, 223), (261, 239), (489, 0)],
  [(567, 391), (643, 395), (663, 405), (664, 407), (342, 301), (349, 303), (356, 311), (361, 313), (372, 329), (666, 299), (639, 283), (515, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (407, 393), (419, 411), (421, 419), (500, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (305, 279), (317, 283), (327, 291), (331, 295), (332, 297), (333, 299), (545, 71), (628, 79), (486, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (666, 299), (731, 293), (545, 71), (628, 79), (639, 283), (508, 296), (298, 277), (587, 95), (588, 113), (678, 159), (728, 0)],
  [(567, 391), (638, 409), (663, 405), (664, 407), (666, 299), (731, 293), (732, 290), (304, 279), (328, 295), (329, 297), (517, 0)],
  [(567, 391), (638, 409), (663, 405), (664, 407), (304, 279), (327, 293), (328, 295), (329, 297), (330, 299), (517, 0)],
  [(661, 431), (292, 271), (298, 277), (307, 279), (312, 281), (329, 291), (332, 293), (334, 295), (524, 0)],
  [(567, 391), (638, 409), (643, 395), (661, 431), (663, 405), (664, 407), (665, 61), (673, 77), (731, 293), (730, 397), (545, 71), (628, 79), (639, 283), (679, 323), (680, 325), (733, 418), (734, 291), (412, 393), (718, 434), (716, 441), (433, 425), (438, 427), (443, 429), (459, 443), (460, 445), (735, 297), (508, 298), (293, 271), (299, 277), (308, 279), (313, 281), (335, 295), (524, 0)],
  [(567, 391), (643, 395), (658, 119), (659, 103), (660, 117), (708, 93), (713, 111), (714, 109), (291, 271), (296, 277), (310, 281), (316, 283), (330, 299), (679, 323), (680, 325), (729, 317), (501, 314), (341, 301), (348, 303), (355, 311), (360, 313), (368, 329), (515, 0)],
  [(567, 391), (643, 395), (658, 119), (659, 103), (660, 117), (663, 405), (664, 407), (665, 61), (673, 77), (708, 93), (713, 111), (714, 109), (91, 69), (94, 71), (98, 75), (106, 79), (110, 85), (111, 87), (639, 283), (730, 397), (736, 410), (679, 323), (680, 325), (411, 393), (429, 419), (666, 299), (737, 291), (508, 296), (292, 271), (298, 277), (312, 281), (729, 317), (501, 314), (341, 301), (348, 303), (355, 311), (360, 313), (368, 329), (515, 0)],
  [(738, 81), (706, 88), (715, 62), (86, 0)],
  [(714, 109), (739, 90), (298, 277), (312, 281), (329, 291), (332, 293), (334, 295), (336, 299), (117, 95), (119, 105), (120, 107), (123, 113), (124, 115), (721, 179), (694, 153), (695, 171), (578, 164), (222, 157), (237, 177), (522, 0)],
  [(739, 90), (208, 153), (222, 157), (235, 171), (237, 177), (238, 179), (689, 0)],
  [(714, 109), (739, 90), (741, 165), (587, 95), (588, 113), (119, 105), (120, 107), (124, 115), (577, 167), (590, 175), (667, 159), (694, 153), (695, 171), (497, 168), (474, 156), (224, 0)],
  [(660, 117), (739, 90), (741, 165), (588, 113), (644, 155), (742, 176), (124, 115), (212, 153), (226, 157), (242, 167), (246, 169), (249, 171), (512, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (740, 297), (305, 279), (317, 283), (327, 291), (331, 295), (333, 299), (545, 71), (628, 79), (549, 87), (551, 69), (486, 74), (98, 81), (101, 89), (552, 0)]
]

def hintsAtPart10 : Array (List (ℕ × ℕ)) := #[
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (98, 81), (101, 89), (566, 0)],
  [(546, 309), (567, 391), (638, 409), (643, 395), (658, 119), (659, 103), (660, 117), (661, 431), (662, 433), (663, 405), (664, 407), (665, 61), (673, 77), (708, 93), (713, 111), (714, 109), (740, 297), (741, 165), (745, 75), (706, 88), (545, 71), (628, 79), (639, 283), (86, 63), (114, 85), (115, 87), (712, 435), (508, 298), (730, 397), (666, 418), (679, 323), (680, 325), (412, 393), (429, 411), (716, 441), (516, 426), (709, 317), (439, 437), (440, 439), (442, 447), (717, 315), (514, 300), (339, 311), (343, 319), (347, 329), (523, 0)],
  [(567, 391), (638, 409), (643, 395), (661, 431), (662, 433), (663, 405), (664, 407), (714, 109), (739, 90), (741, 165), (730, 397), (716, 441), (545, 71), (117, 95), (120, 107), (123, 113), (124, 115), (516, 426), (577, 167), (430, 425), (439, 437), (440, 439), (533, 0)],
  [(567, 391), (638, 409), (643, 395), (661, 431), (663, 405), (664, 407), (665, 61), (673, 77), (740, 297), (744, 293), (745, 75), (746, 80), (545, 71), (628, 79), (639, 283), (110, 85), (111, 87), (112, 89), (508, 298), (293, 271), (299, 277), (308, 279), (313, 281), (335, 295), (666, 418), (412, 393), (429, 411), (716, 441), (747, 434), (433, 425), (438, 427), (443, 429), (459, 443), (460, 445), (524, 0)],
  [(91, 81), (93, 89), (706, 0)],
  [(546, 309), (567, 391), (643, 395), (663, 405), (664, 407), (679, 323), (680, 325), (729, 317), (639, 283), (481, 314), (348, 303), (360, 313), (515, 0)],
  [(658, 119), (659, 103), (660, 117), (708, 93), (713, 111), (714, 109), (339, 301), (355, 315), (356, 317), (358, 323), (359, 325), (514, 0)],
  [(749, 69), (110, 85), (111, 87), (730, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (740, 297), (745, 75), (749, 69), (706, 88), (545, 71), (628, 79), (639, 283), (114, 85), (609, 291), (508, 0)],
  [(546, 309), (567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (740, 297), (745, 75), (749, 69), (751, 311), (753, 80), (545, 71), (628, 79), (639, 283), (110, 85), (752, 397), (508, 290), (679, 323), (680, 325), (734, 410), (411, 393), (429, 419), (729, 317), (750, 328), (481, 314), (368, 0)],
  [(739, 90), (744, 293), (749, 69), (124, 115), (644, 155), (743, 178), (694, 153), (695, 171), (247, 169), (253, 177), (748, 0)],
  [(755, 290), (291, 271), (330, 299), (754, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (740, 297), (745, 75), (756, 280), (545, 71), (628, 79), (639, 283), (300, 279), (310, 291), (311, 295), (313, 299), (486, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (740, 297), (745, 75), (294, 279), (295, 283), (296, 291), (297, 295), (299, 299), (545, 71), (628, 79), (486, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (740, 297), (745, 75), (758, 277), (545, 71), (628, 79), (639, 283), (755, 280), (300, 279), (311, 295), (313, 299), (486, 0)],
  [(567, 391), (638, 409), (643, 395), (663, 405), (664, 407), (665, 61), (673, 77), (740, 297), (744, 293), (745, 75), (751, 311), (758, 277), (759, 290), (545, 71), (628, 79), (639, 283), (757, 300), (304, 279), (310, 281), (328, 295), (330, 299), (609, 80), (337, 303), (340, 313), (347, 329), (752, 397), (517, 410), (411, 393), (429, 419), (544, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 645 then (if i < 585 then (if i < 565 then hintsAtPart0[i-545]?.getD [] else hintsAtPart1[i-565]?.getD []) else (if i < 605 then hintsAtPart2[i-585]?.getD [] else (if i < 625 then hintsAtPart3[i-605]?.getD [] else hintsAtPart4[i-625]?.getD []))) else (if i < 705 then (if i < 665 then hintsAtPart5[i-645]?.getD [] else (if i < 685 then hintsAtPart6[i-665]?.getD [] else hintsAtPart7[i-685]?.getD [])) else (if i < 725 then hintsAtPart8[i-705]?.getD [] else (if i < 745 then hintsAtPart9[i-725]?.getD [] else hintsAtPart10[i-745]?.getD []))))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (545+i)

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
theorem allSeedsChunk544 : (List.range' 544 1).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 545) : testSeed i = true := by
  have partition : List.range 545 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 1) := by decide +kernel
  have all : (List.range 545).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544]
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
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 216) : testRup i = true := by
  have partition : List.range 216 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 12) ++ (List.range' 156 12) ++ (List.range' 168 12) ++ (List.range' 180 12) ++ (List.range' 192 12) ++ (List.range' 204 12) := by decide +kernel
  have all : (List.range 216).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144, allRupChunk156, allRupChunk168, allRupChunk180, allRupChunk192, allRupChunk204]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 545 760 allSeeds
  · intro j lo hi
    have check := allRup (j-545) (by omega)
    have e : 545+(j-545) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29938_aux

theorem PEqualNP.Outside.L_lib_29938 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 13], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [3, 4], [5, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29938_aux.verified M hM
