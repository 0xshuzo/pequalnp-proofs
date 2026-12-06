import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29932_aux
def base : List (List ℕ) := [[1, 7], [3, 10], [0, 14], [4, 11], [5, 12], [2, 6], [0, 2], [1, 9], [1, 3], [3, 8], [3, 4], [4, 5], [5, 13], [5, 6], [0, 1]]
def n : ℕ := 15
def s : ℕ := 2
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
  [5, 17],
  [5, 19],
  [7, 21],
  [11, 17],
  [11, 19],
  [11, 21],
  [17, 21],
  [17, 29],
  [19, 21],
  [19, 29],
  [21, 23],
  [31, 35],
  [31, 39],
  [31, 41],
  [31, 45],
  [31, 47],
  [31, 49],
  [31, 53],
  [31, 55],
  [31, 57]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [31, 59],
  [35, 39],
  [35, 41],
  [35, 43],
  [35, 45],
  [35, 49],
  [35, 53],
  [35, 57],
  [39, 41],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 53],
  [39, 55],
  [39, 59],
  [41, 43],
  [41, 45],
  [41, 49],
  [41, 53]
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
  [45, 59],
  [47, 49],
  [47, 55],
  [47, 57],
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
  [57, 59],
  [91, 93],
  [91, 95],
  [91, 101],
  [91, 111],
  [91, 119],
  [93, 103],
  [93, 105],
  [93, 107],
  [93, 109],
  [93, 115],
  [93, 117],
  [95, 103],
  [95, 105],
  [95, 107]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [95, 109],
  [95, 115],
  [95, 117],
  [101, 103],
  [101, 105],
  [101, 107],
  [101, 109],
  [101, 115],
  [101, 117],
  [103, 111],
  [103, 119],
  [105, 111],
  [105, 119],
  [107, 111],
  [107, 119],
  [109, 111],
  [109, 119],
  [111, 115],
  [111, 117],
  [115, 119]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [117, 119],
  [121, 123],
  [121, 125],
  [121, 127],
  [121, 137],
  [121, 139],
  [121, 141],
  [121, 143],
  [121, 149],
  [123, 127],
  [123, 133],
  [123, 135],
  [123, 137],
  [123, 139],
  [123, 143],
  [123, 147],
  [125, 127],
  [125, 133],
  [125, 135],
  [125, 137]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [125, 139],
  [125, 143],
  [125, 147],
  [127, 133],
  [127, 135],
  [127, 137],
  [127, 141],
  [127, 147],
  [127, 149],
  [133, 137],
  [133, 139],
  [133, 141],
  [133, 143],
  [133, 149],
  [135, 137],
  [135, 139],
  [135, 141],
  [135, 143],
  [135, 147],
  [135, 149]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [137, 139],
  [137, 141],
  [137, 143],
  [137, 147],
  [137, 149],
  [139, 141],
  [139, 147],
  [139, 149],
  [141, 143],
  [141, 147],
  [143, 147],
  [143, 149],
  [147, 149],
  [151, 153],
  [151, 159],
  [151, 171],
  [151, 175],
  [151, 177],
  [151, 179],
  [153, 157]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [153, 159],
  [153, 165],
  [153, 167],
  [153, 171],
  [153, 175],
  [153, 177],
  [153, 179],
  [157, 159],
  [157, 171],
  [157, 175],
  [157, 177],
  [157, 179],
  [159, 165],
  [159, 167],
  [159, 171],
  [159, 173],
  [159, 175],
  [159, 177],
  [159, 179],
  [165, 171]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [165, 175],
  [165, 177],
  [165, 179],
  [167, 171],
  [167, 175],
  [167, 177],
  [167, 179],
  [171, 175],
  [171, 177],
  [171, 179],
  [173, 175],
  [173, 177],
  [175, 177],
  [175, 179],
  [177, 179],
  [183, 187],
  [183, 191],
  [183, 195],
  [183, 203],
  [187, 189]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [187, 201],
  [187, 205],
  [187, 207],
  [187, 209],
  [189, 191],
  [189, 195],
  [189, 203],
  [191, 201],
  [191, 205],
  [191, 207],
  [191, 209],
  [195, 201],
  [195, 205],
  [195, 207],
  [195, 209],
  [201, 203],
  [203, 205],
  [203, 207],
  [203, 209],
  [205, 209]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [217, 219],
  [217, 221],
  [217, 223],
  [217, 227],
  [217, 231],
  [217, 233],
  [217, 235],
  [217, 237],
  [217, 239],
  [219, 221],
  [219, 227],
  [219, 231],
  [219, 233],
  [219, 239],
  [221, 223],
  [221, 227],
  [221, 231],
  [221, 233],
  [221, 235],
  [221, 237]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [221, 239],
  [223, 233],
  [227, 231],
  [227, 233],
  [227, 235],
  [227, 237],
  [227, 239],
  [231, 233],
  [231, 235],
  [231, 237],
  [231, 239],
  [233, 235],
  [233, 237],
  [233, 239],
  [235, 239],
  [237, 239],
  [241, 245],
  [241, 269],
  [245, 249],
  [245, 251]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [245, 253],
  [245, 255],
  [245, 259],
  [245, 261],
  [245, 263],
  [245, 265],
  [245, 267],
  [249, 267],
  [249, 269],
  [251, 261],
  [251, 263],
  [251, 267],
  [251, 269],
  [253, 269],
  [259, 269],
  [261, 263],
  [261, 267],
  [261, 269],
  [263, 267],
  [263, 269]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [265, 269],
  [267, 269],
  [301, 305],
  [301, 311],
  [301, 315],
  [301, 317],
  [301, 319],
  [301, 323],
  [301, 325],
  [301, 327],
  [301, 329],
  [305, 313],
  [305, 315],
  [305, 319],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 327],
  [313, 315]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [313, 317],
  [313, 319],
  [313, 323],
  [313, 325],
  [313, 327],
  [313, 329],
  [315, 317],
  [315, 319],
  [315, 323],
  [315, 325],
  [315, 327],
  [315, 329],
  [317, 325],
  [317, 327],
  [319, 323],
  [319, 325],
  [319, 327],
  [319, 329],
  [323, 325],
  [323, 327]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [325, 327],
  [331, 333],
  [331, 335],
  [331, 347],
  [331, 351],
  [331, 359],
  [333, 335],
  [333, 343],
  [333, 345],
  [333, 347],
  [333, 349],
  [333, 351],
  [333, 355],
  [333, 357],
  [335, 343],
  [335, 345],
  [335, 347],
  [335, 349],
  [335, 351],
  [335, 355]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [335, 357],
  [343, 347],
  [343, 351],
  [343, 359],
  [345, 347],
  [345, 351],
  [345, 359],
  [347, 349],
  [347, 351],
  [347, 355],
  [347, 357],
  [347, 359],
  [349, 351],
  [349, 359],
  [351, 355],
  [351, 357],
  [351, 359],
  [355, 359],
  [357, 359],
  [361, 363]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [361, 365],
  [361, 367],
  [361, 377],
  [361, 379],
  [361, 381],
  [361, 383],
  [361, 389],
  [363, 367],
  [363, 373],
  [363, 375],
  [363, 379],
  [363, 383],
  [365, 367],
  [365, 373],
  [365, 375],
  [365, 379],
  [365, 383],
  [367, 373],
  [367, 375],
  [367, 381]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [367, 389],
  [373, 377],
  [373, 379],
  [373, 381],
  [373, 383],
  [373, 389],
  [375, 377],
  [375, 379],
  [375, 381],
  [375, 383],
  [375, 389],
  [377, 379],
  [379, 381],
  [379, 389],
  [381, 383],
  [383, 389],
  [391, 393],
  [391, 395],
  [391, 397],
  [391, 405]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [391, 407],
  [391, 409],
  [391, 411],
  [391, 413],
  [391, 419],
  [393, 397],
  [393, 405],
  [393, 407],
  [393, 409],
  [393, 413],
  [395, 397],
  [395, 405],
  [395, 407],
  [395, 409],
  [395, 413],
  [397, 411],
  [397, 419],
  [405, 407],
  [405, 411],
  [405, 413]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [405, 419],
  [407, 411],
  [407, 419],
  [409, 411],
  [409, 419],
  [411, 413],
  [413, 419],
  [425, 435],
  [425, 437],
  [425, 439],
  [427, 433],
  [427, 437],
  [429, 433],
  [429, 435],
  [429, 437],
  [429, 439],
  [429, 441],
  [431, 437],
  [433, 435],
  [433, 437]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [433, 439],
  [433, 441],
  [433, 443],
  [433, 445],
  [433, 447],
  [435, 437],
  [435, 441],
  [435, 445],
  [435, 447],
  [437, 439],
  [437, 441],
  [437, 443],
  [437, 445],
  [437, 447],
  [439, 441],
  [439, 445],
  [439, 447],
  [441, 445],
  [441, 447],
  [244, 248, 250, 260, 262, 268]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [152, 158, 166, 170, 174, 176, 178],
  [6, 10, 16, 18, 22, 150, 158, 170, 174, 176, 178],
  [38, 40, 44, 46, 48, 52, 54, 56, 150, 152, 178],
  [30, 38, 42, 44, 48, 54, 56],
  [16, 18, 30, 34, 38, 40, 42, 52, 54, 56, 58],
  [120, 126, 132, 134, 136, 138, 142, 146],
  [30, 38, 42, 44, 48, 56, 122, 124, 136, 142, 148],
  [360, 366, 372, 374, 378, 382],
  [316, 318, 322, 324, 360, 362, 364, 372, 374, 380, 388],
  [150, 152, 158, 164, 170, 174, 178, 366, 376, 378, 382],
  [150, 158, 164, 174, 176, 178, 216, 220, 226, 230, 232],
  [300, 312, 314, 318, 322, 324, 362, 364, 376, 380, 388],
  [300, 314, 318, 324, 326, 392, 394, 406, 410, 412, 418],
  [390, 396, 404, 406, 408, 412],
  [16, 18, 20, 300, 304, 310, 312, 322, 324, 326, 328],
  [186, 190, 194, 202, 208, 218, 222, 226, 230, 234, 236],
  [240, 244, 248, 250, 252, 260, 262, 264, 266, 424, 426, 428, 430, 432, 440, 442, 444, 446],
  [4, 10, 20, 28, 300, 312, 316, 318, 322, 324, 326],
  [30, 38, 42, 44, 46, 48, 52, 56, 122, 124, 148],
  [120, 122, 124, 132, 134, 136, 140, 146, 148, 318, 322]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [300, 312, 314, 318, 324, 326],
  [394, 418, 426, 428, 434, 436, 438, 440, 442, 444, 446],
  [150, 152, 158, 166, 170, 174, 176, 424, 428, 432, 436, 440, 444, 446],
  [152, 158, 170, 174, 176, 178],
  [90, 102, 104, 106, 108, 114, 116, 244, 250, 260, 268],
  [244, 250, 262, 268],
  [92, 94, 100, 110, 118],
  [4, 28, 30, 38, 40, 42, 46, 48, 52, 54, 56],
  [122, 124, 140, 148, 300, 312, 314, 316, 318, 322, 326],
  [150, 164, 166, 178, 216, 218, 220, 230, 232, 234, 236, 248, 250, 258, 260, 262, 264, 266],
  [120, 124, 132, 134, 146, 216, 218, 226, 230, 232, 238],
  [150, 164, 178, 216, 218, 220, 226, 230, 232, 234, 236],
  [216, 218, 226, 230, 232, 234, 236, 390, 394, 404, 418],
  [34, 40, 52, 58, 428, 432, 434, 436, 438, 444, 446],
  [304, 310, 322, 324, 326, 328, 432, 434, 436, 438, 440],
  [126, 136, 138, 142, 146, 150, 152, 158, 164, 170, 178],
  [150, 158, 164, 170, 174, 176, 178, 216, 220, 226, 232],
  [240, 248, 252, 254, 258, 260, 264, 266, 426, 428, 432, 434, 438, 440, 444, 446],
  [314, 316, 318, 322, 324, 326, 390, 392, 394, 410, 418],
  [30, 40, 44, 46, 48, 52, 152, 158, 174, 176, 178]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [120, 126, 132, 134, 138, 142, 146],
  [126, 134, 136, 138, 142, 150, 152, 158, 170, 176, 178],
  [30, 34, 38, 40, 42, 44, 52, 54, 56, 226, 238],
  [244, 260, 262, 268, 330, 342, 344, 346, 348, 354, 356],
  [330, 332, 334, 342, 350, 354, 356, 358],
  [190, 194, 202, 216, 218, 222, 226, 230, 234, 236, 238],
  [216, 226, 232, 238, 330, 334, 342, 344, 350, 354, 356],
  [182, 188, 200, 204, 206, 208, 396, 404, 406, 408, 412],
  [226, 230, 300, 304, 310, 312, 314, 322, 324, 326, 328],
  [44, 46, 48, 52, 330, 332, 334, 342, 354, 356, 358],
  [186, 190, 194, 202, 218, 222, 226, 230, 234, 236, 238],
  [150, 152, 164, 170, 174, 176, 178, 310, 316, 318, 322],
  [332, 334, 350, 354, 358],
  [332, 334, 346, 350, 358],
  [30, 34, 42, 44, 52, 58, 150, 156, 164, 170, 172, 178, 218, 220, 226, 234, 236, 332, 346, 348, 354, 356],
  [301, 322, 324, 326, 328, 432, 434, 436, 438, 440],
  [187, 200, 204, 206, 208, 396, 404, 406, 408, 412],
  [183, 186, 202, 208, 218, 222, 226, 230, 234, 236],
  [200, 202, 208, 218, 222, 226, 230, 234, 236, 204, 206, 396, 404, 406, 408, 412],
  [202, 204, 218, 222, 226, 230, 234, 236, 208, 206, 396, 404, 406, 408, 412]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [204, 206, 208, 396, 404, 406, 408, 412, 218, 222, 226, 230, 234, 236],
  [205, 218, 236, 222, 226, 230, 234],
  [208, 218, 222, 226, 230, 234, 236, 396, 404, 406, 408, 412],
  [226, 230, 234, 236, 238, 396, 404, 406, 408, 412, 232, 330, 334, 342, 344, 350, 354, 356],
  [123],
  [389],
  [433, 426, 418, 434, 436, 438, 440, 394, 442],
  [315, 432, 310, 322, 434, 436, 438, 440],
  [149],
  [141],
  [139, 134, 132, 120, 146, 318, 322],
  [134, 132, 120, 146, 318, 322, 142],
  [419],
  [300, 392, 326, 124, 318, 322, 406, 314, 394, 410, 412],
  [434, 440, 436, 438, 394, 322, 328, 310, 326, 304, 324],
  [179, 424, 428, 446, 444, 432, 436, 440],
  [91],
  [263, 106, 102, 114, 116, 104, 108],
  [301, 434, 432, 326, 324, 322, 436, 438, 440],
  [315, 434, 322, 432, 436, 438, 440]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [434, 438, 432, 326, 324, 436, 322, 440, 318],
  [435, 179],
  [179, 324, 436, 440, 326, 432, 322, 318],
  [411],
  [393],
  [394, 318, 326, 314, 324, 390, 406, 412],
  [395],
  [135, 170, 164, 178, 158, 150, 152],
  [356, 344, 342, 350, 354, 226, 232, 216, 238, 334],
  [357],
  [226, 304, 342, 334, 350, 354, 344, 330, 300, 310, 324, 314, 322, 312, 326, 328],
  [267],
  [167],
  [245, 164, 230, 232, 178, 236, 218, 234, 216, 220, 150],
  [262, 250, 230, 232, 178, 164, 218, 234, 216, 220, 150, 236],
  [111, 263],
  [109],
  [119, 263],
  [107],
  [93, 263]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [105],
  [95, 263],
  [263],
  [343],
  [237, 232, 350, 354, 216, 344, 334],
  [151],
  [345],
  [226, 232, 164, 236, 178, 216, 350, 354, 334],
  [232, 216, 346, 348, 354, 164, 178, 236, 330, 350, 334],
  [251, 330, 346, 348, 354],
  [319, 300, 350, 354, 330, 226, 334, 324, 314, 322, 326],
  [209, 230, 238, 218, 216, 226, 234, 236, 222],
  [391, 218, 236, 226, 234, 230, 222, 208],
  [142, 136, 146, 322, 178, 164, 170, 138, 152, 158, 318],
  [379, 322, 318, 316, 324],
  [375, 378, 152, 158, 170, 174, 178],
  [367, 322, 318, 316, 324],
  [361, 378, 152, 158, 170, 174, 178, 366],
  [383, 322, 318, 316, 324],
  [327, 174, 152, 158, 170, 178]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [378, 366, 382, 178, 152, 158, 170, 174],
  [324, 318, 322, 379],
  [331],
  [333, 251],
  [350, 334, 354, 178, 164, 319, 322],
  [227, 250, 178, 164],
  [19, 30, 38, 40, 42, 46, 48, 52, 54, 56],
  [43, 152, 178],
  [157],
  [57, 30, 44, 52, 42, 164, 170, 172, 178, 218, 220, 234, 236, 332, 346, 348, 354],
  [35, 56, 44, 46, 52, 54, 152, 178],
  [30, 172, 44, 46, 52, 152, 178, 42, 164, 170, 54, 218, 220, 234, 236, 332, 346, 348, 354],
  [31, 52, 44, 46, 54, 152, 178],
  [349],
  [347],
  [237, 350, 354, 334],
  [319, 230, 226],
  [324, 322, 178, 152, 158, 170, 174, 318, 378, 406, 390, 412],
  [314, 326, 318, 124, 406, 412, 390],
  [137, 230, 226, 216, 238, 218, 232]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [133, 176, 170, 152, 136, 178, 158, 134],
  [138, 142, 170, 152, 136, 176, 158, 178, 134, 322, 164, 318],
  [139, 322, 318],
  [143, 146, 226, 216, 238, 218, 134, 124, 232, 230],
  [159, 322, 318, 316, 310],
  [315, 124, 216, 238, 218, 226, 232, 230, 170, 152, 178, 164, 390, 412, 406],
  [124, 238, 216, 226, 218, 232, 230, 170, 152, 178, 164, 390, 412, 406],
  [125],
  [137],
  [355],
  [323],
  [301, 159],
  [311],
  [324, 326, 300, 318, 314],
  [326, 314, 318, 300],
  [216, 218, 404, 396, 406, 408, 412, 164, 334, 350, 178],
  [217, 350, 404, 406, 408, 412, 396, 334],
  [350, 334, 396, 406, 408, 412, 164, 404, 178],
  [233, 396, 404, 412, 408, 406],
  [373, 314, 318, 300]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [363],
  [375, 314, 318, 300],
  [314, 300, 318, 372],
  [17, 300, 312, 316, 318, 324, 326],
  [351, 44, 48, 52, 46],
  [432, 436, 58, 34, 52, 40, 324, 179, 326, 318],
  [436, 58, 34, 52, 40, 324, 179, 326, 318],
  [245, 438, 434, 440, 426, 432, 428, 444, 446],
  [437],
  [300, 318, 314],
  [165],
  [47],
  [153, 232, 220, 216],
  [45],
  [315, 152, 178, 170],
  [334, 218, 350, 178, 314, 324],
  [301, 218, 178, 158, 170, 152, 220, 52, 236, 30, 332, 54, 324],
  [218, 236, 178, 170, 220, 152, 52, 158, 30, 54, 324, 350],
  [318, 158, 178, 170, 152, 324],
  [158, 324, 170, 220, 152, 52, 30, 54, 178, 350]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [159, 152, 220, 178, 52, 170, 30, 54, 350],
  [152, 220, 170, 52, 30, 54, 178, 350],
  [231, 153],
  [143, 318],
  [18, 16, 178, 176, 170, 174, 158, 300, 304, 312, 324, 326, 328],
  [300, 318, 178, 176, 170, 174, 158],
  [220, 30, 170, 52, 178, 54, 350],
  [221, 170, 178],
  [170, 178, 54, 52, 350],
  [178, 52, 54, 48],
  [59],
  [35],
  [327],
  [41],
  [325],
  [48, 38, 52, 178],
  [239, 178],
  [38, 52, 178],
  [52, 318],
  [318]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [53],
  [440, 152, 176, 170, 158, 174, 434],
  [179],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 340 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))))) else (if i < 500 then (if i < 420 then (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []))) else (if i < 580 then (if i < 540 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])) else (if i < 620 then (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD []) else (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 8),
  (1, 0, 2, 9),
  (1, 0, 3, 10),
  (1, 0, 5, 8),
  (1, 0, 5, 9),
  (1, 0, 5, 10),
  (1, 0, 8, 10),
  (1, 0, 8, 14),
  (1, 0, 9, 10),
  (1, 0, 9, 14),
  (1, 0, 10, 11),
  (1, 1, 0, 2),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 0, 14),
  (1, 1, 2, 4),
  (1, 1, 2, 5),
  (1, 1, 2, 6),
  (1, 1, 2, 7),
  (1, 1, 2, 9),
  (1, 1, 2, 11),
  (1, 1, 2, 13),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 14),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 9),
  (1, 1, 5, 11)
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
  (1, 1, 7, 14),
  (1, 1, 8, 9),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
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
  (1, 1, 13, 14),
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 5),
  (1, 3, 0, 10),
  (1, 3, 0, 14),
  (1, 3, 1, 6),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 2, 9),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 6, 10),
  (1, 3, 6, 14),
  (1, 3, 7, 10),
  (1, 3, 7, 14),
  (1, 3, 8, 10),
  (1, 3, 8, 14),
  (1, 3, 9, 10),
  (1, 3, 9, 14),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 12, 14)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 13, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 3),
  (1, 4, 0, 8),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 11),
  (1, 4, 0, 14),
  (1, 4, 1, 3),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 13),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 7),
  (1, 4, 2, 8)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 2, 9),
  (1, 4, 2, 11),
  (1, 4, 2, 13),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 10),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 14),
  (1, 4, 7, 8),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 13),
  (1, 4, 7, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 9, 14),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 13, 14),
  (1, 5, 0, 1),
  (1, 5, 0, 4),
  (1, 5, 0, 10),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 1, 3)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 10),
  (1, 5, 1, 12),
  (1, 5, 1, 13),
  (1, 5, 1, 14),
  (1, 5, 3, 4),
  (1, 5, 3, 10),
  (1, 5, 3, 12),
  (1, 5, 3, 13),
  (1, 5, 3, 14),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 7, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 7, 12),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 8, 10),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 5, 13, 14),
  (1, 6, 1, 3),
  (1, 6, 1, 5),
  (1, 6, 1, 7),
  (1, 6, 1, 11),
  (1, 6, 3, 4)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 3, 10),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 4, 5),
  (1, 6, 4, 7),
  (1, 6, 4, 11),
  (1, 6, 5, 10),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 7, 10),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 7, 14),
  (1, 6, 10, 11),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 6, 12, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 3, 4),
  (1, 7, 3, 5),
  (1, 7, 3, 6),
  (1, 7, 3, 8),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 3, 14),
  (1, 7, 4, 5),
  (1, 7, 4, 8),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 14),
  (1, 7, 5, 6),
  (1, 7, 5, 8),
  (1, 7, 5, 10),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 5, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 5, 14),
  (1, 7, 6, 11),
  (1, 7, 8, 10),
  (1, 7, 8, 11),
  (1, 7, 8, 12),
  (1, 7, 8, 13),
  (1, 7, 8, 14),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 14),
  (1, 7, 12, 14),
  (1, 7, 13, 14),
  (1, 8, 0, 2),
  (1, 8, 0, 14),
  (1, 8, 2, 4),
  (1, 8, 2, 5)
]

def keysAtPart13 : Array (Key) := #[
  (1, 8, 2, 6),
  (1, 8, 2, 7),
  (1, 8, 2, 9),
  (1, 8, 2, 10),
  (1, 8, 2, 11),
  (1, 8, 2, 12),
  (1, 8, 2, 13),
  (1, 8, 4, 13),
  (1, 8, 4, 14),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 6, 14),
  (1, 8, 9, 14),
  (1, 8, 10, 11),
  (1, 8, 10, 13),
  (1, 8, 10, 14),
  (1, 8, 11, 13),
  (1, 8, 11, 14)
]

def keysAtPart14 : Array (Key) := #[
  (1, 8, 12, 14),
  (1, 8, 13, 14),
  (1, 10, 0, 2),
  (1, 10, 0, 5),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 14),
  (1, 10, 2, 6),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 13),
  (1, 10, 6, 7)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 6, 8),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 11, 12),
  (1, 10, 11, 13)
]

def keysAtPart16 : Array (Key) := #[
  (1, 10, 12, 13),
  (1, 11, 0, 1),
  (1, 11, 0, 2),
  (1, 11, 0, 8),
  (1, 11, 0, 10),
  (1, 11, 0, 14),
  (1, 11, 1, 2),
  (1, 11, 1, 6),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 9),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 2, 6),
  (1, 11, 2, 7),
  (1, 11, 2, 8),
  (1, 11, 2, 9),
  (1, 11, 2, 10),
  (1, 11, 2, 12)
]

def keysAtPart17 : Array (Key) := #[
  (1, 11, 2, 13),
  (1, 11, 6, 8),
  (1, 11, 6, 10),
  (1, 11, 6, 14),
  (1, 11, 7, 8),
  (1, 11, 7, 10),
  (1, 11, 7, 14),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 9, 10),
  (1, 11, 9, 14),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 11, 12, 14),
  (1, 11, 13, 14),
  (1, 12, 0, 1)
]

def keysAtPart18 : Array (Key) := #[
  (1, 12, 0, 2),
  (1, 12, 0, 3),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 0, 10),
  (1, 12, 0, 11),
  (1, 12, 0, 14),
  (1, 12, 1, 3),
  (1, 12, 1, 6),
  (1, 12, 1, 7),
  (1, 12, 1, 9),
  (1, 12, 1, 11),
  (1, 12, 2, 3),
  (1, 12, 2, 6),
  (1, 12, 2, 7),
  (1, 12, 2, 9),
  (1, 12, 2, 11),
  (1, 12, 3, 6),
  (1, 12, 3, 7),
  (1, 12, 3, 10)
]

def keysAtPart19 : Array (Key) := #[
  (1, 12, 3, 14),
  (1, 12, 6, 8),
  (1, 12, 6, 9),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 14),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 14),
  (1, 12, 8, 9),
  (1, 12, 9, 10),
  (1, 12, 9, 14),
  (1, 12, 10, 11),
  (1, 12, 11, 14),
  (1, 13, 0, 1),
  (1, 13, 0, 2),
  (1, 13, 0, 3),
  (1, 13, 0, 7)
]

def keysAtPart20 : Array (Key) := #[
  (1, 13, 0, 8),
  (1, 13, 0, 9),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 0, 14),
  (1, 13, 1, 3),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 11),
  (1, 13, 2, 3),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 11),
  (1, 13, 3, 10),
  (1, 13, 3, 14),
  (1, 13, 7, 8),
  (1, 13, 7, 10),
  (1, 13, 7, 11)
]

def keysAtPart21 : Array (Key) := #[
  (1, 13, 7, 14),
  (1, 13, 8, 10),
  (1, 13, 8, 14),
  (1, 13, 9, 10),
  (1, 13, 9, 14),
  (1, 13, 10, 11),
  (1, 13, 11, 14),
  (1, 14, 2, 7),
  (1, 14, 2, 8),
  (1, 14, 2, 9),
  (1, 14, 3, 6),
  (1, 14, 3, 8),
  (1, 14, 4, 6),
  (1, 14, 4, 7),
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 4, 10),
  (1, 14, 5, 8),
  (1, 14, 6, 7),
  (1, 14, 6, 8)
]

def keysAtPart22 : Array (Key) := #[
  (1, 14, 6, 9),
  (1, 14, 6, 10),
  (1, 14, 6, 11),
  (1, 14, 6, 12),
  (1, 14, 6, 13),
  (1, 14, 7, 8),
  (1, 14, 7, 10),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 13),
  (1, 14, 9, 10),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (2, 19518, 0, 0)
]

def keysAtPart23 : Array (Key) := #[
  (2, 30038, 0, 0),
  (2, 29781, 0, 0),
  (2, 16455, 0, 0),
  (2, 18726, 0, 0),
  (2, 31869, 0, 0),
  (2, 17430, 0, 0),
  (2, 22822, 0, 0),
  (2, 21782, 0, 0),
  (2, 25831, 0, 0),
  (2, 21719, 0, 0),
  (2, 28885, 0, 0),
  (2, 25894, 0, 0),
  (2, 19814, 0, 0),
  (2, 29718, 0, 0),
  (2, 30845, 0, 0),
  (2, 18605, 0, 0),
  (2, 15487, 0, 0),
  (2, 17574, 0, 0),
  (2, 20518, 0, 0),
  (2, 30183, 0, 0)
]

def keysAtPart24 : Array (Key) := #[
  (2, 19750, 0, 0),
  (2, 16484, 0, 0),
  (2, 13655, 0, 0),
  (2, 29782, 0, 0),
  (2, 17454, 0, 0),
  (2, 18478, 0, 0),
  (2, 19510, 0, 0),
  (2, 16518, 0, 0),
  (2, 21542, 0, 0),
  (2, 16837, 0, 0),
  (2, 12517, 0, 0),
  (2, 16581, 0, 0),
  (2, 16613, 0, 0),
  (2, 19500, 0, 0),
  (2, 30780, 0, 0),
  (2, 17623, 0, 0),
  (2, 29909, 0, 0),
  (2, 18724, 0, 0),
  (2, 17511, 0, 0),
  (2, 28758, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 17686, 0, 0),
  (2, 25687, 0, 0),
  (2, 15613, 0, 0),
  (2, 19470, 0, 0),
  (2, 29815, 0, 0),
  (2, 2213, 0, 0),
  (2, 13557, 0, 0),
  (2, 29719, 0, 0),
  (2, 30973, 0, 0),
  (2, 28791, 0, 0),
  (2, 2221, 0, 0),
  (2, 29895, 0, 0),
  (2, 21558, 0, 0),
  (2, 17718, 0, 0),
  (2, 19661, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 380 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))) else (if i < 440 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(282, 305), (283, 311), (494, 0)],
  [(195, 183), (199, 189), (507, 0)],
  [(196, 191), (197, 195), (475, 0)],
  [(516, 187), (517, 183), (507, 188), (204, 191), (205, 195), (475, 0)],
  [(518, 200), (200, 187), (207, 191), (211, 195), (475, 0)],
  [(519, 202), (198, 183), (206, 189), (215, 201), (507, 0)],
  [(201, 187), (208, 191), (212, 195), (216, 203), (219, 209), (475, 0)],
  [(521, 205), (520, 206), (202, 187), (209, 191), (213, 195), (217, 203), (475, 0)],
  [(506, 216), (220, 219), (222, 223), (522, 208), (203, 187), (210, 191), (214, 195), (218, 203), (510, 0)],
  [(101, 121), (109, 127), (110, 133), (111, 135), (112, 137), (113, 139), (114, 143), (115, 147), (465, 0)],
  [(366, 361), (380, 367), (385, 373), (390, 375), (393, 379), (395, 383), (467, 0)],
  [(432, 429), (443, 445), (444, 447), (481, 0)],
  [(292, 305), (309, 325), (310, 327), (311, 329), (494, 0)],
  [(108, 121), (128, 127), (133, 133), (139, 135), (144, 137), (147, 139), (151, 143), (152, 147), (465, 0)],
  [(106, 121), (126, 127), (131, 133), (136, 135), (141, 137), (145, 139), (148, 143), (149, 147), (465, 0)],
  [(524, 123), (528, 149), (529, 141), (120, 125), (140, 137), (479, 0)],
  [(524, 123), (528, 149), (529, 141), (530, 139), (500, 126), (116, 125), (125, 137), (479, 0)],
  [(404, 391), (416, 397), (420, 405), (422, 407), (424, 409), (426, 413), (473, 0)],
  [(524, 123), (528, 149), (529, 141), (532, 419), (472, 324), (303, 313), (312, 317), (488, 0)],
  [(532, 419), (494, 432), (430, 427), (442, 443), (526, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(158, 151), (166, 153), (178, 159), (186, 167), (189, 171), (193, 175), (194, 177), (482, 0)],
  [(66, 93), (67, 95), (68, 101), (69, 111), (70, 119), (486, 0)],
  [(536, 91), (264, 245), (270, 251), (275, 261), (279, 269), (484, 0)],
  [(290, 329), (515, 0)],
  [(295, 311), (527, 0)],
  [(538, 301), (539, 315), (480, 312), (291, 305), (294, 311), (305, 329), (494, 0)],
  [(427, 425), (433, 429), (438, 433), (445, 437), (446, 441), (447, 445), (448, 447), (535, 0)],
  [(158, 151), (166, 153), (178, 159), (186, 167), (189, 171), (193, 175), (194, 177), (541, 435), (540, 438), (429, 425), (435, 429), (455, 445), (456, 447), (482, 0)],
  [(402, 391), (415, 397), (418, 405), (421, 407), (423, 409), (425, 413), (473, 0)],
  [(396, 391), (405, 397), (406, 405), (407, 407), (408, 409), (409, 413), (473, 0)],
  [(532, 419), (543, 411), (544, 393), (472, 300), (285, 317), (287, 323), (498, 0)],
  [(397, 391), (410, 397), (411, 405), (412, 407), (413, 409), (414, 413), (473, 0)],
  [(124, 127), (134, 137), (135, 139), (137, 143), (138, 147), (495, 0)],
  [(506, 330), (321, 333), (325, 359), (512, 0)],
  [(333, 333), (340, 335), (350, 347), (355, 351), (358, 359), (513, 0)],
  [(549, 357), (508, 230), (224, 217), (247, 233), (250, 239), (506, 0)],
  [(266, 245), (267, 249), (271, 251), (276, 261), (278, 263), (281, 269), (459, 0)],
  [(162, 153), (173, 159), (183, 171), (184, 175), (185, 177), (186, 179), (483, 0)],
  [(551, 267), (552, 167), (258, 249), (259, 251), (262, 259), (263, 261), (264, 263), (265, 265), (489, 0)],
  [(551, 267), (552, 167), (553, 245), (485, 268), (268, 249), (274, 259), (277, 261), (280, 265), (489, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(89, 103), (91, 105), (93, 107), (95, 109), (97, 115), (98, 117), (537, 0)],
  [(74, 93), (80, 95), (86, 101), (95, 111), (96, 119), (486, 0)],
  [(556, 109), (90, 103), (92, 105), (94, 107), (99, 115), (100, 117), (537, 0)],
  [(73, 93), (79, 95), (85, 101), (93, 111), (94, 119), (486, 0)],
  [(556, 109), (558, 107), (71, 103), (72, 105), (75, 115), (76, 117), (537, 0)],
  [(72, 93), (78, 95), (84, 101), (91, 111), (92, 119), (486, 0)],
  [(556, 109), (558, 107), (560, 105), (77, 103), (81, 115), (82, 117), (537, 0)],
  [(536, 91), (556, 109), (558, 107), (560, 105), (264, 245), (270, 251), (275, 261), (279, 269), (555, 111), (557, 119), (559, 93), (561, 95), (486, 100), (83, 103), (87, 115), (88, 117), (484, 0)],
  [(327, 333), (334, 335), (341, 347), (342, 351), (343, 359), (513, 0)],
  [(549, 357), (563, 343), (245, 227), (255, 239), (548, 0)],
  [(552, 167), (153, 153), (154, 159), (155, 171), (156, 175), (157, 177), (158, 179), (460, 0)],
  [(328, 333), (335, 335), (344, 347), (345, 351), (346, 359), (513, 0)],
  [(549, 357), (563, 343), (565, 151), (566, 345), (548, 238), (233, 219), (240, 221), (250, 231), (254, 235), (491, 0)],
  [(549, 357), (562, 263), (563, 343), (565, 151), (566, 345), (567, 226), (230, 219), (235, 221), (242, 231), (244, 235), (553, 245), (554, 250), (269, 261), (272, 269), (503, 0)],
  [(549, 357), (562, 263), (563, 343), (566, 345), (259, 245), (269, 261), (272, 269), (503, 0)],
  [(563, 343), (566, 345), (293, 305), (297, 311), (301, 313), (317, 329), (550, 0)],
  [(210, 191), (214, 195), (218, 203), (505, 0)],
  [(398, 397), (399, 405), (400, 407), (401, 409), (403, 413), (522, 0)],
  [(565, 151), (495, 126), (547, 135), (103, 121), (123, 133), (531, 0)],
  [(525, 389), (363, 361), (370, 363), (375, 365), (382, 373), (387, 375), (392, 381), (468, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(565, 151), (378, 367), (386, 377), (389, 383), (483, 176), (469, 164), (181, 0)],
  [(525, 389), (361, 361), (367, 363), (372, 365), (377, 373), (378, 375), (379, 381), (468, 0)],
  [(565, 151), (362, 377), (365, 383), (483, 176), (469, 164), (181, 0)],
  [(525, 389), (365, 361), (371, 363), (376, 365), (384, 373), (389, 375), (394, 381), (468, 0)],
  [(565, 151), (313, 317), (316, 319), (319, 323), (320, 325), (483, 176), (574, 379), (576, 367), (578, 383), (181, 165), (575, 375), (577, 361), (469, 376), (467, 372), (381, 0)],
  [(565, 151), (483, 176), (575, 375), (577, 361), (181, 165), (467, 372), (469, 376), (381, 0)],
  [(525, 389), (370, 363), (375, 365), (391, 377), (392, 381), (574, 316), (285, 301), (300, 313), (306, 315), (471, 0)],
  [(321, 333), (322, 335), (323, 347), (324, 351), (325, 359), (513, 0)],
  [(582, 331), (329, 347), (330, 349), (332, 355), (569, 0)],
  [(549, 357), (562, 263), (563, 343), (565, 151), (566, 345), (582, 331), (286, 301), (307, 315), (315, 325), (316, 327), (570, 226), (223, 217), (230, 219), (235, 221), (242, 231), (243, 233), (244, 235), (245, 237), (553, 245), (554, 250), (269, 261), (272, 269), (583, 333), (504, 358), (351, 347), (353, 349), (503, 0)],
  [(562, 263), (565, 151), (223, 217), (230, 219), (235, 221), (242, 231), (243, 233), (244, 235), (245, 237), (554, 0)],
  [(1, 5), (9, 29), (487, 0)],
  [(565, 151), (29, 39), (36, 41), (41, 45), (42, 47), (43, 49), (44, 53), (45, 55), (46, 57), (462, 0)],
  [(552, 167), (159, 153), (167, 159), (168, 171), (169, 175), (170, 177), (171, 179), (460, 0)],
  [(549, 357), (565, 151), (582, 331), (588, 157), (27, 35), (65, 59), (569, 251), (514, 226), (585, 0)],
  [(565, 151), (21, 39), (22, 41), (25, 49), (462, 0)],
  [(549, 357), (565, 151), (582, 331), (588, 157), (589, 57), (569, 251), (590, 35), (585, 227), (514, 58), (35, 39), (60, 49), (463, 0)],
  [(565, 151), (12, 39), (13, 41), (16, 49), (19, 57), (462, 0)],
  [(330, 333), (337, 335), (347, 347), (352, 351), (353, 359), (513, 0)],
  [(549, 357), (563, 343), (582, 331), (329, 333), (336, 335), (348, 351), (349, 355), (351, 359), (504, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(566, 345), (227, 217), (252, 233), (564, 0)],
  [(286, 301), (293, 305), (297, 311), (301, 313), (307, 315), (314, 323), (315, 325), (316, 327), (317, 329), (508, 0)],
  [(546, 395), (579, 327), (545, 314), (306, 317), (576, 367), (578, 383), (580, 0)],
  [(543, 411), (544, 393), (546, 395), (545, 324), (288, 301), (318, 323), (533, 0)],
  [(104, 121), (119, 125), (129, 133), (134, 135), (143, 147), (490, 0)],
  [(565, 151), (123, 127), (130, 139), (132, 143), (501, 0)],
  [(565, 151), (573, 146), (501, 126), (127, 0)],
  [(105, 121), (130, 133), (135, 135), (146, 147), (530, 0)],
  [(107, 121), (132, 133), (490, 0)],
  [(565, 151), (160, 153), (172, 165), (174, 171), (176, 175), (177, 177), (178, 179), (511, 0)],
  [(565, 151), (295, 311), (306, 317), (307, 319), (308, 323), (309, 325), (599, 137), (602, 139), (604, 159), (574, 379), (547, 135), (597, 174), (192, 177), (601, 142), (150, 147), (603, 0)],
  [(565, 151), (596, 319), (599, 137), (605, 315), (598, 326), (298, 311), (313, 317), (319, 323), (602, 139), (604, 159), (547, 135), (579, 174), (192, 177), (601, 142), (150, 147), (603, 0)],
  [(102, 121), (116, 127), (117, 133), (118, 135), (119, 137), (120, 139), (121, 143), (122, 147), (465, 0)],
  [(104, 121), (125, 127), (129, 133), (134, 135), (140, 139), (142, 143), (143, 147), (500, 0)],
  [(594, 347), (332, 333), (339, 335), (354, 351), (357, 359), (513, 0)],
  [(287, 301), (302, 313), (308, 315), (314, 319), (318, 325), (319, 327), (480, 0)],
  [(610, 323), (283, 311), (285, 317), (286, 319), (604, 0)],
  [(524, 123), (528, 149), (529, 141), (607, 125), (610, 323), (283, 301), (294, 313), (295, 315), (296, 317), (297, 319), (298, 327), (488, 0)],
  [(532, 419), (543, 411), (544, 393), (546, 395), (610, 323), (480, 312), (300, 317), (498, 390), (400, 407), (403, 413), (472, 0)],
  [(524, 123), (528, 149), (529, 141), (607, 125), (610, 323), (613, 324), (303, 313), (312, 317), (488, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(582, 331), (593, 349), (594, 347), (609, 355), (569, 251), (595, 237), (585, 227), (568, 232), (241, 223), (247, 231), (251, 235), (253, 239), (522, 208), (571, 0)],
  [(549, 357), (563, 343), (566, 345), (582, 331), (609, 355), (223, 227), (224, 231), (225, 233), (226, 235), (227, 237), (228, 239), (523, 0)],
  [(582, 331), (593, 349), (594, 347), (609, 355), (616, 217), (595, 237), (615, 218), (568, 232), (232, 0)],
  [(225, 217), (232, 219), (241, 223), (243, 227), (247, 231), (251, 235), (252, 237), (253, 239), (522, 208), (571, 0)],
  [(525, 389), (610, 323), (368, 363), (373, 365), (381, 377), (383, 381), (614, 326), (304, 313), (320, 325), (471, 0)],
  [(359, 361), (367, 367), (368, 373), (369, 375), (370, 379), (371, 383), (467, 0)],
  [(525, 389), (610, 323), (620, 363), (374, 365), (386, 377), (388, 381), (614, 326), (304, 313), (320, 325), (471, 0)],
  [(525, 389), (610, 323), (620, 363), (614, 326), (621, 375), (304, 313), (313, 317), (320, 325), (574, 379), (576, 367), (578, 383), (467, 360), (360, 365), (362, 377), (364, 381), (471, 0)],
  [(610, 323), (0, 5), (3, 11), (6, 21), (7, 29), (477, 0)],
  [(549, 357), (563, 343), (582, 331), (609, 355), (331, 333), (338, 335), (356, 359), (509, 0)],
  [(610, 323), (541, 435), (542, 440), (436, 429), (454, 439), (457, 445), (458, 447), (493, 0)],
  [(532, 419), (546, 395), (541, 435), (625, 432), (430, 427), (440, 439), (441, 441), (442, 443), (526, 0)],
  [(551, 267), (256, 241), (258, 249), (260, 253), (261, 255), (262, 259), (263, 261), (265, 265), (497, 0)],
  [(551, 267), (562, 263), (582, 331), (593, 349), (594, 347), (609, 355), (428, 425), (431, 427), (434, 429), (437, 431), (439, 433), (445, 435), (449, 439), (450, 441), (451, 443), (452, 445), (453, 447), (569, 251), (627, 245), (485, 268), (257, 241), (268, 249), (273, 253), (277, 261), (280, 265), (476, 0)],
  [(619, 373), (622, 0)],
  [(552, 167), (161, 153), (172, 159), (179, 171), (180, 175), (181, 177), (182, 179), (460, 0)],
  [(15, 31), (31, 39), (42, 43), (48, 45), (54, 49), (55, 55), (56, 57), (463, 0)],
  [(565, 151), (582, 331), (593, 349), (594, 347), (609, 355), (630, 165), (160, 159), (163, 171), (164, 175), (165, 177), (166, 179), (569, 251), (496, 226), (585, 0)],
  [(631, 47), (14, 31), (24, 35), (30, 39), (37, 41), (41, 43), (49, 49), (50, 53), (51, 55), (52, 57), (53, 59), (586, 19), (464, 16), (0, 5), (7, 29), (487, 0)],
  [(524, 123), (528, 149), (529, 141), (565, 151), (607, 125), (608, 137), (610, 323), (612, 311), (630, 165), (306, 317), (307, 319), (309, 325), (602, 139), (604, 159), (574, 379), (576, 367), (578, 383), (547, 135), (580, 174), (192, 177), (600, 133), (601, 142), (107, 121), (150, 147), (479, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(532, 419), (543, 411), (544, 393), (546, 395), (609, 355), (610, 323), (630, 165), (584, 319), (629, 300), (285, 317), (289, 327), (498, 390), (398, 397), (399, 405), (400, 407), (401, 409), (403, 413), (617, 0)],
  [(532, 419), (543, 411), (544, 393), (546, 395), (565, 151), (582, 331), (593, 349), (594, 347), (607, 125), (608, 137), (609, 355), (610, 323), (630, 165), (631, 47), (633, 45), (284, 315), (285, 317), (286, 319), (289, 327), (587, 43), (569, 251), (547, 135), (574, 379), (576, 367), (578, 383), (602, 139), (498, 390), (585, 227), (580, 174), (398, 397), (399, 405), (400, 407), (401, 409), (403, 413), (190, 173), (192, 177), (618, 233), (591, 234), (601, 142), (226, 217), (248, 231), (254, 239), (150, 147), (603, 0)],
  [(552, 167), (582, 331), (593, 349), (594, 347), (609, 355), (630, 165), (631, 47), (633, 45), (587, 43), (634, 315), (569, 251), (635, 334), (585, 227), (326, 333), (636, 301), (629, 318), (596, 230), (248, 235), (591, 172), (190, 175), (191, 177), (460, 0)],
  [(524, 123), (528, 149), (529, 141), (565, 151), (607, 125), (608, 137), (610, 323), (630, 165), (634, 315), (581, 379), (602, 139), (547, 135), (629, 300), (285, 317), (576, 367), (578, 383), (580, 174), (192, 177), (600, 133), (601, 142), (107, 121), (150, 147), (479, 0)],
  [(582, 331), (593, 349), (594, 347), (609, 355), (610, 323), (612, 311), (630, 165), (634, 315), (638, 318), (569, 251), (286, 301), (293, 305), (301, 313), (316, 327), (317, 329), (585, 227), (508, 230), (231, 219), (249, 237), (637, 0)],
  [(582, 331), (593, 349), (594, 347), (609, 355), (610, 323), (630, 165), (631, 47), (633, 45), (175, 173), (611, 301), (587, 43), (634, 315), (569, 251), (629, 318), (585, 227), (584, 334), (596, 230), (326, 333), (231, 219), (248, 235), (249, 237), (591, 0)],
  [(634, 315), (640, 159), (639, 324), (288, 301), (315, 319), (629, 0)],
  [(224, 217), (236, 221), (247, 233), (632, 0)],
  [(524, 123), (528, 149), (529, 141), (607, 125), (608, 137), (610, 323), (107, 121), (132, 133), (137, 135), (150, 147), (479, 0)],
  [(565, 151), (610, 323), (612, 311), (474, 20), (2, 7), (5, 11), (10, 23), (461, 0)],
  [(610, 323), (629, 314), (292, 305), (299, 313), (306, 317), (309, 325), (310, 327), (311, 329), (623, 17), (644, 18), (1, 5), (4, 11), (8, 21), (9, 29), (477, 0)],
  [(532, 419), (543, 411), (544, 393), (546, 395), (565, 151), (582, 331), (593, 349), (594, 347), (609, 355), (610, 323), (630, 165), (641, 152), (569, 251), (160, 159), (164, 175), (165, 177), (642, 231), (585, 227), (596, 319), (645, 300), (284, 315), (285, 317), (288, 325), (289, 327), (498, 390), (398, 397), (399, 405), (400, 407), (401, 409), (403, 413), (618, 233), (470, 216), (220, 219), (222, 223), (226, 235), (227, 237), (228, 239), (522, 208), (203, 187), (210, 191), (214, 195), (218, 203), (510, 0)],
  [(532, 419), (546, 395), (607, 125), (630, 165), (221, 217), (229, 219), (234, 223), (235, 227), (236, 231), (237, 233), (238, 235), (239, 237), (240, 239), (596, 319), (571, 209), (572, 391), (492, 404), (417, 407), (419, 413), (606, 152), (160, 159), (164, 175), (165, 177), (645, 300), (284, 315), (289, 327), (598, 0)],
  [(532, 419), (543, 411), (544, 393), (546, 395), (565, 151), (582, 331), (593, 349), (594, 347), (609, 355), (610, 323), (630, 165), (631, 47), (633, 45), (647, 221), (569, 251), (646, 30), (585, 227), (592, 152), (160, 159), (164, 175), (165, 177), (642, 231), (596, 319), (645, 300), (284, 315), (285, 317), (288, 325), (289, 327), (498, 390), (398, 397), (399, 405), (400, 407), (401, 409), (403, 413), (618, 233), (470, 216), (220, 219), (222, 223), (226, 235), (227, 237), (228, 239), (522, 208), (203, 187), (210, 191), (214, 195), (218, 203), (510, 0)],
  [(631, 47), (633, 45), (624, 351), (648, 170), (163, 153), (174, 159), (187, 175), (188, 177), (587, 43), (592, 31), (499, 40), (28, 39), (40, 57), (463, 0)],
  [(524, 123), (528, 149), (607, 125), (631, 47), (633, 45), (20, 31), (35, 39), (47, 43), (60, 49), (63, 53), (65, 57), (478, 0)],
  [(524, 123), (528, 149), (607, 125), (631, 47), (633, 45), (11, 31), (21, 39), (23, 43), (25, 49), (26, 53), (27, 57), (478, 0)],
  [(289, 301), (310, 315), (316, 319), (629, 0)],
  [(524, 123), (528, 149), (607, 125), (631, 47), (633, 45), (13, 31), (28, 39), (36, 43), (38, 49), (39, 53), (40, 57), (478, 0)],
  [(652, 327), (288, 301), (309, 315), (315, 319), (614, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(524, 123), (528, 149), (607, 125), (631, 47), (633, 45), (649, 54), (18, 31), (45, 43), (64, 57), (478, 0)],
  [(565, 151), (630, 165), (228, 217), (233, 219), (240, 221), (246, 227), (250, 231), (253, 233), (254, 235), (255, 237), (491, 0)],
  [(582, 331), (593, 349), (594, 347), (609, 355), (630, 165), (633, 45), (651, 35), (653, 41), (655, 48), (656, 239), (569, 251), (16, 31), (43, 43), (58, 55), (59, 57), (585, 227), (502, 0)],
  [(628, 437), (650, 59), (651, 35), (652, 327), (653, 41), (654, 325), (626, 179), (657, 38), (32, 49), (34, 55), (649, 0)],
  [(524, 123), (528, 149), (607, 125), (608, 137), (633, 45), (643, 143), (658, 52), (17, 31), (33, 39), (44, 43), (57, 49), (62, 57), (466, 0)],
  [(633, 45), (17, 31), (33, 39), (44, 43), (57, 49), (61, 55), (62, 57), (463, 0)],
  [(546, 395), (552, 167), (565, 151), (610, 323), (612, 311), (628, 437), (652, 327), (654, 325), (659, 318), (293, 305), (317, 329), (534, 438), (429, 425), (435, 429), (440, 433), (455, 445), (456, 447), (482, 0)],
  [(628, 437), (650, 59), (651, 35), (653, 41), (660, 53), (166, 153), (178, 159), (189, 171), (193, 175), (194, 177), (541, 435), (661, 440), (436, 429), (441, 433), (454, 439), (457, 445), (458, 447), (493, 0)],
  [(660, 53), (662, 179), (657, 38), (32, 49), (34, 55), (649, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 595 then (if i < 555 then (if i < 535 then hintsAtPart0[i-515]?.getD [] else hintsAtPart1[i-535]?.getD []) else (if i < 575 then hintsAtPart2[i-555]?.getD [] else hintsAtPart3[i-575]?.getD [])) else (if i < 635 then (if i < 615 then hintsAtPart4[i-595]?.getD [] else hintsAtPart5[i-615]?.getD []) else (if i < 655 then hintsAtPart6[i-635]?.getD [] else hintsAtPart7[i-655]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (515+i)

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
theorem allSeedsChunk512 : (List.range' 512 3).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 515) : testSeed i = true := by
  have partition : List.range 515 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 3) := by decide +kernel
  have all : (List.range 515).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512]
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
theorem allRupChunk144 : (List.range' 144 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 149) : testRup i = true := by
  have partition : List.range 149 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 5) := by decide +kernel
  have all : (List.range 149).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 515 663 allSeeds
  · intro j lo hi
    have check := allRup (j-515) (by omega)
    have e : 515+(j-515) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29932_aux

theorem PEqualNP.Outside.L_lib_29932 :
    let N : List (List ℕ) := [[1, 7], [3, 10], [0, 14], [4, 11], [5, 12], [2, 6], [0, 2], [1, 9], [1, 3], [3, 8], [3, 4], [4, 5], [5, 13], [5, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29932_aux.verified M hM
