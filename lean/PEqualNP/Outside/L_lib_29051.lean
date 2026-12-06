import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29051_aux
def base : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6], [0, 1]]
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
  [31, 39],
  [31, 43],
  [31, 53],
  [31, 55],
  [31, 59],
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
  [41, 53],
  [41, 55],
  [41, 59],
  [43, 45],
  [43, 47]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [43, 49],
  [43, 53],
  [43, 55],
  [43, 57],
  [45, 53],
  [45, 55],
  [45, 59],
  [47, 53],
  [47, 55],
  [47, 59],
  [49, 53],
  [49, 55],
  [49, 59],
  [53, 55],
  [53, 57],
  [53, 59],
  [55, 57],
  [55, 59],
  [57, 59],
  [61, 63]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [61, 69],
  [61, 71],
  [61, 73],
  [61, 75],
  [61, 77],
  [61, 79],
  [61, 85],
  [61, 89],
  [63, 69],
  [63, 71],
  [63, 73],
  [63, 79],
  [63, 85],
  [63, 87],
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 79],
  [69, 85],
  [69, 87]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [71, 73],
  [71, 75],
  [71, 79],
  [71, 85],
  [71, 87],
  [71, 89],
  [73, 75],
  [73, 77],
  [73, 79],
  [73, 85],
  [73, 87],
  [75, 79],
  [75, 87],
  [77, 87],
  [79, 85],
  [79, 87],
  [79, 89],
  [85, 87],
  [87, 89],
  [121, 123]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [121, 127],
  [121, 133],
  [121, 135],
  [121, 149],
  [123, 127],
  [123, 133],
  [123, 135],
  [123, 139],
  [123, 147],
  [123, 149],
  [127, 133],
  [127, 135],
  [127, 141],
  [127, 147],
  [127, 149],
  [133, 135],
  [133, 139],
  [133, 147],
  [133, 149],
  [135, 137]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [135, 147],
  [135, 149],
  [139, 141],
  [139, 149],
  [147, 149],
  [183, 185],
  [183, 187],
  [183, 189],
  [183, 191],
  [183, 195],
  [183, 199],
  [183, 203],
  [183, 205],
  [183, 207],
  [185, 191],
  [185, 195],
  [185, 201],
  [185, 207],
  [187, 195],
  [187, 197]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [187, 199],
  [187, 201],
  [189, 191],
  [189, 195],
  [189, 201],
  [189, 207],
  [191, 195],
  [191, 197],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 205],
  [195, 199],
  [195, 203],
  [195, 205],
  [195, 207],
  [197, 201],
  [197, 207],
  [199, 201],
  [199, 207]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [201, 203],
  [201, 205],
  [201, 207],
  [203, 207],
  [205, 207],
  [277, 279],
  [277, 285],
  [277, 291],
  [277, 293],
  [277, 295],
  [279, 281],
  [279, 283],
  [279, 285],
  [279, 287],
  [279, 291],
  [279, 293],
  [279, 295],
  [279, 299],
  [281, 283],
  [281, 285]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [281, 291],
  [281, 293],
  [281, 295],
  [283, 285],
  [283, 287],
  [283, 291],
  [283, 293],
  [283, 295],
  [283, 297],
  [283, 299],
  [285, 291],
  [285, 293],
  [285, 295],
  [285, 299],
  [287, 291],
  [287, 293],
  [287, 295],
  [287, 299],
  [291, 293],
  [291, 295]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [291, 297],
  [291, 299],
  [293, 295],
  [293, 299],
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
  [303, 311],
  [303, 315],
  [303, 327]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [309, 311],
  [309, 315],
  [309, 327],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 323],
  [311, 325],
  [311, 327],
  [311, 329],
  [313, 327],
  [315, 319],
  [315, 323],
  [315, 325],
  [315, 327],
  [317, 327],
  [319, 327],
  [323, 327],
  [325, 327]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [327, 329],
  [331, 333],
  [331, 343],
  [331, 345],
  [331, 347],
  [331, 355],
  [331, 359],
  [333, 341],
  [333, 343],
  [333, 349],
  [333, 355],
  [333, 357],
  [341, 343],
  [341, 345],
  [341, 347],
  [341, 355],
  [341, 359],
  [343, 349],
  [343, 357],
  [345, 349]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [345, 357],
  [347, 349],
  [347, 357],
  [349, 355],
  [349, 359],
  [355, 357],
  [357, 359],
  [361, 363],
  [361, 365],
  [361, 367],
  [361, 375],
  [361, 377],
  [361, 379],
  [361, 381],
  [361, 387],
  [361, 389],
  [363, 365],
  [363, 367],
  [363, 377],
  [363, 379]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [363, 387],
  [363, 389],
  [365, 375],
  [365, 381],
  [365, 387],
  [365, 389],
  [367, 375],
  [367, 381],
  [367, 387],
  [367, 389],
  [375, 377],
  [375, 379],
  [375, 389],
  [377, 381],
  [377, 387],
  [377, 389],
  [379, 381],
  [379, 387],
  [379, 389],
  [381, 387]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [381, 389],
  [387, 389],
  [393, 397],
  [395, 397],
  [395, 401],
  [395, 409],
  [395, 419],
  [397, 399],
  [397, 401],
  [397, 405],
  [397, 407],
  [397, 409],
  [397, 411],
  [397, 413],
  [397, 415],
  [397, 419],
  [399, 401],
  [399, 409],
  [399, 419],
  [401, 407]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [401, 413],
  [401, 415],
  [407, 409],
  [407, 419],
  [409, 413],
  [409, 415],
  [413, 419],
  [415, 419],
  [425, 431],
  [425, 447],
  [427, 441],
  [429, 431],
  [429, 441],
  [429, 447],
  [431, 435],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 443],
  [431, 445]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [435, 437],
  [435, 439],
  [435, 441],
  [435, 447],
  [437, 439],
  [437, 441],
  [437, 447],
  [439, 441],
  [439, 447],
  [441, 443],
  [441, 445],
  [441, 447],
  [443, 447],
  [445, 447],
  [278, 282, 284, 286, 290, 292, 294, 298],
  [308, 310, 312, 316, 322, 324, 328, 434, 438, 440, 446],
  [300, 310, 314, 326],
  [308, 312, 316, 322, 324, 328, 430, 434, 438, 440, 446],
  [60, 68, 70, 78, 86, 282, 284, 286, 290, 294, 298],
  [120, 126, 132, 138, 146, 148, 278, 284, 286, 290, 292]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [38, 44, 48, 52, 120, 122, 126, 132, 136, 146, 148],
  [300, 308, 310, 318, 322, 326],
  [46, 48, 60, 62, 68, 70, 72, 74, 84, 86, 88],
  [30, 48, 56, 62, 68, 70, 72, 74, 76, 84, 88],
  [30, 38, 44, 46, 48, 52, 122, 126, 132, 146, 148],
  [308, 312, 318, 322, 324, 328, 430, 434, 436, 440, 446],
  [278, 284, 286, 290, 292, 294, 298, 360, 366, 378, 386],
  [300, 308, 314, 322, 324, 326, 362, 376, 378, 380, 388],
  [38, 42, 52, 54, 58, 426, 430, 434, 436, 438, 446],
  [30, 40, 46, 48, 56, 62, 68, 72, 74, 84, 88],
  [60, 68, 70, 72, 74, 78, 84, 86, 286, 290, 298],
  [276, 278, 280, 282, 286, 292, 294, 296, 298, 302, 308, 310, 312, 316, 322, 324, 326, 328],
  [278, 282, 290, 292, 294, 298],
  [60, 68, 70, 72, 78, 84, 86, 284, 286, 290, 298],
  [30, 40, 48, 52, 56, 332, 342, 344, 346, 354, 358],
  [308, 312, 314, 316, 322, 324, 328, 430, 438, 440, 446],
  [186, 190, 194, 198, 206, 278, 282, 286, 290, 292, 294],
  [186, 190, 198, 206, 278, 282, 284, 286, 290, 292, 294],
  [30, 38, 46, 48, 52, 54, 56, 362, 366, 374, 388],
  [30, 38, 44, 46, 48, 52, 56, 122, 126, 132, 148]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [278, 284, 286, 290, 292, 294, 360, 366, 378, 386, 388],
  [120, 122, 132, 134, 140, 146, 148, 308, 316, 318, 322],
  [182, 184, 188, 194, 196, 198, 200, 202, 204, 366, 386],
  [282, 284, 286, 290, 292, 294, 298, 330, 340, 348, 356],
  [70, 86, 392, 394, 398, 404, 406, 408, 410, 414, 418],
  [60, 70, 74, 78, 86, 278, 282, 286, 290, 294, 298],
  [182, 194, 200, 206, 308, 310, 312, 316, 318, 322, 324],
  [182, 190, 194, 200, 206, 308, 312, 316, 318, 322, 324],
  [120, 126, 132, 138, 146, 278, 284, 286, 290, 292, 298],
  [38, 42, 46, 48, 52, 54, 182, 186, 190, 194, 206],
  [60, 68, 70, 74, 76, 78, 84, 86, 282, 290, 298],
  [308, 310, 312, 316, 318, 322, 324, 326, 328, 434, 440],
  [120, 126, 134, 138, 146, 278, 282, 286, 290, 292, 298],
  [300, 308, 316, 322, 324, 362, 374, 378, 380, 386, 388],
  [38, 42, 44, 46, 54, 58, 60, 62, 70, 78, 86, 426, 430, 438, 442, 446],
  [366, 386, 388, 424, 428, 434, 436, 438, 440, 442, 444],
  [308, 316, 318, 322, 324, 360, 362, 374, 380, 386, 388],
  [300, 308, 312, 316, 322, 324, 394, 396, 398, 406, 412, 414],
  [30, 38, 44, 48, 52, 54, 56, 362, 366, 376, 388],
  [278, 284, 286, 290, 292, 294, 296, 298, 360, 366, 378, 396, 400, 408]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [182, 194, 196, 198, 200, 308, 310, 312, 322, 324, 326],
  [38, 42, 46, 52, 58, 120, 122, 126, 134, 138, 146, 426, 430, 434, 438, 444, 446],
  [42, 44, 46, 52, 54, 58, 330, 332, 340, 348, 356, 426, 428, 430, 438, 446],
  [276, 278, 282, 284, 286, 292, 294, 298, 302, 308, 312, 314, 316, 322, 324, 328],
  [184, 186, 188, 198, 202, 204, 300, 308, 318, 322, 324, 328, 362, 374, 376, 380, 386],
  [278, 284, 286, 290, 292, 294, 296, 360, 366, 378, 388, 396, 400, 408, 418],
  [284, 286, 290, 292, 298, 330, 340, 342, 348, 354, 356],
  [276, 280, 282, 286, 298, 302, 310, 312, 316, 328, 362, 364, 366, 376, 388],
  [392, 394, 398, 404, 406, 408, 410, 412, 414, 418],
  [309],
  [386, 388, 324, 316, 318, 322, 424, 428, 434, 436, 438, 440, 442, 444],
  [293, 388, 302, 310, 312, 316, 328, 362, 364, 366, 376],
  [279, 298, 282, 286, 302, 310, 312, 316, 328, 362, 364, 366, 376, 388],
  [281, 278, 286, 292, 298, 360, 366, 378, 396, 400, 408],
  [298, 282, 360, 366, 378, 396, 400, 408, 286, 302, 310, 312, 316, 328, 362, 364, 376, 388],
  [299, 286, 292, 360, 366, 378, 388, 396, 400, 408, 418],
  [286, 360, 366, 378, 396, 400, 408, 302, 310, 312, 316, 328, 362, 364, 376, 388, 418],
  [287],
  [322, 324, 282, 292, 294, 298, 310, 312, 316, 302, 278, 328],
  [323]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [325],
  [303],
  [300, 326, 310],
  [89, 68, 72, 74, 78, 84, 70, 290, 298],
  [78, 72, 70, 74, 84, 68, 290, 298, 30, 56, 40, 48, 76],
  [72, 74, 48, 68, 70, 46, 84, 290, 298, 30, 56, 40, 76],
  [74, 68, 76, 84, 70, 282, 290, 298, 48, 46, 30, 56, 40],
  [68, 48, 84, 284, 290, 298, 76, 282, 70, 46, 30, 56, 40],
  [47, 426, 430, 434, 436, 438, 446],
  [135, 44, 52, 38, 48],
  [120, 126, 146, 148, 316, 318, 134, 278, 282, 290, 292, 298],
  [126, 146, 46, 44, 52, 38, 48, 30, 148, 316, 318, 278, 282, 290, 292, 298],
  [146, 148, 316, 318, 46, 44, 52, 38, 48, 30, 278, 282, 290, 292, 298],
  [148, 44, 46, 30, 56, 52, 38, 316, 318, 48, 278, 282, 290, 292, 298],
  [43, 30, 282, 290, 292, 298, 46, 278, 38, 316, 318],
  [149, 146, 134, 278, 282, 290, 292, 298],
  [71, 30, 46, 56, 40, 48],
  [79, 72, 48, 46, 84, 290, 298, 30, 56, 40],
  [87, 48, 40, 46, 290, 298, 30, 56],
  [73, 48, 290, 298, 282, 46, 30, 56, 40]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [68, 84, 284, 290, 298, 48, 282, 46, 30, 56, 40],
  [341, 30, 56, 52, 48, 40],
  [435, 314, 328, 312, 316],
  [149, 42, 46, 58, 52, 38, 446, 426, 430, 434, 438, 444],
  [127, 318, 316],
  [367, 316, 318],
  [397, 86, 70],
  [349, 56, 30, 52, 48, 40],
  [331, 56, 30, 52, 48, 40],
  [357, 56, 30, 52, 48, 40],
  [122, 42, 126, 46, 52, 38, 58, 426, 430, 434, 438, 444, 446, 56, 30, 44, 48],
  [365, 316, 318],
  [84, 40, 282, 278, 290, 298, 284, 48, 46, 30, 56, 294],
  [40, 56, 282, 278, 290, 298, 284, 48, 46, 30, 294],
  [41, 446, 426, 430, 434, 436, 438],
  [58, 38, 30, 295, 52, 316, 318, 48, 56, 298, 290, 42, 446, 426, 430, 434, 438, 444, 436],
  [38, 52, 278, 290, 298, 282, 48, 30, 295, 316, 318, 56, 446, 426, 430, 434, 438, 444, 436],
  [52, 278, 290, 284, 426, 428, 430, 438, 446, 298, 282, 48, 30, 316, 318, 56, 434, 444, 436],
  [85, 54, 46, 58, 42, 38, 44, 446, 442, 438, 426, 430],
  [53, 78, 70, 86, 46, 426, 430, 438, 442, 446, 284, 290, 298, 48, 282, 30, 56, 40]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [52, 284, 290, 298, 282, 426, 428, 430, 438, 446, 48, 30, 316, 318, 56, 434, 444, 436],
  [284, 290, 48, 298, 30, 56, 446, 442, 438, 426, 430, 70, 86, 282, 428, 316, 318, 434, 444, 436],
  [285, 328, 310, 312, 316],
  [290, 48, 298, 30, 56, 284, 446, 442, 438, 426, 430, 282, 428, 316, 318, 434, 444, 436],
  [291, 328, 310, 312, 316],
  [57, 446, 426, 430, 434, 436, 438],
  [49, 446, 426, 430, 434, 436, 438],
  [31, 446, 426, 430, 434, 436, 438],
  [283, 132, 126, 120, 148, 146, 138],
  [58, 38, 290, 446, 442, 438, 426, 430, 428, 316, 318, 434, 444, 436, 52, 284, 42],
  [79, 46, 48],
  [363, 292, 284, 290, 294, 278],
  [388, 44, 362, 52, 30, 48, 56, 366, 54, 38, 46],
  [198, 194, 190, 282, 196, 182, 310, 326],
  [183, 278, 282, 284, 290, 292, 294],
  [187, 326, 310],
  [38, 42, 446, 442, 438, 426, 430, 428, 316, 318, 434, 444, 436, 52, 284, 290, 182, 206, 190, 186, 194],
  [333, 298, 292, 284, 290],
  [42, 52, 332, 426, 428, 430, 438, 446, 442, 316, 318, 434, 444, 436, 284, 290, 182, 206, 190, 186, 194],
  [389, 298, 284, 290, 278, 292, 294]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [52, 362, 388, 332, 426, 428, 430, 438, 446, 442, 316, 318, 434, 444, 436, 284, 290, 182, 206, 190, 186, 194],
  [60, 68, 86, 298, 78, 284, 290, 70, 46, 54, 58, 42, 38, 44, 426, 430, 438, 442, 446],
  [69, 54, 46, 58, 42, 38, 44, 446, 442, 438, 426, 430],
  [196, 194, 182, 198, 310, 326],
  [194, 182, 198, 310, 326],
  [61, 30, 46, 56, 40, 48],
  [195, 294, 278, 282, 284, 290, 292],
  [299, 326, 310],
  [199, 318, 316, 310, 312],
  [45, 290, 446, 442, 438, 426, 430, 428, 316, 318, 434, 444, 436, 284],
  [38, 42, 446, 442, 438, 426, 430, 428, 316, 318, 434, 444, 436, 52, 284, 290, 388, 362],
  [42, 52, 332, 426, 428, 430, 438, 446, 442, 316, 318, 434, 444, 436, 284, 290, 388, 362],
  [52, 388, 362, 332, 426, 428, 430, 438, 446, 442, 316, 318, 434, 444, 436, 284, 290],
  [326, 310],
  [87, 30, 46, 56, 40, 48],
  [206, 278, 282, 292, 294, 310],
  [409, 300, 312, 316],
  [419, 300, 312, 316],
  [387, 400, 310, 396],
  [377, 316, 318]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [400, 360, 362, 388, 310, 396],
  [401, 300, 312, 316],
  [362, 388, 310, 396],
  [207, 386, 366],
  [293, 46, 40, 30, 56, 48],
  [447, 388, 366, 386],
  [283, 363],
  [438, 48, 282, 298, 446, 278, 310],
  [439, 328, 312, 318],
  [282, 278, 310, 446],
  [278, 446, 310],
  [446, 310],
  [201, 362, 300, 386, 374, 380, 318, 328, 376],
  [205, 318, 316, 312],
  [195, 380, 300, 362, 374, 376, 318, 328, 386],
  [363, 438, 444, 428, 434, 436, 424, 440, 442],
  [386, 310],
  [310],
  [387],
  [380, 388, 362]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [440, 436, 388],
  [290, 282, 278, 298, 446, 442, 426, 430, 428, 444, 436],
  [282, 278, 298, 446, 442, 426, 430, 428, 444, 436],
  [278, 436, 378, 360, 388],
  [436, 378, 360, 388],
  [388, 362],
  [437],
  [279, 430, 446],
  [282, 284, 446, 430],
  [284, 430, 446],
  [285],
  [182, 194, 200],
  [431],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 380 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []))) else (if i < 440 then (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 14),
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
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 14),
  (1, 1, 6, 7),
  (1, 1, 6, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 14),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 14),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 14),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 12, 13),
  (1, 1, 12, 14),
  (1, 1, 13, 14),
  (1, 2, 0, 1)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 0, 4),
  (1, 2, 0, 5),
  (1, 2, 0, 6),
  (1, 2, 0, 7),
  (1, 2, 0, 8),
  (1, 2, 0, 9),
  (1, 2, 0, 12),
  (1, 2, 0, 14),
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 9),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 4, 9),
  (1, 2, 4, 12),
  (1, 2, 4, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 9),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 12),
  (1, 2, 6, 13),
  (1, 2, 7, 9),
  (1, 2, 7, 13),
  (1, 2, 8, 13),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 12, 13),
  (1, 2, 13, 14),
  (1, 4, 0, 1)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 14),
  (1, 4, 1, 3),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 9),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 10),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 7, 8)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 9, 10),
  (1, 4, 9, 14),
  (1, 4, 13, 14),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 7),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 10),
  (1, 6, 2, 13),
  (1, 6, 3, 7),
  (1, 6, 3, 8)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 4, 5),
  (1, 6, 4, 7),
  (1, 6, 4, 10),
  (1, 6, 4, 13),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 7, 9),
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 8, 10),
  (1, 6, 8, 13),
  (1, 6, 9, 10),
  (1, 6, 9, 13)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 11, 13),
  (1, 6, 12, 13),
  (1, 9, 3, 4),
  (1, 9, 3, 7),
  (1, 9, 3, 10),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 14),
  (1, 9, 5, 6),
  (1, 9, 5, 7)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 5, 10),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 6, 7),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 7, 14),
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 14),
  (1, 9, 10, 11),
  (1, 9, 10, 12)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 10, 13),
  (1, 9, 10, 14),
  (1, 9, 11, 12),
  (1, 9, 11, 14),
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
  (1, 10, 1, 5),
  (1, 10, 1, 7),
  (1, 10, 1, 13)
]

def keysAtPart10 : Array (Key) := #[
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 13),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 13),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 8, 13),
  (1, 10, 9, 13),
  (1, 10, 11, 13),
  (1, 10, 12, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 10, 13, 14),
  (1, 11, 0, 1),
  (1, 11, 0, 6),
  (1, 11, 0, 7),
  (1, 11, 0, 8),
  (1, 11, 0, 12),
  (1, 11, 0, 14),
  (1, 11, 1, 5),
  (1, 11, 1, 6),
  (1, 11, 1, 9),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 5, 6),
  (1, 11, 5, 7),
  (1, 11, 5, 8),
  (1, 11, 5, 12),
  (1, 11, 5, 14),
  (1, 11, 6, 9),
  (1, 11, 6, 13),
  (1, 11, 7, 9)
]

def keysAtPart12 : Array (Key) := #[
  (1, 11, 7, 13),
  (1, 11, 8, 9),
  (1, 11, 8, 13),
  (1, 11, 9, 12),
  (1, 11, 9, 14),
  (1, 11, 12, 13),
  (1, 11, 13, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 2),
  (1, 12, 0, 3),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 0, 9),
  (1, 12, 0, 10),
  (1, 12, 0, 13),
  (1, 12, 0, 14),
  (1, 12, 1, 2),
  (1, 12, 1, 3),
  (1, 12, 1, 8),
  (1, 12, 1, 9)
]

def keysAtPart13 : Array (Key) := #[
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 2, 7),
  (1, 12, 2, 10),
  (1, 12, 2, 13),
  (1, 12, 2, 14),
  (1, 12, 3, 7),
  (1, 12, 3, 10),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 7, 8),
  (1, 12, 7, 9),
  (1, 12, 7, 14),
  (1, 12, 8, 10),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 9, 10),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 10, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 12, 10, 14),
  (1, 12, 13, 14),
  (1, 13, 1, 3),
  (1, 13, 2, 3),
  (1, 13, 2, 5),
  (1, 13, 2, 9),
  (1, 13, 2, 14),
  (1, 13, 3, 4),
  (1, 13, 3, 5),
  (1, 13, 3, 7),
  (1, 13, 3, 8),
  (1, 13, 3, 9),
  (1, 13, 3, 10),
  (1, 13, 3, 11),
  (1, 13, 3, 12),
  (1, 13, 3, 14),
  (1, 13, 4, 5),
  (1, 13, 4, 9),
  (1, 13, 4, 14),
  (1, 13, 5, 8)
]

def keysAtPart15 : Array (Key) := #[
  (1, 13, 5, 11),
  (1, 13, 5, 12),
  (1, 13, 8, 9),
  (1, 13, 8, 14),
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 11, 14),
  (1, 13, 12, 14),
  (1, 14, 2, 5),
  (1, 14, 2, 13),
  (1, 14, 3, 10),
  (1, 14, 4, 5),
  (1, 14, 4, 10),
  (1, 14, 4, 13),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 9),
  (1, 14, 5, 10),
  (1, 14, 5, 11),
  (1, 14, 5, 12)
]

def keysAtPart16 : Array (Key) := #[
  (1, 14, 7, 8),
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 13),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 13),
  (1, 14, 9, 10),
  (1, 14, 9, 13),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 11, 13),
  (1, 14, 12, 13),
  (2, 8745, 0, 0),
  (2, 22908, 0, 0),
  (2, 8365, 0, 0),
  (2, 22876, 0, 0),
  (2, 10809, 0, 0),
  (2, 29289, 0, 0)
]

def keysAtPart17 : Array (Key) := #[
  (2, 29035, 0, 0),
  (2, 10813, 0, 0),
  (2, 30971, 0, 0),
  (2, 23034, 0, 0),
  (2, 28778, 0, 0),
  (2, 23132, 0, 0),
  (2, 8809, 0, 0),
  (2, 14493, 0, 0),
  (2, 9131, 0, 0),
  (2, 22746, 0, 0),
  (2, 15097, 0, 0),
  (2, 31102, 0, 0),
  (2, 9129, 0, 0),
  (2, 14969, 0, 0),
  (2, 20954, 0, 0),
  (2, 23004, 0, 0),
  (2, 25257, 0, 0),
  (2, 25129, 0, 0),
  (2, 16618, 0, 0),
  (2, 20586, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 25193, 0, 0),
  (2, 2844, 0, 0),
  (2, 8296, 0, 0),
  (2, 8761, 0, 0),
  (2, 10280, 0, 0),
  (2, 10921, 0, 0),
  (2, 7036, 0, 0),
  (2, 7004, 0, 0),
  (2, 12905, 0, 0),
  (2, 24747, 0, 0),
  (2, 15289, 0, 0),
  (2, 31612, 0, 0),
  (2, 12969, 0, 0),
  (2, 6429, 0, 0),
  (2, 10795, 0, 0),
  (2, 24680, 0, 0),
  (2, 6940, 0, 0),
  (2, 6493, 0, 0),
  (2, 16746, 0, 0),
  (2, 617, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 14460, 0, 0),
  (2, 12971, 0, 0),
  (2, 8763, 0, 0),
  (2, 23006, 0, 0),
  (2, 23069, 0, 0),
  (2, 17001, 0, 0),
  (2, 12921, 0, 0),
  (2, 16750, 0, 0),
  (2, 8232, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(187, 301), (200, 311), (201, 315), (202, 327), (336, 0)],
  [(389, 309), (375, 366), (249, 361), (257, 363), (266, 375), (267, 381), (376, 0)],
  [(148, 277), (161, 281), (166, 283), (175, 287), (183, 299), (387, 0)],
  [(145, 277), (150, 281), (387, 0)],
  [(158, 283), (159, 285), (160, 291), (162, 295), (334, 0)],
  [(391, 293), (392, 279), (393, 281), (387, 276), (146, 285), (147, 291), (149, 295), (334, 0)],
  [(157, 279), (173, 285), (181, 291), (184, 295), (185, 297), (385, 0)],
  [(391, 293), (395, 299), (394, 282), (151, 279), (163, 285), (165, 291), (167, 295), (168, 297), (379, 0)],
  [(153, 279), (164, 283), (174, 291), (175, 293), (176, 295), (177, 299), (352, 0)],
  [(389, 309), (397, 287), (352, 290), (147, 277), (160, 281), (170, 285), (180, 297), (383, 314), (351, 326), (215, 0)],
  [(193, 301), (207, 311), (213, 315), (218, 327), (336, 0)],
  [(194, 301), (208, 311), (214, 315), (219, 327), (336, 0)],
  [(186, 301), (197, 311), (198, 315), (199, 327), (336, 0)],
  [(389, 309), (399, 323), (336, 314), (341, 318), (212, 0)],
  [(397, 287), (47, 61), (78, 87), (350, 0)],
  [(397, 287), (403, 89), (343, 62), (39, 61), (53, 87), (350, 0)],
  [(404, 78), (51, 63), (76, 89), (343, 0)],
  [(405, 72), (42, 61), (68, 79), (70, 87), (370, 0)],
  [(397, 287), (406, 74), (43, 61), (66, 73), (71, 79), (72, 87), (353, 0)],
  [(8, 39), (19, 43), (27, 53), (28, 55), (29, 59), (348, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(82, 121), (86, 123), (91, 127), (95, 133), (99, 137), (100, 147), (101, 149), (340, 0)],
  [(389, 309), (397, 287), (399, 323), (372, 138), (87, 123), (96, 133), (102, 141), (361, 0)],
  [(409, 135), (410, 120), (79, 123), (81, 133), (344, 0)],
  [(389, 309), (399, 323), (409, 135), (411, 126), (80, 121), (84, 123), (90, 133), (92, 141), (361, 0)],
  [(412, 146), (88, 123), (93, 127), (97, 133), (359, 0)],
  [(397, 287), (18, 45), (20, 49), (21, 53), (23, 57), (352, 294), (413, 148), (172, 285), (83, 121), (94, 127), (98, 133), (103, 139), (104, 147), (368, 0)],
  [(397, 287), (83, 121), (94, 127), (103, 139), (372, 0)],
  [(49, 63), (54, 69), (60, 73), (61, 75), (63, 85), (65, 89), (349, 0)],
  [(51, 63), (57, 69), (71, 75), (76, 89), (349, 0)],
  [(59, 69), (64, 71), (70, 73), (72, 75), (73, 77), (77, 85), (405, 0)],
  [(55, 69), (60, 71), (66, 75), (67, 77), (69, 85), (406, 0)],
  [(397, 287), (416, 71), (418, 87), (419, 73), (407, 76), (417, 79), (44, 61), (353, 0)],
  [(227, 333), (232, 343), (233, 345), (234, 347), (235, 355), (236, 359), (354, 0)],
  [(389, 309), (399, 323), (400, 325), (314, 431), (321, 439), (322, 441), (323, 447), (355, 0)],
  [(83, 121), (89, 123), (94, 127), (101, 135), (103, 139), (104, 147), (381, 0)],
  [(389, 309), (399, 323), (80, 121), (84, 123), (90, 133), (91, 135), (92, 141), (93, 147), (94, 149), (361, 0)],
  [(389, 309), (399, 323), (400, 325), (249, 361), (257, 363), (266, 375), (267, 381), (268, 387), (269, 389), (376, 0)],
  [(282, 393), (283, 395), (287, 399), (289, 405), (290, 407), (291, 409), (292, 411), (294, 415), (295, 419), (364, 0)],
  [(229, 333), (237, 343), (239, 345), (241, 347), (243, 355), (244, 359), (354, 0)],
  [(221, 333), (222, 343), (223, 345), (224, 347), (225, 355), (226, 359), (354, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(231, 333), (238, 343), (240, 345), (242, 347), (245, 355), (246, 359), (354, 0)],
  [(423, 149), (409, 135), (359, 132), (81, 121), (96, 139), (97, 147), (381, 0)],
  [(389, 309), (399, 323), (400, 325), (248, 361), (256, 363), (262, 375), (263, 381), (264, 387), (265, 389), (376, 0)],
  [(397, 287), (416, 71), (418, 87), (419, 73), (420, 68), (417, 79), (40, 61), (56, 75), (365, 0)],
  [(397, 287), (416, 71), (418, 87), (432, 84), (46, 61), (58, 69), (74, 79), (338, 0)],
  [(5, 39), (14, 43), (15, 53), (16, 55), (17, 59), (348, 0)],
  [(156, 279), (167, 283), (182, 293), (348, 54), (408, 47), (25, 45), (423, 149), (413, 0)],
  [(182, 293), (408, 47), (414, 43), (435, 58), (26, 45), (409, 135), (413, 148), (104, 147), (415, 0)],
  [(397, 287), (408, 47), (434, 41), (421, 341), (427, 349), (428, 331), (429, 357), (433, 294), (182, 293), (436, 38), (6, 43), (7, 45), (11, 55), (13, 59), (382, 332), (228, 343), (230, 355), (386, 0)],
  [(46, 61), (52, 63), (63, 71), (74, 79), (77, 87), (374, 0)],
  [(10, 39), (21, 43), (24, 45), (33, 55), (35, 59), (438, 85), (420, 68), (40, 61), (48, 63), (374, 0)],
  [(397, 287), (434, 41), (437, 278), (421, 341), (427, 349), (428, 331), (429, 357), (155, 293), (156, 295), (363, 0)],
  [(408, 47), (434, 41), (440, 52), (419, 73), (10, 39), (21, 43), (24, 45), (33, 55), (35, 59), (439, 78), (438, 85), (417, 0)],
  [(152, 279), (163, 283), (170, 291), (171, 293), (172, 295), (173, 299), (352, 0)],
  [(408, 47), (434, 41), (416, 71), (418, 87), (441, 0)],
  [(399, 323), (400, 325), (401, 303), (154, 279), (165, 283), (178, 293), (179, 295), (181, 299), (398, 0)],
  [(12, 39), (23, 43), (34, 53), (36, 55), (38, 59), (348, 0)],
  [(9, 39), (20, 43), (30, 53), (31, 55), (32, 59), (348, 0)],
  [(0, 39), (1, 43), (2, 53), (3, 55), (4, 59), (348, 0)],
  [(397, 287), (151, 279), (163, 285), (165, 291), (166, 293), (339, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(397, 287), (424, 127), (408, 47), (445, 57), (446, 49), (447, 31), (348, 54), (423, 149), (25, 45), (430, 122), (79, 121), (85, 133), (87, 139), (88, 147), (448, 283), (440, 298), (157, 279), (183, 293), (339, 0)],
  [(45, 61), (51, 63), (57, 69), (62, 71), (68, 73), (71, 75), (74, 85), (75, 87), (76, 89), (342, 0)],
  [(397, 287), (247, 361), (257, 367), (259, 379), (260, 387), (261, 389), (360, 0)],
  [(378, 376), (358, 374), (270, 0)],
  [(389, 309), (397, 287), (399, 323), (400, 325), (402, 300), (189, 313), (190, 315), (191, 317), (192, 319), (196, 329), (380, 200), (422, 435), (442, 285), (444, 291), (121, 187), (142, 207), (371, 440), (310, 427), (312, 429), (317, 431), (325, 437), (327, 439), (329, 443), (330, 445), (331, 447), (445, 57), (446, 49), (447, 31), (443, 298), (157, 279), (183, 293), (184, 295), (356, 0)],
  [(397, 287), (106, 187), (108, 191), (109, 195), (110, 199), (113, 207), (356, 0)],
  [(389, 309), (399, 323), (400, 325), (106, 183), (118, 195), (119, 197), (120, 199), (121, 201), (402, 300), (380, 312), (189, 0)],
  [(408, 47), (446, 49), (449, 58), (369, 54), (37, 0)],
  [(397, 287), (221, 331), (227, 341), (228, 343), (229, 349), (230, 355), (231, 357), (386, 0)],
  [(408, 47), (434, 41), (445, 57), (446, 49), (447, 31), (456, 38), (421, 341), (427, 349), (428, 331), (429, 357), (7, 45), (11, 55), (13, 59), (382, 0)],
  [(397, 287), (255, 361), (269, 367), (278, 379), (281, 387), (346, 0)],
  [(425, 367), (408, 47), (445, 57), (446, 49), (447, 31), (458, 42), (6, 39), (18, 45), (22, 55), (452, 0)],
  [(397, 287), (374, 62), (438, 85), (50, 73), (353, 0)],
  [(40, 61), (48, 63), (54, 71), (57, 79), (59, 87), (374, 0)],
  [(389, 309), (399, 323), (400, 325), (402, 300), (455, 187), (189, 313), (190, 315), (191, 317), (192, 319), (196, 329), (380, 200), (422, 435), (442, 285), (444, 291), (129, 191), (142, 207), (371, 440), (453, 282), (310, 427), (312, 429), (317, 431), (325, 437), (327, 439), (329, 443), (330, 445), (331, 447), (151, 279), (166, 293), (167, 295), (169, 299), (408, 47), (434, 41), (445, 57), (446, 49), (447, 31), (451, 363), (457, 333), (459, 389), (450, 79), (416, 71), (418, 87), (460, 52), (10, 39), (21, 43), (24, 45), (33, 55), (35, 59), (438, 85), (462, 69), (461, 60), (39, 63), (42, 73), (43, 75), (47, 89), (349, 0)],
  [(389, 309), (399, 323), (400, 325), (402, 300), (463, 196), (189, 313), (191, 317), (192, 319), (136, 201), (137, 207), (366, 0)],
  [(39, 63), (40, 69), (41, 71), (42, 73), (43, 75), (44, 77), (46, 85), (47, 89), (343, 0)],
  [(397, 287), (118, 187), (126, 191), (132, 199), (135, 207), (357, 0)],
  [(389, 309), (399, 323), (400, 325), (157, 279), (169, 283), (173, 285), (181, 291), (183, 293), (184, 295), (402, 300), (454, 183), (466, 195), (189, 313), (191, 317), (192, 319), (464, 198), (138, 201), (139, 207), (366, 0)],
  [(389, 309), (399, 323), (400, 325), (110, 183), (132, 195), (138, 201), (139, 207), (366, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(7, 39), (18, 43), (24, 53), (26, 59), (449, 0)],
  [(425, 367), (408, 47), (445, 57), (446, 49), (447, 31), (449, 58), (469, 45), (37, 55), (452, 0)],
  [(408, 47), (434, 41), (445, 57), (446, 49), (447, 31), (469, 45), (470, 38), (421, 341), (427, 349), (428, 331), (429, 357), (11, 55), (13, 59), (382, 0)],
  [(425, 367), (408, 47), (445, 57), (446, 49), (447, 31), (469, 45), (471, 42), (6, 39), (22, 55), (452, 0)],
  [(389, 309), (399, 323), (400, 325), (402, 300), (467, 299), (189, 313), (190, 315), (191, 317), (192, 319), (196, 329), (422, 435), (442, 285), (444, 291), (371, 440), (310, 427), (312, 429), (317, 431), (325, 437), (327, 439), (329, 443), (330, 445), (331, 447), (408, 47), (434, 41), (445, 57), (446, 49), (447, 31), (469, 45), (450, 79), (416, 71), (418, 87), (443, 282), (465, 61), (151, 279), (166, 293), (167, 295), (457, 333), (451, 363), (459, 389), (472, 52), (10, 39), (21, 43), (33, 55), (35, 59), (461, 68), (462, 0)],
  [(53, 63), (59, 69), (64, 71), (70, 73), (72, 75), (73, 77), (77, 85), (78, 89), (343, 0)],
  [(389, 309), (397, 287), (399, 323), (400, 325), (473, 326), (211, 313), (216, 317), (217, 319), (220, 329), (468, 199), (442, 285), (444, 291), (454, 183), (466, 195), (366, 200), (121, 187), (129, 191), (356, 0)],
  [(389, 309), (399, 323), (400, 325), (285, 395), (291, 397), (297, 399), (302, 407), (304, 413), (305, 415), (377, 0)],
  [(389, 309), (399, 323), (400, 325), (286, 395), (295, 397), (298, 399), (303, 407), (306, 413), (307, 415), (377, 0)],
  [(397, 287), (401, 303), (254, 361), (260, 363), (264, 365), (268, 367), (274, 377), (277, 379), (281, 389), (473, 326), (195, 301), (211, 313), (216, 317), (220, 329), (476, 409), (477, 419), (396, 0)],
  [(389, 309), (399, 323), (400, 325), (251, 361), (258, 363), (270, 375), (273, 381), (274, 387), (275, 389), (376, 0)],
  [(389, 309), (397, 287), (399, 323), (400, 325), (401, 303), (473, 326), (478, 387), (195, 301), (211, 313), (216, 317), (217, 319), (220, 329), (476, 409), (477, 419), (425, 367), (431, 365), (479, 377), (396, 378), (271, 375), (276, 381), (376, 0)],
  [(389, 309), (399, 323), (400, 325), (284, 395), (288, 397), (296, 399), (299, 407), (300, 413), (301, 415), (377, 0)],
  [(389, 309), (399, 323), (400, 325), (473, 326), (195, 301), (211, 313), (216, 317), (481, 401), (478, 387), (480, 360), (250, 375), (252, 379), (253, 381), (373, 0)],
  [(113, 183), (117, 185), (125, 189), (135, 195), (137, 197), (139, 199), (142, 201), (143, 203), (144, 205), (362, 0)],
  [(155, 279), (166, 283), (171, 285), (178, 291), (182, 295), (183, 299), (433, 0)],
  [(309, 425), (313, 429), (323, 435), (326, 437), (328, 439), (331, 441), (332, 443), (333, 445), (375, 0)],
  [(151, 279), (163, 285), (165, 291), (166, 293), (167, 295), (451, 0)],
  [(389, 309), (399, 323), (400, 325), (473, 326), (211, 313), (215, 315), (216, 317), (217, 319), (220, 329), (422, 435), (442, 285), (444, 291), (335, 440), (310, 427), (312, 429), (317, 431), (325, 437), (329, 443), (330, 445), (445, 57), (447, 31), (443, 0)],
  [(389, 309), (399, 323), (400, 325), (316, 431), (321, 435), (324, 437), (327, 441), (328, 447), (345, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(389, 309), (399, 323), (400, 325), (473, 326), (195, 301), (211, 313), (215, 315), (216, 317), (217, 319), (220, 329), (481, 401), (425, 367), (422, 435), (488, 439), (335, 440), (310, 427), (317, 431), (325, 437), (408, 47), (434, 41), (445, 57), (446, 49), (447, 31), (487, 298), (416, 71), (474, 87), (484, 293), (184, 295), (426, 397), (475, 206), (478, 387), (483, 0)],
  [(473, 326), (489, 282), (195, 301), (211, 313), (216, 317), (163, 285), (165, 291), (166, 293), (167, 295), (169, 299), (486, 363), (476, 409), (477, 419), (459, 389), (482, 396), (282, 393), (283, 395), (287, 399), (289, 405), (290, 407), (292, 411), (293, 413), (294, 415), (388, 0)],
  [(389, 309), (399, 323), (400, 325), (473, 326), (490, 278), (211, 313), (215, 315), (216, 317), (217, 319), (220, 329), (151, 283), (152, 285), (154, 291), (157, 299), (422, 435), (488, 439), (335, 440), (310, 427), (312, 429), (317, 431), (325, 437), (329, 443), (330, 445), (445, 57), (446, 49), (447, 31), (443, 0)],
  [(389, 309), (399, 323), (400, 325), (116, 185), (121, 187), (124, 189), (138, 199), (140, 203), (141, 205), (384, 0)],
  [(389, 309), (399, 323), (400, 325), (112, 183), (131, 191), (134, 195), (141, 201), (144, 207), (367, 0)],
  [(389, 309), (399, 323), (400, 325), (115, 185), (118, 187), (123, 189), (132, 199), (133, 203), (134, 205), (384, 0)],
  [(257, 367), (260, 387), (261, 389), (375, 0)],
  [(389, 309), (399, 323), (400, 325), (473, 326), (491, 446), (195, 301), (211, 313), (216, 317), (217, 319), (220, 329), (309, 425), (313, 429), (323, 435), (326, 437), (328, 439), (331, 441), (332, 443), (333, 445), (425, 367), (468, 199), (479, 377), (493, 205), (390, 388), (495, 363), (483, 207), (272, 375), (280, 381), (492, 201), (494, 195), (366, 182), (105, 185), (106, 187), (107, 189), (111, 203), (384, 0)],
  [(473, 326), (496, 386), (195, 301), (211, 313), (216, 317), (260, 363), (281, 389), (476, 409), (477, 419), (482, 396), (282, 393), (283, 395), (287, 399), (289, 405), (290, 407), (292, 411), (293, 413), (294, 415), (388, 0)],
  [(389, 309), (399, 323), (400, 325), (497, 310), (260, 363), (274, 377), (277, 379), (279, 381), (281, 389), (188, 301), (204, 315), (209, 327), (347, 0)],
  [(389, 309), (399, 323), (400, 325), (497, 310), (498, 387), (188, 301), (204, 315), (205, 317), (206, 319), (209, 327), (479, 377), (347, 378), (252, 361), (271, 375), (376, 0)],
  [(389, 309), (399, 323), (400, 325), (497, 310), (498, 387), (203, 313), (204, 315), (205, 317), (206, 319), (210, 329), (425, 367), (422, 435), (488, 439), (485, 447), (337, 430), (308, 425), (311, 429), (318, 443), (319, 445), (375, 0)],
  [(497, 310), (203, 313), (204, 315), (205, 317), (206, 319), (210, 329), (422, 435), (488, 439), (408, 47), (434, 41), (445, 57), (446, 49), (447, 31), (443, 284), (484, 293), (172, 295), (352, 0)],
  [(389, 309), (397, 287), (399, 323), (400, 325), (401, 303), (497, 310), (501, 290), (203, 313), (204, 315), (205, 317), (210, 329), (147, 277), (170, 285), (178, 293), (179, 295), (383, 0)],
  [(397, 287), (497, 310), (498, 387), (500, 440), (188, 301), (203, 313), (205, 317), (206, 319), (310, 427), (312, 429), (317, 431), (322, 435), (327, 439), (329, 443), (330, 445), (331, 447), (476, 409), (477, 419), (481, 401), (425, 367), (408, 47), (434, 41), (445, 57), (446, 49), (447, 31), (416, 71), (474, 87), (484, 293), (426, 397), (395, 299), (502, 282), (163, 285), (165, 291), (167, 295), (346, 0)],
  [(497, 310), (500, 440), (503, 278), (205, 317), (206, 319), (310, 427), (312, 429), (317, 431), (322, 435), (327, 439), (329, 443), (330, 445), (331, 447), (151, 283), (152, 285), (154, 291), (157, 299), (445, 57), (446, 49), (447, 31), (443, 0)],
  [(389, 309), (399, 323), (400, 325), (497, 310), (498, 387), (499, 380), (203, 313), (204, 315), (205, 317), (206, 319), (210, 329), (253, 361), (267, 367), (276, 379), (422, 435), (488, 439), (485, 447), (504, 436), (315, 431), (325, 441), (337, 0)],
  [(389, 309), (399, 323), (400, 325), (497, 310), (315, 431), (320, 435), (324, 439), (325, 441), (326, 447), (203, 313), (205, 317), (210, 329), (337, 0)],
  [(389, 309), (399, 323), (400, 325), (497, 310), (506, 437), (151, 283), (152, 285), (154, 291), (157, 299), (203, 313), (204, 315), (205, 317), (206, 319), (210, 329), (422, 435), (488, 439), (345, 440), (310, 427), (312, 429), (329, 443), (330, 445), (445, 57), (446, 49), (447, 31), (443, 0)],
  [(389, 309), (399, 323), (400, 325), (497, 310), (498, 387), (506, 437), (507, 279), (188, 301), (203, 313), (204, 315), (205, 317), (206, 319), (210, 329), (425, 367), (479, 377), (493, 205), (422, 435), (488, 439), (483, 207), (345, 440), (310, 427), (312, 429), (329, 443), (330, 445), (408, 47), (434, 41), (445, 57), (446, 49), (447, 31), (502, 298), (484, 293), (181, 291), (184, 295), (451, 363), (454, 183), (466, 195), (505, 388), (272, 375), (280, 381), (492, 201), (367, 190), (114, 185), (122, 189), (127, 197), (128, 199), (130, 203), (362, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(507, 279), (508, 282), (165, 291), (166, 293), (167, 295), (169, 299), (486, 363), (459, 389), (505, 0)],
  [(152, 279), (163, 283), (170, 291), (171, 293), (172, 295), (173, 299), (352, 0)],
  [(389, 309), (399, 323), (400, 325), (497, 310), (498, 387), (203, 313), (205, 317), (206, 319), (425, 367), (493, 205), (483, 207), (367, 190), (114, 185), (122, 189), (127, 197), (128, 199), (130, 203), (362, 0)],
  [(389, 309), (399, 323), (400, 325), (497, 310), (498, 387), (506, 437), (308, 425), (311, 429), (314, 435), (316, 439), (317, 441), (318, 443), (319, 445), (188, 301), (203, 313), (205, 317), (206, 319), (210, 329), (500, 388), (495, 363), (479, 377), (493, 205), (272, 375), (280, 381), (492, 201), (494, 195), (511, 182), (105, 185), (106, 187), (107, 189), (110, 199), (111, 203), (384, 0)],
  [(389, 309), (399, 323), (400, 325), (497, 310), (498, 387), (506, 437), (510, 285), (512, 431), (188, 301), (203, 313), (204, 315), (205, 317), (206, 319), (210, 329), (509, 446), (425, 367), (479, 377), (493, 205), (422, 435), (488, 439), (309, 425), (313, 429), (331, 441), (332, 443), (333, 445), (485, 388), (495, 363), (272, 375), (280, 381), (492, 201), (494, 195), (511, 182), (105, 185), (106, 187), (107, 189), (110, 199), (111, 203), (384, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 449 then (if i < 409 then hintsAtPart0[i-389]?.getD [] else (if i < 429 then hintsAtPart1[i-409]?.getD [] else hintsAtPart2[i-429]?.getD [])) else (if i < 489 then (if i < 469 then hintsAtPart3[i-449]?.getD [] else hintsAtPart4[i-469]?.getD []) else (if i < 509 then hintsAtPart5[i-489]?.getD [] else hintsAtPart6[i-509]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (389+i)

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
theorem allSeedsChunk384 : (List.range' 384 5).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 389) : testSeed i = true := by
  have partition : List.range 389 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 5) := by decide +kernel
  have all : (List.range 389).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384]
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
theorem allRupChunk120 : (List.range' 120 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 125) : testRup i = true := by
  have partition : List.range 125 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 5) := by decide +kernel
  have all : (List.range 125).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 389 513 allSeeds
  · intro j lo hi
    have check := allRup (j-389) (by omega)
    have e : 389+(j-389) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29051_aux

theorem PEqualNP.Outside.L_lib_29051 :
    let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 11], [4, 5], [5, 12], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 6], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29051_aux.verified M hM
