import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29969_aux
def base : List (List ℕ) := [[4, 5], [8, 9], [0, 11], [5, 6], [3, 5], [6, 12], [1, 7], [1, 13], [0, 2, 9, 10], [0, 2, 10], [0, 2], [0, 4], [6, 7], [1, 2]]
def n : ℕ := 14
def s : ℕ := 0
def t : ℕ := 3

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
  [59, 67],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 81],
  [59, 83],
  [65, 67],
  [65, 71],
  [65, 73],
  [65, 75],
  [65, 77],
  [65, 81],
  [65, 83],
  [67, 69],
  [67, 75],
  [67, 77],
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 81]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [69, 83],
  [71, 75],
  [71, 77],
  [73, 75],
  [73, 77],
  [75, 77],
  [75, 81],
  [75, 83],
  [77, 81],
  [77, 83],
  [115, 117],
  [115, 127],
  [115, 129],
  [115, 131],
  [115, 135],
  [115, 137],
  [115, 139],
  [117, 125],
  [117, 127],
  [117, 129]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [117, 131],
  [117, 133],
  [117, 137],
  [117, 139],
  [125, 127],
  [125, 129],
  [125, 131],
  [125, 133],
  [125, 135],
  [125, 137],
  [125, 139],
  [127, 129],
  [127, 133],
  [127, 135],
  [127, 137],
  [129, 131],
  [129, 133],
  [129, 137],
  [129, 139],
  [131, 133]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [131, 135],
  [133, 135],
  [133, 137],
  [133, 139],
  [135, 137],
  [135, 139],
  [137, 139],
  [141, 147],
  [141, 155],
  [143, 145],
  [143, 147],
  [143, 149],
  [143, 155],
  [143, 163],
  [143, 167],
  [145, 147],
  [145, 155],
  [145, 157],
  [145, 159],
  [145, 161]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [147, 149],
  [147, 155],
  [147, 157],
  [147, 159],
  [147, 161],
  [147, 163],
  [147, 167],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 161],
  [155, 157],
  [155, 159],
  [155, 161],
  [155, 163],
  [157, 163],
  [157, 167],
  [159, 163],
  [159, 167],
  [161, 163]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [161, 167],
  [169, 175],
  [169, 179],
  [169, 185],
  [169, 189],
  [169, 195],
  [173, 179],
  [173, 193],
  [177, 179],
  [177, 193],
  [179, 185],
  [179, 187],
  [179, 189],
  [179, 191],
  [179, 193],
  [179, 195],
  [185, 187],
  [185, 193],
  [187, 189],
  [187, 193]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [187, 195],
  [189, 193],
  [191, 193],
  [193, 195],
  [197, 201],
  [197, 203],
  [197, 205],
  [197, 209],
  [197, 219],
  [201, 203],
  [201, 207],
  [201, 209],
  [201, 213],
  [201, 215],
  [201, 217],
  [201, 221],
  [203, 205],
  [203, 207],
  [203, 213],
  [203, 215]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [203, 217],
  [203, 219],
  [203, 221],
  [205, 207],
  [205, 209],
  [205, 213],
  [205, 215],
  [205, 217],
  [205, 221],
  [207, 209],
  [207, 219],
  [209, 213],
  [209, 215],
  [209, 217],
  [209, 219],
  [209, 221],
  [213, 215],
  [213, 219],
  [215, 219],
  [217, 219]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [219, 221],
  [289, 291],
  [289, 295],
  [289, 297],
  [289, 305],
  [289, 307],
  [291, 295],
  [291, 297],
  [291, 299],
  [291, 303],
  [291, 305],
  [291, 307],
  [293, 295],
  [293, 307],
  [295, 297],
  [295, 299],
  [295, 303],
  [295, 305],
  [295, 307],
  [297, 299]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [297, 303],
  [297, 305],
  [297, 307],
  [299, 305],
  [299, 307],
  [303, 305],
  [303, 307],
  [305, 307],
  [311, 319],
  [311, 323],
  [311, 325],
  [311, 329],
  [311, 333],
  [311, 335],
  [319, 321],
  [319, 325],
  [319, 327],
  [319, 329],
  [321, 323],
  [321, 325]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [321, 333],
  [321, 335],
  [323, 327],
  [323, 329],
  [325, 327],
  [325, 329],
  [325, 333],
  [327, 333],
  [327, 335],
  [329, 333],
  [329, 335],
  [337, 343],
  [339, 341],
  [339, 343],
  [339, 345],
  [339, 359],
  [339, 363],
  [341, 343],
  [341, 353],
  [341, 357]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [341, 363],
  [343, 345],
  [343, 353],
  [343, 355],
  [343, 357],
  [343, 359],
  [343, 363],
  [345, 353],
  [345, 357],
  [345, 363],
  [353, 359],
  [353, 363],
  [357, 359],
  [357, 363],
  [359, 363],
  [365, 371],
  [365, 377],
  [371, 373],
  [371, 381],
  [371, 383]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [371, 385],
  [371, 387],
  [373, 377],
  [373, 383],
  [373, 385],
  [373, 387],
  [375, 377],
  [377, 381],
  [377, 383],
  [377, 385],
  [377, 387],
  [377, 389],
  [381, 383],
  [383, 385],
  [383, 387],
  [385, 387],
  [144, 146, 148, 154, 162, 166],
  [340, 342, 344, 358, 362],
  [200, 202, 204, 208, 214, 218],
  [370, 372, 376, 382, 386]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [288, 290, 294, 296, 302, 304, 306],
  [290, 294, 296, 304, 306],
  [288, 290, 294, 298, 302, 304, 306],
  [200, 202, 204, 208, 212, 218],
  [114, 124, 126, 130, 132, 136, 138, 288, 296, 302],
  [114, 124, 126, 128, 132, 136, 288, 298, 302, 306],
  [290, 298, 302, 304, 338, 342, 344, 352, 356, 362],
  [116, 124, 126, 128, 134, 136, 138, 310, 326, 328],
  [116, 124, 126, 128, 132, 134, 136, 138, 310, 326],
  [288, 290, 298, 302, 304, 306, 338, 342, 352, 356],
  [116, 126, 128, 132, 134, 136, 138, 310, 320, 326],
  [116, 126, 130, 134, 136, 138, 310, 320, 324, 328],
  [202, 208, 212, 216, 288, 290, 294, 298, 302, 304],
  [126, 136, 138, 364, 372, 376, 380, 382, 384, 386],
  [58, 64, 68, 74, 76, 116, 126, 128, 136, 138],
  [58, 64, 68, 72, 76, 116, 126, 130, 136, 138],
  [370, 372, 376, 380, 384, 386],
  [136, 336, 338, 340, 344, 352, 354, 356, 358, 362],
  [114, 126, 128, 132, 138, 140, 144, 148, 158, 162, 174, 178, 184, 188, 194, 288, 292, 298, 302, 304],
  [168, 178, 184, 188, 192, 194]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [146, 168, 172, 176, 178, 184, 186, 188, 190, 194],
  [140, 142, 144, 148, 154, 156, 158, 160, 162, 166],
  [144, 146, 148, 154, 162, 196, 206, 212, 214, 216],
  [114, 124, 128, 132, 136, 288, 294, 298, 302, 306],
  [196, 200, 204, 206, 212, 214, 216, 218, 220, 342],
  [200, 202, 208, 214, 216, 218, 318, 322, 324, 332],
  [196, 206, 212, 214, 216, 220, 340, 342, 344, 358],
  [342, 362, 364, 372, 374, 380, 382, 384, 386, 388],
  [66, 70, 72, 76, 80, 82, 370, 372, 376, 382],
  [114, 116, 124, 126, 128, 134, 136, 138, 326, 328],
  [64, 66, 70, 72, 80, 82, 370, 376, 382, 384],
  [318, 322, 324, 328, 332, 334, 370, 376, 382, 386],
  [318, 322, 324, 332, 334, 370, 376, 382, 384, 386],
  [168, 178, 186, 192],
  [114, 124, 128, 132, 288, 294, 298, 302, 304, 306],
  [142, 146, 148, 154, 156, 160, 162, 290, 298, 306],
  [124, 168, 172, 176, 184, 186, 188, 190, 192, 194],
  [142, 146, 158, 160, 288, 290, 294, 296, 302, 306],
  [142, 146, 154, 156, 160, 288, 290, 298, 302, 306],
  [146, 154, 196, 200, 204, 206, 212, 214, 216, 218]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [146, 148, 154, 156, 160, 162, 290, 298, 306, 166],
  [148, 154, 156, 158, 160, 162, 166, 290, 298, 306],
  [154, 156, 160, 288, 290, 298, 302, 306, 158, 162, 166],
  [159],
  [166, 144, 148, 154, 162],
  [195],
  [186, 168, 178, 146],
  [168, 178, 146],
  [203, 212, 148, 162, 144, 154, 214, 216],
  [212, 214, 148, 162, 144, 154, 216, 290, 298],
  [215],
  [197],
  [382, 386, 138, 136, 376, 126, 324, 318, 332, 334, 322, 328],
  [386, 376, 138, 136, 126, 324, 318, 332, 334, 322, 328],
  [343, 362, 336, 340, 352, 356, 136],
  [81, 116, 126, 128, 136, 138],
  [67, 138, 136, 116, 126, 128],
  [382, 370, 376, 80, 66, 64, 82, 70, 72],
  [370, 376, 80, 66, 64, 82, 70, 72],
  [376, 82, 138, 136, 80, 66, 64, 126, 70, 72]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [362, 340, 356, 136, 364, 372, 374, 380, 382, 384, 386, 388],
  [340, 356, 216, 220, 206, 212, 136, 364, 372, 374, 380, 382, 384, 386, 388],
  [341, 364, 372, 374, 380, 382, 384, 386, 388],
  [377, 136, 220, 206, 212, 216],
  [386, 372, 138, 136, 376, 382, 384, 126],
  [357],
  [291, 128, 124, 132, 114],
  [302, 288, 126, 132, 114, 138, 124, 130, 136, 128, 298],
  [303],
  [344, 304, 290, 342, 298, 362, 340],
  [304, 290, 342, 306, 362, 340, 296],
  [70, 72, 136, 80, 66, 376, 126, 82, 138, 370, 372, 382],
  [71, 116, 128, 126, 136, 138],
  [83, 74, 116, 64, 128, 126, 76, 136, 138],
  [74, 376, 116, 64, 126, 76, 136, 138, 128],
  [75, 116, 130, 138, 126, 136],
  [289],
  [117],
  [297],
  [363, 306, 290, 304, 298]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [342, 306, 290, 304, 298],
  [343, 136],
  [64, 74, 136, 138, 126, 128, 376],
  [201, 290, 294, 304, 298],
  [209, 342],
  [216, 212, 342, 290, 294, 298, 304],
  [217],
  [218, 204, 200, 342, 208],
  [311, 382, 386, 370, 384, 376],
  [333, 130, 134, 138, 126, 136],
  [387, 136, 82, 66, 70, 126, 80, 138, 72],
  [328, 376, 136, 138, 126, 324, 318, 386, 134, 310, 130],
  [370, 382, 324, 318, 322, 376, 334, 332, 136, 66, 70, 126, 80, 138, 72, 82],
  [382, 376, 138, 136, 126, 324, 318, 322, 334, 332, 66, 70, 80, 72, 82],
  [129],
  [383],
  [372, 138, 136, 376, 386, 126],
  [329, 72, 126, 376, 138, 324, 318, 332, 136, 82],
  [130, 318, 126, 136, 386, 324, 376, 138, 332],
  [318, 332, 324, 386, 376, 136, 138, 126]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [134, 319, 310, 126, 136, 324, 138],
  [135],
  [319, 126, 136, 138],
  [376, 130, 126, 138, 324, 136],
  [218, 200, 318, 322, 324, 332, 342],
  [219, 377, 136],
  [201, 377, 136],
  [65, 376, 136, 126, 138, 372, 370],
  [376, 332, 138, 126, 324, 136],
  [327, 126, 136, 138],
  [377, 136],
  [325, 138, 126, 136],
  [138, 126, 136],
  [307, 202, 208, 212],
  [299],
  [163, 306, 290],
  [160, 156, 306, 154, 290, 146],
  [157, 212, 290],
  [178, 155, 114, 126, 132, 138, 162, 292, 304],
  [179, 124]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [161],
  [125],
  [213],
  [207, 307],
  [147],
  [115],
  [133],
  [307, 342],
  [136],
  [306],
  [155],
  [203],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 1, 5),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 10),
  (1, 2, 4, 12),
  (1, 2, 4, 13),
  (1, 2, 5, 6),
  (1, 2, 5, 9),
  (1, 2, 5, 10),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 6, 13),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 2, 6),
  (1, 4, 2, 7),
  (1, 4, 2, 8)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 12),
  (1, 4, 2, 13),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 7, 8),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 12),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 9, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 9, 11),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 11, 12),
  (1, 4, 11, 13),
  (1, 4, 12, 13),
  (1, 5, 0, 3),
  (1, 5, 0, 7),
  (1, 5, 1, 2),
  (1, 5, 1, 3),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 11),
  (1, 5, 1, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 7),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 10),
  (1, 5, 3, 11),
  (1, 5, 3, 13),
  (1, 5, 4, 7),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 11),
  (1, 5, 8, 11),
  (1, 5, 8, 13),
  (1, 5, 9, 11),
  (1, 5, 9, 13),
  (1, 5, 10, 11)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 10, 13),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 8),
  (1, 6, 0, 10),
  (1, 6, 0, 13),
  (1, 6, 2, 5),
  (1, 6, 2, 12),
  (1, 6, 4, 5),
  (1, 6, 4, 12),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 8, 9),
  (1, 6, 8, 12),
  (1, 6, 9, 10),
  (1, 6, 9, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 9, 13),
  (1, 6, 10, 12),
  (1, 6, 11, 12),
  (1, 6, 12, 13),
  (1, 7, 0, 2),
  (1, 7, 0, 3),
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 11),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 6),
  (1, 7, 2, 8),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 12),
  (1, 7, 3, 4),
  (1, 7, 3, 5),
  (1, 7, 3, 8),
  (1, 7, 3, 9)
]

def keysAtPart7 : Array (Key) := #[
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 4, 5),
  (1, 7, 4, 6),
  (1, 7, 4, 8),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 12),
  (1, 7, 5, 6),
  (1, 7, 5, 11),
  (1, 7, 6, 8),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 8, 9),
  (1, 7, 8, 11),
  (1, 7, 9, 11),
  (1, 7, 10, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 11, 12),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 6, 7),
  (1, 10, 6, 13),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 8, 9)
]

def keysAtPart9 : Array (Key) := #[
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 11, 1, 5),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 5, 6),
  (1, 11, 5, 8),
  (1, 11, 5, 9),
  (1, 11, 5, 10),
  (1, 11, 6, 7),
  (1, 11, 6, 8)
]

def keysAtPart10 : Array (Key) := #[
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 9, 12),
  (1, 11, 9, 13),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 12, 0, 3),
  (1, 12, 1, 2),
  (1, 12, 1, 3),
  (1, 12, 1, 4),
  (1, 12, 1, 11),
  (1, 12, 1, 13),
  (1, 12, 2, 3),
  (1, 12, 2, 8),
  (1, 12, 2, 10)
]

def keysAtPart11 : Array (Key) := #[
  (1, 12, 2, 13),
  (1, 12, 3, 4),
  (1, 12, 3, 8),
  (1, 12, 3, 9),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 4, 8),
  (1, 12, 4, 10),
  (1, 12, 4, 13),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 11, 13),
  (1, 13, 0, 3),
  (1, 13, 0, 6),
  (1, 13, 3, 4),
  (1, 13, 3, 8),
  (1, 13, 3, 9)
]

def keysAtPart12 : Array (Key) := #[
  (1, 13, 3, 10),
  (1, 13, 3, 11),
  (1, 13, 4, 6),
  (1, 13, 4, 9),
  (1, 13, 4, 10),
  (1, 13, 4, 11),
  (1, 13, 5, 6),
  (1, 13, 6, 8),
  (1, 13, 6, 9),
  (1, 13, 6, 10),
  (1, 13, 6, 11),
  (1, 13, 6, 12),
  (1, 13, 8, 9),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 10, 11),
  (2, 1827, 0, 0),
  (2, 5923, 0, 0),
  (2, 5537, 0, 0),
  (2, 13729, 0, 0)
]

def keysAtPart13 : Array (Key) := #[
  (2, 14773, 0, 0),
  (2, 12709, 0, 0),
  (2, 15029, 0, 0),
  (2, 5793, 0, 0),
  (2, 2325, 0, 0),
  (2, 10773, 0, 0),
  (2, 6693, 0, 0),
  (2, 1555, 0, 0),
  (2, 531, 0, 0),
  (2, 14901, 0, 0),
  (2, 595, 0, 0),
  (2, 1363, 0, 0),
  (2, 6837, 0, 0),
  (2, 3927, 0, 0),
  (2, 3667, 0, 0),
  (2, 3411, 0, 0),
  (2, 12961, 0, 0),
  (2, 12247, 0, 0),
  (2, 6741, 0, 0),
  (2, 13731, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 12215, 0, 0),
  (2, 16343, 0, 0),
  (2, 10019, 0, 0),
  (2, 10901, 0, 0),
  (2, 16183, 0, 0),
  (2, 4529, 0, 0),
  (2, 14115, 0, 0),
  (2, 7991, 0, 0),
  (2, 15777, 0, 0),
  (2, 1553, 0, 0),
  (2, 14769, 0, 0),
  (2, 13745, 0, 0),
  (2, 12721, 0, 0),
  (2, 4771, 0, 0),
  (2, 14997, 0, 0),
  (2, 8741, 0, 0),
  (2, 16279, 0, 0),
  (2, 10677, 0, 0),
  (2, 10805, 0, 0),
  (2, 12087, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(295, 142), (256, 144), (69, 0)],
  [(300, 146), (67, 141), (70, 143), (75, 145), (281, 0)],
  [(301, 148), (71, 143), (80, 147), (298, 0)],
  [(78, 145), (83, 147), (89, 149), (92, 155), (97, 163), (98, 167), (256, 0)],
  [(303, 159), (256, 146), (67, 141), (70, 143), (82, 157), (84, 161), (281, 0)],
  [(105, 169), (115, 179), (120, 187), (123, 193), (293, 0)],
  [(305, 195), (293, 192), (107, 173), (109, 177), (117, 185), (121, 189), (122, 191), (280, 0)],
  [(305, 195), (306, 186), (116, 185), (118, 189), (119, 193), (279, 0)],
  [(125, 197), (137, 207), (304, 166), (282, 146), (86, 0)],
  [(304, 166), (308, 203), (74, 143), (86, 147), (96, 157), (100, 161), (295, 306), (165, 289), (178, 295), (186, 303), (187, 305), (272, 208), (127, 197), (149, 207), (282, 0)],
  [(133, 201), (139, 203), (146, 205), (152, 209), (156, 213), (158, 219), (263, 0)],
  [(310, 215), (124, 201), (125, 203), (126, 205), (127, 209), (128, 219), (258, 0)],
  [(291, 370), (235, 365), (237, 373), (238, 381), (240, 385), (273, 0)],
  [(312, 382), (239, 371), (243, 373), (252, 381), (253, 385), (276, 0)],
  [(213, 339), (221, 345), (223, 355), (225, 359), (277, 0)],
  [(4, 59), (11, 65), (19, 69), (26, 75), (28, 77), (274, 0)],
  [(0, 59), (6, 65), (13, 69), (14, 75), (15, 77), (274, 0)],
  [(290, 384), (244, 373), (255, 387), (259, 0)],
  [(317, 382), (243, 373), (252, 381), (253, 385), (254, 387), (276, 0)],
  [(318, 370), (235, 365), (237, 373), (238, 381), (239, 383), (240, 385), (241, 387), (273, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(287, 342), (211, 337), (222, 353), (314, 0)],
  [(310, 215), (311, 197), (320, 362), (226, 343), (229, 345), (234, 359), (286, 0)],
  [(217, 343), (220, 363), (287, 0)],
  [(236, 365), (242, 373), (246, 375), (247, 381), (248, 383), (249, 385), (250, 387), (251, 389), (322, 341), (321, 356), (224, 343), (233, 363), (287, 0)],
  [(259, 370), (235, 365), (238, 381), (273, 0)],
  [(219, 341), (224, 343), (228, 345), (232, 359), (233, 363), (257, 0)],
  [(161, 289), (166, 295), (168, 299), (169, 303), (170, 305), (171, 307), (294, 0)],
  [(264, 296), (265, 306), (182, 0)],
  [(169, 291), (176, 295), (180, 297), (185, 305), (186, 307), (261, 0)],
  [(325, 357), (328, 303), (257, 358), (215, 339), (230, 353), (266, 0)],
  [(325, 357), (328, 303), (261, 294), (162, 289), (175, 299), (329, 344), (214, 339), (227, 353), (269, 0)],
  [(319, 64), (288, 76), (10, 0)],
  [(1, 59), (7, 65), (16, 69), (21, 75), (22, 77), (274, 0)],
  [(5, 59), (20, 69), (274, 0)],
  [(315, 81), (316, 67), (332, 71), (333, 83), (319, 72), (2, 59), (17, 69), (274, 0)],
  [(3, 59), (9, 65), (18, 69), (23, 73), (25, 77), (275, 0)],
  [(161, 291), (162, 295), (163, 297), (164, 305), (165, 307), (261, 0)],
  [(328, 303), (336, 289), (30, 115), (37, 125), (38, 127), (39, 129), (40, 131), (41, 133), (42, 137), (43, 139), (264, 296), (327, 298), (179, 0)],
  [(328, 303), (336, 289), (167, 291), (174, 295), (179, 299), (181, 305), (182, 307), (262, 0)],
  [(325, 357), (328, 303), (336, 289), (216, 339), (226, 343), (231, 353), (269, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(325, 357), (328, 303), (336, 289), (338, 297), (339, 363), (330, 340), (212, 339), (218, 353), (269, 0)],
  [(325, 357), (211, 337), (217, 341), (222, 353), (226, 363), (314, 0)],
  [(337, 117), (315, 81), (316, 67), (332, 71), (334, 76), (24, 73), (29, 83), (319, 0)],
  [(328, 303), (336, 289), (129, 203), (131, 209), (132, 213), (134, 217), (272, 0)],
  [(310, 215), (311, 197), (131, 201), (144, 205), (149, 207), (151, 213), (153, 217), (154, 219), (155, 221), (284, 0)],
  [(310, 215), (311, 197), (328, 303), (336, 289), (344, 209), (343, 201), (272, 202), (136, 205), (137, 207), (141, 219), (142, 221), (284, 0)],
  [(310, 215), (134, 201), (140, 203), (147, 205), (153, 209), (159, 219), (258, 0)],
  [(310, 215), (311, 197), (346, 217), (258, 202), (137, 207), (138, 213), (142, 221), (284, 0)],
  [(188, 319), (189, 323), (190, 325), (191, 329), (192, 333), (193, 335), (291, 0)],
  [(337, 117), (192, 311), (200, 321), (206, 325), (209, 329), (271, 0)],
  [(241, 371), (245, 373), (250, 377), (254, 383), (331, 0)],
  [(337, 117), (349, 333), (271, 320), (198, 323), (201, 335), (313, 0)],
  [(331, 372), (350, 387), (244, 385), (292, 0)],
  [(350, 387), (352, 370), (237, 373), (240, 385), (324, 0)],
  [(328, 303), (336, 289), (338, 297), (32, 115), (45, 125), (51, 127), (55, 131), (56, 133), (57, 137), (58, 139), (264, 0)],
  [(239, 371), (243, 373), (248, 377), (252, 381), (253, 385), (254, 387), (276, 0)],
  [(355, 383), (259, 370), (324, 384), (240, 0)],
  [(337, 117), (354, 129), (355, 383), (203, 323), (210, 335), (315, 81), (316, 67), (332, 71), (353, 0)],
  [(328, 303), (336, 289), (337, 117), (338, 297), (354, 129), (355, 383), (356, 372), (335, 75), (237, 371), (244, 385), (342, 64), (348, 311), (8, 73), (12, 83), (357, 329), (351, 134), (34, 115), (48, 125), (61, 133), (264, 0)],
  [(337, 117), (354, 129), (355, 383), (356, 372), (358, 130), (237, 371), (244, 385), (46, 125), (59, 133), (60, 135), (348, 311), (268, 326), (202, 323), (208, 335), (292, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(337, 117), (354, 129), (194, 321), (196, 327), (197, 329), (270, 132), (267, 124), (47, 0)],
  [(328, 303), (336, 289), (338, 297), (34, 115), (48, 125), (53, 127), (60, 131), (61, 133), (64, 137), (65, 139), (264, 0)],
  [(361, 135), (188, 311), (195, 325), (360, 0)],
  [(337, 117), (354, 129), (361, 135), (362, 319), (335, 75), (315, 81), (316, 67), (332, 71), (349, 333), (342, 64), (358, 386), (8, 73), (12, 83), (350, 0)],
  [(310, 215), (346, 217), (344, 209), (285, 202), (347, 204), (136, 0)],
  [(346, 217), (150, 207), (157, 213), (160, 221), (323, 0)],
  [(346, 217), (130, 207), (132, 213), (135, 221), (323, 0)],
  [(355, 383), (6, 67), (7, 71), (8, 73), (10, 77), (11, 81), (12, 83), (288, 0)],
  [(337, 117), (354, 129), (355, 383), (362, 319), (315, 81), (316, 67), (332, 71), (359, 386), (241, 371), (245, 373), (255, 385), (367, 65), (342, 74), (23, 73), (27, 83), (290, 0)],
  [(196, 319), (202, 323), (204, 325), (207, 333), (341, 343), (368, 376), (365, 219), (366, 201), (364, 0)],
  [(310, 215), (311, 197), (346, 217), (355, 383), (236, 365), (242, 373), (246, 375), (247, 381), (249, 385), (250, 387), (251, 389), (341, 343), (365, 219), (366, 201), (322, 341), (287, 362), (344, 209), (229, 345), (234, 359), (347, 204), (143, 207), (145, 213), (148, 221), (286, 0)],
  [(337, 117), (354, 129), (361, 135), (190, 311), (199, 321), (204, 327), (205, 329), (270, 132), (267, 124), (47, 0)],
  [(337, 117), (354, 129), (361, 135), (369, 327), (370, 377), (371, 325), (363, 130), (368, 332), (33, 115), (46, 125), (209, 329), (289, 0)],
  [(328, 303), (336, 289), (346, 217), (171, 291), (178, 295), (184, 299), (187, 305), (272, 0)],
  [(328, 303), (336, 289), (338, 297), (168, 291), (175, 295), (183, 305), (184, 307), (260, 0)],
  [(328, 303), (336, 289), (374, 299), (73, 143), (85, 147), (94, 155), (95, 157), (99, 161), (298, 0)],
  [(303, 159), (328, 303), (336, 289), (374, 299), (375, 163), (298, 142), (302, 166), (74, 0)],
  [(310, 215), (346, 217), (374, 299), (77, 145), (88, 149), (91, 155), (95, 163), (309, 0)],
  [(303, 159), (305, 195), (328, 303), (336, 289), (354, 129), (374, 299), (68, 141), (76, 145), (81, 147), (87, 149), (307, 168), (101, 175), (103, 185), (104, 189), (278, 0)],
  [(305, 195), (102, 169), (106, 173), (108, 177), (110, 185), (111, 187), (112, 189), (113, 191), (114, 193), (296, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(79, 145), (84, 147), (90, 149), (93, 155), (99, 163), (100, 167), (256, 0)],
  [(44, 127), (49, 137), (50, 139), (372, 0)],
  [(310, 215), (132, 201), (138, 203), (145, 205), (151, 209), (157, 219), (258, 0)],
  [(382, 213), (137, 203), (149, 209), (373, 0)],
  [(303, 159), (380, 161), (67, 141), (70, 143), (75, 145), (80, 149), (81, 155), (82, 157), (85, 163), (86, 167), (281, 0)],
  [(31, 127), (35, 137), (36, 139), (372, 0)],
  [(52, 127), (62, 137), (63, 139), (372, 0)],
  [(346, 217), (374, 299), (382, 213), (171, 291), (178, 295), (187, 305), (345, 0)],
  [(328, 303), (336, 289), (354, 129), (374, 299), (381, 125), (385, 115), (386, 133), (341, 343), (326, 291), (387, 307), (283, 294), (340, 304), (177, 0)],
  [(303, 159), (305, 195), (328, 303), (336, 289), (338, 297), (354, 129), (374, 299), (380, 161), (381, 125), (382, 213), (384, 147), (385, 115), (386, 133), (388, 136), (379, 179), (326, 291), (54, 127), (66, 139), (307, 168), (375, 163), (377, 157), (101, 175), (103, 185), (104, 189), (376, 154), (68, 141), (72, 143), (76, 145), (87, 149), (297, 294), (172, 293), (177, 305), (278, 0)],
  [(381, 125), (385, 115), (386, 133), (388, 136), (389, 306), (94, 163), (379, 179), (54, 127), (66, 139), (173, 293), (187, 305), (378, 0)],
  [(310, 215), (311, 197), (346, 217), (382, 213), (384, 147), (390, 155), (129, 201), (136, 205), (137, 207), (141, 219), (299, 0)],
  [(310, 215), (311, 197), (346, 217), (354, 129), (374, 299), (381, 125), (382, 213), (384, 147), (385, 115), (386, 133), (389, 306), (390, 155), (391, 203), (326, 291), (178, 295), (187, 305), (383, 207), (373, 208), (343, 201), (144, 205), (154, 219), (299, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 340 then (if i < 320 then hintsAtPart0[i-300]?.getD [] else hintsAtPart1[i-320]?.getD []) else (if i < 360 then hintsAtPart2[i-340]?.getD [] else (if i < 380 then hintsAtPart3[i-360]?.getD [] else hintsAtPart4[i-380]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (300+i)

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
theorem allSeedsChunk288 : (List.range' 288 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 300) : testSeed i = true := by
  have partition : List.range 300 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 12) := by decide +kernel
  have all : (List.range 300).all testSeed = true := by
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
theorem allRupChunk60 : (List.range' 60 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk72 : (List.range' 72 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk84 : (List.range' 84 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 93) : testRup i = true := by
  have partition : List.range 93 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 9) := by decide +kernel
  have all : (List.range 93).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 300 392 allSeeds
  · intro j lo hi
    have check := allRup (j-300) (by omega)
    have e : 300+(j-300) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29969_aux

theorem PEqualNP.Outside.L_lib_29969 :
    let N : List (List ℕ) := [[4, 5], [8, 9], [0, 11], [5, 6], [3, 5], [6, 12], [1, 7], [1, 13], [0, 2, 9, 10], [0, 2, 10], [0, 2], [0, 4], [6, 7], [1, 2]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29969_aux.verified M hM
