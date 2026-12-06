import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30661_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [6, 7], [7, 17], [8, 9], [9, 18], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [7, 8], [9, 10], [0, 1]]
def n : ℕ := 20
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
  [121, 125],
  [121, 133],
  [121, 135],
  [121, 139],
  [121, 143],
  [121, 145],
  [121, 149],
  [121, 151],
  [121, 153],
  [121, 155],
  [123, 125],
  [125, 133],
  [125, 135],
  [125, 137],
  [125, 139],
  [125, 141],
  [125, 143],
  [125, 145],
  [125, 147],
  [125, 149]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [125, 151],
  [125, 153],
  [125, 155],
  [125, 157],
  [125, 159],
  [133, 143],
  [133, 151],
  [135, 143],
  [135, 145],
  [135, 149],
  [135, 151],
  [135, 153],
  [137, 143],
  [139, 143],
  [139, 145],
  [139, 149],
  [139, 151],
  [139, 153],
  [143, 145],
  [143, 149]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [143, 153],
  [143, 155],
  [145, 151],
  [145, 153],
  [149, 151],
  [151, 155],
  [201, 203],
  [201, 205],
  [201, 207],
  [201, 209],
  [201, 217],
  [201, 219],
  [201, 221],
  [201, 225],
  [201, 227],
  [201, 229],
  [201, 231],
  [201, 233],
  [201, 235],
  [201, 237]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [201, 239],
  [203, 205],
  [203, 209],
  [203, 225],
  [203, 229],
  [203, 233],
  [205, 207],
  [205, 217],
  [205, 219],
  [205, 221],
  [205, 225],
  [205, 227],
  [205, 231],
  [205, 235],
  [205, 237],
  [205, 239],
  [207, 209],
  [207, 219],
  [207, 225],
  [207, 229]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [207, 233],
  [209, 217],
  [209, 219],
  [209, 221],
  [209, 225],
  [209, 227],
  [209, 231],
  [209, 235],
  [209, 237],
  [209, 239],
  [217, 219],
  [217, 225],
  [217, 229],
  [217, 233],
  [219, 221],
  [219, 225],
  [219, 229],
  [219, 231],
  [219, 233],
  [219, 235]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [219, 239],
  [221, 225],
  [221, 229],
  [221, 233],
  [225, 227],
  [225, 229],
  [225, 231],
  [225, 233],
  [225, 235],
  [225, 237],
  [225, 239],
  [227, 229],
  [227, 233],
  [229, 231],
  [229, 233],
  [229, 235],
  [229, 237],
  [229, 239],
  [231, 233],
  [233, 235]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [233, 237],
  [233, 239],
  [281, 283],
  [281, 285],
  [281, 287],
  [281, 289],
  [281, 291],
  [281, 293],
  [281, 301],
  [281, 303],
  [281, 305],
  [281, 307],
  [281, 309],
  [281, 311],
  [281, 313],
  [281, 315],
  [281, 317],
  [281, 319],
  [283, 285],
  [283, 289]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [283, 293],
  [283, 305],
  [283, 309],
  [283, 313],
  [283, 315],
  [285, 287],
  [285, 291],
  [285, 293],
  [285, 301],
  [285, 303],
  [285, 305],
  [285, 307],
  [285, 311],
  [285, 313],
  [285, 315],
  [285, 317],
  [285, 319],
  [287, 289],
  [287, 293],
  [287, 305]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [287, 309],
  [287, 313],
  [287, 315],
  [289, 291],
  [289, 301],
  [289, 303],
  [289, 305],
  [289, 307],
  [289, 311],
  [289, 317],
  [289, 319],
  [291, 293],
  [291, 305],
  [291, 309],
  [291, 313],
  [291, 315],
  [293, 301],
  [293, 303],
  [293, 305],
  [293, 307]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [293, 311],
  [293, 317],
  [293, 319],
  [301, 305],
  [301, 309],
  [301, 313],
  [301, 315],
  [303, 305],
  [303, 309],
  [303, 313],
  [303, 315],
  [305, 307],
  [305, 309],
  [305, 311],
  [305, 313],
  [305, 315],
  [305, 317],
  [305, 319],
  [307, 309],
  [307, 313]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [307, 315],
  [309, 311],
  [309, 317],
  [309, 319],
  [311, 313],
  [311, 315],
  [313, 317],
  [313, 319],
  [315, 317],
  [315, 319],
  [363, 365],
  [363, 369],
  [363, 373],
  [363, 377],
  [363, 385],
  [363, 389],
  [363, 393],
  [363, 395],
  [363, 397],
  [365, 367]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [365, 371],
  [365, 375],
  [365, 383],
  [365, 387],
  [365, 399],
  [367, 369],
  [367, 373],
  [367, 377],
  [367, 385],
  [367, 389],
  [367, 393],
  [367, 395],
  [367, 397],
  [369, 371],
  [369, 375],
  [369, 383],
  [369, 387],
  [369, 399],
  [371, 373],
  [371, 377]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [371, 385],
  [371, 389],
  [371, 393],
  [371, 395],
  [371, 397],
  [373, 375],
  [373, 383],
  [373, 387],
  [373, 399],
  [375, 377],
  [375, 385],
  [375, 389],
  [375, 393],
  [375, 395],
  [375, 397],
  [377, 383],
  [377, 385],
  [377, 387],
  [377, 399],
  [383, 385]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [383, 389],
  [383, 393],
  [383, 395],
  [383, 397],
  [385, 387],
  [385, 391],
  [385, 395],
  [385, 397],
  [385, 399],
  [387, 389],
  [387, 393],
  [387, 395],
  [387, 397],
  [389, 399],
  [391, 397],
  [393, 399],
  [395, 397],
  [395, 399],
  [397, 399],
  [521, 543]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [521, 549],
  [529, 543],
  [531, 543],
  [531, 549],
  [533, 543],
  [535, 543],
  [535, 549],
  [537, 543],
  [539, 543],
  [539, 549],
  [543, 545],
  [543, 549],
  [543, 551],
  [543, 553],
  [543, 555],
  [543, 557],
  [549, 551],
  [364, 368, 372, 376, 384, 388, 392, 394, 396],
  [284, 288, 292, 308, 310, 312, 314, 362, 366, 370, 374, 382, 384, 386, 396, 398],
  [204, 208, 224, 228, 232, 234, 280, 282, 286, 290, 300, 302, 306, 310, 316, 318]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [120, 124, 134, 138, 142, 144, 148],
  [120, 124, 134, 138, 142, 150],
  [120, 124, 132, 134, 136, 138, 144, 148, 152, 154],
  [120, 124, 142, 150, 202, 206, 216, 218, 220, 224, 226, 228, 232, 234, 236, 238],
  [120, 124, 142, 144, 148, 202, 206, 216, 218, 220, 226, 230, 232, 234, 236, 238],
  [204, 208, 228, 230, 232, 234, 280, 282, 286, 290, 300, 302, 304, 306, 316, 318],
  [200, 204, 208, 218, 224, 228, 232],
  [132, 134, 148, 152, 154, 280, 282, 284, 286, 300, 302, 304, 306, 310, 316, 318],
  [124, 142, 148, 200, 202, 206, 216, 218, 220, 224, 226, 230, 232, 234, 236, 238],
  [124, 142, 150, 152, 200, 202, 206, 216, 218, 220, 224, 226, 228, 234, 236, 238],
  [284, 288, 292, 308, 312, 314, 316, 362, 366, 370, 374, 382, 384, 386, 390, 398],
  [280, 284, 288, 292, 304, 308, 312, 314],
  [284, 288, 292, 304, 308, 312, 314, 316, 362, 366, 370, 374, 382, 386, 390, 398],
  [124, 132, 134, 138, 144, 148, 150, 152, 154, 362, 366, 376, 382, 386, 396, 398],
  [120, 122, 132, 134, 136, 138, 140, 144, 146, 150, 152, 154, 156, 158, 542, 548],
  [520, 528, 530, 532, 534, 536, 538, 544, 548, 550, 552, 554, 556],
  [520, 530, 534, 538, 542, 550],
  [205, 216, 124, 152, 142, 150, 218, 220, 224, 226, 228, 234, 236, 238],
  [216, 218, 124, 152, 142, 150, 220, 224, 226, 228, 234, 236, 238, 232, 280, 282, 286, 290, 300, 302, 306, 310, 316, 318],
  [218, 220, 228, 232, 124, 152, 142, 150, 224, 226, 234, 236, 238, 280, 282, 286, 290, 300, 302, 306, 310, 316, 318]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [219, 224, 228, 232, 234, 280, 282, 286, 290, 300, 302, 306, 310, 316, 318],
  [224, 226, 232, 234, 280, 282, 286, 290, 300, 302, 306, 310, 316, 318, 124, 152, 142, 150, 228, 236, 238],
  [225, 228, 230, 232, 234, 280, 282, 286, 290, 300, 302, 304, 306, 316, 318],
  [228, 230, 232, 234, 280, 282, 286, 290, 300, 302, 304, 306, 316, 318, 310, 124, 152, 142, 150, 236, 238],
  [235],
  [311],
  [291],
  [307],
  [239, 230, 232, 228, 280, 282, 286, 300, 302, 304, 316, 318],
  [143, 282, 280, 284, 286, 300, 302, 304, 316, 318],
  [151, 148, 152, 280, 282, 284, 286, 300, 302, 304, 316, 318],
  [125, 154, 152, 148, 280, 282, 284, 286, 300, 302, 304, 316, 318],
  [237, 230, 232, 228, 280, 282, 286, 300, 302, 304, 316, 318],
  [125, 148, 152, 280, 282, 284, 286, 300, 302, 304, 316, 318],
  [230, 232, 228, 304, 302, 300, 286, 316, 318, 282, 152, 150, 124, 142, 280],
  [231, 150, 142, 152, 124],
  [148, 152, 228, 304, 302, 300, 286, 316, 318, 282, 280, 284],
  [149],
  [233, 152, 124, 142, 150],
  [303]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [283],
  [229, 142, 124],
  [217],
  [124, 206, 232, 218, 200, 224, 226, 230, 220, 202, 236, 238],
  [287],
  [207],
  [319],
  [153],
  [300, 142, 280, 304, 316, 284],
  [301],
  [284, 316, 304, 280],
  [399],
  [395, 308, 312, 314, 316, 284, 288, 292],
  [374, 366, 312, 314, 316, 284, 288, 292, 308, 382, 384, 386, 362, 370],
  [375],
  [393, 308, 316, 284, 288, 312, 292, 314, 384],
  [371],
  [373, 308, 284, 288, 314, 312, 292, 384, 316],
  [387],
  [389, 308, 288, 314, 292, 396, 384, 312, 284]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [363, 388, 392, 384, 372, 394, 396],
  [365, 308, 288, 314, 292, 396, 384, 312, 284, 362],
  [367, 388, 392, 384, 372, 394, 364, 396],
  [308, 312, 392, 384, 372, 396, 284, 288, 314, 292, 394],
  [313],
  [293],
  [315],
  [384, 288, 284, 316, 308],
  [551, 122, 120, 136, 138, 140, 144, 146, 150, 154, 156, 158, 132, 134],
  [548, 122, 120, 136, 138, 140, 144, 146, 150, 154, 156, 158, 132, 134],
  [125],
  [138, 120, 144, 134],
  [239],
  [221],
  [200, 208, 224, 218, 228, 232],
  [143],
  [201, 120],
  [218, 224, 232, 200],
  [145],
  [317]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [224, 232, 280, 200],
  [232, 280, 120],
  [151],
  [281],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 14),
  (1, 3, 0, 15),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 1, 2),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19),
  (1, 3, 6, 11),
  (1, 3, 6, 15),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 16),
  (1, 3, 8, 11),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 14),
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 11, 12),
  (1, 3, 11, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 11, 16),
  (1, 3, 11, 17),
  (1, 3, 12, 15),
  (1, 3, 12, 16),
  (1, 3, 14, 15),
  (1, 3, 15, 17),
  (1, 5, 0, 1),
  (1, 5, 0, 2),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 0, 18)
]

def keysAtPart3 : Array (Key) := #[
  (1, 5, 0, 19),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 12),
  (1, 5, 1, 14),
  (1, 5, 1, 16),
  (1, 5, 2, 3),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 15),
  (1, 5, 2, 17),
  (1, 5, 2, 18),
  (1, 5, 2, 19),
  (1, 5, 3, 4),
  (1, 5, 3, 9),
  (1, 5, 3, 12),
  (1, 5, 3, 14)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 3, 16),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 15),
  (1, 5, 4, 17),
  (1, 5, 4, 18),
  (1, 5, 4, 19),
  (1, 5, 8, 9),
  (1, 5, 8, 12),
  (1, 5, 8, 14),
  (1, 5, 8, 16),
  (1, 5, 9, 10),
  (1, 5, 9, 12),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 16),
  (1, 5, 9, 17)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 9, 19),
  (1, 5, 10, 12),
  (1, 5, 10, 14),
  (1, 5, 10, 16),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 5, 12, 15),
  (1, 5, 12, 16),
  (1, 5, 12, 17),
  (1, 5, 12, 18),
  (1, 5, 12, 19),
  (1, 5, 13, 14),
  (1, 5, 13, 16),
  (1, 5, 14, 15),
  (1, 5, 14, 16),
  (1, 5, 14, 17),
  (1, 5, 14, 18),
  (1, 5, 14, 19),
  (1, 5, 15, 16),
  (1, 5, 16, 17)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 16, 18),
  (1, 5, 16, 19),
  (1, 7, 0, 1),
  (1, 7, 0, 2),
  (1, 7, 0, 3),
  (1, 7, 0, 4),
  (1, 7, 0, 5),
  (1, 7, 0, 6),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 0, 15),
  (1, 7, 0, 16),
  (1, 7, 0, 17),
  (1, 7, 0, 18),
  (1, 7, 0, 19),
  (1, 7, 1, 2),
  (1, 7, 1, 4)
]

def keysAtPart7 : Array (Key) := #[
  (1, 7, 1, 6),
  (1, 7, 1, 12),
  (1, 7, 1, 14),
  (1, 7, 1, 16),
  (1, 7, 1, 17),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 6),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 15),
  (1, 7, 2, 16),
  (1, 7, 2, 17),
  (1, 7, 2, 18),
  (1, 7, 2, 19),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 12)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 3, 14),
  (1, 7, 3, 16),
  (1, 7, 3, 17),
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 15),
  (1, 7, 4, 18),
  (1, 7, 4, 19),
  (1, 7, 5, 6),
  (1, 7, 5, 12),
  (1, 7, 5, 14),
  (1, 7, 5, 16),
  (1, 7, 5, 17),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 6, 15),
  (1, 7, 6, 18),
  (1, 7, 6, 19),
  (1, 7, 10, 12),
  (1, 7, 10, 14),
  (1, 7, 10, 16),
  (1, 7, 10, 17),
  (1, 7, 11, 12),
  (1, 7, 11, 14),
  (1, 7, 11, 16),
  (1, 7, 11, 17),
  (1, 7, 12, 13),
  (1, 7, 12, 14),
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 12, 17),
  (1, 7, 12, 18),
  (1, 7, 12, 19),
  (1, 7, 13, 14),
  (1, 7, 13, 16)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 13, 17),
  (1, 7, 14, 15),
  (1, 7, 14, 18),
  (1, 7, 14, 19),
  (1, 7, 15, 16),
  (1, 7, 15, 17),
  (1, 7, 16, 18),
  (1, 7, 16, 19),
  (1, 7, 17, 18),
  (1, 7, 17, 19),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 12),
  (1, 9, 1, 14),
  (1, 9, 1, 16),
  (1, 9, 1, 17),
  (1, 9, 1, 18),
  (1, 9, 2, 3)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 2, 5),
  (1, 9, 2, 7),
  (1, 9, 2, 11),
  (1, 9, 2, 13),
  (1, 9, 2, 19),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 12),
  (1, 9, 3, 14),
  (1, 9, 3, 16),
  (1, 9, 3, 17),
  (1, 9, 3, 18),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 11),
  (1, 9, 4, 13),
  (1, 9, 4, 19),
  (1, 9, 5, 6),
  (1, 9, 5, 8)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 5, 12),
  (1, 9, 5, 14),
  (1, 9, 5, 16),
  (1, 9, 5, 17),
  (1, 9, 5, 18),
  (1, 9, 6, 7),
  (1, 9, 6, 11),
  (1, 9, 6, 13),
  (1, 9, 6, 19),
  (1, 9, 7, 8),
  (1, 9, 7, 12),
  (1, 9, 7, 14),
  (1, 9, 7, 16),
  (1, 9, 7, 17),
  (1, 9, 7, 18),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 19),
  (1, 9, 11, 12)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 11, 14),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 18),
  (1, 9, 12, 13),
  (1, 9, 12, 15),
  (1, 9, 12, 17),
  (1, 9, 12, 18),
  (1, 9, 12, 19),
  (1, 9, 13, 14),
  (1, 9, 13, 16),
  (1, 9, 13, 17),
  (1, 9, 13, 18),
  (1, 9, 14, 19),
  (1, 9, 15, 18),
  (1, 9, 16, 19),
  (1, 9, 17, 18),
  (1, 9, 17, 19),
  (1, 9, 18, 19),
  (1, 13, 0, 11)
]

def keysAtPart14 : Array (Key) := #[
  (1, 13, 0, 14),
  (1, 13, 4, 11),
  (1, 13, 5, 11),
  (1, 13, 5, 14),
  (1, 13, 6, 11),
  (1, 13, 7, 11),
  (1, 13, 7, 14),
  (1, 13, 8, 11),
  (1, 13, 9, 11),
  (1, 13, 9, 14),
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 11, 15),
  (1, 13, 11, 16),
  (1, 13, 11, 17),
  (1, 13, 11, 18),
  (1, 13, 14, 15),
  (2, 480597, 0, 0),
  (2, 246612, 0, 0),
  (2, 217300, 0, 0)
]

def keysAtPart15 : Array (Key) := #[
  (2, 1025354, 0, 0),
  (2, 1013066, 0, 0),
  (2, 218101, 0, 0),
  (2, 1013706, 0, 0),
  (2, 1025994, 0, 0),
  (2, 245972, 0, 0),
  (2, 86741, 0, 0),
  (2, 213232, 0, 0),
  (2, 1030091, 0, 0),
  (2, 948171, 0, 0),
  (2, 475988, 0, 0),
  (2, 217941, 0, 0),
  (2, 480084, 0, 0),
  (2, 250612, 0, 0),
  (2, 1030131, 0, 0),
  (2, 513021, 0, 0),
  (2, 1013074, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(47, 201), (61, 203), (66, 207), (309, 0)],
  [(317, 205), (299, 208), (49, 201), (62, 203), (76, 207), (309, 0)],
  [(318, 216), (67, 205), (81, 209), (299, 0)],
  [(68, 205), (82, 209), (299, 0)],
  [(320, 219), (319, 220), (69, 205), (83, 209), (299, 0)],
  [(70, 205), (84, 209), (305, 0)],
  [(322, 225), (321, 226), (71, 205), (85, 209), (299, 0)],
  [(58, 201), (73, 205), (87, 209), (99, 219), (108, 225), (115, 229), (119, 233), (306, 0)],
  [(133, 281), (152, 285), (168, 289), (180, 293), (193, 305), (201, 309), (204, 313), (205, 315), (311, 0)],
  [(126, 281), (146, 285), (163, 289), (171, 293), (172, 305), (173, 309), (174, 313), (175, 315), (311, 0)],
  [(131, 281), (151, 285), (167, 289), (179, 293), (191, 305), (198, 309), (199, 313), (200, 315), (311, 0)],
  [(324, 235), (326, 291), (327, 307), (75, 205), (89, 209), (305, 0)],
  [(4, 121), (16, 125), (25, 133), (27, 135), (32, 137), (33, 139), (38, 145), (39, 149), (40, 153), (41, 155), (302, 0)],
  [(325, 311), (327, 307), (26, 133), (30, 135), (45, 155), (307, 0)],
  [(325, 311), (327, 307), (11, 133), (12, 135), (307, 0)],
  [(324, 235), (326, 291), (327, 307), (74, 205), (88, 209), (305, 0)],
  [(22, 155), (331, 0)],
  [(324, 235), (325, 311), (326, 291), (327, 307), (328, 239), (332, 237), (323, 0)],
  [(56, 201), (72, 205), (86, 209), (97, 219), (106, 225), (113, 229), (118, 233), (306, 0)],
  [(324, 235), (329, 143), (330, 151), (333, 125), (335, 231), (334, 232), (57, 201), (65, 203), (80, 207), (93, 217), (98, 219), (103, 221), (107, 225), (112, 227), (120, 237), (121, 239), (309, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(6, 121), (19, 125), (29, 135), (35, 139), (39, 143), (44, 151), (301, 0)],
  [(324, 235), (57, 201), (65, 203), (80, 207), (93, 217), (98, 219), (103, 221), (107, 225), (112, 227), (114, 229), (120, 237), (121, 239), (309, 0)],
  [(129, 281), (149, 285), (165, 289), (177, 293), (187, 305), (188, 309), (189, 313), (190, 315), (311, 0)],
  [(122, 281), (138, 285), (139, 289), (140, 293), (141, 305), (142, 309), (143, 313), (144, 315), (311, 0)],
  [(324, 235), (337, 149), (55, 201), (64, 203), (79, 207), (92, 217), (96, 219), (102, 221), (105, 225), (111, 227), (113, 231), (114, 233), (116, 237), (117, 239), (308, 0)],
  [(50, 201), (67, 205), (81, 209), (90, 219), (91, 225), (92, 229), (93, 233), (306, 0)],
  [(324, 235), (337, 149), (342, 217), (308, 142), (4, 121), (25, 133), (27, 135), (32, 137), (33, 139), (38, 145), (40, 153), (41, 155), (302, 0)],
  [(124, 281), (145, 285), (157, 289), (158, 293), (159, 305), (160, 309), (161, 313), (162, 315), (311, 0)],
  [(48, 201), (66, 205), (76, 209), (77, 219), (78, 225), (79, 229), (80, 233), (306, 0)],
  [(137, 281), (156, 285), (170, 289), (182, 293), (197, 305), (203, 309), (207, 313), (209, 315), (311, 0)],
  [(337, 149), (8, 121), (21, 125), (31, 135), (37, 139), (40, 143), (43, 145), (300, 0)],
  [(337, 149), (339, 303), (340, 283), (344, 287), (346, 319), (347, 153), (333, 125), (336, 228), (341, 0)],
  [(128, 281), (148, 285), (164, 289), (176, 293), (183, 305), (184, 309), (185, 313), (186, 315), (311, 0)],
  [(339, 303), (340, 283), (344, 287), (346, 319), (349, 301), (329, 143), (348, 0)],
  [(224, 365), (237, 369), (248, 373), (258, 377), (268, 385), (273, 389), (275, 393), (277, 395), (278, 397), (297, 0)],
  [(325, 311), (351, 399), (217, 363), (231, 367), (243, 371), (253, 375), (262, 383), (266, 385), (271, 387), (276, 397), (298, 0)],
  [(325, 311), (351, 399), (298, 396), (310, 390), (274, 0)],
  [(221, 365), (234, 369), (245, 373), (249, 377), (250, 385), (251, 389), (252, 393), (253, 395), (254, 397), (297, 0)],
  [(354, 375), (216, 363), (230, 367), (242, 371), (261, 383), (270, 387), (353, 0)],
  [(220, 365), (233, 369), (238, 373), (239, 377), (240, 385), (241, 389), (242, 393), (243, 395), (244, 397), (297, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(354, 375), (356, 371), (212, 363), (226, 367), (246, 383), (247, 387), (353, 0)],
  [(223, 365), (236, 369), (247, 373), (257, 377), (264, 385), (269, 389), (270, 393), (271, 395), (272, 397), (297, 0)],
  [(325, 311), (351, 399), (354, 375), (356, 371), (358, 387), (215, 363), (229, 367), (260, 383), (298, 0)],
  [(210, 365), (211, 369), (213, 377), (297, 0)],
  [(325, 311), (351, 399), (354, 375), (356, 371), (358, 387), (219, 367), (222, 383), (298, 0)],
  [(225, 369), (227, 377), (297, 0)],
  [(325, 311), (351, 399), (354, 375), (356, 371), (358, 387), (359, 389), (360, 363), (361, 365), (362, 367), (298, 382), (235, 369), (255, 377), (297, 0)],
  [(134, 281), (153, 285), (194, 305), (206, 317), (350, 0)],
  [(127, 281), (147, 285), (178, 305), (181, 317), (350, 0)],
  [(135, 281), (154, 285), (195, 305), (208, 317), (350, 0)],
  [(354, 375), (356, 371), (358, 387), (364, 313), (365, 293), (366, 315), (352, 395), (355, 393), (357, 373), (363, 396), (218, 363), (232, 367), (263, 383), (353, 0)],
  [(347, 153), (292, 543), (296, 549), (314, 0)],
  [(347, 153), (368, 551), (314, 542), (279, 521), (281, 529), (282, 531), (284, 533), (285, 535), (287, 537), (288, 539), (290, 545), (293, 553), (294, 555), (295, 557), (315, 0)],
  [(0, 121), (10, 123), (11, 133), (12, 135), (13, 137), (14, 139), (15, 141), (17, 145), (18, 147), (20, 151), (22, 155), (23, 157), (24, 159), (368, 551), (369, 548), (280, 521), (283, 531), (286, 535), (289, 539), (291, 543), (316, 0)],
  [(337, 149), (347, 153), (370, 125), (300, 142), (25, 133), (32, 137), (41, 155), (302, 0)],
  [(60, 201), (75, 205), (89, 209), (100, 219), (110, 225), (117, 229), (121, 233), (306, 0)],
  [(52, 201), (69, 205), (83, 209), (94, 219), (101, 225), (102, 229), (103, 233), (306, 0)],
  [(345, 207), (370, 125), (372, 239), (373, 221), (306, 204), (61, 203), (71, 227), (72, 231), (74, 237), (343, 0)],
  [(4, 121), (27, 135), (33, 139), (38, 145), (371, 0)],
  [(324, 235), (337, 149), (342, 217), (345, 207), (370, 125), (372, 239), (373, 221), (375, 143), (46, 203), (51, 219), (53, 225), (54, 227), (55, 229), (56, 231), (57, 233), (59, 237), (303, 150), (304, 144), (42, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(324, 235), (337, 149), (342, 217), (345, 207), (370, 125), (372, 239), (373, 221), (375, 143), (341, 229), (374, 208), (62, 203), (85, 227), (86, 231), (88, 237), (308, 0)],
  [(370, 125), (375, 143), (5, 121), (28, 135), (34, 139), (42, 151), (301, 0)],
  [(364, 313), (365, 293), (366, 315), (136, 281), (155, 285), (169, 289), (196, 305), (202, 309), (311, 0)],
  [(324, 235), (325, 311), (326, 291), (327, 307), (339, 303), (340, 283), (344, 287), (346, 319), (349, 301), (370, 125), (375, 143), (379, 317), (377, 218), (341, 229), (320, 0)],
  [(324, 235), (337, 149), (342, 217), (345, 207), (370, 125), (372, 239), (373, 221), (375, 143), (378, 145), (376, 201), (380, 224), (63, 203), (95, 219), (104, 227), (106, 231), (109, 237), (304, 0)],
  [(337, 149), (370, 125), (375, 143), (378, 145), (7, 121), (30, 135), (36, 139), (300, 0)],
  [(351, 399), (354, 375), (356, 371), (358, 387), (364, 313), (365, 293), (366, 315), (379, 317), (123, 285), (125, 289), (130, 305), (132, 309), (367, 384), (214, 363), (228, 367), (259, 383), (265, 391), (312, 0)],
  [(337, 149), (339, 303), (340, 283), (344, 287), (346, 319), (347, 153), (349, 301), (351, 399), (358, 387), (370, 125), (375, 143), (378, 145), (379, 317), (382, 151), (383, 281), (341, 229), (335, 231), (338, 233), (334, 304), (381, 120), (150, 285), (166, 289), (192, 309), (1, 133), (2, 135), (3, 139), (9, 155), (367, 384), (214, 363), (228, 367), (256, 377), (259, 383), (267, 397), (313, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 357 then (if i < 337 then hintsAtPart0[i-317]?.getD [] else hintsAtPart1[i-337]?.getD []) else (if i < 377 then hintsAtPart2[i-357]?.getD [] else hintsAtPart3[i-377]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (317+i)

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
theorem allSeedsChunk304 : (List.range' 304 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 317) : testSeed i = true := by
  have partition : List.range 317 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 13) := by decide +kernel
  have all : (List.range 317).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304]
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
theorem allRupChunk60 : (List.range' 60 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 68) : testRup i = true := by
  have partition : List.range 68 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 8) := by decide +kernel
  have all : (List.range 68).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 317 384 allSeeds
  · intro j lo hi
    have check := allRup (j-317) (by omega)
    have e : 317+(j-317) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30661_aux

theorem PEqualNP.Outside.L_lib_30661 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [6, 7], [7, 17], [8, 9], [9, 18], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [7, 8], [9, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 20 →
      (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 11 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30661_aux.verified M hM
