import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30662_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [6, 7], [7, 16], [8, 9], [9, 17], [10, 18], [0, 19], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [7, 8], [9, 10], [0, 10], [0, 1]]
def n : ℕ := 20
def s : ℕ := 12
def t : ℕ := 13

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
  [121, 123],
  [121, 125],
  [121, 133],
  [121, 135],
  [121, 137],
  [121, 139],
  [121, 141],
  [121, 143],
  [121, 145],
  [121, 147],
  [121, 149],
  [121, 151],
  [121, 153],
  [121, 155],
  [121, 159],
  [123, 125],
  [123, 139],
  [123, 143],
  [123, 147],
  [123, 151]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [123, 157],
  [125, 133],
  [125, 135],
  [125, 137],
  [125, 139],
  [125, 141],
  [125, 145],
  [125, 149],
  [125, 151],
  [125, 153],
  [125, 155],
  [125, 157],
  [125, 159],
  [133, 137],
  [133, 139],
  [133, 143],
  [133, 145],
  [133, 147],
  [133, 149],
  [133, 151]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [133, 153],
  [133, 157],
  [133, 159],
  [135, 139],
  [135, 143],
  [135, 145],
  [135, 147],
  [135, 149],
  [135, 151],
  [135, 157],
  [137, 139],
  [137, 143],
  [137, 147],
  [137, 151],
  [137, 157],
  [139, 141],
  [139, 143],
  [139, 145],
  [139, 147],
  [139, 149]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [139, 151],
  [139, 153],
  [139, 155],
  [139, 159],
  [141, 143],
  [141, 147],
  [141, 151],
  [141, 157],
  [143, 145],
  [143, 149],
  [143, 153],
  [143, 155],
  [143, 159],
  [145, 147],
  [145, 151],
  [145, 157],
  [147, 149],
  [147, 153],
  [147, 155],
  [147, 159]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [149, 151],
  [149, 157],
  [151, 153],
  [151, 155],
  [151, 157],
  [151, 159],
  [153, 157],
  [155, 157],
  [157, 159],
  [201, 203],
  [201, 205],
  [201, 207],
  [201, 209],
  [201, 217],
  [201, 219],
  [201, 221],
  [201, 223],
  [201, 225],
  [201, 227],
  [201, 229]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [201, 231],
  [201, 233],
  [201, 235],
  [201, 237],
  [201, 239],
  [203, 205],
  [203, 209],
  [203, 219],
  [203, 223],
  [203, 227],
  [203, 231],
  [203, 237],
  [205, 207],
  [205, 217],
  [205, 219],
  [205, 221],
  [205, 223],
  [205, 225],
  [205, 227],
  [205, 229]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [205, 233],
  [205, 235],
  [205, 237],
  [205, 239],
  [207, 209],
  [207, 219],
  [207, 223],
  [207, 227],
  [207, 231],
  [207, 237],
  [209, 217],
  [209, 219],
  [209, 221],
  [209, 223],
  [209, 225],
  [209, 227],
  [209, 229],
  [209, 233],
  [209, 235],
  [209, 237]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [209, 239],
  [217, 219],
  [217, 223],
  [217, 227],
  [217, 231],
  [217, 237],
  [219, 221],
  [219, 223],
  [219, 225],
  [219, 227],
  [219, 229],
  [219, 231],
  [219, 233],
  [219, 235],
  [219, 239],
  [221, 223],
  [221, 227],
  [221, 231],
  [221, 237],
  [223, 225]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [223, 229],
  [223, 231],
  [223, 233],
  [223, 235],
  [223, 237],
  [223, 239],
  [225, 227],
  [225, 231],
  [225, 237],
  [227, 229],
  [227, 231],
  [227, 233],
  [227, 235],
  [227, 237],
  [227, 239],
  [229, 231],
  [229, 237],
  [231, 233],
  [231, 235],
  [231, 237]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [231, 239],
  [233, 237],
  [235, 237],
  [237, 239],
  [281, 283],
  [281, 287],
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

def rowsAtPart10 : Array (List ℕ) := #[
  [283, 293],
  [283, 303],
  [283, 311],
  [283, 313],
  [283, 317],
  [285, 287],
  [285, 291],
  [285, 301],
  [285, 303],
  [285, 305],
  [285, 307],
  [285, 309],
  [285, 315],
  [285, 317],
  [285, 319],
  [287, 289],
  [287, 293],
  [287, 303],
  [287, 311],
  [287, 313]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [287, 317],
  [289, 291],
  [289, 301],
  [289, 303],
  [289, 305],
  [289, 307],
  [289, 309],
  [289, 315],
  [289, 317],
  [289, 319],
  [291, 293],
  [291, 303],
  [291, 311],
  [291, 313],
  [291, 317],
  [293, 301],
  [293, 303],
  [293, 305],
  [293, 307],
  [293, 309]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [293, 313],
  [293, 315],
  [293, 317],
  [293, 319],
  [301, 303],
  [301, 311],
  [301, 313],
  [301, 317],
  [303, 305],
  [303, 309],
  [303, 311],
  [303, 313],
  [303, 315],
  [303, 317],
  [303, 319],
  [305, 307],
  [305, 311],
  [305, 313],
  [305, 315],
  [305, 317]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [307, 309],
  [307, 311],
  [307, 313],
  [307, 317],
  [307, 319],
  [309, 311],
  [309, 313],
  [309, 315],
  [309, 317],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [313, 315],
  [313, 317],
  [313, 319],
  [315, 317],
  [317, 319],
  [321, 323],
  [321, 327]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [321, 331],
  [321, 335],
  [321, 341],
  [321, 343],
  [321, 347],
  [321, 359],
  [323, 327],
  [323, 331],
  [323, 335],
  [323, 347],
  [323, 357],
  [327, 331],
  [327, 335],
  [327, 341],
  [327, 343],
  [327, 347],
  [327, 349],
  [327, 357],
  [327, 359],
  [331, 335]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [331, 341],
  [331, 343],
  [331, 347],
  [331, 357],
  [331, 359],
  [335, 341],
  [335, 343],
  [335, 347],
  [335, 357],
  [335, 359],
  [341, 347],
  [341, 357],
  [345, 347],
  [347, 349],
  [347, 359],
  [357, 359],
  [361, 363],
  [361, 367],
  [361, 371],
  [361, 375]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [361, 383],
  [361, 385],
  [361, 387],
  [361, 389],
  [361, 399],
  [363, 365],
  [363, 369],
  [363, 373],
  [363, 377],
  [363, 391],
  [363, 393],
  [363, 395],
  [365, 367],
  [365, 371],
  [365, 375],
  [365, 383],
  [365, 387],
  [365, 399],
  [367, 369],
  [367, 373]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [367, 377],
  [367, 391],
  [367, 393],
  [367, 395],
  [369, 371],
  [369, 375],
  [369, 383],
  [369, 387],
  [369, 399],
  [371, 373],
  [371, 377],
  [371, 383],
  [371, 387],
  [371, 391],
  [371, 393],
  [371, 395],
  [373, 375],
  [373, 383],
  [373, 387],
  [373, 399]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [375, 377],
  [375, 391],
  [375, 393],
  [375, 395],
  [377, 383],
  [377, 387],
  [377, 399],
  [383, 385],
  [383, 391],
  [383, 393],
  [383, 395],
  [383, 399],
  [385, 387],
  [385, 395],
  [387, 391],
  [387, 393],
  [387, 395],
  [387, 399],
  [389, 395],
  [391, 399]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [393, 399],
  [395, 399],
  [561, 569],
  [561, 571],
  [561, 573],
  [561, 575],
  [561, 577],
  [561, 579],
  [561, 583],
  [561, 585],
  [561, 587],
  [561, 591],
  [561, 593],
  [561, 597],
  [569, 579],
  [569, 583],
  [569, 587],
  [569, 597],
  [571, 573],
  [571, 575]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [571, 579],
  [571, 583],
  [571, 587],
  [571, 591],
  [571, 593],
  [571, 597],
  [573, 575],
  [573, 579],
  [573, 583],
  [573, 587],
  [573, 597],
  [575, 579],
  [575, 583],
  [575, 585],
  [575, 587],
  [575, 591],
  [575, 593],
  [575, 597],
  [577, 583],
  [577, 587]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [579, 583],
  [579, 587],
  [579, 591],
  [579, 593],
  [581, 583],
  [581, 587],
  [583, 585],
  [583, 591],
  [583, 593],
  [583, 595],
  [583, 597],
  [583, 599],
  [585, 587],
  [587, 591],
  [587, 593],
  [587, 595],
  [587, 597],
  [587, 599],
  [591, 597],
  [593, 597]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [723, 725],
  [723, 729],
  [723, 733],
  [723, 737],
  [723, 745],
  [723, 751],
  [723, 753],
  [723, 755],
  [725, 743],
  [725, 747],
  [725, 749],
  [725, 755],
  [725, 759],
  [729, 743],
  [729, 747],
  [729, 749],
  [729, 755],
  [729, 759],
  [733, 743],
  [733, 747]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [733, 749],
  [733, 755],
  [733, 759],
  [737, 743],
  [737, 747],
  [737, 749],
  [737, 755],
  [737, 759],
  [743, 745],
  [743, 751],
  [743, 753],
  [743, 755],
  [745, 747],
  [745, 749],
  [745, 755],
  [745, 759],
  [747, 751],
  [747, 753],
  [747, 755],
  [749, 751]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [749, 753],
  [749, 755],
  [751, 755],
  [751, 759],
  [753, 755],
  [753, 759],
  [755, 759],
  [322, 326, 330, 334, 340, 342, 346, 358],
  [724, 728, 732, 736, 744, 750, 752, 754],
  [568, 570, 572, 574, 576, 578, 584, 590, 592, 596, 722, 742, 746, 748, 754, 758],
  [560, 570, 574, 578, 582, 586, 596],
  [122, 132, 136, 140, 144, 148, 150, 152, 154, 158, 560, 574, 578, 582, 586, 596],
  [120, 124, 132, 134, 138, 142, 146, 150, 152, 156],
  [120, 124, 132, 134, 138, 142, 146, 150, 156],
  [120, 124, 134, 138, 142, 146, 150, 156],
  [282, 300, 304, 308, 314, 316, 318, 560, 568, 570, 572, 574, 582, 586, 590, 592],
  [280, 284, 288, 292, 302, 306, 310, 312, 314, 316],
  [280, 284, 288, 292, 302, 306, 310, 312, 314, 362, 366, 370, 374, 384, 388, 398],
  [360, 364, 368, 372, 376, 382, 386, 390, 392, 394],
  [360, 364, 368, 372, 376, 384, 390, 392, 394]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [204, 208, 226, 230, 232, 280, 282, 286, 290, 300, 302, 304, 308, 314, 316, 318],
  [202, 208, 216, 218, 220, 226, 228, 232, 234, 238, 560, 570, 582, 584, 590, 596],
  [280, 284, 288, 292, 302, 304, 308, 310, 312, 316],
  [560, 568, 570, 572, 574, 576, 578, 580, 584, 590, 592, 594, 596, 598],
  [280, 282, 300, 302, 306, 308, 314, 316, 318, 568, 570, 572, 574, 584, 590, 592],
  [280, 284, 288, 292, 300, 304, 308, 310, 312, 314, 316, 318],
  [284, 288, 292, 304, 308, 310, 312, 360, 362, 366, 370, 374, 382, 386, 394, 398],
  [200, 204, 208, 224, 228, 230, 282, 286, 290, 300, 302, 306, 312, 314, 316, 318],
  [200, 204, 208, 218, 222, 226, 230, 236],
  [322, 326, 330, 334, 340, 346, 358],
  [320, 322, 330, 334, 340, 342, 346, 348, 356, 358, 568, 572, 576, 584, 590, 592],
  [322, 326, 330, 334, 340, 344, 348, 358],
  [122, 132, 134, 136, 138, 140, 144, 148, 150, 152, 154, 158, 560, 582, 586, 596],
  [120, 124, 138, 144, 148, 150, 156, 202, 206, 216, 220, 222, 226, 232, 234, 238],
  [124, 142, 146, 150, 200, 202, 206, 216, 218, 220, 224, 228, 232, 234, 236, 238],
  [120, 122, 132, 134, 136, 138, 140, 144, 148, 152, 154, 156, 158, 582, 586, 590],
  [120, 124, 144, 148, 150, 202, 206, 216, 218, 220, 222, 226, 232, 234, 236, 238],
  [326, 330, 334, 346, 356, 722, 724, 728, 732, 736, 742, 744, 748, 750, 752, 758],
  [204, 208, 216, 224, 228, 230, 232, 320, 322, 326, 330, 340, 342, 346, 356, 358],
  [124, 132, 136, 144, 148, 150, 152, 320, 322, 326, 334, 340, 342, 346, 356, 358]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [570, 572, 578, 582, 586, 596, 574, 576, 584, 590, 592, 722, 742, 746, 748, 754, 758],
  [135, 144, 138, 148, 150, 156, 202, 206, 216, 220, 222, 226, 232, 234, 238],
  [121, 144, 136, 148, 150, 152, 154, 158, 560, 574, 578, 582, 586, 596],
  [145],
  [132, 158, 134, 150, 152, 156, 136, 140, 148, 154, 138, 560, 574, 578, 582, 586, 596],
  [159, 134, 138, 124, 120, 150, 156],
  [143, 158, 148, 150, 560, 574, 578, 582, 586, 596],
  [134, 596, 150, 560, 574, 578, 582, 586, 148, 120, 138, 124, 156],
  [239],
  [237, 222, 156, 148, 138, 135, 150, 226],
  [233],
  [231, 218, 124, 148, 120, 236, 150, 222, 226],
  [218, 208, 124, 148, 120, 236, 222, 226, 204, 150],
  [219, 226, 138, 156, 148, 120, 124, 222, 150],
  [217, 124, 148, 120, 150],
  [207, 124, 148, 120, 150],
  [205, 124, 150, 142, 146],
  [209, 124, 150, 142, 146],
  [223, 202, 150, 142, 146, 216, 206, 236, 218, 220, 234, 124],
  [203, 124, 148, 120, 150]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [227, 142, 150, 146, 120, 148, 124],
  [236, 218, 142, 146, 150, 124, 148, 120],
  [237, 135, 148, 138, 156, 150],
  [135],
  [281, 570, 560, 568, 572, 574, 582, 586, 590, 592],
  [316, 300, 570, 304, 282, 308, 560, 568, 314, 572, 574, 582, 586, 590, 592],
  [361, 388, 292, 284, 306, 310, 312, 314, 288, 302, 374, 280, 398],
  [371],
  [399],
  [391, 394, 308, 310, 312, 288, 292, 360, 304, 382, 386, 284],
  [375, 390, 360, 364, 382, 386, 372, 392, 394],
  [369, 374, 308, 310, 312, 288, 292, 360, 304, 382, 386, 284, 394],
  [394, 392, 308, 310, 312, 288, 292, 360, 304, 382, 386, 364, 372, 284],
  [395, 312, 284, 310, 292, 314, 288, 302, 306, 280],
  [383],
  [309],
  [305],
  [373, 360, 288, 292, 284, 310, 394, 312],
  [386, 374, 288, 292, 284, 310, 394, 360, 312, 364],
  [387]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [364, 310, 292, 360, 312, 394, 372, 288, 284],
  [310, 312, 292, 284, 288, 394, 360, 372],
  [219, 316, 318, 282, 300, 302, 306, 312, 314, 290, 286],
  [124, 148, 220, 224, 150, 216, 206, 202, 236, 228, 234, 200, 222, 218, 204, 208, 226],
  [582, 560, 158, 122, 136, 148, 140, 154, 156, 152, 120, 138, 586, 150, 132],
  [583, 280, 306, 300, 314, 302, 318, 282, 316],
  [587, 280, 306, 300, 314, 302, 318, 282, 316],
  [572, 592, 282, 316, 570, 314, 568, 574, 590, 300, 280, 306, 302, 318],
  [573],
  [593],
  [301],
  [283],
  [579, 314, 316, 318],
  [560, 570, 316, 318, 574, 582, 586, 314],
  [570, 574, 314, 316, 280, 306, 302, 318],
  [125, 596, 586, 582, 560],
  [154, 132, 596, 148, 150, 158, 136, 140, 574, 586, 560, 582, 578, 152, 138],
  [132, 140, 150, 152, 596, 148, 158, 136, 138, 574, 586, 560, 582, 578],
  [133, 574, 578, 560, 582, 586, 596],
  [121, 596, 586, 582, 560, 574, 578]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [137, 574, 578, 560, 582, 586, 596],
  [138, 148, 596, 150, 574, 586, 560, 582, 578],
  [148, 150, 596, 574, 586, 560, 582, 578],
  [150, 596, 574, 586, 560, 582, 578],
  [574, 314, 316, 280, 306, 302, 318],
  [151, 582, 586, 590],
  [123, 156, 150, 132, 120, 124, 152, 138],
  [155, 156, 150, 132, 120, 124, 152, 138],
  [156, 152, 132, 120, 150, 138, 582, 586, 596, 148, 136, 560],
  [152, 138, 586, 596, 150, 148, 582, 136, 132, 560, 120],
  [138, 120, 132, 150, 586, 596, 148, 582, 136, 560],
  [120, 148, 318, 280, 302, 314, 290, 286, 218, 150, 316, 132, 586, 596, 582, 136, 560],
  [148, 136, 586, 596, 150, 582, 132, 560, 318, 280, 302, 314, 290, 286, 218, 316],
  [149],
  [141, 124, 150, 132, 138, 156, 120],
  [147, 140, 586, 582, 150, 156, 136, 560, 138, 120, 158, 132],
  [124, 560, 586, 582, 150, 156, 136, 138, 120, 132],
  [560, 156, 586, 582, 150, 138, 136, 120, 132],
  [125, 152, 586, 582, 590, 158, 136, 156, 140, 120, 138, 132],
  [152, 158, 586, 582, 138, 136, 156, 140, 120, 132, 150]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [153],
  [137, 124, 150, 132, 138, 156, 120],
  [583],
  [587],
  [124, 150, 156, 120, 132, 138],
  [150, 156, 138, 120, 132],
  [591],
  [316, 574, 570, 560, 568],
  [360, 288, 292, 284, 310, 394, 312],
  [560, 120, 132, 138],
  [284, 310, 280, 288, 312, 292, 316],
  [319],
  [132, 138, 560, 596, 280, 302, 314, 290, 286, 218, 316],
  [138, 560, 596, 280, 302, 314, 290, 286, 218, 316],
  [311],
  [218, 596, 570, 560, 584, 146, 124, 120, 142],
  [291],
  [287],
  [293],
  [218, 302, 280, 560, 314, 596, 316]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [302, 314, 280, 316, 560, 596],
  [303],
  [315],
  [306, 312, 316, 280],
  [312, 280, 316],
  [280, 316],
  [139, 596, 560, 570, 584, 218],
  [120, 596, 560, 570, 584, 218],
  [596, 560, 218, 578],
  [560, 281, 218, 578],
  [200, 228, 204, 226, 230, 236, 316, 208],
  [747],
  [745, 570, 576, 584, 574, 596, 578],
  [723],
  [725, 584, 570, 574, 596, 578, 576],
  [743],
  [317],
  [759],
  [754],
  [330, 358, 334, 340, 326, 356]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [358, 326, 136, 132, 320, 334, 340, 124, 356],
  [326, 320, 356, 136, 132, 334, 340, 124],
  [321],
  [334, 326, 346, 330],
  [228, 236, 204, 230, 208, 330, 346, 226, 326],
  [236, 230, 204, 226, 208, 330, 346, 326],
  [230, 226, 204, 208, 330, 346, 326],
  [226, 204, 124, 208, 330, 346, 326],
  [121, 326, 330, 346],
  [227],
  [125],
  [205, 120],
  [326, 346, 330, 236],
  [346, 236, 330],
  [347],
  [237],
  [200, 228, 202, 216, 204, 208],
  [121],
  [208, 230],
  [209]
]

def rowsAtPart33 : Array (List ℕ) := #[
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 340 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []))))) else (if i < 500 then (if i < 420 then (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []))) else (if i < 580 then (if i < 540 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])) else (if i < 620 then (if i < 600 then rowsAtPart29[i-580]?.getD [] else rowsAtPart30[i-600]?.getD []) else (if i < 640 then rowsAtPart31[i-620]?.getD [] else (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 3, 0, 1),
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 0, 15),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 0, 19),
  (1, 3, 1, 2),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 13),
  (1, 3, 1, 15)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 1, 18),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 14),
  (1, 3, 6, 15)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 6, 16),
  (1, 3, 6, 18),
  (1, 3, 6, 19),
  (1, 3, 7, 9),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 18),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 13),
  (1, 3, 8, 15),
  (1, 3, 8, 18),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 9, 17),
  (1, 3, 9, 19),
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 10, 15),
  (1, 3, 10, 18),
  (1, 3, 11, 12),
  (1, 3, 11, 14),
  (1, 3, 11, 16),
  (1, 3, 11, 17),
  (1, 3, 11, 19),
  (1, 3, 12, 13),
  (1, 3, 12, 15),
  (1, 3, 12, 18),
  (1, 3, 13, 14),
  (1, 3, 13, 16),
  (1, 3, 13, 17),
  (1, 3, 13, 19)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 14, 15),
  (1, 3, 14, 18),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 15, 18),
  (1, 3, 15, 19),
  (1, 3, 16, 18),
  (1, 3, 17, 18),
  (1, 3, 18, 19),
  (1, 5, 0, 1),
  (1, 5, 0, 2),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 14)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 0, 15),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 0, 19),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 9),
  (1, 5, 1, 11),
  (1, 5, 1, 13),
  (1, 5, 1, 15),
  (1, 5, 1, 18),
  (1, 5, 2, 3),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 12),
  (1, 5, 2, 13),
  (1, 5, 2, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 2, 16),
  (1, 5, 2, 17),
  (1, 5, 2, 18),
  (1, 5, 2, 19),
  (1, 5, 3, 4),
  (1, 5, 3, 9),
  (1, 5, 3, 11),
  (1, 5, 3, 13),
  (1, 5, 3, 15),
  (1, 5, 3, 18),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 4, 16),
  (1, 5, 4, 17),
  (1, 5, 4, 18)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 4, 19),
  (1, 5, 8, 9),
  (1, 5, 8, 11),
  (1, 5, 8, 13),
  (1, 5, 8, 15),
  (1, 5, 8, 18),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 16),
  (1, 5, 9, 17),
  (1, 5, 9, 19),
  (1, 5, 10, 11),
  (1, 5, 10, 13),
  (1, 5, 10, 15),
  (1, 5, 10, 18),
  (1, 5, 11, 12)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 11, 14),
  (1, 5, 11, 15),
  (1, 5, 11, 16),
  (1, 5, 11, 17),
  (1, 5, 11, 18),
  (1, 5, 11, 19),
  (1, 5, 12, 13),
  (1, 5, 12, 15),
  (1, 5, 12, 18),
  (1, 5, 13, 14),
  (1, 5, 13, 15),
  (1, 5, 13, 16),
  (1, 5, 13, 17),
  (1, 5, 13, 18),
  (1, 5, 13, 19),
  (1, 5, 14, 15),
  (1, 5, 14, 18),
  (1, 5, 15, 16),
  (1, 5, 15, 17),
  (1, 5, 15, 18)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 15, 19),
  (1, 5, 16, 18),
  (1, 5, 17, 18),
  (1, 5, 18, 19),
  (1, 7, 0, 1),
  (1, 7, 0, 3),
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

def keysAtPart10 : Array (Key) := #[
  (1, 7, 1, 6),
  (1, 7, 1, 11),
  (1, 7, 1, 15),
  (1, 7, 1, 16),
  (1, 7, 1, 18),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 2, 17),
  (1, 7, 2, 18),
  (1, 7, 2, 19),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 11),
  (1, 7, 3, 15),
  (1, 7, 3, 16)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 3, 18),
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 14),
  (1, 7, 4, 17),
  (1, 7, 4, 18),
  (1, 7, 4, 19),
  (1, 7, 5, 6),
  (1, 7, 5, 11),
  (1, 7, 5, 15),
  (1, 7, 5, 16),
  (1, 7, 5, 18),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14)
]

def keysAtPart12 : Array (Key) := #[
  (1, 7, 6, 16),
  (1, 7, 6, 17),
  (1, 7, 6, 18),
  (1, 7, 6, 19),
  (1, 7, 10, 11),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 10, 18),
  (1, 7, 11, 12),
  (1, 7, 11, 14),
  (1, 7, 11, 15),
  (1, 7, 11, 16),
  (1, 7, 11, 17),
  (1, 7, 11, 18),
  (1, 7, 11, 19),
  (1, 7, 12, 13),
  (1, 7, 12, 15),
  (1, 7, 12, 16),
  (1, 7, 12, 17),
  (1, 7, 12, 18)
]

def keysAtPart13 : Array (Key) := #[
  (1, 7, 13, 14),
  (1, 7, 13, 15),
  (1, 7, 13, 16),
  (1, 7, 13, 18),
  (1, 7, 13, 19),
  (1, 7, 14, 15),
  (1, 7, 14, 16),
  (1, 7, 14, 17),
  (1, 7, 14, 18),
  (1, 7, 15, 16),
  (1, 7, 15, 17),
  (1, 7, 15, 18),
  (1, 7, 15, 19),
  (1, 7, 16, 17),
  (1, 7, 16, 18),
  (1, 7, 16, 19),
  (1, 7, 17, 18),
  (1, 7, 18, 19),
  (1, 8, 0, 1),
  (1, 8, 0, 3)
]

def keysAtPart14 : Array (Key) := #[
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 0, 13),
  (1, 8, 0, 19),
  (1, 8, 1, 3),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 1, 13),
  (1, 8, 1, 18),
  (1, 8, 3, 5),
  (1, 8, 3, 7),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 13),
  (1, 8, 3, 14),
  (1, 8, 3, 18),
  (1, 8, 3, 19),
  (1, 8, 5, 7)
]

def keysAtPart15 : Array (Key) := #[
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 13),
  (1, 8, 5, 18),
  (1, 8, 5, 19),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 13),
  (1, 8, 7, 18),
  (1, 8, 7, 19),
  (1, 8, 10, 13),
  (1, 8, 10, 18),
  (1, 8, 12, 13),
  (1, 8, 13, 14),
  (1, 8, 13, 19),
  (1, 8, 18, 19),
  (1, 9, 0, 1),
  (1, 9, 0, 3),
  (1, 9, 0, 5),
  (1, 9, 0, 7)
]

def keysAtPart16 : Array (Key) := #[
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 0, 13),
  (1, 9, 0, 14),
  (1, 9, 0, 19),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 15),
  (1, 9, 1, 16),
  (1, 9, 1, 17),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 7),
  (1, 9, 2, 11),
  (1, 9, 2, 13),
  (1, 9, 2, 19),
  (1, 9, 3, 4),
  (1, 9, 3, 6)
]

def keysAtPart17 : Array (Key) := #[
  (1, 9, 3, 8),
  (1, 9, 3, 15),
  (1, 9, 3, 16),
  (1, 9, 3, 17),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 11),
  (1, 9, 4, 13),
  (1, 9, 4, 19),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 11),
  (1, 9, 5, 13),
  (1, 9, 5, 15),
  (1, 9, 5, 16),
  (1, 9, 5, 17),
  (1, 9, 6, 7),
  (1, 9, 6, 11),
  (1, 9, 6, 13),
  (1, 9, 6, 19)
]

def keysAtPart18 : Array (Key) := #[
  (1, 9, 7, 8),
  (1, 9, 7, 15),
  (1, 9, 7, 16),
  (1, 9, 7, 17),
  (1, 9, 8, 11),
  (1, 9, 8, 13),
  (1, 9, 8, 19),
  (1, 9, 11, 12),
  (1, 9, 11, 15),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 19),
  (1, 9, 12, 13),
  (1, 9, 12, 17),
  (1, 9, 13, 15),
  (1, 9, 13, 16),
  (1, 9, 13, 17),
  (1, 9, 13, 19),
  (1, 9, 14, 17),
  (1, 9, 15, 19)
]

def keysAtPart19 : Array (Key) := #[
  (1, 9, 16, 19),
  (1, 9, 17, 19),
  (1, 14, 0, 4),
  (1, 14, 0, 5),
  (1, 14, 0, 6),
  (1, 14, 0, 7),
  (1, 14, 0, 8),
  (1, 14, 0, 9),
  (1, 14, 0, 11),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 0, 15),
  (1, 14, 0, 16),
  (1, 14, 0, 18),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 4, 13),
  (1, 14, 4, 18),
  (1, 14, 5, 6),
  (1, 14, 5, 7)
]

def keysAtPart20 : Array (Key) := #[
  (1, 14, 5, 9),
  (1, 14, 5, 11),
  (1, 14, 5, 13),
  (1, 14, 5, 15),
  (1, 14, 5, 16),
  (1, 14, 5, 18),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 11),
  (1, 14, 6, 13),
  (1, 14, 6, 18),
  (1, 14, 7, 9),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 7, 15),
  (1, 14, 7, 16),
  (1, 14, 7, 18),
  (1, 14, 8, 11),
  (1, 14, 8, 13)
]

def keysAtPart21 : Array (Key) := #[
  (1, 14, 9, 11),
  (1, 14, 9, 13),
  (1, 14, 9, 15),
  (1, 14, 9, 16),
  (1, 14, 10, 11),
  (1, 14, 10, 13),
  (1, 14, 11, 12),
  (1, 14, 11, 15),
  (1, 14, 11, 16),
  (1, 14, 11, 17),
  (1, 14, 11, 18),
  (1, 14, 11, 19),
  (1, 14, 12, 13),
  (1, 14, 13, 15),
  (1, 14, 13, 16),
  (1, 14, 13, 17),
  (1, 14, 13, 18),
  (1, 14, 13, 19),
  (1, 14, 15, 18),
  (1, 14, 16, 18)
]

def keysAtPart22 : Array (Key) := #[
  (1, 18, 1, 2),
  (1, 18, 1, 4),
  (1, 18, 1, 6),
  (1, 18, 1, 8),
  (1, 18, 1, 12),
  (1, 18, 1, 15),
  (1, 18, 1, 16),
  (1, 18, 1, 17),
  (1, 18, 2, 11),
  (1, 18, 2, 13),
  (1, 18, 2, 14),
  (1, 18, 2, 17),
  (1, 18, 2, 19),
  (1, 18, 4, 11),
  (1, 18, 4, 13),
  (1, 18, 4, 14),
  (1, 18, 4, 17),
  (1, 18, 4, 19),
  (1, 18, 6, 11),
  (1, 18, 6, 13)
]

def keysAtPart23 : Array (Key) := #[
  (1, 18, 6, 14),
  (1, 18, 6, 17),
  (1, 18, 6, 19),
  (1, 18, 8, 11),
  (1, 18, 8, 13),
  (1, 18, 8, 14),
  (1, 18, 8, 17),
  (1, 18, 8, 19),
  (1, 18, 11, 12),
  (1, 18, 11, 15),
  (1, 18, 11, 16),
  (1, 18, 11, 17),
  (1, 18, 12, 13),
  (1, 18, 12, 14),
  (1, 18, 12, 17),
  (1, 18, 12, 19),
  (1, 18, 13, 15),
  (1, 18, 13, 16),
  (1, 18, 13, 17),
  (1, 18, 14, 15)
]

def keysAtPart24 : Array (Key) := #[
  (1, 18, 14, 16),
  (1, 18, 14, 17),
  (1, 18, 15, 17),
  (1, 18, 15, 19),
  (1, 18, 16, 17),
  (1, 18, 16, 19),
  (1, 18, 17, 19),
  (2, 381269, 0, 0),
  (2, 234837, 0, 0),
  (2, 365564, 0, 0),
  (2, 775506, 0, 0),
  (2, 775538, 0, 0),
  (2, 677130, 0, 0),
  (2, 742666, 0, 0),
  (2, 742730, 0, 0),
  (2, 939778, 0, 0),
  (2, 545962, 0, 0),
  (2, 808106, 0, 0),
  (2, 545450, 0, 0),
  (2, 496981, 0, 0)
]

def keysAtPart25 : Array (Key) := #[
  (2, 941867, 0, 0),
  (2, 301101, 0, 0),
  (2, 383829, 0, 0),
  (2, 1021949, 0, 0),
  (2, 102652, 0, 0),
  (2, 1038165, 0, 0),
  (2, 119636, 0, 0),
  (2, 53461, 0, 0),
  (2, 742698, 0, 0),
  (2, 383317, 0, 0),
  (2, 102748, 0, 0),
  (2, 677546, 0, 0),
  (2, 776178, 0, 0),
  (2, 315957, 0, 0),
  (2, 1005515, 0, 0),
  (2, 1005555, 0, 0),
  (2, 53301, 0, 0),
  (2, 646487, 0, 0),
  (2, 119252, 0, 0),
  (2, 119156, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))))) else (if i < 380 then (if i < 320 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0))) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))) else (if i < 440 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else keysAtPart25[i-500]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(490, 560), (489, 568), (382, 0)],
  [(3, 121), (22, 125), (513, 0)],
  [(0, 123), (2, 133), (6, 141), (491, 0)],
  [(8, 121), (26, 125), (36, 133), (45, 135), (57, 139), (68, 143), (73, 147), (74, 151), (75, 157), (493, 0)],
  [(523, 145), (491, 122), (522, 121), (15, 125), (17, 143), (18, 147), (492, 0)],
  [(42, 133), (72, 143), (79, 147), (493, 0)],
  [(523, 145), (17, 123), (35, 133), (51, 137), (64, 141), (70, 153), (71, 155), (491, 0)],
  [(523, 145), (525, 159), (526, 143), (494, 146), (18, 123), (37, 133), (52, 137), (65, 141), (77, 153), (78, 155), (491, 0)],
  [(104, 201), (123, 205), (140, 209), (154, 219), (165, 223), (174, 227), (180, 231), (183, 237), (508, 0)],
  [(523, 145), (528, 239), (111, 203), (129, 207), (145, 217), (158, 221), (181, 233), (182, 235), (521, 0)],
  [(101, 201), (120, 205), (137, 209), (152, 219), (162, 223), (171, 227), (177, 231), (181, 237), (508, 0)],
  [(523, 145), (528, 239), (530, 233), (110, 203), (128, 207), (144, 217), (157, 221), (178, 235), (516, 0)],
  [(523, 145), (528, 239), (530, 233), (531, 231), (508, 200), (89, 203), (91, 207), (93, 217), (95, 221), (102, 235), (516, 0)],
  [(523, 145), (528, 239), (530, 233), (107, 203), (125, 207), (141, 217), (146, 221), (153, 235), (513, 0)],
  [(113, 205), (130, 209), (141, 219), (142, 223), (143, 227), (145, 237), (532, 0)],
  [(112, 205), (124, 209), (125, 219), (126, 223), (127, 227), (129, 237), (532, 0)],
  [(528, 239), (530, 233), (90, 201), (105, 203), (112, 207), (113, 217), (114, 219), (115, 221), (117, 225), (119, 229), (121, 235), (122, 237), (514, 0)],
  [(528, 239), (530, 233), (92, 201), (106, 203), (124, 207), (130, 217), (131, 219), (132, 221), (134, 225), (136, 229), (138, 235), (139, 237), (514, 0)],
  [(528, 239), (530, 233), (96, 201), (159, 225), (160, 229), (514, 0)],
  [(105, 205), (106, 209), (107, 219), (108, 223), (109, 227), (111, 237), (532, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(528, 239), (530, 233), (98, 201), (109, 203), (127, 207), (143, 217), (149, 219), (156, 221), (166, 225), (169, 229), (172, 235), (173, 237), (514, 0)],
  [(536, 205), (537, 209), (534, 217), (535, 207), (539, 203), (540, 227), (532, 222), (155, 221), (163, 235), (538, 0)],
  [(164, 223), (173, 227), (529, 0)],
  [(3, 121), (22, 125), (43, 139), (44, 143), (46, 147), (47, 149), (48, 151), (49, 157), (540, 227), (542, 237), (541, 218), (147, 223), (533, 0)],
  [(184, 283), (188, 301), (190, 305), (192, 309), (195, 315), (196, 317), (197, 319), (495, 0)],
  [(495, 318), (544, 281), (214, 285), (229, 289), (243, 293), (254, 303), (264, 307), (272, 311), (275, 313), (496, 0)],
  [(316, 363), (317, 367), (318, 371), (321, 385), (497, 0)],
  [(318, 361), (333, 365), (344, 369), (349, 373), (350, 377), (351, 383), (352, 387), (353, 391), (354, 393), (355, 395), (498, 0)],
  [(324, 361), (337, 365), (348, 369), (359, 373), (366, 377), (371, 383), (377, 387), (379, 391), (380, 393), (381, 395), (498, 0)],
  [(547, 371), (548, 399), (329, 363), (341, 367), (361, 375), (506, 0)],
  [(345, 369), (360, 377), (498, 0)],
  [(547, 371), (548, 399), (326, 363), (338, 367), (506, 0)],
  [(547, 371), (548, 399), (549, 391), (550, 375), (551, 369), (498, 376), (328, 363), (340, 367), (506, 0)],
  [(547, 371), (548, 399), (331, 363), (343, 367), (363, 375), (373, 385), (378, 389), (497, 0)],
  [(320, 361), (335, 365), (346, 369), (357, 373), (364, 377), (367, 385), (368, 391), (369, 393), (370, 395), (499, 0)],
  [(192, 281), (211, 285), (226, 289), (239, 293), (249, 303), (260, 307), (265, 311), (266, 313), (267, 315), (268, 317), (496, 0)],
  [(190, 281), (209, 285), (224, 289), (237, 293), (248, 303), (255, 307), (256, 311), (257, 313), (258, 315), (259, 317), (496, 0)],
  [(547, 371), (548, 399), (554, 383), (555, 309), (556, 305), (327, 363), (339, 367), (356, 375), (358, 387), (506, 0)],
  [(547, 371), (548, 399), (554, 383), (555, 309), (556, 305), (557, 373), (552, 392), (330, 363), (342, 367), (506, 0)],
  [(322, 361), (336, 365), (347, 369), (358, 373), (365, 377), (372, 385), (374, 391), (375, 393), (376, 395), (499, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(554, 383), (555, 309), (556, 305), (559, 387), (552, 392), (558, 374), (362, 0)],
  [(547, 371), (548, 399), (554, 383), (555, 309), (556, 305), (559, 387), (560, 364), (325, 363), (332, 367), (334, 375), (506, 0)],
  [(94, 201), (114, 205), (131, 209), (148, 225), (150, 229), (151, 231), (507, 0)],
  [(528, 239), (530, 233), (532, 120), (7, 143), (9, 147), (514, 0)],
  [(523, 145), (543, 135), (512, 596), (515, 590), (438, 0)],
  [(555, 309), (395, 569), (401, 571), (408, 573), (412, 575), (426, 585), (427, 591), (428, 593), (504, 0)],
  [(555, 309), (396, 569), (402, 571), (409, 573), (414, 575), (432, 585), (433, 591), (434, 593), (504, 0)],
  [(555, 309), (556, 305), (565, 583), (566, 587), (504, 584), (495, 560), (389, 0)],
  [(384, 561), (398, 571), (406, 575), (407, 579), (408, 583), (409, 587), (410, 597), (490, 0)],
  [(392, 561), (404, 571), (416, 575), (423, 579), (428, 583), (434, 587), (439, 597), (490, 0)],
  [(555, 309), (556, 305), (188, 281), (207, 285), (222, 289), (235, 293), (244, 303), (245, 311), (246, 313), (247, 317), (502, 0)],
  [(555, 309), (556, 305), (184, 281), (198, 285), (199, 289), (200, 293), (201, 303), (202, 311), (203, 313), (204, 317), (502, 0)],
  [(555, 309), (556, 305), (568, 573), (569, 593), (570, 301), (571, 283), (387, 561), (394, 569), (400, 571), (411, 575), (420, 583), (421, 587), (422, 591), (495, 0)],
  [(555, 309), (556, 305), (568, 573), (569, 593), (570, 301), (571, 283), (572, 579), (490, 596), (397, 569), (438, 591), (495, 0)],
  [(568, 573), (569, 593), (570, 301), (571, 283), (565, 583), (566, 587), (573, 560), (382, 569), (391, 591), (567, 0)],
  [(523, 145), (543, 135), (15, 123), (21, 133), (23, 137), (24, 139), (25, 141), (27, 149), (28, 151), (29, 153), (30, 155), (32, 159), (512, 0)],
  [(523, 145), (543, 135), (491, 122), (524, 156), (20, 0)],
  [(543, 135), (575, 125), (576, 154), (13, 121), (87, 157), (527, 0)],
  [(543, 135), (2, 121), (21, 125), (34, 139), (35, 143), (37, 147), (39, 151), (41, 157), (494, 0)],
  [(2, 133), (4, 137), (5, 139), (6, 141), (10, 149), (11, 151), (12, 153), (14, 159), (577, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(543, 135), (4, 121), (23, 125), (33, 133), (50, 139), (51, 143), (52, 147), (53, 151), (54, 157), (493, 0)],
  [(543, 135), (575, 125), (578, 133), (579, 121), (580, 137), (527, 156), (67, 141), (86, 153), (88, 159), (577, 0)],
  [(523, 145), (578, 133), (580, 137), (581, 138), (16, 123), (55, 141), (61, 153), (62, 155), (63, 159), (491, 0)],
  [(543, 135), (575, 125), (578, 133), (579, 121), (582, 148), (59, 139), (69, 143), (76, 147), (81, 157), (493, 0)],
  [(523, 145), (543, 135), (570, 301), (571, 283), (572, 579), (574, 570), (565, 583), (566, 587), (383, 561), (403, 591), (405, 597), (578, 133), (579, 121), (580, 137), (583, 150), (19, 123), (60, 139), (66, 141), (80, 149), (82, 153), (83, 155), (84, 157), (85, 159), (515, 0)],
  [(523, 145), (543, 135), (11, 121), (19, 123), (39, 133), (53, 137), (60, 139), (66, 141), (80, 149), (82, 153), (83, 155), (84, 157), (85, 159), (515, 0)],
  [(543, 135), (17, 143), (18, 147), (492, 0)],
  [(543, 135), (71, 143), (78, 147), (492, 0)],
  [(523, 145), (543, 135), (575, 125), (525, 159), (586, 123), (587, 155), (512, 140), (64, 143), (65, 147), (492, 0)],
  [(523, 145), (543, 135), (588, 156), (20, 123), (67, 141), (87, 155), (88, 159), (512, 0)],
  [(543, 135), (575, 125), (589, 152), (70, 143), (77, 147), (86, 157), (493, 0)],
  [(530, 233), (555, 309), (556, 305), (570, 301), (571, 283), (575, 125), (590, 138), (56, 143), (58, 147), (536, 205), (537, 209), (540, 227), (541, 236), (500, 230), (179, 0)],
  [(523, 145), (543, 135), (591, 120), (0, 123), (5, 139), (6, 141), (12, 153), (13, 155), (14, 159), (512, 0)],
  [(543, 135), (10, 121), (27, 125), (38, 133), (59, 139), (69, 143), (76, 147), (80, 151), (81, 157), (493, 0)],
  [(543, 135), (64, 143), (65, 147), (493, 0)],
  [(593, 149), (18, 123), (77, 153), (78, 155), (564, 0)],
  [(523, 145), (543, 135), (593, 149), (594, 141), (525, 159), (590, 596), (595, 147), (438, 591), (493, 142), (17, 123), (70, 153), (71, 155), (515, 0)],
  [(593, 149), (596, 124), (15, 123), (25, 141), (29, 153), (30, 155), (32, 159), (564, 0)],
  [(523, 145), (543, 135), (593, 149), (15, 123), (30, 155), (515, 0)],
  [(523, 145), (543, 135), (593, 149), (597, 560), (391, 591), (598, 125), (586, 123), (587, 155), (515, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(543, 135), (12, 121), (29, 125), (40, 133), (61, 139), (70, 143), (77, 147), (82, 151), (86, 157), (493, 0)],
  [(543, 135), (600, 153), (51, 143), (52, 147), (492, 0)],
  [(568, 573), (569, 593), (388, 561), (395, 569), (401, 571), (412, 575), (418, 577), (420, 579), (424, 581), (426, 585), (427, 591), (429, 595), (430, 597), (431, 599), (503, 0)],
  [(568, 573), (569, 593), (390, 561), (396, 569), (402, 571), (414, 575), (419, 577), (421, 579), (425, 581), (432, 585), (433, 591), (435, 595), (436, 597), (437, 599), (503, 0)],
  [(543, 135), (600, 153), (602, 583), (603, 587), (594, 141), (601, 137), (525, 159), (599, 0)],
  [(600, 153), (602, 583), (603, 587), (604, 124), (23, 137), (25, 141), (32, 159), (599, 0)],
  [(602, 583), (603, 587), (391, 561), (403, 571), (415, 575), (422, 579), (438, 597), (490, 0)],
  [(555, 309), (556, 305), (568, 573), (569, 593), (570, 301), (571, 283), (602, 583), (603, 587), (606, 591), (544, 281), (545, 314), (212, 285), (227, 289), (241, 293), (252, 303), (270, 311), (273, 313), (502, 0)],
  [(557, 373), (561, 0)],
  [(548, 399), (568, 573), (569, 593), (593, 149), (600, 153), (602, 583), (603, 587), (606, 591), (585, 151), (605, 156), (54, 137), (589, 596), (397, 569), (405, 571), (417, 575), (544, 281), (607, 316), (213, 285), (228, 289), (242, 293), (253, 303), (263, 307), (271, 311), (274, 313), (276, 315), (553, 395), (608, 360), (319, 375), (323, 389), (546, 0)],
  [(555, 309), (556, 305), (570, 301), (502, 302), (252, 315), (254, 319), (505, 0)],
  [(555, 309), (556, 305), (197, 281), (214, 285), (229, 289), (243, 293), (254, 303), (272, 311), (275, 313), (277, 317), (502, 0)],
  [(593, 149), (602, 583), (603, 587), (606, 591), (611, 319), (609, 120), (585, 151), (4, 137), (592, 0)],
  [(543, 135), (602, 583), (603, 587), (606, 591), (612, 132), (575, 125), (585, 151), (2, 121), (35, 143), (37, 147), (41, 157), (494, 0)],
  [(570, 301), (571, 283), (593, 149), (602, 583), (603, 587), (606, 591), (611, 319), (193, 281), (218, 287), (232, 291), (250, 303), (261, 307), (269, 313), (270, 315), (271, 317), (585, 151), (562, 219), (584, 574), (385, 561), (417, 597), (613, 138), (5, 121), (34, 133), (50, 137), (591, 0)],
  [(528, 239), (530, 233), (593, 149), (602, 583), (603, 587), (606, 591), (585, 151), (534, 217), (537, 209), (539, 203), (540, 227), (541, 236), (158, 221), (176, 229), (182, 235), (501, 0)],
  [(555, 309), (556, 305), (614, 311), (186, 281), (206, 285), (221, 289), (230, 293), (231, 303), (233, 313), (234, 317), (502, 0)],
  [(555, 309), (556, 305), (614, 311), (185, 281), (205, 285), (215, 289), (216, 293), (217, 303), (219, 313), (220, 317), (502, 0)],
  [(570, 301), (571, 283), (593, 149), (602, 583), (603, 587), (606, 591), (611, 319), (616, 291), (617, 287), (187, 281), (236, 303), (238, 307), (240, 313), (241, 315), (242, 317), (585, 151), (562, 219), (584, 574), (385, 561), (417, 597), (613, 138), (5, 121), (34, 133), (50, 137), (591, 0)],
  [(593, 149), (602, 583), (603, 587), (606, 591), (611, 319), (616, 291), (617, 287), (585, 151), (613, 138), (5, 121), (34, 133), (50, 137), (591, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(530, 233), (555, 309), (556, 305), (570, 301), (571, 283), (611, 319), (616, 291), (617, 287), (619, 218), (114, 205), (131, 209), (149, 227), (151, 231), (500, 0)],
  [(614, 311), (618, 293), (189, 281), (208, 285), (223, 289), (251, 313), (253, 317), (610, 0)],
  [(555, 309), (556, 305), (614, 311), (618, 293), (621, 303), (195, 281), (212, 285), (227, 289), (273, 313), (276, 317), (502, 0)],
  [(570, 301), (571, 283), (611, 319), (616, 291), (617, 287), (621, 303), (622, 315), (562, 219), (584, 574), (385, 561), (417, 597), (619, 0)],
  [(555, 309), (556, 305), (614, 311), (618, 293), (621, 303), (623, 306), (210, 285), (225, 289), (502, 0)],
  [(611, 319), (621, 303), (622, 315), (624, 312), (262, 307), (584, 574), (385, 561), (417, 597), (620, 0)],
  [(5, 121), (24, 125), (56, 143), (58, 147), (615, 0)],
  [(602, 583), (603, 587), (626, 139), (575, 125), (609, 132), (35, 143), (37, 147), (615, 0)],
  [(523, 145), (543, 135), (593, 149), (600, 153), (602, 583), (603, 587), (606, 591), (585, 151), (582, 574), (399, 571), (413, 585), (626, 139), (627, 120), (0, 123), (2, 133), (4, 137), (6, 141), (13, 155), (14, 159), (512, 0)],
  [(555, 309), (556, 305), (568, 573), (569, 593), (570, 301), (571, 283), (602, 583), (603, 587), (606, 591), (611, 319), (622, 315), (196, 317), (628, 596), (397, 569), (405, 571), (417, 575), (495, 0)],
  [(570, 301), (571, 283), (611, 319), (616, 291), (617, 287), (621, 303), (622, 315), (625, 280), (191, 307), (194, 313), (507, 224), (562, 219), (159, 223), (508, 0)],
  [(449, 725), (454, 729), (459, 733), (464, 737), (472, 745), (476, 751), (477, 753), (478, 755), (488, 0)],
  [(568, 573), (569, 593), (602, 583), (603, 587), (606, 591), (631, 747), (444, 723), (468, 743), (473, 749), (474, 755), (475, 759), (520, 0)],
  [(440, 725), (441, 729), (442, 733), (443, 737), (444, 745), (445, 751), (446, 753), (447, 755), (488, 0)],
  [(568, 573), (569, 593), (602, 583), (603, 587), (606, 591), (631, 747), (633, 723), (448, 743), (450, 749), (451, 755), (452, 759), (520, 0)],
  [(448, 725), (453, 729), (458, 733), (463, 737), (468, 745), (469, 751), (470, 753), (471, 755), (488, 0)],
  [(548, 399), (614, 311), (618, 293), (621, 303), (622, 315), (196, 281), (213, 285), (228, 289), (263, 307), (274, 313), (553, 395), (608, 360), (319, 375), (323, 389), (546, 0)],
  [(452, 725), (457, 729), (462, 733), (467, 737), (475, 745), (483, 751), (485, 753), (486, 755), (488, 0)],
  [(568, 573), (569, 593), (570, 301), (571, 283), (606, 591), (611, 319), (616, 291), (617, 287), (621, 303), (622, 315), (631, 747), (633, 723), (635, 743), (636, 317), (637, 759), (572, 579), (625, 280), (191, 307), (194, 313), (562, 219), (629, 560), (382, 569), (383, 571), (385, 575), (386, 577), (389, 585), (393, 597), (489, 748), (632, 745), (634, 725), (455, 729), (460, 733), (465, 737), (479, 751), (480, 753), (488, 0)],
  [(633, 723), (635, 743), (637, 759), (638, 754), (451, 725), (456, 729), (461, 733), (466, 737), (474, 745), (481, 749), (482, 751), (484, 753), (517, 346), (289, 323), (312, 345), (313, 349), (511, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(523, 145), (593, 149), (600, 153), (602, 583), (603, 587), (606, 591), (639, 330), (585, 151), (287, 323), (301, 343), (302, 347), (519, 0)],
  [(633, 723), (635, 743), (637, 759), (638, 754), (640, 358), (451, 725), (456, 729), (461, 733), (466, 737), (474, 745), (481, 749), (482, 751), (484, 753), (304, 331), (314, 347), (517, 0)],
  [(278, 323), (279, 327), (280, 331), (281, 335), (282, 341), (283, 343), (284, 347), (285, 359), (487, 0)],
  [(633, 723), (635, 743), (637, 759), (638, 754), (451, 725), (456, 729), (461, 733), (466, 737), (474, 745), (481, 749), (482, 751), (484, 753), (517, 356), (290, 323), (311, 341), (315, 359), (509, 0)],
  [(530, 233), (636, 317), (642, 321), (643, 334), (630, 200), (288, 323), (305, 341), (306, 343), (308, 357), (309, 359), (93, 217), (97, 225), (518, 0)],
  [(644, 228), (99, 201), (150, 219), (160, 223), (508, 0)],
  [(530, 233), (642, 321), (643, 334), (645, 236), (288, 323), (305, 341), (306, 343), (308, 357), (309, 359), (145, 217), (168, 225), (176, 229), (518, 0)],
  [(593, 149), (602, 583), (603, 587), (606, 591), (646, 230), (585, 151), (100, 201), (110, 203), (128, 207), (144, 217), (151, 219), (157, 221), (161, 223), (167, 225), (175, 229), (178, 235), (179, 237), (563, 0)],
  [(570, 301), (571, 283), (611, 319), (616, 291), (617, 287), (621, 303), (622, 315), (636, 317), (1, 125), (7, 143), (9, 147), (11, 151), (625, 280), (536, 205), (537, 209), (191, 307), (194, 313), (647, 226), (98, 201), (166, 225), (169, 229), (170, 231), (507, 0)],
  [(570, 301), (571, 283), (611, 319), (616, 291), (617, 287), (621, 303), (622, 315), (636, 317), (98, 201), (118, 205), (135, 209), (166, 225), (169, 229), (170, 231), (625, 280), (191, 307), (194, 313), (507, 0)],
  [(1, 121), (21, 133), (24, 139), (28, 151), (31, 157), (605, 0)],
  [(523, 145), (528, 239), (530, 233), (593, 149), (602, 583), (603, 587), (606, 591), (649, 227), (650, 125), (105, 203), (112, 207), (113, 217), (114, 219), (115, 221), (116, 223), (121, 235), (122, 237), (585, 151), (516, 0)],
  [(523, 145), (528, 239), (530, 233), (570, 301), (571, 283), (593, 149), (602, 583), (603, 587), (606, 591), (611, 319), (616, 291), (617, 287), (621, 303), (622, 315), (636, 317), (649, 227), (650, 125), (648, 121), (585, 151), (625, 280), (651, 205), (534, 217), (535, 207), (539, 203), (191, 307), (194, 313), (647, 208), (562, 219), (132, 221), (133, 223), (138, 235), (516, 0)],
  [(568, 573), (569, 593), (570, 301), (571, 283), (606, 591), (611, 319), (616, 291), (617, 287), (621, 303), (622, 315), (636, 317), (642, 321), (652, 326), (572, 579), (625, 280), (286, 323), (292, 335), (293, 341), (294, 343), (296, 349), (297, 357), (298, 359), (191, 307), (194, 313), (562, 219), (629, 560), (382, 569), (386, 577), (389, 585), (510, 0)],
  [(289, 323), (295, 327), (302, 331), (307, 335), (310, 341), (312, 345), (313, 349), (314, 359), (511, 0)],
  [(570, 301), (571, 283), (611, 319), (616, 291), (617, 287), (621, 303), (622, 315), (636, 317), (103, 201), (122, 205), (139, 209), (168, 225), (176, 229), (179, 231), (625, 280), (191, 307), (194, 313), (507, 0)],
  [(593, 149), (602, 583), (603, 587), (606, 591), (636, 317), (649, 227), (650, 125), (655, 237), (585, 151), (630, 230), (128, 207), (151, 219), (157, 221), (161, 223), (167, 225), (178, 235), (563, 0)],
  [(642, 321), (650, 125), (654, 347), (655, 237), (2, 133), (4, 137), (653, 330), (291, 327), (299, 335), (300, 341), (303, 357), (641, 0)],
  [(570, 301), (571, 283), (593, 149), (602, 583), (603, 587), (606, 591), (611, 319), (616, 291), (617, 287), (621, 303), (622, 315), (636, 317), (649, 227), (650, 125), (655, 237), (657, 121), (585, 151), (625, 280), (651, 205), (191, 307), (194, 313), (562, 219), (532, 222), (96, 201), (160, 229), (630, 0)],
  [(523, 145), (528, 239), (530, 233), (593, 149), (602, 583), (603, 587), (606, 591), (649, 227), (650, 125), (655, 237), (657, 121), (106, 203), (124, 207), (130, 217), (131, 219), (132, 221), (133, 223), (138, 235), (585, 151), (516, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(593, 149), (602, 583), (603, 587), (606, 591), (650, 125), (657, 121), (659, 209), (585, 151), (651, 205), (658, 230), (534, 217), (539, 203), (100, 201), (175, 229), (656, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 600 then (if i < 560 then (if i < 540 then hintsAtPart0[i-520]?.getD [] else hintsAtPart1[i-540]?.getD []) else (if i < 580 then hintsAtPart2[i-560]?.getD [] else hintsAtPart3[i-580]?.getD [])) else (if i < 640 then (if i < 620 then hintsAtPart4[i-600]?.getD [] else hintsAtPart5[i-620]?.getD []) else (if i < 660 then hintsAtPart6[i-640]?.getD [] else hintsAtPart7[i-660]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (520+i)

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
theorem allSeedsChunk512 : (List.range' 512 8).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 520) : testSeed i = true := by
  have partition : List.range 520 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 8) := by decide +kernel
  have all : (List.range 520).all testSeed = true := by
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
theorem allRupChunk132 : (List.range' 132 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 141) : testRup i = true := by
  have partition : List.range 141 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 9) := by decide +kernel
  have all : (List.range 141).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 520 660 allSeeds
  · intro j lo hi
    have check := allRup (j-520) (by omega)
    have e : 520+(j-520) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30662_aux

theorem PEqualNP.Outside.L_lib_30662 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 6], [6, 7], [7, 16], [8, 9], [9, 17], [10, 18], [0, 19], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [7, 8], [9, 10], [0, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 20 →
      (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30662_aux.verified M hM
