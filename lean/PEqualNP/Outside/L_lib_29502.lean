import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29502_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [15, 16], [7, 8], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7, 16], [6, 7], [8, 9, 18], [8, 9], [0, 1]]
def n : ℕ := 20
def s : ℕ := 1
def t : ℕ := 4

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
  [81, 93],
  [81, 97],
  [81, 101],
  [81, 107],
  [81, 109],
  [81, 111],
  [81, 115],
  [81, 117],
  [81, 119],
  [91, 93],
  [91, 97],
  [91, 101],
  [91, 107],
  [91, 109],
  [91, 115],
  [91, 119],
  [93, 95],
  [93, 99],
  [93, 105],
  [93, 107]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [93, 109],
  [93, 113],
  [93, 117],
  [95, 97],
  [95, 101],
  [95, 107],
  [95, 109],
  [95, 115],
  [95, 119],
  [97, 99],
  [97, 105],
  [97, 113],
  [99, 101],
  [99, 107],
  [99, 109],
  [99, 111],
  [99, 115],
  [99, 117],
  [99, 119],
  [101, 105]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [101, 113],
  [105, 107],
  [105, 109],
  [105, 111],
  [105, 115],
  [105, 117],
  [105, 119],
  [107, 109],
  [107, 111],
  [107, 113],
  [107, 117],
  [109, 111],
  [109, 113],
  [109, 115],
  [109, 119],
  [111, 117],
  [113, 115],
  [113, 119],
  [115, 117],
  [121, 125]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [121, 133],
  [121, 135],
  [121, 137],
  [121, 139],
  [121, 145],
  [121, 149],
  [121, 151],
  [121, 153],
  [121, 155],
  [121, 157],
  [125, 133],
  [125, 135],
  [125, 137],
  [125, 139],
  [125, 141],
  [125, 145],
  [125, 147],
  [125, 149],
  [125, 151],
  [125, 153]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [125, 155],
  [125, 157],
  [125, 159],
  [133, 139],
  [133, 143],
  [133, 145],
  [133, 155],
  [133, 157],
  [135, 139],
  [135, 143],
  [135, 145],
  [135, 149],
  [135, 151],
  [135, 153],
  [135, 157],
  [139, 145],
  [139, 149],
  [139, 151],
  [139, 153],
  [139, 157]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [143, 145],
  [143, 149],
  [143, 151],
  [143, 153],
  [143, 157],
  [145, 149],
  [145, 151],
  [145, 153],
  [145, 155],
  [149, 151],
  [149, 153],
  [149, 155],
  [149, 157],
  [151, 153],
  [151, 155],
  [151, 157],
  [153, 155],
  [153, 157],
  [155, 157],
  [363, 365]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [363, 369],
  [363, 373],
  [363, 377],
  [363, 389],
  [365, 367],
  [365, 369],
  [365, 371],
  [365, 373],
  [365, 377],
  [365, 383],
  [365, 385],
  [365, 387],
  [365, 389],
  [365, 391],
  [365, 393],
  [365, 395],
  [365, 399],
  [367, 369],
  [367, 373],
  [367, 377]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [367, 383],
  [367, 389],
  [369, 371],
  [369, 383],
  [369, 385],
  [369, 387],
  [369, 393],
  [369, 399],
  [371, 373],
  [371, 377],
  [371, 389],
  [373, 383],
  [373, 385],
  [373, 387],
  [373, 393],
  [373, 399],
  [377, 383],
  [377, 385],
  [377, 387],
  [377, 393]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [377, 399],
  [383, 385],
  [383, 387],
  [383, 389],
  [383, 393],
  [383, 395],
  [383, 399],
  [385, 389],
  [385, 391],
  [385, 399],
  [387, 389],
  [389, 393],
  [389, 399],
  [487, 493],
  [487, 497],
  [487, 501],
  [487, 503],
  [487, 507],
  [487, 509],
  [487, 511]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [487, 515],
  [487, 517],
  [487, 519],
  [491, 493],
  [491, 501],
  [491, 503],
  [491, 519],
  [493, 495],
  [493, 499],
  [493, 503],
  [493, 507],
  [493, 511],
  [493, 517],
  [493, 519],
  [495, 501],
  [495, 503],
  [495, 519],
  [499, 501],
  [499, 503],
  [499, 519]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [501, 507],
  [501, 511],
  [501, 517],
  [503, 507],
  [503, 511],
  [503, 513],
  [503, 515],
  [503, 517],
  [503, 519],
  [507, 519],
  [513, 519],
  [517, 519],
  [521, 523],
  [521, 541],
  [521, 543],
  [521, 549],
  [521, 555],
  [521, 559],
  [523, 529],
  [523, 531]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [523, 535],
  [523, 539],
  [523, 543],
  [523, 549],
  [523, 551],
  [523, 555],
  [529, 541],
  [529, 543],
  [529, 559],
  [531, 541],
  [531, 543],
  [531, 559],
  [535, 541],
  [535, 543],
  [535, 559],
  [539, 541],
  [539, 543],
  [539, 559],
  [541, 543],
  [541, 549]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [541, 551],
  [541, 555],
  [543, 545],
  [543, 553],
  [543, 555],
  [543, 557],
  [543, 559],
  [545, 549],
  [549, 555],
  [549, 559],
  [551, 559],
  [555, 559],
  [641, 649],
  [641, 657],
  [641, 659],
  [641, 665],
  [641, 669],
  [641, 671],
  [641, 675],
  [641, 677]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [643, 645],
  [643, 649],
  [643, 659],
  [643, 669],
  [645, 647],
  [645, 649],
  [645, 657],
  [645, 659],
  [645, 661],
  [645, 665],
  [645, 667],
  [645, 669],
  [645, 671],
  [645, 675],
  [645, 677],
  [645, 679],
  [647, 649],
  [647, 659],
  [647, 669],
  [649, 657]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [649, 659],
  [649, 661],
  [649, 663],
  [649, 665],
  [649, 667],
  [649, 671],
  [649, 675],
  [649, 677],
  [649, 679],
  [657, 659],
  [657, 669],
  [657, 671],
  [659, 661],
  [659, 665],
  [659, 667],
  [659, 669],
  [659, 671],
  [659, 675],
  [659, 677],
  [659, 679]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [661, 669],
  [661, 671],
  [663, 665],
  [663, 669],
  [663, 675],
  [665, 669],
  [665, 671],
  [665, 677],
  [667, 669],
  [669, 671],
  [669, 675],
  [669, 677],
  [669, 679],
  [671, 675],
  [671, 677],
  [675, 677],
  [721, 723],
  [721, 727],
  [721, 729],
  [721, 731]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [721, 733],
  [721, 741],
  [721, 743],
  [721, 745],
  [721, 747],
  [721, 749],
  [721, 753],
  [721, 755],
  [721, 759],
  [723, 725],
  [723, 729],
  [723, 733],
  [723, 741],
  [723, 743],
  [723, 749],
  [723, 751],
  [725, 727],
  [725, 729],
  [725, 731],
  [725, 733]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [725, 741],
  [725, 743],
  [725, 745],
  [725, 747],
  [725, 749],
  [725, 753],
  [725, 755],
  [725, 759],
  [727, 729],
  [727, 733],
  [727, 749],
  [727, 751],
  [729, 731],
  [729, 741],
  [729, 743],
  [729, 745],
  [729, 747],
  [729, 751],
  [729, 753],
  [729, 759]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [731, 733],
  [731, 749],
  [731, 751],
  [733, 741],
  [733, 743],
  [733, 745],
  [733, 747],
  [733, 751],
  [733, 753],
  [733, 759],
  [741, 745],
  [741, 747],
  [741, 749],
  [741, 751],
  [741, 755],
  [741, 759],
  [743, 745],
  [743, 747],
  [743, 749],
  [743, 751]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [743, 755],
  [743, 759],
  [745, 749],
  [745, 751],
  [747, 749],
  [747, 751],
  [749, 751],
  [749, 753],
  [749, 759],
  [751, 753],
  [751, 755],
  [751, 759],
  [765, 767],
  [765, 771],
  [765, 775],
  [765, 779],
  [765, 783],
  [765, 787],
  [765, 791],
  [765, 793]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [765, 797],
  [767, 771],
  [767, 775],
  [767, 779],
  [767, 783],
  [767, 785],
  [767, 791],
  [767, 793],
  [767, 795],
  [767, 797],
  [771, 775],
  [771, 779],
  [771, 783],
  [771, 785],
  [771, 787],
  [771, 793],
  [771, 795],
  [775, 783],
  [775, 785],
  [775, 787]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [775, 793],
  [775, 795],
  [779, 783],
  [779, 785],
  [779, 787],
  [779, 793],
  [783, 785],
  [783, 787],
  [783, 791],
  [783, 793],
  [783, 797],
  [785, 787],
  [785, 791],
  [785, 793],
  [785, 795],
  [785, 797],
  [787, 791],
  [787, 793],
  [787, 795],
  [787, 797]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [791, 793],
  [793, 795],
  [793, 797],
  [795, 797],
  [364, 368, 372, 376, 382, 384, 388],
  [766, 770, 774, 778, 782, 786, 790, 792, 794, 796],
  [364, 368, 372, 376, 382, 388, 390, 398],
  [120, 124, 134, 138, 142, 144, 148, 150, 154, 156],
  [120, 124, 134, 138, 142, 144, 148, 152, 154, 156],
  [120, 124, 134, 138, 142, 144, 150, 152, 154, 156],
  [362, 372, 376, 384, 386, 390, 394, 398, 528, 530, 534, 538, 542, 548, 552, 556],
  [520, 528, 530, 534, 538, 544, 552, 554, 556],
  [368, 372, 376, 384, 388, 392, 394, 486, 490, 494, 498, 502, 506, 510, 516, 518],
  [640, 644, 648, 656, 658, 660, 664, 668, 674, 676],
  [92, 96, 100, 106, 108, 114, 118, 764, 770, 774, 778, 782, 784, 790, 792, 796],
  [648, 656, 658, 660, 668, 670, 674, 676, 678, 764, 766, 770, 782, 784, 786, 792],
  [648, 656, 660, 668, 670, 674, 676, 678, 764, 766, 770, 778, 782, 784, 786, 792],
  [640, 644, 648, 658, 662, 668, 670, 676],
  [80, 90, 92, 94, 98, 104, 106, 108, 110, 112, 114, 496, 500, 502, 516, 518],
  [766, 770, 774, 778, 784, 786, 790, 792, 796]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [364, 368, 372, 376, 384, 388, 394],
  [80, 90, 92, 94, 98, 104, 108, 110, 112, 116, 496, 500, 502, 506, 514, 518],
  [80, 90, 94, 98, 104, 106, 108, 112, 116, 492, 496, 500, 502, 510, 514, 518],
  [764, 766, 770, 774, 778, 782, 784, 786, 792, 794],
  [640, 644, 648, 658, 664, 668, 670, 674],
  [120, 124, 138, 142, 144, 148, 152, 156, 642, 646, 656, 660, 666, 670, 674, 678],
  [120, 124, 132, 134, 138, 142, 144, 148, 150, 152, 154],
  [120, 124, 132, 134, 138, 142, 148, 150, 152, 154],
  [368, 372, 376, 384, 388, 390, 394, 398, 486, 490, 494, 498, 502, 506, 512, 516],
  [368, 372, 376, 382, 384, 388, 486, 490, 494, 498, 506, 510, 512, 514, 516, 518],
  [720, 724, 728, 732, 740, 742, 748, 750],
  [124, 132, 134, 138, 148, 150, 152, 156, 362, 366, 376, 382, 384, 386, 394, 398],
  [132, 134, 136, 138, 148, 150, 152, 154, 156, 362, 364, 366, 382, 384, 386, 398],
  [720, 724, 728, 732, 744, 748, 750],
  [640, 644, 648, 664, 668, 670, 674, 676, 722, 726, 730, 740, 742, 746, 752, 758],
  [148, 150, 152, 640, 642, 644, 646, 656, 658, 660, 662, 664, 666, 674, 676, 678],
  [90, 92, 94, 96, 100, 106, 108, 110, 112, 116, 118, 764, 778, 782, 784, 794],
  [520, 528, 530, 534, 538, 542, 548, 550, 554],
  [520, 528, 530, 534, 538, 542, 548, 552, 556],
  [120, 124, 132, 134, 144, 148, 150, 152, 156, 722, 726, 740, 742, 746, 754, 758]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [362, 366, 370, 382, 384, 386, 392, 398, 644, 648, 656, 658, 668, 670, 674, 676],
  [764, 766, 770, 774, 778, 782, 784, 786, 790, 794, 796],
  [648, 668, 674, 676, 720, 722, 724, 726, 730, 740, 742, 744, 746, 750, 752, 758],
  [90, 92, 94, 96, 98, 100, 108, 110, 112, 114, 116, 118, 764, 782, 784, 786],
  [120, 132, 134, 136, 138, 144, 146, 148, 150, 152, 154, 156, 486, 500, 502, 518, 522, 540, 542, 558],
  [80, 90, 94, 98, 104, 106, 110, 112, 114, 492, 496, 500, 502, 508, 516, 518],
  [132, 136, 140, 148, 150, 156, 158, 764, 766, 774, 778, 782, 784, 786, 792, 794],
  [373, 382, 384, 386, 392, 398, 644, 648, 656, 658, 668, 670, 674, 676],
  [385],
  [149],
  [150, 134, 144, 640, 642, 644, 646, 656, 658, 660, 662, 664, 666, 674, 676, 678],
  [134, 144, 640, 642, 644, 646, 656, 658, 660, 662, 664, 666, 674, 676, 678],
  [144, 642, 646, 656, 660, 666, 670, 674, 678, 640, 644, 658, 662, 664, 676],
  [133, 124, 144, 134, 138, 152, 156],
  [665],
  [367],
  [369, 382, 668, 670, 398, 676, 656, 648, 644, 658, 674],
  [392, 386, 382, 398, 644, 648, 656, 658, 668, 670, 674, 676, 362],
  [393],
  [389, 648, 382, 668, 398, 676, 656, 670, 644, 658, 674]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [387],
  [675],
  [398, 648, 644, 658, 382, 670, 668, 676],
  [399],
  [145],
  [649],
  [669],
  [383],
  [658, 676, 644],
  [135, 642, 646, 656, 660, 666, 670, 678],
  [742, 732, 740, 748, 134, 124, 132, 152, 120, 150, 156, 722, 746, 754, 758],
  [732, 758, 748, 740, 134, 124, 132, 152, 120, 150, 156, 722, 746, 754, 744],
  [759],
  [677],
  [729],
  [749, 744, 722, 740, 742, 724, 746, 750, 720],
  [744, 722, 724, 740, 742, 746, 750, 720],
  [745],
  [733],
  [724, 742, 740, 750, 720]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [362, 138, 152, 124, 134, 156, 136, 132, 154, 150],
  [363],
  [151],
  [755],
  [723],
  [725, 120, 152, 124, 156, 132, 134],
  [747],
  [121],
  [748, 132, 152, 156, 124, 134],
  [132, 156, 152, 124, 134],
  [156, 124, 152, 134],
  [124, 152, 134],
  [749],
  [507, 558, 152, 134, 522, 540, 542],
  [486, 518, 502, 134, 152, 522, 540, 542, 558],
  [796, 114, 100, 96, 106, 118, 764, 770, 774, 778, 92, 784, 790, 792, 108, 786],
  [109, 94, 98, 106, 90, 104, 80, 492, 496, 500, 502, 508, 516, 518],
  [779, 764, 670, 658, 784, 786, 792],
  [105, 106, 796, 774, 764, 770, 778, 782, 784, 790, 792],
  [785]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [113, 118, 796, 106, 108, 764, 774, 778, 770, 790, 792, 786],
  [365, 486, 494, 506, 502, 490, 498, 510, 516, 518],
  [645, 135],
  [135],
  [124],
  [493],
  [93, 496, 518, 510, 500, 502, 514],
  [80, 98, 106, 90, 104, 94, 112, 508, 500, 502, 496, 516, 518, 510, 108, 514],
  [786, 764, 114, 106, 108, 774, 118, 96, 778, 770, 790, 792, 100, 92, 112, 98, 94, 90, 110, 116],
  [764, 774, 106, 112, 90, 94, 108, 100, 96, 118, 110, 116, 778, 114, 92, 770, 790, 792, 98],
  [774, 778, 770, 790, 792, 106, 112, 90, 94, 108, 100, 96, 118, 110, 116, 114, 92, 98],
  [779, 98, 112, 92, 94, 90, 108, 100, 114, 96, 118, 110, 116],
  [783, 100, 112, 90, 94, 108, 106, 96, 118, 110, 116, 114, 92, 98],
  [791, 98, 112, 92, 94, 90, 108, 100, 114, 96, 118, 110, 116, 782],
  [764, 100, 106, 112, 90, 94, 108, 92, 96, 118, 110, 116, 98, 114],
  [98, 94, 112, 90, 106, 108, 104, 508, 500, 502, 496, 516, 518, 510, 514],
  [765],
  [99, 94, 778, 782, 790, 112, 90, 108],
  [523],
  [555, 530, 534, 538, 528, 556, 552]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [549, 530, 528, 534, 538, 552, 556],
  [530, 528, 534, 538, 552, 556],
  [502, 518, 98, 107, 90, 540, 542, 558],
  [519],
  [541],
  [559],
  [543],
  [94, 112, 90, 108, 98, 80, 502],
  [770, 792, 774, 778, 106, 92, 114, 108, 118, 96, 782, 790, 100],
  [792, 774, 782, 778, 106, 92, 114, 108, 118, 96, 790, 100],
  [774, 114, 778, 790, 106, 92, 782, 108, 118, 96, 100],
  [671],
  [645, 766, 786, 770, 782, 778, 792],
  [766, 786, 778, 770, 782, 792],
  [503],
  [119, 106, 782, 792, 770, 790, 796, 778, 794, 774],
  [95, 90, 106, 778, 792, 786, 770, 782],
  [108, 90, 782, 778, 106, 770, 792, 786],
  [90, 106, 782, 778, 770, 792, 786],
  [106, 786, 782, 770, 792, 778]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [107],
  [113, 790, 778, 774, 782],
  [95, 790, 778, 774, 782],
  [108, 790, 782, 778, 112, 90, 94, 104],
  [770, 792, 782, 778, 90],
  [792, 778, 782, 90],
  [109],
  [721, 644, 640],
  [731],
  [751, 640, 644],
  [659],
  [779],
  [783],
  [786, 792],
  [792],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])))) else (if i < 440 then (if i < 360 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])) else (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []))) else (if i < 520 then (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD [])) else (if i < 560 then (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD []) else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 0, 6),
  (1, 2, 0, 8),
  (1, 2, 0, 10),
  (1, 2, 0, 13),
  (1, 2, 0, 14),
  (1, 2, 0, 15),
  (1, 2, 0, 17),
  (1, 2, 0, 18),
  (1, 2, 0, 19),
  (1, 2, 5, 6),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 5, 17),
  (1, 2, 5, 19),
  (1, 2, 6, 7),
  (1, 2, 6, 9),
  (1, 2, 6, 12),
  (1, 2, 6, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 6, 14),
  (1, 2, 6, 16),
  (1, 2, 6, 18),
  (1, 2, 7, 8),
  (1, 2, 7, 10),
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 7, 17),
  (1, 2, 7, 19),
  (1, 2, 8, 9),
  (1, 2, 8, 12),
  (1, 2, 8, 16),
  (1, 2, 9, 10),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 9, 15),
  (1, 2, 9, 17),
  (1, 2, 9, 18),
  (1, 2, 9, 19),
  (1, 2, 10, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 10, 16),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 2, 12, 15),
  (1, 2, 12, 17),
  (1, 2, 12, 18),
  (1, 2, 12, 19),
  (1, 2, 13, 14),
  (1, 2, 13, 15),
  (1, 2, 13, 16),
  (1, 2, 13, 18),
  (1, 2, 14, 15),
  (1, 2, 14, 16),
  (1, 2, 14, 17),
  (1, 2, 14, 19),
  (1, 2, 15, 18),
  (1, 2, 16, 17),
  (1, 2, 16, 19),
  (1, 2, 17, 18),
  (1, 3, 0, 2)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 12),
  (1, 3, 0, 14),
  (1, 3, 0, 15),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 0, 18),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 2, 16)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 17),
  (1, 3, 6, 18),
  (1, 3, 7, 9),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 16),
  (1, 3, 7, 18),
  (1, 3, 9, 12),
  (1, 3, 9, 14),
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 9, 18)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 11, 12),
  (1, 3, 11, 14),
  (1, 3, 11, 15),
  (1, 3, 11, 16),
  (1, 3, 11, 18),
  (1, 3, 12, 14),
  (1, 3, 12, 15),
  (1, 3, 12, 16),
  (1, 3, 12, 17),
  (1, 3, 14, 15),
  (1, 3, 14, 16),
  (1, 3, 14, 17),
  (1, 3, 14, 18),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 15, 18),
  (1, 3, 16, 17),
  (1, 3, 16, 18),
  (1, 3, 17, 18),
  (1, 9, 1, 2)
]

def keysAtPart6 : Array (Key) := #[
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 14),
  (1, 9, 2, 3),
  (1, 9, 2, 4),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 14),
  (1, 9, 2, 15),
  (1, 9, 2, 16),
  (1, 9, 2, 17),
  (1, 9, 2, 19),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 3, 11),
  (1, 9, 3, 14),
  (1, 9, 4, 5),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 16),
  (1, 9, 4, 19),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 14),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 16),
  (1, 9, 6, 19),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 16)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 8, 19),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 19),
  (1, 9, 12, 14),
  (1, 9, 12, 15),
  (1, 9, 12, 19),
  (1, 9, 13, 14),
  (1, 9, 14, 16),
  (1, 9, 14, 19),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 3, 15)
]

def keysAtPart9 : Array (Key) := #[
  (1, 12, 3, 17),
  (1, 12, 3, 18),
  (1, 12, 3, 19),
  (1, 12, 5, 6),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 5, 19),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 15),
  (1, 12, 6, 18),
  (1, 12, 6, 19),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 19),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 9, 19)
]

def keysAtPart10 : Array (Key) := #[
  (1, 12, 10, 13),
  (1, 12, 10, 15),
  (1, 12, 10, 18),
  (1, 12, 11, 13),
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 11, 17),
  (1, 12, 11, 18),
  (1, 12, 11, 19),
  (1, 12, 13, 19),
  (1, 12, 16, 19),
  (1, 12, 18, 19),
  (1, 13, 0, 1),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 0, 14),
  (1, 13, 0, 17),
  (1, 13, 0, 19),
  (1, 13, 1, 4),
  (1, 13, 1, 5)
]

def keysAtPart11 : Array (Key) := #[
  (1, 13, 1, 7),
  (1, 13, 1, 9),
  (1, 13, 1, 11),
  (1, 13, 1, 14),
  (1, 13, 1, 15),
  (1, 13, 1, 17),
  (1, 13, 4, 10),
  (1, 13, 4, 11),
  (1, 13, 4, 19),
  (1, 13, 5, 10),
  (1, 13, 5, 11),
  (1, 13, 5, 19),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 19),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 9, 19),
  (1, 13, 10, 11),
  (1, 13, 10, 14)
]

def keysAtPart12 : Array (Key) := #[
  (1, 13, 10, 15),
  (1, 13, 10, 17),
  (1, 13, 11, 12),
  (1, 13, 11, 16),
  (1, 13, 11, 17),
  (1, 13, 11, 18),
  (1, 13, 11, 19),
  (1, 13, 12, 14),
  (1, 13, 14, 17),
  (1, 13, 14, 19),
  (1, 13, 15, 19),
  (1, 13, 17, 19),
  (1, 16, 0, 4),
  (1, 16, 0, 8),
  (1, 16, 0, 9),
  (1, 16, 0, 12),
  (1, 16, 0, 14),
  (1, 16, 0, 15),
  (1, 16, 0, 17),
  (1, 16, 0, 18)
]

def keysAtPart13 : Array (Key) := #[
  (1, 16, 1, 2),
  (1, 16, 1, 4),
  (1, 16, 1, 9),
  (1, 16, 1, 14),
  (1, 16, 2, 3),
  (1, 16, 2, 4),
  (1, 16, 2, 8),
  (1, 16, 2, 9),
  (1, 16, 2, 10),
  (1, 16, 2, 12),
  (1, 16, 2, 13),
  (1, 16, 2, 14),
  (1, 16, 2, 15),
  (1, 16, 2, 17),
  (1, 16, 2, 18),
  (1, 16, 2, 19),
  (1, 16, 3, 4),
  (1, 16, 3, 9),
  (1, 16, 3, 14),
  (1, 16, 4, 8)
]

def keysAtPart14 : Array (Key) := #[
  (1, 16, 4, 9),
  (1, 16, 4, 10),
  (1, 16, 4, 11),
  (1, 16, 4, 12),
  (1, 16, 4, 13),
  (1, 16, 4, 15),
  (1, 16, 4, 17),
  (1, 16, 4, 18),
  (1, 16, 4, 19),
  (1, 16, 8, 9),
  (1, 16, 8, 14),
  (1, 16, 8, 15),
  (1, 16, 9, 10),
  (1, 16, 9, 12),
  (1, 16, 9, 13),
  (1, 16, 9, 14),
  (1, 16, 9, 15),
  (1, 16, 9, 17),
  (1, 16, 9, 18),
  (1, 16, 9, 19)
]

def keysAtPart15 : Array (Key) := #[
  (1, 16, 10, 14),
  (1, 16, 10, 15),
  (1, 16, 11, 12),
  (1, 16, 11, 14),
  (1, 16, 11, 17),
  (1, 16, 12, 14),
  (1, 16, 12, 15),
  (1, 16, 12, 18),
  (1, 16, 13, 14),
  (1, 16, 14, 15),
  (1, 16, 14, 17),
  (1, 16, 14, 18),
  (1, 16, 14, 19),
  (1, 16, 15, 17),
  (1, 16, 15, 18),
  (1, 16, 17, 18),
  (1, 18, 0, 1),
  (1, 18, 0, 3),
  (1, 18, 0, 4),
  (1, 18, 0, 5)
]

def keysAtPart16 : Array (Key) := #[
  (1, 18, 0, 6),
  (1, 18, 0, 10),
  (1, 18, 0, 11),
  (1, 18, 0, 12),
  (1, 18, 0, 13),
  (1, 18, 0, 14),
  (1, 18, 0, 16),
  (1, 18, 0, 17),
  (1, 18, 0, 19),
  (1, 18, 1, 2),
  (1, 18, 1, 4),
  (1, 18, 1, 6),
  (1, 18, 1, 10),
  (1, 18, 1, 11),
  (1, 18, 1, 14),
  (1, 18, 1, 15),
  (1, 18, 2, 3),
  (1, 18, 2, 4),
  (1, 18, 2, 5),
  (1, 18, 2, 6)
]

def keysAtPart17 : Array (Key) := #[
  (1, 18, 2, 10),
  (1, 18, 2, 11),
  (1, 18, 2, 12),
  (1, 18, 2, 13),
  (1, 18, 2, 14),
  (1, 18, 2, 16),
  (1, 18, 2, 17),
  (1, 18, 2, 19),
  (1, 18, 3, 4),
  (1, 18, 3, 6),
  (1, 18, 3, 14),
  (1, 18, 3, 15),
  (1, 18, 4, 5),
  (1, 18, 4, 10),
  (1, 18, 4, 11),
  (1, 18, 4, 12),
  (1, 18, 4, 13),
  (1, 18, 4, 15),
  (1, 18, 4, 16),
  (1, 18, 4, 19)
]

def keysAtPart18 : Array (Key) := #[
  (1, 18, 5, 6),
  (1, 18, 5, 14),
  (1, 18, 5, 15),
  (1, 18, 6, 10),
  (1, 18, 6, 11),
  (1, 18, 6, 12),
  (1, 18, 6, 13),
  (1, 18, 6, 15),
  (1, 18, 6, 16),
  (1, 18, 6, 19),
  (1, 18, 10, 12),
  (1, 18, 10, 13),
  (1, 18, 10, 14),
  (1, 18, 10, 15),
  (1, 18, 10, 17),
  (1, 18, 10, 19),
  (1, 18, 11, 12),
  (1, 18, 11, 13),
  (1, 18, 11, 14),
  (1, 18, 11, 15)
]

def keysAtPart19 : Array (Key) := #[
  (1, 18, 11, 17),
  (1, 18, 11, 19),
  (1, 18, 12, 14),
  (1, 18, 12, 15),
  (1, 18, 13, 14),
  (1, 18, 13, 15),
  (1, 18, 14, 15),
  (1, 18, 14, 16),
  (1, 18, 14, 19),
  (1, 18, 15, 16),
  (1, 18, 15, 17),
  (1, 18, 15, 19),
  (1, 19, 2, 3),
  (1, 19, 2, 5),
  (1, 19, 2, 7),
  (1, 19, 2, 9),
  (1, 19, 2, 11),
  (1, 19, 2, 13),
  (1, 19, 2, 15),
  (1, 19, 2, 16)
]

def keysAtPart20 : Array (Key) := #[
  (1, 19, 2, 18),
  (1, 19, 3, 5),
  (1, 19, 3, 7),
  (1, 19, 3, 9),
  (1, 19, 3, 11),
  (1, 19, 3, 12),
  (1, 19, 3, 15),
  (1, 19, 3, 16),
  (1, 19, 3, 17),
  (1, 19, 3, 18),
  (1, 19, 5, 7),
  (1, 19, 5, 9),
  (1, 19, 5, 11),
  (1, 19, 5, 12),
  (1, 19, 5, 13),
  (1, 19, 5, 16),
  (1, 19, 5, 17),
  (1, 19, 7, 11),
  (1, 19, 7, 12),
  (1, 19, 7, 13)
]

def keysAtPart21 : Array (Key) := #[
  (1, 19, 7, 16),
  (1, 19, 7, 17),
  (1, 19, 9, 11),
  (1, 19, 9, 12),
  (1, 19, 9, 13),
  (1, 19, 9, 16),
  (1, 19, 11, 12),
  (1, 19, 11, 13),
  (1, 19, 11, 15),
  (1, 19, 11, 16),
  (1, 19, 11, 18),
  (1, 19, 12, 13),
  (1, 19, 12, 15),
  (1, 19, 12, 16),
  (1, 19, 12, 17),
  (1, 19, 12, 18),
  (1, 19, 13, 15),
  (1, 19, 13, 16),
  (1, 19, 13, 17),
  (1, 19, 13, 18)
]

def keysAtPart22 : Array (Key) := #[
  (1, 19, 15, 16),
  (1, 19, 16, 17),
  (1, 19, 16, 18),
  (1, 19, 17, 18),
  (2, 1024682, 0, 0),
  (2, 502443, 0, 0),
  (2, 471722, 0, 0),
  (2, 599370, 0, 0),
  (2, 566602, 0, 0),
  (2, 550218, 0, 0),
  (2, 701763, 0, 0),
  (2, 585026, 0, 0),
  (2, 830126, 0, 0),
  (2, 632874, 0, 0),
  (2, 367271, 0, 0),
  (2, 79919, 0, 0),
  (2, 80431, 0, 0),
  (2, 734506, 0, 0),
  (2, 789766, 0, 0),
  (2, 373419, 0, 0)
]

def keysAtPart23 : Array (Key) := #[
  (2, 895658, 0, 0),
  (2, 666886, 0, 0),
  (2, 691526, 0, 0),
  (2, 211631, 0, 0),
  (2, 863530, 0, 0),
  (2, 697802, 0, 0),
  (2, 795914, 0, 0),
  (2, 800010, 0, 0),
  (2, 338606, 0, 0),
  (2, 1024686, 0, 0),
  (2, 995498, 0, 0),
  (2, 670987, 0, 0),
  (2, 539663, 0, 0),
  (2, 994474, 0, 0),
  (2, 601898, 0, 0),
  (2, 933839, 0, 0),
  (2, 137735, 0, 0),
  (2, 865602, 0, 0),
  (2, 701762, 0, 0),
  (2, 667402, 0, 0)
]

def keysAtPart24 : Array (Key) := #[
  (2, 605227, 0, 0),
  (2, 441007, 0, 0),
  (2, 638767, 0, 0),
  (2, 14343, 0, 0),
  (2, 527374, 0, 0),
  (2, 806214, 0, 0),
  (2, 211599, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))))) else (if i < 360 then (if i < 300 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))) else (if i < 420 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))) else (if i < 460 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(121, 363), (138, 367), (148, 371), (480, 0)],
  [(130, 365), (144, 369), (152, 373), (157, 377), (161, 383), (167, 389), (168, 391), (169, 399), (446, 0)],
  [(65, 121), (77, 125), (91, 135), (96, 139), (101, 143), (105, 145), (109, 151), (110, 153), (111, 155), (112, 157), (449, 0)],
  [(489, 149), (475, 152), (67, 121), (79, 125), (98, 139), (103, 143), (116, 155), (117, 157), (447, 0)],
  [(489, 149), (490, 150), (66, 121), (78, 125), (97, 139), (102, 143), (113, 153), (114, 155), (115, 157), (448, 0)],
  [(489, 149), (491, 134), (92, 151), (93, 153), (475, 0)],
  [(489, 149), (60, 121), (84, 143), (86, 155), (448, 0)],
  [(255, 641), (269, 645), (283, 649), (293, 659), (302, 663), (305, 669), (306, 671), (307, 677), (457, 0)],
  [(488, 385), (124, 365), (137, 369), (138, 373), (139, 377), (140, 383), (141, 389), (444, 0)],
  [(488, 385), (495, 367), (120, 363), (142, 371), (145, 387), (146, 393), (480, 0)],
  [(488, 385), (495, 367), (496, 369), (487, 373), (480, 370), (126, 365), (149, 377), (150, 389), (444, 0)],
  [(488, 385), (134, 365), (146, 369), (154, 373), (159, 377), (164, 383), (171, 389), (444, 0)],
  [(498, 393), (123, 363), (170, 387), (497, 0)],
  [(488, 385), (131, 365), (145, 369), (153, 373), (158, 377), (162, 383), (170, 389), (444, 0)],
  [(258, 641), (273, 645), (286, 649), (297, 659), (304, 663), (310, 669), (313, 671), (315, 677), (457, 0)],
  [(488, 385), (494, 665), (498, 393), (500, 387), (501, 675), (464, 640), (253, 657), (487, 373), (496, 369), (497, 362), (499, 389), (119, 365), (122, 377), (444, 0)],
  [(488, 385), (136, 365), (147, 369), (155, 373), (160, 377), (166, 383), (172, 389), (444, 0)],
  [(489, 149), (64, 121), (75, 125), (85, 133), (90, 135), (95, 139), (100, 143), (106, 151), (107, 153), (108, 155), (467, 0)],
  [(494, 665), (501, 675), (504, 145), (252, 641), (261, 643), (265, 645), (276, 647), (279, 657), (280, 659), (281, 661), (282, 663), (284, 667), (285, 671), (287, 677), (288, 679), (492, 0)],
  [(494, 665), (501, 675), (504, 145), (256, 641), (263, 643), (271, 645), (278, 647), (290, 657), (295, 659), (300, 661), (303, 663), (308, 667), (309, 671), (311, 677), (312, 679), (492, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(488, 385), (129, 365), (143, 369), (151, 373), (156, 377), (163, 389), (165, 395), (460, 0)],
  [(494, 665), (501, 675), (503, 399), (505, 649), (506, 669), (507, 383), (502, 670), (257, 641), (291, 657), (301, 661), (453, 0)],
  [(489, 149), (501, 675), (504, 145), (61, 121), (71, 125), (88, 139), (89, 143), (93, 153), (94, 157), (465, 0)],
  [(489, 149), (504, 145), (479, 726), (317, 721), (336, 725), (348, 729), (351, 751), (470, 0)],
  [(510, 742), (322, 721), (341, 725), (354, 729), (379, 751), (473, 0)],
  [(328, 721), (347, 725), (359, 729), (369, 733), (375, 741), (381, 743), (388, 749), (391, 751), (470, 0)],
  [(494, 665), (501, 675), (505, 649), (506, 669), (259, 641), (274, 645), (298, 659), (314, 671), (464, 0)],
  [(501, 675), (505, 649), (506, 669), (512, 759), (513, 677), (318, 721), (330, 723), (337, 725), (348, 727), (352, 731), (353, 741), (354, 743), (355, 745), (356, 747), (357, 751), (358, 753), (482, 0)],
  [(501, 675), (505, 649), (506, 669), (512, 759), (513, 677), (350, 727), (361, 731), (387, 753), (482, 0)],
  [(501, 675), (505, 649), (506, 669), (512, 759), (513, 677), (514, 729), (515, 749), (470, 732), (349, 727), (360, 731), (368, 753), (482, 0)],
  [(514, 729), (323, 721), (342, 725), (365, 733), (370, 741), (376, 743), (382, 749), (383, 751), (470, 0)],
  [(517, 745), (320, 721), (331, 723), (339, 725), (363, 741), (364, 743), (366, 747), (367, 751), (516, 0)],
  [(514, 729), (517, 745), (518, 733), (470, 748), (334, 723), (384, 747), (515, 0)],
  [(488, 385), (489, 149), (495, 367), (500, 387), (503, 399), (507, 383), (472, 364), (128, 377), (135, 395), (471, 0)],
  [(488, 385), (507, 383), (119, 365), (120, 369), (121, 373), (122, 377), (123, 389), (444, 0)],
  [(489, 149), (504, 145), (66, 121), (78, 125), (92, 135), (97, 139), (102, 143), (113, 153), (114, 155), (115, 157), (448, 0)],
  [(327, 721), (346, 725), (374, 741), (380, 743), (390, 751), (519, 0)],
  [(316, 721), (329, 725), (332, 741), (333, 743), (335, 751), (519, 0)],
  [(489, 149), (504, 145), (512, 759), (522, 151), (523, 755), (524, 723), (336, 727), (340, 741), (341, 743), (343, 747), (479, 0)],
  [(324, 721), (343, 725), (371, 741), (377, 743), (385, 751), (519, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(521, 363), (522, 151), (59, 125), (60, 133), (61, 135), (62, 137), (63, 139), (67, 153), (68, 155), (69, 157), (520, 0)],
  [(512, 759), (514, 729), (517, 745), (518, 733), (522, 151), (523, 755), (524, 723), (526, 747), (527, 121), (511, 740), (525, 725), (321, 721), (373, 751), (473, 0)],
  [(489, 149), (504, 145), (512, 759), (522, 151), (523, 755), (524, 723), (526, 747), (527, 121), (528, 748), (350, 727), (372, 741), (378, 743), (479, 0)],
  [(504, 145), (529, 132), (83, 139), (493, 0)],
  [(489, 149), (504, 145), (522, 151), (527, 121), (530, 156), (87, 133), (99, 139), (104, 143), (118, 155), (466, 0)],
  [(517, 745), (524, 723), (526, 747), (325, 721), (344, 725), (372, 741), (378, 743), (386, 751), (515, 0)],
  [(489, 149), (504, 145), (522, 151), (527, 121), (177, 487), (200, 501), (203, 503), (209, 519), (531, 124), (70, 133), (72, 137), (73, 139), (76, 147), (80, 155), (81, 157), (484, 0)],
  [(488, 385), (489, 149), (495, 367), (498, 393), (500, 387), (503, 399), (504, 145), (507, 383), (521, 363), (522, 151), (527, 121), (531, 124), (533, 507), (70, 133), (72, 137), (73, 139), (76, 147), (80, 155), (81, 157), (472, 364), (484, 500), (125, 369), (127, 373), (128, 377), (132, 389), (135, 395), (184, 491), (194, 495), (197, 499), (201, 511), (202, 517), (452, 0)],
  [(454, 782), (459, 766), (404, 0)],
  [(51, 111), (52, 113), (53, 115), (485, 0)],
  [(501, 675), (503, 399), (505, 649), (506, 669), (507, 383), (513, 677), (403, 767), (411, 771), (422, 783), (502, 644), (266, 657), (268, 661), (275, 679), (455, 0)],
  [(18, 93), (30, 97), (39, 101), (42, 109), (44, 115), (46, 119), (454, 0)],
  [(405, 767), (413, 771), (418, 775), (423, 779), (426, 783), (431, 787), (432, 791), (433, 793), (434, 795), (435, 797), (445, 0)],
  [(539, 785), (21, 93), (31, 97), (40, 101), (56, 115), (535, 0)],
  [(488, 385), (498, 393), (125, 369), (127, 373), (128, 377), (132, 389), (135, 395), (452, 0)],
  [(260, 643), (264, 647), (266, 657), (268, 661), (270, 667), (272, 671), (275, 679), (509, 0)],
  [(489, 149), (501, 675), (504, 145), (513, 677), (527, 121), (71, 125), (88, 139), (89, 143), (93, 153), (94, 157), (542, 645), (508, 658), (262, 643), (277, 647), (289, 657), (292, 661), (294, 667), (296, 671), (299, 679), (465, 0)],
  [(489, 149), (504, 145), (522, 151), (527, 121), (543, 135), (531, 152), (98, 139), (103, 143), (116, 155), (117, 157), (447, 0)],
  [(488, 385), (489, 149), (495, 367), (500, 387), (503, 399), (507, 383), (521, 363), (522, 151), (543, 135), (544, 124), (173, 487), (183, 491), (187, 495), (188, 499), (189, 503), (190, 507), (191, 511), (192, 517), (193, 519), (70, 133), (72, 137), (73, 139), (79, 153), (80, 155), (81, 157), (541, 365), (472, 0)],
  [(545, 493), (0, 81), (9, 91), (16, 95), (17, 99), (18, 105), (19, 107), (20, 109), (21, 113), (22, 117), (462, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(545, 493), (546, 93), (462, 116), (55, 111), (58, 115), (458, 0)],
  [(539, 785), (483, 782), (535, 796), (430, 0)],
  [(539, 785), (548, 786), (427, 783), (439, 797), (454, 0)],
  [(539, 785), (549, 764), (392, 767), (397, 787), (400, 797), (459, 0)],
  [(539, 785), (395, 765), (422, 783), (424, 787), (483, 0)],
  [(396, 765), (412, 771), (417, 775), (422, 779), (427, 787), (428, 791), (429, 793), (548, 0)],
  [(539, 785), (398, 765), (436, 787), (483, 0)],
  [(539, 785), (551, 779), (552, 783), (476, 794), (483, 786), (438, 0)],
  [(546, 93), (547, 80), (1, 97), (2, 101), (5, 111), (6, 115), (7, 117), (8, 119), (551, 779), (552, 783), (554, 764), (553, 791), (393, 771), (394, 775), (399, 793), (550, 0)],
  [(539, 785), (392, 767), (393, 771), (394, 775), (395, 779), (397, 787), (398, 791), (399, 793), (400, 797), (459, 0)],
  [(539, 785), (556, 765), (17, 93), (29, 97), (32, 101), (33, 107), (35, 111), (36, 115), (37, 117), (38, 119), (476, 794), (416, 771), (421, 775), (441, 793), (443, 797), (454, 0)],
  [(212, 521), (218, 529), (219, 531), (220, 535), (221, 539), (222, 543), (223, 549), (224, 551), (225, 555), (477, 0)],
  [(216, 521), (244, 543), (248, 549), (478, 0)],
  [(215, 521), (247, 545), (248, 555), (451, 0)],
  [(488, 385), (489, 149), (495, 367), (500, 387), (503, 399), (507, 383), (521, 363), (522, 151), (543, 135), (544, 124), (559, 555), (560, 549), (70, 133), (72, 137), (73, 139), (79, 153), (80, 155), (81, 157), (472, 364), (127, 373), (128, 377), (133, 391), (135, 395), (450, 542), (214, 521), (242, 545), (451, 0)],
  [(543, 135), (544, 124), (558, 523), (3, 81), (19, 93), (25, 95), (41, 105), (47, 109), (48, 111), (49, 113), (50, 117), (79, 153), (533, 507), (534, 486), (174, 497), (175, 501), (180, 515), (461, 0)],
  [(488, 385), (489, 149), (495, 367), (500, 387), (503, 399), (507, 383), (521, 363), (522, 151), (543, 135), (544, 124), (182, 487), (186, 491), (196, 495), (199, 499), (208, 503), (209, 507), (210, 513), (211, 517), (70, 133), (72, 137), (73, 139), (79, 153), (80, 155), (81, 157), (472, 364), (125, 369), (127, 373), (128, 377), (132, 389), (133, 391), (135, 395), (468, 0)],
  [(213, 521), (226, 529), (229, 531), (232, 535), (235, 539), (238, 543), (239, 549), (240, 551), (241, 555), (477, 0)],
  [(217, 521), (228, 529), (231, 531), (234, 535), (237, 539), (246, 543), (249, 549), (250, 551), (251, 555), (477, 0)],
  [(227, 529), (230, 531), (233, 535), (236, 539), (243, 553), (245, 557), (561, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(543, 135), (544, 124), (556, 765), (558, 523), (563, 519), (564, 541), (565, 559), (566, 543), (79, 153), (562, 107), (534, 486), (174, 497), (175, 501), (178, 509), (179, 511), (180, 515), (181, 517), (546, 93), (547, 104), (30, 97), (39, 101), (43, 111), (44, 115), (45, 117), (46, 119), (554, 0)],
  [(539, 785), (556, 765), (454, 796), (409, 767), (439, 787), (443, 795), (463, 0)],
  [(489, 149), (522, 151), (539, 785), (544, 124), (556, 765), (568, 770), (70, 133), (72, 137), (74, 141), (81, 157), (82, 159), (401, 767), (414, 787), (416, 795), (486, 0)],
  [(539, 785), (556, 765), (569, 792), (407, 767), (415, 771), (437, 787), (441, 795), (442, 797), (481, 0)],
  [(513, 677), (272, 645), (296, 659), (508, 0)],
  [(501, 675), (505, 649), (506, 669), (513, 677), (539, 785), (556, 765), (571, 671), (266, 657), (267, 659), (268, 661), (275, 679), (455, 0)],
  [(501, 675), (503, 399), (505, 649), (506, 669), (507, 383), (513, 677), (539, 785), (556, 765), (571, 671), (572, 645), (502, 658), (289, 657), (292, 661), (299, 679), (456, 0)],
  [(488, 385), (489, 149), (495, 367), (500, 387), (503, 399), (507, 383), (521, 363), (522, 151), (543, 135), (544, 124), (563, 519), (176, 487), (185, 491), (195, 495), (198, 499), (203, 507), (204, 511), (205, 513), (206, 515), (207, 517), (70, 133), (72, 137), (73, 139), (79, 153), (80, 155), (81, 157), (472, 364), (125, 369), (127, 373), (128, 377), (132, 389), (469, 0)],
  [(574, 503), (8, 81), (15, 91), (28, 95), (38, 99), (54, 109), (57, 113), (567, 0)],
  [(16, 93), (23, 97), (24, 101), (26, 109), (27, 115), (28, 119), (573, 766), (402, 775), (406, 791), (568, 0)],
  [(539, 785), (543, 135), (544, 124), (556, 765), (558, 523), (563, 519), (564, 541), (565, 559), (566, 543), (574, 503), (573, 766), (576, 95), (79, 153), (402, 775), (406, 791), (408, 795), (409, 797), (534, 486), (538, 105), (575, 119), (174, 497), (175, 501), (178, 509), (179, 511), (180, 515), (181, 517), (540, 113), (555, 98), (557, 0)],
  [(543, 135), (544, 124), (545, 493), (558, 523), (563, 519), (564, 541), (565, 559), (566, 543), (574, 503), (576, 95), (577, 108), (79, 153), (4, 81), (34, 99), (42, 105), (51, 111), (52, 113), (53, 115), (534, 486), (174, 497), (175, 501), (178, 509), (181, 517), (485, 0)],
  [(539, 785), (556, 765), (573, 766), (578, 90), (402, 775), (406, 791), (409, 797), (9, 93), (10, 97), (11, 101), (13, 109), (14, 115), (15, 119), (454, 0)],
  [(563, 519), (564, 541), (565, 559), (566, 543), (574, 503), (12, 91), (33, 99), (562, 0)],
  [(580, 107), (21, 93), (31, 97), (40, 101), (52, 109), (56, 115), (57, 119), (570, 0)],
  [(580, 107), (16, 93), (23, 97), (24, 101), (26, 109), (27, 115), (28, 119), (570, 0)],
  [(556, 765), (574, 503), (580, 107), (557, 99), (567, 80), (0, 93), (1, 97), (2, 101), (5, 111), (6, 115), (7, 117), (8, 119), (554, 0)],
  [(539, 785), (543, 135), (544, 124), (545, 493), (556, 765), (558, 523), (563, 519), (564, 541), (565, 559), (566, 543), (574, 503), (580, 107), (79, 153), (578, 786), (534, 486), (419, 775), (436, 791), (439, 797), (174, 497), (175, 501), (178, 509), (181, 517), (581, 113), (582, 95), (538, 105), (583, 108), (4, 81), (34, 99), (536, 0)],
  [(489, 149), (522, 151), (539, 785), (544, 124), (556, 765), (584, 770), (70, 133), (72, 137), (74, 141), (81, 157), (82, 159), (401, 767), (410, 775), (414, 787), (416, 795), (486, 0)],
  [(543, 135), (544, 124), (545, 493), (558, 523), (563, 519), (564, 541), (565, 559), (566, 543), (574, 503), (580, 107), (4, 81), (13, 91), (26, 95), (34, 99), (42, 105), (51, 111), (52, 113), (53, 115), (79, 153), (534, 486), (174, 497), (175, 501), (178, 509), (181, 517), (485, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(494, 665), (501, 675), (505, 649), (506, 669), (512, 759), (513, 677), (524, 723), (526, 747), (571, 671), (317, 727), (319, 731), (321, 741), (322, 743), (326, 753), (474, 0)],
  [(514, 729), (517, 745), (518, 733), (532, 749), (319, 721), (338, 725), (362, 751), (473, 0)],
  [(494, 665), (501, 675), (505, 649), (506, 669), (512, 759), (513, 677), (524, 723), (526, 747), (571, 671), (588, 731), (351, 727), (373, 741), (379, 743), (389, 753), (474, 0)],
  [(494, 665), (501, 675), (505, 649), (506, 669), (512, 759), (513, 677), (514, 729), (517, 745), (518, 733), (524, 723), (526, 747), (532, 749), (571, 671), (588, 731), (254, 641), (267, 645), (587, 721), (589, 751), (473, 724), (336, 727), (340, 741), (341, 743), (345, 753), (474, 0)],
  [(539, 785), (556, 765), (571, 671), (590, 659), (424, 787), (425, 793), (537, 0)],
  [(539, 785), (591, 779), (404, 767), (412, 771), (417, 775), (427, 787), (428, 791), (429, 793), (430, 797), (459, 0)],
  [(489, 149), (522, 151), (539, 785), (544, 124), (556, 765), (580, 107), (591, 779), (592, 783), (70, 133), (72, 137), (74, 141), (81, 157), (82, 159), (579, 770), (401, 767), (410, 775), (416, 795), (486, 0)],
  [(539, 785), (556, 765), (580, 107), (586, 109), (591, 779), (592, 783), (593, 786), (585, 90), (414, 771), (419, 775), (436, 791), (439, 797), (9, 93), (10, 97), (11, 101), (14, 115), (15, 119), (454, 0)],
  [(539, 785), (556, 765), (591, 779), (592, 783), (594, 792), (407, 767), (415, 771), (420, 775), (437, 787), (440, 791), (441, 795), (442, 797), (481, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 547 then (if i < 507 then hintsAtPart0[i-487]?.getD [] else (if i < 527 then hintsAtPart1[i-507]?.getD [] else hintsAtPart2[i-527]?.getD [])) else (if i < 567 then hintsAtPart3[i-547]?.getD [] else (if i < 587 then hintsAtPart4[i-567]?.getD [] else hintsAtPart5[i-587]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (487+i)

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
theorem allSeedsChunk480 : (List.range' 480 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 487) : testSeed i = true := by
  have partition : List.range 487 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 7) := by decide +kernel
  have all : (List.range 487).all testSeed = true := by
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
theorem allRupChunk108 : (List.range' 108 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 109) : testRup i = true := by
  have partition : List.range 109 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 1) := by decide +kernel
  have all : (List.range 109).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 487 595 allSeeds
  · intro j lo hi
    have check := allRup (j-487) (by omega)
    have e : 487+(j-487) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29502_aux

theorem PEqualNP.Outside.L_lib_29502 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 4], [4, 5], [5, 14], [15, 16], [7, 8], [17, 18], [9, 10], [0, 10], [0, 19], [1, 2, 12], [1, 2], [2, 3], [5, 6], [6, 7, 16], [6, 7], [8, 9, 18], [8, 9], [0, 1]]
    ∀ M : List (List ℕ), M.length = 20 →
      (∀ v : ℕ, v < 20 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 20 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29502_aux.verified M hM
