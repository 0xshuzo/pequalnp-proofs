import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30682_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 16], [6, 17], [7, 8], [18, 19], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6], [6, 7], [8, 9, 19], [8, 9], [0, 10, 21], [0, 10]]
def n : ℕ := 22
def s : ℕ := 11
def t : ℕ := 20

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
  [91, 97],
  [91, 99],
  [91, 101],
  [91, 103],
  [91, 105],
  [91, 107],
  [91, 109],
  [91, 111],
  [91, 117],
  [91, 121],
  [91, 123],
  [91, 125],
  [91, 127],
  [91, 129],
  [91, 131],
  [97, 111],
  [97, 115],
  [101, 111],
  [101, 115],
  [105, 111]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [105, 115],
  [109, 111],
  [109, 115],
  [111, 117],
  [111, 121],
  [111, 125],
  [111, 129],
  [115, 117],
  [115, 121],
  [115, 125],
  [115, 129],
  [133, 135],
  [133, 145],
  [133, 147],
  [133, 149],
  [133, 153],
  [133, 155],
  [133, 159],
  [133, 161],
  [133, 163]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [133, 165],
  [133, 167],
  [133, 169],
  [133, 171],
  [133, 175],
  [135, 137],
  [135, 145],
  [135, 147],
  [135, 151],
  [135, 157],
  [135, 159],
  [135, 163],
  [135, 165],
  [135, 167],
  [135, 175],
  [137, 145],
  [137, 147],
  [137, 149],
  [137, 151],
  [137, 153]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [137, 155],
  [137, 159],
  [137, 161],
  [137, 163],
  [137, 165],
  [137, 167],
  [137, 169],
  [137, 171],
  [137, 175],
  [145, 147],
  [145, 149],
  [145, 151],
  [145, 157],
  [145, 161],
  [145, 163],
  [145, 167],
  [145, 169],
  [145, 175],
  [147, 149],
  [147, 151]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [147, 153],
  [147, 155],
  [147, 157],
  [147, 159],
  [147, 161],
  [147, 163],
  [147, 165],
  [147, 167],
  [147, 169],
  [147, 171],
  [147, 173],
  [147, 175],
  [149, 151],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 163],
  [149, 165],
  [149, 167],
  [149, 175]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [151, 153],
  [151, 155],
  [151, 159],
  [151, 161],
  [151, 163],
  [151, 165],
  [151, 167],
  [151, 169],
  [151, 171],
  [151, 175],
  [153, 157],
  [153, 163],
  [153, 167],
  [153, 175],
  [155, 157],
  [155, 161],
  [155, 163],
  [155, 167],
  [155, 169],
  [155, 171]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [155, 173],
  [157, 159],
  [157, 161],
  [157, 163],
  [157, 165],
  [157, 167],
  [157, 169],
  [157, 171],
  [157, 175],
  [159, 161],
  [159, 163],
  [159, 167],
  [159, 169],
  [161, 163],
  [161, 165],
  [161, 167],
  [161, 175],
  [163, 165],
  [163, 167],
  [163, 169]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [163, 171],
  [163, 173],
  [163, 175],
  [165, 167],
  [165, 169],
  [165, 175],
  [167, 169],
  [167, 171],
  [167, 175],
  [169, 171],
  [169, 175],
  [171, 175],
  [173, 175],
  [221, 223],
  [221, 227],
  [221, 237],
  [221, 239],
  [221, 241],
  [221, 249],
  [221, 253]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [221, 257],
  [221, 259],
  [221, 261],
  [223, 225],
  [223, 229],
  [223, 235],
  [223, 239],
  [223, 245],
  [223, 249],
  [223, 251],
  [223, 253],
  [223, 263],
  [225, 227],
  [225, 237],
  [225, 241],
  [225, 245],
  [225, 257],
  [225, 259],
  [225, 261],
  [225, 263]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [227, 229],
  [227, 235],
  [227, 239],
  [227, 245],
  [227, 249],
  [227, 251],
  [227, 253],
  [227, 263],
  [229, 237],
  [229, 241],
  [229, 245],
  [229, 257],
  [229, 259],
  [229, 261],
  [229, 263],
  [235, 237],
  [235, 239],
  [235, 241],
  [235, 245],
  [235, 249]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [235, 253],
  [235, 259],
  [235, 261],
  [237, 239],
  [237, 243],
  [237, 245],
  [237, 249],
  [237, 251],
  [237, 253],
  [237, 261],
  [237, 263],
  [239, 241],
  [239, 245],
  [239, 249],
  [239, 257],
  [239, 259],
  [239, 261],
  [239, 263],
  [241, 245],
  [241, 249]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [241, 251],
  [241, 253],
  [241, 263],
  [243, 245],
  [243, 259],
  [243, 261],
  [245, 249],
  [245, 251],
  [245, 253],
  [245, 257],
  [245, 263],
  [247, 249],
  [247, 251],
  [247, 253],
  [249, 253],
  [249, 257],
  [249, 259],
  [249, 261],
  [249, 263],
  [251, 257]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [251, 259],
  [251, 261],
  [251, 263],
  [253, 257],
  [253, 259],
  [253, 261],
  [253, 263],
  [257, 259],
  [257, 261],
  [259, 263],
  [261, 263],
  [267, 283],
  [267, 285],
  [267, 301],
  [267, 303],
  [267, 305],
  [267, 307],
  [271, 283],
  [271, 285],
  [271, 301]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [271, 303],
  [271, 305],
  [271, 307],
  [275, 283],
  [275, 285],
  [275, 301],
  [275, 303],
  [275, 305],
  [275, 307],
  [283, 287],
  [283, 291],
  [283, 293],
  [283, 299],
  [285, 287],
  [285, 291],
  [285, 293],
  [285, 299],
  [285, 303],
  [285, 307],
  [287, 301]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [287, 305],
  [289, 303],
  [289, 307],
  [291, 301],
  [291, 303],
  [291, 305],
  [291, 307],
  [293, 301],
  [293, 305],
  [299, 301],
  [299, 303],
  [299, 305],
  [299, 307],
  [301, 303],
  [301, 307],
  [303, 305],
  [305, 307],
  [353, 355],
  [353, 359],
  [353, 363]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [353, 367],
  [353, 375],
  [353, 379],
  [353, 381],
  [353, 387],
  [355, 357],
  [355, 365],
  [355, 381],
  [355, 383],
  [355, 385],
  [355, 389],
  [355, 393],
  [355, 395],
  [357, 359],
  [357, 363],
  [357, 367],
  [357, 375],
  [357, 379],
  [357, 381],
  [357, 387]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [359, 361],
  [359, 365],
  [359, 377],
  [359, 383],
  [359, 385],
  [359, 389],
  [359, 393],
  [359, 395],
  [361, 363],
  [361, 367],
  [361, 387],
  [363, 365],
  [363, 377],
  [363, 383],
  [363, 385],
  [363, 389],
  [363, 393],
  [363, 395],
  [365, 367],
  [365, 375]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [365, 379],
  [365, 381],
  [365, 387],
  [367, 377],
  [367, 383],
  [367, 385],
  [367, 389],
  [367, 393],
  [367, 395],
  [375, 383],
  [375, 385],
  [375, 389],
  [375, 393],
  [377, 381],
  [377, 387],
  [377, 391],
  [377, 395],
  [379, 381],
  [379, 383],
  [379, 385]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [379, 389],
  [379, 393],
  [379, 395],
  [381, 383],
  [381, 385],
  [381, 389],
  [381, 393],
  [383, 387],
  [385, 387],
  [387, 389],
  [387, 393],
  [387, 395],
  [389, 391],
  [389, 395],
  [391, 393],
  [393, 395],
  [445, 447],
  [445, 451],
  [445, 455],
  [445, 459]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [445, 475],
  [445, 479],
  [445, 481],
  [447, 449],
  [447, 451],
  [447, 453],
  [447, 455],
  [447, 457],
  [447, 459],
  [447, 463],
  [447, 465],
  [447, 467],
  [447, 469],
  [447, 471],
  [447, 473],
  [447, 475],
  [447, 477],
  [447, 479],
  [447, 481],
  [447, 483]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [449, 451],
  [449, 455],
  [449, 459],
  [449, 475],
  [449, 479],
  [449, 481],
  [451, 453],
  [451, 455],
  [451, 457],
  [451, 459],
  [451, 463],
  [451, 465],
  [451, 467],
  [451, 469],
  [451, 471],
  [451, 473],
  [451, 479],
  [451, 481],
  [451, 483],
  [453, 455]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [453, 459],
  [453, 475],
  [455, 457],
  [455, 459],
  [455, 463],
  [455, 465],
  [455, 467],
  [455, 469],
  [455, 471],
  [455, 473],
  [455, 475],
  [455, 479],
  [455, 481],
  [455, 483],
  [457, 459],
  [457, 475],
  [459, 463],
  [459, 465],
  [459, 467],
  [459, 469]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [459, 471],
  [459, 473],
  [459, 475],
  [459, 477],
  [459, 479],
  [459, 483],
  [463, 465],
  [463, 467],
  [463, 475],
  [463, 479],
  [463, 481],
  [465, 467],
  [465, 469],
  [465, 475],
  [465, 479],
  [465, 483],
  [467, 469],
  [467, 475],
  [467, 477],
  [467, 479]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [467, 481],
  [467, 483],
  [469, 475],
  [469, 479],
  [469, 481],
  [469, 483],
  [471, 479],
  [471, 481],
  [473, 479],
  [473, 481],
  [475, 479],
  [475, 481],
  [475, 483],
  [477, 479],
  [477, 481],
  [477, 483],
  [479, 483],
  [481, 483],
  [617, 625],
  [617, 627]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [617, 629],
  [617, 631],
  [617, 633],
  [617, 637],
  [617, 639],
  [617, 643],
  [617, 647],
  [617, 649],
  [617, 651],
  [617, 653],
  [617, 657],
  [625, 631],
  [625, 635],
  [625, 641],
  [625, 643],
  [625, 651],
  [625, 655],
  [627, 633],
  [627, 635],
  [627, 641]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [627, 647],
  [627, 655],
  [627, 657],
  [627, 659],
  [629, 631],
  [629, 635],
  [629, 641],
  [629, 643],
  [629, 651],
  [629, 655],
  [631, 633],
  [631, 635],
  [631, 637],
  [631, 639],
  [631, 641],
  [631, 647],
  [631, 649],
  [631, 655],
  [631, 657],
  [633, 635]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [633, 637],
  [633, 639],
  [633, 643],
  [633, 651],
  [633, 655],
  [635, 637],
  [635, 639],
  [635, 643],
  [635, 647],
  [635, 649],
  [635, 651],
  [635, 653],
  [635, 657],
  [637, 641],
  [637, 643],
  [637, 647],
  [637, 651],
  [637, 655],
  [639, 641],
  [639, 643]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [639, 647],
  [639, 651],
  [639, 655],
  [639, 657],
  [641, 643],
  [641, 647],
  [641, 651],
  [641, 653],
  [641, 655],
  [641, 659],
  [643, 647],
  [643, 649],
  [643, 655],
  [643, 657],
  [647, 651],
  [647, 655],
  [647, 657],
  [647, 659],
  [649, 651],
  [649, 655]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [651, 655],
  [651, 657],
  [653, 655],
  [653, 657],
  [655, 657],
  [657, 659],
  [266, 270, 274, 284, 288, 290, 298, 300, 304],
  [354, 358, 362, 366, 374, 378, 380, 386, 390, 394],
  [446, 450, 454, 458, 462, 466, 468, 474, 478, 482],
  [458, 464, 468, 478, 480, 482, 624, 626, 628, 630, 632, 636, 638, 642, 646, 648, 650, 652],
  [136, 154, 160, 162, 164, 220, 222, 226, 234, 236, 238, 240, 244, 246, 256, 258, 260, 262],
  [132, 136, 146, 150, 154, 156, 162, 166, 168, 174],
  [446, 450, 454, 458, 464, 466, 474, 478, 480, 482],
  [616, 624, 626, 628, 630, 634, 640, 642, 646, 648, 650, 654, 656],
  [616, 626, 630, 634, 640, 646, 650, 654, 656],
  [220, 224, 228, 234, 236, 238, 244, 248, 250, 252, 256, 258, 260],
  [446, 450, 454, 458, 464, 466, 468, 474, 476, 478, 480],
  [444, 446, 448, 450, 454, 458, 462, 464, 466, 468, 470, 472, 474, 476, 482],
  [616, 626, 630, 634, 638, 642, 646, 650, 652, 654, 658],
  [358, 362, 366, 380, 386, 388, 392, 394, 444, 448, 452, 456, 462, 464, 466, 470, 472, 478]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [96, 98, 100, 102, 104, 106, 108, 116, 120, 122, 124, 126, 128, 130, 444, 462, 464, 466],
  [90, 96, 100, 104, 108, 116, 120, 124, 128],
  [220, 224, 228, 234, 236, 238, 242, 248, 250, 252, 256, 258, 262],
  [392, 444, 446, 448, 450, 452, 454, 456, 462, 464, 466, 468, 470, 472, 474, 476, 478, 482],
  [282, 284, 300, 302, 304, 306, 444, 446, 448, 450, 452, 462, 464, 466, 468, 470, 472, 474],
  [266, 270, 274, 286, 290, 292, 298, 302, 352, 356, 360, 364, 376, 382, 384, 388, 392, 394],
  [446, 450, 454, 458, 462, 464, 468, 474, 476, 478, 482],
  [220, 224, 228, 234, 236, 238, 244, 250, 252, 256, 258, 260, 262],
  [90, 110, 114, 132, 136, 144, 146, 148, 150, 152, 156, 160, 164, 166, 168, 170, 172, 174],
  [220, 224, 228, 234, 238, 242, 248, 250, 252, 256, 262],
  [134, 144, 146, 148, 152, 154, 158, 160, 162, 164, 166, 168, 170, 174, 616, 634, 640, 656],
  [132, 136, 144, 146, 150, 154, 156, 158, 162, 164, 166, 170, 174],
  [220, 224, 228, 234, 238, 244, 248, 250, 252, 258, 260],
  [354, 358, 362, 366, 376, 378, 386, 388, 392],
  [132, 136, 150, 154, 156, 158, 162, 164, 174, 222, 226, 234, 236, 240, 248, 256, 258, 260],
  [132, 136, 146, 150, 156, 160, 162, 166, 168, 170, 172],
  [136, 144, 148, 152, 156, 160, 162, 164, 166, 168, 172, 446, 454, 458, 462, 466, 478, 482],
  [134, 144, 148, 152, 154, 160, 164, 168, 616, 630, 634, 640, 642, 646, 650, 654, 656, 658],
  [616, 626, 630, 634, 638, 642, 650, 654, 658],
  [450, 454, 458, 464, 466, 468, 474, 476, 480, 482, 624, 628, 632, 636, 638, 646, 648, 654]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [132, 136, 146, 150, 154, 158, 162, 168, 174, 222, 226, 236, 240, 244, 248, 252, 258, 260],
  [393],
  [395, 386, 354, 362, 366, 378, 358],
  [386, 380, 354, 362, 366, 378, 374, 358],
  [469],
  [480, 478, 458, 454, 446, 474, 464, 450, 466],
  [481, 450, 454, 464, 446, 466, 458, 474],
  [450, 464, 454, 446, 466, 458, 474],
  [650, 648, 628, 630, 624, 642, 646, 626, 458, 464, 478, 480, 482, 632, 636, 638],
  [91, 464, 466, 444, 462],
  [111],
  [262, 220, 234, 236, 238, 256, 258, 154, 164, 136, 160, 222, 226, 162, 240, 246, 260],
  [220, 246, 234, 256, 258, 260, 236, 154, 164, 136, 160, 222, 226, 162, 240, 238],
  [651, 162, 164, 152, 154, 158, 160, 144, 134, 166, 168, 148, 174, 146, 170],
  [634, 656, 164, 162, 152, 154, 158, 160, 144, 134, 166, 168, 148, 174, 146, 170, 616],
  [483],
  [463],
  [253, 136, 236, 238, 256, 258, 154, 164, 234, 160, 162, 240, 260],
  [251, 136, 236, 238, 256, 258, 154, 164, 234, 160, 220, 162, 240, 260],
  [635, 642, 650, 630, 646, 626, 478, 464, 458, 480, 638]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [643, 152, 162, 164, 154, 158, 160, 144, 134, 166, 168, 148, 174, 146, 170],
  [617, 478, 480, 458, 464],
  [625, 646, 630, 626, 650, 634, 616, 656],
  [629, 646, 630, 626, 650, 634, 616, 656],
  [654, 646, 630, 626, 650, 634, 616, 656, 638, 642],
  [646, 638, 650, 630, 626, 642, 636, 464, 458, 480, 478, 656],
  [638, 626, 650, 630, 642, 636, 464, 458, 480, 478, 656],
  [626, 630, 650, 642, 656, 636, 464, 458, 480, 478],
  [135, 168, 166, 154, 146, 162, 174],
  [133, 134, 640, 154, 160, 654, 168, 164, 650, 634, 630, 642, 646, 616, 656, 658],
  [149, 132, 162, 160, 146, 166, 168, 170],
  [151, 134, 640, 154, 160, 654, 168, 164, 650, 634, 630, 642, 646, 148, 616, 656, 658],
  [171],
  [157, 160, 616, 154, 634, 162, 148, 166, 168, 174, 146, 656],
  [160, 656, 616, 154, 634, 166, 168, 174, 146, 162, 132, 150],
  [161],
  [616, 634, 642, 650, 154, 166, 168, 174, 146, 162, 132, 150],
  [479],
  [458, 464, 617],
  [464, 617]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [465],
  [147, 168, 654, 134, 154, 640, 650, 634, 642, 646, 148, 630, 656, 658],
  [168, 132, 654, 134, 154, 650, 634, 642, 646, 148, 630, 656, 658, 166, 174, 640, 150],
  [169, 174, 640, 154, 166, 634, 650, 654, 642, 646, 630, 656, 658],
  [165, 174, 134, 154, 650, 634, 642, 646, 148, 630, 656, 658, 166, 654, 640],
  [174, 166, 134, 154, 650, 634, 642, 646, 148, 630, 656, 658, 654, 640],
  [166, 154, 134, 650, 634, 642, 646, 148, 630, 656, 658, 654, 640],
  [154, 134, 654, 640, 650, 634, 642, 646, 148, 630, 656, 658],
  [155],
  [135],
  [149],
  [458, 656, 626, 650, 642, 630, 636],
  [459],
  [635],
  [626, 630, 642, 650, 656],
  [630, 642, 650, 656],
  [90, 132, 136, 150, 156, 146, 164, 166, 158, 174, 152, 168, 144, 172],
  [466, 91],
  [467],
  [245, 240, 150, 164, 162, 156, 174, 136, 234, 236, 132, 158, 256, 258, 260]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [388, 354, 386, 362, 366, 378, 358, 444, 394, 448, 452, 456, 470, 472],
  [354, 362, 358, 386, 366, 394, 378, 444, 448, 452, 456, 470, 472],
  [362, 386, 358, 366, 444, 394, 448, 452, 456, 470, 472, 378],
  [271, 300, 302, 304, 306, 446, 450, 474],
  [283, 270, 266, 274, 302, 352, 356, 360, 364, 376, 382, 384, 388, 394],
  [300, 304, 266, 302, 352, 356, 360, 364, 376, 382, 384, 388, 394, 450, 274, 306, 446, 474],
  [301, 388, 394, 384, 352, 356, 360, 364, 376, 382],
  [275, 306, 300, 302, 304, 446, 450, 474],
  [306, 356, 300, 302, 304, 446, 474, 352, 360, 364, 376, 382, 384, 388, 394, 450],
  [307],
  [385, 472, 470, 444, 448, 452, 456],
  [353, 472, 470, 444, 456, 448, 452],
  [357, 472, 470, 444, 456, 448, 452],
  [383, 472, 470, 456, 452, 444, 448],
  [395],
  [455, 378, 358, 366, 362, 386],
  [457],
  [453],
  [447, 378, 358, 366, 362, 386],
  [378, 366, 358, 362, 386, 474]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [449],
  [474, 366, 358, 386, 362, 450, 446],
  [303],
  [165],
  [168, 156, 166, 146, 132, 162, 136, 150],
  [156, 150, 166, 136, 132, 162, 146],
  [150, 166, 146, 132, 162, 136],
  [166, 146, 162, 132, 136],
  [657],
  [226, 222, 162, 146, 136, 244, 236, 240, 132, 258, 260, 256, 234, 220, 238],
  [227, 238, 258, 236, 220, 244, 262, 252, 256, 234, 260, 250],
  [238, 240, 258, 236, 220, 244, 256, 234, 260, 162, 146, 136, 262, 132],
  [240, 234, 162, 146, 136, 244, 236, 258, 260, 220, 256, 132, 262],
  [234, 256, 258, 236, 220, 244, 262, 260, 162, 146, 136, 132],
  [235, 258, 162, 146, 136, 244, 236, 132, 260],
  [259],
  [236, 260, 136, 234, 132, 256, 162, 220, 262, 146],
  [237, 262, 238, 220, 252, 256, 234],
  [262, 146, 238, 220, 252, 256, 136, 132, 162, 234],
  [146, 162, 132, 136, 252, 238, 220, 256, 234]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [263, 260, 150, 132, 156, 174, 136, 234, 236, 158, 256, 162],
  [240, 248, 238, 220, 234, 252, 256, 162, 132, 136, 236, 260],
  [248, 260, 238, 220, 252, 256, 162, 132, 136, 236, 234],
  [260, 236, 238, 220, 234, 252, 256, 162, 132, 136],
  [236, 162, 238, 220, 252, 256, 234, 132, 136],
  [237],
  [136, 132, 220, 252, 256, 234, 238],
  [132, 238, 252, 256, 234, 220],
  [133],
  [136, 174, 248, 260, 162, 234, 222, 240, 256, 226, 220, 262, 244],
  [174, 248, 162, 260, 234, 222, 240, 256, 226, 220, 262, 244],
  [239, 162],
  [220, 256, 234, 162],
  [175],
  [256, 234, 167, 162],
  [234, 167, 162],
  [146, 136, 162],
  [481],
  [361, 474, 446, 450],
  [377, 474, 446, 450]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [389, 444, 472, 470],
  [631, 454, 474, 450, 476],
  [633],
  [643, 476, 450, 474, 454],
  [447, 630],
  [305, 376, 360, 364, 384, 352, 356, 382, 388],
  [163],
  [365],
  [447],
  [136, 166, 454],
  [166, 454],
  [167],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 260 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])) else (if i < 300 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []) else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD [])) else (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))) else (if i < 640 then (if i < 580 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD []) else (if i < 600 then rowsAtPart29[i-580]?.getD [] else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD []))) else (if i < 680 then (if i < 660 then rowsAtPart32[i-640]?.getD [] else rowsAtPart33[i-660]?.getD []) else (if i < 700 then rowsAtPart34[i-680]?.getD [] else (if i < 720 then rowsAtPart35[i-700]?.getD [] else rowsAtPart36[i-720]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 14),
  (1, 2, 1, 16),
  (1, 2, 1, 17),
  (1, 2, 1, 18),
  (1, 2, 1, 19),
  (1, 2, 1, 20),
  (1, 2, 1, 21),
  (1, 2, 4, 11),
  (1, 2, 4, 13),
  (1, 2, 6, 11),
  (1, 2, 6, 13),
  (1, 2, 8, 11)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 8, 13),
  (1, 2, 10, 11),
  (1, 2, 10, 13),
  (1, 2, 11, 14),
  (1, 2, 11, 16),
  (1, 2, 11, 18),
  (1, 2, 11, 20),
  (1, 2, 13, 14),
  (1, 2, 13, 16),
  (1, 2, 13, 18),
  (1, 2, 13, 20),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 0, 15)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 0, 18),
  (1, 3, 0, 19),
  (1, 3, 0, 21),
  (1, 3, 1, 2),
  (1, 3, 1, 6),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 1, 15),
  (1, 3, 1, 16),
  (1, 3, 1, 17),
  (1, 3, 1, 21),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 2, 11),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19),
  (1, 3, 2, 21),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 12),
  (1, 3, 6, 14),
  (1, 3, 6, 15),
  (1, 3, 6, 17),
  (1, 3, 6, 18),
  (1, 3, 6, 21),
  (1, 3, 7, 8),
  (1, 3, 7, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 7, 15),
  (1, 3, 7, 16),
  (1, 3, 7, 17),
  (1, 3, 7, 18),
  (1, 3, 7, 19),
  (1, 3, 7, 20),
  (1, 3, 7, 21),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 15),
  (1, 3, 8, 16),
  (1, 3, 8, 17),
  (1, 3, 8, 21)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 13),
  (1, 3, 9, 14),
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 9, 17),
  (1, 3, 9, 18),
  (1, 3, 9, 19),
  (1, 3, 9, 21),
  (1, 3, 10, 12),
  (1, 3, 10, 15),
  (1, 3, 10, 17),
  (1, 3, 10, 21),
  (1, 3, 11, 12),
  (1, 3, 11, 14),
  (1, 3, 11, 15),
  (1, 3, 11, 17),
  (1, 3, 11, 18),
  (1, 3, 11, 19)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 11, 20),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 3, 12, 15),
  (1, 3, 12, 16),
  (1, 3, 12, 17),
  (1, 3, 12, 18),
  (1, 3, 12, 19),
  (1, 3, 12, 21),
  (1, 3, 13, 14),
  (1, 3, 13, 15),
  (1, 3, 13, 17),
  (1, 3, 13, 18),
  (1, 3, 14, 15),
  (1, 3, 14, 16),
  (1, 3, 14, 17),
  (1, 3, 14, 21),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 15, 18)
]

def keysAtPart7 : Array (Key) := #[
  (1, 3, 15, 19),
  (1, 3, 15, 20),
  (1, 3, 15, 21),
  (1, 3, 16, 17),
  (1, 3, 16, 18),
  (1, 3, 16, 21),
  (1, 3, 17, 18),
  (1, 3, 17, 19),
  (1, 3, 17, 21),
  (1, 3, 18, 19),
  (1, 3, 18, 21),
  (1, 3, 19, 21),
  (1, 3, 20, 21),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 14),
  (1, 5, 0, 16)
]

def keysAtPart8 : Array (Key) := #[
  (1, 5, 0, 18),
  (1, 5, 0, 19),
  (1, 5, 0, 20),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 1, 14),
  (1, 5, 1, 15),
  (1, 5, 1, 16),
  (1, 5, 1, 21),
  (1, 5, 2, 3),
  (1, 5, 2, 8),
  (1, 5, 2, 10),
  (1, 5, 2, 12),
  (1, 5, 2, 18),
  (1, 5, 2, 19),
  (1, 5, 2, 20),
  (1, 5, 2, 21)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 9),
  (1, 5, 3, 12),
  (1, 5, 3, 14),
  (1, 5, 3, 15),
  (1, 5, 3, 16),
  (1, 5, 3, 21),
  (1, 5, 4, 8),
  (1, 5, 4, 10),
  (1, 5, 4, 12),
  (1, 5, 4, 18),
  (1, 5, 4, 19),
  (1, 5, 4, 20),
  (1, 5, 4, 21),
  (1, 5, 7, 8),
  (1, 5, 7, 9),
  (1, 5, 7, 10),
  (1, 5, 7, 12),
  (1, 5, 7, 14)
]

def keysAtPart10 : Array (Key) := #[
  (1, 5, 7, 16),
  (1, 5, 7, 19),
  (1, 5, 7, 20),
  (1, 5, 8, 9),
  (1, 5, 8, 11),
  (1, 5, 8, 12),
  (1, 5, 8, 14),
  (1, 5, 8, 15),
  (1, 5, 8, 16),
  (1, 5, 8, 20),
  (1, 5, 8, 21),
  (1, 5, 9, 10),
  (1, 5, 9, 12),
  (1, 5, 9, 14),
  (1, 5, 9, 18),
  (1, 5, 9, 19),
  (1, 5, 9, 20),
  (1, 5, 9, 21),
  (1, 5, 10, 12),
  (1, 5, 10, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 5, 10, 15),
  (1, 5, 10, 16),
  (1, 5, 10, 21),
  (1, 5, 11, 12),
  (1, 5, 11, 19),
  (1, 5, 11, 20),
  (1, 5, 12, 14),
  (1, 5, 12, 15),
  (1, 5, 12, 16),
  (1, 5, 12, 18),
  (1, 5, 12, 21),
  (1, 5, 13, 14),
  (1, 5, 13, 15),
  (1, 5, 13, 16),
  (1, 5, 14, 16),
  (1, 5, 14, 18),
  (1, 5, 14, 19),
  (1, 5, 14, 20),
  (1, 5, 14, 21),
  (1, 5, 15, 18)
]

def keysAtPart12 : Array (Key) := #[
  (1, 5, 15, 19),
  (1, 5, 15, 20),
  (1, 5, 15, 21),
  (1, 5, 16, 18),
  (1, 5, 16, 19),
  (1, 5, 16, 20),
  (1, 5, 16, 21),
  (1, 5, 18, 19),
  (1, 5, 18, 20),
  (1, 5, 19, 21),
  (1, 5, 20, 21),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 18),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 1, 21),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 18)
]

def keysAtPart13 : Array (Key) := #[
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 5, 21),
  (1, 6, 9, 11),
  (1, 6, 9, 13),
  (1, 6, 9, 14),
  (1, 6, 9, 17),
  (1, 6, 10, 11),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 10, 17),
  (1, 6, 10, 19),
  (1, 6, 10, 21),
  (1, 6, 11, 18)
]

def keysAtPart14 : Array (Key) := #[
  (1, 6, 11, 20),
  (1, 6, 12, 19),
  (1, 6, 12, 21),
  (1, 6, 13, 18),
  (1, 6, 13, 19),
  (1, 6, 13, 20),
  (1, 6, 13, 21),
  (1, 6, 14, 18),
  (1, 6, 14, 20),
  (1, 6, 17, 18),
  (1, 6, 17, 19),
  (1, 6, 17, 20),
  (1, 6, 17, 21),
  (1, 6, 18, 19),
  (1, 6, 18, 21),
  (1, 6, 19, 20),
  (1, 6, 20, 21),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5)
]

def keysAtPart15 : Array (Key) := #[
  (1, 8, 0, 7),
  (1, 8, 0, 11),
  (1, 8, 0, 13),
  (1, 8, 0, 14),
  (1, 8, 0, 17),
  (1, 8, 1, 2),
  (1, 8, 1, 6),
  (1, 8, 1, 14),
  (1, 8, 1, 15),
  (1, 8, 1, 16),
  (1, 8, 1, 18),
  (1, 8, 1, 20),
  (1, 8, 1, 21),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 11),
  (1, 8, 2, 13),
  (1, 8, 2, 14),
  (1, 8, 2, 17)
]

def keysAtPart16 : Array (Key) := #[
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 12),
  (1, 8, 3, 15),
  (1, 8, 3, 16),
  (1, 8, 3, 18),
  (1, 8, 3, 20),
  (1, 8, 3, 21),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 17),
  (1, 8, 5, 6),
  (1, 8, 5, 12),
  (1, 8, 5, 15),
  (1, 8, 5, 16),
  (1, 8, 5, 18),
  (1, 8, 5, 20),
  (1, 8, 5, 21),
  (1, 8, 6, 7),
  (1, 8, 6, 11)
]

def keysAtPart17 : Array (Key) := #[
  (1, 8, 6, 13),
  (1, 8, 6, 14),
  (1, 8, 6, 17),
  (1, 8, 7, 12),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 18),
  (1, 8, 7, 20),
  (1, 8, 7, 21),
  (1, 8, 11, 15),
  (1, 8, 11, 16),
  (1, 8, 11, 18),
  (1, 8, 11, 20),
  (1, 8, 12, 14),
  (1, 8, 12, 17),
  (1, 8, 12, 19),
  (1, 8, 12, 21),
  (1, 8, 13, 14),
  (1, 8, 13, 15),
  (1, 8, 13, 16)
]

def keysAtPart18 : Array (Key) := #[
  (1, 8, 13, 18),
  (1, 8, 13, 20),
  (1, 8, 13, 21),
  (1, 8, 14, 15),
  (1, 8, 14, 16),
  (1, 8, 14, 18),
  (1, 8, 14, 20),
  (1, 8, 15, 17),
  (1, 8, 16, 17),
  (1, 8, 17, 18),
  (1, 8, 17, 20),
  (1, 8, 17, 21),
  (1, 8, 18, 19),
  (1, 8, 18, 21),
  (1, 8, 19, 20),
  (1, 8, 20, 21),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9)
]

def keysAtPart19 : Array (Key) := #[
  (1, 10, 2, 17),
  (1, 10, 2, 19),
  (1, 10, 2, 20),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 6),
  (1, 10, 3, 7),
  (1, 10, 3, 8),
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 15),
  (1, 10, 3, 16),
  (1, 10, 3, 17),
  (1, 10, 3, 18),
  (1, 10, 3, 19),
  (1, 10, 3, 20),
  (1, 10, 3, 21)
]

def keysAtPart20 : Array (Key) := #[
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 17),
  (1, 10, 4, 19),
  (1, 10, 4, 20),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 15),
  (1, 10, 5, 16),
  (1, 10, 5, 19),
  (1, 10, 5, 20),
  (1, 10, 5, 21),
  (1, 10, 6, 7)
]

def keysAtPart21 : Array (Key) := #[
  (1, 10, 6, 9),
  (1, 10, 6, 17),
  (1, 10, 7, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 15),
  (1, 10, 7, 16),
  (1, 10, 7, 17),
  (1, 10, 7, 19),
  (1, 10, 7, 20),
  (1, 10, 7, 21),
  (1, 10, 8, 9),
  (1, 10, 8, 17),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14)
]

def keysAtPart22 : Array (Key) := #[
  (1, 10, 9, 15),
  (1, 10, 9, 16),
  (1, 10, 9, 17),
  (1, 10, 9, 18),
  (1, 10, 9, 19),
  (1, 10, 9, 21),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 17),
  (1, 10, 11, 19),
  (1, 10, 11, 20),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 17),
  (1, 10, 12, 19),
  (1, 10, 12, 21),
  (1, 10, 13, 14),
  (1, 10, 13, 17),
  (1, 10, 13, 18),
  (1, 10, 13, 19)
]

def keysAtPart23 : Array (Key) := #[
  (1, 10, 13, 20),
  (1, 10, 13, 21),
  (1, 10, 14, 17),
  (1, 10, 14, 19),
  (1, 10, 14, 20),
  (1, 10, 14, 21),
  (1, 10, 15, 19),
  (1, 10, 15, 20),
  (1, 10, 16, 19),
  (1, 10, 16, 20),
  (1, 10, 17, 19),
  (1, 10, 17, 20),
  (1, 10, 17, 21),
  (1, 10, 18, 19),
  (1, 10, 18, 20),
  (1, 10, 18, 21),
  (1, 10, 19, 21),
  (1, 10, 20, 21),
  (1, 14, 0, 4),
  (1, 14, 0, 5)
]

def keysAtPart24 : Array (Key) := #[
  (1, 14, 0, 6),
  (1, 14, 0, 7),
  (1, 14, 0, 8),
  (1, 14, 0, 10),
  (1, 14, 0, 11),
  (1, 14, 0, 13),
  (1, 14, 0, 15),
  (1, 14, 0, 16),
  (1, 14, 0, 17),
  (1, 14, 0, 18),
  (1, 14, 0, 20),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 12),
  (1, 14, 4, 13),
  (1, 14, 4, 17),
  (1, 14, 4, 19),
  (1, 14, 5, 8),
  (1, 14, 5, 9),
  (1, 14, 5, 12)
]

def keysAtPart25 : Array (Key) := #[
  (1, 14, 5, 15),
  (1, 14, 5, 19),
  (1, 14, 5, 20),
  (1, 14, 5, 21),
  (1, 14, 6, 7),
  (1, 14, 6, 9),
  (1, 14, 6, 12),
  (1, 14, 6, 13),
  (1, 14, 6, 17),
  (1, 14, 6, 19),
  (1, 14, 7, 8),
  (1, 14, 7, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 15),
  (1, 14, 7, 16),
  (1, 14, 7, 19),
  (1, 14, 7, 20),
  (1, 14, 8, 9)
]

def keysAtPart26 : Array (Key) := #[
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 13),
  (1, 14, 8, 17),
  (1, 14, 8, 19),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 13),
  (1, 14, 9, 15),
  (1, 14, 9, 16),
  (1, 14, 9, 17),
  (1, 14, 9, 18),
  (1, 14, 9, 20),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 10, 15),
  (1, 14, 10, 17),
  (1, 14, 10, 19),
  (1, 14, 11, 12),
  (1, 14, 11, 13)
]

def keysAtPart27 : Array (Key) := #[
  (1, 14, 11, 15),
  (1, 14, 11, 17),
  (1, 14, 11, 19),
  (1, 14, 11, 20),
  (1, 14, 12, 13),
  (1, 14, 12, 15),
  (1, 14, 12, 17),
  (1, 14, 12, 18),
  (1, 14, 12, 19),
  (1, 14, 12, 21),
  (1, 14, 13, 15),
  (1, 14, 13, 16),
  (1, 14, 13, 19),
  (1, 14, 13, 20),
  (1, 14, 15, 17),
  (1, 14, 15, 19),
  (1, 14, 15, 20),
  (1, 14, 15, 21),
  (1, 14, 16, 17),
  (1, 14, 16, 19)
]

def keysAtPart28 : Array (Key) := #[
  (1, 14, 17, 19),
  (1, 14, 17, 20),
  (1, 14, 18, 19),
  (1, 14, 18, 20),
  (1, 14, 19, 20),
  (1, 14, 20, 21),
  (2, 2738773, 0, 0),
  (2, 2780842, 0, 0),
  (2, 2779819, 0, 0),
  (2, 503292, 0, 0),
  (2, 116788, 0, 0),
  (2, 2529973, 0, 0),
  (2, 380244, 0, 0),
  (2, 2379010, 0, 0),
  (2, 2452818, 0, 0),
  (2, 2108458, 0, 0),
  (2, 2198868, 0, 0),
  (2, 2620095, 0, 0),
  (2, 3058349, 0, 0),
  (2, 637271, 0, 0)
]

def keysAtPart29 : Array (Key) := #[
  (2, 14343, 0, 0),
  (2, 2767525, 0, 0),
  (2, 3132373, 0, 0),
  (2, 3144191, 0, 0),
  (2, 260223, 0, 0),
  (2, 682410, 0, 0),
  (2, 3037867, 0, 0),
  (2, 27690, 0, 0),
  (2, 43018, 0, 0),
  (2, 2607829, 0, 0),
  (2, 3141106, 0, 0),
  (2, 2865909, 0, 0),
  (2, 2370858, 0, 0),
  (2, 2738517, 0, 0),
  (2, 2210357, 0, 0),
  (2, 2174282, 0, 0),
  (2, 2632331, 0, 0),
  (2, 347506, 0, 0),
  (2, 2763437, 0, 0),
  (2, 626012, 0, 0)
]

def keysAtPart30 : Array (Key) := #[
  (2, 2402997, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 300 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))))) else (if i < 460 then (if i < 380 then (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0))) else (if i < 420 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)))) else (if i < 540 then (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))) else (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else keysAtPart30[i-600]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(311, 355), (326, 359), (336, 363), (347, 367), (352, 375), (361, 379), (366, 381), (370, 387), (374, 391), (375, 395), (567, 0)],
  [(601, 393), (356, 377), (373, 389), (593, 0)],
  [(601, 393), (602, 395), (567, 390), (355, 377), (372, 389), (593, 0)],
  [(392, 447), (413, 451), (427, 455), (439, 459), (452, 465), (456, 467), (462, 475), (463, 479), (464, 481), (465, 483), (572, 0)],
  [(604, 469), (572, 482), (576, 476), (475, 0)],
  [(604, 469), (382, 445), (405, 449), (450, 463), (467, 471), (469, 473), (474, 477), (477, 483), (577, 0)],
  [(604, 469), (606, 481), (605, 478), (381, 445), (404, 449), (449, 463), (466, 471), (468, 473), (473, 477), (476, 483), (577, 0)],
  [(604, 469), (569, 652), (489, 617), (531, 635), (547, 641), (562, 655), (563, 657), (573, 0)],
  [(0, 97), (1, 99), (2, 101), (3, 103), (4, 105), (5, 107), (6, 109), (8, 117), (9, 121), (10, 123), (11, 125), (12, 127), (13, 129), (14, 131), (580, 0)],
  [(7, 91), (15, 97), (17, 101), (19, 105), (21, 109), (23, 117), (24, 121), (25, 125), (26, 129), (581, 0)],
  [(570, 244), (175, 225), (190, 229), (223, 243), (226, 249), (227, 251), (228, 253), (582, 0)],
  [(611, 262), (179, 225), (194, 229), (230, 245), (238, 249), (242, 251), (246, 253), (575, 0)],
  [(488, 617), (530, 635), (546, 641), (561, 657), (590, 0)],
  [(613, 651), (590, 640), (499, 627), (514, 631), (538, 639), (544, 643), (545, 647), (547, 653), (548, 655), (549, 659), (578, 0)],
  [(399, 447), (418, 451), (433, 455), (445, 459), (455, 465), (461, 467), (472, 475), (607, 0)],
  [(389, 447), (410, 451), (424, 455), (436, 459), (446, 465), (447, 467), (448, 475), (607, 0)],
  [(159, 221), (170, 223), (186, 227), (233, 247), (612, 0)],
  [(169, 223), (185, 227), (232, 247), (612, 0)],
  [(615, 483), (492, 625), (505, 629), (519, 633), (525, 637), (529, 649), (608, 0)],
  [(485, 617), (527, 635), (553, 657), (614, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(615, 483), (478, 625), (479, 627), (480, 629), (481, 631), (482, 633), (483, 637), (484, 639), (485, 643), (486, 647), (487, 649), (488, 651), (608, 0)],
  [(493, 641), (496, 655), (574, 0)],
  [(506, 641), (509, 655), (574, 0)],
  [(574, 640), (598, 658), (549, 0)],
  [(615, 483), (619, 635), (621, 617), (622, 625), (623, 629), (624, 654), (524, 633), (559, 649), (608, 0)],
  [(621, 617), (625, 646), (528, 635), (555, 655), (557, 659), (598, 0)],
  [(621, 617), (626, 638), (526, 635), (538, 641), (540, 647), (542, 655), (574, 0)],
  [(31, 133), (45, 137), (48, 151), (49, 157), (571, 0)],
  [(32, 145), (34, 149), (35, 153), (597, 0)],
  [(57, 137), (92, 151), (93, 155), (94, 157), (99, 175), (571, 0)],
  [(71, 145), (100, 153), (597, 0)],
  [(43, 133), (67, 137), (89, 147), (108, 151), (119, 155), (127, 157), (140, 163), (147, 167), (149, 169), (151, 175), (571, 0)],
  [(632, 171), (49, 135), (72, 145), (110, 153), (121, 159), (124, 165), (614, 0)],
  [(632, 171), (628, 135), (630, 149), (633, 157), (571, 136), (55, 145), (59, 153), (61, 159), (64, 165), (614, 0)],
  [(632, 171), (38, 133), (62, 137), (73, 145), (84, 147), (103, 151), (115, 155), (122, 157), (129, 159), (133, 163), (134, 165), (135, 167), (136, 175), (591, 0)],
  [(635, 161), (634, 656), (502, 627), (518, 631), (543, 639), (556, 647), (563, 653), (564, 655), (565, 659), (578, 0)],
  [(397, 447), (416, 451), (431, 455), (444, 459), (454, 465), (459, 467), (470, 475), (607, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (621, 480), (398, 447), (417, 451), (432, 455), (460, 467), (471, 475), (568, 0)],
  [(601, 393), (604, 469), (615, 483), (616, 463), (637, 479), (638, 458), (379, 445), (388, 447), (402, 449), (409, 451), (420, 453), (423, 455), (434, 457), (438, 467), (440, 471), (441, 473), (442, 475), (443, 477), (583, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (390, 447), (411, 451), (425, 455), (437, 459), (451, 467), (453, 475), (568, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(635, 161), (640, 465), (69, 145), (80, 153), (86, 165), (639, 617), (597, 0)],
  [(635, 161), (640, 465), (641, 147), (639, 617), (634, 162), (74, 145), (111, 153), (137, 165), (597, 0)],
  [(632, 171), (42, 133), (66, 137), (76, 145), (88, 147), (107, 151), (126, 157), (132, 159), (139, 163), (144, 165), (591, 0)],
  [(40, 133), (105, 151), (144, 169), (642, 0)],
  [(635, 161), (640, 465), (643, 169), (644, 165), (639, 617), (629, 133), (631, 151), (642, 0)],
  [(635, 161), (640, 465), (645, 174), (639, 617), (77, 145), (113, 153), (145, 165), (150, 169), (597, 0)],
  [(635, 161), (640, 465), (646, 166), (639, 617), (75, 145), (112, 153), (143, 165), (146, 169), (597, 0)],
  [(632, 171), (635, 161), (36, 133), (60, 137), (81, 147), (101, 151), (114, 157), (116, 163), (117, 167), (118, 169), (120, 173), (595, 0)],
  [(632, 171), (648, 155), (31, 133), (45, 137), (46, 145), (47, 147), (48, 151), (49, 157), (50, 159), (51, 163), (52, 165), (53, 167), (54, 175), (591, 0)],
  [(632, 171), (648, 155), (34, 133), (57, 137), (70, 145), (78, 147), (92, 151), (94, 157), (95, 159), (96, 163), (97, 165), (98, 167), (99, 175), (591, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (640, 465), (627, 480), (398, 447), (417, 451), (432, 455), (460, 467), (471, 475), (568, 0)],
  [(601, 393), (604, 469), (615, 483), (616, 463), (637, 479), (640, 465), (379, 445), (388, 447), (402, 449), (409, 451), (420, 453), (423, 455), (434, 457), (438, 467), (440, 471), (441, 473), (442, 475), (443, 477), (583, 0)],
  [(652, 459), (498, 627), (511, 631), (525, 637), (527, 643), (530, 651), (532, 657), (651, 0)],
  [(640, 465), (652, 459), (653, 635), (639, 617), (651, 636), (533, 641), (535, 647), (537, 655), (574, 0)],
  [(648, 155), (649, 135), (650, 149), (653, 635), (654, 626), (499, 641), (500, 647), (501, 655), (503, 659), (647, 0)],
  [(610, 111), (632, 171), (635, 161), (650, 149), (588, 114), (16, 97), (18, 101), (20, 105), (22, 109), (27, 117), (28, 121), (29, 125), (30, 129), (581, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (640, 465), (652, 459), (609, 444), (376, 447), (377, 451), (378, 455), (380, 475), (568, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (640, 465), (652, 459), (391, 447), (412, 451), (426, 455), (457, 475), (458, 477), (586, 0)],
  [(648, 155), (167, 223), (183, 227), (226, 249), (594, 0)],
  [(601, 393), (616, 463), (637, 479), (640, 465), (658, 467), (593, 376), (579, 380), (353, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(660, 388), (351, 375), (365, 381), (603, 0)],
  [(601, 393), (616, 463), (637, 479), (640, 465), (658, 467), (661, 354), (307, 381), (310, 389), (579, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (640, 465), (652, 459), (658, 467), (257, 283), (258, 285), (568, 454), (378, 445), (401, 449), (419, 453), (428, 471), (429, 473), (584, 0)],
  [(601, 393), (269, 287), (270, 291), (271, 293), (272, 299), (585, 0)],
  [(601, 393), (604, 469), (615, 483), (616, 463), (637, 479), (640, 465), (652, 459), (658, 467), (663, 271), (568, 454), (664, 283), (378, 445), (401, 449), (419, 453), (428, 471), (429, 473), (584, 284), (273, 287), (274, 291), (275, 293), (276, 299), (585, 0)],
  [(601, 393), (253, 267), (259, 271), (265, 275), (279, 287), (283, 291), (287, 293), (289, 299), (293, 303), (585, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (640, 465), (652, 459), (658, 467), (263, 283), (264, 285), (568, 454), (378, 445), (401, 449), (419, 453), (428, 471), (429, 473), (584, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (640, 465), (652, 459), (658, 467), (667, 275), (568, 454), (665, 266), (378, 445), (401, 449), (419, 453), (428, 471), (429, 473), (251, 283), (252, 285), (584, 0)],
  [(256, 267), (262, 271), (268, 275), (278, 285), (282, 289), (286, 291), (292, 299), (294, 301), (296, 305), (566, 0)],
  [(309, 355), (324, 359), (334, 363), (345, 367), (350, 375), (359, 379), (364, 381), (368, 387), (603, 0)],
  [(297, 355), (298, 359), (299, 363), (300, 367), (301, 375), (302, 379), (303, 381), (304, 387), (603, 0)],
  [(305, 355), (313, 359), (314, 363), (315, 367), (316, 375), (317, 379), (318, 381), (319, 387), (603, 0)],
  [(308, 355), (323, 359), (333, 363), (344, 367), (349, 375), (358, 379), (363, 381), (367, 387), (603, 0)],
  [(312, 355), (327, 359), (337, 363), (348, 367), (362, 379), (371, 387), (602, 0)],
  [(674, 395), (378, 445), (401, 449), (419, 453), (422, 457), (428, 471), (429, 473), (662, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (652, 459), (658, 467), (387, 447), (408, 451), (422, 455), (435, 475), (568, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (652, 459), (658, 467), (385, 447), (406, 451), (419, 455), (421, 475), (568, 0)],
  [(674, 395), (676, 457), (677, 453), (376, 445), (383, 449), (393, 471), (394, 473), (662, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (652, 459), (658, 467), (674, 395), (676, 457), (677, 453), (675, 455), (678, 447), (568, 450), (377, 445), (400, 449), (414, 471), (415, 473), (662, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (652, 459), (658, 467), (383, 447), (400, 451), (401, 455), (403, 475), (568, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(601, 393), (604, 469), (615, 483), (616, 463), (637, 479), (640, 465), (652, 459), (658, 467), (674, 395), (676, 457), (677, 453), (680, 449), (679, 378), (568, 454), (357, 381), (360, 389), (378, 445), (428, 471), (429, 473), (579, 0)],
  [(254, 267), (260, 271), (266, 275), (277, 285), (281, 289), (284, 291), (290, 299), (293, 301), (295, 305), (566, 0)],
  [(648, 155), (40, 133), (64, 137), (86, 147), (105, 151), (124, 157), (137, 163), (143, 167), (144, 169), (145, 175), (571, 0)],
  [(632, 171), (635, 161), (648, 155), (595, 172), (571, 174), (152, 0)],
  [(632, 171), (648, 155), (683, 165), (684, 168), (76, 145), (132, 159), (150, 175), (591, 0)],
  [(632, 171), (635, 161), (640, 465), (648, 155), (649, 135), (650, 149), (653, 635), (683, 165), (685, 156), (639, 617), (72, 145), (110, 153), (121, 159), (126, 169), (128, 175), (613, 651), (620, 643), (636, 0)],
  [(632, 171), (635, 161), (640, 465), (648, 155), (649, 135), (650, 149), (653, 635), (683, 165), (686, 150), (639, 617), (71, 145), (100, 153), (102, 159), (107, 169), (109, 175), (613, 651), (614, 656), (620, 643), (502, 627), (518, 631), (543, 639), (556, 647), (563, 653), (564, 655), (565, 659), (578, 0)],
  [(653, 635), (490, 617), (502, 627), (518, 631), (543, 639), (553, 643), (556, 647), (561, 651), (563, 653), (564, 655), (565, 659), (578, 0)],
  [(635, 161), (648, 155), (683, 165), (687, 166), (612, 246), (106, 151), (125, 157), (131, 159), (148, 175), (231, 249), (594, 0)],
  [(172, 225), (180, 229), (587, 0)],
  [(635, 161), (648, 155), (683, 165), (617, 253), (618, 251), (690, 227), (689, 222), (163, 225), (164, 229), (587, 0)],
  [(648, 155), (683, 165), (687, 166), (691, 238), (106, 151), (125, 157), (131, 159), (148, 175), (166, 223), (182, 227), (213, 249), (594, 0)],
  [(692, 240), (174, 225), (189, 229), (211, 239), (219, 249), (220, 251), (221, 253), (575, 0)],
  [(648, 155), (165, 223), (181, 227), (197, 241), (199, 249), (200, 253), (687, 166), (106, 151), (131, 159), (146, 169), (148, 175), (600, 0)],
  [(161, 221), (177, 225), (192, 229), (201, 235), (215, 239), (224, 243), (236, 249), (240, 251), (244, 253), (247, 257), (249, 263), (589, 0)],
  [(683, 165), (695, 259), (687, 166), (693, 244), (106, 151), (125, 157), (131, 159), (148, 175), (218, 241), (659, 0)],
  [(173, 225), (188, 229), (204, 243), (206, 249), (207, 251), (589, 0)],
  [(695, 259), (697, 237), (696, 260), (178, 225), (193, 229), (225, 243), (237, 249), (241, 251), (582, 0)],
  [(695, 259), (698, 262), (171, 223), (187, 227), (210, 237), (222, 241), (230, 245), (250, 261), (689, 0)],
  [(648, 155), (683, 165), (695, 259), (171, 223), (187, 227), (222, 241), (238, 249), (594, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(635, 161), (648, 155), (683, 165), (695, 259), (699, 146), (618, 251), (79, 151), (82, 157), (83, 159), (91, 175), (659, 245), (700, 263), (690, 227), (594, 222), (163, 225), (164, 229), (575, 0)],
  [(695, 259), (701, 240), (174, 225), (189, 229), (218, 245), (220, 251), (575, 0)],
  [(635, 161), (648, 155), (683, 165), (695, 259), (702, 248), (168, 223), (184, 227), (219, 241), (231, 247), (612, 0)],
  [(695, 259), (703, 260), (178, 225), (193, 229), (225, 243), (237, 249), (241, 251), (250, 263), (582, 0)],
  [(695, 259), (155, 221), (173, 225), (188, 229), (195, 235), (203, 239), (205, 245), (206, 249), (207, 251), (208, 253), (209, 261), (592, 0)],
  [(658, 467), (683, 165), (705, 237), (657, 91), (704, 162), (74, 145), (85, 147), (104, 151), (111, 153), (123, 157), (130, 159), (138, 167), (139, 169), (141, 173), (142, 175), (656, 0)],
  [(632, 171), (635, 161), (640, 465), (648, 155), (649, 135), (650, 149), (653, 635), (683, 165), (688, 657), (706, 136), (639, 617), (55, 145), (56, 147), (59, 153), (61, 159), (63, 163), (65, 167), (66, 169), (68, 175), (614, 0)],
  [(632, 171), (635, 161), (640, 465), (648, 155), (649, 135), (650, 149), (653, 635), (683, 165), (688, 657), (32, 145), (33, 147), (35, 153), (37, 159), (39, 163), (41, 167), (42, 169), (44, 175), (639, 617), (614, 0)],
  [(648, 155), (683, 165), (695, 259), (705, 237), (708, 133), (692, 146), (79, 151), (82, 157), (83, 159), (594, 0)],
  [(632, 171), (635, 161), (640, 465), (648, 155), (649, 135), (650, 149), (653, 635), (683, 165), (688, 657), (709, 136), (639, 617), (55, 145), (56, 147), (59, 153), (61, 159), (65, 167), (66, 169), (614, 0)],
  [(695, 259), (705, 237), (708, 133), (156, 221), (166, 223), (182, 227), (196, 235), (211, 241), (212, 245), (213, 249), (214, 257), (216, 261), (217, 263), (710, 174), (68, 137), (91, 147), (692, 0)],
  [(635, 161), (648, 155), (683, 165), (695, 259), (705, 237), (708, 133), (711, 239), (707, 252), (170, 223), (186, 227), (221, 241), (228, 245), (233, 247), (234, 249), (245, 261), (246, 263), (612, 136), (710, 174), (68, 0)],
  [(708, 133), (68, 137), (91, 147), (109, 151), (128, 157), (142, 163), (148, 167), (685, 0)],
  [(648, 155), (683, 165), (695, 259), (705, 237), (708, 133), (713, 175), (65, 137), (106, 151), (125, 157), (131, 159), (712, 220), (153, 223), (154, 227), (157, 241), (158, 249), (162, 261), (594, 0)],
  [(695, 259), (711, 239), (714, 256), (160, 221), (176, 225), (191, 229), (229, 245), (235, 249), (239, 251), (243, 253), (248, 261), (592, 0)],
  [(695, 259), (705, 237), (708, 133), (687, 166), (715, 234), (198, 245), (202, 261), (694, 0)],
  [(604, 469), (615, 483), (616, 463), (637, 479), (652, 459), (658, 467), (398, 447), (417, 451), (432, 455), (471, 475), (568, 0)],
  [(320, 359), (328, 363), (329, 367), (330, 387), (681, 0)],
  [(322, 359), (332, 363), (343, 367), (354, 387), (681, 0)],
  [(674, 395), (676, 457), (677, 453), (680, 449), (310, 355), (325, 359), (335, 363), (346, 367), (360, 379), (369, 387), (661, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(604, 469), (615, 483), (640, 465), (652, 459), (658, 467), (717, 481), (491, 625), (504, 629), (510, 633), (512, 637), (513, 639), (515, 647), (516, 649), (517, 655), (599, 0)],
  [(637, 479), (640, 465), (652, 459), (688, 657), (717, 481), (497, 627), (510, 631), (520, 637), (521, 639), (522, 643), (523, 651), (626, 0)],
  [(604, 469), (615, 483), (640, 465), (652, 459), (658, 467), (717, 481), (722, 633), (494, 625), (507, 629), (534, 637), (539, 639), (550, 647), (551, 649), (552, 655), (599, 0)],
  [(604, 469), (615, 483), (640, 465), (652, 459), (658, 467), (688, 657), (717, 481), (722, 633), (384, 451), (386, 455), (395, 475), (396, 477), (723, 643), (655, 650), (495, 625), (508, 629), (536, 637), (541, 639), (554, 647), (558, 649), (560, 655), (599, 0)],
  [(601, 393), (674, 395), (682, 303), (255, 267), (261, 271), (267, 275), (280, 287), (285, 291), (288, 293), (291, 299), (585, 0)],
  [(658, 467), (683, 165), (708, 133), (713, 175), (63, 137), (74, 145), (85, 147), (104, 151), (111, 153), (123, 157), (130, 159), (138, 167), (139, 169), (141, 173), (657, 91), (656, 0)],
  [(306, 355), (321, 359), (331, 363), (338, 367), (339, 375), (340, 379), (341, 381), (342, 387), (603, 0)],
  [(384, 451), (386, 455), (395, 475), (396, 477), (724, 630), (721, 0)],
  [(615, 483), (616, 463), (635, 161), (637, 479), (650, 149), (652, 459), (658, 467), (683, 165), (708, 133), (726, 163), (728, 447), (687, 146), (69, 145), (80, 153), (82, 157), (88, 169), (90, 173), (596, 0)],
  [(635, 161), (640, 465), (648, 155), (653, 635), (688, 657), (708, 133), (713, 175), (726, 163), (729, 136), (639, 617), (56, 147), (58, 151), (66, 169), (634, 0)],
  [(726, 163), (65, 137), (87, 147), (716, 0)],
  [(669, 307), (674, 395), (676, 457), (677, 453), (680, 449), (682, 303), (727, 365), (728, 447), (731, 167), (730, 454), (378, 445), (407, 451), (428, 471), (429, 473), (430, 475), (670, 385), (671, 353), (672, 357), (673, 383), (720, 389), (718, 361), (719, 377), (666, 301), (725, 305), (668, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 661 then (if i < 621 then hintsAtPart0[i-601]?.getD [] else (if i < 641 then hintsAtPart1[i-621]?.getD [] else hintsAtPart2[i-641]?.getD [])) else (if i < 701 then (if i < 681 then hintsAtPart3[i-661]?.getD [] else hintsAtPart4[i-681]?.getD []) else (if i < 721 then hintsAtPart5[i-701]?.getD [] else hintsAtPart6[i-721]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (601+i)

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
theorem allSeedsChunk560 : (List.range' 560 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk576 : (List.range' 576 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk592 : (List.range' 592 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 601) : testSeed i = true := by
  have partition : List.range 601 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 9) := by decide +kernel
  have all : (List.range 601).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592]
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
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 132) : testRup i = true := by
  have partition : List.range 132 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) := by decide +kernel
  have all : (List.range 132).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 601 732 allSeeds
  · intro j lo hi
    have check := allRup (j-601) (by omega)
    have e : 601+(j-601) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30682_aux

theorem PEqualNP.Outside.L_lib_30682 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [4, 5], [5, 16], [6, 17], [7, 8], [18, 19], [9, 10], [20, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [5, 6], [6, 7], [8, 9, 19], [8, 9], [0, 10, 21], [0, 10]]
    ∀ M : List (List ℕ), M.length = 22 →
      (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 20 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30682_aux.verified M hM
