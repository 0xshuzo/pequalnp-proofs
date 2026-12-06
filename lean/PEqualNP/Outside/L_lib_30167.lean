import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30167_aux
def base : List (List ℕ) := [[1, 8], [2, 3], [3, 11], [4, 13], [5, 14], [6, 15], [0, 10], [1, 2], [1, 9], [2, 7], [0, 1], [3, 12], [3, 4], [4, 5], [5, 6], [0, 6]]
def n : ℕ := 16
def s : ℕ := 7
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
  [5, 7],
  [5, 11],
  [5, 21],
  [5, 27],
  [5, 31],
  [7, 9],
  [7, 11],
  [7, 13],
  [7, 15],
  [7, 19],
  [7, 23],
  [7, 25],
  [7, 27],
  [7, 29],
  [7, 31],
  [9, 11],
  [9, 21],
  [9, 27],
  [9, 31],
  [11, 13]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [11, 15],
  [11, 19],
  [11, 23],
  [11, 25],
  [11, 29],
  [13, 15],
  [13, 19],
  [13, 21],
  [13, 27],
  [13, 31],
  [15, 21],
  [15, 27],
  [15, 31],
  [19, 21],
  [19, 27],
  [19, 31],
  [21, 23],
  [21, 25],
  [21, 29],
  [23, 27]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [23, 31],
  [25, 27],
  [25, 31],
  [27, 29],
  [29, 31],
  [33, 41],
  [33, 43],
  [33, 45],
  [33, 47],
  [33, 49],
  [33, 51],
  [33, 55],
  [33, 57],
  [33, 59],
  [33, 61],
  [33, 63],
  [41, 43],
  [41, 47],
  [41, 49],
  [41, 51]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [41, 63],
  [43, 47],
  [43, 49],
  [43, 51],
  [43, 55],
  [43, 57],
  [43, 59],
  [43, 63],
  [45, 47],
  [45, 49],
  [45, 51],
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 55],
  [47, 57],
  [47, 59],
  [47, 61],
  [47, 63],
  [49, 51]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [49, 53],
  [49, 55],
  [49, 57],
  [49, 59],
  [49, 61],
  [49, 63],
  [51, 53],
  [51, 55],
  [51, 57],
  [51, 59],
  [51, 61],
  [51, 63],
  [55, 59],
  [55, 63],
  [57, 59],
  [57, 63],
  [59, 63],
  [61, 63],
  [97, 99],
  [97, 109]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [97, 117],
  [97, 125],
  [99, 101],
  [99, 107],
  [99, 113],
  [99, 115],
  [99, 119],
  [99, 121],
  [99, 127],
  [101, 109],
  [101, 113],
  [101, 117],
  [101, 125],
  [107, 109],
  [107, 117],
  [107, 121],
  [107, 125],
  [109, 111],
  [109, 113],
  [109, 115]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [109, 119],
  [109, 121],
  [109, 127],
  [111, 113],
  [111, 117],
  [111, 125],
  [113, 115],
  [113, 117],
  [113, 125],
  [115, 117],
  [115, 125],
  [117, 119],
  [117, 121],
  [117, 127],
  [119, 125],
  [121, 125],
  [121, 127],
  [125, 127],
  [129, 131],
  [129, 135]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [129, 141],
  [129, 149],
  [129, 155],
  [131, 133],
  [131, 143],
  [131, 145],
  [131, 147],
  [131, 151],
  [131, 153],
  [131, 159],
  [133, 135],
  [133, 141],
  [133, 149],
  [133, 155],
  [135, 143],
  [135, 145],
  [135, 147],
  [135, 151],
  [135, 153],
  [135, 159]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [141, 143],
  [141, 145],
  [141, 147],
  [141, 151],
  [141, 153],
  [141, 155],
  [141, 159],
  [143, 149],
  [143, 155],
  [145, 149],
  [145, 155],
  [147, 149],
  [147, 155],
  [149, 151],
  [149, 153],
  [149, 159],
  [151, 155],
  [153, 155],
  [155, 159],
  [161, 163]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [161, 181],
  [163, 165],
  [163, 169],
  [163, 175],
  [163, 177],
  [163, 179],
  [163, 183],
  [163, 185],
  [163, 189],
  [165, 181],
  [169, 181],
  [175, 181],
  [177, 181],
  [179, 181],
  [181, 183],
  [181, 185],
  [181, 189],
  [195, 197],
  [195, 199],
  [195, 201]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [195, 203],
  [195, 209],
  [195, 211],
  [195, 215],
  [195, 217],
  [195, 219],
  [195, 221],
  [195, 223],
  [197, 199],
  [197, 203],
  [197, 219],
  [197, 223],
  [199, 201],
  [199, 209],
  [199, 211],
  [199, 215],
  [199, 217],
  [199, 221],
  [201, 203],
  [201, 219]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [201, 223],
  [203, 209],
  [203, 211],
  [203, 215],
  [203, 217],
  [203, 221],
  [209, 219],
  [209, 223],
  [211, 219],
  [211, 223],
  [215, 219],
  [215, 223],
  [217, 219],
  [217, 223],
  [219, 221],
  [221, 223],
  [265, 271],
  [269, 271],
  [271, 277],
  [271, 279]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [271, 281],
  [271, 285],
  [289, 291],
  [289, 311],
  [289, 313],
  [291, 295],
  [291, 299],
  [291, 305],
  [291, 315],
  [291, 319],
  [295, 311],
  [295, 313],
  [299, 311],
  [299, 313],
  [305, 311],
  [305, 313],
  [311, 315],
  [311, 319],
  [313, 315],
  [313, 319]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [385, 387],
  [387, 395],
  [387, 397],
  [387, 401],
  [387, 403],
  [387, 405],
  [387, 411],
  [387, 413],
  [387, 415],
  [395, 405],
  [397, 399],
  [397, 411],
  [397, 413],
  [399, 405],
  [405, 411],
  [405, 413],
  [405, 415],
  [411, 413],
  [417, 419],
  [417, 429]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [417, 437],
  [417, 445],
  [419, 421],
  [419, 431],
  [419, 433],
  [419, 435],
  [419, 439],
  [419, 441],
  [419, 447],
  [421, 429],
  [421, 437],
  [421, 445],
  [429, 431],
  [429, 433],
  [429, 435],
  [429, 439],
  [429, 441],
  [429, 447],
  [431, 437],
  [431, 445]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [433, 437],
  [433, 445],
  [435, 437],
  [435, 445],
  [437, 439],
  [437, 441],
  [437, 447],
  [439, 445],
  [441, 445],
  [445, 447],
  [449, 451],
  [449, 455],
  [449, 475],
  [451, 453],
  [451, 465],
  [451, 467],
  [451, 469],
  [451, 471],
  [451, 473],
  [451, 479]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [453, 455],
  [453, 475],
  [455, 465],
  [455, 467],
  [455, 469],
  [455, 471],
  [455, 473],
  [455, 479],
  [463, 469],
  [465, 475],
  [467, 475],
  [469, 475],
  [469, 479],
  [471, 475],
  [473, 475],
  [475, 479],
  [483, 485],
  [483, 489],
  [483, 495],
  [483, 497]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [483, 499],
  [483, 503],
  [483, 505],
  [483, 509],
  [485, 497],
  [485, 501],
  [489, 497],
  [489, 501],
  [495, 497],
  [495, 501],
  [497, 499],
  [497, 501],
  [497, 503],
  [497, 505],
  [497, 509],
  [499, 501],
  [501, 503],
  [501, 505],
  [501, 509],
  [130, 134, 140, 148, 154, 158]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [450, 454, 468, 474],
  [484, 488, 494, 496, 498, 502, 504, 508],
  [386, 396, 404, 412],
  [194, 198, 202, 218, 222],
  [32, 42, 46, 48, 50, 58, 62],
  [32, 46, 48, 50, 54, 98, 106, 108, 116, 120, 124, 126],
  [96, 100, 106, 110, 112, 114, 118, 120, 126],
  [96, 100, 106, 108, 112, 114, 116, 118, 120, 124, 126],
  [8, 12, 20, 28, 32, 42, 46, 50, 54, 56, 58, 62],
  [14, 18, 32, 40, 42, 44, 52, 54, 56, 58, 60, 62],
  [46, 50, 54, 96, 98, 106, 108, 112, 116, 120, 124, 126],
  [32, 40, 42, 44, 48, 50, 52, 54, 56, 58, 60, 62],
  [32, 40, 42, 44, 48, 52, 54, 56, 58, 60, 62, 270],
  [416, 420, 430, 432, 434, 438, 440, 446],
  [6, 10, 20, 26, 30, 484, 488, 494, 498, 502, 504, 508],
  [32, 46, 48, 50, 54, 56, 98, 106, 108, 116, 124, 126],
  [32, 40, 42, 46, 48, 50, 54, 56, 58, 60, 162, 180],
  [160, 164, 168, 174, 176, 178, 182, 184, 188],
  [32, 46, 48, 50, 54, 56, 58, 62, 418, 428, 436, 444],
  [32, 42, 46, 48, 50, 54, 62, 98, 108, 116, 120, 124]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [32, 42, 46, 48, 58, 62, 264, 268, 276, 278, 280, 284, 288, 294, 298, 304, 314, 318],
  [290, 310, 312, 384, 394, 396, 400, 402, 404, 410, 412, 414],
  [196, 208, 210, 214, 216, 386, 394, 396, 398, 410, 412, 414],
  [130, 134, 140, 148, 154],
  [6, 12, 20, 96, 100, 106, 110, 114, 118, 120, 124, 126],
  [128, 132, 140, 144, 146, 148, 150, 152, 154, 158, 386, 398],
  [4, 6, 8, 12, 14, 18, 22, 24, 28, 202, 218, 222],
  [40, 42, 44, 46, 48, 50, 54, 56, 58, 60, 62, 194],
  [46, 48, 50, 54, 56, 96, 98, 106, 108, 116, 124, 126],
  [40, 42, 46, 50, 54, 56, 58, 60, 62, 482, 496, 500],
  [4, 8, 12, 14, 18, 22, 24, 28, 198, 202, 218, 222],
  [128, 132, 140, 142, 144, 146, 150, 152, 158, 386, 404, 410],
  [386, 398, 410, 412, 448, 452, 464, 466, 468, 470, 472, 478],
  [128, 132, 142, 144, 146, 150, 152, 154, 158, 386, 396, 404],
  [196, 200, 208, 210, 214, 216, 220, 450, 454, 462, 474, 478],
  [59, 98, 62, 108, 116, 120, 124],
  [124, 116, 108, 98, 59],
  [125],
  [117],
  [109]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [112, 114, 50, 120, 106, 46, 96, 126, 118, 54],
  [48, 62, 54, 98, 46, 106, 96, 126, 42, 50],
  [19, 10, 26, 30, 484, 488, 494, 498, 502, 504, 508],
  [20, 12, 42, 46, 50, 54, 62, 96, 106, 114, 118, 120, 126],
  [21, 32, 40, 42, 44, 52, 54, 56, 58, 60, 62],
  [62, 114, 54, 46, 50, 96, 106, 42, 118, 120, 126],
  [114, 42, 50, 46, 120, 106, 126, 96, 54, 118],
  [115, 46, 50, 120, 106, 54, 96, 126],
  [46, 96, 50, 120, 106, 126, 54, 118],
  [47],
  [120, 96, 50, 32, 48, 106, 126, 54],
  [96, 126, 48, 106, 54, 42, 50, 32],
  [437],
  [59],
  [181],
  [163],
  [419, 50, 54],
  [429, 50, 54],
  [445],
  [15, 498, 494, 484, 488, 502, 504, 508, 32, 40, 42, 44, 52, 54, 56, 60, 62]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [497, 32, 62, 44, 52, 54, 56, 40, 60, 42],
  [411, 142, 144, 146, 150, 152, 154, 158, 128, 132],
  [133],
  [51, 42, 318, 32, 62, 314, 294, 298, 304, 288, 54, 56],
  [483],
  [501],
  [41],
  [49, 496],
  [496, 50, 42, 62],
  [6, 30, 14, 202, 222, 218, 504, 498, 494, 10, 484, 488, 502, 26, 508],
  [30, 10, 198, 14, 218, 222, 504, 498, 494, 202, 484, 488, 502, 26, 508],
  [31, 202, 198, 222, 218],
  [5, 508, 504, 498, 494, 484, 488, 502],
  [10, 26, 498, 494, 484, 488, 502, 504, 508, 198, 218, 222, 202],
  [11, 218, 222, 202],
  [50, 42, 62, 48],
  [313, 51, 42, 62],
  [386, 128, 140, 144, 146, 150, 152, 154, 158, 148, 142],
  [305, 384, 394, 414, 404, 400, 402, 396, 410, 412],
  [291, 56, 42, 51, 54]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [154, 130, 140, 158, 148, 386],
  [155, 404, 410, 386],
  [404, 148, 140, 158, 410, 386],
  [211],
  [217],
  [197],
  [140, 158, 404, 410, 386],
  [158, 404, 386, 396, 410],
  [404, 396, 386, 410],
  [396, 398, 208, 214, 386, 410],
  [159],
  [454, 450, 474, 214, 220, 200, 208, 478],
  [455, 410, 386, 398, 412],
  [475, 410, 386, 398, 412],
  [468, 478, 410, 398, 412, 386],
  [221],
  [201],
  [215],
  [51, 318, 414, 404, 412, 396, 394, 400, 402, 410, 384],
  [62, 56, 42, 50]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [51, 404, 412, 396, 394, 400, 402, 410, 384, 414],
  [56, 42, 50],
  [42, 50],
  [50],
  [209],
  [450, 454, 474],
  [397],
  [387],
  [410],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])))) else (if i < 360 then (if i < 300 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))) else (if i < 420 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 5),
  (1, 0, 2, 10),
  (1, 0, 2, 13),
  (1, 0, 2, 15),
  (1, 0, 3, 4),
  (1, 0, 3, 5),
  (1, 0, 3, 6),
  (1, 0, 3, 7),
  (1, 0, 3, 9),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 3, 13),
  (1, 0, 3, 14),
  (1, 0, 3, 15),
  (1, 0, 4, 5),
  (1, 0, 4, 10),
  (1, 0, 4, 13),
  (1, 0, 4, 15),
  (1, 0, 5, 6)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 5, 7),
  (1, 0, 5, 9),
  (1, 0, 5, 11),
  (1, 0, 5, 12),
  (1, 0, 5, 14),
  (1, 0, 6, 7),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 13),
  (1, 0, 6, 15),
  (1, 0, 7, 10),
  (1, 0, 7, 13),
  (1, 0, 7, 15),
  (1, 0, 9, 10),
  (1, 0, 9, 13),
  (1, 0, 9, 15),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 14),
  (1, 0, 11, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 0, 11, 15),
  (1, 0, 12, 13),
  (1, 0, 12, 15),
  (1, 0, 13, 14),
  (1, 0, 14, 15),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 4, 15),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 5, 15),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 7, 15),
  (1, 1, 8, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 8, 15),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 11, 13),
  (1, 1, 11, 15),
  (1, 1, 12, 13),
  (1, 1, 12, 15),
  (1, 1, 13, 15),
  (1, 1, 14, 15),
  (1, 3, 0, 1),
  (1, 3, 0, 6)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 0, 10),
  (1, 3, 0, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 1, 15),
  (1, 3, 2, 6),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 14),
  (1, 3, 5, 6),
  (1, 3, 5, 10),
  (1, 3, 5, 12),
  (1, 3, 5, 14),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 15),
  (1, 3, 7, 8),
  (1, 3, 7, 10),
  (1, 3, 7, 14),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 14),
  (1, 3, 9, 10),
  (1, 3, 9, 14),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 15),
  (1, 3, 11, 14),
  (1, 3, 12, 14),
  (1, 3, 12, 15),
  (1, 3, 14, 15),
  (1, 4, 0, 1),
  (1, 4, 0, 3)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 0, 6),
  (1, 4, 0, 10),
  (1, 4, 0, 13),
  (1, 4, 1, 2),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 15),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 10),
  (1, 4, 2, 13),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 15)
]

def keysAtPart8 : Array (Key) := #[
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 15),
  (1, 4, 7, 10),
  (1, 4, 7, 13),
  (1, 4, 8, 10),
  (1, 4, 8, 13),
  (1, 4, 9, 10),
  (1, 4, 9, 13),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 15),
  (1, 4, 11, 13),
  (1, 4, 12, 13),
  (1, 4, 13, 15),
  (1, 5, 0, 1)
]

def keysAtPart9 : Array (Key) := #[
  (1, 5, 0, 10),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 9),
  (1, 5, 1, 11),
  (1, 5, 1, 12),
  (1, 5, 1, 14),
  (1, 5, 2, 10),
  (1, 5, 4, 10),
  (1, 5, 7, 10),
  (1, 5, 8, 10),
  (1, 5, 9, 10),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 10, 14),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 1, 5),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 14),
  (1, 6, 1, 15),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 13),
  (1, 6, 2, 15),
  (1, 6, 3, 4),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 14),
  (1, 6, 4, 5),
  (1, 6, 4, 13)
]

def keysAtPart11 : Array (Key) := #[
  (1, 6, 4, 15),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 14),
  (1, 6, 8, 13),
  (1, 6, 8, 15),
  (1, 6, 9, 13),
  (1, 6, 9, 15),
  (1, 6, 11, 13),
  (1, 6, 11, 15),
  (1, 6, 12, 13),
  (1, 6, 12, 15),
  (1, 6, 13, 14),
  (1, 6, 14, 15),
  (1, 8, 4, 7),
  (1, 8, 6, 7),
  (1, 8, 7, 10),
  (1, 8, 7, 11)
]

def keysAtPart12 : Array (Key) := #[
  (1, 8, 7, 12),
  (1, 8, 7, 14),
  (1, 9, 0, 1),
  (1, 9, 0, 11),
  (1, 9, 0, 12),
  (1, 9, 1, 3),
  (1, 9, 1, 5),
  (1, 9, 1, 8),
  (1, 9, 1, 13),
  (1, 9, 1, 15),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 5, 11),
  (1, 9, 5, 12),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 15),
  (1, 9, 12, 13),
  (1, 9, 12, 15)
]

def keysAtPart13 : Array (Key) := #[
  (1, 12, 0, 1),
  (1, 12, 1, 5),
  (1, 12, 1, 6),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 1, 15),
  (1, 12, 5, 10),
  (1, 12, 6, 7),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 7, 10),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 13, 14),
  (1, 13, 0, 1),
  (1, 13, 0, 6)
]

def keysAtPart14 : Array (Key) := #[
  (1, 13, 0, 10),
  (1, 13, 0, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 1, 15),
  (1, 13, 2, 6),
  (1, 13, 2, 10),
  (1, 13, 2, 14),
  (1, 13, 6, 7),
  (1, 13, 6, 8),
  (1, 13, 6, 9),
  (1, 13, 6, 11),
  (1, 13, 6, 12),
  (1, 13, 6, 15),
  (1, 13, 7, 10),
  (1, 13, 7, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 13, 8, 10),
  (1, 13, 8, 14),
  (1, 13, 9, 10),
  (1, 13, 9, 14),
  (1, 13, 10, 11),
  (1, 13, 10, 12),
  (1, 13, 10, 15),
  (1, 13, 11, 14),
  (1, 13, 12, 14),
  (1, 13, 14, 15),
  (1, 14, 0, 1),
  (1, 14, 0, 3),
  (1, 14, 0, 13),
  (1, 14, 1, 2),
  (1, 14, 1, 8),
  (1, 14, 1, 9),
  (1, 14, 1, 10),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 1, 15)
]

def keysAtPart16 : Array (Key) := #[
  (1, 14, 2, 3),
  (1, 14, 2, 13),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 3, 15),
  (1, 14, 7, 10),
  (1, 14, 8, 13),
  (1, 14, 9, 13),
  (1, 14, 10, 13),
  (1, 14, 10, 15),
  (1, 14, 11, 13),
  (1, 14, 12, 13),
  (1, 14, 13, 15),
  (1, 15, 1, 2),
  (1, 15, 1, 4),
  (1, 15, 1, 7),
  (1, 15, 1, 8)
]

def keysAtPart17 : Array (Key) := #[
  (1, 15, 1, 9),
  (1, 15, 1, 11),
  (1, 15, 1, 12),
  (1, 15, 1, 14),
  (1, 15, 2, 8),
  (1, 15, 2, 10),
  (1, 15, 4, 8),
  (1, 15, 4, 10),
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 8, 9),
  (1, 15, 8, 10),
  (1, 15, 8, 11),
  (1, 15, 8, 12),
  (1, 15, 8, 14),
  (1, 15, 9, 10),
  (1, 15, 10, 11),
  (1, 15, 10, 12),
  (1, 15, 10, 14),
  (2, 7061, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 56213, 0, 0),
  (2, 23509, 0, 0),
  (2, 48037, 0, 0),
  (2, 23508, 0, 0),
  (2, 41901, 0, 0),
  (2, 2957, 0, 0),
  (2, 48053, 0, 0),
  (2, 138, 0, 0),
  (2, 47789, 0, 0),
  (2, 898, 0, 0),
  (2, 2700, 0, 0),
  (2, 130, 0, 0),
  (2, 642, 0, 0),
  (2, 39861, 0, 0),
  (2, 23253, 0, 0),
  (2, 7053, 0, 0),
  (2, 31677, 0, 0),
  (2, 56277, 0, 0),
  (2, 48013, 0, 0),
  (2, 35757, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 41389, 0, 0),
  (2, 6278, 0, 0),
  (2, 57594, 0, 0),
  (2, 39829, 0, 0),
  (2, 64181, 0, 0),
  (2, 154, 0, 0),
  (2, 23518, 0, 0),
  (2, 64508, 0, 0),
  (2, 7052, 0, 0),
  (2, 64188, 0, 0),
  (2, 23510, 0, 0),
  (2, 56293, 0, 0),
  (2, 24730, 0, 0),
  (2, 64421, 0, 0),
  (2, 41194, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(53, 33), (66, 43), (76, 47), (83, 49), (89, 51), (92, 55), (379, 0)],
  [(53, 33), (66, 43), (76, 47), (83, 49), (89, 51), (92, 55), (94, 57), (96, 63), (379, 120), (115, 107), (136, 127), (375, 0)],
  [(101, 97), (112, 101), (116, 107), (125, 111), (128, 113), (130, 115), (134, 119), (135, 121), (137, 127), (366, 0)],
  [(100, 97), (111, 101), (114, 107), (124, 111), (127, 113), (129, 115), (131, 119), (132, 121), (133, 127), (366, 0)],
  [(99, 97), (109, 101), (113, 107), (117, 111), (118, 113), (119, 115), (120, 119), (121, 121), (122, 127), (366, 0)],
  [(397, 125), (398, 117), (399, 109), (367, 100), (370, 98), (102, 0)],
  [(397, 125), (398, 117), (399, 109), (388, 56), (396, 59), (52, 33), (364, 0)],
  [(9, 7), (33, 21), (374, 0)],
  [(397, 125), (398, 117), (399, 109), (400, 112), (104, 99), (110, 101), (123, 111), (395, 59), (401, 48), (384, 6), (49, 33), (82, 57), (5, 9), (13, 29), (368, 0)],
  [(30, 15), (33, 19), (369, 0)],
  [(397, 125), (398, 117), (399, 109), (400, 112), (104, 99), (395, 59), (401, 48), (49, 33), (58, 41), (69, 45), (80, 53), (82, 57), (84, 61), (404, 21), (403, 12), (25, 15), (26, 19), (369, 0)],
  [(397, 125), (398, 117), (399, 109), (400, 112), (405, 62), (104, 99), (55, 33), (85, 49), (365, 0)],
  [(397, 125), (398, 117), (399, 109), (105, 99), (126, 113), (370, 0)],
  [(397, 125), (398, 117), (399, 109), (407, 115), (400, 112), (406, 42), (104, 99), (46, 33), (62, 49), (365, 0)],
  [(48, 33), (57, 41), (61, 43), (68, 45), (71, 49), (72, 51), (73, 53), (74, 55), (75, 57), (76, 59), (77, 61), (78, 63), (371, 0)],
  [(397, 125), (398, 117), (399, 109), (409, 47), (365, 98), (408, 118), (106, 0)],
  [(397, 125), (398, 117), (399, 109), (409, 47), (410, 120), (107, 99), (375, 56), (401, 62), (95, 0)],
  [(280, 417), (290, 421), (298, 431), (300, 433), (302, 435), (304, 439), (305, 441), (306, 447), (373, 0)],
  [(397, 125), (398, 117), (399, 109), (53, 33), (66, 43), (83, 49), (89, 51), (92, 55), (396, 98), (98, 97), (103, 107), (108, 127), (411, 0)],
  [(180, 161), (189, 165), (190, 169), (191, 175), (192, 177), (193, 179), (194, 183), (195, 185), (196, 189), (377, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(179, 161), (181, 165), (182, 169), (183, 175), (184, 177), (185, 179), (186, 183), (187, 185), (188, 189), (377, 0)],
  [(278, 417), (282, 421), (283, 431), (284, 433), (285, 435), (286, 439), (287, 441), (288, 447), (373, 0)],
  [(279, 417), (289, 421), (292, 431), (293, 433), (294, 435), (295, 439), (296, 441), (297, 447), (373, 0)],
  [(281, 417), (291, 421), (299, 431), (301, 433), (303, 435), (307, 439), (308, 441), (309, 447), (373, 0)],
  [(8, 7), (20, 11), (30, 21), (31, 27), (32, 31), (374, 0)],
  [(413, 59), (344, 485), (346, 489), (348, 495), (350, 499), (352, 503), (353, 505), (354, 509), (404, 21), (419, 15), (369, 18), (9, 7), (21, 11), (34, 27), (35, 31), (374, 0)],
  [(266, 387), (271, 397), (274, 405), (393, 0)],
  [(143, 131), (150, 135), (151, 141), (152, 149), (153, 155), (383, 0)],
  [(409, 47), (413, 59), (59, 41), (70, 45), (79, 49), (86, 53), (90, 61), (372, 270), (236, 265), (237, 269), (238, 277), (239, 279), (240, 281), (241, 285), (380, 0)],
  [(336, 485), (337, 489), (338, 495), (339, 497), (340, 499), (341, 503), (342, 505), (343, 509), (361, 0)],
  [(345, 485), (347, 489), (349, 495), (351, 497), (355, 499), (356, 503), (357, 505), (358, 509), (361, 0)],
  [(409, 47), (413, 59), (45, 33), (56, 43), (58, 49), (59, 51), (60, 63), (364, 0)],
  [(409, 47), (413, 59), (424, 483), (425, 501), (426, 41), (62, 43), (79, 51), (81, 55), (82, 57), (84, 61), (85, 63), (389, 0)],
  [(409, 47), (413, 59), (424, 483), (425, 501), (426, 41), (427, 49), (364, 32), (51, 55), (52, 57), (54, 61), (389, 0)],
  [(374, 20), (402, 19), (2, 5), (16, 9), (27, 13), (36, 23), (37, 25), (38, 29), (386, 0)],
  [(402, 19), (429, 6), (0, 5), (5, 9), (7, 13), (10, 23), (11, 25), (13, 29), (390, 0)],
  [(4, 5), (14, 7), (18, 9), (29, 13), (32, 15), (35, 19), (40, 23), (42, 25), (44, 29), (386, 0)],
  [(0, 7), (1, 11), (2, 21), (3, 27), (4, 31), (374, 0)],
  [(431, 31), (430, 14), (8, 7), (30, 21), (374, 0)],
  [(1, 5), (6, 7), (15, 9), (19, 13), (20, 15), (21, 19), (22, 23), (23, 25), (24, 29), (386, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(409, 47), (413, 59), (426, 41), (428, 496), (364, 32), (344, 485), (346, 489), (348, 495), (350, 499), (352, 503), (353, 505), (354, 509), (47, 45), (51, 55), (52, 57), (54, 61), (432, 5), (387, 194), (198, 199), (200, 203), (205, 219), (207, 223), (434, 11), (433, 26), (12, 7), (17, 9), (28, 13), (31, 15), (34, 19), (39, 23), (41, 25), (43, 29), (386, 0)],
  [(244, 289), (251, 295), (253, 299), (255, 305), (258, 315), (259, 319), (50, 33), (87, 55), (88, 57), (423, 0)],
  [(422, 133), (385, 398), (421, 411), (273, 405), (391, 0)],
  [(247, 291), (254, 311), (255, 313), (381, 0)],
  [(242, 289), (245, 295), (246, 299), (247, 305), (248, 315), (249, 319), (50, 33), (91, 63), (423, 0)],
  [(359, 134), (139, 129), (154, 143), (155, 145), (156, 147), (157, 151), (158, 153), (437, 0)],
  [(422, 133), (142, 129), (165, 141), (168, 143), (170, 145), (172, 147), (176, 151), (177, 153), (178, 159), (391, 0)],
  [(422, 133), (441, 155), (440, 130), (138, 129), (144, 143), (145, 145), (146, 147), (147, 151), (148, 153), (391, 0)],
  [(202, 195), (214, 199), (222, 203), (228, 219), (229, 223), (363, 0)],
  [(204, 195), (216, 199), (224, 203), (232, 219), (233, 223), (363, 0)],
  [(197, 195), (208, 199), (209, 203), (210, 219), (211, 223), (363, 0)],
  [(422, 133), (442, 148), (141, 129), (167, 143), (169, 145), (171, 147), (173, 151), (174, 153), (391, 0)],
  [(422, 133), (441, 155), (446, 140), (140, 129), (160, 143), (161, 145), (162, 147), (163, 151), (164, 153), (393, 0)],
  [(441, 155), (447, 158), (149, 131), (159, 135), (166, 141), (175, 149), (383, 0)],
  [(443, 211), (444, 217), (445, 197), (448, 404), (269, 395), (275, 413), (276, 415), (382, 0)],
  [(149, 131), (159, 135), (166, 141), (175, 149), (178, 155), (383, 0)],
  [(443, 211), (444, 217), (445, 197), (360, 468), (394, 462), (328, 0)],
  [(311, 449), (320, 453), (322, 465), (323, 467), (324, 469), (325, 471), (326, 473), (327, 479), (392, 0)],
  [(312, 449), (321, 453), (329, 465), (330, 467), (331, 469), (333, 471), (334, 473), (335, 479), (392, 0)],
  [(452, 455), (453, 475), (360, 450), (310, 449), (313, 453), (314, 465), (315, 467), (317, 471), (318, 473), (392, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(206, 195), (217, 199), (225, 203), (234, 219), (235, 223), (363, 0)],
  [(199, 195), (212, 199), (218, 203), (219, 219), (220, 223), (363, 0)],
  [(203, 195), (215, 199), (223, 203), (230, 219), (231, 223), (363, 0)],
  [(409, 47), (413, 59), (426, 41), (50, 33), (63, 43), (70, 45), (79, 49), (86, 53), (87, 55), (88, 57), (90, 61), (91, 63), (438, 305), (439, 291), (372, 270), (436, 313), (236, 265), (237, 269), (238, 277), (239, 279), (240, 281), (241, 285), (381, 310), (243, 289), (250, 295), (252, 299), (256, 315), (380, 0)],
  [(426, 41), (428, 496), (435, 48), (49, 33), (69, 45), (80, 53), (81, 55), (84, 61), (420, 0)],
  [(63, 43), (87, 55), (88, 57), (91, 63), (458, 318), (439, 291), (436, 313), (257, 311), (381, 0)],
  [(409, 47), (413, 59), (414, 181), (415, 163), (426, 41), (459, 62), (55, 33), (85, 49), (93, 55), (97, 61), (376, 0)],
  [(409, 47), (413, 59), (461, 56), (52, 33), (82, 49), (95, 63), (364, 0)],
  [(409, 47), (412, 437), (413, 59), (418, 445), (462, 42), (46, 33), (62, 49), (64, 55), (65, 57), (67, 63), (416, 419), (417, 429), (378, 0)],
  [(201, 195), (213, 199), (221, 203), (226, 219), (227, 223), (363, 0)],
  [(455, 221), (456, 201), (457, 215), (464, 209), (360, 468), (451, 478), (332, 0)],
  [(262, 387), (270, 399), (271, 411), (272, 413), (452, 455), (453, 475), (465, 450), (316, 469), (319, 479), (454, 0)],
  [(463, 50), (466, 397), (260, 385), (261, 395), (263, 401), (264, 403), (265, 405), (266, 411), (267, 413), (268, 415), (460, 0)],
  [(450, 159), (457, 215), (464, 209), (466, 397), (467, 387), (447, 404), (449, 398), (273, 0)],
  [(466, 397), (467, 387), (468, 410), (274, 405), (277, 413), (362, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 435 then (if i < 415 then hintsAtPart0[i-395]?.getD [] else hintsAtPart1[i-415]?.getD []) else (if i < 455 then hintsAtPart2[i-435]?.getD [] else hintsAtPart3[i-455]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (395+i)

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
theorem allSeedsChunk384 : (List.range' 384 11).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 395) : testSeed i = true := by
  have partition : List.range 395 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 11) := by decide +kernel
  have all : (List.range 395).all testSeed = true := by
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
theorem allRupChunk72 : (List.range' 72 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 75) : testRup i = true := by
  have partition : List.range 75 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 3) := by decide +kernel
  have all : (List.range 75).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 395 469 allSeeds
  · intro j lo hi
    have check := allRup (j-395) (by omega)
    have e : 395+(j-395) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30167_aux

theorem PEqualNP.Outside.L_lib_30167 :
    let N : List (List ℕ) := [[1, 8], [2, 3], [3, 11], [4, 13], [5, 14], [6, 15], [0, 10], [1, 2], [1, 9], [2, 7], [0, 1], [3, 12], [3, 4], [4, 5], [5, 6], [0, 6]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30167_aux.verified M hM
