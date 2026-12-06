import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29737_aux
def base : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [4, 12], [3, 4], [0, 6], [0, 15], [0, 1]]
def n : ℕ := 16
def s : ℕ := 6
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
  [7, 17],
  [9, 19],
  [11, 17],
  [13, 19],
  [17, 25],
  [17, 27],
  [17, 31],
  [19, 23],
  [19, 25],
  [19, 29],
  [19, 31],
  [33, 41],
  [33, 43],
  [33, 47],
  [33, 49],
  [33, 51],
  [33, 53],
  [33, 55],
  [33, 57],
  [33, 59]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [41, 43],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 59],
  [43, 47],
  [43, 49],
  [43, 51],
  [43, 53],
  [43, 55],
  [43, 57],
  [43, 59],
  [45, 47],
  [45, 49],
  [45, 51],
  [47, 49],
  [47, 51],
  [47, 53],
  [47, 55],
  [47, 57]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [47, 59],
  [47, 61],
  [47, 63],
  [49, 51],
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
  [53, 59],
  [55, 59],
  [57, 59],
  [97, 99],
  [97, 109]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [97, 125],
  [97, 127],
  [99, 101],
  [99, 111],
  [99, 113],
  [99, 115],
  [99, 117],
  [99, 119],
  [99, 123],
  [101, 109],
  [101, 125],
  [101, 127],
  [109, 111],
  [109, 113],
  [109, 115],
  [109, 117],
  [109, 119],
  [109, 123],
  [111, 125],
  [111, 127]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [113, 125],
  [113, 127],
  [115, 125],
  [115, 127],
  [117, 125],
  [117, 127],
  [119, 125],
  [119, 127],
  [123, 125],
  [123, 127],
  [129, 131],
  [129, 135],
  [129, 157],
  [129, 159],
  [131, 143],
  [131, 145],
  [131, 153],
  [131, 155],
  [133, 135],
  [135, 143]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [135, 145],
  [135, 149],
  [135, 151],
  [135, 153],
  [135, 155],
  [135, 157],
  [135, 159],
  [143, 153],
  [143, 155],
  [143, 157],
  [143, 159],
  [145, 157],
  [145, 159],
  [153, 155],
  [153, 157],
  [153, 159],
  [155, 157],
  [155, 159],
  [161, 163],
  [161, 189]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [161, 191],
  [163, 165],
  [163, 169],
  [163, 175],
  [163, 177],
  [163, 181],
  [163, 183],
  [165, 189],
  [165, 191],
  [169, 189],
  [169, 191],
  [175, 189],
  [175, 191],
  [177, 189],
  [177, 191],
  [181, 189],
  [181, 191],
  [183, 189],
  [183, 191],
  [185, 189]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [189, 191],
  [233, 243],
  [237, 243],
  [243, 245],
  [243, 247],
  [243, 249],
  [243, 253],
  [243, 255],
  [257, 259],
  [257, 263],
  [257, 265],
  [257, 277],
  [257, 279],
  [257, 281],
  [257, 285],
  [257, 287],
  [259, 263],
  [259, 267],
  [259, 271],
  [259, 283]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [263, 265],
  [263, 267],
  [263, 271],
  [263, 277],
  [263, 279],
  [263, 281],
  [263, 285],
  [263, 287],
  [265, 267],
  [265, 271],
  [265, 283],
  [267, 277],
  [267, 279],
  [267, 281],
  [267, 285],
  [267, 287],
  [271, 277],
  [271, 279],
  [271, 281],
  [271, 285]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [271, 287],
  [277, 283],
  [279, 283],
  [281, 283],
  [281, 285],
  [281, 287],
  [283, 285],
  [283, 287],
  [385, 387],
  [387, 395],
  [387, 397],
  [387, 399],
  [387, 401],
  [387, 411],
  [387, 413],
  [395, 403],
  [397, 403],
  [403, 411],
  [403, 413],
  [403, 415]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [419, 421],
  [419, 425],
  [419, 431],
  [419, 433],
  [419, 437],
  [419, 439],
  [421, 431],
  [421, 445],
  [421, 447],
  [425, 431],
  [425, 445],
  [425, 447],
  [431, 433],
  [431, 437],
  [431, 439],
  [431, 441],
  [431, 445],
  [431, 447],
  [433, 445],
  [433, 447]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [437, 445],
  [437, 447],
  [439, 445],
  [439, 447],
  [130, 134, 152, 154, 156, 158],
  [386, 394, 396, 410, 412, 414],
  [32, 42, 46, 48, 50, 52, 58],
  [96, 100, 110, 112, 114, 116, 118, 122],
  [32, 46, 48, 50, 52, 54, 56, 58, 98, 108, 124, 126],
  [32, 40, 42, 46, 48, 50, 52, 54, 56, 162, 188, 190],
  [160, 164, 168, 174, 176, 180, 182, 188, 190],
  [160, 164, 168, 174, 176, 180, 182, 188],
  [160, 164, 168, 174, 176, 180, 182, 184],
  [8, 12, 22, 24, 28, 30, 32, 42, 48, 50, 52, 58],
  [16, 18, 32, 40, 42, 44, 52, 54, 56, 58, 60, 62],
  [32, 40, 42, 44, 46, 48, 52, 54, 56, 58, 60],
  [6, 10, 18, 24, 26, 30, 420, 424, 432, 436, 438, 444],
  [32, 40, 42, 44, 46, 52, 54, 56, 58, 60, 62, 242],
  [32, 42, 46, 48, 50, 58],
  [128, 134, 142, 144, 152, 154, 258, 264, 276, 278, 284, 286]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [40, 42, 48, 50, 52, 54, 56, 58, 418, 430, 444, 446],
  [420, 424, 430, 432, 436, 438],
  [130, 134, 154, 156, 158],
  [128, 132, 142, 144, 148, 150, 152, 154, 156, 158, 386, 402],
  [42, 46, 48, 50, 58, 418, 424, 436, 438, 440, 444, 446],
  [130, 134, 152, 156, 158],
  [128, 142, 144, 154, 156, 158, 258, 262, 264, 276, 278, 280],
  [32, 42, 46, 50, 58, 232, 236, 244, 246, 248, 252, 254, 256, 262, 266, 270, 282],
  [258, 276, 278, 280, 286, 384, 394, 396, 398, 400, 410, 412],
  [143],
  [53],
  [57],
  [41],
  [55],
  [437, 444, 48, 58, 42, 50, 446],
  [430, 444, 50, 48, 58, 42, 446],
  [444, 446, 58, 46, 42, 48, 50],
  [445],
  [447],
  [125]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [127],
  [99],
  [109],
  [159, 284, 258, 264, 276, 278, 286],
  [144, 134, 284, 154, 128, 258, 264, 276, 278, 286, 262, 280],
  [134, 128, 284, 154, 258, 264, 276, 278, 286, 262, 280],
  [128, 154, 258, 262, 264, 276, 278, 280, 284, 286],
  [154, 264, 262, 258, 276, 278, 280, 284, 286],
  [267],
  [155],
  [287, 264, 158, 144, 128, 258, 276, 278, 156],
  [264, 278, 158, 258, 276, 156, 134],
  [49, 282, 270, 256, 262],
  [46, 58, 50, 48],
  [386, 144, 158, 150, 152, 156, 148, 128, 132],
  [19, 58, 48, 50],
  [58, 50, 48],
  [188, 180, 174, 164, 168, 190, 48, 50],
  [181, 48, 50],
  [190, 188, 48, 50]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [191],
  [189],
  [48, 32, 42],
  [277, 32, 42],
  [271],
  [285, 32, 42],
  [257],
  [32, 42, 276, 262],
  [33],
  [48],
  [135],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 3, 8),
  (1, 0, 4, 9),
  (1, 0, 5, 8),
  (1, 0, 6, 9),
  (1, 0, 8, 12),
  (1, 0, 8, 13),
  (1, 0, 8, 15),
  (1, 0, 9, 11),
  (1, 0, 9, 12),
  (1, 0, 9, 14),
  (1, 0, 9, 15),
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 13),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 11),
  (1, 1, 7, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 7, 15),
  (1, 1, 8, 9),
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
  (1, 1, 10, 13),
  (1, 1, 11, 13),
  (1, 1, 12, 13),
  (1, 3, 0, 1),
  (1, 3, 0, 6)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 0, 14),
  (1, 3, 0, 15),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 10),
  (1, 3, 1, 11),
  (1, 3, 1, 13),
  (1, 3, 2, 6),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 13),
  (1, 3, 7, 14),
  (1, 3, 7, 15)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 8, 14),
  (1, 3, 8, 15),
  (1, 3, 9, 14),
  (1, 3, 9, 15),
  (1, 3, 10, 14),
  (1, 3, 10, 15),
  (1, 3, 11, 14),
  (1, 3, 11, 15),
  (1, 3, 13, 14),
  (1, 3, 13, 15),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 14),
  (1, 4, 0, 15),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 2, 3),
  (1, 4, 3, 7)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 3, 8),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 7, 15),
  (1, 4, 8, 14),
  (1, 4, 8, 15),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 12, 15),
  (1, 4, 13, 14),
  (1, 4, 13, 15),
  (1, 5, 0, 1),
  (1, 5, 0, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 0, 15),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 10),
  (1, 5, 1, 11),
  (1, 5, 2, 14),
  (1, 5, 2, 15),
  (1, 5, 4, 14),
  (1, 5, 4, 15),
  (1, 5, 7, 14),
  (1, 5, 7, 15),
  (1, 5, 8, 14),
  (1, 5, 8, 15),
  (1, 5, 10, 14),
  (1, 5, 10, 15),
  (1, 5, 11, 14),
  (1, 5, 11, 15),
  (1, 5, 12, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 14, 15),
  (1, 7, 4, 9),
  (1, 7, 6, 9),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 12),
  (1, 7, 9, 14),
  (1, 7, 9, 15),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 4),
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 0, 12),
  (1, 8, 0, 14),
  (1, 8, 0, 15),
  (1, 8, 1, 3),
  (1, 8, 1, 5),
  (1, 8, 1, 7),
  (1, 8, 1, 13)
]

def keysAtPart8 : Array (Key) := #[
  (1, 8, 3, 4),
  (1, 8, 3, 5),
  (1, 8, 3, 7),
  (1, 8, 3, 10),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 14),
  (1, 8, 3, 15),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 13),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 14),
  (1, 8, 5, 15),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 14)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 7, 15),
  (1, 8, 10, 13),
  (1, 8, 11, 13),
  (1, 8, 12, 13),
  (1, 8, 12, 14),
  (1, 8, 12, 15),
  (1, 8, 13, 14),
  (1, 8, 13, 15),
  (1, 12, 0, 1),
  (1, 12, 1, 5),
  (1, 12, 1, 6),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 13),
  (1, 12, 1, 14),
  (1, 12, 5, 9),
  (1, 12, 6, 9),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 9, 15)
]

def keysAtPart10 : Array (Key) := #[
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 10),
  (1, 13, 1, 11),
  (1, 13, 2, 7),
  (1, 13, 2, 14),
  (1, 13, 2, 15),
  (1, 13, 4, 7),
  (1, 13, 4, 14),
  (1, 13, 4, 15),
  (1, 13, 7, 8),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 7, 14),
  (1, 13, 7, 15),
  (1, 13, 8, 14),
  (1, 13, 8, 15)
]

def keysAtPart11 : Array (Key) := #[
  (1, 13, 10, 14),
  (1, 13, 10, 15),
  (1, 13, 11, 14),
  (1, 13, 11, 15),
  (2, 61546, 0, 0),
  (2, 57466, 0, 0),
  (2, 55378, 0, 0),
  (2, 53322, 0, 0),
  (2, 49266, 0, 0),
  (2, 57410, 0, 0),
  (2, 60885, 0, 0),
  (2, 28117, 0, 0),
  (2, 15829, 0, 0),
  (2, 55506, 0, 0),
  (2, 64637, 0, 0),
  (2, 32253, 0, 0),
  (2, 19797, 0, 0),
  (2, 64765, 0, 0),
  (2, 56402, 0, 0),
  (2, 12777, 0, 0)
]

def keysAtPart12 : Array (Key) := #[
  (2, 49347, 0, 0),
  (2, 3541, 0, 0),
  (2, 57450, 0, 0),
  (2, 64997, 0, 0),
  (2, 56403, 0, 0),
  (2, 53354, 0, 0),
  (2, 57825, 0, 0),
  (2, 56658, 0, 0),
  (2, 25081, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(94, 131), (99, 135), (107, 153), (108, 155), (109, 157), (110, 159), (224, 0)],
  [(16, 33), (28, 43), (37, 47), (44, 49), (50, 51), (55, 59), (238, 0)],
  [(250, 53), (18, 33), (30, 43), (39, 47), (46, 49), (52, 51), (57, 59), (226, 0)],
  [(250, 53), (11, 33), (20, 43), (21, 47), (22, 49), (23, 51), (24, 59), (226, 0)],
  [(250, 53), (17, 33), (29, 43), (38, 47), (45, 49), (51, 51), (56, 59), (226, 0)],
  [(250, 53), (251, 57), (252, 41), (253, 55), (204, 419), (213, 431), (240, 0)],
  [(250, 53), (251, 57), (252, 41), (253, 55), (254, 437), (240, 418), (200, 421), (201, 425), (203, 433), (205, 439), (241, 0)],
  [(254, 437), (255, 430), (202, 419), (209, 425), (214, 439), (215, 441), (244, 0)],
  [(207, 421), (210, 425), (216, 431), (218, 433), (220, 437), (222, 439), (241, 0)],
  [(208, 421), (211, 425), (217, 431), (219, 433), (221, 437), (223, 439), (241, 0)],
  [(60, 97), (70, 101), (78, 111), (80, 113), (82, 115), (84, 117), (86, 119), (88, 123), (227, 0)],
  [(61, 97), (71, 101), (79, 111), (81, 113), (83, 115), (85, 117), (87, 119), (89, 123), (227, 0)],
  [(58, 97), (62, 101), (63, 111), (64, 113), (65, 115), (66, 117), (67, 119), (68, 123), (227, 0)],
  [(59, 97), (69, 101), (72, 111), (73, 113), (74, 115), (75, 117), (76, 119), (77, 123), (227, 0)],
  [(249, 143), (93, 129), (106, 135), (112, 145), (115, 153), (117, 155), (239, 0)],
  [(249, 143), (263, 159), (239, 152), (246, 156), (114, 0)],
  [(263, 159), (264, 144), (95, 131), (111, 157), (242, 0)],
  [(249, 143), (263, 159), (265, 134), (100, 145), (105, 157), (246, 0)],
  [(263, 159), (266, 128), (90, 131), (91, 135), (92, 157), (242, 0)],
  [(157, 259), (161, 263), (168, 265), (171, 277), (172, 279), (173, 281), (174, 285), (175, 287), (263, 159), (267, 154), (97, 131), (104, 135), (113, 153), (116, 157), (245, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(97, 131), (104, 135), (113, 153), (116, 157), (117, 159), (245, 0)],
  [(249, 143), (269, 155), (167, 263), (185, 281), (246, 0)],
  [(249, 143), (269, 155), (242, 130), (90, 129), (95, 145), (96, 153), (270, 287), (239, 284), (166, 263), (184, 281), (246, 0)],
  [(250, 53), (251, 57), (252, 41), (253, 55), (268, 267), (14, 33), (26, 43), (33, 45), (35, 47), (43, 51), (47, 59), (48, 61), (49, 63), (237, 242), (141, 233), (142, 237), (143, 245), (144, 247), (145, 249), (146, 253), (147, 255), (247, 0)],
  [(250, 53), (251, 57), (253, 55), (257, 445), (258, 447), (259, 125), (260, 127), (261, 99), (262, 109), (256, 42), (228, 32), (12, 0)],
  [(249, 143), (269, 155), (243, 402), (195, 395), (196, 397), (197, 411), (198, 413), (199, 415), (225, 0)],
  [(250, 53), (1, 9), (3, 13), (7, 23), (8, 25), (9, 29), (10, 31), (273, 46), (13, 33), (25, 43), (233, 0)],
  [(250, 53), (251, 57), (252, 41), (253, 55), (257, 445), (258, 447), (273, 46), (275, 19), (13, 33), (25, 43), (32, 45), (41, 61), (42, 63), (254, 437), (255, 430), (234, 16), (206, 421), (209, 425), (212, 433), (214, 439), (0, 7), (2, 11), (4, 25), (5, 27), (6, 31), (236, 0)],
  [(250, 53), (251, 57), (252, 41), (253, 55), (276, 58), (19, 33), (31, 43), (40, 47), (229, 162), (118, 161), (124, 177), (126, 183), (230, 0)],
  [(250, 53), (251, 57), (252, 41), (253, 55), (125, 163), (135, 189), (136, 191), (276, 58), (19, 33), (31, 43), (40, 47), (229, 0)],
  [(250, 53), (251, 57), (252, 41), (253, 55), (276, 58), (278, 181), (19, 33), (31, 43), (40, 47), (229, 162), (121, 165), (122, 169), (123, 175), (277, 0)],
  [(120, 161), (128, 165), (130, 169), (132, 175), (134, 177), (136, 181), (138, 183), (140, 189), (231, 0)],
  [(119, 161), (127, 165), (129, 169), (131, 175), (133, 177), (135, 181), (137, 183), (139, 185), (232, 0)],
  [(250, 53), (251, 57), (252, 41), (253, 55), (280, 191), (281, 189), (279, 50), (34, 45), (36, 47), (53, 59), (54, 61), (235, 0)],
  [(151, 257), (163, 263), (176, 271), (181, 283), (282, 48), (272, 0)],
  [(269, 155), (158, 259), (162, 263), (169, 265), (176, 277), (177, 279), (178, 281), (179, 285), (180, 287), (267, 0)],
  [(284, 271), (154, 257), (166, 263), (186, 283), (282, 48), (272, 0)],
  [(269, 155), (148, 259), (149, 263), (150, 265), (151, 277), (152, 279), (153, 281), (154, 285), (155, 287), (267, 0)],
  [(269, 155), (284, 271), (286, 257), (282, 48), (285, 285), (272, 282), (159, 259), (170, 265), (182, 279), (183, 281), (187, 287), (267, 0)],
  [(280, 191), (281, 189), (14, 49), (15, 51), (279, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(280, 191), (281, 189), (288, 33), (279, 50), (282, 42), (27, 0)],
  [(288, 33), (289, 48), (91, 129), (98, 133), (100, 145), (101, 149), (102, 151), (103, 153), (105, 157), (106, 159), (26, 43), (274, 386), (283, 277), (188, 385), (189, 395), (190, 397), (191, 399), (192, 401), (193, 411), (194, 413), (287, 262), (156, 259), (164, 279), (165, 281), (167, 287), (248, 0)],
  [(249, 143), (269, 155), (288, 33), (289, 48), (290, 135), (26, 43), (283, 277), (285, 285), (287, 262), (156, 259), (160, 265), (164, 279), (167, 287), (263, 159), (271, 156), (92, 129), (111, 145), (114, 153), (239, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 269 then hintsAtPart0[i-249]?.getD [] else (if i < 289 then hintsAtPart1[i-269]?.getD [] else hintsAtPart2[i-289]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (249+i)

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
theorem allSeedsChunk240 : (List.range' 240 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 249) : testSeed i = true := by
  have partition : List.range 249 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 9) := by decide +kernel
  have all : (List.range 249).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240]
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
theorem allRupChunk36 : (List.range' 36 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 43) : testRup i = true := by
  have partition : List.range 43 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 7) := by decide +kernel
  have all : (List.range 43).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 249 291 allSeeds
  · intro j lo hi
    have check := allRup (j-249) (by omega)
    have e : 249+(j-249) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29737_aux

theorem PEqualNP.Outside.L_lib_29737 :
    let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 13], [0, 14], [1, 8], [2, 9], [1, 2], [3, 11], [4, 12], [3, 4], [0, 6], [0, 15], [0, 1]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29737_aux.verified M hM
