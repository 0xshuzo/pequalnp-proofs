import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29908_aux
def base : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 11], [0, 13], [1, 8], [2, 9], [1, 2], [4, 5], [6, 12], [0, 6], [0, 14], [0, 1]]
def n : ℕ := 15
def s : ℕ := 8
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
  [39, 41],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 53],
  [39, 55],
  [45, 51],
  [47, 51],
  [49, 51],
  [61, 81],
  [63, 81],
  [73, 81],
  [75, 81],
  [77, 81],
  [79, 81],
  [81, 83],
  [81, 85],
  [81, 87],
  [81, 89]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [91, 93],
  [91, 103],
  [91, 105],
  [91, 117],
  [91, 119],
  [93, 101],
  [93, 105],
  [93, 113],
  [93, 115],
  [101, 103],
  [101, 105],
  [101, 117],
  [101, 119],
  [103, 105],
  [103, 113],
  [103, 115],
  [105, 113],
  [105, 115],
  [105, 117],
  [105, 119]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [113, 117],
  [113, 119],
  [115, 117],
  [115, 119],
  [121, 127],
  [121, 141],
  [123, 127],
  [123, 141],
  [123, 143],
  [123, 145],
  [123, 147],
  [123, 149],
  [125, 127],
  [125, 141],
  [127, 135],
  [127, 137],
  [127, 139],
  [127, 141],
  [127, 143],
  [127, 145]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [127, 147],
  [127, 149],
  [135, 141],
  [137, 141],
  [139, 141],
  [141, 143],
  [141, 145],
  [141, 147],
  [141, 149],
  [143, 147],
  [143, 149],
  [145, 147],
  [145, 149],
  [147, 149],
  [183, 185],
  [183, 189],
  [183, 195],
  [183, 197],
  [183, 199],
  [185, 187]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [185, 191],
  [185, 201],
  [185, 203],
  [185, 205],
  [185, 209],
  [187, 189],
  [187, 195],
  [187, 197],
  [187, 199],
  [189, 191],
  [189, 201],
  [189, 203],
  [189, 205],
  [189, 209],
  [191, 195],
  [191, 197],
  [191, 199],
  [195, 201],
  [195, 203],
  [195, 205]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [195, 209],
  [197, 201],
  [197, 203],
  [197, 205],
  [197, 209],
  [199, 201],
  [199, 203],
  [199, 205],
  [199, 209],
  [215, 217],
  [215, 219],
  [215, 223],
  [215, 229],
  [215, 237],
  [215, 239],
  [217, 219],
  [217, 223],
  [217, 229],
  [217, 237],
  [217, 239]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [219, 223],
  [219, 229],
  [219, 237],
  [219, 239],
  [223, 229],
  [229, 237],
  [229, 239],
  [277, 281],
  [277, 283],
  [277, 291],
  [277, 297],
  [277, 299],
  [279, 281],
  [279, 283],
  [279, 291],
  [279, 297],
  [279, 299],
  [283, 291],
  [287, 291],
  [291, 297]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [291, 299],
  [393, 395],
  [393, 399],
  [393, 401],
  [393, 405],
  [393, 407],
  [393, 409],
  [393, 411],
  [393, 413],
  [393, 415],
  [395, 397],
  [395, 401],
  [395, 405],
  [395, 411],
  [395, 413],
  [395, 415],
  [397, 399],
  [397, 401],
  [397, 405],
  [397, 407]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [397, 409],
  [397, 411],
  [397, 413],
  [397, 415],
  [399, 401],
  [399, 405],
  [399, 411],
  [399, 413],
  [399, 415],
  [401, 405],
  [401, 407],
  [401, 409],
  [405, 409],
  [405, 411],
  [405, 413],
  [405, 415],
  [407, 411],
  [407, 413],
  [407, 415],
  [409, 411]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [409, 413],
  [409, 415],
  [425, 427],
  [425, 431],
  [425, 441],
  [425, 443],
  [425, 445],
  [427, 429],
  [427, 435],
  [427, 437],
  [427, 439],
  [429, 431],
  [429, 441],
  [429, 443],
  [429, 445],
  [431, 435],
  [431, 437],
  [431, 439],
  [435, 441],
  [435, 443]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [435, 445],
  [437, 441],
  [437, 443],
  [437, 445],
  [439, 441],
  [439, 443],
  [439, 445],
  [122, 126, 140, 146, 148],
  [214, 218, 222, 228, 236, 238],
  [276, 278, 282, 290, 296, 298],
  [426, 430, 440, 442, 444],
  [44, 46, 48, 90, 92, 100, 102, 112, 114, 116, 118],
  [30, 44, 46, 48, 92, 100, 102, 112, 114, 116, 118],
  [30, 40, 44, 46, 48, 52, 54, 92, 102, 116, 118],
  [126, 140, 142, 144, 146, 148, 424, 428, 434, 436, 438],
  [38, 44, 46, 48, 120, 122, 140, 142, 144, 146, 148],
  [122, 126, 140, 142, 144, 148, 184, 188, 194, 196, 198],
  [182, 186, 190, 200, 202, 204, 208],
  [120, 122, 124, 126, 134, 136, 138, 142, 144, 146, 148],
  [122, 126, 140, 146, 394, 398, 404, 406, 408, 412, 414]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [392, 396, 400, 404, 410, 412, 414],
  [62, 72, 76, 78, 86, 88, 216, 218, 222, 228, 236, 238],
  [140, 142, 144, 146, 392, 394, 396, 398, 404, 406, 408],
  [38, 50, 120, 122, 134, 136, 138, 142, 144, 146, 148],
  [120, 134, 140, 142, 144, 146, 148, 214, 216, 218, 228],
  [80, 120, 122, 124, 134, 136, 138, 142, 144, 146, 148],
  [392, 396, 400, 410, 412, 414],
  [90, 100, 104, 112, 114, 214, 216, 222, 228, 236, 238],
  [60, 74, 76, 78, 82, 84, 122, 124, 140, 146, 148, 280, 282, 290, 296, 298],
  [120, 134, 136, 138, 142, 144, 146, 148, 276, 278, 290],
  [214, 216, 218, 222, 236, 238, 276, 278, 282, 286, 296, 298],
  [127, 80],
  [185],
  [199],
  [141],
  [195],
  [189],
  [197],
  [143],
  [148, 126, 122]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [408, 406, 398, 404, 394, 122, 126, 414],
  [409],
  [411, 146, 144],
  [395],
  [401, 146, 144],
  [399],
  [147],
  [145],
  [396, 392, 404],
  [397, 126, 122],
  [404, 126, 122],
  [405],
  [38, 120, 122, 148, 134, 136, 138],
  [282, 290, 296, 298, 122, 124, 78, 82, 84, 60, 148, 74, 76],
  [290, 296, 138, 136, 120, 148, 134, 298, 122, 124, 78, 82, 84, 60, 74, 76],
  [115, 44, 46, 48, 52, 54, 30, 40],
  [237, 134, 120, 148],
  [296, 298, 214, 216, 218, 138, 136, 120, 148, 134, 122, 124, 78, 82, 84, 60, 74, 76],
  [297, 134, 138, 136, 120, 148],
  [290, 134, 138, 136, 120, 148, 122, 124, 78, 82, 84, 60, 74, 76]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [214, 218, 138, 136, 120, 148, 134, 122, 124, 78, 82, 84, 60, 74, 76],
  [218, 62, 72, 76, 78, 86, 88, 138, 136, 120, 148, 134, 122, 124, 82, 84, 60, 74],
  [105, 46, 48, 30, 44],
  [100, 92, 48, 30, 44, 114, 112, 46, 222, 228, 216, 214, 236, 238],
  [92, 112, 46, 48, 52, 54, 30, 40, 44, 222, 228, 216, 214, 236, 238],
  [112, 222, 228, 216, 214, 236, 238, 46, 48, 52, 54, 30, 40, 44],
  [127],
  [427],
  [435],
  [445],
  [425],
  [441],
  [439],
  [431],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 7, 10),
  (1, 1, 8, 10),
  (1, 1, 9, 10),
  (1, 2, 0, 10),
  (1, 2, 1, 10),
  (1, 2, 6, 10),
  (1, 2, 7, 10),
  (1, 2, 8, 10),
  (1, 2, 9, 10),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 1, 5),
  (1, 3, 1, 7),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 13),
  (1, 3, 5, 14),
  (1, 3, 6, 7),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 4, 0, 3),
  (1, 4, 0, 10),
  (1, 4, 1, 3),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 2, 3),
  (1, 4, 2, 10),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 7, 10),
  (1, 4, 8, 10),
  (1, 4, 9, 10),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 13, 14),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 7),
  (1, 6, 1, 8),
  (1, 6, 1, 9),
  (1, 6, 2, 3)
]

def keysAtPart4 : Array (Key) := #[
  (1, 6, 2, 5),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 14),
  (1, 6, 3, 4),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 4, 5),
  (1, 6, 4, 10),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 14),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 7, 10),
  (1, 6, 7, 11),
  (1, 6, 7, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 7, 14),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 14),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 14),
  (1, 7, 2, 3),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 9),
  (1, 7, 3, 13),
  (1, 7, 3, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 7, 4, 6),
  (1, 7, 4, 9),
  (1, 7, 4, 13),
  (1, 7, 4, 14),
  (1, 7, 6, 9),
  (1, 7, 9, 13),
  (1, 7, 9, 14),
  (1, 9, 3, 5),
  (1, 9, 3, 6),
  (1, 9, 3, 10),
  (1, 9, 3, 13),
  (1, 9, 3, 14),
  (1, 9, 4, 5),
  (1, 9, 4, 6),
  (1, 9, 4, 10),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 6, 10),
  (1, 9, 8, 10),
  (1, 9, 10, 13)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 10, 14),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 5),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 2, 3),
  (1, 13, 2, 5),
  (1, 13, 2, 7),
  (1, 13, 2, 10),
  (1, 13, 2, 11),
  (1, 13, 2, 12),
  (1, 13, 3, 4),
  (1, 13, 3, 5),
  (1, 13, 3, 7),
  (1, 13, 3, 8)
]

def keysAtPart8 : Array (Key) := #[
  (1, 13, 3, 9),
  (1, 13, 3, 10),
  (1, 13, 3, 11),
  (1, 13, 3, 12),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 10),
  (1, 13, 4, 11),
  (1, 13, 4, 12),
  (1, 13, 5, 7),
  (1, 13, 5, 8),
  (1, 13, 5, 9),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 8, 12),
  (1, 13, 9, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 14, 2, 3),
  (1, 14, 2, 5),
  (1, 14, 2, 10),
  (1, 14, 2, 11),
  (1, 14, 2, 12),
  (1, 14, 3, 4),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 4, 5),
  (1, 14, 4, 10),
  (1, 14, 4, 11),
  (1, 14, 4, 12),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 9),
  (1, 14, 7, 10),
  (1, 14, 7, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 14, 7, 12),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (2, 7061, 0, 0),
  (2, 25430, 0, 0),
  (2, 7073, 0, 0),
  (2, 25556, 0, 0),
  (2, 908, 0, 0),
  (2, 909, 0, 0),
  (2, 7085, 0, 0),
  (2, 919, 0, 0),
  (2, 924, 0, 0),
  (2, 9109, 0, 0),
  (2, 980, 0, 0),
  (2, 31727, 0, 0),
  (2, 23445, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 9044, 0, 0),
  (2, 25434, 0, 0),
  (2, 17311, 0, 0),
  (2, 31715, 0, 0),
  (2, 798, 0, 0),
  (2, 31719, 0, 0),
  (2, 9172, 0, 0),
  (2, 25422, 0, 0),
  (2, 7065, 0, 0),
  (2, 31713, 0, 0),
  (2, 24926, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(44, 121), (46, 123), (52, 125), (54, 135), (55, 137), (56, 139), (58, 143), (59, 145), (60, 147), (61, 149), (225, 0)],
  [(74, 183), (79, 187), (80, 191), (81, 201), (82, 203), (83, 205), (84, 209), (217, 0)],
  [(78, 183), (88, 187), (96, 191), (105, 201), (106, 203), (107, 205), (108, 209), (217, 0)],
  [(45, 121), (47, 123), (53, 125), (57, 127), (62, 135), (63, 137), (64, 139), (65, 143), (66, 145), (67, 147), (68, 149), (218, 0)],
  [(76, 183), (86, 187), (94, 191), (97, 201), (98, 203), (99, 205), (100, 209), (217, 0)],
  [(75, 183), (85, 187), (89, 191), (90, 201), (91, 203), (92, 205), (93, 209), (217, 0)],
  [(77, 183), (87, 187), (95, 191), (101, 201), (102, 203), (103, 205), (104, 209), (217, 0)],
  [(234, 141), (48, 123), (58, 127), (69, 147), (70, 149), (207, 0)],
  [(232, 185), (233, 199), (234, 141), (235, 195), (236, 189), (237, 197), (238, 143), (207, 146), (216, 144), (71, 0)],
  [(234, 141), (238, 143), (239, 148), (72, 145), (73, 147), (219, 412), (148, 393), (162, 397), (222, 0)],
  [(146, 393), (160, 397), (171, 401), (172, 405), (179, 411), (180, 413), (181, 415), (220, 0)],
  [(234, 141), (238, 143), (241, 409), (147, 393), (153, 395), (161, 397), (166, 399), (173, 405), (176, 407), (222, 0)],
  [(141, 393), (150, 397), (151, 401), (152, 405), (153, 411), (154, 413), (155, 415), (220, 0)],
  [(234, 141), (238, 143), (241, 409), (243, 395), (143, 393), (157, 397), (164, 399), (169, 405), (170, 407), (222, 0)],
  [(142, 393), (156, 397), (164, 401), (165, 405), (166, 411), (167, 413), (168, 415), (220, 0)],
  [(50, 123), (60, 127), (73, 149), (239, 0)],
  [(234, 141), (246, 147), (49, 123), (59, 127), (72, 149), (207, 0)],
  [(234, 141), (238, 143), (241, 409), (243, 395), (245, 399), (246, 147), (247, 145), (222, 406), (242, 411), (244, 401), (177, 413), (178, 415), (220, 0)],
  [(241, 409), (243, 395), (245, 399), (158, 405), (159, 407), (163, 415), (240, 0)],
  [(241, 409), (243, 395), (245, 399), (249, 397), (248, 392), (145, 407), (149, 415), (240, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(144, 393), (158, 397), (169, 401), (173, 411), (174, 413), (175, 415), (226, 0)],
  [(234, 141), (238, 143), (246, 147), (247, 145), (223, 50), (7, 45), (8, 47), (9, 49), (215, 0)],
  [(234, 141), (246, 147), (228, 280), (127, 277), (132, 279), (209, 0)],
  [(238, 143), (246, 147), (247, 145), (253, 282), (128, 277), (133, 279), (229, 0)],
  [(28, 93), (35, 103), (42, 117), (43, 119), (213, 0)],
  [(234, 141), (238, 143), (246, 147), (247, 145), (113, 215), (118, 217), (122, 219), (125, 229), (224, 0)],
  [(234, 141), (238, 143), (246, 147), (247, 145), (256, 237), (254, 290), (224, 228), (129, 277), (134, 279), (137, 283), (138, 287), (124, 223), (126, 239), (230, 0)],
  [(238, 143), (246, 147), (247, 145), (130, 277), (135, 279), (139, 291), (229, 0)],
  [(238, 143), (246, 147), (247, 145), (258, 297), (254, 298), (131, 277), (136, 279), (229, 0)],
  [(256, 237), (258, 297), (259, 290), (140, 299), (257, 216), (116, 223), (117, 229), (119, 239), (208, 0)],
  [(256, 237), (260, 214), (109, 217), (111, 223), (112, 229), (114, 239), (221, 0)],
  [(22, 91), (26, 93), (30, 101), (33, 103), (36, 113), (37, 115), (38, 117), (39, 119), (211, 0)],
  [(262, 105), (227, 90), (21, 103), (23, 117), (24, 119), (212, 0)],
  [(255, 115), (263, 100), (29, 103), (31, 117), (32, 119), (213, 0)],
  [(255, 115), (262, 105), (264, 92), (20, 91), (25, 101), (227, 0)],
  [(44, 121), (46, 123), (52, 125), (54, 135), (55, 137), (56, 139), (61, 149), (231, 80), (252, 38), (256, 237), (10, 61), (11, 63), (12, 73), (13, 75), (14, 77), (15, 79), (16, 83), (17, 85), (18, 87), (19, 89), (0, 31), (1, 41), (2, 45), (3, 47), (4, 49), (5, 53), (6, 55), (261, 218), (110, 215), (115, 217), (120, 223), (121, 229), (123, 239), (265, 112), (27, 93), (34, 103), (40, 117), (41, 119), (213, 0)],
  [(234, 141), (238, 143), (246, 147), (247, 145), (251, 405), (266, 127), (182, 425), (187, 429), (188, 435), (189, 437), (190, 439), (250, 122), (214, 148), (51, 0)],
  [(267, 427), (195, 431), (198, 441), (199, 443), (200, 445), (210, 0)],
  [(234, 141), (238, 143), (246, 147), (247, 145), (251, 405), (266, 127), (268, 435), (186, 425), (194, 429), (203, 437), (206, 439), (250, 122), (214, 148), (51, 0)],
  [(267, 427), (269, 445), (183, 431), (184, 441), (185, 443), (210, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(234, 141), (238, 143), (246, 147), (247, 145), (251, 405), (266, 127), (268, 435), (270, 425), (192, 429), (201, 437), (204, 439), (250, 122), (214, 148), (51, 0)],
  [(267, 427), (269, 445), (271, 441), (197, 431), (205, 443), (210, 0)],
  [(234, 141), (238, 143), (246, 147), (247, 145), (251, 405), (266, 127), (268, 435), (270, 425), (272, 439), (191, 429), (196, 437), (250, 122), (214, 148), (51, 0)],
  [(234, 141), (238, 143), (246, 147), (247, 145), (251, 405), (266, 127), (267, 427), (268, 435), (269, 445), (270, 425), (271, 441), (272, 439), (273, 431), (250, 122), (210, 442), (51, 149), (193, 429), (202, 437), (214, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 251 then hintsAtPart0[i-231]?.getD [] else (if i < 271 then hintsAtPart1[i-251]?.getD [] else hintsAtPart2[i-271]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (231+i)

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
theorem allSeedsChunk224 : (List.range' 224 7).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 231) : testSeed i = true := by
  have partition : List.range 231 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 7) := by decide +kernel
  have all : (List.range 231).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224]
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
theorem allRupChunk36 : (List.range' 36 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 44) : testRup i = true := by
  have partition : List.range 44 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 8) := by decide +kernel
  have all : (List.range 44).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 231 274 allSeeds
  · intro j lo hi
    have check := allRup (j-231) (by omega)
    have e : 231+(j-231) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29908_aux

theorem PEqualNP.Outside.L_lib_29908 :
    let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 6], [6, 11], [0, 13], [1, 8], [2, 9], [1, 2], [4, 5], [6, 12], [0, 6], [0, 14], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29908_aux.verified M hM
