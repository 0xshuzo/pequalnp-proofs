import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30173_aux
def base : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 12], [5, 13], [0, 6], [14, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [0, 1, 15], [0, 1]]
def n : ℕ := 16
def s : ℕ := 9
def t : ℕ := 12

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
  [33, 39],
  [33, 41],
  [33, 45],
  [33, 47],
  [33, 51],
  [33, 55],
  [33, 59],
  [33, 63],
  [39, 41],
  [39, 43],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 51],
  [39, 55],
  [39, 57],
  [39, 59],
  [39, 63],
  [41, 43],
  [41, 49]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [41, 57],
  [43, 45],
  [43, 47],
  [43, 51],
  [43, 55],
  [43, 59],
  [43, 63],
  [45, 49],
  [45, 57],
  [47, 49],
  [47, 57],
  [49, 51],
  [49, 55],
  [49, 59],
  [49, 63],
  [51, 57],
  [55, 57],
  [57, 59],
  [57, 63],
  [97, 101]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [97, 109],
  [97, 119],
  [97, 123],
  [99, 101],
  [99, 119],
  [101, 107],
  [101, 109],
  [101, 111],
  [101, 113],
  [101, 117],
  [101, 123],
  [101, 125],
  [101, 127],
  [107, 109],
  [107, 119],
  [107, 123],
  [109, 113],
  [109, 119],
  [113, 119],
  [113, 123]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [117, 119],
  [119, 123],
  [119, 125],
  [119, 127],
  [129, 131],
  [129, 135],
  [129, 141],
  [129, 149],
  [129, 153],
  [129, 157],
  [131, 133],
  [131, 141],
  [131, 143],
  [131, 145],
  [131, 147],
  [131, 151],
  [131, 159],
  [133, 135],
  [133, 141],
  [133, 153]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [133, 157],
  [135, 143],
  [135, 145],
  [135, 147],
  [135, 151],
  [135, 157],
  [135, 159],
  [141, 143],
  [141, 145],
  [141, 147],
  [141, 151],
  [141, 157],
  [143, 153],
  [143, 157],
  [145, 149],
  [145, 153],
  [147, 153],
  [147, 157],
  [149, 153],
  [149, 159]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [151, 153],
  [151, 157],
  [153, 159],
  [157, 159],
  [321, 335],
  [321, 339],
  [321, 343],
  [331, 335],
  [331, 339],
  [331, 343],
  [335, 337],
  [335, 343],
  [335, 345],
  [335, 351],
  [337, 339],
  [337, 343],
  [339, 343],
  [339, 345],
  [339, 351],
  [343, 345]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [343, 351],
  [355, 365],
  [355, 373],
  [355, 377],
  [355, 379],
  [355, 383],
  [365, 367],
  [365, 369],
  [365, 371],
  [365, 373],
  [365, 377],
  [365, 379],
  [365, 381],
  [365, 383],
  [367, 373],
  [367, 377],
  [369, 379],
  [371, 373],
  [371, 377],
  [373, 377]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [373, 379],
  [373, 381],
  [373, 383],
  [377, 379],
  [377, 381],
  [377, 383],
  [379, 381],
  [379, 383],
  [381, 383],
  [417, 419],
  [417, 423],
  [417, 437],
  [417, 441],
  [419, 421],
  [419, 433],
  [419, 439],
  [419, 441],
  [419, 445],
  [419, 447],
  [421, 423]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [421, 437],
  [423, 433],
  [423, 439],
  [423, 441],
  [423, 445],
  [423, 447],
  [431, 441],
  [433, 437],
  [433, 441],
  [433, 445],
  [435, 441],
  [437, 439],
  [437, 441],
  [437, 445],
  [437, 447],
  [441, 445],
  [441, 447],
  [445, 447],
  [485, 487],
  [485, 491]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [485, 505],
  [487, 491],
  [487, 495],
  [487, 497],
  [487, 499],
  [487, 503],
  [487, 505],
  [487, 509],
  [489, 491],
  [489, 505],
  [491, 495],
  [491, 497],
  [491, 499],
  [491, 501],
  [491, 503],
  [491, 507],
  [491, 509],
  [495, 497],
  [495, 501],
  [495, 505]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [497, 501],
  [497, 505],
  [497, 509],
  [499, 505],
  [501, 505],
  [501, 509],
  [503, 505],
  [505, 507],
  [505, 509],
  [354, 364, 366, 370, 372, 378, 380, 382],
  [130, 134, 140, 148, 152, 156],
  [418, 422, 436, 440, 444, 446],
  [486, 490, 494, 500, 504, 508],
  [38, 46, 50, 96, 98, 106, 108, 112, 118, 122, 124, 126],
  [32, 38, 42, 48, 56, 62],
  [38, 46, 50, 54, 96, 98, 106, 108, 112, 122, 124, 126],
  [96, 100, 106, 112, 118],
  [38, 40, 44, 46, 50, 54, 58, 62, 490, 496, 504, 508],
  [96, 98, 106, 108, 110, 116, 118, 122, 124, 126, 336, 338],
  [320, 330, 336, 342, 344, 350]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [96, 98, 106, 108, 112, 116, 122, 124, 126, 334, 338, 342],
  [440, 446, 484, 486, 488, 494, 496, 498, 500, 502, 506, 508],
  [100, 118, 122, 416, 418, 422, 430, 432, 434, 436, 444, 446],
  [418, 422, 436, 440, 444],
  [418, 422, 432, 436, 440, 446],
  [486, 490, 496, 500, 504, 508],
  [320, 330, 336, 344, 350],
  [354, 364, 372, 376, 378, 380],
  [128, 130, 132, 134, 140, 142, 144, 146, 148, 150, 156, 158],
  [32, 42, 48, 54, 56, 354, 364, 366, 370, 378, 380, 382],
  [486, 490, 496, 500, 504],
  [354, 366, 370, 372, 378, 382, 416, 420, 432, 438, 440, 444],
  [32, 38, 42, 48, 56],
  [128, 132, 140, 142, 146, 150, 158, 354, 368, 372, 376, 380],
  [128, 132, 142, 144, 146, 150, 156, 354, 364, 372, 376, 382],
  [40, 46, 50, 54, 128, 130, 134, 140, 144, 152, 156, 158],
  [40, 44, 48, 50, 54, 58, 62, 486, 490, 494, 504, 508],
  [364, 372, 376, 378, 382, 484, 490, 494, 496, 498, 502, 508],
  [109],
  [39, 48, 32, 42, 354, 364, 366, 370, 378, 380, 382]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [505, 506, 484, 446, 494, 496, 498, 500, 502, 440, 508],
  [505, 500, 446, 494, 496, 498, 484, 502, 440, 508],
  [447],
  [118, 100, 418, 422, 416, 430, 432, 434, 436, 444],
  [119, 46, 54, 38, 50],
  [47],
  [96, 106, 38, 118, 112, 50, 122],
  [422, 418, 100, 118, 436, 444],
  [505, 440],
  [496, 508, 440, 44, 50, 40, 38, 62, 58, 54],
  [508, 440, 44, 50, 40, 38, 62, 58, 54],
  [509],
  [45],
  [59],
  [49],
  [118, 50, 38, 418, 422, 436, 444],
  [55],
  [441, 118, 100],
  [41],
  [63]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [50, 38],
  [38],
  [338, 106, 112, 116, 96, 124, 126, 98, 122, 110, 118],
  [339],
  [129],
  [148, 140, 130, 134, 156],
  [140, 156, 130, 134],
  [377],
  [373],
  [141, 354, 382, 364],
  [133],
  [135, 382, 364, 354],
  [382, 364, 156, 354, 140],
  [364, 354, 156, 140],
  [131, 380, 354, 368],
  [354, 140, 156],
  [494, 490, 378, 364, 382, 496, 504],
  [490, 496, 504, 378, 364, 382],
  [496, 440, 378, 364, 382],
  [440, 378, 364, 382]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [497],
  [140, 354, 368, 380],
  [118, 441],
  [335],
  [343],
  [437, 354, 378, 382, 366, 370],
  [423, 354, 378, 382, 366, 370],
  [440, 420, 378, 382, 366, 354, 370, 444],
  [378, 382, 420, 440, 354, 444],
  [382, 354, 420, 440, 444],
  [354, 420, 440, 444],
  [355, 440],
  [444, 422, 440, 436],
  [378, 382, 440],
  [382, 440],
  [440],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 13),
  (1, 1, 0, 15),
  (1, 1, 3, 4),
  (1, 1, 3, 5),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 3, 13),
  (1, 1, 3, 15),
  (1, 1, 4, 5),
  (1, 1, 4, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 4, 12),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 9),
  (1, 1, 5, 11),
  (1, 1, 5, 13),
  (1, 1, 5, 15),
  (1, 1, 6, 8),
  (1, 1, 6, 12),
  (1, 1, 7, 8),
  (1, 1, 7, 12),
  (1, 1, 8, 9),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 8, 15),
  (1, 1, 9, 12),
  (1, 1, 11, 12),
  (1, 1, 12, 13),
  (1, 1, 12, 15),
  (1, 3, 0, 2)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 0, 6),
  (1, 3, 0, 11),
  (1, 3, 0, 13),
  (1, 3, 1, 2),
  (1, 3, 1, 11),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 2, 15),
  (1, 3, 5, 6),
  (1, 3, 5, 11),
  (1, 3, 5, 13),
  (1, 3, 6, 8),
  (1, 3, 6, 11),
  (1, 3, 8, 11),
  (1, 3, 8, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 10, 11),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 11, 15),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 10),
  (1, 4, 0, 12),
  (1, 4, 0, 14),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 15),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 2, 14),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 6, 7),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 14),
  (1, 4, 7, 12),
  (1, 4, 7, 14),
  (1, 4, 8, 10),
  (1, 4, 8, 12),
  (1, 4, 9, 12),
  (1, 4, 9, 14),
  (1, 4, 10, 12),
  (1, 4, 10, 15)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 11, 12),
  (1, 4, 11, 14),
  (1, 4, 12, 15),
  (1, 4, 14, 15),
  (1, 10, 0, 7),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 5, 7),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 15),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 15),
  (1, 10, 11, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 10, 11, 15),
  (1, 11, 1, 6),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 1, 15),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 6, 14),
  (1, 11, 6, 15),
  (1, 11, 7, 10),
  (1, 11, 7, 12),
  (1, 11, 8, 13),
  (1, 11, 9, 10),
  (1, 11, 9, 12),
  (1, 11, 10, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 11, 10, 15),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 11, 12, 15),
  (1, 11, 13, 14),
  (1, 11, 13, 15),
  (1, 11, 14, 15),
  (1, 13, 0, 1),
  (1, 13, 0, 3),
  (1, 13, 0, 10),
  (1, 13, 0, 12),
  (1, 13, 1, 2),
  (1, 13, 1, 8),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 1, 14),
  (1, 13, 1, 15),
  (1, 13, 2, 3)
]

def keysAtPart8 : Array (Key) := #[
  (1, 13, 2, 10),
  (1, 13, 3, 8),
  (1, 13, 3, 11),
  (1, 13, 3, 12),
  (1, 13, 3, 14),
  (1, 13, 3, 15),
  (1, 13, 7, 12),
  (1, 13, 8, 10),
  (1, 13, 8, 12),
  (1, 13, 8, 14),
  (1, 13, 9, 12),
  (1, 13, 10, 11),
  (1, 13, 10, 12),
  (1, 13, 10, 14),
  (1, 13, 10, 15),
  (1, 13, 12, 14),
  (1, 13, 12, 15),
  (1, 13, 14, 15),
  (1, 15, 2, 3),
  (1, 15, 2, 5)
]

def keysAtPart9 : Array (Key) := #[
  (1, 15, 2, 12),
  (1, 15, 3, 5),
  (1, 15, 3, 7),
  (1, 15, 3, 8),
  (1, 15, 3, 9),
  (1, 15, 3, 11),
  (1, 15, 3, 12),
  (1, 15, 3, 14),
  (1, 15, 4, 5),
  (1, 15, 4, 12),
  (1, 15, 5, 7),
  (1, 15, 5, 8),
  (1, 15, 5, 9),
  (1, 15, 5, 10),
  (1, 15, 5, 11),
  (1, 15, 5, 13),
  (1, 15, 5, 14),
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 7, 12)
]

def keysAtPart10 : Array (Key) := #[
  (1, 15, 8, 10),
  (1, 15, 8, 12),
  (1, 15, 8, 14),
  (1, 15, 9, 12),
  (1, 15, 10, 12),
  (1, 15, 10, 14),
  (1, 15, 11, 12),
  (1, 15, 12, 13),
  (1, 15, 12, 14),
  (2, 59098, 0, 0),
  (2, 35733, 0, 0),
  (2, 11157, 0, 0),
  (2, 43860, 0, 0),
  (2, 1676, 0, 0),
  (2, 27346, 0, 0),
  (2, 3724, 0, 0),
  (2, 59082, 0, 0),
  (2, 44764, 0, 0),
  (2, 780, 0, 0),
  (2, 26322, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 2700, 0, 0),
  (2, 28575, 0, 0),
  (2, 51179, 0, 0),
  (2, 43925, 0, 0),
  (2, 27285, 0, 0),
  (2, 43732, 0, 0),
  (2, 28370, 0, 0),
  (2, 35749, 0, 0),
  (2, 61423, 0, 0),
  (2, 58074, 0, 0),
  (2, 60116, 0, 0),
  (2, 42650, 0, 0),
  (2, 60114, 0, 0),
  (2, 43749, 0, 0),
  (2, 27557, 0, 0),
  (2, 3732, 0, 0),
  (2, 44884, 0, 0),
  (2, 19367, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(40, 97), (46, 101), (53, 107), (56, 113), (57, 119), (216, 0)],
  [(14, 55), (15, 57), (229, 0)],
  [(186, 487), (189, 489), (221, 0)],
  [(207, 507), (240, 0)],
  [(158, 419), (165, 423), (174, 437), (176, 441), (177, 445), (223, 0)],
  [(242, 447), (222, 122), (42, 97), (55, 107), (59, 113), (216, 0)],
  [(238, 109), (41, 97), (44, 99), (54, 107), (58, 113), (61, 123), (62, 125), (63, 127), (215, 0)],
  [(3, 33), (11, 39), (22, 43), (29, 49), (30, 57), (232, 0)],
  [(238, 109), (245, 47), (216, 100), (43, 99), (51, 125), (52, 127), (213, 0)],
  [(223, 440), (152, 417), (166, 431), (168, 433), (170, 435), (243, 0)],
  [(242, 447), (180, 485), (199, 495), (201, 497), (203, 499), (204, 501), (206, 503), (208, 509), (241, 0)],
  [(242, 447), (245, 47), (248, 505), (217, 490), (179, 485), (181, 487), (188, 489), (190, 495), (192, 499), (193, 501), (194, 503), (195, 507), (221, 0)],
  [(248, 505), (249, 496), (183, 487), (191, 491), (197, 495), (200, 501), (212, 0)],
  [(187, 487), (196, 491), (202, 497), (205, 501), (208, 505), (230, 0)],
  [(2, 33), (10, 39), (21, 43), (27, 49), (28, 57), (232, 0)],
  [(6, 33), (16, 39), (25, 43), (33, 49), (37, 57), (232, 0)],
  [(245, 47), (251, 509), (252, 45), (253, 59), (12, 39), (19, 41), (31, 51), (32, 55), (34, 63), (244, 119), (250, 440), (152, 417), (156, 419), (163, 423), (166, 431), (168, 433), (170, 435), (172, 437), (175, 445), (243, 100), (39, 97), (45, 107), (48, 113), (50, 123), (246, 0)],
  [(247, 100), (39, 97), (45, 107), (48, 113), (50, 123), (246, 0)],
  [(254, 49), (5, 33), (14, 39), (24, 43), (36, 57), (232, 0)],
  [(152, 417), (156, 419), (163, 423), (166, 431), (168, 433), (170, 435), (172, 437), (175, 445), (243, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(254, 49), (1, 33), (8, 39), (18, 43), (20, 57), (232, 0)],
  [(254, 49), (7, 33), (17, 39), (26, 43), (38, 57), (232, 0)],
  [(245, 47), (251, 509), (252, 45), (253, 59), (256, 55), (258, 41), (259, 63), (244, 119), (250, 440), (156, 419), (163, 423), (172, 437), (175, 445), (255, 0)],
  [(254, 49), (259, 63), (260, 50), (4, 33), (23, 43), (35, 57), (214, 0)],
  [(238, 109), (218, 336), (110, 335), (115, 343), (220, 0)],
  [(105, 321), (108, 331), (114, 337), (116, 343), (117, 345), (118, 351), (219, 0)],
  [(64, 131), (65, 135), (66, 141), (67, 149), (68, 153), (69, 157), (210, 0)],
  [(264, 129), (210, 152), (79, 133), (92, 143), (95, 145), (96, 147), (100, 151), (102, 159), (228, 0)],
  [(245, 47), (256, 55), (258, 41), (261, 38), (264, 129), (265, 148), (13, 51), (94, 145), (98, 153), (99, 159), (235, 0)],
  [(123, 355), (130, 365), (135, 367), (138, 371), (139, 373), (143, 379), (144, 381), (145, 383), (209, 0)],
  [(254, 49), (261, 38), (122, 355), (129, 365), (134, 367), (137, 371), (140, 379), (141, 381), (142, 383), (0, 33), (9, 43), (239, 0)],
  [(264, 129), (267, 377), (268, 373), (78, 133), (87, 143), (88, 145), (89, 147), (90, 151), (91, 157), (234, 0)],
  [(70, 131), (77, 135), (78, 141), (80, 157), (266, 0)],
  [(264, 129), (267, 377), (268, 373), (270, 133), (81, 143), (82, 145), (83, 147), (84, 151), (85, 157), (234, 0)],
  [(264, 129), (267, 377), (268, 373), (270, 133), (271, 135), (266, 130), (72, 143), (73, 145), (74, 147), (75, 151), (234, 0)],
  [(267, 377), (268, 373), (272, 382), (147, 379), (148, 381), (227, 0)],
  [(264, 129), (267, 377), (268, 373), (270, 133), (71, 141), (72, 143), (74, 147), (75, 151), (76, 159), (233, 0)],
  [(264, 129), (267, 377), (268, 373), (270, 133), (273, 364), (127, 369), (132, 381), (274, 131), (266, 134), (81, 143), (83, 147), (84, 151), (86, 159), (233, 0)],
  [(251, 509), (252, 45), (253, 59), (254, 49), (256, 55), (258, 41), (259, 63), (261, 38), (267, 377), (268, 373), (13, 51), (236, 486), (178, 485), (184, 499), (185, 503), (237, 0)],
  [(251, 509), (276, 494), (182, 487), (198, 501), (225, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(242, 447), (251, 509), (248, 505), (277, 490), (179, 485), (181, 487), (188, 489), (190, 495), (192, 499), (193, 501), (194, 503), (195, 507), (221, 0)],
  [(251, 509), (252, 45), (253, 59), (254, 49), (256, 55), (258, 41), (259, 63), (261, 38), (248, 505), (278, 496), (13, 51), (183, 487), (191, 491), (197, 495), (236, 0)],
  [(251, 509), (183, 487), (191, 491), (197, 495), (200, 501), (201, 505), (212, 0)],
  [(264, 129), (267, 377), (268, 373), (270, 133), (275, 156), (93, 143), (97, 147), (101, 151), (103, 159), (233, 0)],
  [(263, 339), (257, 100), (39, 97), (43, 99), (45, 107), (47, 111), (48, 113), (49, 117), (50, 123), (51, 125), (52, 127), (262, 0)],
  [(104, 321), (107, 331), (110, 337), (111, 343), (112, 345), (113, 351), (219, 0)],
  [(106, 321), (109, 331), (115, 337), (119, 345), (120, 351), (226, 0)],
  [(268, 373), (151, 417), (160, 421), (167, 433), (171, 439), (172, 441), (173, 445), (231, 0)],
  [(268, 373), (150, 417), (159, 421), (161, 433), (162, 439), (163, 441), (164, 445), (231, 0)],
  [(242, 447), (268, 373), (285, 437), (286, 423), (211, 418), (149, 417), (154, 433), (155, 439), (231, 0)],
  [(279, 364), (126, 367), (128, 371), (287, 0)],
  [(288, 378), (131, 365), (136, 369), (146, 381), (269, 141), (281, 0)],
  [(267, 377), (268, 373), (289, 382), (133, 365), (147, 379), (148, 381), (227, 0)],
  [(280, 497), (121, 365), (124, 379), (125, 383), (278, 0)],
  [(291, 355), (223, 418), (290, 420), (153, 0)],
  [(242, 447), (279, 364), (291, 355), (126, 367), (128, 371), (285, 437), (286, 423), (292, 444), (157, 419), (169, 433), (224, 0)],
  [(291, 355), (293, 378), (131, 365), (136, 369), (146, 381), (269, 141), (281, 0)],
  [(267, 377), (268, 373), (291, 355), (294, 382), (133, 365), (147, 379), (148, 381), (227, 0)],
  [(238, 109), (263, 339), (283, 335), (284, 343), (295, 440), (282, 118), (41, 97), (44, 99), (54, 107), (58, 113), (60, 117), (61, 123), (62, 125), (63, 127), (220, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 258 then hintsAtPart0[i-238]?.getD [] else (if i < 278 then hintsAtPart1[i-258]?.getD [] else hintsAtPart2[i-278]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (238+i)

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
theorem allSeedsChunk224 : (List.range' 224 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 238) : testSeed i = true := by
  have partition : List.range 238 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 14) := by decide +kernel
  have all : (List.range 238).all testSeed = true := by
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
theorem allRupChunk36 : (List.range' 36 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk48 : (List.range' 48 11).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 59) : testRup i = true := by
  have partition : List.range 59 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 11) := by decide +kernel
  have all : (List.range 59).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 238 296 allSeeds
  · intro j lo hi
    have check := allRup (j-238) (by omega)
    have e : 238+(j-238) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30173_aux

theorem PEqualNP.Outside.L_lib_30173 :
    let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 12], [5, 13], [0, 6], [14, 15], [1, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [0, 1, 15], [0, 1]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30173_aux.verified M hM
