import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29067_aux
def base : List (List ℕ) := [[7, 8, 9], [2, 10], [11, 12], [13, 14], [5, 6], [6, 15], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4, 12], [3, 4], [4, 5, 14], [4, 5], [0, 6]]
def n : ℕ := 16
def s : ℕ := 0
def t : ℕ := 14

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
  [33, 41],
  [33, 47],
  [33, 51],
  [33, 57],
  [33, 61],
  [39, 41],
  [39, 47],
  [39, 51],
  [39, 57],
  [39, 61],
  [41, 43],
  [41, 51],
  [41, 55],
  [41, 59],
  [41, 63],
  [43, 47],
  [43, 51],
  [43, 57],
  [43, 61],
  [47, 51]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [47, 55],
  [47, 59],
  [47, 63],
  [51, 55],
  [51, 57],
  [51, 59],
  [51, 61],
  [51, 63],
  [55, 57],
  [55, 61],
  [57, 59],
  [57, 63],
  [59, 61],
  [61, 63],
  [129, 131],
  [129, 135],
  [129, 143],
  [129, 145],
  [129, 149],
  [129, 153]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [129, 155],
  [129, 157],
  [131, 135],
  [131, 147],
  [131, 149],
  [131, 153],
  [131, 155],
  [131, 157],
  [131, 159],
  [135, 147],
  [135, 149],
  [135, 155],
  [135, 159],
  [143, 147],
  [143, 159],
  [145, 147],
  [145, 149],
  [145, 159],
  [147, 149],
  [147, 153]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [147, 155],
  [147, 157],
  [149, 151],
  [149, 155],
  [149, 157],
  [149, 159],
  [153, 155],
  [153, 159],
  [155, 157],
  [155, 159],
  [157, 159],
  [197, 199],
  [197, 203],
  [197, 213],
  [197, 219],
  [197, 223],
  [199, 201],
  [199, 207],
  [199, 209],
  [199, 211]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [199, 215],
  [199, 223],
  [201, 203],
  [201, 211],
  [201, 213],
  [201, 219],
  [201, 223],
  [203, 207],
  [203, 209],
  [203, 211],
  [203, 215],
  [203, 217],
  [207, 213],
  [207, 219],
  [207, 223],
  [209, 211],
  [209, 213],
  [209, 219],
  [209, 223],
  [211, 213]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [211, 219],
  [211, 223],
  [213, 215],
  [213, 223],
  [215, 219],
  [215, 223],
  [217, 223],
  [219, 223],
  [321, 329],
  [321, 335],
  [321, 337],
  [321, 343],
  [321, 345],
  [321, 349],
  [329, 331],
  [329, 337],
  [329, 343],
  [329, 347],
  [329, 351],
  [331, 335]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [331, 337],
  [331, 343],
  [331, 345],
  [331, 349],
  [335, 337],
  [335, 343],
  [335, 347],
  [335, 351],
  [337, 339],
  [337, 345],
  [337, 347],
  [337, 349],
  [337, 351],
  [339, 343],
  [343, 345],
  [343, 347],
  [343, 349],
  [343, 351],
  [345, 347],
  [345, 351]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [347, 349],
  [349, 351],
  [198, 202, 210, 212, 218, 222],
  [130, 134, 142, 144, 148, 152, 154, 156],
  [134, 148, 152, 154, 156, 196, 200, 206, 208, 210, 214, 222],
  [128, 130, 146, 148, 154, 158, 328, 334, 336, 342, 344, 348],
  [40, 46, 50, 56, 60, 128, 130, 134, 144, 150, 154, 158],
  [32, 38, 42, 50, 54, 58, 62],
  [320, 330, 336, 342, 346, 350],
  [320, 330, 338, 344, 346, 350],
  [130, 134, 148, 152, 156, 158],
  [32, 38, 42, 46, 54, 58, 62],
  [198, 202, 208, 212, 218, 222],
  [156, 158, 196, 198, 200, 206, 208, 210, 212, 214, 216, 218],
  [41],
  [149, 60, 50, 46, 56],
  [349],
  [351, 154, 128, 158, 130, 146, 148],
  [345],
  [147]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [329],
  [335],
  [129],
  [159],
  [343],
  [130, 154, 148],
  [222, 200, 148, 154, 206, 208, 214, 210],
  [200, 214, 208, 210, 206, 148, 154],
  [201],
  [218, 212, 198, 210, 156, 222],
  [219, 148, 154],
  [209, 156],
  [199, 148, 154],
  [213, 148, 154],
  [210, 156, 218, 198, 212],
  [148, 154],
  [157],
  [148],
  [56, 60, 50],
  [57]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [43],
  [61],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 7),
  (1, 1, 0, 9),
  (1, 1, 0, 12),
  (1, 1, 0, 14),
  (1, 1, 3, 4),
  (1, 1, 3, 7),
  (1, 1, 3, 9),
  (1, 1, 3, 12),
  (1, 1, 3, 14),
  (1, 1, 4, 5),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 13),
  (1, 1, 4, 15),
  (1, 1, 5, 7),
  (1, 1, 5, 9),
  (1, 1, 5, 12),
  (1, 1, 5, 14),
  (1, 1, 7, 9)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 7, 11),
  (1, 1, 7, 13),
  (1, 1, 7, 15),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 11, 12),
  (1, 1, 11, 14),
  (1, 1, 12, 13),
  (1, 1, 12, 15),
  (1, 1, 13, 14),
  (1, 1, 14, 15),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 12)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 1, 3),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 1, 15),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 13),
  (1, 4, 3, 15),
  (1, 4, 7, 9),
  (1, 4, 7, 15),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 15),
  (1, 4, 9, 10),
  (1, 4, 9, 12)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 9, 13),
  (1, 4, 9, 14),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 10, 15),
  (1, 4, 12, 13),
  (1, 4, 12, 15),
  (1, 4, 13, 14),
  (1, 4, 13, 15),
  (1, 4, 14, 15),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 10),
  (1, 6, 2, 13),
  (1, 6, 2, 15),
  (1, 6, 3, 4),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 6, 3, 11),
  (1, 6, 3, 15),
  (1, 6, 4, 5),
  (1, 6, 4, 9),
  (1, 6, 4, 10),
  (1, 6, 4, 13),
  (1, 6, 4, 15),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 7, 10),
  (1, 6, 7, 13),
  (1, 6, 7, 15),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 13),
  (1, 6, 8, 15),
  (1, 6, 9, 10)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 9, 13),
  (1, 6, 9, 15),
  (1, 6, 10, 11),
  (1, 6, 10, 15),
  (1, 6, 11, 13),
  (1, 6, 11, 15),
  (1, 6, 12, 15),
  (1, 6, 13, 15),
  (1, 10, 0, 4),
  (1, 10, 0, 7),
  (1, 10, 0, 8),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 14),
  (1, 10, 4, 5),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 4, 13),
  (1, 10, 4, 15),
  (1, 10, 5, 7)
]

def keysAtPart6 : Array (Key) := #[
  (1, 10, 5, 8),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 14),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 13),
  (1, 10, 7, 15),
  (1, 10, 8, 9),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 8, 15),
  (1, 10, 9, 11),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 11, 15),
  (1, 10, 12, 13),
  (1, 10, 12, 15)
]

def keysAtPart7 : Array (Key) := #[
  (1, 10, 13, 14),
  (1, 10, 14, 15),
  (2, 42539, 0, 0),
  (2, 35349, 0, 0),
  (2, 35735, 0, 0),
  (2, 42595, 0, 0),
  (2, 43371, 0, 0),
  (2, 44589, 0, 0),
  (2, 43309, 0, 0),
  (2, 45613, 0, 0),
  (2, 11157, 0, 0),
  (2, 44205, 0, 0),
  (2, 42283, 0, 0),
  (2, 16287, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(0, 33), (5, 39), (10, 43), (11, 51), (12, 55), (13, 59), (14, 63), (147, 0)],
  [(154, 41), (38, 129), (44, 131), (50, 135), (56, 145), (62, 151), (63, 155), (65, 159), (146, 0)],
  [(113, 321), (123, 331), (131, 337), (136, 343), (140, 347), (141, 351), (148, 0)],
  [(156, 349), (118, 329), (127, 335), (132, 337), (137, 343), (139, 345), (145, 0)],
  [(112, 321), (122, 331), (129, 337), (134, 343), (138, 347), (139, 351), (148, 0)],
  [(43, 131), (49, 135), (53, 143), (55, 145), (58, 149), (59, 153), (60, 155), (61, 157), (143, 0)],
  [(108, 321), (114, 331), (115, 337), (116, 343), (117, 347), (118, 351), (148, 0)],
  [(109, 321), (119, 331), (124, 337), (125, 343), (126, 347), (127, 351), (148, 0)],
  [(34, 131), (35, 135), (36, 143), (37, 145), (38, 149), (39, 153), (40, 155), (41, 157), (143, 0)],
  [(48, 131), (52, 135), (54, 143), (57, 145), (65, 149), (67, 153), (69, 155), (70, 157), (143, 0)],
  [(158, 345), (111, 321), (121, 331), (133, 339), (135, 347), (137, 351), (149, 0)],
  [(156, 349), (158, 345), (159, 147), (160, 329), (161, 335), (162, 129), (163, 159), (164, 343), (157, 351), (145, 336), (110, 321), (120, 331), (128, 339), (130, 347), (149, 0)],
  [(165, 130), (42, 135), (45, 153), (47, 157), (144, 196), (71, 199), (72, 203), (73, 213), (74, 219), (142, 0)],
  [(163, 159), (165, 130), (166, 222), (47, 157), (75, 197), (81, 199), (103, 213), (106, 217), (107, 219), (153, 0)],
  [(76, 199), (82, 203), (83, 211), (84, 213), (85, 219), (86, 223), (142, 0)],
  [(163, 159), (168, 201), (142, 202), (72, 197), (87, 207), (88, 209), (90, 215), (91, 217), (153, 0)],
  [(168, 201), (93, 207), (97, 209), (100, 211), (104, 215), (167, 0)],
  [(78, 199), (88, 203), (95, 211), (96, 213), (97, 219), (98, 223), (142, 0)],
  [(168, 201), (77, 207), (78, 209), (79, 211), (80, 215), (167, 0)],
  [(168, 201), (92, 207), (96, 209), (99, 211), (102, 215), (167, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(163, 159), (168, 201), (171, 209), (169, 222), (75, 197), (94, 207), (105, 215), (106, 217), (153, 0)],
  [(165, 130), (170, 219), (172, 199), (173, 213), (47, 157), (171, 209), (174, 210), (89, 203), (101, 223), (152, 0)],
  [(47, 131), (64, 149), (68, 155), (165, 0)],
  [(163, 159), (176, 157), (175, 154), (46, 131), (51, 135), (66, 153), (150, 0)],
  [(177, 148), (155, 46), (1, 33), (6, 39), (15, 43), (20, 55), (21, 59), (22, 63), (147, 0)],
  [(3, 33), (8, 39), (17, 43), (24, 51), (28, 55), (30, 59), (31, 63), (147, 0)],
  [(177, 148), (179, 57), (15, 47), (16, 51), (18, 61), (155, 0)],
  [(180, 43), (4, 33), (9, 39), (26, 51), (29, 55), (32, 59), (33, 63), (147, 0)],
  [(179, 57), (180, 43), (181, 61), (178, 50), (2, 33), (7, 39), (19, 47), (23, 55), (25, 59), (27, 63), (151, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 174 then hintsAtPart0[i-154]?.getD [] else hintsAtPart1[i-174]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (154+i)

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
theorem allSeedsChunk144 : (List.range' 144 10).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 154) : testSeed i = true := by
  have partition : List.range 154 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 10) := by decide +kernel
  have all : (List.range 154).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 29) : testRup i = true := by
  have partition : List.range 29 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 5) := by decide +kernel
  have all : (List.range 29).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 154 182 allSeeds
  · intro j lo hi
    have check := allRup (j-154) (by omega)
    have e : 154+(j-154) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29067_aux

theorem PEqualNP.Outside.L_lib_29067 :
    let N : List (List ℕ) := [[7, 8, 9], [2, 10], [11, 12], [13, 14], [5, 6], [6, 15], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4, 12], [3, 4], [4, 5, 14], [4, 5], [0, 6]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29067_aux.verified M hM
