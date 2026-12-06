import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29750_aux
def base : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [12, 13], [5, 15], [0, 6], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5, 13, 14], [4, 5, 14], [4, 5], [5, 6]]
def n : ℕ := 16
def s : ℕ := 2
def t : ℕ := 5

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
  [33, 49],
  [33, 51],
  [33, 55],
  [33, 57],
  [33, 63],
  [39, 41],
  [39, 45],
  [39, 47],
  [39, 49],
  [39, 55],
  [39, 59],
  [39, 61],
  [39, 63],
  [41, 47],
  [41, 49],
  [41, 51],
  [41, 57]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [41, 59],
  [41, 61],
  [45, 47],
  [45, 49],
  [45, 51],
  [45, 57],
  [45, 59],
  [45, 61],
  [47, 49],
  [47, 51],
  [47, 55],
  [47, 57],
  [47, 59],
  [47, 63],
  [49, 51],
  [49, 55],
  [49, 59],
  [49, 61],
  [49, 63],
  [51, 55]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [51, 59],
  [51, 61],
  [51, 63],
  [55, 57],
  [55, 59],
  [55, 61],
  [57, 59],
  [57, 61],
  [57, 63],
  [59, 63],
  [61, 63],
  [129, 131],
  [129, 135],
  [129, 141],
  [129, 143],
  [129, 149],
  [129, 153],
  [129, 155],
  [129, 157],
  [131, 135]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [131, 147],
  [131, 153],
  [131, 155],
  [131, 157],
  [135, 141],
  [135, 143],
  [135, 145],
  [135, 147],
  [135, 151],
  [135, 153],
  [135, 155],
  [135, 157],
  [141, 143],
  [141, 147],
  [141, 151],
  [141, 153],
  [141, 155],
  [141, 157],
  [143, 145],
  [143, 147]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [143, 149],
  [143, 153],
  [143, 155],
  [143, 157],
  [147, 149],
  [149, 151],
  [149, 153],
  [149, 155],
  [149, 157],
  [153, 155],
  [153, 157],
  [155, 157],
  [197, 199],
  [197, 203],
  [197, 213],
  [199, 201],
  [199, 203],
  [199, 207],
  [199, 209],
  [199, 211]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [199, 213],
  [199, 215],
  [199, 217],
  [199, 219],
  [199, 221],
  [199, 223],
  [201, 203],
  [201, 213],
  [203, 207],
  [203, 209],
  [203, 211],
  [203, 213],
  [203, 215],
  [203, 217],
  [203, 219],
  [203, 221],
  [203, 223],
  [207, 209],
  [207, 213],
  [207, 217]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [207, 219],
  [207, 221],
  [209, 213],
  [209, 219],
  [211, 213],
  [213, 215],
  [213, 217],
  [213, 219],
  [213, 221],
  [213, 223],
  [217, 219],
  [219, 221],
  [295, 297],
  [295, 301],
  [295, 303],
  [295, 305],
  [295, 311],
  [295, 319],
  [297, 301],
  [297, 303]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [297, 305],
  [297, 309],
  [297, 311],
  [297, 313],
  [297, 315],
  [297, 317],
  [297, 319],
  [301, 303],
  [301, 309],
  [301, 311],
  [301, 313],
  [301, 319],
  [303, 305],
  [303, 309],
  [303, 311],
  [303, 313],
  [303, 317],
  [303, 319],
  [305, 311],
  [305, 319]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [309, 311],
  [309, 319],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [313, 319],
  [317, 319],
  [321, 323],
  [321, 329],
  [321, 333],
  [321, 343],
  [321, 345],
  [321, 347],
  [321, 351],
  [323, 335],
  [323, 337],
  [323, 339],
  [323, 343],
  [323, 345]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [323, 347],
  [323, 349],
  [329, 335],
  [329, 337],
  [329, 339],
  [329, 343],
  [329, 345],
  [329, 347],
  [329, 349],
  [333, 335],
  [333, 337],
  [333, 339],
  [333, 343],
  [333, 345],
  [333, 347],
  [333, 349],
  [335, 337],
  [335, 343],
  [335, 345],
  [335, 351]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [337, 339],
  [337, 343],
  [337, 345],
  [337, 347],
  [337, 349],
  [337, 351],
  [339, 343],
  [339, 345],
  [339, 351],
  [343, 345],
  [343, 347],
  [343, 349],
  [343, 351],
  [345, 347],
  [345, 349],
  [345, 351],
  [347, 351],
  [349, 351],
  [353, 365],
  [353, 369]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [353, 377],
  [355, 357],
  [355, 363],
  [355, 365],
  [355, 367],
  [355, 369],
  [355, 373],
  [355, 377],
  [355, 379],
  [355, 381],
  [355, 383],
  [357, 363],
  [357, 365],
  [357, 369],
  [357, 373],
  [357, 377],
  [357, 379],
  [357, 381],
  [357, 383],
  [363, 367]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [363, 369],
  [365, 367],
  [365, 369],
  [365, 371],
  [365, 373],
  [365, 379],
  [365, 381],
  [365, 383],
  [367, 369],
  [367, 377],
  [367, 379],
  [367, 381],
  [367, 383],
  [369, 371],
  [369, 373],
  [369, 377],
  [369, 379],
  [369, 381],
  [369, 383],
  [371, 377]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [373, 377],
  [373, 383],
  [377, 379],
  [377, 381],
  [377, 383],
  [379, 383],
  [449, 451],
  [449, 461],
  [449, 465],
  [449, 469],
  [449, 471],
  [449, 473],
  [449, 475],
  [449, 479],
  [451, 465],
  [451, 467],
  [451, 471],
  [451, 475],
  [461, 465],
  [461, 467]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [461, 471],
  [461, 475],
  [463, 465],
  [463, 467],
  [463, 471],
  [463, 475],
  [465, 467],
  [465, 469],
  [465, 471],
  [465, 473],
  [465, 475],
  [465, 479],
  [467, 469],
  [467, 471],
  [467, 473],
  [467, 475],
  [467, 479],
  [469, 471],
  [469, 475],
  [471, 473]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [471, 475],
  [471, 479],
  [473, 475],
  [475, 479],
  [481, 483],
  [481, 487],
  [481, 495],
  [481, 501],
  [481, 507],
  [481, 509],
  [483, 487],
  [483, 497],
  [483, 499],
  [483, 505],
  [483, 507],
  [483, 509],
  [487, 495],
  [487, 497],
  [487, 499],
  [487, 501]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [487, 503],
  [487, 505],
  [487, 507],
  [487, 509],
  [495, 497],
  [495, 505],
  [495, 507],
  [495, 509],
  [497, 501],
  [499, 501],
  [501, 503],
  [501, 505],
  [501, 507],
  [501, 509],
  [505, 507],
  [505, 509],
  [130, 134, 140, 142, 148, 152, 154, 156],
  [198, 202, 208, 212, 216, 218, 220],
  [296, 300, 302, 310, 318],
  [354, 362, 364, 368, 372, 376, 378, 380, 382]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [482, 486, 494, 500, 506, 508],
  [38, 40, 44, 48, 50, 54, 56, 62, 202, 206, 218, 220],
  [196, 198, 200, 206, 208, 210, 212, 214, 218, 222, 504, 508],
  [198, 202, 206, 212, 218],
  [480, 482, 486, 494, 500, 504],
  [134, 140, 148, 152, 154, 156, 196, 200, 206, 208, 210, 214],
  [128, 130, 134, 140, 142, 148, 152, 154],
  [128, 130, 134, 140, 142, 148, 152, 156],
  [32, 38, 46, 50, 58, 60, 450, 460, 464, 470, 472, 478],
  [128, 140, 144, 146, 154, 156, 294, 296, 302, 308, 310, 312],
  [128, 134, 142, 146, 152, 154, 156, 296, 300, 304, 308, 310],
  [480, 482, 486, 496, 500, 506, 508],
  [296, 300, 304, 308, 310, 318],
  [294, 300, 302, 308, 312, 316, 318, 448, 464, 466, 470, 474],
  [128, 130, 134, 140, 142, 148, 154, 156],
  [32, 38, 46, 48, 50, 56, 60, 450, 460, 470, 474, 478],
  [320, 334, 336, 338, 342, 346, 348, 450, 460, 468, 472, 478],
  [336, 338, 342, 346, 348, 448, 450, 460, 462, 468, 472, 478],
  [336, 338, 342, 344, 348, 448, 450, 460, 462, 468, 474, 478],
  [294, 296, 300, 304, 312, 318, 322, 328, 332, 336, 344, 350, 354, 356, 364, 368, 376, 382]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [334, 338, 342, 344, 348, 448, 450, 460, 464, 468, 474, 478],
  [198, 202, 206, 212, 216, 220],
  [40, 44, 48, 50, 54, 62, 198, 202, 206, 216, 218, 220],
  [202, 206, 208, 212, 216, 220, 328, 332, 338, 342, 346, 350],
  [196, 200, 206, 208, 210, 214, 218, 222, 486, 500, 504, 508],
  [196, 206, 208, 210, 212, 214, 362, 364, 376, 378, 380, 382],
  [294, 304, 308, 310, 312, 316, 448, 460, 462, 466, 474, 478],
  [336, 338, 344, 348, 448, 450, 460, 462, 468, 470, 474, 478],
  [202, 206, 210, 212, 218, 220, 328, 332, 336, 342, 344, 350],
  [294, 302, 308, 310, 312, 314, 316, 448, 460, 464, 466, 478],
  [40, 44, 48, 54, 62, 198, 202, 206, 210, 216, 218, 220],
  [38, 48, 50, 54, 58, 60, 448, 450, 460, 462, 472, 478],
  [336, 338, 346, 348, 448, 450, 460, 462, 468, 470, 472, 478],
  [320, 328, 336, 338, 346, 348, 350, 352, 356, 368, 370, 378, 380, 382, 482, 494, 500, 502, 504],
  [128, 142, 146, 150, 154, 156, 294, 296, 300, 304, 308, 312, 354, 356, 364, 368, 372, 376],
  [40, 44, 50, 54, 62, 198, 202, 206, 208, 216, 218, 220],
  [320, 334, 336, 338, 344, 348, 450, 460, 468, 470, 474, 478],
  [294, 296, 302, 308, 310, 312, 318, 480, 496, 498, 506, 508],
  [352, 354, 362, 364, 366, 370, 372, 376, 378, 380, 382],
  [294, 296, 302, 308, 314, 316, 318, 354, 356, 366, 372, 378, 380, 382, 480, 496, 498, 502, 504]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [196, 206, 208, 210, 214, 362, 364, 372, 376, 378, 380, 382],
  [209],
  [449, 346, 338, 342, 336, 348, 320, 334],
  [469, 302, 308, 312, 316, 318, 294, 300],
  [465, 468, 338, 342, 346, 348, 320, 334, 336],
  [479, 302, 308, 312, 316, 318, 294, 300],
  [475, 470, 348, 338, 346, 448, 468, 478, 336],
  [470, 316, 348, 338, 346, 448, 308, 312, 336, 318, 294, 300, 302, 464],
  [300, 304, 344, 348, 338, 334, 346, 308, 312, 336, 318, 320, 342, 296],
  [471, 468, 344, 348, 338, 334, 448, 342, 464, 478],
  [509],
  [486, 500, 494, 482, 480],
  [487, 480, 294, 312, 318, 302, 310, 296, 308],
  [483, 506, 294, 312, 318, 302, 310, 296, 480, 308],
  [496, 506, 480, 308, 294, 312, 318, 302, 310, 296],
  [506, 480, 308, 294, 312, 318, 302, 310, 296],
  [480, 318, 294, 312, 308, 302, 310, 296],
  [481],
  [461, 448, 300, 312, 308, 316, 294, 474, 302, 464, 318],
  [345, 460, 450, 462, 472, 448, 468, 478, 470]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [348, 338, 450, 344, 460, 448, 468, 464, 478, 474, 470, 462],
  [212, 202, 350, 206, 218, 332, 336, 342, 344, 328],
  [51, 40, 54, 44, 198, 202, 206, 210, 216, 218, 220],
  [40, 58, 32, 450, 460, 464, 470, 472, 478, 44, 54, 198, 202, 206, 216, 218, 220, 210],
  [58, 44, 32, 460, 464, 470, 472, 478, 450, 54, 198, 202, 206, 216, 218, 220, 210],
  [44, 54, 198, 202, 206, 216, 218, 220, 32, 460, 464, 470, 472, 478, 450, 210],
  [45, 450, 478, 460, 470, 474],
  [55, 450, 474, 478, 460, 470],
  [60, 38, 48, 50, 32, 450, 460, 470, 474, 478, 448, 462, 472],
  [198, 218, 44, 51, 206, 202, 54],
  [349, 342, 206, 218, 212, 336, 202, 344],
  [342, 336, 206, 218, 212, 202, 344, 460, 450, 448, 468, 478, 470, 474, 462],
  [202, 218, 51, 206, 44, 54, 342, 350, 336, 332, 344, 328],
  [207],
  [297, 318, 308, 312, 469, 294, 302],
  [295, 312, 346, 344, 348, 334, 308, 338, 336, 320, 342],
  [309],
  [451, 448, 316, 336, 338, 346, 348, 312, 294, 300, 302, 318],
  [218, 202, 54, 50, 44, 460, 464, 470, 472, 478, 450, 332, 350, 342, 336, 344, 328],
  [203, 504]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [321, 350, 216, 202, 220, 342, 338, 346, 212],
  [347, 218, 212, 202, 342, 336, 344],
  [335, 350, 218, 202, 342, 336, 344, 212],
  [329, 334, 312, 344, 348, 346, 304, 336, 300, 318, 342, 296],
  [350, 218, 312, 344, 304, 336, 300, 342, 296, 212, 318, 202],
  [218, 342, 312, 344, 304, 336, 300, 318, 296, 212, 202],
  [219],
  [296, 300, 294, 312, 342, 344, 336, 318, 212, 202],
  [300, 312, 336, 346, 338, 318, 344, 334, 342, 320, 212, 202],
  [312, 318, 336, 346, 338, 344, 334, 342, 320, 212, 202],
  [318, 338, 346, 336, 344, 334, 342, 320, 212, 202],
  [33, 220, 202],
  [155, 130, 140, 142, 128, 152, 156],
  [135, 154, 128, 296, 156, 294, 140, 302, 310, 312],
  [131, 152, 128, 142, 156, 296, 300, 304, 310],
  [129, 196, 200, 210, 214],
  [153],
  [319, 310, 140, 142, 128, 154, 134, 296, 156],
  [301],
  [318, 310, 296]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [140, 128, 154, 156, 296, 310],
  [128, 156, 154, 296, 310],
  [156, 310, 296, 154],
  [157],
  [342, 336, 202, 318, 304, 212, 312, 296],
  [449, 320, 336, 344, 348, 334, 338],
  [470, 336, 344, 348, 334, 338, 320, 346, 318, 312, 294, 302, 316],
  [471, 342, 344, 348, 334, 338],
  [460, 450, 50, 38, 60, 58, 54, 48, 448, 478, 32, 46, 56, 470],
  [461, 318, 312, 294, 316, 302],
  [505],
  [464, 342, 470, 460, 478, 450, 474, 338, 448, 318, 312, 294, 316, 302],
  [199, 342, 338, 448, 344, 460, 462, 468, 478, 470, 450, 474],
  [61, 198],
  [48, 198, 474, 462, 470, 450, 478, 448, 460, 472],
  [342, 450, 470, 474, 478, 448, 460, 338, 318, 312, 294, 316, 302],
  [343, 316, 338, 318, 312, 294, 302, 470],
  [316, 338, 448, 312, 294, 302, 470, 474, 478, 460, 318],
  [317],
  [295]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [303],
  [49, 464, 472, 478, 460, 470, 450],
  [221],
  [59, 216],
  [198, 38, 48, 50, 464, 472, 450, 470, 460, 478],
  [47, 216],
  [342, 296, 216, 318, 212],
  [343, 312, 318, 470],
  [350, 328, 342, 336, 338, 212, 346, 216, 318],
  [351, 212, 318],
  [346, 336, 342, 318, 338, 212, 320, 216],
  [336, 320, 342, 318, 338, 212, 216],
  [337, 212, 216],
  [338, 216, 342, 212, 318],
  [217],
  [339, 212],
  [155],
  [319],
  [369, 212],
  [379, 296, 328, 344, 322, 332, 350, 336]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [357, 212],
  [355, 212],
  [296, 364, 356, 354, 344, 322, 332, 350, 336, 328, 368, 376, 382],
  [297, 448, 343],
  [487, 382, 338, 346, 348, 350, 328, 368, 356, 336, 378, 380, 320, 352, 370],
  [382, 364, 354, 296, 214, 222, 196, 200, 210, 338, 346, 348, 350, 328, 368, 336, 320, 344, 322, 332, 356],
  [151, 196, 200, 210, 214],
  [149, 376, 368, 296, 372, 354, 364, 356],
  [142, 364, 368, 296, 150, 354, 128, 356, 372, 376],
  [383, 196, 200, 210, 214, 296],
  [212],
  [143],
  [501, 296, 378, 382, 372, 354, 380, 356, 366],
  [296, 378, 356, 382, 372, 354, 380, 366],
  [450, 54, 50, 48, 38, 448, 460, 478, 56],
  [451, 310, 304, 312],
  [38, 54, 50, 48, 450, 448, 460, 478],
  [54, 48, 50, 450, 448, 460, 478],
  [466, 462, 312, 314, 448, 304, 310],
  [466, 448, 314, 312, 304, 310]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [448, 314, 312, 304, 310],
  [297],
  [449],
  [474, 470, 450, 472, 464],
  [54, 470, 464, 472, 450],
  [470, 472, 464, 450],
  [354, 376, 372, 366, 368, 356],
  [376, 368, 366, 372, 356],
  [377],
  [366, 372, 356],
  [372, 356],
  [339, 356],
  [323, 472, 450],
  [348, 320, 336, 346, 356, 472, 450, 462],
  [349, 356],
  [344, 328, 356, 322, 350, 336],
  [345],
  [470, 346, 336, 338, 348],
  [346, 356, 336, 348],
  [356, 336]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [357],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 400 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []))) else (if i < 460 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])) else (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 3),
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 15),
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 11),
  (1, 1, 3, 13),
  (1, 1, 3, 14),
  (1, 1, 3, 15),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 4, 13),
  (1, 1, 4, 14),
  (1, 1, 6, 7),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 12),
  (1, 1, 6, 13),
  (1, 1, 6, 14),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 15),
  (1, 1, 8, 9),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 8, 15),
  (1, 1, 9, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 12, 13),
  (1, 1, 12, 14),
  (1, 1, 12, 15),
  (1, 1, 13, 15),
  (1, 1, 14, 15),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 10),
  (1, 4, 0, 12),
  (1, 4, 0, 13),
  (1, 4, 0, 14),
  (1, 4, 1, 3)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 1, 9),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 14),
  (1, 4, 7, 8),
  (1, 4, 7, 9)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 7, 10),
  (1, 4, 7, 12),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 9, 10),
  (1, 4, 10, 11),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 12, 13),
  (1, 4, 12, 14),
  (1, 4, 13, 14),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 10),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 4, 5),
  (1, 6, 4, 10),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 7, 8),
  (1, 6, 7, 10),
  (1, 6, 7, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 7, 13),
  (1, 6, 7, 14),
  (1, 6, 8, 10),
  (1, 6, 8, 13),
  (1, 6, 9, 10),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 10, 15),
  (1, 6, 12, 13),
  (1, 6, 13, 14),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 7),
  (1, 9, 3, 8),
  (1, 9, 3, 11),
  (1, 9, 3, 15),
  (1, 9, 4, 6),
  (1, 9, 4, 7)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 15),
  (1, 9, 6, 7),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 15),
  (1, 9, 7, 8),
  (1, 9, 7, 10),
  (1, 9, 7, 11),
  (1, 9, 7, 12),
  (1, 9, 7, 14),
  (1, 9, 7, 15),
  (1, 9, 8, 11),
  (1, 9, 8, 15)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 10, 11),
  (1, 9, 10, 15),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 12, 15),
  (1, 9, 14, 15),
  (1, 10, 0, 1),
  (1, 10, 0, 4),
  (1, 10, 0, 6),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 0, 13),
  (1, 10, 0, 15),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 1, 9),
  (1, 10, 1, 11),
  (1, 10, 1, 12)
]

def keysAtPart9 : Array (Key) := #[
  (1, 10, 1, 13),
  (1, 10, 1, 14),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 9),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 14),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 6, 9),
  (1, 10, 6, 11),
  (1, 10, 6, 12),
  (1, 10, 6, 13),
  (1, 10, 6, 14),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 15)
]

def keysAtPart10 : Array (Key) := #[
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 8, 14),
  (1, 10, 8, 15),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 15),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 11, 14),
  (1, 10, 11, 15),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 12, 15),
  (1, 10, 13, 15),
  (1, 10, 14, 15),
  (1, 11, 0, 6),
  (1, 11, 0, 8)
]

def keysAtPart11 : Array (Key) := #[
  (1, 11, 0, 12),
  (1, 11, 1, 2),
  (1, 11, 1, 5),
  (1, 11, 1, 6),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 10),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 1, 14),
  (1, 11, 1, 15),
  (1, 11, 2, 5),
  (1, 11, 2, 6),
  (1, 11, 2, 8),
  (1, 11, 2, 10),
  (1, 11, 2, 12),
  (1, 11, 2, 13),
  (1, 11, 2, 14),
  (1, 11, 2, 15),
  (1, 11, 5, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 11, 5, 8),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 13),
  (1, 11, 6, 14),
  (1, 11, 6, 15),
  (1, 11, 7, 8),
  (1, 11, 7, 12),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 7, 15),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 8, 12),
  (1, 11, 8, 13),
  (1, 11, 8, 14),
  (1, 11, 8, 15),
  (1, 11, 9, 12)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 10, 12),
  (1, 11, 10, 15),
  (1, 11, 12, 13),
  (1, 11, 12, 14),
  (1, 11, 12, 15),
  (1, 11, 13, 15),
  (1, 14, 0, 1),
  (1, 14, 0, 6),
  (1, 14, 0, 8),
  (1, 14, 0, 10),
  (1, 14, 0, 11),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 0, 15),
  (1, 14, 1, 8),
  (1, 14, 1, 9),
  (1, 14, 1, 11),
  (1, 14, 1, 13),
  (1, 14, 6, 8),
  (1, 14, 6, 9)
]

def keysAtPart14 : Array (Key) := #[
  (1, 14, 6, 11),
  (1, 14, 6, 13),
  (1, 14, 7, 8),
  (1, 14, 7, 9),
  (1, 14, 7, 11),
  (1, 14, 7, 13),
  (1, 14, 8, 9),
  (1, 14, 8, 10),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 8, 13),
  (1, 14, 8, 15),
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 9, 15),
  (1, 14, 10, 11),
  (1, 14, 10, 13),
  (1, 14, 11, 12)
]

def keysAtPart15 : Array (Key) := #[
  (1, 14, 11, 13),
  (1, 14, 11, 15),
  (1, 14, 12, 13),
  (1, 14, 13, 15),
  (1, 15, 0, 1),
  (1, 15, 0, 3),
  (1, 15, 0, 7),
  (1, 15, 0, 10),
  (1, 15, 0, 13),
  (1, 15, 0, 14),
  (1, 15, 1, 3),
  (1, 15, 1, 8),
  (1, 15, 1, 9),
  (1, 15, 1, 12),
  (1, 15, 1, 13),
  (1, 15, 1, 14),
  (1, 15, 3, 7),
  (1, 15, 3, 8),
  (1, 15, 3, 9),
  (1, 15, 3, 10)
]

def keysAtPart16 : Array (Key) := #[
  (1, 15, 3, 11),
  (1, 15, 3, 12),
  (1, 15, 3, 13),
  (1, 15, 3, 14),
  (1, 15, 7, 8),
  (1, 15, 7, 12),
  (1, 15, 7, 13),
  (1, 15, 7, 14),
  (1, 15, 8, 10),
  (1, 15, 9, 10),
  (1, 15, 10, 11),
  (1, 15, 10, 12),
  (1, 15, 10, 13),
  (1, 15, 10, 14),
  (1, 15, 12, 13),
  (1, 15, 12, 14),
  (2, 2837, 0, 0),
  (2, 35540, 0, 0),
  (2, 35030, 0, 0),
  (2, 2693, 0, 0)
]

def keysAtPart17 : Array (Key) := #[
  (2, 39701, 0, 0),
  (2, 40796, 0, 0),
  (2, 44959, 0, 0),
  (2, 56148, 0, 0),
  (2, 60180, 0, 0),
  (2, 2967, 0, 0),
  (2, 19220, 0, 0),
  (2, 11028, 0, 0),
  (2, 26253, 0, 0),
  (2, 7326, 0, 0),
  (2, 3414, 0, 0),
  (2, 39572, 0, 0),
  (2, 36182, 0, 0),
  (2, 54478, 0, 0),
  (2, 6932, 0, 0),
  (2, 22413, 0, 0),
  (2, 27533, 0, 0),
  (2, 27404, 0, 0),
  (2, 23308, 0, 0),
  (2, 37214, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 23180, 0, 0),
  (2, 43860, 0, 0),
  (2, 36692, 0, 0),
  (2, 43612, 0, 0),
  (2, 43927, 0, 0),
  (2, 3975, 0, 0),
  (2, 23822, 0, 0),
  (2, 21260, 0, 0),
  (2, 39260, 0, 0),
  (2, 31886, 0, 0),
  (2, 36180, 0, 0),
  (2, 28428, 0, 0),
  (2, 25356, 0, 0),
  (2, 58141, 0, 0),
  (2, 5470, 0, 0),
  (2, 36436, 0, 0),
  (2, 21389, 0, 0),
  (2, 40094, 0, 0),
  (2, 2308, 0, 0),
  (2, 58526, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 2951, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(98, 199), (109, 203), (117, 207), (122, 213), (123, 219), (343, 0)],
  [(266, 451), (267, 461), (269, 469), (271, 473), (273, 479), (356, 0)],
  [(269, 449), (287, 465), (292, 467), (297, 471), (298, 475), (353, 0)],
  [(274, 451), (278, 461), (289, 473), (291, 479), (356, 0)],
  [(273, 449), (291, 465), (296, 467), (301, 471), (303, 475), (353, 0)],
  [(277, 451), (281, 461), (285, 463), (302, 473), (372, 0)],
  [(383, 469), (385, 479), (386, 475), (353, 466), (275, 451), (279, 461), (283, 463), (294, 473), (372, 0)],
  [(382, 449), (352, 310), (136, 295), (154, 303), (164, 317), (383, 469), (385, 479), (384, 465), (387, 470), (276, 451), (280, 461), (299, 473), (356, 0)],
  [(276, 451), (280, 461), (300, 475), (360, 0)],
  [(309, 481), (315, 483), (323, 487), (327, 495), (333, 501), (335, 505), (344, 0)],
  [(390, 509), (344, 504), (340, 506), (334, 0)],
  [(390, 509), (317, 497), (318, 499), (322, 507), (377, 0)],
  [(390, 509), (311, 497), (312, 499), (377, 0)],
  [(390, 509), (392, 487), (393, 483), (377, 498), (351, 500), (329, 0)],
  [(390, 509), (392, 487), (393, 483), (394, 496), (324, 495), (328, 501), (340, 0)],
  [(392, 487), (395, 506), (314, 483), (326, 495), (332, 501), (391, 0)],
  [(390, 509), (304, 483), (305, 487), (306, 495), (307, 501), (308, 507), (340, 0)],
  [(279, 467), (280, 471), (353, 0)],
  [(172, 321), (198, 335), (202, 337), (207, 339), (209, 343), (213, 347), (214, 349), (356, 0)],
  [(367, 336), (196, 335), (201, 343), (360, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(343, 198), (99, 211), (104, 221), (368, 0)],
  [(34, 49), (42, 63), (370, 0)],
  [(381, 209), (402, 51), (375, 62), (15, 39), (33, 47), (50, 61), (348, 0)],
  [(403, 40), (8, 39), (16, 47), (18, 51), (21, 61), (348, 0)],
  [(404, 58), (20, 41), (36, 49), (49, 63), (370, 0)],
  [(2, 33), (9, 39), (22, 47), (23, 49), (24, 51), (25, 57), (27, 61), (355, 0)],
  [(5, 33), (12, 39), (30, 47), (35, 49), (39, 51), (43, 57), (45, 61), (355, 0)],
  [(407, 55), (371, 58), (32, 47), (46, 57), (355, 0)],
  [(18, 41), (34, 49), (42, 63), (343, 212), (124, 211), (126, 217), (128, 221), (370, 0)],
  [(188, 329), (195, 333), (217, 351), (401, 0)],
  [(343, 198), (410, 349), (99, 211), (104, 221), (358, 338), (184, 329), (191, 333), (208, 351), (368, 0)],
  [(409, 198), (401, 212), (100, 0)],
  [(381, 209), (97, 199), (108, 203), (118, 213), (119, 217), (120, 219), (121, 221), (337, 0)],
  [(138, 301), (145, 317), (383, 0)],
  [(132, 297), (133, 301), (135, 305), (137, 319), (388, 0)],
  [(141, 297), (148, 301), (153, 303), (160, 311), (161, 319), (338, 0)],
  [(416, 309), (274, 465), (276, 471), (387, 0)],
  [(381, 209), (413, 207), (401, 212), (100, 199), (124, 211), (126, 217), (128, 221), (405, 32), (1, 41), (7, 63), (375, 0)],
  [(381, 209), (390, 509), (413, 207), (93, 197), (96, 199), (106, 201), (110, 211), (111, 213), (112, 215), (114, 219), (116, 223), (342, 0)],
  [(381, 209), (413, 207), (169, 329), (170, 333), (363, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(413, 207), (187, 329), (194, 333), (216, 351), (401, 0)],
  [(413, 207), (182, 329), (189, 333), (401, 0)],
  [(416, 309), (169, 321), (184, 339), (388, 0)],
  [(413, 207), (416, 309), (421, 347), (422, 335), (343, 198), (410, 349), (99, 211), (104, 221), (423, 329), (368, 332), (170, 321), (191, 339), (388, 0)],
  [(413, 207), (416, 309), (421, 347), (424, 350), (410, 349), (174, 321), (199, 335), (208, 339), (388, 0)],
  [(413, 207), (103, 199), (114, 203), (127, 213), (130, 217), (131, 221), (361, 0)],
  [(426, 219), (425, 304), (152, 303), (158, 311), (338, 0)],
  [(413, 207), (416, 309), (426, 219), (410, 349), (382, 449), (415, 295), (427, 296), (139, 303), (145, 317), (414, 469), (385, 479), (384, 465), (387, 470), (389, 0)],
  [(397, 481), (416, 309), (428, 300), (133, 295), (138, 297), (147, 303), (149, 311), (396, 0)],
  [(429, 312), (143, 297), (150, 301), (155, 303), (162, 311), (338, 0)],
  [(413, 207), (426, 219), (0, 39), (1, 41), (2, 45), (3, 49), (4, 51), (5, 55), (6, 57), (7, 63), (341, 0)],
  [(70, 135), (87, 149), (347, 0)],
  [(416, 309), (66, 145), (67, 147), (349, 0)],
  [(416, 309), (59, 135), (60, 147), (62, 155), (350, 0)],
  [(51, 131), (52, 135), (53, 141), (54, 143), (55, 149), (56, 153), (57, 155), (58, 157), (336, 0)],
  [(56, 129), (61, 131), (69, 135), (75, 141), (81, 143), (86, 149), (89, 155), (90, 157), (354, 0)],
  [(416, 309), (436, 153), (151, 301), (159, 305), (350, 146), (434, 131), (84, 149), (336, 0)],
  [(397, 481), (416, 309), (133, 295), (138, 297), (147, 303), (149, 311), (150, 313), (151, 319), (396, 0)],
  [(416, 309), (438, 301), (338, 302), (352, 304), (152, 0)],
  [(416, 309), (439, 318), (137, 295), (157, 303), (166, 313), (433, 135), (437, 142), (78, 145), (79, 147), (349, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(416, 309), (436, 153), (438, 301), (439, 318), (440, 140), (159, 305), (64, 135), (72, 143), (73, 147), (350, 0)],
  [(436, 153), (441, 128), (51, 131), (52, 135), (53, 141), (54, 143), (55, 149), (336, 0)],
  [(436, 153), (58, 129), (63, 131), (71, 135), (77, 141), (83, 143), (88, 149), (91, 155), (346, 0)],
  [(381, 209), (413, 207), (426, 219), (438, 301), (343, 198), (425, 344), (102, 217), (104, 221), (186, 329), (193, 333), (207, 339), (213, 347), (215, 351), (363, 0)],
  [(266, 451), (267, 461), (269, 469), (270, 471), (272, 475), (273, 479), (376, 0)],
  [(416, 309), (438, 301), (445, 449), (383, 469), (385, 479), (387, 464), (417, 451), (386, 475), (278, 461), (376, 0)],
  [(270, 449), (288, 465), (297, 469), (301, 479), (389, 0)],
  [(355, 474), (285, 463), (302, 473), (371, 0)],
  [(416, 309), (438, 301), (267, 449), (278, 465), (281, 475), (398, 0)],
  [(397, 481), (313, 483), (321, 487), (325, 495), (331, 501), (391, 0)],
  [(413, 207), (416, 309), (426, 219), (438, 301), (450, 505), (406, 45), (407, 55), (353, 466), (383, 469), (419, 203), (283, 463), (294, 473), (399, 345), (400, 348), (188, 329), (195, 333), (204, 337), (217, 351), (412, 51), (418, 0)],
  [(381, 209), (413, 207), (426, 219), (96, 203), (100, 213), (102, 217), (104, 221), (411, 336), (183, 329), (190, 333), (203, 347), (205, 351), (363, 0)],
  [(413, 207), (426, 219), (450, 505), (14, 39), (21, 41), (27, 45), (37, 49), (41, 51), (45, 55), (47, 57), (50, 63), (419, 203), (341, 220), (343, 212), (128, 0)],
  [(413, 207), (426, 219), (450, 505), (453, 61), (406, 45), (407, 55), (419, 203), (343, 212), (409, 51), (126, 217), (128, 221), (431, 33), (408, 38), (8, 41), (15, 63), (362, 0)],
  [(381, 209), (413, 207), (416, 309), (426, 219), (438, 301), (450, 505), (406, 45), (407, 55), (451, 464), (383, 469), (419, 203), (282, 463), (289, 473), (399, 345), (452, 199), (343, 212), (409, 51), (454, 48), (126, 217), (128, 221), (17, 41), (38, 63), (375, 0)],
  [(171, 321), (197, 335), (201, 337), (209, 345), (210, 347), (211, 349), (446, 0)],
  [(416, 309), (438, 301), (456, 343), (455, 450), (274, 465), (275, 467), (353, 0)],
  [(438, 301), (145, 297), (156, 303), (164, 311), (167, 319), (338, 0)],
  [(438, 301), (132, 297), (134, 303), (136, 311), (137, 319), (338, 0)],
  [(416, 309), (438, 301), (139, 297), (152, 305), (154, 311), (157, 319), (352, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(3, 33), (11, 39), (28, 47), (34, 51), (36, 59), (37, 61), (348, 0)],
  [(413, 207), (426, 219), (104, 199), (115, 203), (128, 213), (343, 0)],
  [(413, 207), (426, 219), (450, 505), (462, 221), (13, 39), (20, 41), (26, 45), (36, 49), (40, 51), (44, 55), (46, 57), (49, 63), (419, 203), (341, 0)],
  [(413, 207), (426, 219), (450, 505), (462, 221), (453, 61), (419, 203), (343, 212), (431, 33), (124, 211), (126, 217), (463, 59), (348, 46), (16, 41), (22, 45), (30, 55), (403, 0)],
  [(413, 207), (426, 219), (450, 505), (462, 221), (10, 39), (16, 41), (22, 45), (28, 49), (29, 51), (30, 55), (31, 57), (33, 63), (419, 203), (341, 0)],
  [(381, 209), (413, 207), (450, 505), (462, 221), (439, 310), (419, 203), (158, 305), (162, 313), (444, 336), (183, 329), (190, 333), (200, 339), (203, 347), (205, 351), (363, 0)],
  [(458, 317), (459, 295), (460, 303), (206, 339), (456, 0)],
  [(381, 209), (413, 207), (438, 301), (450, 505), (462, 221), (466, 296), (419, 203), (143, 313), (363, 332), (420, 321), (189, 335), (193, 345), (428, 0)],
  [(450, 505), (174, 321), (199, 335), (205, 337), (208, 339), (212, 343), (215, 345), (216, 347), (419, 203), (430, 0)],
  [(438, 301), (450, 505), (469, 351), (466, 296), (419, 203), (468, 328), (143, 313), (182, 335), (186, 345), (428, 0)],
  [(426, 219), (450, 505), (470, 346), (419, 203), (213, 345), (421, 0)],
  [(381, 209), (413, 207), (450, 505), (462, 221), (183, 329), (190, 333), (200, 339), (201, 343), (203, 347), (205, 351), (419, 203), (363, 0)],
  [(450, 505), (462, 221), (472, 337), (469, 351), (419, 203), (471, 320), (173, 347), (420, 0)],
  [(413, 207), (426, 219), (102, 199), (113, 203), (126, 213), (343, 0)],
  [(413, 207), (426, 219), (450, 505), (184, 329), (191, 333), (200, 337), (206, 343), (207, 345), (208, 351), (419, 203), (401, 0)],
  [(436, 153), (443, 157), (57, 129), (62, 131), (76, 141), (82, 143), (432, 0)],
  [(443, 157), (476, 155), (146, 297), (165, 311), (442, 0)],
  [(219, 353), (225, 355), (240, 363), (242, 365), (248, 367), (253, 371), (254, 373), (255, 377), (256, 379), (257, 381), (258, 383), (378, 0)],
  [(438, 301), (443, 157), (459, 295), (476, 155), (477, 319), (228, 355), (236, 357), (245, 365), (256, 369), (262, 377), (265, 383), (442, 310), (158, 305), (162, 313), (359, 0)],
  [(221, 355), (231, 363), (232, 365), (233, 369), (234, 373), (235, 377), (236, 379), (237, 381), (238, 383), (339, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(381, 209), (413, 207), (426, 219), (450, 505), (462, 221), (474, 217), (222, 363), (223, 365), (227, 377), (228, 379), (229, 381), (230, 383), (419, 203), (337, 198), (92, 197), (99, 211), (101, 215), (365, 0)],
  [(438, 301), (443, 157), (459, 295), (476, 155), (477, 319), (442, 310), (158, 305), (162, 313), (359, 0)],
  [(416, 309), (438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (142, 311), (143, 313), (144, 315), (385, 479), (449, 461), (467, 470), (288, 465), (293, 467), (369, 0)],
  [(450, 505), (310, 483), (316, 495), (319, 501), (320, 503), (373, 0)],
  [(381, 209), (390, 509), (397, 481), (413, 207), (416, 309), (426, 219), (443, 157), (450, 505), (458, 317), (459, 295), (460, 303), (476, 155), (477, 319), (479, 379), (482, 376), (442, 310), (220, 353), (249, 367), (259, 371), (260, 373), (263, 381), (163, 315), (484, 487), (364, 500), (328, 497), (329, 499), (330, 503), (379, 0)],
  [(381, 209), (413, 207), (436, 153), (443, 157), (476, 155), (68, 135), (74, 141), (85, 149), (345, 0)],
  [(416, 309), (438, 301), (443, 157), (459, 295), (476, 155), (55, 129), (80, 143), (84, 147), (85, 151), (442, 310), (158, 305), (162, 313), (374, 0)],
  [(416, 309), (436, 153), (438, 301), (443, 157), (459, 295), (476, 155), (487, 149), (441, 310), (158, 305), (162, 313), (374, 146), (60, 131), (67, 135), (73, 141), (336, 0)],
  [(381, 209), (413, 207), (436, 153), (443, 157), (476, 155), (230, 355), (238, 357), (247, 365), (258, 369), (261, 373), (264, 377), (435, 129), (486, 151), (487, 149), (488, 142), (65, 135), (72, 141), (345, 0)],
  [(381, 209), (390, 509), (397, 481), (413, 207), (416, 309), (426, 219), (438, 301), (450, 505), (458, 317), (459, 295), (460, 303), (462, 221), (474, 217), (477, 319), (475, 339), (478, 369), (480, 357), (481, 355), (419, 203), (472, 337), (469, 351), (473, 342), (337, 198), (171, 321), (178, 323), (185, 329), (192, 333), (197, 335), (209, 345), (210, 347), (211, 349), (92, 197), (95, 201), (99, 211), (101, 215), (105, 223), (445, 449), (483, 297), (338, 310), (479, 379), (489, 383), (163, 315), (485, 364), (218, 353), (241, 367), (243, 371), (244, 373), (246, 381), (484, 487), (364, 500), (328, 497), (329, 499), (330, 503), (379, 0)],
  [(381, 209), (413, 207), (436, 153), (443, 157), (476, 155), (490, 212), (65, 135), (72, 141), (80, 149), (94, 197), (107, 201), (124, 211), (125, 215), (345, 0)],
  [(397, 481), (416, 309), (443, 157), (450, 505), (458, 317), (459, 295), (460, 303), (476, 155), (477, 319), (328, 497), (329, 499), (330, 503), (442, 310), (379, 314), (163, 0)],
  [(381, 209), (390, 509), (397, 481), (413, 207), (416, 309), (426, 219), (443, 157), (450, 505), (458, 317), (459, 295), (460, 303), (476, 155), (477, 319), (490, 212), (492, 501), (442, 310), (94, 197), (107, 201), (124, 211), (125, 215), (129, 223), (163, 315), (364, 486), (317, 497), (318, 499), (320, 503), (379, 0)],
  [(450, 505), (462, 221), (474, 217), (490, 212), (419, 203), (463, 59), (465, 47), (100, 199), (431, 33), (453, 61), (448, 470), (284, 463), (299, 473), (371, 0)],
  [(416, 309), (438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (266, 449), (274, 465), (275, 467), (276, 471), (277, 475), (353, 0)],
  [(413, 207), (426, 219), (450, 505), (462, 221), (474, 217), (490, 212), (494, 56), (419, 203), (100, 199), (19, 41), (25, 45), (48, 63), (362, 0)],
  [(413, 207), (426, 219), (450, 505), (462, 221), (474, 217), (490, 212), (496, 38), (419, 203), (100, 199), (8, 41), (9, 45), (15, 63), (362, 0)],
  [(416, 309), (438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (385, 479), (449, 461), (366, 474), (369, 464), (290, 0)],
  [(416, 309), (438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (498, 462), (385, 479), (449, 461), (282, 465), (369, 0)],
  [(416, 309), (438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (490, 212), (495, 451), (499, 466), (385, 479), (449, 461), (100, 199), (283, 463), (286, 465), (293, 471), (294, 473), (295, 475), (461, 49), (454, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(413, 207), (416, 309), (426, 219), (438, 301), (450, 505), (458, 317), (459, 295), (460, 303), (462, 221), (474, 217), (477, 319), (490, 212), (140, 305), (142, 311), (143, 313), (144, 315), (419, 203), (463, 59), (100, 199), (124, 211), (385, 479), (449, 461), (495, 451), (500, 448), (431, 33), (268, 465), (270, 471), (271, 473), (272, 475), (406, 45), (407, 55), (404, 0)],
  [(413, 207), (426, 219), (450, 505), (462, 221), (474, 217), (490, 212), (266, 451), (267, 461), (268, 465), (270, 471), (271, 473), (272, 475), (273, 479), (419, 203), (463, 59), (100, 199), (124, 211), (406, 45), (407, 55), (431, 33), (404, 0)],
  [(416, 309), (438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (490, 212), (501, 297), (502, 449), (100, 199), (338, 310), (162, 313), (353, 466), (385, 479), (398, 461), (283, 463), (461, 49), (454, 0)],
  [(413, 207), (426, 219), (450, 505), (462, 221), (474, 217), (490, 212), (502, 449), (503, 474), (419, 203), (463, 59), (100, 199), (124, 211), (281, 461), (303, 479), (431, 33), (461, 49), (404, 44), (497, 50), (24, 0)],
  [(490, 212), (503, 474), (504, 54), (100, 199), (281, 461), (303, 479), (12, 39), (35, 49), (39, 51), (464, 0)],
  [(490, 212), (491, 143), (501, 297), (94, 197), (107, 201), (124, 211), (125, 215), (435, 129), (486, 151), (489, 383), (488, 364), (245, 379), (246, 381), (493, 0)],
  [(381, 209), (413, 207), (490, 212), (506, 354), (94, 197), (124, 211), (125, 215), (222, 363), (223, 365), (228, 379), (229, 381), (230, 383), (380, 0)],
  [(501, 297), (227, 355), (235, 357), (249, 367), (260, 373), (262, 379), (263, 381), (264, 383), (493, 0)],
  [(490, 212), (501, 297), (508, 377), (94, 197), (107, 201), (124, 211), (125, 215), (507, 368), (489, 383), (219, 353), (225, 355), (240, 363), (242, 365), (253, 371), (256, 379), (257, 381), (378, 0)],
  [(508, 377), (509, 366), (224, 355), (239, 363), (241, 365), (248, 369), (250, 379), (251, 381), (252, 383), (339, 0)],
  [(501, 297), (508, 377), (177, 323), (184, 329), (191, 333), (200, 337), (207, 345), (208, 351), (510, 372), (226, 355), (244, 365), (254, 369), (261, 383), (482, 0)],
  [(438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (501, 297), (168, 321), (175, 335), (176, 337), (177, 339), (178, 343), (179, 345), (180, 347), (181, 349), (338, 310), (447, 471), (162, 313), (446, 0)],
  [(416, 309), (438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (501, 297), (502, 449), (508, 377), (510, 372), (511, 339), (512, 323), (338, 310), (226, 355), (244, 365), (254, 369), (261, 383), (158, 305), (162, 313), (383, 469), (385, 479), (449, 461), (357, 342), (185, 329), (192, 333), (209, 345), (212, 351), (359, 0)],
  [(501, 297), (508, 377), (181, 323), (188, 329), (195, 333), (204, 337), (214, 345), (217, 351), (510, 372), (226, 355), (244, 365), (254, 369), (261, 383), (482, 0)],
  [(416, 309), (438, 301), (460, 303), (477, 319), (501, 297), (508, 377), (510, 372), (511, 339), (514, 349), (338, 310), (226, 355), (244, 365), (254, 369), (261, 383), (158, 305), (162, 313), (482, 332), (170, 321), (189, 335), (192, 343), (194, 347), (388, 0)],
  [(416, 309), (438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (501, 297), (502, 449), (172, 321), (198, 335), (202, 337), (207, 339), (209, 343), (213, 347), (214, 349), (338, 310), (162, 313), (383, 469), (385, 479), (417, 451), (449, 461), (384, 465), (356, 472), (387, 470), (299, 0)],
  [(416, 309), (438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (501, 297), (502, 449), (338, 310), (162, 313), (383, 469), (385, 479), (449, 461), (386, 475), (457, 0)],
  [(502, 449), (511, 339), (517, 470), (276, 451), (280, 461), (284, 463), (297, 469), (299, 473), (301, 479), (513, 320), (357, 342), (171, 0)],
  [(516, 345), (514, 349), (518, 346), (180, 323), (187, 329), (216, 351), (515, 0)],
  [(508, 377), (221, 355), (231, 363), (232, 365), (233, 369), (234, 373), (236, 379), (237, 381), (238, 383), (339, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(416, 309), (438, 301), (458, 317), (459, 295), (460, 303), (477, 319), (501, 297), (502, 449), (516, 345), (520, 357), (338, 310), (511, 339), (514, 349), (519, 336), (162, 313), (196, 335), (201, 343), (385, 479), (449, 461), (447, 471), (457, 474), (277, 451), (290, 465), (302, 473), (505, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 461 then (if i < 421 then (if i < 401 then hintsAtPart0[i-381]?.getD [] else hintsAtPart1[i-401]?.getD []) else (if i < 441 then hintsAtPart2[i-421]?.getD [] else hintsAtPart3[i-441]?.getD [])) else (if i < 501 then (if i < 481 then hintsAtPart4[i-461]?.getD [] else hintsAtPart5[i-481]?.getD []) else (if i < 521 then hintsAtPart6[i-501]?.getD [] else hintsAtPart7[i-521]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (381+i)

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
theorem allSeedsChunk368 : (List.range' 368 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 381) : testSeed i = true := by
  have partition : List.range 381 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 13) := by decide +kernel
  have all : (List.range 381).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368]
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
  apply replayChecked M hM rowsAt keysAt hintsAt 381 521 allSeeds
  · intro j lo hi
    have check := allRup (j-381) (by omega)
    have e : 381+(j-381) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29750_aux

theorem PEqualNP.Outside.L_lib_29750 :
    let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [12, 13], [5, 15], [0, 6], [0, 1], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5, 13, 14], [4, 5, 14], [4, 5], [5, 6]]
    ∀ M : List (List ℕ), M.length = 16 →
      (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29750_aux.verified M hM
