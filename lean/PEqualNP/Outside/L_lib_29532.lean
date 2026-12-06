import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29532_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [17, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 18], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 1]]
def n : ℕ := 23
def s : ℕ := 0
def t : ℕ := 18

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
  [47, 55],
  [47, 59],
  [47, 63],
  [47, 69],
  [47, 75],
  [47, 79],
  [47, 83],
  [47, 89],
  [53, 55],
  [53, 59],
  [53, 63],
  [53, 69],
  [53, 75],
  [53, 79],
  [53, 83],
  [53, 89],
  [55, 57],
  [55, 59],
  [55, 61],
  [55, 63]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [55, 65],
  [55, 69],
  [55, 77],
  [55, 79],
  [55, 81],
  [55, 85],
  [55, 89],
  [57, 59],
  [57, 63],
  [57, 69],
  [57, 75],
  [57, 79],
  [57, 83],
  [57, 89],
  [59, 61],
  [59, 65],
  [59, 75],
  [59, 77],
  [59, 79],
  [59, 81]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [59, 85],
  [61, 63],
  [61, 69],
  [61, 75],
  [61, 79],
  [61, 83],
  [61, 89],
  [63, 65],
  [63, 75],
  [63, 77],
  [63, 79],
  [63, 81],
  [63, 85],
  [65, 69],
  [65, 75],
  [65, 79],
  [65, 83],
  [65, 89],
  [69, 71],
  [69, 75]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [69, 77],
  [69, 79],
  [69, 81],
  [69, 85],
  [69, 89],
  [75, 77],
  [75, 79],
  [75, 81],
  [75, 85],
  [75, 89],
  [77, 79],
  [77, 83],
  [77, 89],
  [79, 81],
  [79, 85],
  [79, 89],
  [81, 83],
  [81, 89],
  [83, 85],
  [85, 89]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [139, 149],
  [139, 151],
  [139, 159],
  [139, 165],
  [139, 171],
  [139, 175],
  [141, 149],
  [143, 149],
  [143, 151],
  [143, 159],
  [143, 165],
  [143, 171],
  [143, 175],
  [149, 151],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 161],
  [149, 165],
  [149, 167]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [149, 171],
  [149, 175],
  [149, 177],
  [149, 181],
  [149, 183],
  [151, 153],
  [151, 157],
  [151, 161],
  [151, 167],
  [151, 173],
  [151, 177],
  [153, 159],
  [153, 165],
  [153, 171],
  [153, 175],
  [157, 159],
  [157, 165],
  [157, 171],
  [157, 175],
  [159, 161]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [159, 167],
  [159, 173],
  [159, 177],
  [161, 165],
  [161, 171],
  [161, 175],
  [165, 167],
  [165, 173],
  [165, 177],
  [167, 171],
  [167, 175],
  [171, 173],
  [171, 177],
  [173, 175],
  [175, 177],
  [277, 287],
  [277, 307],
  [277, 313],
  [279, 283],
  [279, 287]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [279, 307],
  [279, 311],
  [279, 313],
  [279, 315],
  [279, 317],
  [279, 319],
  [281, 287],
  [281, 307],
  [281, 313],
  [283, 287],
  [283, 295],
  [283, 297],
  [283, 303],
  [283, 307],
  [283, 311],
  [283, 313],
  [283, 315],
  [283, 317],
  [283, 319],
  [283, 321]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [287, 295],
  [287, 297],
  [287, 299],
  [287, 301],
  [287, 303],
  [287, 305],
  [287, 307],
  [287, 311],
  [287, 313],
  [287, 315],
  [287, 317],
  [287, 319],
  [287, 321],
  [295, 307],
  [295, 311],
  [295, 313],
  [297, 307],
  [297, 311],
  [297, 313],
  [297, 315]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [297, 317],
  [297, 319],
  [299, 307],
  [299, 313],
  [301, 307],
  [301, 313],
  [301, 315],
  [301, 319],
  [303, 307],
  [303, 311],
  [303, 313],
  [303, 315],
  [303, 317],
  [303, 319],
  [305, 307],
  [307, 311],
  [307, 313],
  [307, 315],
  [307, 317],
  [307, 319]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [307, 321],
  [311, 313],
  [311, 315],
  [311, 317],
  [311, 319],
  [311, 321],
  [313, 315],
  [313, 317],
  [313, 319],
  [313, 321],
  [315, 317],
  [315, 321],
  [317, 319],
  [319, 321],
  [417, 419],
  [417, 423],
  [417, 427],
  [417, 431],
  [417, 437],
  [417, 443]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [417, 447],
  [417, 457],
  [419, 439],
  [419, 441],
  [419, 457],
  [419, 459],
  [423, 439],
  [423, 441],
  [423, 457],
  [423, 459],
  [427, 439],
  [427, 441],
  [427, 457],
  [427, 459],
  [431, 439],
  [431, 441],
  [431, 457],
  [431, 459],
  [437, 439],
  [437, 441]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [437, 457],
  [437, 459],
  [439, 443],
  [439, 447],
  [439, 457],
  [441, 443],
  [441, 447],
  [443, 457],
  [443, 459],
  [447, 457],
  [447, 459],
  [449, 457],
  [455, 457],
  [463, 465],
  [463, 469],
  [463, 473],
  [463, 477],
  [463, 483],
  [463, 485],
  [463, 489]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [463, 493],
  [463, 495],
  [463, 503],
  [465, 467],
  [465, 471],
  [465, 475],
  [465, 479],
  [465, 485],
  [465, 487],
  [465, 491],
  [465, 495],
  [465, 499],
  [467, 469],
  [467, 473],
  [467, 477],
  [467, 483],
  [467, 485],
  [467, 489],
  [467, 493],
  [467, 503]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [469, 471],
  [469, 475],
  [469, 479],
  [469, 485],
  [469, 487],
  [469, 491],
  [469, 495],
  [469, 499],
  [471, 473],
  [471, 477],
  [471, 483],
  [471, 485],
  [471, 489],
  [471, 493],
  [471, 495],
  [471, 503],
  [473, 475],
  [473, 479],
  [473, 487],
  [473, 491]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [473, 495],
  [473, 499],
  [475, 477],
  [475, 483],
  [475, 485],
  [475, 489],
  [475, 493],
  [475, 495],
  [475, 503],
  [477, 479],
  [477, 487],
  [477, 491],
  [477, 495],
  [477, 499],
  [479, 483],
  [479, 485],
  [479, 489],
  [479, 493],
  [479, 503],
  [483, 485]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [483, 487],
  [483, 491],
  [483, 495],
  [483, 499],
  [485, 487],
  [485, 491],
  [485, 499],
  [485, 501],
  [487, 489],
  [487, 493],
  [487, 503],
  [489, 491],
  [489, 495],
  [489, 499],
  [491, 493],
  [491, 495],
  [491, 503],
  [493, 495],
  [493, 499],
  [495, 503]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [499, 503],
  [599, 607],
  [599, 609],
  [599, 611],
  [599, 613],
  [599, 615],
  [599, 617],
  [599, 621],
  [599, 627],
  [599, 629],
  [599, 631],
  [599, 633],
  [599, 635],
  [599, 637],
  [599, 639],
  [607, 609],
  [607, 613],
  [607, 617],
  [607, 623],
  [607, 629]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [607, 633],
  [607, 637],
  [609, 611],
  [609, 621],
  [609, 623],
  [609, 627],
  [609, 629],
  [609, 631],
  [611, 613],
  [611, 617],
  [611, 623],
  [611, 629],
  [611, 633],
  [611, 637],
  [613, 621],
  [613, 623],
  [613, 627],
  [613, 629],
  [613, 631],
  [615, 623]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [617, 621],
  [617, 623],
  [617, 627],
  [617, 629],
  [617, 631],
  [621, 623],
  [621, 629],
  [621, 633],
  [621, 637],
  [623, 627],
  [623, 629],
  [623, 631],
  [623, 633],
  [623, 635],
  [623, 637],
  [623, 639],
  [627, 629],
  [627, 633],
  [627, 637],
  [629, 631]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [629, 633],
  [629, 637],
  [629, 639],
  [631, 633],
  [631, 637],
  [691, 693],
  [691, 703],
  [691, 707],
  [691, 711],
  [691, 717],
  [691, 723],
  [691, 727],
  [691, 731],
  [691, 733],
  [691, 735],
  [693, 695],
  [693, 705],
  [693, 709],
  [693, 713],
  [693, 715]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [693, 719],
  [693, 725],
  [693, 729],
  [695, 703],
  [695, 705],
  [695, 707],
  [695, 709],
  [695, 711],
  [695, 717],
  [695, 719],
  [695, 723],
  [695, 725],
  [695, 727],
  [695, 729],
  [695, 731],
  [695, 733],
  [695, 735],
  [703, 705],
  [703, 709],
  [703, 713]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [703, 715],
  [703, 719],
  [703, 725],
  [703, 729],
  [705, 713],
  [705, 715],
  [705, 717],
  [705, 719],
  [705, 723],
  [705, 727],
  [705, 733],
  [705, 735],
  [707, 713],
  [707, 715],
  [707, 719],
  [709, 713],
  [709, 715],
  [709, 717],
  [709, 719],
  [709, 723]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [709, 727],
  [709, 733],
  [709, 735],
  [711, 713],
  [711, 715],
  [711, 719],
  [713, 717],
  [713, 723],
  [713, 725],
  [713, 727],
  [713, 729],
  [713, 731],
  [713, 733],
  [713, 735],
  [715, 717],
  [715, 723],
  [715, 725],
  [715, 727],
  [715, 729],
  [715, 731]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [715, 733],
  [715, 735],
  [717, 719],
  [717, 725],
  [717, 729],
  [719, 723],
  [719, 725],
  [719, 727],
  [719, 729],
  [719, 731],
  [719, 733],
  [719, 735],
  [723, 725],
  [723, 729],
  [725, 727],
  [725, 733],
  [725, 735],
  [727, 729],
  [729, 733],
  [729, 735]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [731, 733],
  [731, 735],
  [967, 969],
  [967, 973],
  [967, 977],
  [967, 981],
  [967, 993],
  [967, 997],
  [967, 1003],
  [967, 1005],
  [967, 1011],
  [969, 971],
  [969, 973],
  [969, 975],
  [969, 977],
  [969, 979],
  [969, 981],
  [969, 991],
  [969, 993],
  [969, 995]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [969, 997],
  [969, 999],
  [969, 1001],
  [969, 1003],
  [969, 1005],
  [969, 1007],
  [969, 1011],
  [971, 973],
  [971, 977],
  [971, 981],
  [971, 993],
  [971, 997],
  [971, 1003],
  [971, 1005],
  [971, 1011],
  [973, 975],
  [973, 977],
  [973, 979],
  [973, 981],
  [973, 989]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [973, 991],
  [973, 993],
  [973, 995],
  [973, 999],
  [973, 1001],
  [973, 1003],
  [973, 1005],
  [973, 1007],
  [973, 1011],
  [975, 977],
  [975, 981],
  [975, 993],
  [975, 997],
  [975, 1003],
  [975, 1005],
  [975, 1011],
  [977, 979],
  [977, 989],
  [977, 991],
  [977, 993]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [977, 995],
  [977, 999],
  [977, 1007],
  [977, 1011],
  [979, 981],
  [979, 993],
  [979, 997],
  [979, 1003],
  [979, 1005],
  [979, 1011],
  [981, 989],
  [981, 991],
  [981, 993],
  [981, 995],
  [981, 999],
  [981, 1007],
  [981, 1011],
  [989, 993],
  [989, 997],
  [989, 1003]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [989, 1005],
  [991, 993],
  [991, 997],
  [991, 1003],
  [991, 1005],
  [991, 1011],
  [993, 995],
  [993, 997],
  [993, 999],
  [993, 1001],
  [993, 1003],
  [993, 1005],
  [993, 1007],
  [993, 1011],
  [995, 997],
  [995, 1003],
  [995, 1005],
  [995, 1011],
  [997, 999],
  [997, 1007]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [997, 1011],
  [999, 1003],
  [999, 1005],
  [999, 1011],
  [1001, 1011],
  [1003, 1007],
  [1003, 1011],
  [1005, 1007],
  [1005, 1011],
  [1007, 1011],
  [1017, 1019],
  [1017, 1021],
  [1017, 1023],
  [1017, 1027],
  [1017, 1031],
  [1017, 1039],
  [1017, 1041],
  [1017, 1043],
  [1017, 1047],
  [1017, 1051]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [1017, 1053],
  [1019, 1021],
  [1019, 1025],
  [1019, 1029],
  [1019, 1035],
  [1019, 1037],
  [1019, 1041],
  [1019, 1045],
  [1019, 1047],
  [1019, 1055],
  [1021, 1023],
  [1021, 1027],
  [1021, 1031],
  [1021, 1035],
  [1021, 1037],
  [1021, 1039],
  [1021, 1043],
  [1021, 1047],
  [1021, 1051],
  [1023, 1025]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [1023, 1029],
  [1023, 1035],
  [1023, 1037],
  [1023, 1041],
  [1023, 1045],
  [1023, 1053],
  [1023, 1055],
  [1025, 1027],
  [1025, 1031],
  [1025, 1039],
  [1025, 1043],
  [1025, 1047],
  [1025, 1051],
  [1027, 1029],
  [1027, 1035],
  [1027, 1037],
  [1027, 1041],
  [1027, 1045],
  [1027, 1053],
  [1027, 1055]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [1029, 1031],
  [1029, 1039],
  [1029, 1043],
  [1029, 1047],
  [1029, 1051],
  [1031, 1035],
  [1031, 1037],
  [1031, 1041],
  [1031, 1045],
  [1031, 1053],
  [1031, 1055],
  [1035, 1037],
  [1035, 1039],
  [1035, 1041],
  [1035, 1043],
  [1035, 1047],
  [1035, 1051],
  [1035, 1053],
  [1037, 1039],
  [1037, 1041]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [1037, 1043],
  [1037, 1047],
  [1037, 1051],
  [1037, 1053],
  [1039, 1041],
  [1039, 1045],
  [1039, 1047],
  [1039, 1055],
  [1041, 1043],
  [1041, 1047],
  [1041, 1051],
  [1043, 1045],
  [1043, 1047],
  [1043, 1053],
  [1043, 1055],
  [1045, 1047],
  [1045, 1051],
  [1047, 1053],
  [1047, 1055],
  [1051, 1053]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [1051, 1055],
  [278, 282, 286, 296, 300, 302, 306, 310, 312, 316, 320],
  [1018, 1022, 1026, 1030, 1034, 1036, 1038, 1042, 1046, 1050, 1052],
  [968, 972, 976, 980, 992, 996, 1002, 1004, 1010],
  [416, 438, 440, 456, 458, 606, 608, 610, 612, 614, 616, 620, 626, 628, 630, 632, 634, 636, 638],
  [598, 608, 612, 616, 622, 628, 632, 636],
  [1018, 1022, 1026, 1030, 1034, 1038, 1042, 1046, 1050, 1052],
  [46, 52, 54, 56, 60, 64, 68, 74, 76, 78, 80, 84, 88],
  [276, 278, 280, 282, 286, 294, 296, 298, 300, 302, 306, 310, 314, 316, 318, 320],
  [278, 282, 286, 296, 302, 306, 310, 312, 314, 318, 320],
  [278, 282, 286, 294, 296, 302, 306, 312, 314, 316, 318, 320],
  [138, 142, 148, 152, 156, 160, 166, 172, 176],
  [1018, 1022, 1026, 1030, 1036, 1038, 1042, 1046, 1050, 1052],
  [1016, 1018, 1022, 1026, 1030, 1034, 1036, 1038, 1042, 1046, 1050],
  [690, 694, 704, 708, 712, 714, 718, 724, 728, 730],
  [690, 694, 704, 708, 712, 714, 718, 724, 728, 732],
  [138, 142, 150, 156, 160, 166, 170, 176, 180, 278, 282, 286, 296, 300, 302, 310, 312, 316, 320],
  [150, 170, 174, 276, 278, 280, 282, 286, 294, 296, 298, 300, 302, 304, 310, 314, 316, 318, 320],
  [418, 422, 426, 430, 436, 438, 442, 446, 448, 454],
  [46, 52, 54, 56, 60, 64, 68, 74, 76, 78, 80, 84]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [46, 52, 54, 56, 60, 64, 70, 74, 76, 78, 80, 84, 88],
  [46, 52, 54, 56, 60, 64, 68, 74, 76, 80, 84, 88],
  [46, 52, 56, 60, 64, 68, 74, 76, 80, 84, 88],
  [46, 52, 56, 60, 64, 68, 76, 80, 84, 88],
  [464, 468, 472, 476, 482, 484, 488, 492, 494, 502, 968, 972, 976, 980, 992, 996, 1002, 1004, 1006],
  [462, 466, 470, 474, 478, 482, 484, 486, 490, 494, 498, 502],
  [464, 468, 472, 476, 482, 488, 492, 502, 968, 972, 976, 980, 990, 992, 996, 1000, 1002, 1004, 1006],
  [972, 976, 980, 992, 996, 1002, 1004, 1006, 1010, 1016, 1020, 1024, 1028, 1034, 1036, 1040, 1044, 1046, 1054],
  [976, 980, 1000, 1002, 1004, 1010, 1016, 1018, 1020, 1024, 1028, 1034, 1036, 1038, 1040, 1042, 1044, 1052, 1054],
  [462, 466, 470, 474, 478, 484, 486, 490, 494, 498],
  [976, 980, 996, 1000, 1002, 1004, 1010, 1016, 1018, 1020, 1024, 1028, 1034, 1036, 1038, 1040, 1044, 1052, 1054],
  [418, 422, 426, 430, 436, 442, 446, 456],
  [462, 466, 470, 474, 478, 482, 486, 490, 494, 498, 500],
  [282, 286, 306, 310, 312, 314, 318, 966, 968, 970, 974, 978, 988, 990, 992, 994, 998, 1006, 1010],
  [54, 58, 62, 74, 78, 82, 88, 966, 968, 972, 976, 980, 988, 990, 996, 1000, 1004, 1006, 1010],
  [276, 278, 282, 294, 296, 298, 302, 306, 310, 314, 316, 318, 320, 694, 702, 714, 718, 722, 726],
  [148, 150, 170, 174, 276, 278, 280, 282, 294, 296, 298, 300, 302, 304, 310, 314, 316, 318, 320],
  [278, 286, 294, 296, 302, 306, 310, 312, 314, 316, 318, 320, 598, 606, 610, 620, 622, 626, 630],
  [598, 620, 622, 626, 628, 692, 702, 704, 706, 708, 710, 716, 722, 724, 726, 728, 730, 732, 734],
  [140, 150, 154, 158, 164, 166, 170, 174, 180, 182, 598, 608, 612, 616, 620, 622, 632, 636, 638]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [417],
  [446, 442, 418, 426, 430, 422, 436],
  [441],
  [735],
  [1022, 1030, 1018, 1046, 1034, 1036, 1038, 1042, 1026, 1050],
  [1041],
  [733],
  [727],
  [711, 712, 708, 704, 724, 728, 730],
  [1017, 1026, 1046, 1034, 1036, 1038, 1042, 1018, 1022],
  [703, 694, 708, 712, 704, 724, 728, 730],
  [707, 694, 708, 712, 704, 690, 724, 728, 730],
  [628, 598, 622, 626, 692, 702, 704, 706, 708, 710, 716, 722, 724, 728, 730],
  [627],
  [693],
  [717],
  [694, 690, 708, 712, 704, 724, 728, 730, 628, 598, 622],
  [695, 622, 704, 598, 708, 628, 710, 724, 728, 730],
  [622, 712, 704, 598, 708, 724, 728, 730, 628],
  [457]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [439],
  [713, 628, 622, 598],
  [459],
  [973, 1020, 1016, 1018, 1024, 1028, 1034, 1036, 1038, 1042, 1044, 1052, 1054],
  [286, 306, 310, 312, 314, 316, 318, 320, 598, 606, 610, 620, 622, 630, 966, 968, 970, 974, 978, 988, 990, 992, 994, 998, 1006, 1010],
  [321, 310, 312, 314, 318, 966, 968, 970, 974, 978, 988, 990, 992, 994, 998, 1006, 1010],
  [175],
  [599],
  [302, 316, 296, 278, 310, 312, 286, 320, 606, 610, 620, 622, 630, 142, 156, 150, 138, 160, 176, 180, 170, 166, 282],
  [975],
  [1007],
  [307, 316, 310, 312, 286, 320, 606, 610, 620, 622, 630, 142, 156, 150, 138, 160, 176, 180, 170, 166],
  [279, 306, 286, 312, 310, 606, 610, 620, 622, 630, 320, 998, 316, 968, 970, 966, 978, 992, 988, 990, 994, 1010],
  [315, 278, 156, 150, 138, 160, 176, 180, 170, 166, 286, 320, 142, 310, 312, 316],
  [316, 320, 156, 150, 138, 160, 176, 180, 170, 166, 286, 142, 310, 312, 998, 606, 610, 620, 622, 630, 968, 970, 966, 978, 992, 988, 990, 994, 1010],
  [320, 310, 286, 312, 156, 150, 138, 160, 176, 180, 170, 166, 142, 998, 606, 610, 620, 622, 630, 968, 970, 966, 978, 992, 988, 990, 994, 1010],
  [310, 312, 966, 968, 970, 978, 988, 990, 992, 994, 998, 1010, 286, 156, 150, 138, 160, 176, 180, 170, 166, 142, 606, 610, 620, 622, 630],
  [312, 286, 966, 968, 970, 978, 988, 990, 992, 994, 998, 1010, 156, 150, 138, 160, 176, 180, 170, 166, 142, 606, 610, 620, 622, 630],
  [313, 148, 170, 150],
  [307, 316, 170, 278, 148, 310, 314, 150, 318, 320]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [316, 278, 170, 150, 148, 310, 314, 318, 320, 998, 606, 610, 620, 622, 630, 968, 970, 966, 978, 992, 988, 990, 994, 1010],
  [317, 318, 314, 312, 310, 998, 968, 970, 966, 978, 992, 988, 990, 994, 1010],
  [318, 320, 606, 610, 620, 622, 630, 310, 998, 968, 970, 966, 978, 992, 988, 990, 994, 1010, 170, 150, 148, 314],
  [320, 310, 606, 610, 620, 622, 630, 998, 968, 970, 966, 978, 992, 988, 990, 994, 1010, 170, 150, 148, 314],
  [310, 314, 966, 968, 970, 978, 988, 990, 992, 994, 998, 1010, 606, 610, 620, 622, 630, 170, 150, 148],
  [314, 148, 968, 970, 978, 988, 990, 992, 994, 998, 1010, 606, 610, 620, 622, 630, 170, 150, 966],
  [148, 970, 968, 978, 988, 990, 992, 994, 998, 1010, 606, 610, 620, 622, 630, 170, 150, 966],
  [715, 628, 622],
  [728, 724, 704, 694, 708, 622, 628],
  [723, 628, 622],
  [703],
  [171],
  [151],
  [621],
  [165],
  [159],
  [999],
  [977, 630, 968, 992, 1010, 148, 622, 606, 610],
  [991],
  [607]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [1003, 610, 1010, 968, 148, 992, 622, 630],
  [967],
  [611],
  [973, 148, 992, 968, 622, 630, 1010],
  [989, 972, 976, 992, 1002, 968, 1010],
  [1005, 148, 992, 968, 622, 630, 1010, 988],
  [971, 972, 976, 992, 1002, 968, 1004, 1010],
  [981, 148, 992, 968, 622, 630, 1010, 988, 970],
  [148, 976, 992, 968, 622, 630, 1010, 1002],
  [149, 636, 616, 622, 612, 608, 632],
  [148, 630, 968, 622, 992, 1010, 1002],
  [719, 628, 622],
  [695, 628, 622],
  [313],
  [979],
  [995, 1002, 976, 992, 996, 968, 1010],
  [631],
  [995],
  [623],
  [971]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [628, 287],
  [988, 156, 992, 1010, 968, 138, 160, 176, 166, 142, 180],
  [1002, 968, 992, 1010],
  [968, 992, 1010],
  [69],
  [1025, 1030, 1018, 1034, 1036, 1038, 1042, 1016],
  [1021],
  [1028, 1044, 976, 1002, 1004, 1010, 980, 1016, 1024, 1034, 1036, 996, 1054, 1046, 1018, 1038, 1042, 1052],
  [1029, 1042, 1030, 1046, 1034, 1036, 1038, 1018, 1016],
  [981],
  [1045, 1030, 1018, 1046, 1034, 1036, 1038, 1042, 1016],
  [969, 1054, 1002, 1010, 1044, 1016, 1024, 1034, 1036, 1028, 1046, 1018, 1038, 1042, 1052],
  [1051, 1044, 1002, 1010, 1028, 1016, 1024, 1034, 1036, 1046, 1018, 1038, 1042],
  [1055, 1030, 1018, 1046, 1034, 1036, 1038, 1042, 1050, 1016],
  [1053, 1030, 1018, 1046, 1034, 1036, 1038, 1042, 1050, 1016],
  [1030, 1028, 1002, 1010, 1016, 1034, 1036, 1046, 1018, 1038, 1042],
  [1028, 1002, 1010, 1016, 1034, 1036, 1046, 1018, 1038, 1042],
  [1029, 1042, 1046, 1034, 1036, 1038, 1018, 1016],
  [993, 1042, 1034, 1036, 1046, 1018, 1038, 1016],
  [1010, 1042, 1034, 1036, 1046, 1018, 1038, 1016]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [463, 972, 1004, 1002, 996, 968, 992, 976],
  [482, 488, 494, 502, 972, 468, 476, 484, 492, 968, 464, 976, 992, 996, 1002, 1004],
  [483],
  [471, 968, 992],
  [465],
  [475, 968, 992],
  [489, 474, 470, 502, 484, 462, 494],
  [491, 968, 992],
  [468, 492, 462, 484, 494, 502, 968, 470, 992],
  [469],
  [1038, 1018, 1002, 976, 1010, 1016, 1034, 1036, 996, 1000, 1004, 1046],
  [1039, 992, 1002, 1004, 1010, 996, 976, 972],
  [1046, 1016, 1002, 1004, 1010, 996, 992, 1034, 1036, 972, 976, 1000],
  [1016, 1036, 1002, 1034, 1010, 976, 1000, 1004, 996, 992, 972],
  [1036, 1034, 1002, 1010, 976, 1000, 1004, 996, 992, 972],
  [1034, 1002, 1010, 976, 1000, 1004, 996, 992, 972],
  [992, 492, 494, 502, 462, 470, 484],
  [1035],
  [502, 484, 474, 490, 470, 462, 494, 992],
  [484, 494, 474, 490, 462, 470, 992]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [494, 462, 470, 474, 490, 992],
  [973],
  [1010, 992],
  [992],
  [63],
  [57],
  [59],
  [47],
  [78, 54, 74, 88],
  [79],
  [81],
  [74, 88],
  [88],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 440 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 320 then (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))) else (if i < 380 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []))))) else (if i < 660 then (if i < 540 then (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []))) else (if i < 600 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD [])))) else (if i < 760 then (if i < 700 then (if i < 680 then rowsAtPart33[i-660]?.getD [] else rowsAtPart34[i-680]?.getD []) else (if i < 720 then rowsAtPart35[i-700]?.getD [] else (if i < 740 then rowsAtPart36[i-720]?.getD [] else rowsAtPart37[i-740]?.getD []))) else (if i < 820 then (if i < 780 then rowsAtPart38[i-760]?.getD [] else (if i < 800 then rowsAtPart39[i-780]?.getD [] else rowsAtPart40[i-800]?.getD [])) else (if i < 840 then rowsAtPart41[i-820]?.getD [] else (if i < 860 then rowsAtPart42[i-840]?.getD [] else rowsAtPart43[i-860]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 8),
  (1, 1, 0, 11),
  (1, 1, 0, 14),
  (1, 1, 0, 16),
  (1, 1, 0, 18),
  (1, 1, 0, 21),
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 8),
  (1, 1, 3, 11),
  (1, 1, 3, 14),
  (1, 1, 3, 16),
  (1, 1, 3, 18),
  (1, 1, 3, 21),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 15),
  (1, 1, 4, 16),
  (1, 1, 4, 17),
  (1, 1, 4, 19),
  (1, 1, 4, 21),
  (1, 1, 5, 6),
  (1, 1, 5, 8),
  (1, 1, 5, 11),
  (1, 1, 5, 14),
  (1, 1, 5, 16),
  (1, 1, 5, 18),
  (1, 1, 5, 21),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 14),
  (1, 1, 6, 15),
  (1, 1, 6, 16),
  (1, 1, 6, 17)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 6, 19),
  (1, 1, 7, 8),
  (1, 1, 7, 11),
  (1, 1, 7, 14),
  (1, 1, 7, 16),
  (1, 1, 7, 18),
  (1, 1, 7, 21),
  (1, 1, 8, 9),
  (1, 1, 8, 14),
  (1, 1, 8, 15),
  (1, 1, 8, 16),
  (1, 1, 8, 17),
  (1, 1, 8, 19),
  (1, 1, 9, 11),
  (1, 1, 9, 14),
  (1, 1, 9, 16),
  (1, 1, 9, 18),
  (1, 1, 9, 21),
  (1, 1, 11, 12),
  (1, 1, 11, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 11, 15),
  (1, 1, 11, 16),
  (1, 1, 11, 17),
  (1, 1, 11, 19),
  (1, 1, 11, 21),
  (1, 1, 14, 15),
  (1, 1, 14, 16),
  (1, 1, 14, 17),
  (1, 1, 14, 19),
  (1, 1, 14, 21),
  (1, 1, 15, 16),
  (1, 1, 15, 18),
  (1, 1, 15, 21),
  (1, 1, 16, 17),
  (1, 1, 16, 19),
  (1, 1, 16, 21),
  (1, 1, 17, 18),
  (1, 1, 17, 21),
  (1, 1, 18, 19),
  (1, 1, 19, 21)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 0, 5),
  (1, 3, 0, 6),
  (1, 3, 0, 10),
  (1, 3, 0, 13),
  (1, 3, 0, 16),
  (1, 3, 0, 18),
  (1, 3, 1, 5),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 10),
  (1, 3, 2, 13),
  (1, 3, 2, 16),
  (1, 3, 2, 18),
  (1, 3, 5, 6),
  (1, 3, 5, 8),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 11),
  (1, 3, 5, 13),
  (1, 3, 5, 14)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 5, 16),
  (1, 3, 5, 18),
  (1, 3, 5, 19),
  (1, 3, 5, 21),
  (1, 3, 5, 22),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 14),
  (1, 3, 6, 17),
  (1, 3, 6, 19),
  (1, 3, 7, 10),
  (1, 3, 7, 13),
  (1, 3, 7, 16),
  (1, 3, 7, 18),
  (1, 3, 9, 10),
  (1, 3, 9, 13),
  (1, 3, 9, 16),
  (1, 3, 9, 18),
  (1, 3, 10, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 3, 10, 14),
  (1, 3, 10, 17),
  (1, 3, 10, 19),
  (1, 3, 11, 13),
  (1, 3, 11, 16),
  (1, 3, 11, 18),
  (1, 3, 13, 14),
  (1, 3, 13, 17),
  (1, 3, 13, 19),
  (1, 3, 14, 16),
  (1, 3, 14, 18),
  (1, 3, 16, 17),
  (1, 3, 16, 19),
  (1, 3, 17, 18),
  (1, 3, 18, 19),
  (1, 6, 0, 5),
  (1, 6, 0, 15),
  (1, 6, 0, 18),
  (1, 6, 1, 3),
  (1, 6, 1, 5)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 1, 15),
  (1, 6, 1, 17),
  (1, 6, 1, 18),
  (1, 6, 1, 19),
  (1, 6, 1, 20),
  (1, 6, 1, 21),
  (1, 6, 2, 5),
  (1, 6, 2, 15),
  (1, 6, 2, 18),
  (1, 6, 3, 5),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 13),
  (1, 6, 3, 15),
  (1, 6, 3, 17),
  (1, 6, 3, 18),
  (1, 6, 3, 19),
  (1, 6, 3, 20),
  (1, 6, 3, 21),
  (1, 6, 3, 22)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 17),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 20),
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 9, 15),
  (1, 6, 9, 17),
  (1, 6, 9, 18),
  (1, 6, 10, 15),
  (1, 6, 10, 17),
  (1, 6, 10, 18),
  (1, 6, 10, 19)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 10, 20),
  (1, 6, 10, 21),
  (1, 6, 11, 15),
  (1, 6, 11, 18),
  (1, 6, 12, 15),
  (1, 6, 12, 18),
  (1, 6, 12, 19),
  (1, 6, 12, 21),
  (1, 6, 13, 15),
  (1, 6, 13, 17),
  (1, 6, 13, 18),
  (1, 6, 13, 19),
  (1, 6, 13, 20),
  (1, 6, 13, 21),
  (1, 6, 14, 15),
  (1, 6, 15, 17),
  (1, 6, 15, 18),
  (1, 6, 15, 19),
  (1, 6, 15, 20),
  (1, 6, 15, 21)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 15, 22),
  (1, 6, 17, 18),
  (1, 6, 17, 19),
  (1, 6, 17, 20),
  (1, 6, 17, 21),
  (1, 6, 17, 22),
  (1, 6, 18, 19),
  (1, 6, 18, 20),
  (1, 6, 18, 21),
  (1, 6, 18, 22),
  (1, 6, 19, 20),
  (1, 6, 19, 22),
  (1, 6, 20, 21),
  (1, 6, 21, 22),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 11),
  (1, 9, 1, 14)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 1, 16),
  (1, 9, 1, 21),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 21),
  (1, 9, 2, 22),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 21),
  (1, 9, 4, 22),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 21),
  (1, 9, 6, 22),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 21),
  (1, 9, 8, 22),
  (1, 9, 11, 12),
  (1, 9, 11, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 11, 21),
  (1, 9, 11, 22),
  (1, 9, 12, 14),
  (1, 9, 12, 16),
  (1, 9, 12, 21),
  (1, 9, 13, 14),
  (1, 9, 13, 16),
  (1, 9, 14, 21),
  (1, 9, 14, 22),
  (1, 9, 16, 21),
  (1, 9, 16, 22),
  (1, 9, 17, 21),
  (1, 9, 20, 21),
  (1, 10, 1, 2),
  (1, 10, 1, 4),
  (1, 10, 1, 6),
  (1, 10, 1, 8),
  (1, 10, 1, 11),
  (1, 10, 1, 12),
  (1, 10, 1, 14)
]

def keysAtPart13 : Array (Key) := #[
  (1, 10, 1, 16),
  (1, 10, 1, 17),
  (1, 10, 1, 21),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 12),
  (1, 10, 2, 13),
  (1, 10, 2, 15),
  (1, 10, 2, 17),
  (1, 10, 2, 19),
  (1, 10, 3, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 14),
  (1, 10, 3, 16),
  (1, 10, 3, 21)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 4, 15),
  (1, 10, 4, 17),
  (1, 10, 4, 19),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 14),
  (1, 10, 5, 16),
  (1, 10, 5, 17),
  (1, 10, 5, 21),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 6, 13),
  (1, 10, 6, 15)
]

def keysAtPart15 : Array (Key) := #[
  (1, 10, 6, 17),
  (1, 10, 6, 19),
  (1, 10, 7, 8),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 14),
  (1, 10, 7, 16),
  (1, 10, 7, 17),
  (1, 10, 7, 21),
  (1, 10, 8, 9),
  (1, 10, 8, 13),
  (1, 10, 8, 15),
  (1, 10, 8, 17),
  (1, 10, 8, 19),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 14),
  (1, 10, 9, 16),
  (1, 10, 9, 21),
  (1, 10, 11, 12)
]

def keysAtPart16 : Array (Key) := #[
  (1, 10, 11, 13),
  (1, 10, 11, 15),
  (1, 10, 11, 17),
  (1, 10, 11, 19),
  (1, 10, 12, 13),
  (1, 10, 12, 15),
  (1, 10, 12, 19),
  (1, 10, 12, 20),
  (1, 10, 13, 14),
  (1, 10, 13, 16),
  (1, 10, 13, 21),
  (1, 10, 14, 15),
  (1, 10, 14, 17),
  (1, 10, 14, 19),
  (1, 10, 15, 16),
  (1, 10, 15, 17),
  (1, 10, 15, 21),
  (1, 10, 16, 17),
  (1, 10, 16, 19),
  (1, 10, 17, 21)
]

def keysAtPart17 : Array (Key) := #[
  (1, 10, 19, 21),
  (1, 13, 0, 4),
  (1, 13, 0, 5),
  (1, 13, 0, 6),
  (1, 13, 0, 7),
  (1, 13, 0, 8),
  (1, 13, 0, 9),
  (1, 13, 0, 11),
  (1, 13, 0, 14),
  (1, 13, 0, 15),
  (1, 13, 0, 16),
  (1, 13, 0, 17),
  (1, 13, 0, 18),
  (1, 13, 0, 19),
  (1, 13, 0, 20),
  (1, 13, 4, 5),
  (1, 13, 4, 7),
  (1, 13, 4, 9),
  (1, 13, 4, 12),
  (1, 13, 4, 15)
]

def keysAtPart18 : Array (Key) := #[
  (1, 13, 4, 17),
  (1, 13, 4, 19),
  (1, 13, 5, 6),
  (1, 13, 5, 11),
  (1, 13, 5, 12),
  (1, 13, 5, 14),
  (1, 13, 5, 15),
  (1, 13, 5, 16),
  (1, 13, 6, 7),
  (1, 13, 6, 9),
  (1, 13, 6, 12),
  (1, 13, 6, 15),
  (1, 13, 6, 17),
  (1, 13, 6, 19),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 7, 14),
  (1, 13, 7, 15),
  (1, 13, 7, 16),
  (1, 13, 8, 12)
]

def keysAtPart19 : Array (Key) := #[
  (1, 13, 9, 11),
  (1, 13, 9, 12),
  (1, 13, 9, 14),
  (1, 13, 9, 15),
  (1, 13, 9, 16),
  (1, 13, 11, 12),
  (1, 13, 11, 15),
  (1, 13, 11, 17),
  (1, 13, 11, 19),
  (1, 13, 12, 14),
  (1, 13, 12, 15),
  (1, 13, 12, 16),
  (1, 13, 12, 17),
  (1, 13, 12, 18),
  (1, 13, 12, 19),
  (1, 13, 12, 20),
  (1, 13, 14, 15),
  (1, 13, 14, 17),
  (1, 13, 14, 19),
  (1, 13, 15, 16)
]

def keysAtPart20 : Array (Key) := #[
  (1, 13, 15, 17),
  (1, 13, 15, 19),
  (1, 13, 15, 20),
  (1, 13, 16, 17),
  (1, 13, 16, 19),
  (1, 15, 0, 1),
  (1, 15, 0, 6),
  (1, 15, 0, 8),
  (1, 15, 0, 10),
  (1, 15, 0, 13),
  (1, 15, 0, 16),
  (1, 15, 0, 18),
  (1, 15, 0, 20),
  (1, 15, 0, 21),
  (1, 15, 0, 22),
  (1, 15, 1, 2),
  (1, 15, 1, 7),
  (1, 15, 1, 9),
  (1, 15, 1, 11),
  (1, 15, 1, 12)
]

def keysAtPart21 : Array (Key) := #[
  (1, 15, 1, 14),
  (1, 15, 1, 17),
  (1, 15, 1, 19),
  (1, 15, 2, 6),
  (1, 15, 2, 7),
  (1, 15, 2, 8),
  (1, 15, 2, 9),
  (1, 15, 2, 10),
  (1, 15, 2, 13),
  (1, 15, 2, 14),
  (1, 15, 2, 16),
  (1, 15, 2, 17),
  (1, 15, 2, 18),
  (1, 15, 2, 19),
  (1, 15, 2, 20),
  (1, 15, 2, 21),
  (1, 15, 2, 22),
  (1, 15, 6, 7),
  (1, 15, 6, 9),
  (1, 15, 6, 11)
]

def keysAtPart22 : Array (Key) := #[
  (1, 15, 6, 12),
  (1, 15, 6, 14),
  (1, 15, 6, 17),
  (1, 15, 6, 19),
  (1, 15, 7, 11),
  (1, 15, 7, 12),
  (1, 15, 7, 13),
  (1, 15, 7, 14),
  (1, 15, 7, 16),
  (1, 15, 7, 18),
  (1, 15, 7, 21),
  (1, 15, 7, 22),
  (1, 15, 8, 11),
  (1, 15, 8, 12),
  (1, 15, 8, 14),
  (1, 15, 9, 11),
  (1, 15, 9, 12),
  (1, 15, 9, 13),
  (1, 15, 9, 14),
  (1, 15, 9, 16)
]

def keysAtPart23 : Array (Key) := #[
  (1, 15, 9, 18),
  (1, 15, 9, 21),
  (1, 15, 9, 22),
  (1, 15, 10, 11),
  (1, 15, 10, 12),
  (1, 15, 10, 14),
  (1, 15, 11, 13),
  (1, 15, 11, 16),
  (1, 15, 11, 17),
  (1, 15, 11, 18),
  (1, 15, 11, 19),
  (1, 15, 11, 20),
  (1, 15, 11, 21),
  (1, 15, 11, 22),
  (1, 15, 12, 13),
  (1, 15, 12, 16),
  (1, 15, 12, 17),
  (1, 15, 12, 18),
  (1, 15, 12, 19),
  (1, 15, 12, 20)
]

def keysAtPart24 : Array (Key) := #[
  (1, 15, 12, 21),
  (1, 15, 12, 22),
  (1, 15, 13, 14),
  (1, 15, 13, 17),
  (1, 15, 13, 19),
  (1, 15, 14, 16),
  (1, 15, 14, 17),
  (1, 15, 14, 18),
  (1, 15, 14, 19),
  (1, 15, 14, 20),
  (1, 15, 14, 21),
  (1, 15, 14, 22),
  (1, 15, 16, 17),
  (1, 15, 16, 19),
  (1, 15, 17, 18),
  (1, 15, 17, 21),
  (1, 15, 17, 22),
  (1, 15, 18, 19),
  (1, 15, 19, 21),
  (1, 15, 19, 22)
]

def keysAtPart25 : Array (Key) := #[
  (1, 15, 20, 21),
  (1, 15, 20, 22),
  (1, 21, 0, 1),
  (1, 21, 0, 3),
  (1, 21, 0, 5),
  (1, 21, 0, 7),
  (1, 21, 0, 13),
  (1, 21, 0, 15),
  (1, 21, 0, 18),
  (1, 21, 0, 19),
  (1, 21, 0, 22),
  (1, 21, 1, 2),
  (1, 21, 1, 3),
  (1, 21, 1, 4),
  (1, 21, 1, 5),
  (1, 21, 1, 6),
  (1, 21, 1, 7),
  (1, 21, 1, 12),
  (1, 21, 1, 13),
  (1, 21, 1, 14)
]

def keysAtPart26 : Array (Key) := #[
  (1, 21, 1, 15),
  (1, 21, 1, 16),
  (1, 21, 1, 17),
  (1, 21, 1, 18),
  (1, 21, 1, 19),
  (1, 21, 1, 20),
  (1, 21, 1, 22),
  (1, 21, 2, 3),
  (1, 21, 2, 5),
  (1, 21, 2, 7),
  (1, 21, 2, 13),
  (1, 21, 2, 15),
  (1, 21, 2, 18),
  (1, 21, 2, 19),
  (1, 21, 2, 22),
  (1, 21, 3, 4),
  (1, 21, 3, 5),
  (1, 21, 3, 6),
  (1, 21, 3, 7),
  (1, 21, 3, 11)
]

def keysAtPart27 : Array (Key) := #[
  (1, 21, 3, 12),
  (1, 21, 3, 13),
  (1, 21, 3, 14),
  (1, 21, 3, 16),
  (1, 21, 3, 17),
  (1, 21, 3, 18),
  (1, 21, 3, 19),
  (1, 21, 3, 20),
  (1, 21, 3, 22),
  (1, 21, 4, 5),
  (1, 21, 4, 7),
  (1, 21, 4, 13),
  (1, 21, 4, 15),
  (1, 21, 4, 18),
  (1, 21, 4, 19),
  (1, 21, 4, 22),
  (1, 21, 5, 6),
  (1, 21, 5, 11),
  (1, 21, 5, 12),
  (1, 21, 5, 13)
]

def keysAtPart28 : Array (Key) := #[
  (1, 21, 5, 14),
  (1, 21, 5, 16),
  (1, 21, 5, 20),
  (1, 21, 5, 22),
  (1, 21, 6, 7),
  (1, 21, 6, 13),
  (1, 21, 6, 15),
  (1, 21, 6, 18),
  (1, 21, 6, 19),
  (1, 21, 6, 22),
  (1, 21, 7, 11),
  (1, 21, 7, 12),
  (1, 21, 7, 13),
  (1, 21, 7, 14),
  (1, 21, 7, 16),
  (1, 21, 7, 20),
  (1, 21, 7, 22),
  (1, 21, 11, 13),
  (1, 21, 11, 15),
  (1, 21, 11, 18)
]

def keysAtPart29 : Array (Key) := #[
  (1, 21, 11, 19),
  (1, 21, 12, 13),
  (1, 21, 12, 15),
  (1, 21, 12, 18),
  (1, 21, 12, 19),
  (1, 21, 12, 22),
  (1, 21, 13, 14),
  (1, 21, 13, 15),
  (1, 21, 13, 16),
  (1, 21, 13, 17),
  (1, 21, 13, 18),
  (1, 21, 13, 19),
  (1, 21, 13, 20),
  (1, 21, 13, 22),
  (1, 21, 14, 15),
  (1, 21, 14, 18),
  (1, 21, 14, 19),
  (1, 21, 14, 22),
  (1, 21, 15, 16),
  (1, 21, 15, 20)
]

def keysAtPart30 : Array (Key) := #[
  (1, 21, 15, 22),
  (1, 21, 16, 18),
  (1, 21, 16, 19),
  (1, 21, 16, 22),
  (1, 21, 17, 22),
  (1, 21, 18, 20),
  (1, 21, 18, 22),
  (1, 21, 19, 20),
  (1, 21, 19, 22),
  (1, 21, 20, 22),
  (1, 22, 2, 3),
  (1, 22, 2, 4),
  (1, 22, 2, 5),
  (1, 22, 2, 7),
  (1, 22, 2, 9),
  (1, 22, 2, 13),
  (1, 22, 2, 14),
  (1, 22, 2, 15),
  (1, 22, 2, 17),
  (1, 22, 2, 19)
]

def keysAtPart31 : Array (Key) := #[
  (1, 22, 2, 20),
  (1, 22, 3, 4),
  (1, 22, 3, 6),
  (1, 22, 3, 8),
  (1, 22, 3, 11),
  (1, 22, 3, 12),
  (1, 22, 3, 14),
  (1, 22, 3, 16),
  (1, 22, 3, 17),
  (1, 22, 3, 21),
  (1, 22, 4, 5),
  (1, 22, 4, 7),
  (1, 22, 4, 9),
  (1, 22, 4, 11),
  (1, 22, 4, 12),
  (1, 22, 4, 13),
  (1, 22, 4, 15),
  (1, 22, 4, 17),
  (1, 22, 4, 19),
  (1, 22, 5, 6)
]

def keysAtPart32 : Array (Key) := #[
  (1, 22, 5, 8),
  (1, 22, 5, 11),
  (1, 22, 5, 12),
  (1, 22, 5, 14),
  (1, 22, 5, 16),
  (1, 22, 5, 20),
  (1, 22, 5, 21),
  (1, 22, 6, 7),
  (1, 22, 6, 9),
  (1, 22, 6, 13),
  (1, 22, 6, 15),
  (1, 22, 6, 17),
  (1, 22, 6, 19),
  (1, 22, 7, 8),
  (1, 22, 7, 11),
  (1, 22, 7, 12),
  (1, 22, 7, 14),
  (1, 22, 7, 16),
  (1, 22, 7, 20),
  (1, 22, 7, 21)
]

def keysAtPart33 : Array (Key) := #[
  (1, 22, 8, 9),
  (1, 22, 8, 13),
  (1, 22, 8, 15),
  (1, 22, 8, 17),
  (1, 22, 8, 19),
  (1, 22, 9, 11),
  (1, 22, 9, 12),
  (1, 22, 9, 14),
  (1, 22, 9, 16),
  (1, 22, 9, 20),
  (1, 22, 9, 21),
  (1, 22, 11, 12),
  (1, 22, 11, 13),
  (1, 22, 11, 14),
  (1, 22, 11, 15),
  (1, 22, 11, 17),
  (1, 22, 11, 19),
  (1, 22, 11, 20),
  (1, 22, 12, 13),
  (1, 22, 12, 14)
]

def keysAtPart34 : Array (Key) := #[
  (1, 22, 12, 15),
  (1, 22, 12, 17),
  (1, 22, 12, 19),
  (1, 22, 12, 20),
  (1, 22, 13, 14),
  (1, 22, 13, 16),
  (1, 22, 13, 17),
  (1, 22, 13, 21),
  (1, 22, 14, 15),
  (1, 22, 14, 17),
  (1, 22, 14, 19),
  (1, 22, 15, 16),
  (1, 22, 15, 17),
  (1, 22, 15, 20),
  (1, 22, 15, 21),
  (1, 22, 16, 17),
  (1, 22, 16, 19),
  (1, 22, 17, 20),
  (1, 22, 17, 21),
  (1, 22, 19, 20)
]

def keysAtPart35 : Array (Key) := #[
  (1, 22, 19, 21),
  (2, 2706005, 0, 0),
  (2, 1751723, 0, 0),
  (2, 3365205, 0, 0),
  (2, 6304771, 0, 0),
  (2, 692909, 0, 0),
  (2, 1747627, 0, 0),
  (2, 2878141, 0, 0),
  (2, 8044463, 0, 0),
  (2, 1137237, 0, 0),
  (2, 219221, 0, 0),
  (2, 707253, 0, 0),
  (2, 1749675, 0, 0),
  (2, 703151, 0, 0),
  (2, 1727157, 0, 0),
  (2, 2775733, 0, 0),
  (2, 2738773, 0, 0),
  (2, 8028079, 0, 0),
  (2, 1269077, 0, 0),
  (2, 780989, 0, 0)
]

def keysAtPart36 : Array (Key) := #[
  (2, 2880189, 0, 0),
  (2, 2812605, 0, 0),
  (2, 2812589, 0, 0),
  (2, 2796205, 0, 0),
  (2, 6510933, 0, 0),
  (2, 6994603, 0, 0),
  (2, 6375765, 0, 0),
  (2, 2316631, 0, 0),
  (2, 3275103, 0, 0),
  (2, 4895403, 0, 0),
  (2, 3242335, 0, 0),
  (2, 2182485, 0, 0),
  (2, 5941931, 0, 0),
  (2, 5340759, 0, 0),
  (2, 5938859, 0, 0),
  (2, 8040331, 0, 0),
  (2, 8028047, 0, 0),
  (2, 88157, 0, 0),
  (2, 55309, 0, 0),
  (2, 1710765, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 360 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))))) else (if i < 540 then (if i < 440 then (if i < 400 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0)) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else keysAtPart21[i-420]?.getD (3,0,0,0))) else (if i < 480 then (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0)) else (if i < 500 then keysAtPart24[i-480]?.getD (3,0,0,0) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0))))) else (if i < 640 then (if i < 580 then (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0)) else (if i < 600 then keysAtPart29[i-580]?.getD (3,0,0,0) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else keysAtPart31[i-620]?.getD (3,0,0,0)))) else (if i < 680 then (if i < 660 then keysAtPart32[i-640]?.getD (3,0,0,0) else keysAtPart33[i-660]?.getD (3,0,0,0)) else (if i < 700 then keysAtPart34[i-680]?.getD (3,0,0,0) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else keysAtPart36[i-720]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(214, 419), (215, 423), (216, 427), (217, 431), (218, 437), (219, 443), (220, 447), (221, 457), (731, 0)],
  [(731, 456), (244, 439), (251, 449), (252, 455), (718, 0)],
  [(223, 419), (227, 423), (231, 427), (235, 431), (239, 437), (245, 443), (246, 447), (741, 0)],
  [(414, 691), (436, 695), (451, 705), (462, 709), (473, 713), (481, 715), (491, 719), (496, 725), (499, 729), (501, 731), (714, 0)],
  [(702, 1052), (713, 1016), (620, 0)],
  [(616, 1017), (626, 1019), (643, 1023), (656, 1027), (667, 1031), (673, 1035), (679, 1037), (684, 1039), (688, 1043), (689, 1047), (690, 1051), (713, 0)],
  [(413, 691), (435, 695), (450, 705), (461, 709), (472, 713), (480, 715), (490, 719), (495, 725), (498, 729), (500, 731), (714, 0)],
  [(746, 733), (411, 691), (432, 695), (449, 705), (460, 709), (469, 713), (477, 715), (487, 719), (494, 725), (497, 729), (715, 0)],
  [(408, 691), (427, 695), (464, 715), (465, 719), (714, 0)],
  [(614, 1031), (619, 1051), (744, 0)],
  [(406, 691), (440, 715), (441, 719), (714, 0)],
  [(453, 715), (454, 719), (714, 0)],
  [(743, 735), (746, 733), (747, 727), (738, 620), (363, 609), (374, 613), (380, 617), (387, 633), (388, 637), (705, 0)],
  [(348, 599), (365, 609), (376, 613), (382, 617), (389, 623), (396, 629), (397, 633), (398, 637), (705, 0)],
  [(746, 733), (405, 691), (415, 695), (416, 705), (417, 709), (418, 713), (419, 715), (420, 719), (421, 725), (422, 729), (715, 0)],
  [(746, 733), (409, 691), (428, 695), (446, 705), (457, 709), (466, 713), (474, 715), (482, 719), (483, 725), (484, 729), (715, 0)],
  [(753, 627), (754, 693), (755, 717), (748, 711), (750, 703), (751, 707), (752, 722), (475, 715), (485, 719), (714, 0)],
  [(753, 627), (754, 693), (755, 717), (423, 703), (425, 707), (430, 723), (752, 0)],
  [(753, 627), (754, 693), (755, 717), (748, 711), (757, 695), (750, 703), (756, 690), (407, 707), (410, 723), (752, 0)],
  [(224, 419), (228, 423), (232, 427), (236, 431), (240, 437), (247, 443), (249, 447), (741, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(759, 457), (222, 419), (226, 423), (230, 427), (234, 431), (238, 437), (242, 443), (243, 447), (731, 0)],
  [(753, 627), (754, 693), (755, 717), (439, 703), (444, 705), (452, 707), (455, 709), (463, 711), (467, 723), (468, 725), (470, 729), (471, 731), (752, 0)],
  [(759, 457), (225, 419), (229, 423), (233, 427), (237, 431), (241, 437), (248, 443), (250, 447), (731, 0)],
  [(745, 1041), (536, 977), (538, 981), (544, 1001), (545, 1003), (546, 1005), (548, 1011), (728, 0)],
  [(753, 627), (733, 282), (138, 279), (150, 295), (151, 297), (152, 303), (737, 0)],
  [(159, 283), (172, 287), (200, 307), (733, 0)],
  [(85, 139), (92, 143), (101, 149), (114, 153), (118, 157), (125, 161), (130, 167), (133, 173), (134, 177), (711, 0)],
  [(740, 417), (742, 441), (753, 627), (759, 457), (760, 439), (762, 459), (341, 607), (342, 609), (343, 611), (344, 613), (345, 615), (346, 617), (347, 621), (349, 629), (350, 631), (351, 633), (352, 635), (353, 637), (354, 639), (704, 0)],
  [(716, 300), (184, 307), (186, 315), (187, 319), (709, 0)],
  [(513, 969), (535, 973), (549, 977), (550, 981), (551, 993), (552, 997), (553, 1003), (554, 1005), (555, 1011), (703, 0)],
  [(525, 969), (547, 973), (562, 977), (575, 981), (592, 993), (599, 997), (605, 1003), (607, 1005), (609, 1011), (703, 0)],
  [(140, 279), (153, 283), (176, 297), (188, 303), (768, 0)],
  [(769, 975), (770, 1007), (138, 283), (143, 315), (145, 319), (733, 0)],
  [(156, 283), (179, 297), (186, 301), (191, 303), (716, 0)],
  [(767, 599), (769, 975), (770, 1007), (771, 307), (772, 279), (773, 315), (764, 318), (158, 283), (181, 297), (193, 303), (768, 0)],
  [(774, 316), (144, 279), (157, 283), (180, 297), (192, 303), (198, 307), (210, 315), (212, 319), (709, 0)],
  [(769, 975), (770, 1007), (775, 320), (159, 283), (200, 307), (211, 315), (213, 319), (733, 0)],
  [(776, 310), (141, 279), (154, 283), (174, 295), (177, 297), (189, 303), (195, 307), (202, 315), (203, 317), (204, 319), (205, 321), (710, 0)],
  [(137, 277), (142, 279), (148, 281), (155, 283), (168, 287), (175, 295), (178, 297), (183, 299), (185, 301), (190, 303), (196, 307), (201, 311), (206, 315), (207, 317), (208, 319), (209, 321), (708, 0)],
  [(766, 175), (136, 277), (147, 281), (153, 283), (166, 287), (173, 295), (176, 297), (182, 299), (184, 301), (188, 303), (194, 305), (717, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(766, 175), (767, 599), (769, 975), (770, 1007), (778, 313), (779, 307), (764, 286), (135, 277), (146, 281), (149, 283), (160, 295), (161, 297), (162, 299), (163, 301), (164, 303), (165, 305), (736, 0)],
  [(769, 975), (770, 1007), (157, 283), (170, 287), (198, 307), (733, 0)],
  [(769, 975), (770, 1007), (778, 313), (781, 317), (780, 278), (138, 283), (139, 287), (140, 307), (733, 0)],
  [(778, 313), (782, 318), (145, 279), (158, 283), (171, 287), (181, 297), (187, 301), (193, 303), (199, 307), (212, 317), (701, 0)],
  [(769, 975), (770, 1007), (778, 313), (783, 320), (213, 319), (765, 0)],
  [(778, 313), (784, 310), (141, 279), (154, 283), (167, 287), (174, 295), (177, 297), (189, 303), (195, 307), (203, 317), (204, 319), (205, 321), (710, 0)],
  [(778, 313), (785, 314), (143, 279), (156, 283), (169, 287), (179, 297), (186, 301), (191, 303), (197, 307), (202, 311), (210, 317), (211, 321), (701, 0)],
  [(753, 627), (754, 693), (755, 717), (767, 599), (440, 703), (445, 705), (453, 707), (456, 709), (464, 711), (475, 723), (476, 725), (478, 729), (479, 731), (752, 0)],
  [(746, 733), (767, 599), (787, 715), (761, 713), (758, 730), (412, 691), (489, 719), (715, 0)],
  [(746, 733), (410, 691), (430, 695), (448, 705), (459, 709), (467, 713), (475, 715), (485, 719), (492, 725), (493, 729), (715, 0)],
  [(746, 733), (406, 691), (423, 695), (437, 705), (438, 709), (439, 713), (440, 715), (441, 719), (442, 725), (443, 729), (715, 0)],
  [(84, 139), (91, 143), (100, 149), (113, 153), (117, 157), (124, 161), (129, 167), (131, 173), (132, 177), (711, 0)],
  [(81, 139), (88, 143), (93, 149), (105, 153), (106, 157), (107, 161), (108, 167), (109, 173), (110, 177), (711, 0)],
  [(767, 599), (363, 609), (374, 613), (380, 617), (385, 623), (386, 629), (387, 633), (388, 637), (705, 0)],
  [(83, 139), (90, 143), (98, 149), (112, 153), (116, 157), (123, 161), (126, 167), (127, 173), (128, 177), (711, 0)],
  [(82, 139), (89, 143), (96, 149), (111, 153), (115, 157), (119, 161), (120, 167), (121, 173), (122, 177), (711, 0)],
  [(521, 969), (543, 973), (561, 977), (574, 981), (588, 993), (598, 997), (601, 1003), (602, 1005), (603, 1011), (703, 0)],
  [(791, 171), (792, 151), (793, 621), (796, 999), (504, 967), (528, 971), (556, 979), (557, 989), (558, 991), (560, 995), (786, 0)],
  [(517, 969), (540, 973), (558, 977), (571, 981), (581, 993), (582, 997), (583, 1003), (584, 1005), (585, 1011), (703, 0)],
  [(767, 599), (355, 609), (356, 613), (357, 617), (358, 623), (359, 629), (360, 633), (361, 637), (705, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(791, 171), (792, 151), (793, 621), (796, 999), (798, 991), (799, 607), (508, 967), (532, 971), (567, 979), (579, 989), (595, 995), (786, 0)],
  [(502, 969), (503, 973), (504, 977), (505, 981), (506, 993), (507, 997), (508, 1003), (509, 1005), (510, 1011), (703, 0)],
  [(767, 599), (362, 609), (368, 613), (369, 617), (370, 623), (371, 629), (372, 633), (373, 637), (705, 0)],
  [(791, 171), (792, 151), (793, 621), (796, 999), (798, 991), (799, 607), (801, 967), (802, 611), (527, 971), (537, 979), (539, 989), (542, 995), (786, 0)],
  [(570, 981), (578, 997), (580, 1005), (703, 0)],
  [(791, 171), (792, 151), (793, 621), (796, 999), (798, 991), (799, 607), (801, 967), (802, 611), (533, 971), (568, 979), (596, 995), (786, 0)],
  [(529, 981), (531, 997), (703, 0)],
  [(791, 171), (792, 151), (793, 621), (796, 999), (798, 991), (799, 607), (801, 967), (802, 611), (564, 979), (573, 995), (786, 0)],
  [(791, 171), (792, 151), (793, 621), (796, 999), (798, 991), (799, 607), (801, 967), (802, 611), (803, 973), (804, 989), (805, 1005), (806, 971), (807, 981), (703, 996), (566, 979), (594, 995), (786, 0)],
  [(766, 175), (767, 599), (791, 171), (792, 151), (793, 621), (794, 165), (795, 159), (86, 141), (94, 155), (99, 167), (103, 181), (104, 183), (705, 628), (739, 638), (402, 0)],
  [(799, 607), (802, 611), (808, 976), (797, 0)],
  [(429, 695), (447, 705), (458, 709), (486, 725), (488, 729), (788, 0)],
  [(743, 735), (746, 733), (747, 727), (753, 627), (754, 693), (755, 717), (767, 599), (790, 703), (793, 621), (424, 705), (425, 707), (426, 709), (427, 711), (430, 723), (431, 725), (433, 729), (434, 731), (738, 0)],
  [(137, 277), (142, 279), (148, 281), (155, 283), (168, 287), (175, 295), (178, 297), (183, 299), (185, 301), (190, 303), (196, 307), (201, 311), (206, 315), (207, 317), (208, 319), (209, 321), (708, 0)],
  [(515, 969), (537, 973), (556, 977), (564, 981), (565, 993), (566, 997), (567, 1003), (568, 1005), (569, 1011), (703, 0)],
  [(542, 973), (573, 981), (596, 1005), (703, 0)],
  [(767, 599), (367, 609), (378, 613), (384, 617), (391, 623), (399, 629), (403, 633), (404, 637), (705, 0)],
  [(519, 969), (560, 977), (586, 993), (594, 997), (595, 1003), (597, 1011), (815, 0)],
  [(740, 417), (742, 441), (753, 627), (759, 457), (760, 439), (762, 459), (793, 621), (799, 607), (802, 611), (816, 631), (364, 609), (375, 613), (379, 615), (381, 617), (390, 629), (392, 633), (393, 635), (394, 637), (395, 639), (704, 0)],
  [(511, 969), (527, 973), (528, 977), (529, 981), (530, 993), (531, 997), (532, 1003), (533, 1005), (534, 1011), (703, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(747, 727), (790, 703), (818, 623), (135, 277), (139, 279), (149, 283), (160, 295), (161, 297), (162, 299), (164, 303), (166, 307), (167, 311), (169, 315), (170, 317), (171, 319), (172, 321), (787, 715), (789, 723), (811, 719), (812, 695), (735, 0)],
  [(791, 171), (792, 151), (793, 621), (796, 999), (798, 991), (799, 607), (801, 967), (802, 611), (813, 313), (814, 979), (816, 631), (817, 995), (818, 623), (819, 971), (777, 286), (786, 148), (820, 628), (366, 609), (377, 613), (383, 617), (400, 633), (401, 637), (809, 0)],
  [(816, 631), (818, 623), (810, 148), (80, 139), (87, 143), (95, 157), (97, 161), (99, 167), (102, 177), (103, 181), (821, 988), (539, 973), (557, 977), (804, 0)],
  [(802, 611), (816, 631), (818, 623), (822, 1002), (579, 989), (800, 148), (80, 139), (87, 143), (95, 157), (97, 161), (99, 167), (102, 177), (103, 181), (821, 0)],
  [(3, 47), (11, 53), (21, 55), (29, 57), (42, 61), (53, 65), (58, 71), (59, 75), (60, 77), (61, 79), (62, 81), (63, 85), (64, 89), (720, 0)],
  [(639, 1023), (647, 1027), (651, 1047), (652, 1051), (713, 0)],
  [(611, 1017), (621, 1019), (630, 1023), (631, 1027), (632, 1031), (633, 1035), (634, 1037), (635, 1039), (636, 1043), (637, 1047), (638, 1051), (713, 0)],
  [(745, 1041), (770, 1007), (826, 1021), (728, 1000), (763, 973), (589, 993), (727, 0)],
  [(640, 1023), (653, 1027), (664, 1051), (713, 0)],
  [(516, 969), (572, 993), (576, 1011), (823, 0)],
  [(644, 1023), (657, 1027), (696, 1051), (713, 0)],
  [(745, 1041), (770, 1007), (826, 1021), (829, 981), (512, 973), (514, 977), (518, 993), (520, 997), (524, 1005), (727, 0)],
  [(829, 981), (699, 1053), (700, 1055), (831, 969), (822, 992), (559, 977), (587, 997), (591, 1005), (827, 0)],
  [(646, 1023), (659, 1027), (713, 0)],
  [(645, 1023), (658, 1027), (713, 0)],
  [(829, 981), (825, 1025), (830, 1045), (832, 1051), (833, 1055), (834, 1053), (831, 969), (822, 992), (559, 977), (587, 997), (591, 1005), (827, 0)],
  [(829, 981), (835, 1030), (648, 1025), (668, 1045), (669, 1053), (670, 1055), (831, 969), (822, 992), (559, 977), (587, 997), (591, 1005), (827, 0)],
  [(660, 1031), (828, 0)],
  [(590, 1003), (593, 1011), (837, 1029), (836, 0)],
  [(837, 1029), (838, 993), (836, 1002), (823, 968), (523, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(770, 1007), (829, 981), (253, 465), (254, 469), (255, 473), (256, 477), (257, 483), (258, 485), (259, 489), (260, 493), (261, 495), (262, 503), (724, 0)],
  [(770, 1007), (829, 981), (840, 463), (724, 472), (273, 467), (288, 471), (296, 475), (297, 479), (298, 487), (299, 491), (301, 499), (725, 0)],
  [(257, 463), (275, 467), (290, 471), (303, 475), (314, 479), (319, 485), (320, 487), (321, 491), (322, 495), (323, 499), (729, 0)],
  [(770, 1007), (829, 981), (842, 483), (264, 465), (280, 469), (288, 473), (289, 477), (291, 485), (292, 489), (293, 493), (294, 495), (295, 503), (823, 1010), (548, 973), (563, 977), (600, 997), (606, 1003), (608, 1005), (724, 0)],
  [(253, 463), (263, 467), (264, 471), (265, 475), (266, 479), (267, 485), (268, 487), (269, 491), (270, 495), (271, 499), (729, 0)],
  [(770, 1007), (829, 981), (842, 483), (844, 465), (281, 469), (296, 473), (302, 477), (304, 485), (305, 489), (306, 493), (307, 495), (308, 503), (823, 1010), (548, 973), (563, 977), (600, 997), (606, 1003), (608, 1005), (724, 0)],
  [(842, 483), (277, 467), (316, 479), (328, 487), (331, 491), (333, 499), (725, 0)],
  [(770, 1007), (829, 981), (842, 483), (844, 465), (285, 469), (299, 473), (311, 477), (325, 485), (331, 489), (334, 493), (335, 495), (336, 503), (823, 1010), (548, 973), (563, 977), (600, 997), (606, 1003), (608, 1005), (724, 0)],
  [(842, 483), (844, 465), (823, 1010), (845, 475), (847, 491), (548, 973), (563, 977), (600, 997), (606, 1003), (608, 1005), (846, 489), (841, 476), (274, 467), (309, 479), (310, 487), (313, 499), (725, 0)],
  [(254, 463), (272, 467), (280, 471), (281, 475), (282, 479), (283, 485), (284, 487), (285, 491), (286, 495), (287, 499), (729, 0)],
  [(745, 1041), (826, 1021), (829, 981), (839, 1042), (650, 1025), (662, 1029), (691, 1045), (693, 1053), (694, 1055), (730, 0)],
  [(745, 1041), (770, 1007), (826, 1021), (829, 981), (615, 1017), (649, 1025), (661, 1029), (672, 1035), (678, 1037), (685, 1045), (686, 1047), (687, 1055), (727, 0)],
  [(745, 1041), (770, 1007), (826, 1021), (829, 981), (851, 1039), (850, 1018), (622, 1025), (623, 1029), (627, 1045), (629, 1055), (727, 0)],
  [(745, 1041), (826, 1021), (829, 981), (851, 1039), (852, 1046), (628, 1019), (651, 1025), (663, 1029), (692, 1043), (695, 1045), (697, 1053), (698, 1055), (728, 0)],
  [(851, 1039), (853, 1016), (610, 1019), (612, 1023), (613, 1027), (617, 1043), (618, 1047), (749, 0)],
  [(851, 1039), (854, 1036), (625, 1019), (642, 1023), (655, 1027), (666, 1031), (680, 1043), (681, 1047), (682, 1051), (683, 1053), (706, 0)],
  [(849, 469), (848, 968), (512, 973), (514, 977), (520, 997), (522, 1001), (523, 1003), (524, 1005), (526, 1011), (851, 1039), (855, 1034), (624, 1019), (641, 1023), (654, 1027), (665, 1031), (671, 1037), (674, 1043), (675, 1047), (676, 1051), (677, 1053), (712, 0)],
  [(624, 1019), (641, 1023), (654, 1027), (665, 1031), (671, 1037), (672, 1039), (674, 1043), (675, 1047), (676, 1051), (677, 1053), (712, 0)],
  [(842, 483), (856, 492), (278, 467), (317, 479), (329, 487), (338, 499), (725, 0)],
  [(858, 502), (279, 467), (318, 479), (330, 487), (340, 499), (729, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(842, 483), (859, 484), (276, 467), (315, 479), (324, 487), (326, 499), (327, 501), (732, 0)],
  [(512, 969), (541, 993), (548, 1011), (823, 0)],
  [(857, 1035), (861, 973), (823, 968), (514, 977), (520, 997), (522, 1001), (523, 1003), (524, 1005), (855, 0)],
  [(770, 1007), (798, 991), (829, 981), (842, 483), (844, 465), (849, 469), (861, 973), (862, 1010), (526, 969), (563, 977), (600, 997), (604, 1001), (606, 1003), (608, 1005), (843, 471), (845, 475), (847, 491), (840, 463), (860, 494), (300, 473), (312, 477), (332, 489), (337, 493), (339, 503), (726, 0)],
  [(824, 69), (2, 47), (10, 53), (19, 55), (28, 57), (41, 61), (47, 65), (48, 75), (49, 77), (50, 79), (51, 81), (52, 85), (719, 0)],
  [(770, 1007), (798, 991), (801, 967), (829, 981), (861, 973), (863, 992), (864, 63), (16, 55), (27, 59), (30, 75), (31, 79), (32, 83), (33, 89), (518, 969), (559, 977), (577, 989), (587, 997), (589, 1001), (591, 1005), (593, 1011), (734, 0)],
  [(824, 69), (865, 57), (1, 47), (9, 53), (17, 55), (34, 61), (35, 65), (36, 75), (37, 77), (38, 79), (39, 81), (40, 85), (719, 0)],
  [(770, 1007), (798, 991), (801, 967), (829, 981), (861, 973), (863, 992), (864, 63), (866, 59), (0, 55), (4, 75), (5, 79), (6, 83), (7, 89), (518, 969), (559, 977), (577, 989), (587, 997), (589, 1001), (591, 1005), (593, 1011), (734, 0)],
  [(770, 1007), (798, 991), (801, 967), (824, 69), (829, 981), (861, 973), (863, 992), (864, 63), (865, 57), (866, 59), (867, 47), (518, 969), (559, 977), (577, 989), (587, 997), (589, 1001), (591, 1005), (593, 1011), (734, 82), (14, 53), (45, 61), (56, 65), (71, 77), (76, 81), (78, 85), (707, 0)],
  [(824, 69), (865, 57), (867, 47), (13, 53), (23, 55), (44, 61), (55, 65), (66, 75), (70, 77), (73, 81), (74, 85), (75, 89), (721, 0)],
  [(869, 79), (24, 55), (67, 75), (77, 89), (868, 0)],
  [(824, 69), (865, 57), (867, 47), (869, 79), (870, 81), (868, 54), (8, 53), (18, 61), (20, 65), (22, 77), (25, 85), (722, 0)],
  [(824, 69), (865, 57), (867, 47), (870, 81), (871, 74), (12, 53), (43, 61), (54, 65), (65, 77), (68, 85), (723, 0)],
  [(824, 69), (865, 57), (867, 47), (869, 79), (870, 81), (872, 88), (15, 53), (26, 55), (46, 61), (57, 65), (69, 75), (72, 77), (79, 85), (719, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 800 then (if i < 760 then hintsAtPart0[i-740]?.getD [] else (if i < 780 then hintsAtPart1[i-760]?.getD [] else hintsAtPart2[i-780]?.getD [])) else (if i < 840 then (if i < 820 then hintsAtPart3[i-800]?.getD [] else hintsAtPart4[i-820]?.getD []) else (if i < 860 then hintsAtPart5[i-840]?.getD [] else hintsAtPart6[i-860]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (740+i)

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
theorem allSeedsChunk592 : (List.range' 592 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk608 : (List.range' 608 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk624 : (List.range' 624 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk640 : (List.range' 640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk656 : (List.range' 656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk672 : (List.range' 672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk688 : (List.range' 688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk704 : (List.range' 704 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk720 : (List.range' 720 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk736 : (List.range' 736 4).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 740) : testSeed i = true := by
  have partition : List.range 740 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 4) := by decide +kernel
  have all : (List.range 740).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736]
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
theorem allRupChunk132 : (List.range' 132 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 134) : testRup i = true := by
  have partition : List.range 134 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 2) := by decide +kernel
  have all : (List.range 134).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 740 873 allSeeds
  · intro j lo hi
    have check := allRup (j-740) (by omega)
    have e : 740+(j-740) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29532_aux

theorem PEqualNP.Outside.L_lib_29532 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 15], [5, 16], [17, 18], [7, 8], [8, 19], [20, 21], [0, 10], [0, 22], [1, 2, 12], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7, 18], [6, 7], [8, 9], [9, 10, 21], [9, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 23 →
      (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 18 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29532_aux.verified M hM
