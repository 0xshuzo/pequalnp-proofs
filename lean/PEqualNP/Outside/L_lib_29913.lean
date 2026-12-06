import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29913_aux
def base : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 11], [0, 13], [1, 8], [2, 9], [1, 2], [3, 4], [6, 12], [0, 6], [0, 14], [0, 1]]
def n : ℕ := 15
def s : ℕ := 1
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
  [5, 13],
  [5, 27],
  [5, 29],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 27],
  [7, 29],
  [13, 17],
  [13, 19],
  [17, 27],
  [17, 29],
  [19, 27],
  [19, 29],
  [61, 69],
  [61, 73],
  [61, 87],
  [61, 89]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [69, 71],
  [69, 73],
  [69, 75],
  [69, 77],
  [69, 79],
  [69, 83],
  [69, 85],
  [69, 87],
  [69, 89],
  [71, 73],
  [71, 87],
  [71, 89],
  [73, 75],
  [73, 77],
  [73, 79],
  [73, 83],
  [73, 85],
  [75, 87],
  [75, 89],
  [77, 87]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [77, 89],
  [79, 87],
  [79, 89],
  [83, 87],
  [83, 89],
  [85, 87],
  [85, 89],
  [91, 95],
  [91, 103],
  [91, 105],
  [91, 107],
  [91, 111],
  [91, 113],
  [91, 115],
  [91, 117],
  [91, 119],
  [93, 111],
  [95, 103],
  [95, 105],
  [95, 107]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [95, 109],
  [95, 111],
  [95, 113],
  [95, 115],
  [95, 117],
  [95, 119],
  [103, 105],
  [103, 107],
  [103, 111],
  [103, 115],
  [105, 107],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 117],
  [105, 119],
  [107, 109],
  [107, 111],
  [107, 113]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [107, 115],
  [107, 117],
  [107, 119],
  [109, 111],
  [109, 113],
  [109, 115],
  [111, 113],
  [111, 115],
  [111, 117],
  [111, 119],
  [113, 115],
  [115, 117],
  [115, 119],
  [151, 153],
  [151, 157],
  [151, 177],
  [151, 179],
  [153, 155],
  [153, 159],
  [153, 165]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [153, 167],
  [153, 171],
  [153, 175],
  [155, 157],
  [155, 177],
  [155, 179],
  [157, 159],
  [157, 165],
  [157, 167],
  [157, 171],
  [157, 175],
  [159, 177],
  [159, 179],
  [165, 177],
  [165, 179],
  [167, 177],
  [167, 179],
  [171, 177],
  [171, 179],
  [175, 177]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [175, 179],
  [215, 217],
  [215, 223],
  [215, 229],
  [215, 237],
  [215, 239],
  [217, 219],
  [217, 223],
  [217, 229],
  [217, 237],
  [217, 239],
  [277, 279],
  [277, 283],
  [277, 297],
  [277, 299],
  [279, 287],
  [283, 287],
  [287, 297],
  [287, 299],
  [331, 333]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [331, 337],
  [331, 357],
  [331, 359],
  [333, 335],
  [333, 339],
  [333, 345],
  [333, 347],
  [333, 351],
  [335, 337],
  [335, 357],
  [335, 359],
  [337, 339],
  [337, 345],
  [337, 347],
  [337, 351],
  [339, 357],
  [339, 359],
  [345, 357],
  [345, 359],
  [347, 357]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [347, 359],
  [351, 357],
  [351, 359],
  [363, 365],
  [363, 369],
  [363, 375],
  [363, 377],
  [363, 381],
  [365, 367],
  [365, 375],
  [365, 377],
  [365, 379],
  [365, 387],
  [365, 389],
  [367, 369],
  [367, 375],
  [367, 377],
  [367, 381],
  [369, 379],
  [369, 387]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [369, 389],
  [375, 379],
  [375, 381],
  [375, 387],
  [375, 389],
  [377, 379],
  [377, 387],
  [377, 389],
  [379, 381],
  [381, 387],
  [381, 389],
  [425, 427],
  [425, 431],
  [425, 443],
  [425, 445],
  [427, 431],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 443]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [427, 445],
  [431, 435],
  [431, 437],
  [431, 439],
  [435, 443],
  [435, 445],
  [437, 443],
  [437, 445],
  [439, 443],
  [439, 445],
  [364, 368, 374, 376, 380],
  [426, 430, 434, 436, 438, 442, 444],
  [94, 110, 112, 114, 362, 366, 374, 376, 378, 386, 388],
  [90, 94, 104, 106, 110, 112, 114],
  [4, 6, 16, 18, 90, 102, 110, 112, 114, 116, 118],
  [90, 94, 104, 110, 112, 114, 216, 222, 228, 236, 238],
  [68, 72, 86, 88, 424, 430, 434, 436, 438, 442, 444],
  [426, 430, 438, 442, 444],
  [426, 430, 442, 444],
  [60, 68, 70, 74, 76, 78, 82, 84, 282, 296, 298]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [102, 110, 112, 114, 116, 118, 424, 426, 434, 436, 438],
  [60, 68, 70, 72, 74, 76, 78, 82, 84, 296, 298],
  [60, 68, 70, 74, 82, 84, 214, 222, 228, 236, 238],
  [6, 12, 26, 28, 90, 94, 106, 108, 110, 112, 114],
  [150, 154, 158, 164, 166, 170, 174],
  [90, 102, 104, 106, 108, 110, 112, 114, 116, 276, 298],
  [90, 102, 104, 106, 108, 110, 112, 114, 116, 118, 276],
  [90, 92, 94, 102, 104, 106, 108, 112, 114, 116, 118],
  [90, 94, 104, 106, 108, 110, 112, 332, 336, 356, 358],
  [330, 334, 338, 344, 346, 350],
  [60, 70, 74, 82, 84, 214, 218, 222, 228, 236, 238],
  [4, 8, 12, 16, 18, 26, 28, 60, 70, 82, 84],
  [60, 70, 74, 76, 78, 82, 84, 278, 282, 296, 298],
  [90, 94, 104, 106, 108, 110, 114, 152, 156, 176, 178],
  [90, 102, 104, 108, 110, 112, 114, 116, 118, 214, 216, 276, 286],
  [94, 106, 110, 112, 114, 362, 366, 374, 378, 386, 388],
  [94, 104, 106, 110, 112, 114, 362, 366, 378, 386, 388],
  [75, 86, 88, 430, 434, 436, 438, 442, 444],
  [87, 278, 282, 296, 298],
  [61, 68, 86, 430, 434, 436, 438, 442, 444]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [85, 86, 430, 434, 436, 438, 442, 444],
  [89, 278, 296, 298, 282],
  [73, 278, 296, 282, 298],
  [278, 282, 296, 298, 430, 434, 436, 438, 442, 444],
  [157],
  [179],
  [153],
  [177],
  [387],
  [365, 110, 94, 112, 114],
  [389],
  [113],
  [381, 106, 110, 114, 94],
  [106, 374, 110, 114, 94, 376],
  [215, 104, 114, 90, 94, 110],
  [443, 438, 114, 116, 118, 110, 434, 436, 102],
  [439],
  [119],
  [105, 424, 426, 436, 434],
  [117]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [436, 434, 426, 442, 114, 110, 102],
  [437],
  [431, 110, 114],
  [103],
  [434, 426, 110, 114],
  [426, 114, 110],
  [377, 106, 94, 110, 114, 104],
  [106, 94, 104, 110, 114],
  [71, 444, 430, 434, 424, 442],
  [297, 216, 108, 110, 114, 90, 214, 104],
  [216, 74, 108, 110, 114, 90, 214, 68, 72, 104, 60, 78, 82, 76, 84],
  [87, 72, 108, 110, 114, 90, 68, 214, 104],
  [72, 68, 108, 110, 114, 90, 214, 104],
  [217, 60, 70, 84, 74, 82],
  [287, 84, 74, 78, 82, 60, 76, 70],
  [73, 108, 104, 110, 114, 90, 214],
  [94, 104, 110, 114],
  [277, 442, 444, 430, 434],
  [104, 298, 114, 110],
  [27, 90, 114, 110]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [13, 90, 114, 110],
  [6, 90, 110, 114, 106, 94, 108],
  [105, 82, 60, 84],
  [104, 114, 110],
  [83, 430, 434, 424, 442, 444],
  [61, 430, 434, 442, 444],
  [114, 110],
  [359],
  [357],
  [333],
  [337],
  [110],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 220 then (if i < 180 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD []) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])) else (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 6),
  (1, 0, 2, 13),
  (1, 0, 2, 14),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 13),
  (1, 0, 3, 14),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 8, 13),
  (1, 0, 8, 14),
  (1, 0, 9, 13),
  (1, 0, 9, 14),
  (1, 2, 0, 4),
  (1, 2, 0, 6),
  (1, 2, 0, 13),
  (1, 2, 0, 14)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 4, 5),
  (1, 2, 4, 6),
  (1, 2, 4, 7),
  (1, 2, 4, 8),
  (1, 2, 4, 9),
  (1, 2, 4, 11),
  (1, 2, 4, 12),
  (1, 2, 4, 13),
  (1, 2, 4, 14),
  (1, 2, 5, 6),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 6, 7),
  (1, 2, 6, 8),
  (1, 2, 6, 9),
  (1, 2, 6, 11),
  (1, 2, 6, 12),
  (1, 2, 7, 13),
  (1, 2, 7, 14),
  (1, 2, 8, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 8, 14),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 12, 13),
  (1, 2, 12, 14),
  (1, 3, 0, 2),
  (1, 3, 0, 6),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 10),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14),
  (1, 3, 1, 10),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 10),
  (1, 3, 6, 12),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 8, 9),
  (1, 3, 8, 10),
  (1, 3, 8, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 9, 10),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 10, 14),
  (1, 3, 11, 12),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 1, 8),
  (1, 5, 1, 10),
  (1, 5, 1, 12),
  (1, 5, 2, 3),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 10),
  (1, 5, 3, 12),
  (1, 5, 4, 13),
  (1, 5, 4, 14),
  (1, 5, 7, 13),
  (1, 5, 7, 14),
  (1, 5, 8, 13),
  (1, 5, 8, 14),
  (1, 5, 10, 13),
  (1, 5, 10, 14),
  (1, 5, 12, 13)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 12, 14),
  (1, 7, 2, 3),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 9),
  (1, 7, 3, 13),
  (1, 7, 3, 14),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 13),
  (1, 9, 3, 14),
  (1, 9, 4, 8),
  (1, 9, 6, 8),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 11, 0, 1)
]

def keysAtPart7 : Array (Key) := #[
  (1, 11, 0, 3),
  (1, 11, 0, 13),
  (1, 11, 0, 14),
  (1, 11, 1, 2),
  (1, 11, 1, 4),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 10),
  (1, 11, 2, 3),
  (1, 11, 2, 13),
  (1, 11, 2, 14),
  (1, 11, 3, 4),
  (1, 11, 3, 7),
  (1, 11, 3, 8),
  (1, 11, 3, 10),
  (1, 11, 4, 13),
  (1, 11, 4, 14),
  (1, 11, 7, 13),
  (1, 11, 7, 14),
  (1, 11, 8, 13)
]

def keysAtPart8 : Array (Key) := #[
  (1, 11, 8, 14),
  (1, 11, 10, 13),
  (1, 11, 10, 14),
  (1, 12, 1, 2),
  (1, 12, 1, 4),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 10),
  (1, 12, 2, 3),
  (1, 12, 2, 7),
  (1, 12, 2, 8),
  (1, 12, 2, 9),
  (1, 12, 2, 13),
  (1, 12, 2, 14),
  (1, 12, 3, 4),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 4, 9),
  (1, 12, 4, 13)
]

def keysAtPart9 : Array (Key) := #[
  (1, 12, 4, 14),
  (1, 12, 7, 9),
  (1, 12, 7, 10),
  (1, 12, 7, 13),
  (1, 12, 7, 14),
  (1, 12, 8, 9),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 9, 10),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 14, 2, 3),
  (1, 14, 2, 5),
  (1, 14, 2, 11),
  (1, 14, 2, 12),
  (1, 14, 3, 5),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 14, 3, 12),
  (1, 14, 5, 7),
  (1, 14, 5, 8),
  (1, 14, 5, 9),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 8, 11),
  (1, 14, 8, 12),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (2, 31274, 0, 0),
  (2, 7083, 0, 0),
  (2, 25547, 0, 0),
  (2, 25162, 0, 0),
  (2, 910, 0, 0),
  (2, 25418, 0, 0),
  (2, 7079, 0, 0),
  (2, 6699, 0, 0),
  (2, 6187, 0, 0),
  (2, 24646, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 911, 0, 0),
  (2, 24582, 0, 0),
  (2, 25414, 0, 0),
  (2, 24778, 0, 0),
  (2, 25130, 0, 0),
  (2, 16398, 0, 0),
  (2, 14, 0, 0),
  (2, 31735, 0, 0),
  (2, 28746, 0, 0),
  (2, 27178, 0, 0),
  (2, 25430, 0, 0),
  (2, 25558, 0, 0),
  (2, 24662, 0, 0),
  (2, 26698, 0, 0),
  (2, 270, 0, 0),
  (2, 25291, 0, 0),
  (2, 25163, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(22, 69), (32, 73), (211, 426), (216, 424), (191, 0)],
  [(18, 61), (27, 69), (30, 71), (37, 75), (39, 77), (41, 79), (43, 83), (45, 85), (219, 0)],
  [(17, 73), (19, 89), (211, 426), (216, 424), (191, 0)],
  [(26, 69), (36, 73), (46, 89), (211, 426), (216, 424), (191, 0)],
  [(19, 61), (28, 69), (31, 71), (38, 75), (40, 77), (42, 79), (44, 83), (46, 85), (219, 0)],
  [(17, 61), (21, 69), (29, 71), (32, 75), (33, 77), (34, 79), (35, 83), (36, 85), (219, 0)],
  [(238, 87), (241, 89), (242, 73), (211, 426), (240, 85), (237, 75), (191, 425), (216, 68), (16, 61), (20, 71), (23, 77), (24, 79), (25, 83), (232, 0)],
  [(94, 151), (103, 155), (106, 159), (107, 165), (108, 167), (109, 171), (110, 175), (224, 0)],
  [(96, 151), (105, 155), (112, 159), (114, 165), (116, 167), (118, 171), (120, 175), (224, 0)],
  [(93, 151), (97, 155), (98, 159), (99, 165), (100, 167), (101, 171), (102, 175), (224, 0)],
  [(95, 151), (104, 155), (111, 159), (113, 165), (115, 167), (117, 171), (119, 175), (224, 0)],
  [(172, 365), (179, 369), (183, 375), (186, 377), (189, 381), (210, 0)],
  [(248, 387), (163, 363), (168, 367), (169, 375), (170, 377), (171, 379), (173, 389), (212, 0)],
  [(173, 365), (180, 369), (184, 375), (187, 377), (190, 381), (210, 0)],
  [(244, 157), (245, 179), (246, 153), (247, 177), (52, 91), (62, 95), (73, 105), (79, 107), (84, 109), (86, 111), (90, 115), (233, 0)],
  [(248, 387), (250, 389), (251, 113), (167, 363), (177, 367), (182, 375), (188, 379), (235, 0)],
  [(248, 387), (250, 389), (251, 113), (252, 381), (249, 365), (210, 368), (164, 363), (174, 367), (178, 379), (212, 0)],
  [(251, 113), (121, 217), (122, 223), (123, 229), (124, 237), (125, 239), (215, 0)],
  [(251, 113), (193, 425), (199, 427), (220, 0)],
  [(198, 427), (203, 431), (208, 443), (209, 445), (218, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(251, 113), (55, 91), (65, 95), (76, 105), (82, 107), (89, 111), (92, 115), (213, 0)],
  [(251, 113), (256, 439), (257, 119), (66, 103), (72, 111), (74, 115), (75, 117), (220, 0)],
  [(251, 113), (54, 91), (64, 95), (75, 105), (81, 107), (88, 111), (91, 115), (213, 0)],
  [(251, 113), (256, 439), (257, 119), (259, 117), (220, 424), (192, 431), (194, 445), (211, 0)],
  [(256, 439), (197, 427), (202, 431), (206, 443), (207, 445), (217, 0)],
  [(251, 113), (256, 439), (257, 119), (259, 117), (261, 437), (192, 425), (195, 427), (201, 435), (220, 102), (258, 105), (48, 91), (57, 95), (67, 107), (213, 0)],
  [(251, 113), (48, 91), (57, 95), (66, 105), (67, 107), (68, 111), (69, 115), (213, 0)],
  [(256, 439), (257, 119), (259, 117), (261, 437), (263, 103), (255, 443), (260, 0)],
  [(256, 439), (262, 431), (264, 434), (204, 443), (205, 445), (217, 0)],
  [(248, 387), (250, 389), (251, 113), (166, 363), (176, 367), (185, 379), (236, 0)],
  [(248, 387), (250, 389), (251, 113), (266, 377), (253, 374), (165, 363), (175, 367), (181, 379), (236, 0)],
  [(256, 439), (261, 437), (20, 69), (29, 73), (30, 87), (31, 89), (216, 0)],
  [(251, 113), (257, 119), (259, 117), (263, 103), (133, 277), (137, 287), (234, 0)],
  [(251, 113), (257, 119), (259, 117), (263, 103), (262, 431), (265, 426), (269, 297), (191, 425), (196, 435), (199, 443), (200, 445), (268, 71), (221, 298), (134, 277), (138, 287), (234, 0)],
  [(18, 61), (30, 71), (37, 75), (39, 77), (41, 79), (43, 83), (45, 85), (270, 216), (127, 223), (128, 229), (129, 237), (130, 239), (222, 0)],
  [(256, 439), (261, 437), (262, 431), (265, 426), (271, 87), (191, 425), (196, 435), (199, 443), (200, 445), (216, 88), (239, 61), (240, 85), (268, 71), (38, 75), (40, 77), (42, 79), (44, 83), (270, 216), (127, 223), (128, 229), (129, 237), (130, 239), (222, 0)],
  [(121, 215), (126, 219), (127, 223), (128, 229), (129, 237), (130, 239), (230, 0)],
  [(135, 279), (136, 283), (137, 297), (138, 299), (232, 0)],
  [(251, 113), (257, 119), (259, 117), (263, 103), (17, 61), (21, 69), (29, 71), (32, 75), (33, 77), (34, 79), (35, 83), (36, 85), (273, 217), (274, 287), (269, 297), (234, 276), (132, 283), (134, 299), (219, 0)],
  [(251, 113), (257, 119), (259, 117), (263, 103), (262, 431), (265, 426), (267, 106), (191, 425), (196, 435), (199, 443), (200, 445), (50, 91), (77, 109), (268, 71), (254, 215), (275, 73), (272, 68), (16, 61), (22, 75), (23, 77), (24, 79), (25, 83), (26, 85), (273, 217), (274, 287), (269, 297), (234, 276), (131, 279), (132, 283), (134, 299), (232, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(256, 439), (261, 437), (131, 279), (132, 283), (133, 297), (134, 299), (243, 0)],
  [(251, 113), (259, 117), (263, 103), (262, 431), (265, 426), (276, 94), (196, 435), (199, 443), (200, 445), (47, 91), (59, 107), (60, 109), (277, 277), (225, 0)],
  [(251, 113), (257, 119), (259, 117), (263, 103), (2, 5), (8, 7), (12, 17), (14, 19), (214, 0)],
  [(251, 113), (257, 119), (259, 117), (263, 103), (1, 5), (5, 7), (10, 17), (11, 19), (214, 0)],
  [(251, 113), (257, 119), (259, 117), (263, 103), (279, 27), (280, 13), (223, 28), (3, 5), (13, 17), (15, 19), (214, 0)],
  [(49, 91), (58, 95), (70, 107), (71, 109), (72, 111), (74, 115), (262, 431), (265, 426), (279, 27), (280, 13), (281, 6), (191, 425), (196, 435), (199, 443), (200, 445), (0, 5), (4, 9), (6, 17), (7, 19), (9, 29), (268, 71), (231, 0)],
  [(251, 113), (257, 119), (259, 117), (263, 103), (276, 94), (278, 298), (47, 91), (59, 107), (60, 109), (134, 277), (226, 0)],
  [(256, 439), (261, 437), (25, 69), (35, 73), (43, 87), (44, 89), (216, 0)],
  [(256, 439), (261, 437), (16, 69), (18, 87), (239, 0)],
  [(256, 439), (261, 437), (262, 431), (265, 426), (283, 104), (191, 425), (196, 435), (199, 443), (200, 445), (284, 83), (285, 61), (282, 84), (45, 87), (240, 0)],
  [(142, 331), (150, 335), (156, 339), (158, 345), (160, 347), (162, 351), (229, 0)],
  [(141, 331), (149, 335), (155, 339), (157, 345), (159, 347), (161, 351), (229, 0)],
  [(139, 331), (143, 335), (144, 339), (145, 345), (146, 347), (147, 351), (229, 0)],
  [(140, 331), (148, 335), (151, 339), (152, 345), (153, 347), (154, 351), (229, 0)],
  [(251, 113), (287, 359), (288, 357), (289, 333), (290, 337), (286, 114), (53, 91), (63, 95), (74, 105), (80, 107), (85, 109), (228, 0)],
  [(251, 113), (257, 119), (259, 117), (263, 103), (291, 110), (51, 91), (56, 93), (61, 95), (72, 105), (78, 107), (83, 109), (87, 115), (227, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 257 then hintsAtPart0[i-237]?.getD [] else (if i < 277 then hintsAtPart1[i-257]?.getD [] else hintsAtPart2[i-277]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (237+i)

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
theorem allSeedsChunk224 : (List.range' 224 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 237) : testSeed i = true := by
  have partition : List.range 237 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 13) := by decide +kernel
  have all : (List.range 237).all testSeed = true := by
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
theorem allRupChunk48 : (List.range' 48 8).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 56) : testRup i = true := by
  have partition : List.range 56 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 8) := by decide +kernel
  have all : (List.range 56).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 237 292 allSeeds
  · intro j lo hi
    have check := allRup (j-237) (by omega)
    have e : 237+(j-237) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29913_aux

theorem PEqualNP.Outside.L_lib_29913 :
    let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 5], [5, 6], [6, 11], [0, 13], [1, 8], [2, 9], [1, 2], [3, 4], [6, 12], [0, 6], [0, 14], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29913_aux.verified M hM
