import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29940_aux
def base : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 14], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [5, 6]]
def n : ℕ := 15
def s : ℕ := 6
def t : ℕ := 13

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
  [5, 21],
  [5, 29],
  [7, 9],
  [7, 13],
  [7, 17],
  [7, 19],
  [7, 23],
  [7, 25],
  [7, 29],
  [9, 21],
  [9, 29],
  [11, 29],
  [13, 17],
  [13, 19],
  [13, 21],
  [13, 27],
  [17, 21],
  [17, 29],
  [19, 21]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [19, 29],
  [21, 23],
  [21, 25],
  [21, 29],
  [23, 29],
  [25, 29],
  [27, 29],
  [63, 87],
  [73, 87],
  [79, 87],
  [81, 87],
  [87, 89],
  [91, 95],
  [91, 105],
  [91, 107],
  [91, 109],
  [91, 113],
  [91, 115],
  [91, 117],
  [91, 119]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [93, 113],
  [93, 115],
  [95, 103],
  [95, 105],
  [95, 107],
  [95, 109],
  [95, 113],
  [95, 115],
  [95, 117],
  [95, 119],
  [103, 105],
  [103, 107],
  [103, 113],
  [103, 115],
  [103, 117],
  [105, 107],
  [105, 109],
  [105, 113],
  [105, 115],
  [105, 117]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [105, 119],
  [107, 109],
  [107, 113],
  [107, 115],
  [107, 117],
  [107, 119],
  [109, 113],
  [109, 115],
  [111, 113],
  [111, 115],
  [113, 115],
  [113, 117],
  [113, 119],
  [115, 117],
  [115, 119],
  [117, 119],
  [153, 155],
  [153, 159],
  [153, 165],
  [153, 167]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [153, 169],
  [153, 173],
  [153, 175],
  [153, 179],
  [155, 157],
  [155, 171],
  [155, 179],
  [157, 159],
  [157, 165],
  [157, 167],
  [157, 169],
  [157, 173],
  [157, 175],
  [157, 179],
  [159, 171],
  [165, 171],
  [165, 179],
  [167, 171],
  [167, 179],
  [169, 171]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [169, 179],
  [171, 173],
  [171, 175],
  [171, 179],
  [173, 179],
  [215, 217],
  [215, 223],
  [215, 229],
  [215, 231],
  [215, 239],
  [217, 219],
  [217, 223],
  [217, 229],
  [217, 231],
  [217, 233],
  [217, 235],
  [217, 239],
  [219, 231],
  [223, 229],
  [223, 231]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [223, 237],
  [229, 231],
  [229, 233],
  [229, 237],
  [231, 233],
  [231, 235],
  [231, 239],
  [233, 237],
  [277, 279],
  [277, 283],
  [277, 293],
  [277, 295],
  [277, 299],
  [279, 287],
  [279, 291],
  [279, 297],
  [283, 287],
  [283, 291],
  [283, 293],
  [283, 295]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [283, 297],
  [287, 293],
  [287, 295],
  [287, 299],
  [291, 293],
  [291, 295],
  [291, 299],
  [293, 297],
  [293, 299],
  [295, 297],
  [295, 299],
  [297, 299],
  [333, 357],
  [343, 357],
  [349, 357],
  [351, 357],
  [357, 359],
  [361, 363],
  [361, 367],
  [361, 381]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [361, 389],
  [363, 365],
  [363, 371],
  [363, 375],
  [363, 377],
  [363, 383],
  [365, 367],
  [365, 381],
  [365, 389],
  [367, 371],
  [367, 375],
  [367, 377],
  [367, 383],
  [371, 381],
  [371, 389],
  [375, 381],
  [375, 389],
  [377, 381],
  [377, 389],
  [381, 383]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [383, 389],
  [421, 423],
  [421, 427],
  [421, 441],
  [423, 425],
  [423, 435],
  [423, 437],
  [423, 439],
  [423, 443],
  [423, 445],
  [425, 427],
  [425, 441],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 443],
  [427, 445],
  [435, 441],
  [437, 441],
  [439, 441]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [441, 443],
  [441, 445],
  [278, 282, 290, 292, 294, 298],
  [214, 218, 222, 228, 230, 232, 234, 238],
  [154, 158, 164, 166, 168, 172, 174, 178],
  [422, 426, 440],
  [94, 104, 106, 108, 112, 114, 116, 152, 156, 170, 178],
  [62, 72, 78, 80, 88, 90, 94, 104, 106, 114, 116],
  [86, 90, 92, 94, 102, 104, 106, 108, 110, 114, 118],
  [90, 94, 104, 106, 112, 114, 116],
  [90, 102, 104, 106, 108, 118, 276, 290, 292, 294, 296],
  [362, 366, 380, 388, 420, 424, 434, 436, 438, 442, 444],
  [90, 94, 102, 104, 106, 112, 114, 118],
  [90, 94, 104, 106, 112, 116, 332, 342, 348, 350, 358, 360, 364, 370, 374, 376, 382],
  [90, 92, 94, 102, 104, 106, 108, 110, 112, 118, 356],
  [90, 104, 106, 108, 112, 114, 116, 276, 282, 290, 298],
  [278, 282, 292, 294, 298],
  [114, 116, 118, 152, 154, 156, 164, 166, 168, 170, 172],
  [90, 94, 104, 112, 114, 116, 216, 222, 228, 230, 238],
  [214, 218, 222, 228, 232, 234, 238]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [90, 104, 114, 116, 118, 214, 216, 222, 228, 230, 232],
  [90, 94, 102, 104, 112, 114, 118, 216, 228, 230, 236],
  [6, 12, 20, 28, 90, 94, 106, 108, 112, 114, 116],
  [4, 6, 8, 10, 16, 18, 20, 22, 24, 26, 178],
  [4, 8, 12, 16, 18, 22, 24, 28],
  [6, 16, 18, 20, 26, 90, 94, 102, 112, 114, 118],
  [90, 102, 104, 108, 112, 114, 118, 214, 216, 230, 236, 276, 286, 290, 296],
  [28, 12, 20, 90, 94, 106, 108, 112, 114, 116],
  [29, 178],
  [178, 90, 20, 94, 106, 108, 112, 114, 116],
  [179, 118, 114, 116],
  [171],
  [157, 172, 164, 166, 168, 178, 154],
  [172, 154, 164, 166, 168, 178, 94, 112, 108, 116, 104, 114, 106],
  [154, 108, 112, 178, 164, 166, 168, 114, 94, 116, 104, 106],
  [153],
  [291],
  [297],
  [277],
  [119]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [21],
  [112, 116, 106, 114, 90, 94],
  [116, 90, 94, 106, 114],
  [90, 114, 106, 94],
  [114, 106, 94],
  [441, 380, 388, 362, 366],
  [437],
  [381, 106, 94],
  [423, 388, 380, 362, 366],
  [375],
  [366, 362, 388, 422, 420, 380],
  [106, 94, 360, 382, 364, 370, 376],
  [217],
  [287],
  [230, 102, 90, 104, 114, 214, 108, 112, 222, 116, 232],
  [231],
  [117],
  [107, 228, 232, 214, 222],
  [228, 222, 114, 214, 232],
  [95, 222, 214, 232]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [222, 232, 214, 114],
  [94, 228, 236, 114],
  [223, 114],
  [114, 214],
  [367, 94, 106],
  [377],
  [389, 106, 94],
  [362, 366, 388, 380],
  [106, 94],
  [94],
  [295],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))))

def keysAtPart0 : Array (Key) := #[
  (1, 0, 2, 3),
  (1, 0, 2, 10),
  (1, 0, 2, 14),
  (1, 0, 3, 4),
  (1, 0, 3, 6),
  (1, 0, 3, 8),
  (1, 0, 3, 9),
  (1, 0, 3, 11),
  (1, 0, 3, 12),
  (1, 0, 3, 14),
  (1, 0, 4, 10),
  (1, 0, 4, 14),
  (1, 0, 5, 14),
  (1, 0, 6, 8),
  (1, 0, 6, 9),
  (1, 0, 6, 10),
  (1, 0, 6, 13),
  (1, 0, 8, 10),
  (1, 0, 8, 14),
  (1, 0, 9, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 0, 9, 14),
  (1, 0, 10, 11),
  (1, 0, 10, 12),
  (1, 0, 10, 14),
  (1, 0, 11, 14),
  (1, 0, 12, 14),
  (1, 0, 13, 14),
  (1, 2, 1, 13),
  (1, 2, 6, 13),
  (1, 2, 9, 13),
  (1, 2, 10, 13),
  (1, 2, 13, 14),
  (1, 3, 0, 2),
  (1, 3, 0, 7),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 7, 14),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 9, 11),
  (1, 3, 9, 12),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 3, 13, 14),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 1, 9),
  (1, 5, 1, 11),
  (1, 5, 1, 12),
  (1, 5, 1, 14),
  (1, 5, 2, 3),
  (1, 5, 2, 10),
  (1, 5, 2, 14),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 9),
  (1, 5, 3, 11),
  (1, 5, 3, 12),
  (1, 5, 3, 14),
  (1, 5, 4, 10),
  (1, 5, 7, 10),
  (1, 5, 7, 14),
  (1, 5, 8, 10),
  (1, 5, 8, 14),
  (1, 5, 9, 10)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 9, 14),
  (1, 5, 10, 11),
  (1, 5, 10, 12),
  (1, 5, 10, 14),
  (1, 5, 11, 14),
  (1, 7, 2, 3),
  (1, 7, 2, 6),
  (1, 7, 2, 9),
  (1, 7, 2, 10),
  (1, 7, 2, 14),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 14),
  (1, 7, 4, 10),
  (1, 7, 6, 9),
  (1, 7, 6, 10)
]

def keysAtPart6 : Array (Key) := #[
  (1, 7, 6, 13),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 13),
  (1, 7, 10, 11),
  (1, 7, 10, 12),
  (1, 7, 10, 14),
  (1, 7, 11, 13),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 14),
  (1, 9, 4, 8),
  (1, 9, 4, 10),
  (1, 9, 4, 13),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 6, 13),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 14),
  (1, 9, 10, 11),
  (1, 9, 10, 12),
  (1, 9, 10, 14),
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 13, 14),
  (1, 11, 1, 13),
  (1, 11, 6, 13),
  (1, 11, 9, 13),
  (1, 11, 10, 13),
  (1, 11, 13, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 12, 0, 14),
  (1, 12, 1, 2),
  (1, 12, 1, 5),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 11),
  (1, 12, 2, 3),
  (1, 12, 2, 10),
  (1, 12, 2, 14),
  (1, 12, 3, 5),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 11),
  (1, 12, 5, 10),
  (1, 12, 5, 14),
  (1, 12, 7, 10),
  (1, 12, 7, 14),
  (1, 12, 8, 10),
  (1, 12, 8, 14),
  (1, 12, 10, 11)
]

def keysAtPart9 : Array (Key) := #[
  (1, 12, 11, 14),
  (1, 14, 0, 1),
  (1, 14, 0, 3),
  (1, 14, 0, 10),
  (1, 14, 1, 2),
  (1, 14, 1, 7),
  (1, 14, 1, 8),
  (1, 14, 1, 9),
  (1, 14, 1, 11),
  (1, 14, 1, 12),
  (1, 14, 2, 3),
  (1, 14, 2, 10),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 7, 10),
  (1, 14, 8, 10),
  (1, 14, 9, 10)
]

def keysAtPart10 : Array (Key) := #[
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (2, 23638, 0, 0),
  (2, 24406, 0, 0),
  (2, 23509, 0, 0),
  (2, 1130, 0, 0),
  (2, 17483, 0, 0),
  (2, 20042, 0, 0),
  (2, 22519, 0, 0),
  (2, 17994, 0, 0),
  (2, 17393, 0, 0),
  (2, 7141, 0, 0),
  (2, 23029, 0, 0),
  (2, 22090, 0, 0),
  (2, 20471, 0, 0),
  (2, 17486, 0, 0),
  (2, 22614, 0, 0),
  (2, 4047, 0, 0),
  (2, 18250, 0, 0),
  (2, 23382, 0, 0)
]

def keysAtPart11 : Array (Key) := #[
  (2, 3918, 0, 0),
  (2, 22773, 0, 0),
  (2, 17610, 0, 0),
  (2, 16449, 0, 0),
  (2, 23510, 0, 0),
  (2, 22645, 0, 0),
  (2, 23281, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(222, 6), (0, 5), (3, 9), (5, 17), (6, 19), (7, 23), (8, 25), (224, 0)],
  [(2, 5), (9, 7), (11, 9), (12, 11), (18, 17), (20, 19), (23, 21), (24, 23), (25, 25), (26, 27), (223, 0)],
  [(228, 29), (209, 104), (227, 12), (50, 103), (60, 119), (4, 7), (13, 17), (14, 19), (16, 27), (225, 0)],
  [(83, 153), (86, 155), (93, 157), (96, 165), (98, 167), (100, 169), (103, 171), (104, 173), (217, 0)],
  [(85, 155), (94, 159), (95, 165), (97, 167), (99, 169), (101, 173), (102, 175), (103, 179), (204, 0)],
  [(87, 159), (92, 175), (204, 0)],
  [(231, 171), (232, 157), (206, 152), (77, 159), (82, 175), (204, 0)],
  [(231, 171), (233, 172), (81, 153), (91, 157), (206, 0)],
  [(76, 155), (77, 159), (78, 165), (79, 167), (80, 169), (81, 173), (82, 175), (83, 179), (204, 0)],
  [(134, 279), (137, 283), (144, 293), (145, 295), (146, 299), (216, 0)],
  [(236, 291), (135, 279), (140, 283), (147, 293), (149, 295), (151, 299), (202, 0)],
  [(236, 291), (128, 279), (129, 283), (130, 293), (131, 295), (132, 299), (202, 0)],
  [(39, 91), (49, 95), (60, 105), (65, 107), (72, 113), (74, 115), (75, 117), (209, 0)],
  [(1, 5), (10, 9), (15, 13), (17, 17), (19, 19), (21, 23), (22, 25), (23, 29), (224, 0)],
  [(239, 119), (240, 21), (209, 104), (230, 179), (56, 109), (229, 0)],
  [(239, 119), (241, 112), (40, 93), (52, 103), (57, 105), (66, 109), (68, 111), (208, 86), (27, 63), (28, 73), (29, 79), (30, 81), (31, 89), (207, 0)],
  [(239, 119), (242, 116), (54, 103), (59, 105), (71, 113), (212, 0)],
  [(231, 171), (235, 153), (239, 119), (243, 90), (33, 105), (35, 109), (36, 113), (38, 117), (230, 179), (206, 156), (84, 155), (88, 165), (89, 167), (90, 169), (234, 0)],
  [(183, 421), (191, 425), (197, 435), (198, 437), (199, 439), (200, 443), (201, 445), (211, 0)],
  [(186, 423), (193, 427), (198, 441), (205, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(239, 119), (159, 361), (167, 365), (173, 371), (175, 375), (177, 377), (179, 383), (244, 114), (37, 91), (41, 93), (53, 103), (58, 105), (67, 109), (69, 111), (70, 113), (73, 117), (214, 356), (152, 333), (153, 343), (154, 349), (155, 351), (156, 359), (213, 0)],
  [(246, 437), (181, 421), (184, 425), (185, 435), (187, 439), (188, 443), (189, 445), (211, 0)],
  [(246, 437), (163, 363), (170, 367), (175, 381), (176, 389), (245, 441), (248, 423), (205, 426), (182, 421), (190, 425), (192, 435), (194, 439), (195, 443), (196, 445), (211, 0)],
  [(246, 437), (245, 441), (205, 426), (190, 425), (192, 435), (194, 439), (195, 443), (196, 445), (211, 0)],
  [(239, 119), (249, 375), (244, 114), (37, 91), (41, 93), (53, 103), (58, 105), (67, 109), (69, 111), (70, 113), (73, 117), (214, 356), (152, 333), (153, 343), (154, 349), (155, 351), (156, 359), (213, 0)],
  [(105, 215), (110, 219), (111, 223), (112, 229), (113, 231), (114, 233), (115, 235), (116, 239), (203, 0)],
  [(236, 291), (133, 279), (136, 283), (141, 293), (142, 295), (143, 299), (202, 0)],
  [(236, 291), (237, 297), (238, 277), (239, 119), (252, 217), (253, 287), (220, 228), (226, 236), (123, 0)],
  [(108, 215), (117, 219), (119, 223), (121, 229), (124, 233), (125, 235), (126, 239), (219, 0)],
  [(38, 91), (48, 95), (64, 107), (73, 115), (243, 0)],
  [(239, 119), (252, 217), (255, 231), (256, 117), (34, 91), (55, 105), (63, 115), (220, 0)],
  [(239, 119), (252, 217), (255, 231), (256, 117), (257, 107), (244, 94), (32, 91), (43, 105), (220, 0)],
  [(255, 231), (256, 117), (32, 91), (42, 103), (43, 105), (45, 109), (46, 113), (47, 115), (254, 0)],
  [(236, 291), (237, 297), (238, 277), (239, 119), (252, 217), (253, 287), (255, 231), (259, 95), (258, 228), (244, 106), (123, 237), (34, 91), (51, 103), (55, 105), (61, 109), (62, 113), (226, 0)],
  [(239, 119), (252, 217), (255, 231), (244, 106), (34, 91), (51, 103), (55, 105), (62, 113), (221, 0)],
  [(236, 291), (237, 297), (238, 277), (239, 119), (252, 217), (253, 287), (255, 231), (106, 215), (118, 229), (120, 237), (261, 94), (32, 91), (42, 103), (43, 105), (45, 109), (46, 113), (226, 0)],
  [(236, 291), (237, 297), (238, 277), (239, 119), (252, 217), (253, 287), (255, 231), (262, 223), (260, 232), (122, 229), (127, 237), (261, 94), (32, 91), (42, 103), (43, 105), (45, 109), (46, 113), (226, 0)],
  [(158, 361), (166, 365), (169, 371), (171, 377), (172, 383), (251, 0)],
  [(164, 363), (171, 367), (177, 381), (178, 389), (245, 441), (248, 423), (205, 426), (250, 420), (182, 0)],
  [(265, 377), (160, 361), (168, 365), (174, 371), (180, 383), (251, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(245, 441), (248, 423), (205, 426), (250, 420), (182, 0)],
  [(265, 377), (247, 381), (264, 367), (266, 389), (267, 362), (157, 361), (161, 365), (162, 371), (165, 383), (251, 0)],
  [(252, 217), (255, 231), (256, 117), (268, 106), (34, 91), (55, 105), (62, 113), (63, 115), (262, 223), (263, 214), (107, 229), (109, 239), (218, 0)],
  [(236, 291), (238, 277), (256, 117), (269, 94), (139, 283), (150, 299), (32, 91), (43, 105), (44, 107), (45, 109), (46, 113), (47, 115), (215, 0)],
  [(236, 291), (237, 297), (238, 277), (239, 119), (256, 117), (269, 94), (270, 295), (32, 91), (42, 103), (43, 105), (44, 107), (45, 109), (46, 113), (47, 115), (210, 292), (138, 283), (148, 299), (215, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 247 then hintsAtPart0[i-227]?.getD [] else (if i < 267 then hintsAtPart1[i-247]?.getD [] else hintsAtPart2[i-267]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (227+i)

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
theorem allSeedsChunk224 : (List.range' 224 3).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 227) : testSeed i = true := by
  have partition : List.range 227 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 3) := by decide +kernel
  have all : (List.range 227).all testSeed = true := by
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
theorem allRupChunk36 : (List.range' 36 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 45) : testRup i = true := by
  have partition : List.range 45 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 9) := by decide +kernel
  have all : (List.range 45).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 227 271 allSeeds
  · intro j lo hi
    have check := allRup (j-227) (by omega)
    have e : 227+(j-227) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29940_aux

theorem PEqualNP.Outside.L_lib_29940 :
    let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 14], [0, 6], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [5, 6]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29940_aux.verified M hM
