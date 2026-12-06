import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29929_aux
def base : List (List ℕ) := [[2, 9], [0, 6], [3, 11], [4, 10], [5, 13], [1, 14], [0, 7], [2, 8], [0, 2], [2, 3], [4, 12], [3, 10], [4, 5], [1, 5], [0, 1]]
def n : ℕ := 15
def s : ℕ := 0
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
  [35, 37],
  [35, 49],
  [37, 41],
  [37, 45],
  [37, 47],
  [37, 53],
  [37, 55],
  [37, 59],
  [39, 45],
  [39, 47],
  [41, 49],
  [45, 47],
  [45, 49],
  [45, 57],
  [47, 49],
  [47, 57],
  [47, 59],
  [49, 53],
  [49, 55],
  [49, 59]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [61, 63],
  [61, 69],
  [61, 71],
  [61, 73],
  [61, 75],
  [61, 77],
  [61, 79],
  [61, 81],
  [61, 85],
  [61, 87],
  [63, 79],
  [63, 89],
  [69, 79],
  [69, 89],
  [71, 77],
  [71, 81],
  [71, 89],
  [73, 79],
  [73, 89],
  [75, 79]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [75, 89],
  [77, 79],
  [77, 89],
  [79, 81],
  [79, 85],
  [79, 87],
  [79, 89],
  [81, 89],
  [85, 89],
  [87, 89],
  [93, 95],
  [93, 101],
  [93, 103],
  [93, 105],
  [93, 107],
  [93, 109],
  [93, 113],
  [93, 115],
  [93, 117],
  [93, 119]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [95, 101],
  [95, 103],
  [95, 105],
  [95, 107],
  [95, 109],
  [95, 113],
  [95, 115],
  [95, 117],
  [95, 119],
  [101, 103],
  [101, 105],
  [101, 107],
  [101, 113],
  [103, 105],
  [103, 107],
  [103, 109],
  [103, 113],
  [103, 115],
  [103, 117],
  [103, 119]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [105, 107],
  [105, 109],
  [105, 113],
  [105, 115],
  [105, 117],
  [105, 119],
  [107, 113],
  [107, 115],
  [107, 117],
  [107, 119],
  [109, 113],
  [113, 115],
  [113, 117],
  [113, 119],
  [115, 117],
  [121, 123],
  [121, 125],
  [121, 133],
  [121, 135],
  [121, 141]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [121, 143],
  [121, 145],
  [123, 127],
  [123, 137],
  [123, 139],
  [123, 149],
  [125, 127],
  [125, 137],
  [125, 139],
  [125, 149],
  [127, 133],
  [127, 135],
  [127, 141],
  [127, 143],
  [127, 145],
  [133, 137],
  [133, 139],
  [133, 149],
  [135, 137],
  [135, 139]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [135, 149],
  [137, 141],
  [137, 143],
  [137, 145],
  [139, 141],
  [139, 143],
  [139, 145],
  [141, 149],
  [143, 149],
  [145, 149],
  [185, 187],
  [185, 189],
  [185, 191],
  [185, 197],
  [185, 199],
  [185, 205],
  [185, 207],
  [185, 209],
  [187, 191],
  [187, 197]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [187, 203],
  [187, 205],
  [187, 209],
  [189, 203],
  [191, 197],
  [191, 199],
  [191, 203],
  [197, 199],
  [197, 203],
  [197, 205],
  [197, 209],
  [199, 203],
  [199, 205],
  [199, 209],
  [203, 205],
  [203, 207],
  [203, 209],
  [211, 213],
  [211, 219],
  [211, 221]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [211, 223],
  [211, 231],
  [211, 233],
  [211, 235],
  [211, 237],
  [213, 217],
  [213, 229],
  [213, 237],
  [213, 239],
  [217, 221],
  [217, 223],
  [217, 231],
  [217, 233],
  [217, 239],
  [219, 221],
  [219, 233],
  [219, 235],
  [219, 239],
  [221, 229],
  [221, 231]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [221, 235],
  [221, 237],
  [223, 229],
  [223, 237],
  [223, 239],
  [229, 231],
  [229, 233],
  [229, 239],
  [231, 233],
  [231, 237],
  [231, 239],
  [233, 235],
  [233, 237],
  [235, 237],
  [235, 239],
  [237, 239],
  [243, 251],
  [243, 259],
  [243, 263],
  [243, 265]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [243, 269],
  [247, 251],
  [247, 259],
  [247, 263],
  [247, 265],
  [247, 269],
  [249, 251],
  [249, 259],
  [249, 263],
  [249, 265],
  [249, 269],
  [251, 255],
  [251, 259],
  [251, 263],
  [251, 267],
  [255, 263],
  [255, 265],
  [255, 269],
  [259, 263],
  [259, 265]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [259, 267],
  [259, 269],
  [263, 265],
  [263, 267],
  [263, 269],
  [265, 267],
  [267, 269],
  [271, 279],
  [271, 283],
  [271, 285],
  [271, 291],
  [271, 293],
  [273, 279],
  [273, 283],
  [273, 285],
  [273, 287],
  [273, 291],
  [273, 293],
  [273, 295],
  [273, 297]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [279, 283],
  [279, 285],
  [279, 287],
  [279, 293],
  [279, 297],
  [279, 299],
  [283, 287],
  [283, 291],
  [283, 293],
  [283, 295],
  [283, 297],
  [285, 297],
  [287, 291],
  [287, 293],
  [291, 297],
  [293, 297],
  [295, 297],
  [333, 341],
  [333, 349],
  [333, 355]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [333, 359],
  [339, 341],
  [339, 349],
  [339, 355],
  [339, 359],
  [341, 343],
  [341, 345],
  [341, 347],
  [341, 349],
  [341, 357],
  [343, 349],
  [343, 355],
  [343, 359],
  [345, 349],
  [345, 355],
  [345, 359],
  [347, 349],
  [347, 355],
  [347, 359],
  [349, 355]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [349, 357],
  [349, 359],
  [355, 357],
  [357, 359],
  [391, 395],
  [391, 403],
  [391, 405],
  [391, 411],
  [391, 413],
  [391, 415],
  [395, 397],
  [395, 403],
  [395, 405],
  [395, 409],
  [395, 411],
  [395, 413],
  [395, 415],
  [395, 419],
  [397, 403],
  [397, 405]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [397, 411],
  [397, 413],
  [397, 415],
  [403, 405],
  [403, 407],
  [403, 409],
  [403, 411],
  [403, 413],
  [403, 415],
  [403, 419],
  [405, 409],
  [405, 411],
  [405, 413],
  [405, 415],
  [405, 419],
  [407, 411],
  [407, 413],
  [407, 415],
  [409, 411],
  [409, 413]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [409, 415],
  [411, 413],
  [411, 419],
  [413, 415],
  [413, 419],
  [415, 419],
  [425, 427],
  [425, 429],
  [425, 437],
  [425, 439],
  [425, 447],
  [427, 429],
  [427, 433],
  [427, 435],
  [427, 437],
  [427, 439],
  [427, 443],
  [427, 447],
  [429, 433],
  [429, 435]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [429, 437],
  [429, 439],
  [429, 443],
  [433, 437],
  [433, 439],
  [433, 447],
  [435, 439],
  [435, 447],
  [437, 439],
  [437, 443],
  [437, 447],
  [439, 443],
  [439, 447],
  [443, 447],
  [122, 124, 132, 134, 140, 142, 144],
  [394, 402, 404, 410, 412, 414],
  [426, 428, 436, 438, 446],
  [262, 268, 332, 338, 340, 342, 344, 346, 348, 354, 356],
  [62, 68, 70, 72, 74, 76, 78, 80, 84, 86, 268],
  [278, 282, 284, 286, 290, 292, 294, 296, 390, 408, 418]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [94, 102, 104, 106, 112, 114, 116, 390, 396, 408, 418],
  [92, 94, 102, 104, 106, 112, 114, 120, 126, 138, 148],
  [92, 94, 102, 104, 106, 112, 116],
  [92, 102, 104, 106, 112, 114, 116, 246, 250, 258, 268],
  [60, 70, 78, 88, 92, 94, 102, 104, 106, 114, 116],
  [60, 76, 78, 88, 92, 94, 100, 102, 104, 114, 116],
  [92, 100, 102, 104, 106, 114, 116, 118, 246, 258, 262],
  [62, 68, 72, 74, 76, 80, 84, 86, 250, 258, 268],
  [114, 116, 390, 394, 396, 402, 404, 406, 408, 412, 418],
  [186, 188, 196, 198, 206, 394, 402, 410, 412, 414, 418],
  [92, 100, 102, 114, 116, 118, 184, 186, 196, 198, 202],
  [100, 114, 116, 118, 424, 426, 432, 434, 436, 438, 442],
  [340, 348, 354, 358, 424, 428, 432, 434, 436, 442, 446],
  [278, 284, 286, 290, 292, 294, 296, 390, 402, 408, 418],
  [92, 100, 102, 104, 106, 108, 114, 116, 246, 262, 268, 270, 292, 298],
  [92, 94, 100, 102, 104, 112, 114, 116, 118],
  [92, 94, 100, 102, 106, 112, 114, 116, 186, 198, 208, 212, 218, 220, 222, 230, 232, 234, 236],
  [34, 36, 44, 46, 48, 92, 100, 112, 114, 116, 118],
  [36, 44, 46, 48, 92, 94, 100, 112, 114, 116, 118],
  [426, 428, 438, 446]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [210, 220, 232, 234, 238, 332, 338, 342, 344, 348, 356],
  [36, 48, 92, 94, 100, 104, 106, 112, 114, 116, 118],
  [120, 136, 138, 148, 272, 278, 282, 284, 290, 292, 294],
  [272, 278, 282, 284, 290, 292, 296],
  [62, 68, 72, 74, 76, 80, 86, 250, 258, 264, 268],
  [62, 68, 72, 74, 76, 78, 80, 86, 250, 264, 268],
  [258, 262, 332, 338, 340, 342, 344, 346, 354, 356, 358],
  [36, 38, 46, 48, 56, 394, 404, 410, 412, 414, 418],
  [210, 216, 218, 228, 236, 402, 404, 410, 412, 414, 418],
  [34, 40, 44, 46, 48, 52, 58, 332, 338, 354, 356],
  [34, 40, 44, 46, 48, 52, 54, 58, 332, 338, 356],
  [34, 40, 44, 46, 52, 54, 58, 332, 338, 348, 356],
  [250, 262, 264, 268, 332, 338, 342, 344, 346, 348, 356],
  [210, 220, 232, 238, 332, 338, 342, 344, 348, 354, 356],
  [112, 116, 390, 394, 396, 402, 404, 406, 408, 414, 418],
  [92, 94, 102, 106, 112, 116, 186, 190, 198, 204, 208, 212, 218, 222, 230, 232, 236],
  [92, 100, 102, 106, 114, 116, 118, 184, 186, 198, 202, 246, 254, 258, 262],
  [36, 38, 48, 56, 58, 394, 404, 406, 410, 412, 414],
  [92, 100, 102, 106, 112, 114, 116, 184, 186, 198, 208, 246, 254, 258, 268],
  [184, 190, 196, 202, 204, 208, 332, 338, 342, 348, 356]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [340, 354, 358, 424, 428, 432, 434, 436, 438, 442, 446],
  [242, 246, 248, 266, 270, 272, 278, 296, 424, 426, 428, 446],
  [100, 108, 112, 114, 116, 118, 270, 272, 282, 284, 286, 424, 426, 432, 434, 436],
  [47, 92, 94, 100, 104, 106, 112, 114, 116, 118],
  [48, 92, 338, 354, 356, 332, 94, 100, 104, 106, 112, 114, 116, 118],
  [107],
  [425],
  [263, 242, 246, 270, 428, 296, 272, 278, 426, 446],
  [242, 246, 428, 270, 296, 272, 278, 426, 446, 332, 338, 340, 342, 344, 346, 354, 356, 358],
  [243, 332, 338, 340, 342, 344, 346, 354, 356, 358],
  [358, 270, 354, 428, 340, 296, 272, 278, 426, 446, 436],
  [269, 242, 428, 270, 296, 272, 278, 426, 446],
  [242, 270, 428, 296, 272, 278, 426, 446, 332, 338, 340, 342, 344, 346, 348, 354, 356],
  [270, 272, 354, 428, 296, 340, 278, 426, 446, 436],
  [272, 278, 292, 296, 354, 428, 340, 426, 446, 436],
  [347, 446, 442, 428, 432, 434, 436],
  [391],
  [273, 418, 408],
  [121],
  [127]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [427, 340, 354, 358],
  [428, 442, 354, 340, 358, 434, 348, 446],
  [442, 434, 116, 114, 100, 118, 354, 340, 358, 348, 446],
  [443],
  [278, 272, 426, 340, 296, 354, 446, 428],
  [272, 296, 426, 114, 116, 112, 100, 108, 340, 118, 354, 446, 428],
  [137],
  [139],
  [149],
  [115],
  [109],
  [119],
  [297],
  [419],
  [409],
  [404, 410, 116, 402, 414, 394, 112],
  [292, 286, 284, 402, 290, 278],
  [439, 286, 426, 112, 100, 116, 284, 270, 282],
  [433],
  [101]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [397],
  [117],
  [404, 394, 402, 410, 112],
  [447],
  [438, 426],
  [282, 286, 112, 426, 284],
  [286, 284, 402, 112, 426],
  [284, 426, 112, 402],
  [49, 332, 348, 356, 338],
  [269, 426, 278, 270],
  [263, 426, 270, 278],
  [265, 426, 278, 270],
  [355, 250, 264, 338, 262, 332, 348, 346, 268, 356],
  [250, 348, 338, 262, 332, 264, 268, 356, 278, 426],
  [251, 426, 278, 270],
  [349, 278, 426],
  [355, 264, 250, 262, 268],
  [426, 402, 112],
  [341, 338, 264, 346, 262, 332, 348, 250, 268, 356],
  [338, 356, 262, 332, 348, 250, 268, 264, 427, 354]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [339, 427],
  [234, 186, 232, 332, 338, 342, 344, 220, 356, 92, 94, 102, 112, 208, 198, 218, 222, 212, 230, 348],
  [235, 348, 356, 332, 338, 342, 344, 354],
  [199, 356, 332, 338, 342, 348],
  [95, 246, 258, 262],
  [104, 94, 354, 48, 356, 338, 112, 332],
  [231, 348, 356, 332, 338, 342, 344, 354],
  [208, 222, 338, 342, 348, 356, 234, 344, 230, 92, 102, 112, 94, 232, 220, 332, 212, 218],
  [209, 102, 92],
  [219, 348, 356, 332, 338, 342, 344, 354],
  [211, 94, 332, 338, 342, 344, 356, 230, 218, 92, 112, 102, 186, 232, 220, 234, 348],
  [94, 186, 338, 342, 344, 356, 92, 112, 102, 332, 232, 220, 348, 354],
  [262, 95, 346, 354, 342, 338, 332, 340, 348, 344, 356],
  [95, 102, 92, 112, 346, 354, 342, 338, 332, 340, 348, 344, 356],
  [187, 356, 332, 338, 342, 348],
  [394, 410, 402, 198, 186, 188, 206, 196, 112],
  [411, 112],
  [233, 412, 404, 414, 402, 410],
  [345, 427],
  [217, 342, 344, 354, 338, 332, 348, 210, 232, 356]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [342, 348, 354, 338, 332, 344, 210, 356, 404, 412, 218, 402, 236, 410, 414],
  [343, 427],
  [348, 356, 354, 338, 332, 210, 342, 344, 404, 412, 402, 410, 414],
  [349, 427],
  [333, 427],
  [94, 356, 232, 344, 338, 186, 112, 342, 332, 220, 348, 354],
  [340, 354, 112, 186, 404, 402],
  [263, 102, 104, 92, 112],
  [259, 356, 342, 338, 344, 332, 348, 346],
  [354, 402, 186, 404, 112],
  [247, 346, 342, 338, 344, 332, 348, 356],
  [211, 102, 94, 112, 198, 232, 92, 186, 204, 190],
  [213, 236, 412, 210, 402, 404, 218, 410, 414],
  [229, 212, 94, 112, 198, 218, 102, 92, 186, 204, 190, 232, 236],
  [221, 412, 404, 414, 402, 410],
  [190, 204, 112, 198, 218, 102, 92, 186, 236, 94, 404, 402, 210],
  [191, 102, 92],
  [205, 102, 92],
  [95, 246, 258],
  [218, 102, 198, 186, 112, 92, 404, 402]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [102, 92, 186, 112, 198, 404, 402],
  [92, 402, 186, 198, 404, 112],
  [402, 198, 186, 112, 404],
  [93],
  [44, 34, 348, 46, 332, 338, 356, 112],
  [45, 394, 406, 414, 404, 410, 412],
  [36, 58, 406, 394, 48, 404, 412, 414, 112, 94],
  [37, 356, 348, 332, 338, 44, 112],
  [356, 348, 394, 404, 412, 414, 112, 94, 406, 332, 338],
  [348, 394, 404, 412, 414, 112, 94, 406, 332, 338],
  [349, 112],
  [403, 338, 94, 332, 112],
  [356, 404, 112, 402, 102, 332, 338],
  [357, 434],
  [203, 402, 112, 394],
  [196, 402, 186, 198, 394, 112, 102],
  [263, 186, 112, 102, 198, 184],
  [338, 332, 102, 112, 94],
  [339, 112],
  [112, 102, 94]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [81, 102, 94],
  [60, 78, 102, 94, 88],
  [61, 258, 250, 268],
  [79, 258, 250, 268],
  [269, 102, 104],
  [263, 102, 94],
  [258, 78, 94, 102],
  [89, 250, 268],
  [78, 102, 94],
  [279, 246, 104, 262, 102],
  [356, 332, 250, 278, 264, 268, 348, 338, 262],
  [357],
  [341, 250, 268, 102],
  [333, 278],
  [348, 264, 340, 268, 278, 250, 262],
  [349, 278],
  [258, 246, 262, 102],
  [105],
  [246, 262, 102],
  [102, 94]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [278, 250, 338, 268, 262, 264],
  [247, 112],
  [332, 94],
  [94],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 480 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD [])) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 2, 3),
  (1, 1, 2, 9),
  (1, 1, 3, 5),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 3, 14),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 5, 9),
  (1, 1, 7, 8),
  (1, 1, 7, 9),
  (1, 1, 7, 13),
  (1, 1, 8, 9),
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 14)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 0, 1),
  (1, 2, 0, 4),
  (1, 2, 0, 5),
  (1, 2, 0, 6),
  (1, 2, 0, 7),
  (1, 2, 0, 8),
  (1, 2, 0, 9),
  (1, 2, 0, 10),
  (1, 2, 0, 12),
  (1, 2, 0, 13),
  (1, 2, 1, 9),
  (1, 2, 1, 14),
  (1, 2, 4, 9),
  (1, 2, 4, 14),
  (1, 2, 5, 8),
  (1, 2, 5, 10),
  (1, 2, 5, 14),
  (1, 2, 6, 9),
  (1, 2, 6, 14),
  (1, 2, 7, 9)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 7, 14),
  (1, 2, 8, 9),
  (1, 2, 8, 14),
  (1, 2, 9, 10),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 9, 14),
  (1, 2, 10, 14),
  (1, 2, 12, 14),
  (1, 2, 13, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 5),
  (1, 3, 1, 6),
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 1, 14)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 5, 8),
  (1, 3, 5, 11),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 14)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 7, 8),
  (1, 3, 7, 9),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 8, 11),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 9, 11),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 12, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 10)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 0, 11),
  (1, 4, 0, 12),
  (1, 4, 1, 3),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 14),
  (1, 4, 2, 3),
  (1, 4, 2, 8),
  (1, 4, 2, 9),
  (1, 4, 2, 14),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 14),
  (1, 4, 7, 8),
  (1, 4, 7, 9)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 7, 14),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 4, 10, 14),
  (1, 4, 11, 14),
  (1, 4, 12, 14),
  (1, 6, 2, 3),
  (1, 6, 2, 4),
  (1, 6, 2, 5),
  (1, 6, 2, 8),
  (1, 6, 2, 9),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 2, 14),
  (1, 6, 3, 5),
  (1, 6, 3, 8)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 14),
  (1, 6, 4, 11),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 5, 11),
  (1, 6, 8, 9),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 14),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 14),
  (1, 6, 11, 12),
  (1, 6, 11, 13),
  (1, 6, 11, 14),
  (1, 7, 0, 1),
  (1, 7, 0, 4),
  (1, 7, 0, 5)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 0, 6),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 1, 3),
  (1, 7, 1, 9),
  (1, 7, 1, 13),
  (1, 7, 1, 14),
  (1, 7, 3, 5),
  (1, 7, 3, 6),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 14),
  (1, 7, 4, 5),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 14),
  (1, 7, 5, 9),
  (1, 7, 5, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 6, 9),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 9, 10),
  (1, 7, 9, 11),
  (1, 7, 9, 14),
  (1, 7, 10, 11),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 12, 13),
  (1, 7, 12, 14),
  (1, 7, 13, 14),
  (1, 8, 1, 5),
  (1, 8, 1, 9),
  (1, 8, 1, 11),
  (1, 8, 1, 12)
]

def keysAtPart10 : Array (Key) := #[
  (1, 8, 1, 14),
  (1, 8, 3, 5),
  (1, 8, 3, 9),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 14),
  (1, 8, 4, 5),
  (1, 8, 4, 9),
  (1, 8, 4, 11),
  (1, 8, 4, 12),
  (1, 8, 4, 14),
  (1, 8, 5, 7),
  (1, 8, 5, 9),
  (1, 8, 5, 11),
  (1, 8, 5, 13),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 14),
  (1, 8, 9, 11),
  (1, 8, 9, 12)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 9, 13),
  (1, 8, 9, 14),
  (1, 8, 11, 12),
  (1, 8, 11, 13),
  (1, 8, 11, 14),
  (1, 8, 12, 13),
  (1, 8, 13, 14),
  (1, 9, 0, 4),
  (1, 9, 0, 6),
  (1, 9, 0, 7),
  (1, 9, 0, 10),
  (1, 9, 0, 11),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 7),
  (1, 9, 1, 8),
  (1, 9, 1, 10),
  (1, 9, 1, 11),
  (1, 9, 1, 12),
  (1, 9, 1, 13)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 4, 6),
  (1, 9, 4, 7),
  (1, 9, 4, 8),
  (1, 9, 4, 11),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 6, 8),
  (1, 9, 6, 10),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 7, 13),
  (1, 9, 8, 10),
  (1, 9, 8, 11),
  (1, 9, 10, 13),
  (1, 9, 11, 13),
  (1, 9, 12, 13),
  (1, 11, 1, 5),
  (1, 11, 1, 9),
  (1, 11, 1, 12)
]

def keysAtPart13 : Array (Key) := #[
  (1, 11, 1, 14),
  (1, 11, 4, 5),
  (1, 11, 4, 9),
  (1, 11, 4, 12),
  (1, 11, 4, 14),
  (1, 11, 5, 6),
  (1, 11, 5, 7),
  (1, 11, 5, 8),
  (1, 11, 5, 9),
  (1, 11, 5, 13),
  (1, 11, 6, 9),
  (1, 11, 6, 12),
  (1, 11, 6, 14),
  (1, 11, 7, 9),
  (1, 11, 7, 12),
  (1, 11, 7, 14),
  (1, 11, 8, 9),
  (1, 11, 8, 12),
  (1, 11, 8, 14),
  (1, 11, 9, 12)
]

def keysAtPart14 : Array (Key) := #[
  (1, 11, 9, 13),
  (1, 11, 9, 14),
  (1, 11, 12, 13),
  (1, 11, 13, 14),
  (1, 13, 0, 2),
  (1, 13, 0, 6),
  (1, 13, 0, 7),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 0, 12),
  (1, 13, 2, 3),
  (1, 13, 2, 6),
  (1, 13, 2, 7),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 11),
  (1, 13, 2, 12),
  (1, 13, 2, 14),
  (1, 13, 3, 6),
  (1, 13, 3, 7)
]

def keysAtPart15 : Array (Key) := #[
  (1, 13, 3, 10),
  (1, 13, 3, 11),
  (1, 13, 3, 12),
  (1, 13, 6, 7),
  (1, 13, 6, 8),
  (1, 13, 6, 9),
  (1, 13, 6, 10),
  (1, 13, 6, 11),
  (1, 13, 6, 12),
  (1, 13, 6, 14),
  (1, 13, 7, 9),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 7, 14),
  (1, 13, 8, 10),
  (1, 13, 8, 11),
  (1, 13, 8, 12),
  (1, 13, 9, 10),
  (1, 13, 9, 11)
]

def keysAtPart16 : Array (Key) := #[
  (1, 13, 9, 12),
  (1, 13, 10, 11),
  (1, 13, 10, 14),
  (1, 13, 11, 12),
  (1, 13, 11, 14),
  (1, 13, 12, 14),
  (1, 14, 2, 3),
  (1, 14, 2, 4),
  (1, 14, 2, 8),
  (1, 14, 2, 9),
  (1, 14, 2, 13),
  (1, 14, 3, 4),
  (1, 14, 3, 6),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 11),
  (1, 14, 3, 13),
  (1, 14, 4, 6),
  (1, 14, 4, 7)
]

def keysAtPart17 : Array (Key) := #[
  (1, 14, 4, 8),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 6, 8),
  (1, 14, 6, 9),
  (1, 14, 6, 13),
  (1, 14, 7, 9),
  (1, 14, 7, 13),
  (1, 14, 8, 9),
  (1, 14, 8, 11),
  (1, 14, 8, 13),
  (1, 14, 9, 11),
  (1, 14, 9, 13),
  (1, 14, 11, 13),
  (2, 17177, 0, 0),
  (2, 25369, 0, 0),
  (2, 8987, 0, 0),
  (2, 18437, 0, 0),
  (2, 16389, 0, 0),
  (2, 16931, 0, 0)
]

def keysAtPart18 : Array (Key) := #[
  (2, 16939, 0, 0),
  (2, 25129, 0, 0),
  (2, 21033, 0, 0),
  (2, 16941, 0, 0),
  (2, 18985, 0, 0),
  (2, 19209, 0, 0),
  (2, 2573, 0, 0),
  (2, 16933, 0, 0),
  (2, 19439, 0, 0),
  (2, 9113, 0, 0),
  (2, 2957, 0, 0),
  (2, 3023, 0, 0),
  (2, 10711, 0, 0),
  (2, 16995, 0, 0),
  (2, 18445, 0, 0),
  (2, 777, 0, 0),
  (2, 17033, 0, 0),
  (2, 973, 0, 0),
  (2, 969, 0, 0),
  (2, 8731, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 22821, 0, 0),
  (2, 585, 0, 0),
  (2, 25377, 0, 0),
  (2, 21281, 0, 0),
  (2, 21029, 0, 0),
  (2, 20517, 0, 0),
  (2, 2565, 0, 0),
  (2, 9049, 0, 0),
  (2, 8989, 0, 0),
  (2, 19429, 0, 0),
  (2, 23525, 0, 0),
  (2, 23013, 0, 0),
  (2, 22565, 0, 0),
  (2, 18725, 0, 0),
  (2, 21487, 0, 0),
  (2, 21161, 0, 0),
  (2, 2701, 0, 0),
  (2, 25177, 0, 0),
  (2, 17037, 0, 0),
  (2, 22949, 0, 0)
]

def keysAtPart20 : Array (Key) := #[
  (2, 11223, 0, 0),
  (2, 8223, 0, 0),
  (2, 463, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 360 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(4, 37), (14, 49), (381, 0)],
  [(381, 36), (403, 47), (0, 35), (2, 41), (3, 45), (5, 53), (7, 59), (389, 0)],
  [(54, 93), (63, 95), (71, 101), (74, 103), (80, 105), (86, 113), (87, 115), (88, 117), (89, 119), (375, 0)],
  [(326, 427), (327, 429), (328, 437), (329, 439), (330, 447), (356, 0)],
  [(406, 425), (208, 249), (223, 267), (401, 0)],
  [(406, 425), (407, 263), (386, 258), (207, 249), (220, 267), (401, 0)],
  [(197, 259), (198, 263), (386, 0)],
  [(406, 425), (379, 438), (344, 433), (346, 435), (351, 443), (372, 348), (258, 333), (262, 339), (270, 343), (273, 345), (276, 347), (280, 357), (409, 243), (408, 246), (202, 259), (203, 263), (386, 0)],
  [(406, 425), (205, 247), (210, 249), (226, 267), (401, 0)],
  [(411, 269), (357, 262), (203, 247), (407, 0)],
  [(410, 358), (260, 333), (264, 339), (272, 343), (275, 345), (278, 347), (281, 349), (283, 357), (412, 242), (198, 263), (200, 269), (357, 0)],
  [(413, 270), (228, 283), (229, 285), (230, 291), (383, 0)],
  [(406, 425), (267, 341), (276, 349), (277, 355), (278, 359), (372, 0)],
  [(284, 395), (285, 403), (286, 405), (287, 411), (288, 413), (289, 415), (355, 0)],
  [(416, 391), (232, 279), (233, 283), (234, 285), (235, 287), (236, 291), (237, 293), (238, 295), (239, 297), (359, 0)],
  [(95, 123), (96, 125), (97, 133), (98, 135), (99, 141), (100, 143), (101, 145), (354, 0)],
  [(102, 123), (106, 125), (110, 133), (111, 135), (112, 141), (113, 143), (114, 145), (354, 0)],
  [(406, 425), (331, 429), (332, 433), (333, 435), (334, 437), (335, 439), (336, 443), (337, 447), (400, 0)],
  [(406, 425), (420, 427), (379, 438), (344, 433), (348, 437), (372, 0)],
  [(406, 425), (420, 427), (421, 428), (338, 433), (340, 437), (341, 439), (371, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(336, 427), (342, 429), (349, 437), (351, 439), (353, 447), (356, 0)],
  [(379, 438), (348, 437), (413, 270), (414, 292), (231, 0)],
  [(406, 425), (379, 438), (424, 278), (344, 433), (346, 435), (348, 437), (227, 271), (240, 283), (241, 285), (242, 287), (402, 0)],
  [(103, 123), (107, 125), (115, 133), (118, 135), (121, 141), (122, 143), (123, 145), (354, 0)],
  [(104, 123), (108, 125), (116, 133), (119, 135), (124, 141), (125, 143), (126, 145), (354, 0)],
  [(105, 123), (109, 125), (117, 133), (120, 135), (127, 141), (128, 143), (129, 145), (354, 0)],
  [(405, 107), (57, 93), (66, 95), (77, 103), (83, 105), (91, 113), (94, 117), (362, 0)],
  [(405, 107), (418, 121), (419, 127), (427, 139), (428, 149), (429, 115), (55, 93), (64, 95), (75, 103), (81, 105), (90, 113), (361, 0)],
  [(405, 107), (418, 121), (419, 127), (427, 139), (428, 149), (429, 115), (59, 93), (68, 95), (79, 103), (85, 105), (93, 113), (361, 0)],
  [(418, 121), (426, 137), (427, 139), (428, 149), (239, 273), (244, 279), (250, 283), (251, 285), (254, 291), (255, 293), (256, 295), (382, 0)],
  [(297, 395), (309, 403), (314, 405), (322, 411), (324, 413), (325, 415), (355, 0)],
  [(293, 395), (305, 403), (310, 405), (318, 411), (319, 413), (320, 415), (355, 0)],
  [(416, 391), (433, 419), (434, 409), (355, 412), (301, 397), (316, 407), (394, 0)],
  [(416, 391), (432, 297), (433, 419), (434, 409), (373, 294), (417, 273), (249, 283), (383, 0)],
  [(406, 425), (429, 115), (430, 109), (431, 119), (433, 419), (434, 409), (344, 433), (346, 435), (348, 437), (417, 273), (402, 0)],
  [(332, 427), (338, 429), (343, 437), (344, 439), (345, 447), (356, 0)],
  [(405, 107), (418, 121), (419, 127), (427, 139), (428, 149), (429, 115), (51, 93), (60, 95), (69, 103), (70, 105), (72, 113), (361, 0)],
  [(290, 395), (298, 403), (299, 405), (300, 411), (301, 413), (302, 415), (355, 0)],
  [(405, 107), (418, 121), (419, 127), (427, 139), (428, 149), (429, 115), (58, 93), (67, 95), (78, 103), (84, 105), (92, 113), (361, 0)],
  [(416, 391), (429, 115), (433, 419), (434, 409), (440, 397), (441, 117), (435, 414), (317, 407), (323, 413), (368, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(406, 425), (423, 443), (429, 115), (431, 119), (438, 433), (439, 101), (441, 117), (337, 427), (347, 435), (350, 437), (352, 439), (371, 0)],
  [(406, 425), (423, 443), (429, 115), (431, 119), (438, 433), (439, 101), (441, 117), (443, 447), (379, 428), (339, 435), (340, 437), (371, 0)],
  [(432, 297), (433, 419), (434, 409), (439, 101), (441, 117), (444, 438), (417, 273), (437, 270), (227, 279), (230, 291), (231, 293), (383, 0)],
  [(445, 282), (240, 279), (247, 291), (248, 293), (436, 0)],
  [(432, 297), (433, 419), (434, 409), (446, 286), (417, 273), (242, 279), (246, 283), (252, 291), (253, 293), (383, 0)],
  [(1, 35), (10, 41), (12, 45), (14, 47), (17, 53), (18, 55), (19, 59), (391, 0)],
  [(406, 425), (432, 297), (433, 419), (434, 409), (443, 447), (200, 243), (205, 247), (210, 249), (226, 267), (444, 438), (417, 273), (341, 429), (401, 0)],
  [(406, 425), (432, 297), (433, 419), (434, 409), (443, 447), (198, 243), (203, 247), (208, 249), (223, 267), (444, 438), (417, 273), (341, 429), (401, 0)],
  [(406, 425), (432, 297), (433, 419), (434, 409), (443, 447), (199, 243), (204, 247), (209, 249), (225, 267), (444, 438), (417, 273), (341, 429), (401, 0)],
  [(271, 343), (274, 345), (392, 0)],
  [(423, 443), (432, 297), (433, 419), (434, 409), (438, 433), (443, 447), (444, 438), (417, 273), (341, 429), (346, 435), (348, 437), (415, 347), (452, 355), (424, 340), (265, 343), (266, 345), (392, 0)],
  [(406, 425), (432, 297), (433, 419), (434, 409), (443, 447), (196, 243), (201, 247), (206, 249), (214, 267), (444, 438), (417, 273), (341, 429), (401, 0)],
  [(432, 297), (433, 419), (434, 409), (443, 447), (268, 341), (279, 355), (444, 438), (417, 273), (341, 429), (424, 0)],
  [(259, 333), (263, 339), (271, 343), (274, 345), (277, 347), (279, 349), (282, 357), (392, 0)],
  [(432, 297), (433, 419), (434, 409), (443, 447), (444, 438), (447, 284), (417, 273), (341, 429), (348, 437), (229, 271), (241, 279), (449, 269), (450, 263), (451, 265), (454, 251), (455, 349), (456, 355), (413, 340), (257, 333), (261, 339), (269, 357), (453, 0)],
  [(265, 343), (266, 345), (392, 0)],
  [(406, 425), (423, 443), (438, 433), (443, 447), (331, 429), (333, 435), (334, 437), (415, 347), (458, 341), (372, 358), (272, 343), (275, 345), (357, 0)],
  [(261, 341), (263, 355), (264, 359), (420, 0)],
  [(405, 107), (429, 115), (439, 101), (441, 117), (376, 236), (164, 211), (195, 239), (380, 0)],
  [(163, 211), (180, 221), (191, 233), (194, 239), (393, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(134, 185), (145, 191), (147, 197), (151, 203), (152, 205), (153, 209), (399, 0)],
  [(405, 107), (429, 115), (431, 119), (439, 101), (441, 117), (50, 93), (61, 103), (62, 105), (366, 0)],
  [(405, 107), (416, 391), (429, 115), (431, 119), (433, 419), (434, 409), (439, 101), (440, 397), (441, 117), (360, 102), (404, 92), (52, 0)],
  [(161, 211), (179, 221), (188, 233), (190, 239), (393, 0)],
  [(463, 199), (461, 186), (130, 185), (138, 191), (139, 197), (140, 203), (141, 205), (399, 0)],
  [(429, 115), (431, 119), (439, 101), (441, 117), (137, 185), (142, 187), (150, 197), (153, 199), (156, 203), (370, 0)],
  [(158, 211), (174, 221), (175, 233), (177, 239), (393, 0)],
  [(157, 213), (160, 223), (468, 209), (467, 0)],
  [(468, 209), (463, 199), (462, 235), (466, 231), (469, 219), (470, 211), (380, 238), (168, 213), (184, 223), (461, 0)],
  [(405, 107), (429, 115), (431, 119), (439, 101), (441, 117), (50, 93), (61, 103), (62, 105), (357, 268), (205, 247), (221, 259), (366, 0)],
  [(405, 107), (429, 115), (441, 117), (62, 105), (472, 262), (203, 247), (213, 251), (218, 259), (224, 269), (363, 0)],
  [(130, 185), (138, 191), (139, 197), (140, 203), (141, 205), (142, 209), (399, 0)],
  [(433, 419), (442, 404), (312, 413), (313, 415), (369, 0)],
  [(416, 391), (429, 115), (433, 419), (434, 409), (440, 397), (441, 117), (294, 395), (306, 403), (311, 405), (315, 407), (321, 413), (368, 0)],
  [(433, 419), (162, 211), (172, 217), (175, 219), (186, 229), (192, 237), (388, 0)],
  [(266, 341), (274, 355), (275, 359), (420, 0)],
  [(169, 221), (173, 239), (393, 0)],
  [(433, 419), (462, 235), (477, 233), (479, 217), (388, 228), (178, 221), (187, 239), (380, 0)],
  [(265, 341), (271, 355), (272, 359), (420, 0)],
  [(462, 235), (469, 219), (477, 233), (480, 236), (181, 221), (195, 239), (380, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(268, 341), (279, 355), (281, 359), (420, 0)],
  [(257, 341), (259, 355), (260, 359), (420, 0)],
  [(448, 49), (465, 104), (53, 93), (73, 103), (471, 0)],
  [(423, 443), (438, 433), (443, 447), (476, 411), (457, 426), (442, 394), (331, 429), (333, 435), (334, 437), (420, 358), (460, 339), (478, 345), (481, 343), (483, 349), (484, 333), (295, 413), (296, 415), (415, 347), (283, 357), (477, 233), (482, 210), (159, 221), (485, 94), (50, 93), (61, 103), (473, 0)],
  [(405, 107), (429, 115), (441, 117), (203, 247), (213, 251), (218, 259), (224, 269), (363, 0)],
  [(212, 251), (218, 263), (219, 265), (221, 269), (392, 0)],
  [(405, 107), (429, 115), (431, 119), (439, 101), (441, 117), (457, 426), (476, 411), (486, 340), (460, 339), (478, 345), (481, 343), (483, 349), (484, 333), (442, 394), (267, 347), (269, 357), (295, 413), (296, 415), (488, 259), (477, 233), (482, 210), (159, 221), (485, 94), (50, 93), (61, 103), (62, 105), (487, 263), (366, 246), (201, 251), (204, 265), (205, 269), (392, 0)],
  [(201, 251), (203, 263), (204, 265), (205, 269), (392, 0)],
  [(405, 107), (429, 115), (439, 101), (441, 117), (157, 213), (158, 219), (159, 221), (160, 223), (161, 231), (163, 235), (164, 237), (468, 209), (376, 0)],
  [(433, 419), (165, 217), (166, 229), (388, 0)],
  [(405, 107), (441, 117), (182, 223), (185, 231), (468, 209), (395, 0)],
  [(433, 419), (159, 211), (169, 217), (174, 219), (178, 229), (181, 237), (388, 0)],
  [(405, 107), (433, 419), (441, 117), (476, 411), (468, 209), (442, 394), (295, 413), (296, 415), (477, 233), (492, 213), (493, 229), (388, 216), (170, 223), (171, 231), (395, 0)],
  [(429, 115), (431, 119), (439, 101), (441, 117), (132, 185), (138, 187), (144, 197), (145, 199), (146, 203), (370, 0)],
  [(429, 115), (431, 119), (439, 101), (441, 117), (135, 185), (141, 187), (149, 197), (152, 199), (154, 203), (370, 0)],
  [(50, 93), (61, 103), (62, 105), (65, 113), (464, 262), (487, 0)],
  [(476, 411), (468, 209), (496, 191), (497, 205), (457, 426), (489, 354), (442, 394), (460, 339), (478, 345), (481, 343), (483, 349), (484, 333), (277, 347), (282, 357), (295, 413), (296, 415), (488, 259), (490, 247), (477, 233), (494, 221), (498, 95), (491, 211), (495, 236), (167, 213), (183, 223), (189, 231), (193, 235), (461, 0)],
  [(457, 426), (489, 354), (499, 218), (460, 339), (478, 345), (481, 343), (483, 349), (484, 333), (282, 357), (158, 211), (174, 221), (175, 233), (176, 235), (177, 239), (380, 0)],
  [(405, 107), (429, 115), (431, 119), (439, 101), (441, 117), (457, 426), (489, 354), (500, 102), (460, 339), (483, 349), (484, 333), (282, 357), (61, 95), (73, 105), (448, 49), (403, 47), (381, 36), (0, 35), (2, 41), (3, 45), (5, 53), (6, 55), (7, 59), (390, 0)],
  [(405, 107), (416, 391), (429, 115), (433, 419), (434, 409), (440, 397), (441, 117), (501, 92), (50, 95), (52, 103), (53, 105), (360, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(405, 107), (416, 391), (429, 115), (433, 419), (434, 409), (440, 397), (441, 117), (50, 95), (52, 103), (53, 105), (56, 113), (360, 0)],
  [(429, 115), (431, 119), (439, 101), (441, 117), (503, 93), (448, 49), (377, 36), (2, 41), (5, 53), (6, 55), (7, 59), (390, 0)],
  [(433, 419), (3, 37), (8, 39), (11, 47), (12, 49), (13, 57), (387, 0)],
  [(429, 115), (431, 119), (439, 101), (441, 117), (503, 93), (476, 411), (505, 45), (378, 46), (9, 39), (15, 57), (397, 0)],
  [(0, 35), (4, 47), (504, 0)],
  [(429, 115), (431, 119), (439, 101), (441, 117), (503, 93), (476, 411), (448, 49), (505, 45), (507, 37), (378, 46), (506, 58), (16, 0)],
  [(423, 443), (429, 115), (430, 109), (431, 119), (432, 297), (433, 419), (434, 409), (439, 101), (441, 117), (443, 447), (508, 356), (417, 273), (269, 341), (282, 355), (283, 359), (420, 427), (422, 434), (425, 428), (339, 0)],
  [(429, 115), (430, 109), (431, 119), (432, 297), (433, 419), (434, 409), (439, 101), (441, 117), (443, 447), (268, 341), (279, 355), (483, 427), (417, 273), (444, 438), (425, 428), (341, 0)],
  [(291, 395), (303, 405), (304, 407), (307, 413), (308, 415), (510, 349), (509, 0)],
  [(503, 93), (510, 349), (457, 426), (481, 343), (463, 199), (474, 187), (500, 0)],
  [(423, 443), (429, 115), (431, 119), (439, 101), (441, 117), (443, 447), (269, 341), (280, 349), (282, 355), (283, 359), (422, 0)],
  [(140, 187), (143, 189), (148, 197), (151, 199), (155, 207), (476, 411), (475, 0)],
  [(429, 115), (431, 119), (433, 419), (439, 101), (441, 117), (503, 93), (476, 411), (502, 404), (514, 203), (312, 413), (313, 415), (370, 184), (131, 189), (136, 207), (369, 0)],
  [(405, 107), (429, 115), (439, 101), (441, 117), (503, 93), (203, 247), (215, 255), (218, 259), (224, 269), (468, 209), (398, 0)],
  [(405, 107), (423, 443), (429, 115), (431, 119), (438, 433), (439, 101), (441, 117), (443, 447), (503, 93), (510, 349), (511, 403), (457, 426), (331, 429), (333, 435), (334, 437), (478, 345), (481, 343), (513, 357), (415, 347), (463, 199), (474, 187), (512, 404), (488, 259), (490, 247), (292, 395), (514, 203), (515, 196), (133, 185), (516, 263), (396, 254), (211, 251), (216, 265), (217, 269), (392, 0)],
  [(423, 443), (429, 115), (430, 109), (431, 119), (432, 297), (433, 419), (434, 409), (439, 101), (441, 117), (443, 447), (261, 341), (262, 349), (263, 355), (264, 359), (460, 427), (417, 273), (422, 434), (425, 428), (339, 0)],
  [(423, 443), (429, 115), (430, 109), (431, 119), (432, 297), (433, 419), (434, 409), (439, 101), (441, 117), (443, 447), (510, 349), (518, 339), (417, 273), (517, 332), (257, 341), (259, 355), (260, 359), (484, 427), (422, 434), (425, 428), (339, 0)],
  [(405, 107), (429, 115), (441, 117), (503, 93), (27, 61), (35, 71), (43, 79), (47, 89), (519, 112), (364, 104), (82, 0)],
  [(405, 107), (429, 115), (439, 101), (441, 117), (503, 93), (519, 112), (82, 105), (364, 70), (365, 76), (34, 0)],
  [(20, 63), (21, 69), (22, 71), (23, 73), (24, 75), (25, 77), (26, 79), (27, 81), (28, 85), (29, 87), (358, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(30, 63), (32, 69), (37, 73), (39, 75), (41, 77), (43, 81), (44, 85), (45, 87), (367, 0)],
  [(405, 107), (429, 115), (431, 119), (439, 101), (441, 117), (503, 93), (205, 247), (221, 259), (224, 263), (366, 0)],
  [(213, 251), (218, 259), (222, 265), (224, 269), (520, 81), (522, 61), (523, 79), (521, 88), (31, 63), (33, 69), (38, 73), (40, 75), (42, 77), (49, 87), (384, 0)],
  [(405, 107), (429, 115), (431, 119), (439, 101), (441, 117), (503, 93), (519, 112), (520, 81), (525, 263), (82, 105), (366, 246), (524, 269), (201, 251), (204, 265), (522, 61), (521, 88), (31, 63), (33, 69), (38, 73), (40, 75), (42, 77), (49, 87), (384, 0)],
  [(31, 63), (33, 69), (36, 71), (38, 73), (40, 75), (42, 77), (46, 79), (47, 81), (48, 85), (49, 87), (358, 0)],
  [(520, 81), (526, 258), (212, 251), (219, 265), (221, 269), (527, 89), (521, 60), (20, 63), (21, 69), (23, 73), (24, 75), (25, 77), (29, 87), (385, 0)],
  [(405, 107), (429, 115), (430, 109), (439, 101), (441, 117), (503, 93), (227, 271), (243, 293), (245, 299), (524, 269), (374, 0)],
  [(453, 426), (456, 355), (459, 0)],
  [(269, 341), (282, 355), (283, 359), (513, 434), (420, 427), (346, 439), (444, 0)],
  [(531, 357), (257, 333), (261, 339), (265, 343), (266, 345), (267, 347), (268, 349), (527, 89), (488, 259), (490, 247), (522, 61), (523, 79), (498, 95), (521, 0)],
  [(423, 443), (429, 115), (431, 119), (432, 297), (433, 419), (434, 409), (439, 101), (441, 117), (443, 447), (257, 341), (258, 349), (259, 355), (260, 359), (484, 427), (417, 273), (422, 434), (424, 428), (339, 0)],
  [(423, 443), (429, 115), (431, 119), (432, 297), (433, 419), (434, 409), (439, 101), (441, 117), (443, 447), (531, 357), (533, 333), (456, 355), (417, 273), (530, 338), (264, 359), (460, 427), (422, 434), (424, 428), (339, 0)],
  [(483, 427), (455, 0)],
  [(405, 107), (429, 115), (431, 119), (439, 101), (441, 117), (503, 93), (498, 95), (366, 104), (519, 112), (82, 0)],
  [(62, 95), (73, 103), (82, 113), (519, 0)],
  [(537, 105), (536, 258), (524, 269), (529, 279), (212, 251), (219, 265), (535, 349), (532, 341), (534, 0)],
  [(537, 105), (520, 81), (525, 263), (528, 78), (524, 269), (538, 246), (30, 63), (32, 69), (37, 73), (39, 75), (41, 77), (44, 85), (45, 87), (201, 251), (202, 259), (367, 0)],
  [(531, 357), (533, 333), (535, 349), (530, 0)],
  [(531, 357), (201, 251), (203, 263), (204, 265), (205, 269), (510, 349), (518, 339), (456, 355), (540, 278), (240, 283), (241, 285), (242, 287), (445, 426), (459, 332), (484, 0)],
  [(405, 107), (429, 115), (431, 119), (439, 101), (441, 117), (503, 93), (531, 357), (537, 105), (539, 102), (76, 113), (510, 349), (518, 339), (448, 49), (381, 36), (3, 45), (507, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(423, 443), (429, 115), (430, 109), (431, 119), (432, 297), (433, 419), (434, 409), (439, 101), (441, 117), (443, 447), (539, 102), (542, 332), (417, 273), (76, 113), (257, 341), (258, 349), (259, 355), (260, 359), (484, 427), (422, 434), (425, 428), (339, 0)],
  [(503, 93), (537, 105), (543, 94), (61, 103), (65, 113), (487, 263), (541, 247), (538, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 483 then (if i < 443 then (if i < 423 then hintsAtPart0[i-403]?.getD [] else hintsAtPart1[i-423]?.getD []) else (if i < 463 then hintsAtPart2[i-443]?.getD [] else hintsAtPart3[i-463]?.getD [])) else (if i < 523 then (if i < 503 then hintsAtPart4[i-483]?.getD [] else hintsAtPart5[i-503]?.getD []) else (if i < 543 then hintsAtPart6[i-523]?.getD [] else hintsAtPart7[i-543]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (403+i)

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
theorem allSeedsChunk400 : (List.range' 400 3).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 403) : testSeed i = true := by
  have partition : List.range 403 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 3) := by decide +kernel
  have all : (List.range 403).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400]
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
theorem allRupChunk132 : (List.range' 132 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 142) : testRup i = true := by
  have partition : List.range 142 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 10) := by decide +kernel
  have all : (List.range 142).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 403 544 allSeeds
  · intro j lo hi
    have check := allRup (j-403) (by omega)
    have e : 403+(j-403) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29929_aux

theorem PEqualNP.Outside.L_lib_29929 :
    let N : List (List ℕ) := [[2, 9], [0, 6], [3, 11], [4, 10], [5, 13], [1, 14], [0, 7], [2, 8], [0, 2], [2, 3], [4, 12], [3, 10], [4, 5], [1, 5], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29929_aux.verified M hM
