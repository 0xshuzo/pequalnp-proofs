import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29907_aux
def base : List (List ℕ) := [[2, 3], [0, 6], [3, 8], [4, 8], [5, 12], [1, 14], [0, 7], [2, 9], [4, 10], [0, 2], [4, 11], [4, 5], [5, 13], [1, 5], [0, 1]]
def n : ℕ := 15
def s : ℕ := 0
def t : ℕ := 8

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
  [35, 55],
  [37, 41],
  [37, 45],
  [37, 49],
  [37, 51],
  [37, 53],
  [37, 59],
  [39, 41],
  [39, 45],
  [39, 49],
  [39, 59],
  [41, 57],
  [45, 55],
  [45, 57],
  [49, 55],
  [49, 57],
  [57, 59],
  [63, 71],
  [63, 81]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [63, 83],
  [63, 89],
  [69, 71],
  [69, 81],
  [69, 83],
  [69, 89],
  [71, 73],
  [71, 75],
  [71, 79],
  [71, 85],
  [71, 87],
  [71, 89],
  [73, 81],
  [73, 83],
  [73, 89],
  [75, 81],
  [75, 83],
  [75, 89],
  [79, 81],
  [79, 83]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [79, 89],
  [81, 85],
  [81, 87],
  [81, 89],
  [83, 85],
  [83, 87],
  [83, 89],
  [85, 89],
  [87, 89],
  [93, 95],
  [93, 103],
  [93, 105],
  [93, 109],
  [93, 111],
  [93, 113],
  [93, 115],
  [93, 117],
  [95, 101],
  [95, 103],
  [95, 105]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [95, 109],
  [95, 111],
  [95, 113],
  [95, 115],
  [95, 117],
  [95, 119],
  [101, 103],
  [101, 105],
  [103, 105],
  [103, 109],
  [103, 111],
  [103, 113],
  [103, 115],
  [103, 117],
  [103, 119],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 117]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [105, 119],
  [109, 117],
  [111, 115],
  [111, 117],
  [113, 115],
  [113, 117],
  [115, 117],
  [121, 123],
  [121, 125],
  [121, 133],
  [121, 135],
  [121, 137],
  [121, 141],
  [121, 143],
  [121, 147],
  [123, 127],
  [123, 137],
  [123, 139],
  [123, 141],
  [123, 143]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [123, 149],
  [125, 127],
  [125, 137],
  [125, 139],
  [125, 141],
  [125, 143],
  [125, 147],
  [125, 149],
  [127, 133],
  [127, 135],
  [127, 137],
  [127, 141],
  [127, 143],
  [127, 147],
  [133, 137],
  [133, 139],
  [133, 141],
  [133, 143],
  [133, 149],
  [135, 137]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [135, 139],
  [135, 141],
  [135, 143],
  [135, 147],
  [135, 149],
  [137, 139],
  [137, 147],
  [137, 149],
  [139, 141],
  [139, 143],
  [139, 147],
  [141, 147],
  [141, 149],
  [143, 147],
  [143, 149],
  [147, 149],
  [185, 187],
  [187, 191],
  [187, 199],
  [187, 201]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [187, 203],
  [187, 209],
  [189, 209],
  [191, 199],
  [199, 201],
  [199, 203],
  [199, 209],
  [205, 209],
  [207, 209],
  [211, 213],
  [211, 219],
  [211, 223],
  [211, 227],
  [211, 231],
  [211, 233],
  [211, 235],
  [211, 237],
  [213, 221],
  [213, 231],
  [213, 233]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [213, 239],
  [219, 221],
  [219, 231],
  [219, 233],
  [219, 239],
  [221, 223],
  [221, 227],
  [221, 233],
  [221, 235],
  [221, 237],
  [223, 231],
  [223, 233],
  [223, 239],
  [227, 231],
  [227, 233],
  [227, 239],
  [231, 235],
  [231, 237],
  [231, 239],
  [233, 235]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [233, 237],
  [233, 239],
  [235, 239],
  [237, 239],
  [277, 281],
  [277, 291],
  [277, 293],
  [277, 299],
  [361, 363],
  [361, 365],
  [361, 373],
  [361, 375],
  [361, 377],
  [361, 381],
  [361, 383],
  [363, 367],
  [363, 377],
  [363, 379],
  [363, 381],
  [363, 383]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [363, 389],
  [365, 367],
  [365, 377],
  [365, 381],
  [365, 383],
  [365, 389],
  [367, 373],
  [367, 375],
  [367, 377],
  [367, 381],
  [367, 383],
  [373, 377],
  [373, 381],
  [373, 383],
  [373, 389],
  [375, 377],
  [375, 381],
  [375, 383],
  [375, 389],
  [377, 379]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [377, 389],
  [379, 381],
  [379, 383],
  [381, 389],
  [383, 389],
  [391, 395],
  [391, 403],
  [391, 405],
  [391, 407],
  [391, 411],
  [391, 413],
  [395, 397],
  [395, 403],
  [395, 405],
  [395, 409],
  [395, 411],
  [395, 413],
  [395, 419],
  [397, 403],
  [397, 405]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [397, 407],
  [397, 411],
  [397, 413],
  [403, 405],
  [403, 407],
  [403, 409],
  [403, 411],
  [403, 413],
  [403, 419],
  [405, 407],
  [405, 411],
  [405, 413],
  [405, 419],
  [407, 409],
  [407, 419],
  [409, 411],
  [409, 413],
  [411, 419],
  [413, 419],
  [425, 427]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [425, 429],
  [425, 445],
  [425, 447],
  [427, 429],
  [427, 433],
  [427, 435],
  [427, 439],
  [427, 445],
  [427, 447],
  [429, 433],
  [429, 435],
  [429, 439],
  [429, 445],
  [429, 447],
  [433, 445],
  [433, 447],
  [435, 445],
  [435, 447],
  [439, 445],
  [439, 447]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [445, 447],
  [122, 124, 132, 134, 136, 140, 142, 146],
  [426, 428, 444, 446],
  [362, 364, 372, 374, 376, 380, 382],
  [394, 402, 404, 406, 410, 412],
  [62, 68, 70, 72, 74, 78, 80, 82, 84, 86, 298],
  [94, 102, 104, 108, 110, 114, 116, 390, 396, 412, 418],
  [100, 110, 112, 118, 424, 426, 432, 434, 438, 444, 446],
  [92, 94, 102, 104, 114, 116],
  [376, 380, 382, 388, 424, 426, 428, 432, 434, 438, 444],
  [136, 140, 142, 146, 148, 424, 426, 428, 432, 434, 438],
  [110, 112, 120, 122, 124, 126, 132, 134, 138, 146, 148],
  [94, 102, 104, 108, 110, 112, 114, 360, 362, 366, 388],
  [94, 104, 108, 110, 112, 114, 116, 390, 396, 402, 418],
  [70, 80, 82, 88, 424, 428, 432, 434, 438, 444, 446],
  [34, 40, 44, 48, 50, 52, 58, 62, 68, 84, 86],
  [34, 36, 44, 48, 92, 100, 110, 112, 114, 116, 118],
  [62, 68, 72, 74, 78, 84, 86, 280, 290, 292, 298],
  [186, 188, 198, 204, 206, 394, 402, 406, 410, 412, 418],
  [92, 94, 102, 104, 110, 112, 114, 360, 366, 378, 388]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [92, 94, 102, 104, 110, 112, 116, 120, 126, 138, 148],
  [110, 112, 114, 116, 390, 394, 396, 402, 404, 408, 418],
  [92, 94, 100, 102, 108, 110, 112, 114, 116, 186, 208, 212, 218, 220, 222, 226, 230, 232, 234, 236],
  [62, 68, 72, 74, 80, 84, 86, 210, 220, 232, 238],
  [94, 114, 360, 362, 366, 372, 374, 378, 380, 382, 388],
  [94, 100, 110, 112, 114, 116, 118, 426, 432, 434, 438],
  [92, 94, 100, 102, 110, 112, 114, 116, 186, 198, 208],
  [36, 38, 54, 56, 394, 404, 406, 408, 410, 412, 418],
  [62, 68, 72, 74, 80, 82, 84, 86, 210, 220, 238],
  [92, 100, 102, 104, 108, 110, 112, 114, 116, 118, 276],
  [124, 136, 140, 142, 148, 426, 428, 432, 434, 438, 446],
  [36, 40, 44, 48, 58, 92, 94, 110, 112, 114, 116],
  [62, 68, 72, 80, 84, 86, 184, 190, 198, 202, 208],
  [62, 68, 72, 84, 86, 184, 190, 198, 200, 202, 208],
  [94, 114, 116, 390, 396, 402, 404, 408, 410, 412, 418],
  [92, 94, 102, 108, 114, 116, 186, 190, 200, 202, 208, 212, 218, 222, 226, 234, 236],
  [62, 68, 72, 74, 84, 86, 210, 220, 230, 232, 238],
  [110, 112, 114, 360, 362, 364, 366, 372, 374, 378, 388],
  [71, 84, 86, 280, 290, 292, 298],
  [79, 70, 88, 428, 432, 434, 438, 444, 446]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [81, 78, 84, 86, 280, 290, 292, 298],
  [84, 86, 280, 290, 292, 298, 88, 428, 432, 434, 438, 444, 446],
  [85, 88, 428, 432, 434, 438, 444, 446],
  [88, 280, 432, 434, 438, 444, 446, 428, 290, 292, 298],
  [280, 290, 292, 298, 432, 434, 438, 444, 446, 428],
  [89, 280, 298],
  [361],
  [363, 92, 110, 112, 102, 94, 114, 104],
  [389],
  [367],
  [114, 372, 364, 362, 374, 380, 382],
  [127],
  [125, 104, 110, 112, 92, 94, 116, 102],
  [139],
  [115, 120, 148],
  [391],
  [395, 404, 114, 402, 116, 410, 412, 94],
  [404, 402, 114, 116, 410, 412, 94],
  [444, 438, 88, 70, 82, 428, 80, 446],
  [429, 118, 112, 110, 100]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [187, 62, 80, 84, 86, 72, 68],
  [219, 68, 62, 84, 86, 72, 74],
  [211, 208, 102, 108, 110, 112, 94, 92, 100, 116, 186, 218, 220, 114, 230, 232],
  [208, 220, 102, 108, 110, 112, 94, 92, 100, 116, 186, 114, 230, 232, 68, 62, 84, 86, 72, 74],
  [405, 204, 186, 206, 188, 198],
  [402, 412, 116, 110, 114, 404, 112, 94],
  [55, 48, 36, 92, 100, 110, 112, 114, 116, 118],
  [39, 36, 92, 94, 110, 112, 114, 116],
  [36, 54, 94, 110, 112, 114, 116, 92, 404, 412],
  [209, 405],
  [221, 208, 108, 94, 92, 102, 116, 186, 218, 114, 190, 200, 202],
  [227, 68, 62, 84, 86, 72, 74],
  [232, 208, 62, 72, 84, 86, 74, 68, 220, 102, 108, 110, 112, 94, 92, 100, 116, 114, 80],
  [233, 82, 80, 72, 74, 84, 86, 62, 68],
  [413, 116, 112, 110, 114],
  [36, 404, 100, 110, 112, 114, 116, 118, 94, 92],
  [404, 62, 68, 84, 86, 100, 110, 112, 114, 116, 118, 94, 92],
  [187, 72, 68, 84, 86, 62],
  [231, 186, 108, 94, 92, 102, 116, 208, 114, 200, 202, 190],
  [445, 114, 112, 94, 110, 118, 100, 116]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [426, 438, 112, 94, 114, 118, 100, 116, 110],
  [75, 438, 444, 428, 446],
  [72, 82, 108, 110, 112, 94, 92, 100, 116, 208, 114, 74, 68, 62, 84, 86, 186, 80, 102],
  [82, 80, 438, 428, 444, 446, 108, 110, 112, 94, 92, 100, 116, 208, 114, 68, 62, 84, 86, 186, 102],
  [80, 438, 108, 94, 92, 102, 116, 208, 186, 62, 84, 86, 68, 110, 112, 100, 114, 428, 444, 446],
  [438, 186, 108, 94, 92, 102, 116, 114, 110, 112, 100, 68, 62, 84, 86, 118],
  [439],
  [102, 92, 186, 94, 116, 114, 110, 112, 100, 68, 62, 84, 86],
  [405, 104, 114, 112, 94, 110, 116, 108],
  [93],
  [69, 432, 428, 434, 424, 444, 446],
  [63, 444, 446, 428],
  [89, 102, 116, 114, 110, 112, 94],
  [87, 444, 446, 428],
  [102, 112, 116, 114, 110, 94],
  [112, 110, 114, 116, 94],
  [113],
  [94, 114, 116],
  [135, 426, 428, 424, 434, 432],
  [141, 110]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [433],
  [137],
  [111],
  [426, 444, 148, 428, 146],
  [444, 280, 290, 292, 298, 428, 148, 146],
  [114, 116, 148, 146],
  [116, 146, 148],
  [117],
  [148, 94],
  [94],
  [149],
  [445],
  [380, 382, 362, 426],
  [381],
  [383],
  [427],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 340 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD []) else (if i < 360 then rowsAtPart17[i-340]?.getD [] else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 2, 3),
  (1, 1, 2, 12),
  (1, 1, 3, 5),
  (1, 1, 3, 7),
  (1, 1, 3, 9),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 3, 14),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 14),
  (1, 1, 5, 13),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 9, 12),
  (1, 1, 9, 13),
  (1, 1, 13, 14),
  (1, 2, 1, 5),
  (1, 2, 1, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 1, 11),
  (1, 2, 1, 14),
  (1, 2, 4, 5),
  (1, 2, 4, 10),
  (1, 2, 4, 11),
  (1, 2, 4, 14),
  (1, 2, 5, 6),
  (1, 2, 5, 7),
  (1, 2, 5, 9),
  (1, 2, 5, 12),
  (1, 2, 5, 13),
  (1, 2, 5, 14),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 6, 14),
  (1, 2, 7, 10),
  (1, 2, 7, 11),
  (1, 2, 7, 14),
  (1, 2, 9, 10),
  (1, 2, 9, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 9, 14),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 2, 10, 14),
  (1, 2, 11, 12),
  (1, 2, 11, 13),
  (1, 2, 11, 14),
  (1, 2, 12, 14),
  (1, 2, 13, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 6),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 10),
  (1, 3, 1, 11),
  (1, 3, 1, 12),
  (1, 3, 1, 13),
  (1, 3, 2, 5),
  (1, 3, 2, 6),
  (1, 3, 2, 7)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 5, 6),
  (1, 3, 5, 7),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 10),
  (1, 3, 6, 11),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 14),
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 7, 14),
  (1, 3, 9, 13),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 11, 12),
  (1, 3, 11, 13),
  (1, 3, 12, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 2),
  (1, 4, 0, 6),
  (1, 4, 0, 7),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 11),
  (1, 4, 0, 13),
  (1, 4, 1, 3),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 11)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 1, 14),
  (1, 4, 2, 3),
  (1, 4, 2, 8),
  (1, 4, 2, 9),
  (1, 4, 2, 10),
  (1, 4, 2, 11),
  (1, 4, 2, 13),
  (1, 4, 2, 14),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 13),
  (1, 4, 6, 8),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 14),
  (1, 4, 7, 8)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 7, 13),
  (1, 4, 7, 14),
  (1, 4, 8, 9),
  (1, 4, 8, 13),
  (1, 4, 8, 14),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 13),
  (1, 4, 10, 13),
  (1, 4, 10, 14),
  (1, 4, 11, 13),
  (1, 4, 11, 14),
  (1, 4, 13, 14),
  (1, 6, 2, 3),
  (1, 6, 3, 5),
  (1, 6, 3, 9),
  (1, 6, 3, 10)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 3, 11),
  (1, 6, 3, 14),
  (1, 6, 4, 14),
  (1, 6, 5, 9),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 14),
  (1, 6, 12, 14),
  (1, 6, 13, 14),
  (1, 7, 0, 1),
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 8),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 1, 5),
  (1, 7, 1, 10),
  (1, 7, 1, 11)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 1, 14),
  (1, 7, 4, 5),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 14),
  (1, 7, 5, 6),
  (1, 7, 5, 8),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 14),
  (1, 7, 8, 10),
  (1, 7, 8, 11),
  (1, 7, 8, 14),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 11, 12)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 11, 13),
  (1, 7, 11, 14),
  (1, 7, 12, 14),
  (1, 7, 13, 14),
  (1, 9, 3, 5),
  (1, 9, 3, 10),
  (1, 9, 3, 11),
  (1, 9, 3, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 2),
  (1, 12, 0, 6),
  (1, 12, 0, 7),
  (1, 12, 0, 8),
  (1, 12, 0, 10),
  (1, 12, 0, 11),
  (1, 12, 1, 3),
  (1, 12, 1, 8),
  (1, 12, 1, 9),
  (1, 12, 1, 10),
  (1, 12, 1, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 12, 1, 14),
  (1, 12, 2, 3),
  (1, 12, 2, 8),
  (1, 12, 2, 10),
  (1, 12, 2, 11),
  (1, 12, 2, 14),
  (1, 12, 3, 6),
  (1, 12, 3, 7),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 11),
  (1, 12, 6, 8),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 6, 14),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 14),
  (1, 12, 8, 9)
]

def keysAtPart11 : Array (Key) := #[
  (1, 12, 8, 14),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 10, 14),
  (1, 12, 11, 14),
  (1, 13, 0, 2),
  (1, 13, 0, 6),
  (1, 13, 0, 7),
  (1, 13, 0, 8),
  (1, 13, 0, 10),
  (1, 13, 0, 11),
  (1, 13, 2, 3),
  (1, 13, 2, 6),
  (1, 13, 2, 7),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 11),
  (1, 13, 2, 14),
  (1, 13, 3, 6),
  (1, 13, 3, 7)
]

def keysAtPart12 : Array (Key) := #[
  (1, 13, 3, 8),
  (1, 13, 3, 10),
  (1, 13, 3, 11),
  (1, 13, 6, 7),
  (1, 13, 6, 8),
  (1, 13, 6, 9),
  (1, 13, 6, 10),
  (1, 13, 6, 11),
  (1, 13, 6, 14),
  (1, 13, 7, 8),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 14),
  (1, 13, 8, 9),
  (1, 13, 8, 14),
  (1, 13, 9, 10),
  (1, 13, 9, 11),
  (1, 13, 10, 14),
  (1, 13, 11, 14),
  (1, 14, 2, 3)
]

def keysAtPart13 : Array (Key) := #[
  (1, 14, 2, 4),
  (1, 14, 2, 12),
  (1, 14, 2, 13),
  (1, 14, 3, 4),
  (1, 14, 3, 6),
  (1, 14, 3, 7),
  (1, 14, 3, 9),
  (1, 14, 3, 12),
  (1, 14, 3, 13),
  (1, 14, 4, 6),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 12),
  (1, 14, 4, 13),
  (1, 14, 6, 12),
  (1, 14, 6, 13),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 9, 12),
  (1, 14, 9, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 14, 12, 13),
  (2, 16921, 0, 0),
  (2, 12315, 0, 0),
  (2, 21017, 0, 0),
  (2, 29209, 0, 0),
  (2, 16389, 0, 0),
  (2, 18475, 0, 0),
  (2, 13007, 0, 0),
  (2, 20009, 0, 0),
  (2, 4831, 0, 0),
  (2, 735, 0, 0),
  (2, 29423, 0, 0),
  (2, 24619, 0, 0),
  (2, 16491, 0, 0),
  (2, 13015, 0, 0),
  (2, 20197, 0, 0),
  (2, 717, 0, 0),
  (2, 19493, 0, 0),
  (2, 12953, 0, 0),
  (2, 25129, 0, 0)
]

def keysAtPart15 : Array (Key) := #[
  (2, 21033, 0, 0),
  (2, 17135, 0, 0),
  (2, 16521, 0, 0),
  (2, 18981, 0, 0),
  (2, 28395, 0, 0),
  (2, 715, 0, 0),
  (2, 17033, 0, 0),
  (2, 12377, 0, 0),
  (2, 16933, 0, 0),
  (2, 13, 0, 0),
  (2, 8923, 0, 0),
  (2, 17129, 0, 0),
  (2, 19109, 0, 0),
  (2, 20133, 0, 0),
  (2, 20203, 0, 0),
  (2, 19625, 0, 0),
  (2, 20005, 0, 0),
  (2, 25327, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(18, 63), (22, 69), (26, 73), (27, 75), (28, 79), (297, 0)],
  [(38, 81), (39, 83), (282, 426), (294, 424), (259, 0)],
  [(19, 63), (23, 69), (32, 73), (35, 75), (297, 0)],
  [(318, 71), (282, 426), (319, 79), (259, 425), (320, 81), (294, 82), (20, 63), (24, 69), (33, 73), (36, 75), (297, 0)],
  [(29, 71), (41, 81), (44, 83), (282, 426), (294, 424), (259, 0)],
  [(282, 426), (322, 85), (259, 425), (321, 86), (30, 71), (42, 81), (45, 83), (294, 0)],
  [(323, 88), (21, 63), (25, 69), (31, 71), (34, 73), (37, 75), (40, 79), (43, 81), (46, 83), (47, 85), (48, 87), (285, 0)],
  [(21, 63), (25, 69), (31, 71), (34, 73), (37, 75), (40, 79), (43, 81), (46, 83), (47, 85), (48, 87), (285, 0)],
  [(188, 363), (189, 365), (190, 373), (191, 375), (192, 377), (193, 381), (194, 383), (283, 0)],
  [(326, 361), (195, 367), (197, 379), (200, 389), (299, 0)],
  [(200, 363), (205, 365), (214, 373), (218, 375), (220, 377), (223, 381), (224, 383), (283, 0)],
  [(195, 363), (201, 365), (206, 373), (207, 375), (208, 377), (209, 381), (210, 383), (283, 0)],
  [(326, 361), (328, 389), (329, 367), (283, 376), (219, 379), (304, 94), (61, 111), (62, 113), (317, 0)],
  [(95, 123), (101, 125), (108, 133), (109, 135), (110, 137), (111, 141), (112, 143), (113, 147), (281, 0)],
  [(331, 127), (88, 121), (103, 139), (107, 149), (300, 0)],
  [(97, 123), (103, 125), (115, 133), (120, 135), (125, 137), (128, 141), (129, 143), (130, 147), (281, 0)],
  [(331, 127), (333, 139), (55, 93), (63, 95), (72, 103), (78, 105), (82, 111), (84, 113), (86, 117), (300, 0)],
  [(225, 395), (226, 403), (227, 405), (228, 407), (229, 411), (230, 413), (284, 0)],
  [(335, 391), (231, 397), (234, 409), (237, 419), (314, 0)],
  [(335, 391), (336, 395), (284, 406), (240, 397), (253, 409), (254, 419), (314, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(282, 426), (259, 425), (264, 433), (265, 435), (294, 0)],
  [(260, 425), (263, 427), (269, 433), (270, 435), (271, 439), (272, 445), (273, 447), (287, 0)],
  [(136, 185), (137, 191), (138, 199), (140, 203), (141, 209), (312, 0)],
  [(150, 211), (161, 221), (162, 231), (163, 233), (164, 239), (316, 0)],
  [(149, 213), (151, 223), (152, 227), (155, 235), (156, 237), (302, 0)],
  [(341, 219), (342, 211), (316, 238), (160, 213), (172, 223), (175, 227), (182, 235), (183, 237), (302, 0)],
  [(233, 395), (243, 403), (249, 407), (250, 411), (251, 413), (252, 419), (298, 0)],
  [(335, 391), (337, 410), (235, 395), (241, 397), (255, 409), (257, 419), (301, 0)],
  [(1, 35), (13, 45), (296, 0)],
  [(8, 41), (9, 45), (10, 49), (11, 59), (311, 0)],
  [(347, 39), (345, 402), (232, 395), (244, 407), (245, 409), (246, 411), (248, 419), (307, 56), (12, 41), (14, 45), (16, 49), (17, 59), (311, 0)],
  [(141, 187), (142, 189), (146, 199), (147, 205), (148, 207), (344, 0)],
  [(157, 213), (165, 223), (166, 227), (168, 235), (169, 237), (315, 0)],
  [(152, 211), (166, 221), (173, 231), (174, 233), (175, 239), (316, 0)],
  [(340, 187), (343, 230), (153, 211), (178, 239), (303, 0)],
  [(154, 211), (167, 221), (181, 239), (308, 0)],
  [(335, 391), (236, 395), (242, 397), (247, 403), (251, 405), (256, 409), (258, 419), (301, 0)],
  [(354, 413), (348, 54), (15, 49), (346, 0)],
  [(355, 36), (0, 35), (2, 41), (3, 45), (4, 49), (5, 51), (6, 53), (7, 59), (295, 0)],
  [(136, 185), (137, 191), (138, 199), (139, 201), (140, 203), (141, 209), (313, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(158, 213), (162, 219), (170, 223), (173, 227), (176, 235), (177, 237), (315, 0)],
  [(267, 427), (274, 433), (276, 435), (278, 439), (305, 0)],
  [(339, 429), (359, 445), (282, 446), (275, 433), (277, 435), (305, 0)],
  [(27, 71), (35, 81), (36, 83), (37, 89), (338, 0)],
  [(341, 219), (353, 233), (306, 198), (352, 220), (143, 191), (144, 201), (145, 203), (350, 0)],
  [(282, 426), (361, 75), (259, 425), (264, 433), (265, 435), (362, 72), (26, 71), (34, 89), (294, 0)],
  [(306, 198), (361, 75), (363, 82), (143, 191), (144, 201), (145, 203), (33, 73), (358, 231), (341, 219), (351, 227), (350, 221), (343, 232), (159, 213), (171, 223), (179, 235), (180, 237), (315, 0)],
  [(339, 429), (356, 404), (359, 445), (360, 426), (349, 209), (268, 447), (306, 198), (361, 75), (364, 80), (143, 191), (144, 201), (145, 203), (32, 73), (358, 231), (341, 219), (351, 227), (350, 221), (343, 232), (159, 213), (171, 223), (179, 235), (180, 237), (315, 0)],
  [(266, 427), (271, 429), (278, 445), (279, 447), (282, 0)],
  [(366, 439), (288, 104), (75, 109), (80, 119), (365, 0)],
  [(335, 391), (239, 397), (243, 403), (252, 419), (293, 0)],
  [(335, 391), (49, 95), (50, 103), (51, 105), (52, 109), (53, 111), (54, 113), (55, 115), (56, 117), (354, 413), (368, 405), (345, 402), (238, 397), (248, 419), (286, 0)],
  [(366, 439), (22, 71), (23, 81), (24, 83), (25, 89), (294, 0)],
  [(366, 439), (18, 71), (19, 81), (20, 83), (21, 89), (338, 0)],
  [(369, 93), (21, 63), (25, 69), (34, 73), (43, 81), (47, 85), (48, 87), (288, 104), (340, 187), (67, 101), (367, 0)],
  [(366, 439), (30, 71), (42, 81), (45, 83), (48, 89), (338, 0)],
  [(366, 439), (369, 93), (372, 89), (288, 104), (67, 101), (75, 109), (80, 119), (339, 429), (359, 445), (360, 426), (259, 425), (264, 433), (265, 435), (268, 447), (322, 85), (370, 69), (371, 63), (373, 87), (365, 186), (357, 72), (26, 71), (32, 81), (33, 83), (294, 0)],
  [(366, 439), (369, 93), (374, 102), (66, 101), (68, 105), (69, 109), (74, 119), (368, 405), (339, 429), (359, 445), (360, 426), (355, 36), (259, 425), (264, 433), (265, 435), (268, 447), (0, 35), (2, 41), (3, 45), (4, 49), (5, 51), (6, 53), (7, 59), (370, 69), (371, 63), (373, 87), (295, 84), (47, 89), (322, 0)],
  [(369, 93), (62, 95), (71, 103), (77, 105), (84, 115), (85, 117), (288, 0)],
  [(369, 93), (376, 113), (375, 110), (70, 103), (76, 105), (288, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(366, 439), (119, 137), (121, 141), (122, 143), (123, 147), (124, 149), (290, 0)],
  [(331, 127), (333, 139), (376, 113), (92, 121), (98, 123), (104, 125), (116, 133), (121, 135), (131, 147), (132, 149), (291, 0)],
  [(264, 427), (269, 429), (274, 445), (275, 447), (282, 0)],
  [(331, 127), (333, 139), (376, 113), (91, 121), (96, 123), (102, 125), (114, 133), (119, 135), (126, 147), (127, 149), (291, 110), (334, 115), (61, 95), (83, 117), (377, 0)],
  [(369, 93), (61, 95), (70, 103), (76, 105), (82, 115), (83, 117), (288, 0)],
  [(331, 127), (333, 139), (366, 439), (376, 113), (380, 433), (381, 137), (382, 111), (282, 446), (379, 141), (262, 425), (277, 435), (290, 142), (378, 135), (93, 121), (99, 123), (105, 125), (117, 133), (291, 0)],
  [(366, 439), (380, 433), (325, 89), (383, 426), (265, 435), (268, 447), (323, 0)],
  [(331, 127), (333, 139), (366, 439), (369, 93), (376, 113), (380, 433), (381, 137), (382, 111), (377, 94), (379, 141), (57, 101), (58, 103), (59, 105), (60, 109), (65, 119), (309, 276), (339, 429), (184, 281), (185, 291), (186, 293), (187, 299), (384, 444), (261, 425), (267, 427), (276, 435), (290, 142), (378, 135), (93, 121), (99, 123), (105, 125), (117, 133), (291, 0)],
  [(369, 93), (376, 113), (381, 137), (382, 111), (385, 114), (379, 141), (63, 95), (72, 103), (78, 105), (334, 120), (332, 125), (87, 123), (89, 133), (90, 135), (93, 143), (281, 0)],
  [(326, 361), (328, 389), (329, 367), (369, 93), (376, 113), (382, 111), (64, 95), (73, 103), (79, 105), (81, 109), (86, 115), (292, 362), (327, 0)],
  [(376, 113), (382, 111), (387, 117), (375, 114), (386, 146), (334, 120), (94, 0)],
  [(381, 137), (382, 111), (388, 148), (379, 141), (100, 123), (107, 125), (118, 133), (124, 135), (134, 143), (135, 147), (281, 0)],
  [(381, 137), (100, 123), (107, 125), (118, 133), (124, 135), (132, 141), (134, 143), (135, 147), (281, 0)],
  [(366, 439), (380, 433), (381, 137), (382, 111), (387, 117), (390, 149), (267, 427), (272, 429), (276, 435), (280, 447), (379, 141), (386, 146), (106, 125), (133, 143), (310, 0)],
  [(328, 389), (366, 439), (376, 113), (380, 433), (382, 111), (389, 94), (391, 445), (57, 101), (63, 115), (65, 119), (339, 429), (282, 446), (262, 425), (277, 435), (289, 376), (202, 365), (211, 373), (215, 375), (330, 0)],
  [(326, 361), (328, 389), (329, 367), (376, 113), (382, 111), (389, 94), (198, 363), (203, 365), (212, 373), (216, 375), (221, 379), (63, 115), (317, 0)],
  [(326, 361), (328, 389), (329, 367), (376, 113), (382, 111), (389, 94), (199, 363), (204, 365), (213, 373), (217, 375), (222, 379), (63, 115), (317, 0)],
  [(366, 439), (369, 93), (376, 113), (380, 433), (382, 111), (387, 117), (389, 94), (391, 445), (263, 429), (265, 435), (268, 447), (57, 101), (58, 103), (59, 105), (60, 109), (63, 115), (65, 119), (309, 276), (184, 281), (185, 291), (186, 293), (187, 299), (324, 0)],
  [(328, 389), (366, 439), (376, 113), (380, 433), (382, 111), (389, 94), (391, 445), (393, 381), (394, 383), (395, 427), (57, 101), (65, 119), (392, 362), (339, 429), (196, 377), (282, 446), (262, 425), (277, 435), (289, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 358 then (if i < 338 then hintsAtPart0[i-318]?.getD [] else hintsAtPart1[i-338]?.getD []) else (if i < 378 then hintsAtPart2[i-358]?.getD [] else hintsAtPart3[i-378]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (318+i)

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
theorem allSeedsChunk304 : (List.range' 304 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 318) : testSeed i = true := by
  have partition : List.range 318 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 14) := by decide +kernel
  have all : (List.range 318).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304]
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
theorem allRupChunk72 : (List.range' 72 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 79) : testRup i = true := by
  have partition : List.range 79 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 7) := by decide +kernel
  have all : (List.range 79).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 318 396 allSeeds
  · intro j lo hi
    have check := allRup (j-318) (by omega)
    have e : 318+(j-318) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29907_aux

theorem PEqualNP.Outside.L_lib_29907 :
    let N : List (List ℕ) := [[2, 3], [0, 6], [3, 8], [4, 8], [5, 12], [1, 14], [0, 7], [2, 9], [4, 10], [0, 2], [4, 11], [4, 5], [5, 13], [1, 5], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29907_aux.verified M hM
