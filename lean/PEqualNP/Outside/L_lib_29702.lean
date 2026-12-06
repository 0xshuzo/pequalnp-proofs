import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29702_aux
def base : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [0, 14], [0, 1]]
def n : ℕ := 15
def s : ℕ := 0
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
  [31, 39],
  [31, 41],
  [31, 45],
  [31, 49],
  [31, 53],
  [31, 57],
  [39, 45],
  [39, 49],
  [39, 53],
  [39, 57],
  [41, 45],
  [41, 49],
  [41, 53],
  [41, 57],
  [43, 45],
  [43, 49],
  [43, 53],
  [43, 57],
  [45, 47],
  [45, 51]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [45, 55],
  [45, 59],
  [47, 49],
  [47, 53],
  [47, 57],
  [49, 51],
  [49, 55],
  [49, 59],
  [51, 53],
  [51, 57],
  [53, 55],
  [53, 59],
  [55, 57],
  [57, 59],
  [93, 95],
  [93, 105],
  [93, 109],
  [93, 113],
  [93, 117],
  [95, 103]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [95, 107],
  [95, 111],
  [95, 115],
  [95, 119],
  [103, 105],
  [103, 109],
  [103, 113],
  [103, 117],
  [105, 107],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 117],
  [105, 119],
  [107, 109],
  [107, 113],
  [107, 117],
  [109, 111],
  [109, 115],
  [109, 117]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [109, 119],
  [111, 113],
  [111, 117],
  [113, 115],
  [113, 119],
  [115, 117],
  [117, 119],
  [123, 127],
  [123, 135],
  [123, 137],
  [123, 139],
  [123, 141],
  [123, 143],
  [123, 145],
  [123, 147],
  [123, 149],
  [127, 135],
  [127, 137],
  [127, 139],
  [127, 141]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [127, 143],
  [127, 145],
  [127, 147],
  [127, 149],
  [181, 183],
  [181, 187],
  [181, 191],
  [181, 199],
  [181, 201],
  [181, 205],
  [181, 209],
  [183, 185],
  [183, 189],
  [183, 191],
  [183, 199],
  [183, 201],
  [183, 203],
  [183, 205],
  [183, 207],
  [183, 209]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [185, 187],
  [185, 191],
  [187, 189],
  [187, 191],
  [187, 199],
  [187, 201],
  [187, 203],
  [187, 205],
  [187, 207],
  [187, 209],
  [189, 191],
  [191, 199],
  [191, 201],
  [191, 203],
  [191, 205],
  [191, 207],
  [191, 209],
  [199, 201],
  [199, 205],
  [199, 209]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [201, 203],
  [201, 207],
  [203, 205],
  [203, 209],
  [205, 207],
  [207, 209],
  [241, 243],
  [241, 247],
  [241, 251],
  [241, 255],
  [243, 245],
  [243, 249],
  [243, 253],
  [243, 263],
  [243, 265],
  [243, 267],
  [243, 269],
  [245, 247],
  [245, 251],
  [245, 255]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [247, 249],
  [247, 253],
  [247, 255],
  [247, 263],
  [247, 265],
  [247, 267],
  [247, 269],
  [249, 251],
  [249, 255],
  [251, 253],
  [251, 255],
  [251, 263],
  [251, 265],
  [251, 267],
  [251, 269],
  [253, 255],
  [255, 263],
  [255, 265],
  [255, 267],
  [255, 269]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [301, 303],
  [301, 307],
  [301, 311],
  [301, 315],
  [301, 319],
  [303, 305],
  [303, 309],
  [303, 313],
  [303, 317],
  [303, 327],
  [303, 329],
  [305, 307],
  [305, 311],
  [305, 315],
  [305, 319],
  [307, 309],
  [307, 313],
  [307, 317],
  [307, 327],
  [307, 329]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [309, 311],
  [309, 315],
  [309, 319],
  [311, 313],
  [311, 317],
  [311, 327],
  [311, 329],
  [313, 315],
  [313, 319],
  [315, 317],
  [315, 327],
  [315, 329],
  [317, 319],
  [319, 327],
  [319, 329],
  [361, 363],
  [361, 367],
  [361, 371],
  [361, 375],
  [361, 379]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [361, 383],
  [363, 365],
  [363, 369],
  [363, 373],
  [363, 377],
  [363, 381],
  [365, 367],
  [365, 371],
  [365, 375],
  [365, 379],
  [365, 383],
  [367, 369],
  [367, 373],
  [367, 377],
  [367, 381],
  [369, 371],
  [369, 375],
  [369, 379],
  [369, 383],
  [371, 373]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [371, 377],
  [371, 381],
  [373, 375],
  [373, 379],
  [373, 383],
  [375, 377],
  [375, 381],
  [377, 379],
  [377, 383],
  [379, 381],
  [381, 383],
  [393, 395],
  [393, 399],
  [393, 403],
  [393, 407],
  [393, 411],
  [393, 415],
  [395, 397],
  [395, 403],
  [395, 407]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [395, 411],
  [395, 415],
  [397, 399],
  [397, 403],
  [397, 407],
  [397, 411],
  [397, 415],
  [399, 403],
  [399, 407],
  [399, 411],
  [399, 415],
  [403, 407],
  [403, 411],
  [403, 415],
  [425, 435],
  [425, 439],
  [425, 443],
  [425, 447],
  [427, 435],
  [427, 439]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [427, 443],
  [427, 447],
  [429, 435],
  [429, 439],
  [429, 443],
  [429, 447],
  [182, 186, 190, 198, 200, 202, 204, 206, 208],
  [242, 246, 250, 254, 262, 264, 266, 268],
  [362, 366, 370, 374, 378, 382],
  [394, 398, 402, 406, 410, 414],
  [40, 44, 48, 52, 56, 392, 398, 402, 406, 410, 414],
  [38, 40, 44, 48, 52, 56, 392, 402, 406, 410, 414],
  [94, 104, 108, 112, 116, 392, 396, 402, 406, 410, 414],
  [182, 186, 190, 200, 204, 208],
  [30, 92, 102, 104, 106, 108, 110, 112, 114, 116, 118],
  [126, 134, 136, 138, 140, 142, 144, 146, 392, 394, 398],
  [122, 126, 180, 184, 188, 198, 200, 202, 204, 206, 208],
  [182, 186, 190, 240, 244, 248, 252, 262, 264, 266, 268],
  [302, 306, 310, 314, 318, 360, 364, 368, 372, 376, 380],
  [242, 246, 250, 254, 300, 304, 308, 312, 316, 326, 328]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [126, 180, 182, 184, 188, 198, 200, 202, 204, 206, 208],
  [30, 38, 122, 134, 136, 138, 140, 142, 144, 146, 148],
  [30, 52, 56, 92, 102, 104, 106, 108, 110, 114, 118],
  [30, 48, 52, 56, 92, 102, 104, 106, 110, 114, 118],
  [30, 44, 48, 52, 56, 92, 102, 106, 110, 114, 118],
  [38, 40, 42, 46, 50, 54, 58, 434, 438, 442, 446],
  [134, 136, 138, 140, 142, 144, 146, 148, 424, 426, 428],
  [190, 198, 202, 206, 392, 394, 396, 398, 402, 410, 414],
  [180, 182, 184, 186, 188, 198, 200, 202, 204, 206, 208],
  [190, 198, 200, 202, 206, 392, 394, 396, 398, 402, 414],
  [134, 138, 142, 146, 392, 394, 396, 398, 406, 410, 414],
  [190, 198, 200, 202, 204, 206, 392, 394, 396, 398, 402],
  [31, 392, 402, 406, 410, 414],
  [57, 38, 40, 434, 438, 442, 446],
  [59, 56, 40, 398, 402, 406, 410, 414],
  [49, 38, 40, 58, 434, 438, 442, 446],
  [43, 56, 40, 48, 398, 402, 406, 410, 414],
  [45, 38, 40, 58, 42, 434, 438, 442, 446],
  [38, 40, 434, 438, 442, 446, 398, 402, 406, 410, 414],
  [40, 398, 402, 406, 410, 414, 434, 438, 442, 446]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [104, 106, 108, 110, 112, 114, 116, 118, 392, 396, 402, 406, 410, 414],
  [106, 108, 48, 44, 52, 110, 114, 118, 56, 112, 116, 392, 396, 402, 406, 410, 414],
  [108, 110, 116, 392, 396, 402, 406, 410, 414, 48, 44, 52, 112, 114, 118, 56],
  [110, 112, 48, 52, 114, 118, 116, 392, 396, 402, 406, 410, 414, 44, 56],
  [112, 114, 392, 396, 402, 406, 410, 414, 48, 52, 116, 118, 44, 56],
  [114, 116, 52, 118, 392, 396, 402, 406, 410, 414, 48, 56, 44],
  [116, 118, 396, 402, 406, 410, 414, 52, 392, 48, 56, 44],
  [118, 56, 396, 402, 406, 410, 414, 52, 392, 48, 44],
  [398, 402, 406, 410, 414, 434, 438, 442, 446],
  [119, 392, 396, 402, 406, 410, 414],
  [53, 434, 438, 442, 446],
  [57, 434, 438, 442, 446],
  [49, 434, 438, 442, 446],
  [45, 38, 40, 434, 438, 442, 446],
  [406, 410, 38, 402, 40, 414, 434, 438, 442, 446],
  [183, 394, 392, 396, 398, 402, 410, 414],
  [190, 206, 202, 392, 394, 396, 398, 402, 410, 414],
  [206, 202, 392, 394, 396, 398, 402, 410, 414],
  [207],
  [406, 396, 402, 410, 414, 392, 122, 134, 136, 138, 140, 142, 144, 146, 148]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [396, 202, 190, 392, 198, 402, 410, 414, 122, 134, 136, 138, 140, 142, 144, 146, 148],
  [397],
  [394, 398, 402, 410, 414],
  [203],
  [39, 392, 406, 402, 410, 414],
  [243, 248, 190, 186, 182, 252, 262, 264, 266, 268],
  [248, 250, 190, 186, 252, 262, 264, 266, 268, 182, 254],
  [250, 252, 262, 264, 266, 268, 190, 186, 254, 182],
  [252, 254, 190, 186, 262, 264, 266, 268, 182],
  [369],
  [381],
  [319, 242, 246, 254, 250],
  [307, 242, 246, 254, 250],
  [317, 372, 376, 360, 364],
  [315, 246, 242, 254, 250],
  [246, 250, 254, 242, 302, 376, 318, 306, 364, 360, 372],
  [402, 410, 414, 190, 134, 148, 198, 146, 122, 136, 138, 140, 142, 144],
  [410, 414, 134, 138, 142, 146, 190, 148, 198, 122, 136, 140, 144],
  [414, 198, 190, 200, 134, 138, 142, 146, 148, 122, 136, 140, 144],
  [190, 182, 254, 262, 252, 264, 266, 268]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [182, 262, 254, 252, 264, 266, 268],
  [415, 198, 190, 200, 204],
  [447, 138, 140, 142, 144, 146, 148, 136, 134],
  [435, 138, 140, 142, 144, 146, 148, 136, 134],
  [135, 180, 184, 188, 198, 200, 204, 208],
  [122, 190, 200, 198, 180, 184, 188, 204, 208],
  [410, 398, 414, 442, 402, 438, 446, 434],
  [398, 402, 138, 140, 142, 144, 146, 126, 134, 414, 442, 136, 438, 446, 434],
  [402, 438, 442, 414, 446, 434, 138, 140, 142, 144, 146, 126, 134, 136],
  [403, 136, 138, 140, 142, 144, 146, 126, 134],
  [429, 414, 136, 134, 138, 140, 142, 144, 146, 126],
  [439, 142, 144, 138, 140, 146, 148, 136, 134],
  [183],
  [181],
  [187, 126],
  [329, 372, 360, 376, 364],
  [373],
  [365],
  [377],
  [361]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [414, 142, 144, 138, 140, 146, 148, 136, 134, 126],
  [123],
  [327],
  [269, 307],
  [247],
  [263, 307],
  [251],
  [307, 254],
  [242, 254],
  [254],
  [126],
  [191],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 7),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 13),
  (1, 1, 4, 7),
  (1, 1, 4, 9),
  (1, 1, 4, 11),
  (1, 1, 4, 13),
  (1, 1, 5, 7),
  (1, 1, 5, 9),
  (1, 1, 5, 11),
  (1, 1, 5, 13),
  (1, 1, 6, 7),
  (1, 1, 6, 9),
  (1, 1, 6, 11),
  (1, 1, 6, 13),
  (1, 1, 7, 8),
  (1, 1, 7, 10)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 7, 12),
  (1, 1, 7, 14),
  (1, 1, 8, 9),
  (1, 1, 8, 11),
  (1, 1, 8, 13),
  (1, 1, 9, 10),
  (1, 1, 9, 12),
  (1, 1, 9, 14),
  (1, 1, 10, 11),
  (1, 1, 10, 13),
  (1, 1, 11, 12),
  (1, 1, 11, 14),
  (1, 1, 12, 13),
  (1, 1, 13, 14),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 9),
  (1, 3, 1, 11),
  (1, 3, 1, 13),
  (1, 3, 2, 6)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 2, 8),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 2, 14),
  (1, 3, 6, 7),
  (1, 3, 6, 9),
  (1, 3, 6, 11),
  (1, 3, 6, 13),
  (1, 3, 7, 8),
  (1, 3, 7, 10),
  (1, 3, 7, 11),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 8, 9),
  (1, 3, 8, 11),
  (1, 3, 8, 13),
  (1, 3, 9, 10),
  (1, 3, 9, 12),
  (1, 3, 9, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 9, 14),
  (1, 3, 10, 11),
  (1, 3, 10, 13),
  (1, 3, 11, 12),
  (1, 3, 11, 14),
  (1, 3, 12, 13),
  (1, 3, 13, 14),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 1, 14),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10)
]

def keysAtPart4 : Array (Key) := #[
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 3, 14),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 9),
  (1, 6, 0, 10),
  (1, 6, 0, 12),
  (1, 6, 0, 14),
  (1, 6, 1, 2),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 9),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 14)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 3, 4),
  (1, 6, 3, 5),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 4, 5),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 9, 10),
  (1, 6, 9, 12),
  (1, 6, 9, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 6, 10, 11),
  (1, 6, 10, 13),
  (1, 6, 11, 12),
  (1, 6, 11, 14),
  (1, 6, 12, 13),
  (1, 6, 13, 14),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 6),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 1, 14),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7)
]

def keysAtPart7 : Array (Key) := #[
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 7),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 14),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 5, 6),
  (1, 8, 5, 7),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 6, 7),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14)
]

def keysAtPart8 : Array (Key) := #[
  (1, 10, 0, 1),
  (1, 10, 0, 3),
  (1, 10, 0, 5),
  (1, 10, 0, 7),
  (1, 10, 0, 9),
  (1, 10, 1, 2),
  (1, 10, 1, 4),
  (1, 10, 1, 6),
  (1, 10, 1, 8),
  (1, 10, 1, 13),
  (1, 10, 1, 14),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 3, 4),
  (1, 10, 3, 6),
  (1, 10, 3, 8),
  (1, 10, 3, 13),
  (1, 10, 3, 14)
]

def keysAtPart9 : Array (Key) := #[
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 5, 6),
  (1, 10, 5, 8),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 6, 7),
  (1, 10, 6, 9),
  (1, 10, 7, 8),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 8, 9),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 12, 0, 1),
  (1, 12, 0, 3),
  (1, 12, 0, 5),
  (1, 12, 0, 7),
  (1, 12, 0, 9)
]

def keysAtPart10 : Array (Key) := #[
  (1, 12, 0, 11),
  (1, 12, 1, 2),
  (1, 12, 1, 4),
  (1, 12, 1, 6),
  (1, 12, 1, 8),
  (1, 12, 1, 10),
  (1, 12, 2, 3),
  (1, 12, 2, 5),
  (1, 12, 2, 7),
  (1, 12, 2, 9),
  (1, 12, 2, 11),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 9),
  (1, 12, 4, 11),
  (1, 12, 5, 6)
]

def keysAtPart11 : Array (Key) := #[
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 11),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 9, 10),
  (1, 12, 10, 11),
  (1, 13, 1, 2),
  (1, 13, 1, 4),
  (1, 13, 1, 6),
  (1, 13, 1, 8),
  (1, 13, 1, 10),
  (1, 13, 1, 12),
  (1, 13, 2, 3),
  (1, 13, 2, 6),
  (1, 13, 2, 8)
]

def keysAtPart12 : Array (Key) := #[
  (1, 13, 2, 10),
  (1, 13, 2, 12),
  (1, 13, 3, 4),
  (1, 13, 3, 6),
  (1, 13, 3, 8),
  (1, 13, 3, 10),
  (1, 13, 3, 12),
  (1, 13, 4, 6),
  (1, 13, 4, 8),
  (1, 13, 4, 10),
  (1, 13, 4, 12),
  (1, 13, 6, 8),
  (1, 13, 6, 10),
  (1, 13, 6, 12),
  (1, 14, 2, 7),
  (1, 14, 2, 9),
  (1, 14, 2, 11),
  (1, 14, 2, 13),
  (1, 14, 3, 7),
  (1, 14, 3, 9)
]

def keysAtPart13 : Array (Key) := #[
  (1, 14, 3, 11),
  (1, 14, 3, 13),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 4, 13),
  (2, 85, 0, 0),
  (2, 341, 0, 0),
  (2, 5461, 0, 0),
  (2, 21845, 0, 0),
  (2, 21843, 0, 0),
  (2, 21827, 0, 0),
  (2, 21835, 0, 0),
  (2, 10837, 0, 0),
  (2, 13, 0, 0),
  (2, 16407, 0, 0),
  (2, 32661, 0, 0),
  (2, 32341, 0, 0),
  (2, 25941, 0, 0),
  (2, 31061, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 32663, 0, 0),
  (2, 29, 0, 0),
  (2, 10253, 0, 0),
  (2, 10765, 0, 0),
  (2, 10893, 0, 0),
  (2, 10883, 0, 0),
  (2, 31, 0, 0),
  (2, 21599, 0, 0),
  (2, 32671, 0, 0),
  (2, 20575, 0, 0),
  (2, 21791, 0, 0),
  (2, 16479, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(0, 39), (1, 41), (2, 45), (3, 49), (4, 53), (5, 57), (271, 0)],
  [(17, 43), (24, 47), (29, 51), (32, 55), (33, 59), (285, 0)],
  [(21, 45), (27, 49), (31, 53), (269, 394), (270, 392), (231, 0)],
  [(15, 43), (22, 47), (25, 51), (26, 55), (285, 0)],
  [(14, 45), (16, 53), (269, 394), (270, 392), (231, 0)],
  [(18, 47), (19, 51), (20, 55), (285, 0)],
  [(293, 57), (269, 394), (294, 59), (231, 393), (295, 49), (296, 43), (297, 45), (270, 52), (23, 47), (28, 51), (30, 55), (285, 0)],
  [(269, 394), (298, 38), (231, 393), (6, 45), (7, 49), (8, 53), (9, 57), (270, 0)],
  [(272, 94), (292, 31), (34, 93), (39, 103), (274, 0)],
  [(292, 31), (300, 104), (35, 93), (44, 103), (284, 0)],
  [(301, 106), (40, 95), (48, 105), (272, 0)],
  [(292, 31), (302, 108), (36, 93), (45, 103), (54, 107), (284, 0)],
  [(303, 110), (41, 95), (49, 105), (57, 109), (272, 0)],
  [(292, 31), (304, 112), (37, 93), (46, 103), (50, 105), (55, 107), (61, 111), (283, 0)],
  [(305, 114), (42, 95), (51, 105), (58, 109), (63, 113), (272, 0)],
  [(292, 31), (306, 116), (38, 93), (47, 103), (52, 105), (56, 107), (59, 109), (62, 111), (65, 115), (282, 0)],
  [(269, 394), (299, 40), (231, 393), (237, 397), (10, 45), (11, 49), (12, 53), (13, 57), (307, 118), (43, 95), (53, 105), (60, 109), (64, 113), (66, 117), (272, 0)],
  [(43, 95), (53, 105), (60, 109), (64, 113), (66, 117), (272, 0)],
  [(8, 39), (12, 41), (16, 43), (23, 47), (28, 51), (30, 55), (31, 59), (285, 0)],
  [(9, 39), (13, 41), (293, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(7, 39), (11, 41), (27, 59), (295, 0)],
  [(14, 43), (21, 59), (297, 0)],
  [(293, 57), (298, 398), (310, 53), (312, 49), (313, 45), (232, 393), (271, 0)],
  [(93, 191), (94, 199), (96, 203), (98, 207), (287, 0)],
  [(287, 198), (315, 183), (104, 187), (117, 201), (118, 205), (119, 209), (273, 0)],
  [(315, 183), (316, 190), (86, 181), (101, 185), (103, 187), (110, 189), (111, 199), (112, 201), (114, 205), (116, 209), (288, 0)],
  [(98, 183), (108, 187), (115, 191), (121, 201), (124, 205), (125, 209), (273, 0)],
  [(292, 31), (309, 119), (281, 38), (6, 45), (7, 49), (8, 53), (9, 57), (307, 0)],
  [(318, 207), (319, 406), (239, 395), (248, 399), (287, 0)],
  [(237, 395), (242, 399), (243, 403), (244, 407), (245, 411), (246, 415), (269, 0)],
  [(318, 207), (321, 397), (269, 406), (234, 393), (315, 183), (317, 202), (106, 187), (113, 191), (120, 201), (122, 205), (123, 209), (273, 0)],
  [(96, 183), (106, 187), (113, 191), (120, 201), (122, 205), (123, 209), (273, 0)],
  [(321, 397), (6, 45), (7, 49), (8, 53), (9, 57), (309, 119), (307, 0)],
  [(126, 241), (130, 245), (277, 0)],
  [(325, 243), (267, 246), (127, 241), (137, 245), (277, 0)],
  [(326, 248), (131, 243), (140, 247), (267, 0)],
  [(327, 250), (128, 241), (138, 245), (147, 249), (277, 0)],
  [(202, 363), (211, 367), (215, 371), (216, 375), (217, 379), (218, 383), (268, 0)],
  [(205, 363), (214, 367), (221, 371), (226, 375), (229, 379), (230, 383), (268, 0)],
  [(164, 301), (174, 305), (182, 309), (188, 313), (192, 317), (193, 327), (194, 329), (279, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(161, 301), (171, 305), (175, 309), (176, 313), (177, 317), (178, 327), (179, 329), (279, 0)],
  [(329, 369), (330, 381), (168, 303), (177, 307), (184, 311), (189, 315), (192, 319), (278, 0)],
  [(163, 301), (173, 305), (181, 309), (187, 313), (189, 317), (190, 327), (191, 329), (279, 0)],
  [(329, 369), (330, 381), (334, 315), (333, 317), (278, 310), (162, 301), (172, 305), (180, 309), (183, 313), (185, 327), (186, 329), (279, 0)],
  [(321, 397), (323, 203), (320, 392), (231, 395), (232, 399), (322, 0)],
  [(321, 397), (336, 402), (233, 393), (238, 395), (247, 399), (251, 407), (290, 0)],
  [(318, 207), (321, 397), (323, 203), (337, 410), (235, 393), (240, 395), (249, 399), (252, 403), (289, 0)],
  [(318, 207), (321, 397), (323, 203), (328, 186), (85, 181), (100, 185), (102, 189), (104, 199), (105, 201), (107, 205), (109, 209), (280, 126), (67, 123), (76, 135), (77, 137), (78, 139), (79, 141), (80, 143), (81, 145), (82, 147), (83, 149), (338, 414), (236, 393), (241, 395), (250, 399), (253, 403), (291, 0)],
  [(318, 207), (323, 203), (339, 190), (86, 181), (101, 185), (103, 187), (110, 189), (111, 199), (112, 201), (114, 205), (116, 209), (288, 0)],
  [(318, 207), (321, 397), (323, 203), (236, 393), (241, 395), (250, 399), (253, 403), (291, 0)],
  [(257, 425), (261, 427), (265, 429), (286, 0)],
  [(254, 425), (258, 427), (262, 429), (286, 0)],
  [(318, 207), (323, 203), (68, 123), (76, 127), (276, 0)],
  [(318, 207), (323, 203), (341, 415), (344, 135), (276, 126), (77, 137), (78, 139), (79, 141), (80, 143), (81, 145), (82, 147), (83, 149), (338, 0)],
  [(322, 394), (308, 406), (239, 0)],
  [(346, 410), (235, 393), (240, 395), (275, 0)],
  [(321, 397), (310, 53), (311, 57), (312, 49), (347, 398), (232, 393), (248, 407), (249, 411), (309, 119), (324, 39), (307, 44), (314, 40), (10, 0)],
  [(233, 393), (238, 395), (247, 399), (275, 0)],
  [(262, 435), (263, 439), (264, 443), (265, 447), (349, 403), (348, 0)],
  [(255, 425), (259, 427), (263, 429), (286, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(84, 181), (91, 185), (92, 189), (93, 191), (94, 199), (95, 201), (97, 205), (99, 209), (341, 415), (344, 135), (345, 122), (67, 127), (69, 137), (70, 139), (71, 141), (72, 143), (73, 145), (74, 147), (75, 149), (349, 403), (350, 429), (342, 447), (343, 435), (351, 439), (348, 442), (256, 425), (260, 427), (286, 0)],
  [(318, 207), (323, 203), (352, 183), (85, 187), (86, 191), (87, 199), (88, 201), (89, 205), (90, 209), (266, 0)],
  [(318, 207), (323, 203), (352, 183), (353, 181), (100, 185), (102, 189), (104, 199), (105, 201), (107, 205), (109, 209), (280, 0)],
  [(329, 369), (330, 381), (170, 303), (179, 307), (186, 311), (191, 315), (194, 319), (278, 0)],
  [(203, 363), (212, 367), (219, 371), (222, 375), (223, 379), (224, 383), (268, 0)],
  [(201, 363), (206, 367), (207, 371), (208, 375), (209, 379), (210, 383), (268, 0)],
  [(204, 363), (213, 367), (220, 371), (225, 375), (227, 379), (228, 383), (268, 0)],
  [(195, 363), (196, 367), (197, 371), (198, 375), (199, 379), (200, 383), (268, 0)],
  [(342, 447), (343, 435), (351, 439), (349, 403), (350, 429), (348, 442), (256, 425), (260, 427), (286, 0)],
  [(67, 127), (68, 135), (69, 137), (70, 139), (71, 141), (72, 143), (73, 145), (74, 147), (75, 149), (360, 414), (236, 393), (241, 395), (250, 399), (275, 0)],
  [(329, 369), (330, 381), (356, 373), (357, 365), (358, 377), (359, 361), (169, 303), (178, 307), (185, 311), (190, 315), (193, 319), (278, 0)],
  [(136, 243), (146, 247), (154, 251), (159, 255), (332, 0)],
  [(352, 183), (141, 253), (142, 255), (143, 263), (144, 265), (145, 267), (146, 269), (340, 0)],
  [(364, 247), (133, 243), (151, 251), (156, 255), (332, 0)],
  [(352, 183), (149, 253), (150, 255), (151, 263), (152, 265), (153, 267), (154, 269), (340, 0)],
  [(352, 183), (364, 247), (366, 251), (363, 269), (365, 263), (332, 242), (132, 253), (134, 265), (135, 267), (340, 0)],
  [(356, 373), (357, 365), (358, 377), (359, 361), (362, 327), (364, 247), (366, 251), (367, 307), (333, 317), (355, 329), (331, 319), (335, 302), (160, 301), (165, 305), (166, 309), (167, 313), (279, 0)],
  [(352, 183), (368, 242), (132, 253), (133, 263), (134, 265), (135, 267), (136, 269), (340, 0)],
  [(318, 207), (323, 203), (352, 183), (353, 181), (361, 123), (369, 254), (354, 187), (129, 241), (139, 245), (148, 249), (155, 253), (156, 263), (157, 265), (158, 267), (159, 269), (277, 190), (101, 185), (110, 189), (111, 199), (112, 201), (114, 205), (116, 209), (276, 0)],
  [(318, 207), (323, 203), (352, 183), (353, 181), (101, 185), (103, 187), (110, 189), (111, 199), (112, 201), (114, 205), (116, 209), (288, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(352, 183), (361, 123), (369, 254), (370, 126), (371, 191), (129, 241), (139, 245), (148, 249), (155, 253), (156, 263), (157, 265), (158, 267), (159, 269), (76, 135), (77, 137), (78, 139), (79, 141), (80, 143), (81, 145), (82, 147), (83, 149), (277, 186), (104, 199), (105, 201), (107, 205), (338, 414), (341, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 332 then (if i < 312 then hintsAtPart0[i-292]?.getD [] else hintsAtPart1[i-312]?.getD []) else (if i < 352 then hintsAtPart2[i-332]?.getD [] else (if i < 372 then hintsAtPart3[i-352]?.getD [] else hintsAtPart4[i-372]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (292+i)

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
theorem allSeedsChunk288 : (List.range' 288 4).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 292) : testSeed i = true := by
  have partition : List.range 292 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 4) := by decide +kernel
  have all : (List.range 292).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288]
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
theorem allRupChunk72 : (List.range' 72 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 81) : testRup i = true := by
  have partition : List.range 81 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 9) := by decide +kernel
  have all : (List.range 81).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 292 372 allSeeds
  · intro j lo hi
    have check := allRup (j-292) (by omega)
    have e : 292+(j-292) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29702_aux

theorem PEqualNP.Outside.L_lib_29702 :
    let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [0, 14], [0, 1]]
    ∀ M : List (List ℕ), M.length = 15 →
      (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29702_aux.verified M hM
