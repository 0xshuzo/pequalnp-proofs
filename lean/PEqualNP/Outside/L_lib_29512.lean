import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29512_aux
def base : List (List ℕ) := [[9, 10], [2, 3], [11, 12], [4, 5], [5, 13], [14, 15], [7, 8], [8, 16], [0, 17], [1, 2, 10], [1, 2], [3, 4, 12], [3, 4], [5, 6], [6, 7, 15], [6, 7], [0, 8], [0, 1]]
def n : ℕ := 18
def s : ℕ := 7
def t : ℕ := 9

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
  [37, 45],
  [37, 47],
  [37, 49],
  [37, 55],
  [37, 59],
  [37, 61],
  [37, 63],
  [37, 65],
  [45, 47],
  [45, 51],
  [45, 57],
  [45, 59],
  [45, 65],
  [45, 67],
  [45, 69],
  [47, 51],
  [47, 55],
  [47, 57],
  [47, 59],
  [47, 61]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [47, 63],
  [47, 65],
  [47, 67],
  [47, 69],
  [49, 51],
  [49, 57],
  [49, 69],
  [51, 55],
  [51, 59],
  [51, 61],
  [51, 63],
  [51, 65],
  [55, 57],
  [55, 59],
  [55, 61],
  [55, 69],
  [57, 59],
  [57, 61],
  [57, 63],
  [57, 65]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [59, 61],
  [59, 63],
  [59, 65],
  [59, 67],
  [59, 69],
  [61, 65],
  [61, 67],
  [61, 69],
  [63, 65],
  [63, 67],
  [63, 69],
  [65, 67],
  [65, 69],
  [109, 111],
  [109, 121],
  [109, 125],
  [109, 127],
  [109, 131],
  [109, 133],
  [109, 135]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [109, 137],
  [109, 143],
  [111, 113],
  [111, 123],
  [111, 129],
  [111, 139],
  [111, 141],
  [113, 121],
  [113, 125],
  [113, 127],
  [113, 131],
  [113, 133],
  [113, 135],
  [113, 137],
  [113, 143],
  [121, 123],
  [121, 129],
  [121, 139],
  [121, 141],
  [123, 125]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [123, 127],
  [123, 129],
  [123, 133],
  [123, 135],
  [123, 137],
  [123, 143],
  [125, 129],
  [125, 131],
  [125, 135],
  [125, 137],
  [125, 141],
  [127, 139],
  [129, 131],
  [129, 133],
  [129, 135],
  [129, 137],
  [129, 139],
  [129, 141],
  [129, 143],
  [131, 133]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [131, 135],
  [131, 137],
  [131, 143],
  [133, 135],
  [133, 137],
  [133, 139],
  [133, 141],
  [135, 137],
  [135, 139],
  [135, 141],
  [135, 143],
  [137, 139],
  [137, 141],
  [137, 143],
  [141, 143],
  [145, 147],
  [145, 151],
  [145, 157],
  [145, 163],
  [147, 149]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [147, 159],
  [147, 165],
  [147, 167],
  [147, 169],
  [147, 173],
  [147, 175],
  [147, 177],
  [149, 151],
  [149, 157],
  [149, 161],
  [149, 163],
  [149, 179],
  [151, 159],
  [151, 165],
  [151, 167],
  [151, 169],
  [151, 173],
  [151, 175],
  [151, 177],
  [157, 159]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [157, 165],
  [157, 167],
  [157, 169],
  [157, 173],
  [157, 175],
  [157, 177],
  [159, 163],
  [161, 175],
  [163, 165],
  [163, 167],
  [163, 169],
  [163, 173],
  [163, 175],
  [163, 177],
  [169, 175],
  [173, 175],
  [175, 179],
  [217, 219],
  [217, 223],
  [217, 225]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [217, 227],
  [217, 237],
  [217, 239],
  [217, 241],
  [217, 245],
  [217, 247],
  [217, 249],
  [217, 251],
  [219, 221],
  [219, 223],
  [219, 225],
  [219, 227],
  [219, 237],
  [219, 239],
  [219, 241],
  [219, 243],
  [219, 245],
  [219, 247],
  [219, 249],
  [219, 251]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [223, 225],
  [223, 237],
  [223, 241],
  [223, 245],
  [223, 247],
  [223, 249],
  [223, 251],
  [225, 227],
  [225, 251],
  [227, 237],
  [227, 241],
  [227, 245],
  [227, 247],
  [227, 249],
  [227, 251],
  [237, 245],
  [237, 247],
  [237, 249],
  [237, 251],
  [239, 245]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [241, 251],
  [245, 247],
  [245, 249],
  [245, 251],
  [247, 249],
  [247, 251],
  [249, 251],
  [291, 293],
  [291, 297],
  [291, 301],
  [291, 307],
  [291, 311],
  [291, 313],
  [291, 315],
  [293, 295],
  [293, 299],
  [293, 303],
  [293, 309],
  [293, 317],
  [293, 319]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [293, 321],
  [295, 297],
  [295, 301],
  [295, 307],
  [295, 311],
  [295, 313],
  [295, 315],
  [297, 299],
  [297, 303],
  [297, 309],
  [297, 317],
  [297, 319],
  [297, 321],
  [299, 301],
  [299, 307],
  [299, 311],
  [299, 313],
  [299, 315],
  [301, 303],
  [301, 309]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [301, 317],
  [301, 319],
  [301, 321],
  [303, 307],
  [303, 311],
  [303, 313],
  [303, 315],
  [307, 309],
  [307, 317],
  [307, 319],
  [307, 321],
  [309, 311],
  [309, 313],
  [309, 315],
  [311, 317],
  [311, 319],
  [311, 321],
  [313, 317],
  [313, 319],
  [313, 321]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [315, 317],
  [315, 319],
  [315, 321],
  [367, 379],
  [369, 379],
  [369, 385],
  [369, 389],
  [369, 395],
  [371, 379],
  [373, 379],
  [373, 385],
  [373, 389],
  [373, 395],
  [375, 379],
  [377, 379],
  [377, 385],
  [377, 389],
  [379, 383],
  [379, 385],
  [379, 387]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [379, 389],
  [379, 391],
  [379, 395],
  [383, 385],
  [383, 395],
  [385, 387],
  [385, 389],
  [387, 389],
  [387, 395],
  [389, 395],
  [433, 435],
  [433, 451],
  [433, 467],
  [435, 443],
  [435, 445],
  [435, 447],
  [435, 449],
  [435, 453],
  [435, 455],
  [435, 459]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [435, 461],
  [435, 463],
  [435, 465],
  [443, 451],
  [443, 467],
  [445, 449],
  [445, 451],
  [445, 459],
  [445, 467],
  [447, 451],
  [447, 467],
  [449, 451],
  [449, 455],
  [449, 459],
  [449, 467],
  [451, 453],
  [451, 455],
  [451, 459],
  [451, 461],
  [451, 463]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [451, 465],
  [451, 467],
  [453, 467],
  [455, 467],
  [459, 467],
  [461, 467],
  [463, 467],
  [465, 467],
  [469, 471],
  [469, 475],
  [471, 473],
  [471, 475],
  [471, 483],
  [471, 487],
  [471, 489],
  [471, 491],
  [471, 493],
  [471, 497],
  [471, 499],
  [471, 501]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [471, 503],
  [475, 483],
  [475, 485],
  [475, 489],
  [475, 497],
  [475, 499],
  [475, 501],
  [475, 503],
  [483, 487],
  [483, 499],
  [485, 487],
  [485, 499],
  [487, 491],
  [487, 497],
  [487, 499],
  [487, 501],
  [487, 503],
  [493, 499],
  [497, 499],
  [499, 503]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [146, 150, 156, 160, 162, 174, 178],
  [218, 222, 226, 236, 238, 244, 246, 248, 250],
  [366, 368, 370, 372, 374, 376, 382, 384, 386, 388, 390, 394],
  [368, 372, 376, 378, 384, 386, 394],
  [470, 474, 482, 484, 490, 496, 498, 500, 502],
  [368, 372, 376, 378, 382, 386, 394],
  [36, 46, 50, 56, 58, 64, 66, 68],
  [36, 44, 46, 50, 56, 58, 60, 62, 64, 68],
  [36, 54, 56, 60, 110, 120, 122, 124, 130, 134, 136, 138, 140, 142],
  [108, 112, 122, 128, 130, 132, 136, 138, 140],
  [36, 54, 56, 58, 68, 110, 120, 122, 124, 132, 134, 136, 138, 142],
  [108, 112, 122, 128, 130, 132, 134, 138, 140],
  [108, 112, 122, 128, 132, 134, 136, 138, 140],
  [36, 46, 50, 56, 60, 64, 66, 68],
  [36, 44, 46, 50, 56, 58, 60, 62, 66, 68],
  [108, 112, 122, 128, 130, 132, 134, 136, 140],
  [146, 150, 156, 160, 162, 168, 172, 178],
  [146, 150, 156, 162, 174, 216, 220, 224, 236, 238, 240, 244, 248, 250],
  [218, 222, 226, 244, 246, 248, 250],
  [218, 222, 226, 236, 244, 246, 250]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [108, 112, 122, 128, 130, 134, 136, 138, 140],
  [290, 294, 298, 302, 308, 316, 318, 320],
  [216, 218, 222, 226, 236, 238, 246, 248, 250],
  [218, 222, 226, 236, 244, 246, 248, 292, 296, 300, 306, 310, 312, 314],
  [44, 46, 48, 54, 58, 60, 62, 64, 216, 218, 236, 246, 248, 250],
  [36, 50, 56, 58, 60, 66, 68, 110, 120, 124, 126, 134, 136, 142],
  [216, 220, 226, 236, 240, 244, 246, 248, 250, 434, 444, 450, 454, 458],
  [432, 434, 442, 444, 446, 448, 452, 454, 458, 460, 462, 464, 466],
  [216, 218, 222, 226, 236, 244, 248, 250],
  [216, 222, 226, 236, 240, 244, 246, 248, 250, 368, 372, 378, 382, 386],
  [144, 148, 158, 164, 166, 168, 172, 174, 176, 434, 444, 448, 450, 466],
  [434, 448, 450, 458, 466, 468, 472, 482, 488, 490, 492, 496, 498, 500],
  [44, 54, 58, 60, 62, 468, 470, 482, 484, 488, 496, 498, 500, 502],
  [216, 220, 224, 236, 238, 240, 242, 244, 248, 250, 470, 474, 486, 498],
  [378, 384, 394, 432, 442, 444, 446, 448, 452, 454, 458, 460, 462, 464],
  [470, 474, 484, 486, 492, 496, 502],
  [389],
  [246, 248, 226, 218, 216, 222, 250],
  [248, 250, 226, 218, 216, 222],
  [250, 216, 222, 218, 226]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [163, 164, 148, 174, 176, 434, 444, 448, 450, 466],
  [175],
  [225],
  [241],
  [384, 394, 458, 464, 444, 446, 442, 432, 448, 452, 454, 462, 460],
  [394, 458, 464, 444, 446, 442, 432, 448, 452, 454, 462, 460],
  [395, 222, 226, 216, 236, 250, 244, 248],
  [467, 394],
  [133, 138, 108, 128, 122, 136, 130, 112],
  [63],
  [45],
  [133],
  [149],
  [249],
  [245],
  [237],
  [307],
  [217],
  [449, 226, 246, 220, 250],
  [434, 454, 444, 458, 226, 246, 220, 250]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [47, 142, 136, 110, 120, 124, 126, 134],
  [57, 250, 246, 218],
  [65],
  [129, 138, 54, 36, 120, 122, 124, 134, 136, 56, 60],
  [143],
  [109, 124, 36, 56, 134, 136, 122, 138, 60, 140],
  [124, 36, 56, 134, 136, 122, 138, 60, 140, 128],
  [125],
  [163, 434, 466, 444, 448, 450],
  [151, 434, 448, 466, 450, 444],
  [498, 486, 458, 448, 434, 450, 482, 250, 220, 238, 242, 474, 466],
  [486, 502, 474, 458, 448, 434, 450, 482, 250, 220, 238, 242, 466],
  [502, 482, 58, 60, 54, 474, 458, 448, 434, 450, 250, 220, 238, 242, 466],
  [482, 474, 458, 448, 434, 450, 58, 60, 54, 466, 250, 220, 238, 242],
  [474, 458, 448, 434, 450, 58, 60, 54, 466, 250, 220, 238, 242],
  [247],
  [59],
  [55],
  [475, 60],
  [218, 46, 60, 250]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [157, 450, 448, 466, 444, 434, 220, 238],
  [450, 434, 250, 220, 448, 466, 238, 60, 242],
  [434, 226, 220, 250, 466, 238, 60, 242],
  [219, 60],
  [137],
  [60, 46, 312, 296, 310, 292, 314, 300],
  [46, 312, 296, 310, 292, 314, 300],
  [129, 36, 56, 60],
  [134, 138, 122, 60, 47],
  [138, 122, 60, 47],
  [139, 47],
  [47],
  [301],
  [293],
  [297],
  [299],
  [310, 308, 290, 312],
  [308, 312, 290],
  [312, 290],
  [290]
]

def rowsAtPart23 : Array (List ℕ) := #[
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 200 then rowsAtPart9[i-180]?.getD [] else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])))) else (if i < 360 then (if i < 300 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD [])) else (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []))) else (if i < 420 then (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])) else (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 9),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 4, 5),
  (1, 1, 4, 7),
  (1, 1, 4, 10),
  (1, 1, 4, 11),
  (1, 1, 4, 14),
  (1, 1, 4, 15),
  (1, 1, 4, 16),
  (1, 1, 5, 7),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 11),
  (1, 1, 5, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 5, 13),
  (1, 1, 5, 14),
  (1, 1, 5, 15),
  (1, 1, 5, 16),
  (1, 1, 6, 7),
  (1, 1, 6, 10),
  (1, 1, 6, 16),
  (1, 1, 7, 9),
  (1, 1, 7, 11),
  (1, 1, 7, 12),
  (1, 1, 7, 13),
  (1, 1, 7, 14),
  (1, 1, 9, 10),
  (1, 1, 9, 11),
  (1, 1, 9, 12),
  (1, 1, 9, 16),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 10, 14)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 11, 12),
  (1, 1, 11, 13),
  (1, 1, 11, 14),
  (1, 1, 11, 15),
  (1, 1, 11, 16),
  (1, 1, 12, 14),
  (1, 1, 12, 15),
  (1, 1, 12, 16),
  (1, 1, 13, 14),
  (1, 1, 13, 15),
  (1, 1, 13, 16),
  (1, 1, 14, 15),
  (1, 1, 14, 16),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 8),
  (1, 3, 0, 9),
  (1, 3, 0, 11),
  (1, 3, 0, 12),
  (1, 3, 0, 13)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 0, 14),
  (1, 3, 0, 17),
  (1, 3, 1, 2),
  (1, 3, 1, 7),
  (1, 3, 1, 10),
  (1, 3, 1, 15),
  (1, 3, 1, 16),
  (1, 3, 2, 6),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 14),
  (1, 3, 2, 17),
  (1, 3, 6, 7),
  (1, 3, 6, 10),
  (1, 3, 6, 15),
  (1, 3, 6, 16),
  (1, 3, 7, 8)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 7, 9),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 14),
  (1, 3, 7, 17),
  (1, 3, 8, 10),
  (1, 3, 8, 11),
  (1, 3, 8, 13),
  (1, 3, 8, 14),
  (1, 3, 8, 16),
  (1, 3, 9, 15),
  (1, 3, 10, 11),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 10, 14),
  (1, 3, 10, 15),
  (1, 3, 10, 16),
  (1, 3, 10, 17),
  (1, 3, 11, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 3, 11, 13),
  (1, 3, 11, 14),
  (1, 3, 11, 17),
  (1, 3, 12, 13),
  (1, 3, 12, 14),
  (1, 3, 12, 15),
  (1, 3, 12, 16),
  (1, 3, 13, 14),
  (1, 3, 13, 15),
  (1, 3, 13, 16),
  (1, 3, 13, 17),
  (1, 3, 14, 15),
  (1, 3, 14, 16),
  (1, 3, 14, 17),
  (1, 3, 16, 17),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 9),
  (1, 4, 1, 2)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 1, 7),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 14),
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 8),
  (1, 4, 2, 9),
  (1, 4, 2, 17),
  (1, 4, 3, 7),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 14),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 6, 7)
]

def keysAtPart7 : Array (Key) := #[
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 14),
  (1, 4, 6, 15),
  (1, 4, 6, 16),
  (1, 4, 7, 9),
  (1, 4, 8, 15),
  (1, 4, 9, 10),
  (1, 4, 9, 11),
  (1, 4, 9, 12),
  (1, 4, 9, 14),
  (1, 4, 9, 15),
  (1, 4, 9, 16),
  (1, 4, 12, 15),
  (1, 4, 14, 15),
  (1, 4, 15, 17),
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 4)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 0, 5),
  (1, 6, 0, 10),
  (1, 6, 0, 11),
  (1, 6, 0, 12),
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 0, 16),
  (1, 6, 0, 17),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 10),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 14),
  (1, 6, 1, 15),
  (1, 6, 1, 16),
  (1, 6, 1, 17)
]

def keysAtPart9 : Array (Key) := #[
  (1, 6, 3, 4),
  (1, 6, 3, 10),
  (1, 6, 3, 12),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 3, 17),
  (1, 6, 4, 5),
  (1, 6, 4, 17),
  (1, 6, 5, 10),
  (1, 6, 5, 12),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 16),
  (1, 6, 5, 17),
  (1, 6, 10, 14),
  (1, 6, 10, 15),
  (1, 6, 10, 16),
  (1, 6, 10, 17),
  (1, 6, 11, 14)
]

def keysAtPart10 : Array (Key) := #[
  (1, 6, 12, 17),
  (1, 6, 14, 15),
  (1, 6, 14, 16),
  (1, 6, 14, 17),
  (1, 6, 15, 16),
  (1, 6, 15, 17),
  (1, 6, 16, 17),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 6),
  (1, 8, 1, 9),
  (1, 8, 1, 11),
  (1, 8, 1, 12),
  (1, 8, 1, 13),
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 10),
  (1, 8, 2, 14),
  (1, 8, 2, 15)
]

def keysAtPart11 : Array (Key) := #[
  (1, 8, 2, 16),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 9),
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 4, 14),
  (1, 8, 4, 15),
  (1, 8, 4, 16),
  (1, 8, 5, 6),
  (1, 8, 5, 9),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 6, 7),
  (1, 8, 6, 10)
]

def keysAtPart12 : Array (Key) := #[
  (1, 8, 6, 14),
  (1, 8, 6, 15),
  (1, 8, 6, 16),
  (1, 8, 7, 9),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 9, 10),
  (1, 8, 9, 14),
  (1, 8, 9, 15),
  (1, 8, 9, 16),
  (1, 8, 10, 11),
  (1, 8, 10, 12),
  (1, 8, 10, 13),
  (1, 8, 11, 14),
  (1, 8, 11, 15),
  (1, 8, 11, 16),
  (1, 8, 12, 14),
  (1, 8, 12, 15),
  (1, 8, 12, 16)
]

def keysAtPart13 : Array (Key) := #[
  (1, 8, 13, 14),
  (1, 8, 13, 15),
  (1, 8, 13, 16),
  (1, 10, 3, 9),
  (1, 10, 4, 9),
  (1, 10, 4, 12),
  (1, 10, 4, 14),
  (1, 10, 4, 17),
  (1, 10, 5, 9),
  (1, 10, 6, 9),
  (1, 10, 6, 12),
  (1, 10, 6, 14),
  (1, 10, 6, 17),
  (1, 10, 7, 9),
  (1, 10, 8, 9),
  (1, 10, 8, 12),
  (1, 10, 8, 14),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13)
]

def keysAtPart14 : Array (Key) := #[
  (1, 10, 9, 14),
  (1, 10, 9, 15),
  (1, 10, 9, 17),
  (1, 10, 11, 12),
  (1, 10, 11, 17),
  (1, 10, 12, 13),
  (1, 10, 12, 14),
  (1, 10, 13, 14),
  (1, 10, 13, 17),
  (1, 10, 14, 17),
  (1, 12, 0, 1),
  (1, 12, 0, 9),
  (1, 12, 0, 17),
  (1, 12, 1, 5),
  (1, 12, 1, 6),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 1, 10),
  (1, 12, 1, 11),
  (1, 12, 1, 13)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 1, 14),
  (1, 12, 1, 15),
  (1, 12, 1, 16),
  (1, 12, 5, 9),
  (1, 12, 5, 17),
  (1, 12, 6, 8),
  (1, 12, 6, 9),
  (1, 12, 6, 13),
  (1, 12, 6, 17),
  (1, 12, 7, 9),
  (1, 12, 7, 17),
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 17),
  (1, 12, 9, 10),
  (1, 12, 9, 11),
  (1, 12, 9, 13),
  (1, 12, 9, 14),
  (1, 12, 9, 15)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 9, 16),
  (1, 12, 9, 17),
  (1, 12, 10, 17),
  (1, 12, 11, 17),
  (1, 12, 13, 17),
  (1, 12, 14, 17),
  (1, 12, 15, 17),
  (1, 12, 16, 17),
  (1, 13, 0, 1),
  (1, 13, 0, 3),
  (1, 13, 1, 2),
  (1, 13, 1, 3),
  (1, 13, 1, 7),
  (1, 13, 1, 9),
  (1, 13, 1, 10),
  (1, 13, 1, 11),
  (1, 13, 1, 12),
  (1, 13, 1, 14),
  (1, 13, 1, 15),
  (1, 13, 1, 16)
]

def keysAtPart17 : Array (Key) := #[
  (1, 13, 1, 17),
  (1, 13, 3, 7),
  (1, 13, 3, 8),
  (1, 13, 3, 10),
  (1, 13, 3, 14),
  (1, 13, 3, 15),
  (1, 13, 3, 16),
  (1, 13, 3, 17),
  (1, 13, 7, 9),
  (1, 13, 7, 15),
  (1, 13, 8, 9),
  (1, 13, 8, 15),
  (1, 13, 9, 11),
  (1, 13, 9, 14),
  (1, 13, 9, 15),
  (1, 13, 9, 16),
  (1, 13, 9, 17),
  (1, 13, 12, 15),
  (1, 13, 14, 15),
  (1, 13, 15, 17)
]

def keysAtPart18 : Array (Key) := #[
  (2, 89237, 0, 0),
  (2, 249258, 0, 0),
  (2, 195070, 0, 0),
  (2, 117929, 0, 0),
  (2, 248298, 0, 0),
  (2, 119977, 0, 0),
  (2, 117933, 0, 0),
  (2, 97469, 0, 0),
  (2, 256498, 0, 0),
  (2, 122037, 0, 0),
  (2, 193010, 0, 0),
  (2, 113845, 0, 0),
  (2, 128181, 0, 0),
  (2, 119981, 0, 0),
  (2, 113853, 0, 0),
  (2, 97461, 0, 0),
  (2, 101525, 0, 0),
  (2, 220565, 0, 0),
  (2, 246186, 0, 0),
  (2, 181674, 0, 0)
]

def keysAtPart19 : Array (Key) := #[
  (2, 126133, 0, 0),
  (2, 246955, 0, 0),
  (2, 232875, 0, 0),
  (2, 116138, 0, 0),
  (2, 230787, 0, 0),
  (2, 105613, 0, 0),
  (2, 251301, 0, 0),
  (2, 257531, 0, 0),
  (2, 214443, 0, 0),
  (2, 251305, 0, 0),
  (2, 130213, 0, 0),
  (2, 122085, 0, 0),
  (2, 247267, 0, 0),
  (2, 228757, 0, 0),
  (2, 126457, 0, 0),
  (2, 109717, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 140 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))))) else (if i < 300 then (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))) else (if i < 340 then (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(266, 369), (271, 373), (276, 377), (280, 379), (286, 385), (287, 387), (289, 395), (363, 0)],
  [(378, 244), (195, 237), (199, 239), (382, 0)],
  [(397, 246), (196, 237), (201, 245), (388, 0)],
  [(398, 248), (197, 237), (202, 245), (204, 247), (379, 0)],
  [(118, 145), (146, 159), (149, 167), (150, 169), (151, 173), (390, 0)],
  [(125, 147), (137, 151), (144, 157), (147, 161), (152, 163), (154, 169), (155, 173), (156, 179), (376, 0)],
  [(159, 217), (170, 219), (180, 223), (187, 227), (188, 251), (399, 0)],
  [(163, 217), (174, 219), (182, 223), (190, 227), (200, 251), (399, 0)],
  [(396, 389), (394, 378), (263, 367), (264, 369), (268, 371), (269, 373), (273, 375), (274, 377), (277, 383), (279, 387), (281, 391), (362, 0)],
  [(404, 384), (265, 369), (270, 373), (275, 377), (278, 379), (283, 383), (285, 387), (365, 0)],
  [(403, 241), (267, 369), (272, 373), (282, 379), (284, 383), (288, 387), (399, 218), (389, 246), (177, 0)],
  [(292, 433), (304, 443), (308, 445), (310, 447), (314, 449), (322, 453), (323, 455), (324, 459), (325, 461), (326, 463), (327, 465), (405, 0)],
  [(103, 135), (106, 141), (380, 0)],
  [(6, 37), (20, 47), (30, 51), (38, 57), (41, 59), (48, 65), (49, 67), (50, 69), (366, 0)],
  [(0, 37), (8, 47), (9, 51), (10, 57), (11, 59), (12, 65), (13, 67), (14, 69), (366, 0)],
  [(58, 109), (71, 113), (82, 123), (93, 129), (99, 131), (104, 137), (105, 139), (408, 0)],
  [(401, 175), (119, 147), (127, 151), (128, 157), (129, 161), (130, 163), (131, 179), (360, 0)],
  [(166, 217), (178, 219), (185, 223), (193, 227), (206, 251), (399, 0)],
  [(413, 249), (164, 217), (176, 219), (183, 223), (191, 227), (203, 251), (398, 0)],
  [(413, 249), (161, 217), (172, 219), (181, 223), (189, 227), (198, 251), (398, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(210, 291), (223, 295), (234, 299), (243, 303), (247, 309), (248, 317), (249, 319), (250, 321), (381, 0)],
  [(413, 249), (414, 245), (415, 237), (157, 219), (158, 223), (160, 227), (162, 239), (165, 247), (167, 251), (361, 0)],
  [(403, 241), (413, 249), (414, 245), (415, 237), (417, 217), (296, 435), (305, 445), (311, 451), (312, 455), (313, 459), (386, 0)],
  [(403, 241), (413, 249), (414, 245), (415, 237), (417, 217), (418, 449), (386, 450), (291, 433), (303, 443), (309, 447), (315, 453), (318, 461), (319, 463), (320, 465), (321, 467), (387, 0)],
  [(1, 37), (15, 51), (17, 57), (18, 59), (19, 61), (22, 67), (23, 69), (385, 0)],
  [(409, 63), (410, 45), (413, 249), (415, 237), (417, 217), (17, 47), (25, 49), (32, 55), (36, 59), (37, 61), (39, 65), (384, 0)],
  [(409, 63), (410, 45), (7, 37), (21, 47), (31, 51), (39, 57), (42, 59), (45, 61), (51, 67), (52, 69), (374, 0)],
  [(64, 111), (92, 131), (97, 141), (98, 143), (368, 0)],
  [(411, 133), (61, 109), (74, 113), (85, 123), (98, 129), (102, 131), (110, 135), (113, 137), (114, 141), (375, 0)],
  [(409, 63), (410, 45), (422, 65), (424, 143), (53, 111), (54, 121), (56, 127), (57, 131), (420, 47), (368, 54), (27, 51), (33, 59), (35, 69), (367, 0)],
  [(409, 63), (410, 45), (411, 133), (422, 65), (424, 143), (425, 109), (372, 112), (62, 111), (67, 121), (69, 127), (70, 131), (420, 47), (368, 54), (27, 51), (33, 59), (35, 69), (367, 0)],
  [(411, 133), (55, 109), (68, 113), (79, 123), (86, 129), (87, 131), (88, 135), (89, 137), (90, 141), (375, 0)],
  [(401, 175), (412, 149), (148, 165), (153, 177), (400, 0)],
  [(401, 175), (412, 149), (116, 145), (132, 159), (133, 165), (134, 167), (135, 169), (136, 173), (138, 177), (390, 0)],
  [(402, 225), (403, 241), (413, 249), (414, 245), (415, 237), (417, 217), (393, 470), (328, 469), (330, 473), (334, 489), (335, 491), (336, 493), (337, 497), (339, 501), (391, 0)],
  [(430, 498), (338, 471), (351, 485), (357, 493), (358, 497), (395, 0)],
  [(431, 486), (333, 471), (350, 485), (352, 491), (353, 497), (354, 499), (355, 501), (364, 0)],
  [(402, 225), (403, 241), (413, 249), (414, 245), (415, 237), (417, 217), (432, 502), (340, 471), (356, 487), (359, 499), (393, 0)],
  [(402, 225), (403, 241), (413, 249), (414, 245), (415, 237), (417, 217), (433, 482), (332, 471), (348, 487), (349, 499), (393, 0)],
  [(413, 249), (414, 245), (415, 237), (417, 217), (177, 219), (184, 223), (192, 227), (205, 251), (388, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(422, 65), (4, 37), (18, 47), (28, 51), (36, 57), (40, 61), (43, 67), (44, 69), (373, 0)],
  [(409, 63), (410, 45), (422, 65), (436, 59), (3, 37), (16, 47), (27, 51), (32, 57), (34, 61), (35, 69), (367, 0)],
  [(409, 63), (410, 45), (436, 59), (437, 55), (329, 469), (331, 471), (341, 483), (342, 485), (343, 489), (344, 497), (345, 499), (346, 501), (347, 503), (392, 0)],
  [(409, 63), (410, 45), (413, 249), (415, 237), (417, 217), (422, 65), (435, 247), (436, 59), (437, 55), (421, 57), (384, 48), (2, 37), (24, 51), (26, 69), (367, 0)],
  [(401, 175), (412, 149), (117, 145), (139, 159), (140, 165), (141, 167), (142, 169), (143, 173), (145, 177), (390, 0)],
  [(401, 175), (402, 225), (403, 241), (412, 149), (413, 249), (414, 245), (415, 237), (417, 217), (436, 59), (437, 55), (438, 475), (434, 458), (307, 445), (428, 163), (429, 151), (440, 157), (377, 146), (115, 145), (120, 159), (121, 165), (122, 167), (123, 169), (124, 173), (126, 177), (390, 0)],
  [(435, 247), (418, 449), (441, 450), (306, 445), (316, 455), (317, 459), (419, 0)],
  [(413, 249), (414, 245), (415, 237), (417, 217), (435, 247), (168, 221), (169, 223), (171, 227), (173, 239), (175, 243), (179, 251), (406, 395), (418, 449), (407, 467), (442, 434), (290, 433), (293, 443), (294, 445), (295, 447), (297, 453), (298, 455), (299, 459), (300, 461), (301, 463), (302, 465), (405, 0)],
  [(411, 133), (60, 109), (73, 113), (84, 123), (95, 129), (101, 131), (107, 135), (111, 139), (112, 141), (371, 0)],
  [(413, 249), (414, 245), (415, 237), (416, 307), (435, 247), (443, 219), (439, 250), (186, 223), (194, 227), (383, 0)],
  [(422, 65), (436, 59), (445, 60), (5, 37), (29, 51), (37, 57), (46, 67), (47, 69), (366, 0)],
  [(427, 125), (437, 55), (444, 137), (76, 121), (81, 123), (94, 135), (96, 139), (423, 0)],
  [(411, 133), (424, 143), (427, 125), (436, 59), (437, 55), (444, 137), (1, 37), (17, 57), (23, 69), (447, 129), (426, 140), (66, 111), (78, 121), (370, 0)],
  [(411, 133), (444, 137), (1, 37), (17, 57), (448, 134), (447, 129), (59, 109), (72, 113), (100, 131), (109, 141), (369, 0)],
  [(424, 143), (427, 125), (444, 137), (65, 111), (77, 121), (91, 127), (108, 135), (420, 0)],
  [(424, 143), (427, 125), (436, 59), (444, 137), (1, 37), (15, 51), (17, 57), (19, 61), (22, 67), (23, 69), (450, 139), (449, 122), (63, 111), (75, 121), (80, 127), (83, 135), (385, 0)],
  [(209, 291), (222, 295), (233, 299), (238, 303), (239, 309), (240, 317), (241, 319), (242, 321), (381, 0)],
  [(207, 291), (214, 295), (215, 299), (216, 303), (217, 309), (218, 317), (219, 319), (220, 321), (381, 0)],
  [(208, 291), (221, 295), (227, 299), (228, 303), (229, 309), (230, 317), (231, 319), (232, 321), (381, 0)],
  [(451, 47), (452, 301), (453, 293), (454, 297), (235, 311), (236, 313), (237, 315), (446, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(451, 47), (452, 301), (453, 293), (454, 297), (455, 299), (446, 314), (226, 295), (246, 303), (260, 317), (261, 319), (262, 321), (381, 0)],
  [(455, 299), (456, 310), (224, 295), (244, 303), (254, 317), (255, 319), (256, 321), (381, 0)],
  [(451, 47), (452, 301), (453, 293), (454, 297), (457, 308), (251, 311), (253, 315), (446, 0)],
  [(455, 299), (458, 312), (225, 295), (245, 303), (252, 309), (257, 317), (258, 319), (259, 321), (381, 0)],
  [(451, 47), (452, 301), (453, 293), (454, 297), (459, 290), (211, 311), (212, 313), (213, 315), (446, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 436 then (if i < 416 then hintsAtPart0[i-396]?.getD [] else hintsAtPart1[i-416]?.getD []) else (if i < 456 then hintsAtPart2[i-436]?.getD [] else hintsAtPart3[i-456]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (396+i)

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
theorem allSeedsChunk384 : (List.range' 384 12).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 396) : testSeed i = true := by
  have partition : List.range 396 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 12) := by decide +kernel
  have all : (List.range 396).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384]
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
theorem allRupChunk60 : (List.range' 60 5).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 65) : testRup i = true := by
  have partition : List.range 65 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 5) := by decide +kernel
  have all : (List.range 65).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 396 460 allSeeds
  · intro j lo hi
    have check := allRup (j-396) (by omega)
    have e : 396+(j-396) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29512_aux

theorem PEqualNP.Outside.L_lib_29512 :
    let N : List (List ℕ) := [[9, 10], [2, 3], [11, 12], [4, 5], [5, 13], [14, 15], [7, 8], [8, 16], [0, 17], [1, 2, 10], [1, 2], [3, 4, 12], [3, 4], [5, 6], [6, 7, 15], [6, 7], [0, 8], [0, 1]]
    ∀ M : List (List ℕ), M.length = 18 →
      (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29512_aux.verified M hM
