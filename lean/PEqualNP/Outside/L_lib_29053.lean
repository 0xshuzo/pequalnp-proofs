import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29053_aux
def base : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [6, 13], [0, 6]]
def n : ℕ := 14
def s : ℕ := 9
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
  [35, 37],
  [35, 41],
  [35, 43],
  [35, 45],
  [35, 49],
  [37, 39],
  [37, 41],
  [37, 45],
  [37, 49],
  [37, 51],
  [37, 53],
  [39, 41],
  [39, 43],
  [39, 45],
  [39, 49],
  [41, 45],
  [41, 51],
  [41, 53],
  [43, 51],
  [43, 53]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [45, 49],
  [45, 51],
  [45, 53],
  [49, 51],
  [49, 53],
  [57, 59],
  [57, 69],
  [57, 75],
  [57, 77],
  [59, 67],
  [59, 69],
  [59, 71],
  [59, 73],
  [59, 75],
  [59, 77],
  [59, 79],
  [59, 81],
  [59, 83],
  [67, 75],
  [67, 77]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [69, 71],
  [69, 75],
  [69, 77],
  [69, 79],
  [71, 75],
  [71, 77],
  [73, 75],
  [73, 77],
  [75, 79],
  [75, 81],
  [75, 83],
  [77, 79],
  [77, 81],
  [77, 83],
  [85, 87],
  [85, 97],
  [85, 105],
  [85, 109],
  [87, 89],
  [87, 95]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [87, 99],
  [87, 101],
  [87, 111],
  [89, 97],
  [89, 103],
  [89, 105],
  [89, 109],
  [95, 97],
  [95, 103],
  [95, 105],
  [95, 109],
  [95, 111],
  [97, 99],
  [97, 101],
  [97, 109],
  [97, 111],
  [99, 105],
  [99, 109],
  [101, 105],
  [101, 109]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [103, 109],
  [103, 111],
  [105, 109],
  [105, 111],
  [109, 111],
  [113, 115],
  [113, 119],
  [113, 131],
  [113, 133],
  [113, 135],
  [115, 117],
  [115, 119],
  [115, 127],
  [115, 129],
  [115, 133],
  [115, 135],
  [115, 137],
  [115, 139],
  [117, 119],
  [117, 131]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [117, 133],
  [117, 135],
  [119, 127],
  [119, 129],
  [119, 131],
  [119, 133],
  [119, 135],
  [119, 137],
  [119, 139],
  [127, 131],
  [127, 133],
  [127, 135],
  [129, 131],
  [129, 133],
  [129, 135],
  [131, 137],
  [131, 139],
  [133, 137],
  [133, 139],
  [135, 137]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [135, 139],
  [141, 143],
  [141, 147],
  [143, 145],
  [143, 149],
  [143, 155],
  [143, 157],
  [143, 167],
  [145, 147],
  [145, 159],
  [145, 161],
  [147, 149],
  [147, 155],
  [147, 157],
  [147, 167],
  [149, 159],
  [149, 161],
  [159, 167],
  [161, 167],
  [173, 175]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [173, 179],
  [173, 183],
  [173, 185],
  [173, 189],
  [173, 191],
  [173, 193],
  [173, 195],
  [175, 177],
  [175, 183],
  [175, 185],
  [175, 187],
  [177, 179],
  [177, 191],
  [177, 193],
  [177, 195],
  [179, 183],
  [179, 185],
  [179, 187],
  [183, 187],
  [183, 189]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [183, 191],
  [183, 193],
  [183, 195],
  [185, 187],
  [185, 189],
  [185, 191],
  [185, 193],
  [185, 195],
  [187, 189],
  [187, 191],
  [187, 193],
  [187, 195],
  [231, 243],
  [233, 243],
  [233, 245],
  [235, 243],
  [237, 243],
  [237, 245],
  [243, 247],
  [243, 249]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [243, 251],
  [281, 283],
  [281, 289],
  [281, 291],
  [281, 293],
  [281, 299],
  [281, 303],
  [281, 305],
  [283, 295],
  [283, 297],
  [289, 291],
  [289, 295],
  [289, 297],
  [289, 303],
  [289, 305],
  [289, 307],
  [291, 295],
  [291, 297],
  [291, 299],
  [291, 303]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [291, 305],
  [291, 307],
  [293, 295],
  [293, 297],
  [295, 299],
  [295, 303],
  [295, 305],
  [297, 299],
  [297, 303],
  [297, 305],
  [297, 307],
  [299, 303],
  [299, 305],
  [299, 307],
  [303, 305],
  [303, 307],
  [305, 307],
  [309, 311],
  [309, 321],
  [309, 327]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [309, 329],
  [311, 313],
  [311, 323],
  [311, 325],
  [311, 333],
  [311, 335],
  [313, 321],
  [313, 327],
  [313, 329],
  [321, 323],
  [321, 325],
  [321, 327],
  [321, 329],
  [321, 333],
  [321, 335],
  [323, 327],
  [323, 329],
  [325, 327],
  [325, 329],
  [327, 333]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [327, 335],
  [329, 333],
  [329, 335],
  [337, 339],
  [337, 341],
  [337, 345],
  [339, 341],
  [339, 345],
  [339, 351],
  [339, 353],
  [341, 345],
  [341, 351],
  [341, 353],
  [341, 357],
  [345, 351],
  [345, 353],
  [345, 357],
  [58, 68, 74, 76],
  [114, 118, 130, 132, 134],
  [36, 40, 48, 174, 178, 182, 184, 190, 192, 194]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [36, 40, 174, 178, 182, 184, 188, 190, 192, 194],
  [118, 132, 134, 136, 138, 172, 176, 182, 184, 186],
  [74, 76, 78, 112, 114, 116, 126, 128, 136, 138],
  [56, 66, 68, 70, 72, 78, 80, 82, 242, 244],
  [232, 236, 242],
  [48, 56, 58, 66, 68, 70, 72, 78, 80, 82],
  [36, 40, 42, 44, 174, 178, 188, 190, 192, 194],
  [230, 232, 234, 236, 246, 248, 250, 282, 288, 290, 292, 302, 304, 306],
  [280, 290, 294, 296, 302, 304, 306],
  [308, 312, 320, 322, 324, 332, 334],
  [232, 236, 250, 338, 340, 344],
  [336, 340, 344, 350, 352],
  [142, 144, 148, 166, 232, 236, 248, 250],
  [86, 88, 94, 96, 108, 110, 232, 234, 236, 246, 248, 250],
  [58, 74, 76, 78, 112, 116, 126, 128, 136, 138],
  [84, 88, 94, 98, 100, 108, 110],
  [114, 130, 132, 134, 136, 280, 288, 294, 296, 306],
  [34, 38, 44, 50, 52, 290, 296, 298, 302, 304, 336, 338, 344, 350, 356],
  [34, 36, 38, 44, 50, 52, 288, 290, 296, 298, 302, 304, 336, 338, 350, 356],
  [280, 294, 296, 302, 304, 306, 310, 320, 326, 328]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [308, 312, 322, 324, 332, 334],
  [86, 94, 96, 102, 104, 108, 280, 294, 296, 306],
  [142, 158, 160, 280, 288, 290, 294, 296, 302, 306],
  [140, 144, 148, 154, 156, 166],
  [86, 96, 102, 104, 280, 290, 294, 296, 304, 306],
  [34, 36, 38, 48, 50, 52, 336, 338, 350, 352],
  [84, 88, 94, 98, 100, 110, 142, 146, 158, 160],
  [66, 74, 76, 78, 80, 336, 338, 340, 350, 352],
  [59, 242, 244],
  [57],
  [242, 70, 68, 72, 78, 80, 66, 82],
  [297, 234, 236, 246, 248, 250, 230, 232],
  [299],
  [295, 232, 236, 290, 302, 304, 306],
  [232, 236, 290, 302, 304, 306, 296],
  [71],
  [75, 242],
  [68, 242, 58],
  [115, 58, 76, 74, 78],
  [113]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [119, 76, 74, 78, 58],
  [137],
  [133, 76, 78, 74],
  [129],
  [135, 76, 74, 78],
  [76, 78, 114, 74, 118, 132],
  [143],
  [338, 344, 232, 236, 250, 44, 50, 34, 38, 296, 52, 304, 290, 302, 350, 336],
  [344, 336, 350, 232, 236, 250, 44, 50, 34, 38, 296, 52, 304, 290, 302],
  [336, 350, 38, 50, 34, 36, 296, 52, 304, 290, 302, 44, 232, 236, 250],
  [337, 250, 232, 236],
  [159, 232, 250, 236, 248],
  [161, 232, 236, 248, 250],
  [173, 36, 40],
  [96, 104, 86, 280, 290, 294, 296, 304, 306, 232, 94, 110, 88, 234, 236, 246, 248, 250],
  [97],
  [110, 108, 94, 88, 232, 236],
  [306, 304, 104, 290, 102, 86, 232, 236],
  [78, 74, 114, 48, 118, 132],
  [74, 118, 48, 114, 132]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [75, 48],
  [68, 58, 78, 48],
  [58, 78, 48],
  [114, 78, 48],
  [191, 138, 134, 132, 118],
  [187, 42, 44, 36, 40],
  [179, 134, 138, 132, 118],
  [184, 182, 40, 48, 36, 186, 132, 118],
  [185, 42, 44, 36, 40],
  [183, 190, 44, 36, 40, 42, 178],
  [79],
  [351, 250, 232, 236],
  [305, 134, 114, 132, 130],
  [289, 34, 38, 50, 36, 250, 52, 236, 44, 232],
  [291, 134, 114, 132, 130],
  [119, 74, 36, 44],
  [111, 306, 294, 280, 296],
  [89, 306, 290, 304, 236, 232],
  [104, 86, 294, 306, 296, 304, 280, 232, 290, 234, 236, 246, 248, 250],
  [105]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [233],
  [237],
  [147],
  [109],
  [307, 38, 50, 36, 52, 34, 44],
  [329],
  [327],
  [302, 304, 310, 306, 320],
  [304, 310, 306, 320],
  [305],
  [320, 332, 306],
  [332, 306],
  [306],
  [49],
  [53],
  [41],
  [42, 44, 36],
  [44, 36],
  [345, 36],
  [338, 36]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [36],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 3, 4),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 10),
  (1, 1, 4, 5),
  (1, 1, 4, 6),
  (1, 1, 4, 8),
  (1, 1, 4, 10),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 5, 6),
  (1, 1, 5, 7),
  (1, 1, 5, 8),
  (1, 1, 5, 10),
  (1, 1, 6, 8),
  (1, 1, 6, 11),
  (1, 1, 6, 12),
  (1, 1, 7, 11),
  (1, 1, 7, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 8, 10),
  (1, 1, 8, 11),
  (1, 1, 8, 12),
  (1, 1, 10, 11),
  (1, 1, 10, 12),
  (1, 2, 0, 1),
  (1, 2, 0, 6),
  (1, 2, 0, 9),
  (1, 2, 0, 10),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 9),
  (1, 2, 1, 10),
  (1, 2, 1, 11),
  (1, 2, 1, 12),
  (1, 2, 1, 13),
  (1, 2, 5, 9),
  (1, 2, 5, 10)
]

def keysAtPart2 : Array (Key) := #[
  (1, 2, 6, 7),
  (1, 2, 6, 9),
  (1, 2, 6, 10),
  (1, 2, 6, 11),
  (1, 2, 7, 9),
  (1, 2, 7, 10),
  (1, 2, 8, 9),
  (1, 2, 8, 10),
  (1, 2, 9, 11),
  (1, 2, 9, 12),
  (1, 2, 9, 13),
  (1, 2, 10, 11),
  (1, 2, 10, 12),
  (1, 2, 10, 13),
  (1, 3, 0, 1),
  (1, 3, 0, 6),
  (1, 3, 0, 10),
  (1, 3, 0, 12),
  (1, 3, 1, 2),
  (1, 3, 1, 5)
]

def keysAtPart3 : Array (Key) := #[
  (1, 3, 1, 7),
  (1, 3, 1, 8),
  (1, 3, 1, 13),
  (1, 3, 2, 6),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 12),
  (1, 3, 5, 6),
  (1, 3, 5, 9),
  (1, 3, 5, 10),
  (1, 3, 5, 12),
  (1, 3, 5, 13),
  (1, 3, 6, 7),
  (1, 3, 6, 8),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 7, 10),
  (1, 3, 7, 12),
  (1, 3, 8, 10),
  (1, 3, 8, 12)
]

def keysAtPart4 : Array (Key) := #[
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 10, 12),
  (1, 3, 10, 13),
  (1, 3, 12, 13),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 9),
  (1, 4, 0, 10),
  (1, 4, 0, 11),
  (1, 4, 1, 2),
  (1, 4, 1, 3),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 10),
  (1, 4, 1, 11),
  (1, 4, 1, 12),
  (1, 4, 1, 13),
  (1, 4, 2, 3),
  (1, 4, 2, 9)
]

def keysAtPart5 : Array (Key) := #[
  (1, 4, 2, 10),
  (1, 4, 2, 11),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 10),
  (1, 4, 3, 11),
  (1, 4, 3, 12),
  (1, 4, 3, 13),
  (1, 4, 7, 9),
  (1, 4, 7, 10),
  (1, 4, 7, 11),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 9, 12),
  (1, 4, 9, 13),
  (1, 4, 10, 12),
  (1, 4, 10, 13),
  (1, 4, 11, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 4, 11, 13),
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 7),
  (1, 5, 1, 8),
  (1, 5, 1, 13),
  (1, 5, 2, 3),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 3, 4),
  (1, 5, 3, 7),
  (1, 5, 3, 8),
  (1, 5, 3, 13),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 9, 13),
  (1, 5, 10, 13),
  (1, 6, 2, 3)
]

def keysAtPart7 : Array (Key) := #[
  (1, 6, 2, 5),
  (1, 6, 2, 7),
  (1, 6, 2, 8),
  (1, 6, 2, 10),
  (1, 6, 2, 11),
  (1, 6, 2, 12),
  (1, 6, 2, 13),
  (1, 6, 3, 4),
  (1, 6, 3, 7),
  (1, 6, 3, 8),
  (1, 6, 3, 9),
  (1, 6, 4, 5),
  (1, 6, 4, 11),
  (1, 6, 4, 12),
  (1, 6, 4, 13),
  (1, 6, 5, 7),
  (1, 6, 5, 8),
  (1, 6, 5, 9),
  (1, 6, 7, 9),
  (1, 6, 7, 10)
]

def keysAtPart8 : Array (Key) := #[
  (1, 6, 7, 11),
  (1, 6, 7, 12),
  (1, 6, 7, 13),
  (1, 6, 8, 9),
  (1, 6, 8, 10),
  (1, 6, 8, 11),
  (1, 6, 8, 12),
  (1, 6, 8, 13),
  (1, 6, 9, 10),
  (1, 6, 9, 11),
  (1, 6, 9, 12),
  (1, 6, 9, 13),
  (1, 8, 3, 9),
  (1, 8, 4, 9),
  (1, 8, 4, 10),
  (1, 8, 5, 9),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 9, 11),
  (1, 8, 9, 12)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 9, 13),
  (1, 10, 0, 1),
  (1, 10, 0, 4),
  (1, 10, 0, 5),
  (1, 10, 0, 6),
  (1, 10, 0, 9),
  (1, 10, 0, 11),
  (1, 10, 0, 12),
  (1, 10, 1, 7),
  (1, 10, 1, 8),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 8),
  (1, 10, 4, 11),
  (1, 10, 4, 12),
  (1, 10, 4, 13),
  (1, 10, 5, 7),
  (1, 10, 5, 8),
  (1, 10, 5, 9),
  (1, 10, 5, 11)
]

def keysAtPart10 : Array (Key) := #[
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 6, 7),
  (1, 10, 6, 8),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 8, 9),
  (1, 10, 8, 11),
  (1, 10, 8, 12),
  (1, 10, 8, 13),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 11, 12),
  (1, 10, 11, 13),
  (1, 10, 12, 13),
  (1, 11, 0, 1),
  (1, 11, 0, 6),
  (1, 11, 0, 9)
]

def keysAtPart11 : Array (Key) := #[
  (1, 11, 0, 10),
  (1, 11, 1, 2),
  (1, 11, 1, 7),
  (1, 11, 1, 8),
  (1, 11, 1, 12),
  (1, 11, 1, 13),
  (1, 11, 2, 6),
  (1, 11, 2, 9),
  (1, 11, 2, 10),
  (1, 11, 6, 7),
  (1, 11, 6, 8),
  (1, 11, 6, 9),
  (1, 11, 6, 10),
  (1, 11, 6, 12),
  (1, 11, 6, 13),
  (1, 11, 7, 9),
  (1, 11, 7, 10),
  (1, 11, 8, 9),
  (1, 11, 8, 10),
  (1, 11, 9, 12)
]

def keysAtPart12 : Array (Key) := #[
  (1, 11, 9, 13),
  (1, 11, 10, 12),
  (1, 11, 10, 13),
  (1, 12, 0, 1),
  (1, 12, 0, 2),
  (1, 12, 0, 4),
  (1, 12, 1, 2),
  (1, 12, 1, 4),
  (1, 12, 1, 7),
  (1, 12, 1, 8),
  (1, 12, 2, 4),
  (1, 12, 2, 7),
  (1, 12, 2, 8),
  (1, 12, 2, 10),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 10),
  (2, 1626, 0, 0),
  (2, 3690, 0, 0),
  (2, 1620, 0, 0)
]

def keysAtPart13 : Array (Key) := #[
  (2, 596, 0, 0),
  (2, 919, 0, 0),
  (2, 3608, 0, 0),
  (2, 1542, 0, 0),
  (2, 598, 0, 0),
  (2, 1540, 0, 0),
  (2, 980, 0, 0),
  (2, 1921, 0, 0),
  (2, 1618, 0, 0),
  (2, 3594, 0, 0),
  (2, 8105, 0, 0),
  (2, 7722, 0, 0),
  (2, 4009, 0, 0),
  (2, 1929, 0, 0),
  (2, 3610, 0, 0),
  (2, 1610, 0, 0),
  (2, 7778, 0, 0),
  (2, 6956, 0, 0),
  (2, 6972, 0, 0),
  (2, 1650, 0, 0)
]

def keysAtPart14 : Array (Key) := #[
  (2, 3658, 0, 0),
  (2, 7794, 0, 0),
  (2, 5698, 0, 0),
  (2, 3626, 0, 0),
  (2, 3666, 0, 0),
  (2, 7740, 0, 0),
  (2, 5706, 0, 0),
  (2, 7736, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 220 then (if i < 180 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0)) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))) else (if i < 260 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0)) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(25, 57), (29, 67), (30, 69), (31, 71), (32, 73), (35, 79), (36, 81), (37, 83), (263, 0)],
  [(25, 59), (26, 69), (27, 75), (28, 77), (257, 0)],
  [(289, 57), (263, 244), (174, 233), (177, 237), (264, 0)],
  [(189, 283), (192, 289), (197, 291), (203, 293), (208, 303), (209, 305), (210, 307), (267, 0)],
  [(185, 281), (198, 291), (204, 295), (207, 297), (211, 303), (212, 305), (213, 307), (268, 0)],
  [(188, 283), (191, 289), (202, 293), (264, 242), (172, 231), (175, 235), (178, 247), (179, 249), (180, 251), (267, 0)],
  [(264, 242), (293, 295), (172, 231), (175, 235), (178, 247), (179, 249), (180, 251), (268, 280), (181, 283), (182, 289), (184, 293), (267, 0)],
  [(31, 59), (40, 69), (44, 75), (45, 77), (257, 0)],
  [(295, 71), (38, 67), (41, 69), (46, 73), (48, 79), (49, 81), (50, 83), (290, 0)],
  [(295, 71), (296, 75), (257, 76), (39, 67), (47, 73), (51, 79), (52, 81), (53, 83), (290, 0)],
  [(85, 113), (90, 117), (92, 127), (93, 129), (96, 137), (97, 139), (274, 0)],
  [(85, 115), (86, 119), (87, 131), (88, 133), (89, 135), (258, 0)],
  [(299, 113), (91, 115), (98, 117), (102, 127), (103, 129), (107, 137), (108, 139), (262, 0)],
  [(96, 115), (107, 119), (115, 131), (117, 133), (119, 135), (258, 0)],
  [(299, 113), (301, 137), (94, 115), (100, 117), (110, 127), (113, 129), (118, 139), (262, 0)],
  [(93, 115), (103, 119), (112, 131), (113, 133), (114, 135), (258, 0)],
  [(299, 113), (301, 137), (303, 129), (95, 115), (101, 117), (111, 127), (120, 139), (262, 0)],
  [(299, 113), (301, 137), (303, 129), (304, 135), (258, 130), (99, 117), (109, 127), (116, 139), (262, 0)],
  [(121, 141), (123, 145), (124, 149), (125, 155), (126, 157), (127, 167), (283, 0)],
  [(292, 299), (270, 340), (277, 356), (253, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(307, 338), (246, 341), (249, 353), (271, 0)],
  [(292, 299), (294, 306), (308, 344), (195, 289), (247, 339), (256, 357), (278, 0)],
  [(243, 339), (244, 341), (245, 345), (270, 0)],
  [(306, 143), (129, 145), (135, 149), (137, 167), (272, 0)],
  [(306, 143), (130, 145), (136, 149), (138, 167), (272, 0)],
  [(139, 175), (140, 179), (141, 183), (142, 185), (143, 189), (144, 191), (145, 193), (146, 195), (260, 0)],
  [(284, 102), (273, 108), (80, 0)],
  [(55, 85), (63, 89), (67, 95), (72, 99), (73, 101), (74, 109), (75, 111), (275, 0)],
  [(315, 97), (264, 242), (175, 235), (178, 247), (179, 249), (180, 251), (273, 86), (54, 85), (60, 99), (61, 101), (275, 0)],
  [(315, 97), (264, 242), (172, 231), (175, 235), (178, 247), (179, 249), (180, 251), (291, 297), (294, 302), (186, 281), (205, 295), (284, 0)],
  [(289, 57), (295, 71), (305, 76), (34, 59), (39, 67), (42, 69), (47, 73), (52, 81), (53, 83), (265, 0)],
  [(318, 78), (35, 59), (43, 69), (51, 77), (257, 0)],
  [(289, 57), (295, 71), (33, 59), (38, 67), (41, 69), (46, 73), (48, 79), (49, 81), (50, 83), (265, 0)],
  [(289, 57), (295, 71), (320, 75), (257, 76), (39, 67), (47, 73), (52, 81), (53, 83), (265, 0)],
  [(320, 75), (321, 68), (42, 77), (298, 115), (300, 119), (302, 133), (305, 0)],
  [(299, 113), (301, 137), (303, 129), (320, 75), (322, 58), (34, 77), (302, 133), (305, 118), (98, 117), (102, 127), (108, 139), (262, 0)],
  [(301, 137), (144, 173), (152, 177), (160, 183), (165, 185), (169, 187), (261, 0)],
  [(150, 175), (157, 179), (158, 183), (163, 185), (168, 189), (169, 191), (170, 193), (171, 195), (260, 0)],
  [(301, 137), (140, 173), (151, 177), (155, 183), (156, 185), (157, 187), (261, 0)],
  [(301, 137), (320, 75), (313, 173), (319, 114), (95, 135), (97, 139), (261, 176), (324, 191), (326, 179), (147, 175), (153, 193), (154, 195), (259, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(149, 175), (156, 179), (164, 189), (165, 191), (166, 193), (167, 195), (266, 0)],
  [(148, 175), (159, 189), (161, 193), (162, 195), (266, 0)],
  [(35, 59), (43, 69), (48, 75), (51, 77), (257, 0)],
  [(248, 339), (251, 341), (254, 345), (270, 0)],
  [(301, 137), (187, 281), (194, 289), (206, 295), (209, 297), (216, 307), (276, 0)],
  [(182, 281), (190, 291), (191, 295), (192, 297), (193, 303), (194, 305), (195, 307), (268, 0)],
  [(301, 137), (183, 281), (190, 289), (196, 295), (197, 297), (201, 307), (276, 0)],
  [(299, 113), (301, 137), (303, 129), (330, 79), (91, 115), (98, 117), (102, 127), (104, 131), (105, 133), (106, 135), (108, 139), (323, 48), (332, 305), (334, 291), (262, 76), (4, 35), (14, 39), (23, 51), (24, 53), (34, 59), (42, 69), (297, 242), (172, 231), (173, 233), (175, 235), (176, 237), (178, 247), (179, 249), (180, 251), (291, 297), (310, 337), (331, 351), (333, 289), (309, 302), (186, 281), (205, 295), (215, 307), (276, 0)],
  [(315, 97), (62, 87), (71, 95), (81, 103), (83, 105), (84, 109), (281, 0)],
  [(58, 87), (64, 103), (65, 105), (317, 0)],
  [(315, 97), (336, 111), (317, 102), (337, 89), (68, 95), (314, 0)],
  [(56, 85), (65, 89), (69, 95), (76, 99), (78, 101), (82, 109), (83, 111), (275, 0)],
  [(330, 79), (173, 243), (174, 245), (296, 75), (288, 59), (297, 68), (42, 77), (298, 115), (300, 119), (302, 133), (305, 0)],
  [(330, 79), (176, 243), (177, 245), (296, 75), (288, 59), (297, 68), (42, 77), (298, 115), (300, 119), (302, 133), (305, 0)],
  [(122, 141), (128, 145), (131, 149), (132, 155), (133, 157), (134, 167), (283, 0)],
  [(306, 143), (340, 233), (341, 237), (342, 147), (57, 85), (66, 89), (70, 95), (77, 99), (79, 101), (84, 111), (264, 242), (179, 249), (180, 251), (311, 159), (312, 161), (286, 0)],
  [(340, 233), (341, 237), (201, 291), (210, 297), (215, 303), (216, 305), (264, 242), (180, 251), (310, 337), (331, 351), (309, 0)],
  [(220, 309), (228, 313), (232, 321), (236, 323), (238, 325), (241, 333), (242, 335), (269, 0)],
  [(219, 309), (227, 313), (231, 321), (235, 323), (237, 325), (239, 333), (240, 335), (269, 0)],
  [(340, 233), (341, 237), (345, 329), (346, 327), (264, 242), (172, 231), (175, 235), (178, 247), (179, 249), (180, 251), (291, 297), (294, 290), (183, 281), (196, 295), (279, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(339, 105), (340, 233), (341, 237), (343, 109), (347, 302), (264, 242), (186, 281), (199, 291), (205, 295), (208, 297), (175, 235), (178, 247), (179, 249), (180, 251), (337, 89), (336, 111), (338, 86), (316, 94), (59, 0)],
  [(306, 143), (340, 233), (341, 237), (187, 281), (194, 289), (200, 291), (206, 295), (209, 297), (214, 303), (216, 307), (264, 242), (179, 249), (180, 251), (311, 159), (312, 161), (282, 0)],
  [(349, 305), (348, 310), (217, 309), (221, 313), (222, 323), (223, 325), (225, 335), (269, 0)],
  [(350, 320), (218, 309), (226, 313), (229, 323), (230, 325), (234, 335), (280, 0)],
  [(349, 305), (351, 332), (224, 311), (233, 321), (348, 0)],
  [(352, 306), (4, 35), (8, 37), (14, 39), (20, 45), (23, 51), (24, 53), (344, 0)],
  [(330, 79), (353, 49), (10, 37), (17, 41), (19, 43), (22, 45), (320, 75), (323, 114), (325, 187), (328, 185), (335, 119), (94, 133), (95, 135), (97, 139), (327, 182), (324, 191), (326, 179), (329, 0)],
  [(352, 306), (354, 53), (1, 35), (6, 37), (11, 39), (15, 45), (16, 51), (344, 0)],
  [(330, 79), (353, 49), (355, 41), (320, 75), (323, 114), (325, 187), (328, 185), (335, 119), (94, 133), (95, 135), (97, 139), (327, 182), (324, 191), (326, 179), (329, 0)],
  [(352, 306), (354, 53), (356, 42), (2, 35), (12, 39), (18, 51), (344, 0)],
  [(353, 49), (354, 53), (245, 337), (247, 339), (254, 351), (255, 353), (357, 44), (3, 35), (13, 39), (21, 51), (285, 0)],
  [(340, 233), (341, 237), (353, 49), (354, 53), (357, 44), (358, 345), (264, 242), (3, 35), (13, 39), (21, 51), (180, 251), (270, 340), (310, 337), (331, 351), (252, 353), (285, 0)],
  [(358, 345), (359, 338), (243, 337), (246, 341), (248, 351), (249, 353), (271, 0)],
  [(330, 79), (340, 233), (341, 237), (349, 305), (352, 306), (353, 49), (354, 53), (360, 36), (264, 242), (201, 291), (210, 297), (215, 303), (320, 75), (322, 58), (0, 35), (5, 39), (7, 45), (9, 51), (180, 251), (29, 67), (34, 77), (36, 81), (310, 337), (331, 351), (308, 344), (247, 339), (250, 341), (255, 353), (287, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 328 then (if i < 308 then hintsAtPart0[i-288]?.getD [] else hintsAtPart1[i-308]?.getD []) else (if i < 348 then hintsAtPart2[i-328]?.getD [] else hintsAtPart3[i-348]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (288+i)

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
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 288) : testSeed i = true := by
  have partition : List.range 288 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) := by decide +kernel
  have all : (List.range 288).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272]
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
theorem allRupChunk72 : (List.range' 72 2).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 74) : testRup i = true := by
  have partition : List.range 74 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 2) := by decide +kernel
  have all : (List.range 74).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 288 361 allSeeds
  · intro j lo hi
    have check := allRup (j-288) (by omega)
    have e : 288+(j-288) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29053_aux

theorem PEqualNP.Outside.L_lib_29053 :
    let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 11], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [4, 5], [6, 13], [0, 6]]
    ∀ M : List (List ℕ), M.length = 14 →
      (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29053_aux.verified M hM
