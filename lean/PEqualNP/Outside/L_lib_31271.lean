import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31271_aux
def base : List (List ℕ) := [[1, 3], [2, 17], [0, 20], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [2, 18], [0, 19], [0, 2], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [0, 1]]
def n : ℕ := 36
def s : ℕ := 9
def t : ℕ := 15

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
  [73, 83],
  [73, 85],
  [73, 87],
  [73, 89],
  [73, 91],
  [73, 97],
  [73, 99],
  [73, 101],
  [73, 103],
  [73, 105],
  [73, 113],
  [73, 115],
  [73, 117],
  [73, 119],
  [73, 121],
  [73, 123],
  [73, 125],
  [73, 127],
  [73, 129],
  [73, 131]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [73, 133],
  [73, 135],
  [73, 137],
  [73, 139],
  [73, 141],
  [73, 143],
  [79, 85],
  [79, 87],
  [79, 89],
  [79, 91],
  [79, 93],
  [79, 95],
  [79, 97],
  [79, 109],
  [79, 111],
  [79, 113],
  [79, 115],
  [79, 117],
  [79, 119],
  [79, 121]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [79, 123],
  [79, 125],
  [79, 127],
  [79, 129],
  [79, 131],
  [79, 133],
  [79, 135],
  [79, 137],
  [79, 139],
  [79, 141],
  [79, 143],
  [81, 85],
  [81, 87],
  [81, 89],
  [81, 91],
  [81, 93],
  [81, 95],
  [81, 97],
  [81, 109],
  [81, 111]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [81, 113],
  [81, 115],
  [81, 117],
  [81, 119],
  [81, 121],
  [81, 123],
  [81, 125],
  [81, 127],
  [81, 129],
  [81, 131],
  [81, 133],
  [81, 135],
  [81, 137],
  [81, 139],
  [81, 141],
  [81, 143],
  [83, 89],
  [83, 91],
  [83, 93],
  [83, 113]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [83, 115],
  [83, 117],
  [83, 129],
  [83, 137],
  [85, 89],
  [85, 91],
  [85, 93],
  [85, 113],
  [85, 115],
  [85, 117],
  [85, 129],
  [85, 137],
  [87, 91],
  [87, 93],
  [87, 115],
  [87, 117],
  [87, 129],
  [87, 137],
  [89, 91],
  [89, 97]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [89, 99],
  [89, 101],
  [89, 103],
  [89, 105],
  [89, 115],
  [89, 117],
  [89, 119],
  [89, 121],
  [89, 123],
  [89, 125],
  [89, 129],
  [89, 137],
  [91, 99],
  [91, 101],
  [91, 103],
  [91, 105],
  [91, 119],
  [91, 121],
  [91, 123],
  [91, 125]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [93, 97],
  [93, 99],
  [93, 101],
  [93, 103],
  [93, 105],
  [93, 119],
  [93, 121],
  [93, 123],
  [93, 125],
  [93, 133],
  [93, 143],
  [97, 109],
  [97, 111],
  [97, 113],
  [97, 115],
  [97, 117],
  [99, 109],
  [99, 111],
  [99, 113],
  [99, 115]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [99, 117],
  [101, 109],
  [101, 111],
  [101, 113],
  [101, 115],
  [101, 117],
  [101, 129],
  [101, 137],
  [103, 109],
  [103, 111],
  [103, 113],
  [103, 115],
  [103, 117],
  [103, 129],
  [103, 137],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 117]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [105, 129],
  [105, 137],
  [109, 113],
  [109, 115],
  [109, 117],
  [109, 119],
  [109, 121],
  [109, 123],
  [109, 125],
  [109, 127],
  [109, 129],
  [109, 131],
  [109, 133],
  [109, 135],
  [109, 137],
  [109, 139],
  [109, 141],
  [109, 143],
  [111, 113],
  [111, 115]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [111, 117],
  [111, 119],
  [111, 121],
  [111, 123],
  [111, 125],
  [111, 127],
  [111, 129],
  [111, 131],
  [111, 133],
  [111, 135],
  [111, 137],
  [111, 139],
  [111, 141],
  [111, 143],
  [113, 117],
  [113, 119],
  [113, 121],
  [113, 123],
  [113, 125],
  [115, 121]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [115, 123],
  [115, 125],
  [115, 129],
  [117, 121],
  [117, 123],
  [117, 125],
  [117, 129],
  [119, 129],
  [119, 137],
  [121, 129],
  [121, 137],
  [123, 129],
  [123, 137],
  [125, 129],
  [125, 137],
  [1225, 1231],
  [1225, 1233],
  [1225, 1235],
  [1225, 1237],
  [1225, 1239]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [1225, 1241],
  [1225, 1249],
  [1225, 1251],
  [1225, 1253],
  [1225, 1255],
  [1225, 1257],
  [1225, 1263],
  [1225, 1265],
  [1225, 1267],
  [1225, 1269],
  [1225, 1271],
  [1225, 1273],
  [1225, 1275],
  [1225, 1277],
  [1225, 1279],
  [1225, 1281],
  [1225, 1283],
  [1225, 1285],
  [1225, 1287],
  [1225, 1289]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [1225, 1291],
  [1225, 1293],
  [1225, 1295],
  [1231, 1233],
  [1231, 1235],
  [1231, 1237],
  [1231, 1239],
  [1231, 1241],
  [1231, 1249],
  [1231, 1251],
  [1231, 1253],
  [1231, 1255],
  [1231, 1257],
  [1231, 1263],
  [1231, 1265],
  [1231, 1267],
  [1231, 1269],
  [1231, 1271],
  [1231, 1273],
  [1231, 1275]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [1231, 1277],
  [1231, 1279],
  [1231, 1281],
  [1231, 1283],
  [1231, 1285],
  [1231, 1287],
  [1231, 1289],
  [1231, 1291],
  [1231, 1293],
  [1231, 1295],
  [1233, 1249],
  [1233, 1251],
  [1233, 1253],
  [1233, 1255],
  [1233, 1257],
  [1233, 1263],
  [1233, 1265],
  [1233, 1267],
  [1233, 1269],
  [1233, 1271]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [1233, 1273],
  [1233, 1275],
  [1233, 1277],
  [1233, 1279],
  [1233, 1281],
  [1233, 1283],
  [1233, 1285],
  [1233, 1287],
  [1233, 1289],
  [1233, 1291],
  [1233, 1293],
  [1233, 1295],
  [1235, 1253],
  [1235, 1255],
  [1235, 1257],
  [1237, 1253],
  [1237, 1255],
  [1237, 1257],
  [1237, 1263],
  [1239, 1253]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [1239, 1255],
  [1239, 1257],
  [1239, 1263],
  [1241, 1253],
  [1241, 1255],
  [1241, 1257],
  [1241, 1263],
  [1243, 1253],
  [1243, 1255],
  [1243, 1257],
  [1243, 1263],
  [1245, 1253],
  [1245, 1255],
  [1245, 1257],
  [1245, 1263],
  [1247, 1253],
  [1247, 1255],
  [1247, 1257],
  [1247, 1263],
  [1249, 1251]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [1249, 1253],
  [1249, 1255],
  [1249, 1257],
  [1249, 1263],
  [1249, 1285],
  [1249, 1287],
  [1249, 1289],
  [1249, 1291],
  [1249, 1293],
  [1249, 1295],
  [1251, 1253],
  [1251, 1257],
  [1251, 1263],
  [1251, 1281],
  [1251, 1285],
  [1251, 1287],
  [1251, 1289],
  [1251, 1291],
  [1251, 1293],
  [1251, 1295]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [1253, 1263],
  [1253, 1265],
  [1253, 1281],
  [1253, 1283],
  [1253, 1285],
  [1253, 1287],
  [1253, 1289],
  [1253, 1291],
  [1253, 1293],
  [1253, 1295],
  [1255, 1263],
  [1255, 1281],
  [1255, 1283],
  [1255, 1285],
  [1255, 1287],
  [1255, 1289],
  [1255, 1291],
  [1255, 1293],
  [1255, 1295],
  [1257, 1263]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [1257, 1265],
  [1257, 1281],
  [1257, 1283],
  [1257, 1285],
  [1257, 1287],
  [1257, 1289],
  [1257, 1291],
  [1257, 1293],
  [1257, 1295],
  [1263, 1265],
  [1263, 1267],
  [1263, 1269],
  [1263, 1271],
  [1263, 1273],
  [1263, 1275],
  [1263, 1277],
  [1263, 1279],
  [1263, 1281],
  [1263, 1283],
  [1263, 1285]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [1263, 1287],
  [1263, 1289],
  [1263, 1291],
  [1263, 1293],
  [1263, 1295],
  [1265, 1281],
  [1265, 1285],
  [1265, 1287],
  [1265, 1289],
  [1265, 1291],
  [1265, 1293],
  [1265, 1295],
  [1299, 1301],
  [1299, 1303],
  [1299, 1305],
  [1299, 1313],
  [1299, 1315],
  [1299, 1317],
  [1299, 1319],
  [1299, 1321]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [1299, 1337],
  [1299, 1339],
  [1299, 1341],
  [1301, 1307],
  [1301, 1323],
  [1301, 1325],
  [1301, 1327],
  [1301, 1329],
  [1301, 1331],
  [1303, 1307],
  [1303, 1323],
  [1303, 1325],
  [1303, 1327],
  [1303, 1329],
  [1303, 1331],
  [1305, 1307],
  [1305, 1323],
  [1305, 1325],
  [1305, 1327],
  [1305, 1329]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [1305, 1331],
  [1307, 1313],
  [1307, 1315],
  [1307, 1317],
  [1307, 1319],
  [1307, 1321],
  [1307, 1337],
  [1307, 1339],
  [1307, 1341],
  [1313, 1323],
  [1313, 1325],
  [1313, 1327],
  [1313, 1329],
  [1313, 1331],
  [1315, 1323],
  [1315, 1325],
  [1315, 1327],
  [1315, 1329],
  [1315, 1331],
  [1317, 1323]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [1317, 1325],
  [1317, 1327],
  [1317, 1329],
  [1317, 1331],
  [1319, 1323],
  [1319, 1325],
  [1319, 1327],
  [1319, 1329],
  [1319, 1331],
  [1321, 1323],
  [1321, 1325],
  [1321, 1327],
  [1321, 1329],
  [1321, 1331],
  [1323, 1337],
  [1323, 1339],
  [1323, 1341],
  [1325, 1337],
  [1325, 1339],
  [1325, 1341]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [1327, 1337],
  [1327, 1339],
  [1327, 1341],
  [1329, 1337],
  [1329, 1339],
  [1329, 1341],
  [1331, 1337],
  [1331, 1339],
  [1331, 1341],
  [2527, 2531],
  [2527, 2533],
  [2527, 2535],
  [2527, 2537],
  [2527, 2539],
  [2527, 2541],
  [2527, 2543],
  [2527, 2547],
  [2527, 2555],
  [2527, 2557],
  [2527, 2559]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [2529, 2535],
  [2529, 2537],
  [2529, 2539],
  [2529, 2541],
  [2529, 2543],
  [2529, 2547],
  [2529, 2555],
  [2529, 2557],
  [2529, 2559],
  [2531, 2535],
  [2531, 2537],
  [2531, 2539],
  [2531, 2541],
  [2531, 2543],
  [2531, 2555],
  [2531, 2557],
  [2531, 2559],
  [2533, 2547],
  [2533, 2555],
  [2533, 2557]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [2533, 2559],
  [2535, 2547],
  [2535, 2555],
  [2535, 2557],
  [2535, 2559],
  [2537, 2547],
  [2537, 2555],
  [2537, 2557],
  [2537, 2559],
  [2539, 2547],
  [2539, 2549],
  [2539, 2551],
  [2539, 2553],
  [2539, 2555],
  [2539, 2557],
  [2539, 2559],
  [2541, 2547],
  [2541, 2549],
  [2541, 2551],
  [2541, 2553]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [2541, 2555],
  [2541, 2557],
  [2541, 2559],
  [2543, 2547],
  [2543, 2549],
  [2543, 2551],
  [2543, 2553],
  [2543, 2555],
  [2543, 2557],
  [2543, 2559],
  [2547, 2555],
  [2547, 2557],
  [2549, 2555],
  [2549, 2557],
  [2551, 2555],
  [2551, 2557],
  [2553, 2555],
  [2553, 2557],
  [2555, 2557],
  [2555, 2559]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [2557, 2559],
  [2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2554, 2556, 2558],
  [2530, 2532, 2534, 2536, 2538, 2540, 2542, 2554, 2556, 2558],
  [2526, 2534, 2536, 2538, 2540, 2542, 2554, 2556, 2558],
  [2526, 2528, 2530, 2538, 2540, 2542, 2554, 2556, 2558],
  [2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2554, 2556],
  [1232, 1234, 1236, 1238, 1240, 1248, 1250, 1252, 1254, 1256, 1262, 1264, 1266, 1268, 1270, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1290, 1292, 1294, 2526, 2538, 2540, 2542, 2554],
  [78, 80, 82, 84, 86, 88, 96, 98, 100, 102, 104, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 2538, 2540, 2542],
  [72, 78, 80, 82, 84, 86, 88, 100, 102, 104, 108, 110, 112, 114, 116, 118, 120, 122, 124],
  [2526, 2528, 2530, 2546, 2548, 2550, 2552, 2554, 2556],
  [72, 78, 80, 88, 90, 92, 108, 110, 112, 114, 116, 128, 136],
  [72, 78, 80, 82, 84, 86, 88, 96, 98, 100, 102, 104, 108, 110, 112, 120, 122, 124],
  [72, 78, 80, 82, 84, 96, 98, 100, 102, 104, 108, 110, 116, 118, 120, 122, 124],
  [1224, 1230, 1232, 1234, 1236, 1238, 1240, 1242, 1244, 1246, 1248, 1262, 1280, 1282, 1284, 1286, 1288, 1290, 1292, 1294],
  [1224, 1230, 1232, 1252, 1254, 1256, 1262, 1284, 1286, 1288, 1290, 1292, 1294],
  [78, 80, 96, 98, 100, 102, 104, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2556, 2558],
  [1248, 1250, 1252, 1254, 1256, 1262, 1264, 1266, 1268, 1270, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1290, 1292, 1294, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2554],
  [1224, 1230, 1232, 1248, 1250, 1252, 1254, 1256, 1262, 1264],
  [84, 86, 88, 90, 92, 94, 96, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 2526, 2528, 2530, 2546, 2548, 2550, 2552],
  [1230, 1232, 1236, 1238, 1240, 1242, 1244, 1246, 1248, 1264, 1266, 1268, 1270, 1272, 1274, 1276, 1278, 1280, 1282, 1284, 1286, 1288, 1290, 1292, 1294, 1298, 1306, 1322, 1324, 1326, 1328, 1330, 2530, 2546, 2548, 2550, 2552, 2554, 2558]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [1300, 1302, 1304, 1312, 1314, 1316, 1318, 1320, 1336, 1338, 1340],
  [2534, 2536, 2538, 2540, 2542, 2554, 2556, 2558],
  [2535, 2538, 2540, 2542, 2554, 2556, 2558],
  [2538, 2540, 2542, 2554, 2556, 2558],
  [2531],
  [2559],
  [2541],
  [2543],
  [2554, 2556],
  [85, 108, 110, 112, 114, 116, 128, 136],
  [93, 88, 80, 78, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 2538],
  [81, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 2526, 2528, 2546, 2548, 2550, 2552],
  [113],
  [105, 78, 110, 80, 108, 114, 116, 128, 136],
  [91, 72, 96, 84, 110, 80, 104, 108, 78, 116, 118, 120, 122, 124],
  [103, 72, 110, 80, 108, 90, 78, 114, 116, 128, 136],
  [88, 72, 110, 80, 108, 90, 78, 114, 116, 128, 136, 118, 120, 122, 124, 126, 130, 132, 134, 138, 140, 142, 2538],
  [72, 78, 96, 84, 110, 80, 108, 116, 118, 120, 122, 124, 114, 128, 136, 126, 130, 132, 134, 138, 140, 142, 2538],
  [78, 2538, 110, 80, 96, 108, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 84],
  [2547]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [2555, 94, 110, 108, 96, 86, 84, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 142, 88, 92, 90],
  [79],
  [2557, 142, 96, 108, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 110],
  [142, 138, 96, 108, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 110, 140],
  [143, 90, 110, 108, 88, 114, 116, 128, 136],
  [133, 80, 110, 108, 90, 88, 114, 116, 128, 136],
  [73, 132, 108, 114, 116, 118, 120, 122, 124, 142, 128, 136, 110],
  [80, 90, 110, 88, 114, 116, 118, 120, 122, 124, 108, 128, 136],
  [90, 88, 114, 116, 118, 120, 122, 124, 128, 136, 110, 108],
  [119, 128, 110, 114, 116, 108, 136],
  [125, 80, 110, 88, 90, 108, 114, 116, 128, 136],
  [72, 80, 110, 88, 108, 114, 116, 90, 128, 136],
  [80, 88, 114, 116, 128, 136, 110, 108, 90],
  [88, 90, 114, 116, 128, 136, 110, 108],
  [89, 128, 114, 116, 108, 136, 110],
  [128, 136, 108, 116, 114, 110],
  [129],
  [114, 110, 108, 116],
  [110, 116, 108],
  [1225, 1232, 1236, 1248, 1250, 1252, 1256, 1234, 1280, 1282, 2554]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [1262, 1268, 1252, 1256, 1284, 1254, 1264, 1250, 1270, 1272, 1266, 1278, 1280, 1282, 1248, 1286, 1288, 1290, 1294, 2554, 1232, 1224],
  [1263, 1282, 1298, 1306, 1284, 1248, 1264, 1266, 1232, 1270, 1272, 1278, 1280, 2554, 1286, 1288, 1290, 1294, 1322, 1324, 1326, 1328, 1330],
  [1233, 1284, 2554, 1254, 1264, 1270, 1272, 1266, 1278, 1286, 1288, 1290, 1294],
  [1255],
  [1257, 1282, 1284, 1262, 1224, 1248, 1280, 1230, 1232, 1286, 1288, 1290, 1294],
  [1282, 1230, 1284, 1262, 1224, 1248, 1280, 1232, 1286, 1288, 1290, 1294, 1250, 1264],
  [1230, 1250, 1262, 1232, 1224, 1248, 1264, 1284, 1280, 1286, 1288, 1290, 1294],
  [1251, 1280, 1284, 1262, 1224, 1248, 1232, 1286, 1288, 1290, 1294],
  [1230, 1280, 1284, 1262, 1224, 1248, 1232, 1286, 1288, 1290, 1294],
  [116, 108, 2556, 2536, 2538, 2532, 2534],
  [108, 2556, 2536, 2538, 2532, 2534],
  [2555],
  [1231],
  [1225],
  [1331],
  [1299],
  [1307],
  [1295],
  [1287],
  [1253]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [1289],
  [1257],
  [1251],
  [1248, 1232, 1262],
  [1232, 1262],
  [1233],
  [1326, 1324, 1328],
  [1327],
  [1301],
  [1325],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 320 then (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD []))) else (if i < 240 then (if i < 200 then (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD []) else (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD [])) else (if i < 280 then (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []) else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])))) else (if i < 480 then (if i < 400 then (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD [])) else (if i < 440 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []) else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []))) else (if i < 560 then (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])) else (if i < 600 then (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD []) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else rowsAtPart31[i-620]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 5),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 20),
  (1, 1, 0, 21),
  (1, 1, 0, 22),
  (1, 1, 0, 23),
  (1, 1, 0, 24),
  (1, 1, 0, 25),
  (1, 1, 0, 26),
  (1, 1, 0, 27),
  (1, 1, 0, 28),
  (1, 1, 0, 29)
]

def keysAtPart1 : Array (Key) := #[
  (1, 1, 0, 30),
  (1, 1, 0, 31),
  (1, 1, 0, 32),
  (1, 1, 0, 33),
  (1, 1, 0, 34),
  (1, 1, 0, 35),
  (1, 1, 3, 6),
  (1, 1, 3, 7),
  (1, 1, 3, 8),
  (1, 1, 3, 9),
  (1, 1, 3, 10),
  (1, 1, 3, 11),
  (1, 1, 3, 12),
  (1, 1, 3, 18),
  (1, 1, 3, 19),
  (1, 1, 3, 20),
  (1, 1, 3, 21),
  (1, 1, 3, 22),
  (1, 1, 3, 23),
  (1, 1, 3, 24)
]

def keysAtPart2 : Array (Key) := #[
  (1, 1, 3, 25),
  (1, 1, 3, 26),
  (1, 1, 3, 27),
  (1, 1, 3, 28),
  (1, 1, 3, 29),
  (1, 1, 3, 30),
  (1, 1, 3, 31),
  (1, 1, 3, 32),
  (1, 1, 3, 33),
  (1, 1, 3, 34),
  (1, 1, 3, 35),
  (1, 1, 4, 6),
  (1, 1, 4, 7),
  (1, 1, 4, 8),
  (1, 1, 4, 9),
  (1, 1, 4, 10),
  (1, 1, 4, 11),
  (1, 1, 4, 12),
  (1, 1, 4, 18),
  (1, 1, 4, 19)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 4, 20),
  (1, 1, 4, 21),
  (1, 1, 4, 22),
  (1, 1, 4, 23),
  (1, 1, 4, 24),
  (1, 1, 4, 25),
  (1, 1, 4, 26),
  (1, 1, 4, 27),
  (1, 1, 4, 28),
  (1, 1, 4, 29),
  (1, 1, 4, 30),
  (1, 1, 4, 31),
  (1, 1, 4, 32),
  (1, 1, 4, 33),
  (1, 1, 4, 34),
  (1, 1, 4, 35),
  (1, 1, 5, 8),
  (1, 1, 5, 9),
  (1, 1, 5, 10),
  (1, 1, 5, 20)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 5, 21),
  (1, 1, 5, 22),
  (1, 1, 5, 28),
  (1, 1, 5, 32),
  (1, 1, 6, 8),
  (1, 1, 6, 9),
  (1, 1, 6, 10),
  (1, 1, 6, 20),
  (1, 1, 6, 21),
  (1, 1, 6, 22),
  (1, 1, 6, 28),
  (1, 1, 6, 32),
  (1, 1, 7, 9),
  (1, 1, 7, 10),
  (1, 1, 7, 21),
  (1, 1, 7, 22),
  (1, 1, 7, 28),
  (1, 1, 7, 32),
  (1, 1, 8, 9),
  (1, 1, 8, 12)
]

def keysAtPart5 : Array (Key) := #[
  (1, 1, 8, 13),
  (1, 1, 8, 14),
  (1, 1, 8, 15),
  (1, 1, 8, 16),
  (1, 1, 8, 21),
  (1, 1, 8, 22),
  (1, 1, 8, 23),
  (1, 1, 8, 24),
  (1, 1, 8, 25),
  (1, 1, 8, 26),
  (1, 1, 8, 28),
  (1, 1, 8, 32),
  (1, 1, 9, 13),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 9, 16),
  (1, 1, 9, 23),
  (1, 1, 9, 24),
  (1, 1, 9, 25),
  (1, 1, 9, 26)
]

def keysAtPart6 : Array (Key) := #[
  (1, 1, 10, 12),
  (1, 1, 10, 13),
  (1, 1, 10, 14),
  (1, 1, 10, 15),
  (1, 1, 10, 16),
  (1, 1, 10, 23),
  (1, 1, 10, 24),
  (1, 1, 10, 25),
  (1, 1, 10, 26),
  (1, 1, 10, 30),
  (1, 1, 10, 35),
  (1, 1, 12, 18),
  (1, 1, 12, 19),
  (1, 1, 12, 20),
  (1, 1, 12, 21),
  (1, 1, 12, 22),
  (1, 1, 13, 18),
  (1, 1, 13, 19),
  (1, 1, 13, 20),
  (1, 1, 13, 21)
]

def keysAtPart7 : Array (Key) := #[
  (1, 1, 13, 22),
  (1, 1, 14, 18),
  (1, 1, 14, 19),
  (1, 1, 14, 20),
  (1, 1, 14, 21),
  (1, 1, 14, 22),
  (1, 1, 14, 28),
  (1, 1, 14, 32),
  (1, 1, 15, 18),
  (1, 1, 15, 19),
  (1, 1, 15, 20),
  (1, 1, 15, 21),
  (1, 1, 15, 22),
  (1, 1, 15, 28),
  (1, 1, 15, 32),
  (1, 1, 16, 18),
  (1, 1, 16, 19),
  (1, 1, 16, 20),
  (1, 1, 16, 21),
  (1, 1, 16, 22)
]

def keysAtPart8 : Array (Key) := #[
  (1, 1, 16, 28),
  (1, 1, 16, 32),
  (1, 1, 18, 20),
  (1, 1, 18, 21),
  (1, 1, 18, 22),
  (1, 1, 18, 23),
  (1, 1, 18, 24),
  (1, 1, 18, 25),
  (1, 1, 18, 26),
  (1, 1, 18, 27),
  (1, 1, 18, 28),
  (1, 1, 18, 29),
  (1, 1, 18, 30),
  (1, 1, 18, 31),
  (1, 1, 18, 32),
  (1, 1, 18, 33),
  (1, 1, 18, 34),
  (1, 1, 18, 35),
  (1, 1, 19, 20),
  (1, 1, 19, 21)
]

def keysAtPart9 : Array (Key) := #[
  (1, 1, 19, 22),
  (1, 1, 19, 23),
  (1, 1, 19, 24),
  (1, 1, 19, 25),
  (1, 1, 19, 26),
  (1, 1, 19, 27),
  (1, 1, 19, 28),
  (1, 1, 19, 29),
  (1, 1, 19, 30),
  (1, 1, 19, 31),
  (1, 1, 19, 32),
  (1, 1, 19, 33),
  (1, 1, 19, 34),
  (1, 1, 19, 35),
  (1, 1, 20, 22),
  (1, 1, 20, 23),
  (1, 1, 20, 24),
  (1, 1, 20, 25),
  (1, 1, 20, 26),
  (1, 1, 21, 24)
]

def keysAtPart10 : Array (Key) := #[
  (1, 1, 21, 25),
  (1, 1, 21, 26),
  (1, 1, 21, 28),
  (1, 1, 22, 24),
  (1, 1, 22, 25),
  (1, 1, 22, 26),
  (1, 1, 22, 28),
  (1, 1, 23, 28),
  (1, 1, 23, 32),
  (1, 1, 24, 28),
  (1, 1, 24, 32),
  (1, 1, 25, 28),
  (1, 1, 25, 32),
  (1, 1, 26, 28),
  (1, 1, 26, 32),
  (1, 17, 0, 3),
  (1, 17, 0, 4),
  (1, 17, 0, 5),
  (1, 17, 0, 6),
  (1, 17, 0, 7)
]

def keysAtPart11 : Array (Key) := #[
  (1, 17, 0, 8),
  (1, 17, 0, 12),
  (1, 17, 0, 13),
  (1, 17, 0, 14),
  (1, 17, 0, 15),
  (1, 17, 0, 16),
  (1, 17, 0, 19),
  (1, 17, 0, 20),
  (1, 17, 0, 21),
  (1, 17, 0, 22),
  (1, 17, 0, 23),
  (1, 17, 0, 24),
  (1, 17, 0, 25),
  (1, 17, 0, 26),
  (1, 17, 0, 27),
  (1, 17, 0, 28),
  (1, 17, 0, 29),
  (1, 17, 0, 30),
  (1, 17, 0, 31),
  (1, 17, 0, 32)
]

def keysAtPart12 : Array (Key) := #[
  (1, 17, 0, 33),
  (1, 17, 0, 34),
  (1, 17, 0, 35),
  (1, 17, 3, 4),
  (1, 17, 3, 5),
  (1, 17, 3, 6),
  (1, 17, 3, 7),
  (1, 17, 3, 8),
  (1, 17, 3, 12),
  (1, 17, 3, 13),
  (1, 17, 3, 14),
  (1, 17, 3, 15),
  (1, 17, 3, 16),
  (1, 17, 3, 19),
  (1, 17, 3, 20),
  (1, 17, 3, 21),
  (1, 17, 3, 22),
  (1, 17, 3, 23),
  (1, 17, 3, 24),
  (1, 17, 3, 25)
]

def keysAtPart13 : Array (Key) := #[
  (1, 17, 3, 26),
  (1, 17, 3, 27),
  (1, 17, 3, 28),
  (1, 17, 3, 29),
  (1, 17, 3, 30),
  (1, 17, 3, 31),
  (1, 17, 3, 32),
  (1, 17, 3, 33),
  (1, 17, 3, 34),
  (1, 17, 3, 35),
  (1, 17, 4, 12),
  (1, 17, 4, 13),
  (1, 17, 4, 14),
  (1, 17, 4, 15),
  (1, 17, 4, 16),
  (1, 17, 4, 19),
  (1, 17, 4, 20),
  (1, 17, 4, 21),
  (1, 17, 4, 22),
  (1, 17, 4, 23)
]

def keysAtPart14 : Array (Key) := #[
  (1, 17, 4, 24),
  (1, 17, 4, 25),
  (1, 17, 4, 26),
  (1, 17, 4, 27),
  (1, 17, 4, 28),
  (1, 17, 4, 29),
  (1, 17, 4, 30),
  (1, 17, 4, 31),
  (1, 17, 4, 32),
  (1, 17, 4, 33),
  (1, 17, 4, 34),
  (1, 17, 4, 35),
  (1, 17, 5, 14),
  (1, 17, 5, 15),
  (1, 17, 5, 16),
  (1, 17, 6, 14),
  (1, 17, 6, 15),
  (1, 17, 6, 16),
  (1, 17, 6, 19),
  (1, 17, 7, 14)
]

def keysAtPart15 : Array (Key) := #[
  (1, 17, 7, 15),
  (1, 17, 7, 16),
  (1, 17, 7, 19),
  (1, 17, 8, 14),
  (1, 17, 8, 15),
  (1, 17, 8, 16),
  (1, 17, 8, 19),
  (1, 17, 9, 14),
  (1, 17, 9, 15),
  (1, 17, 9, 16),
  (1, 17, 9, 19),
  (1, 17, 10, 14),
  (1, 17, 10, 15),
  (1, 17, 10, 16),
  (1, 17, 10, 19),
  (1, 17, 11, 14),
  (1, 17, 11, 15),
  (1, 17, 11, 16),
  (1, 17, 11, 19),
  (1, 17, 12, 13)
]

def keysAtPart16 : Array (Key) := #[
  (1, 17, 12, 14),
  (1, 17, 12, 15),
  (1, 17, 12, 16),
  (1, 17, 12, 19),
  (1, 17, 12, 30),
  (1, 17, 12, 31),
  (1, 17, 12, 32),
  (1, 17, 12, 33),
  (1, 17, 12, 34),
  (1, 17, 12, 35),
  (1, 17, 13, 14),
  (1, 17, 13, 16),
  (1, 17, 13, 19),
  (1, 17, 13, 28),
  (1, 17, 13, 30),
  (1, 17, 13, 31),
  (1, 17, 13, 32),
  (1, 17, 13, 33),
  (1, 17, 13, 34),
  (1, 17, 13, 35)
]

def keysAtPart17 : Array (Key) := #[
  (1, 17, 14, 19),
  (1, 17, 14, 20),
  (1, 17, 14, 28),
  (1, 17, 14, 29),
  (1, 17, 14, 30),
  (1, 17, 14, 31),
  (1, 17, 14, 32),
  (1, 17, 14, 33),
  (1, 17, 14, 34),
  (1, 17, 14, 35),
  (1, 17, 15, 19),
  (1, 17, 15, 28),
  (1, 17, 15, 29),
  (1, 17, 15, 30),
  (1, 17, 15, 31),
  (1, 17, 15, 32),
  (1, 17, 15, 33),
  (1, 17, 15, 34),
  (1, 17, 15, 35),
  (1, 17, 16, 19)
]

def keysAtPart18 : Array (Key) := #[
  (1, 17, 16, 20),
  (1, 17, 16, 28),
  (1, 17, 16, 29),
  (1, 17, 16, 30),
  (1, 17, 16, 31),
  (1, 17, 16, 32),
  (1, 17, 16, 33),
  (1, 17, 16, 34),
  (1, 17, 16, 35),
  (1, 17, 19, 20),
  (1, 17, 19, 21),
  (1, 17, 19, 22),
  (1, 17, 19, 23),
  (1, 17, 19, 24),
  (1, 17, 19, 25),
  (1, 17, 19, 26),
  (1, 17, 19, 27),
  (1, 17, 19, 28),
  (1, 17, 19, 29),
  (1, 17, 19, 30)
]

def keysAtPart19 : Array (Key) := #[
  (1, 17, 19, 31),
  (1, 17, 19, 32),
  (1, 17, 19, 33),
  (1, 17, 19, 34),
  (1, 17, 19, 35),
  (1, 17, 20, 28),
  (1, 17, 20, 30),
  (1, 17, 20, 31),
  (1, 17, 20, 32),
  (1, 17, 20, 33),
  (1, 17, 20, 34),
  (1, 17, 20, 35),
  (1, 18, 1, 2),
  (1, 18, 1, 3),
  (1, 18, 1, 4),
  (1, 18, 1, 8),
  (1, 18, 1, 9),
  (1, 18, 1, 10),
  (1, 18, 1, 11),
  (1, 18, 1, 12)
]

def keysAtPart20 : Array (Key) := #[
  (1, 18, 1, 20),
  (1, 18, 1, 21),
  (1, 18, 1, 22),
  (1, 18, 2, 5),
  (1, 18, 2, 13),
  (1, 18, 2, 14),
  (1, 18, 2, 15),
  (1, 18, 2, 16),
  (1, 18, 2, 17),
  (1, 18, 3, 5),
  (1, 18, 3, 13),
  (1, 18, 3, 14),
  (1, 18, 3, 15),
  (1, 18, 3, 16),
  (1, 18, 3, 17),
  (1, 18, 4, 5),
  (1, 18, 4, 13),
  (1, 18, 4, 14),
  (1, 18, 4, 15),
  (1, 18, 4, 16)
]

def keysAtPart21 : Array (Key) := #[
  (1, 18, 4, 17),
  (1, 18, 5, 8),
  (1, 18, 5, 9),
  (1, 18, 5, 10),
  (1, 18, 5, 11),
  (1, 18, 5, 12),
  (1, 18, 5, 20),
  (1, 18, 5, 21),
  (1, 18, 5, 22),
  (1, 18, 8, 13),
  (1, 18, 8, 14),
  (1, 18, 8, 15),
  (1, 18, 8, 16),
  (1, 18, 8, 17),
  (1, 18, 9, 13),
  (1, 18, 9, 14),
  (1, 18, 9, 15),
  (1, 18, 9, 16),
  (1, 18, 9, 17),
  (1, 18, 10, 13)
]

def keysAtPart22 : Array (Key) := #[
  (1, 18, 10, 14),
  (1, 18, 10, 15),
  (1, 18, 10, 16),
  (1, 18, 10, 17),
  (1, 18, 11, 13),
  (1, 18, 11, 14),
  (1, 18, 11, 15),
  (1, 18, 11, 16),
  (1, 18, 11, 17),
  (1, 18, 12, 13),
  (1, 18, 12, 14),
  (1, 18, 12, 15),
  (1, 18, 12, 16),
  (1, 18, 12, 17),
  (1, 18, 13, 20),
  (1, 18, 13, 21),
  (1, 18, 13, 22),
  (1, 18, 14, 20),
  (1, 18, 14, 21),
  (1, 18, 14, 22)
]

def keysAtPart23 : Array (Key) := #[
  (1, 18, 15, 20),
  (1, 18, 15, 21),
  (1, 18, 15, 22),
  (1, 18, 16, 20),
  (1, 18, 16, 21),
  (1, 18, 16, 22),
  (1, 18, 17, 20),
  (1, 18, 17, 21),
  (1, 18, 17, 22),
  (1, 35, 3, 5),
  (1, 35, 3, 6),
  (1, 35, 3, 7),
  (1, 35, 3, 8),
  (1, 35, 3, 9),
  (1, 35, 3, 10),
  (1, 35, 3, 11),
  (1, 35, 3, 13),
  (1, 35, 3, 17),
  (1, 35, 3, 18),
  (1, 35, 3, 19)
]

def keysAtPart24 : Array (Key) := #[
  (1, 35, 4, 7),
  (1, 35, 4, 8),
  (1, 35, 4, 9),
  (1, 35, 4, 10),
  (1, 35, 4, 11),
  (1, 35, 4, 13),
  (1, 35, 4, 17),
  (1, 35, 4, 18),
  (1, 35, 4, 19),
  (1, 35, 5, 7),
  (1, 35, 5, 8),
  (1, 35, 5, 9),
  (1, 35, 5, 10),
  (1, 35, 5, 11),
  (1, 35, 5, 17),
  (1, 35, 5, 18),
  (1, 35, 5, 19),
  (1, 35, 6, 13),
  (1, 35, 6, 17),
  (1, 35, 6, 18)
]

def keysAtPart25 : Array (Key) := #[
  (1, 35, 6, 19),
  (1, 35, 7, 13),
  (1, 35, 7, 17),
  (1, 35, 7, 18),
  (1, 35, 7, 19),
  (1, 35, 8, 13),
  (1, 35, 8, 17),
  (1, 35, 8, 18),
  (1, 35, 8, 19),
  (1, 35, 9, 13),
  (1, 35, 9, 14),
  (1, 35, 9, 15),
  (1, 35, 9, 16),
  (1, 35, 9, 17),
  (1, 35, 9, 18),
  (1, 35, 9, 19),
  (1, 35, 10, 13),
  (1, 35, 10, 14),
  (1, 35, 10, 15),
  (1, 35, 10, 16)
]

def keysAtPart26 : Array (Key) := #[
  (1, 35, 10, 17),
  (1, 35, 10, 18),
  (1, 35, 10, 19),
  (1, 35, 11, 13),
  (1, 35, 11, 14),
  (1, 35, 11, 15),
  (1, 35, 11, 16),
  (1, 35, 11, 17),
  (1, 35, 11, 18),
  (1, 35, 11, 19),
  (1, 35, 13, 17),
  (1, 35, 13, 18),
  (1, 35, 14, 17),
  (1, 35, 14, 18),
  (1, 35, 15, 17),
  (1, 35, 15, 18),
  (1, 35, 16, 17),
  (1, 35, 16, 18),
  (1, 35, 17, 18),
  (1, 35, 17, 19)
]

def keysAtPart27 : Array (Key) := #[
  (1, 35, 18, 19),
  (2, 921595, 0, 0),
  (2, 921571, 0, 0),
  (2, 921483, 0, 0),
  (2, 921147, 0, 0),
  (2, 397307, 0, 0),
  (2, 134667, 0, 0),
  (2, 3587, 0, 0),
  (2, 68585274882, 0, 0),
  (2, 68718960580, 0, 0),
  (2, 4571662109, 0, 0),
  (2, 68599942658, 0, 0),
  (2, 68588408706, 0, 0),
  (2, 68451835901, 0, 0),
  (2, 1072840674, 0, 0),
  (2, 790499, 0, 0),
  (2, 135163, 0, 0),
  (2, 68717514722, 0, 0),
  (2, 68719353796, 0, 0),
  (2, 68718698460, 0, 0)
]

def keysAtPart28 : Array (Key) := #[
  (2, 7872285, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 100 then (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)) else (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else keysAtPart6[i-120]?.getD (3,0,0,0)))) else (if i < 200 then (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0))) else (if i < 240 then (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0)) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))))) else (if i < 420 then (if i < 340 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))) else (if i < 380 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)))) else (if i < 500 then (if i < 460 then (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0)) else (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0))) else (if i < 540 then (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else keysAtPart26[i-520]?.getD (3,0,0,0)) else (if i < 560 then keysAtPart27[i-540]?.getD (3,0,0,0) else keysAtPart28[i-560]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(543, 2526), (469, 2531), (470, 2533), (542, 0)],
  [(471, 2527), (480, 2529), (489, 2531), (544, 0)],
  [(562, 2535), (561, 2536), (472, 2527), (481, 2529), (490, 2531), (544, 0)],
  [(469, 2527), (489, 2535), (490, 2537), (491, 2539), (492, 2541), (493, 2543), (494, 2555), (495, 2557), (496, 2559), (543, 0)],
  [(564, 2531), (479, 2527), (488, 2529), (500, 2533), (504, 2535), (508, 2537), (515, 2539), (522, 2541), (529, 2543), (539, 2555), (540, 2557), (545, 0)],
  [(564, 2531), (474, 2527), (483, 2529), (516, 2547), (517, 2549), (518, 2551), (519, 2553), (520, 2555), (521, 2557), (549, 0)],
  [(564, 2531), (475, 2527), (484, 2529), (523, 2547), (524, 2549), (525, 2551), (526, 2553), (527, 2555), (528, 2557), (549, 0)],
  [(564, 2531), (565, 2559), (566, 2541), (567, 2543), (563, 2538), (473, 2527), (482, 2529), (509, 2547), (510, 2549), (511, 2551), (512, 2553), (549, 0)],
  [(1, 73), (26, 79), (51, 81), (84, 89), (85, 91), (86, 93), (550, 0)],
  [(566, 2541), (567, 2543), (78, 83), (86, 85), (93, 87), (120, 97), (121, 99), (122, 101), (123, 103), (124, 105), (547, 0)],
  [(564, 2531), (51, 85), (52, 87), (53, 89), (54, 91), (55, 93), (56, 95), (57, 97), (558, 0)],
  [(10, 73), (35, 79), (60, 81), (79, 83), (87, 85), (133, 97), (138, 99), (143, 101), (150, 103), (157, 105), (162, 109), (178, 111), (194, 117), (195, 119), (196, 121), (197, 123), (198, 125), (552, 0)],
  [(572, 113), (9, 73), (103, 89), (115, 91), (124, 93), (550, 0)],
  [(572, 113), (77, 83), (92, 87), (98, 89), (112, 99), (113, 101), (114, 103), (551, 0)],
  [(572, 113), (102, 89), (123, 93), (550, 0)],
  [(572, 113), (550, 92), (570, 0)],
  [(573, 105), (574, 91), (575, 103), (576, 88), (76, 83), (100, 99), (101, 101), (552, 0)],
  [(566, 2541), (567, 2543), (572, 113), (573, 105), (577, 72), (0, 83), (2, 87), (3, 89), (6, 99), (7, 101), (8, 103), (547, 0)],
  [(564, 2531), (565, 2559), (566, 2541), (567, 2543), (476, 2527), (485, 2529), (497, 2533), (501, 2535), (505, 2537), (509, 2539), (530, 2555), (531, 2557), (541, 0)],
  [(564, 2531), (572, 113), (579, 2547), (477, 2527), (486, 2529), (532, 2549), (534, 2551), (536, 2553), (558, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(564, 2531), (572, 113), (579, 2547), (26, 85), (27, 87), (28, 89), (29, 91), (30, 93), (31, 95), (32, 97), (33, 109), (34, 111), (36, 115), (37, 117), (38, 119), (39, 121), (40, 123), (41, 125), (42, 127), (43, 129), (44, 131), (45, 133), (46, 135), (47, 137), (48, 139), (49, 141), (50, 143), (580, 2555), (568, 2556), (478, 2527), (487, 2529), (533, 2549), (535, 2551), (537, 2553), (558, 0)],
  [(572, 113), (579, 2547), (581, 79), (478, 2527), (487, 2529), (514, 2539), (533, 2549), (535, 2551), (537, 2553), (569, 85), (571, 81), (578, 0)],
  [(572, 113), (579, 2547), (581, 79), (582, 2557), (569, 85), (568, 2554), (477, 2527), (486, 2529), (513, 2539), (532, 2549), (534, 2551), (536, 2553), (578, 80), (571, 0)],
  [(572, 113), (581, 79), (25, 73), (75, 81), (130, 93), (550, 0)],
  [(572, 113), (581, 79), (20, 73), (129, 93), (550, 0)],
  [(5, 97), (17, 127), (19, 131), (21, 135), (23, 139), (24, 141), (583, 0)],
  [(572, 113), (581, 79), (584, 143), (585, 133), (569, 85), (573, 105), (586, 73), (550, 92), (575, 103), (78, 83), (93, 87), (122, 101), (548, 0)],
  [(584, 143), (587, 80), (57, 97), (67, 127), (69, 131), (70, 133), (71, 135), (73, 139), (74, 141), (583, 0)],
  [(572, 113), (581, 79), (13, 73), (63, 81), (106, 89), (116, 91), (125, 93), (550, 0)],
  [(572, 113), (581, 79), (16, 73), (128, 93), (550, 0)],
  [(572, 113), (581, 79), (589, 119), (590, 125), (569, 85), (550, 92), (573, 105), (575, 103), (78, 83), (93, 87), (122, 101), (126, 121), (127, 123), (548, 0)],
  [(589, 119), (584, 143), (585, 133), (590, 125), (591, 72), (14, 121), (15, 123), (586, 0)],
  [(589, 119), (592, 80), (64, 121), (65, 123), (66, 125), (588, 0)],
  [(581, 79), (3, 73), (53, 81), (76, 83), (84, 85), (99, 97), (100, 99), (101, 101), (102, 103), (103, 105), (106, 119), (107, 121), (108, 123), (109, 125), (552, 0)],
  [(572, 113), (581, 79), (589, 119), (594, 89), (569, 85), (593, 90), (4, 73), (54, 81), (77, 83), (92, 87), (113, 101), (114, 103), (115, 105), (117, 121), (118, 123), (119, 125), (548, 0)],
  [(572, 113), (581, 79), (18, 73), (68, 81), (82, 83), (90, 85), (96, 87), (110, 89), (146, 101), (153, 103), (160, 105), (170, 109), (186, 111), (202, 115), (206, 117), (207, 119), (209, 121), (211, 123), (213, 125), (548, 0)],
  [(572, 113), (581, 79), (596, 129), (595, 136), (22, 73), (72, 81), (83, 83), (91, 85), (97, 87), (111, 89), (147, 101), (154, 103), (161, 105), (208, 119), (210, 121), (212, 123), (214, 125), (548, 0)],
  [(572, 113), (581, 79), (597, 114), (11, 73), (61, 81), (80, 83), (88, 85), (94, 87), (104, 89), (134, 97), (139, 99), (144, 101), (151, 103), (158, 105), (199, 121), (200, 123), (201, 125), (551, 0)],
  [(566, 2541), (567, 2543), (219, 1239), (220, 1241), (224, 1255), (226, 1263), (227, 1265), (228, 1267), (229, 1269), (230, 1271), (231, 1273), (232, 1275), (233, 1277), (234, 1279), (237, 1285), (238, 1287), (239, 1289), (240, 1291), (241, 1293), (242, 1295), (568, 2556), (478, 2527), (514, 2539), (546, 0)],
  [(566, 2541), (567, 2543), (568, 2556), (557, 1230), (478, 2527), (514, 2539), (244, 1235), (245, 1237), (246, 1239), (247, 1241), (259, 1275), (260, 1277), (268, 1293), (546, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(564, 2531), (565, 2559), (579, 2547), (253, 1231), (298, 1237), (302, 1239), (306, 1241), (310, 1243), (314, 1245), (318, 1247), (371, 1269), (374, 1275), (375, 1277), (383, 1293), (568, 2556), (533, 2549), (535, 2551), (537, 2553), (559, 0)],
  [(564, 2531), (566, 2541), (567, 2543), (270, 1249), (271, 1251), (272, 1253), (274, 1257), (275, 1263), (278, 1269), (281, 1275), (282, 1277), (284, 1281), (285, 1283), (290, 1293), (568, 2556), (478, 2527), (487, 2529), (499, 2533), (503, 2535), (507, 2537), (514, 2539), (556, 0)],
  [(224, 1225), (251, 1231), (273, 1233), (293, 1235), (296, 1237), (300, 1239), (304, 1241), (308, 1243), (312, 1245), (316, 1247), (321, 1249), (350, 1263), (351, 1281), (352, 1283), (353, 1285), (354, 1287), (355, 1289), (356, 1291), (357, 1293), (358, 1295), (553, 0)],
  [(294, 1235), (297, 1237), (301, 1239), (305, 1241), (309, 1243), (313, 1245), (317, 1247), (367, 1293), (553, 0)],
  [(603, 1255), (604, 1257), (557, 1252), (292, 1235), (295, 1237), (299, 1239), (303, 1241), (307, 1243), (311, 1245), (315, 1247), (348, 1293), (553, 0)],
  [(603, 1255), (605, 1282), (343, 1253), (362, 1257), (557, 0)],
  [(603, 1255), (249, 1231), (330, 1253), (331, 1257), (338, 1293), (554, 0)],
  [(603, 1255), (607, 1251), (606, 1264), (341, 1253), (360, 1257), (390, 1293), (554, 0)],
  [(564, 2531), (565, 2559), (566, 2541), (567, 2543), (572, 113), (581, 79), (596, 129), (598, 110), (59, 81), (132, 97), (137, 99), (142, 101), (149, 103), (156, 105), (179, 115), (181, 119), (182, 121), (183, 123), (184, 125), (185, 127), (187, 131), (188, 133), (189, 135), (190, 137), (191, 139), (192, 141), (193, 143), (555, 0)],
  [(572, 113), (581, 79), (609, 116), (12, 73), (62, 81), (81, 83), (89, 85), (95, 87), (105, 89), (135, 97), (140, 99), (145, 101), (152, 103), (159, 105), (180, 111), (203, 121), (204, 123), (205, 125), (551, 0)],
  [(564, 2531), (565, 2559), (566, 2541), (567, 2543), (572, 113), (581, 79), (596, 129), (498, 2533), (502, 2535), (506, 2537), (513, 2539), (538, 2557), (610, 108), (58, 81), (131, 97), (136, 99), (141, 101), (148, 103), (155, 105), (163, 115), (164, 117), (165, 119), (166, 121), (167, 123), (168, 125), (169, 127), (171, 131), (172, 133), (173, 135), (174, 137), (175, 139), (176, 141), (177, 143), (555, 0)],
  [(603, 1255), (611, 2555), (215, 1225), (243, 1233), (248, 1249), (249, 1251), (250, 1253), (252, 1257), (253, 1263), (254, 1265), (255, 1267), (256, 1269), (257, 1271), (258, 1273), (261, 1279), (262, 1281), (263, 1283), (264, 1285), (265, 1287), (266, 1289), (267, 1291), (269, 1295), (600, 0)],
  [(611, 2555), (216, 1233), (217, 1235), (218, 1237), (221, 1249), (222, 1251), (223, 1253), (225, 1257), (235, 1281), (236, 1283), (599, 0)],
  [(408, 1301), (414, 1303), (420, 1305), (433, 1313), (438, 1315), (443, 1317), (448, 1319), (453, 1321), (466, 1337), (467, 1339), (468, 1341), (560, 0)],
  [(392, 1301), (393, 1303), (394, 1305), (395, 1313), (396, 1315), (397, 1317), (398, 1319), (399, 1321), (400, 1337), (401, 1339), (402, 1341), (560, 0)],
  [(403, 1301), (409, 1303), (415, 1305), (421, 1313), (422, 1315), (423, 1317), (424, 1319), (425, 1321), (426, 1337), (427, 1339), (428, 1341), (560, 0)],
  [(603, 1255), (612, 1231), (613, 1225), (291, 1233), (329, 1249), (339, 1251), (349, 1253), (368, 1257), (384, 1263), (391, 1265), (557, 0)],
  [(603, 1255), (612, 1231), (613, 1225), (287, 1233), (325, 1249), (335, 1251), (345, 1253), (364, 1257), (380, 1263), (387, 1265), (557, 0)],
  [(612, 1231), (613, 1225), (617, 1295), (618, 1287), (272, 1233), (320, 1249), (330, 1251), (340, 1263), (341, 1265), (342, 1281), (343, 1283), (344, 1285), (346, 1289), (347, 1291), (605, 0)],
  [(603, 1255), (612, 1231), (613, 1225), (619, 1253), (288, 1233), (326, 1249), (336, 1251), (365, 1257), (381, 1263), (388, 1265), (557, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(612, 1231), (613, 1225), (617, 1295), (618, 1287), (620, 1289), (274, 1233), (322, 1249), (359, 1263), (361, 1281), (362, 1283), (363, 1285), (366, 1291), (604, 0)],
  [(613, 1225), (617, 1295), (618, 1287), (620, 1289), (271, 1233), (319, 1249), (332, 1263), (333, 1281), (334, 1285), (337, 1291), (607, 0)],
  [(603, 1255), (612, 1231), (613, 1225), (617, 1295), (618, 1287), (619, 1253), (620, 1289), (621, 1257), (622, 1251), (557, 1264), (385, 1281), (386, 1285), (389, 1291), (608, 0)],
  [(603, 1255), (612, 1231), (613, 1225), (617, 1295), (618, 1287), (619, 1253), (620, 1289), (621, 1257), (623, 1248), (324, 1285), (327, 1291), (328, 1293), (554, 0)],
  [(603, 1255), (611, 2555), (617, 1295), (618, 1287), (620, 1289), (276, 1265), (277, 1267), (279, 1271), (280, 1273), (283, 1279), (286, 1285), (289, 1291), (602, 0)],
  [(611, 2555), (614, 1331), (615, 1299), (616, 1307), (617, 1295), (618, 1287), (620, 1289), (625, 1233), (624, 1262), (323, 1249), (369, 1265), (370, 1267), (372, 1271), (373, 1273), (376, 1279), (377, 1281), (378, 1283), (379, 1285), (382, 1291), (601, 1322), (404, 1301), (410, 1303), (416, 1305), (429, 1313), (434, 1315), (439, 1317), (444, 1319), (449, 1321), (454, 1337), (455, 1339), (456, 1341), (560, 0)],
  [(406, 1301), (412, 1303), (418, 1305), (431, 1313), (436, 1315), (441, 1317), (446, 1319), (451, 1321), (460, 1337), (461, 1339), (462, 1341), (560, 0)],
  [(627, 1327), (405, 1325), (407, 1329), (626, 0)],
  [(628, 1301), (411, 1303), (417, 1305), (430, 1313), (435, 1315), (440, 1317), (445, 1319), (450, 1321), (457, 1337), (458, 1339), (459, 1341), (560, 0)],
  [(627, 1327), (628, 1301), (629, 1325), (626, 1328), (413, 1303), (419, 1305), (432, 1313), (437, 1315), (442, 1317), (447, 1319), (452, 1321), (463, 1337), (464, 1339), (465, 1341), (560, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 601 then (if i < 581 then hintsAtPart0[i-561]?.getD [] else hintsAtPart1[i-581]?.getD []) else (if i < 621 then hintsAtPart2[i-601]?.getD [] else hintsAtPart3[i-621]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (561+i)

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
theorem allSeedsChunk560 : (List.range' 560 1).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 561) : testSeed i = true := by
  have partition : List.range 561 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 1) := by decide +kernel
  have all : (List.range 561).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560]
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
theorem allRupChunk60 : (List.range' 60 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 70) : testRup i = true := by
  have partition : List.range 70 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 10) := by decide +kernel
  have all : (List.range 70).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 561 630 allSeeds
  · intro j lo hi
    have check := allRup (j-561) (by omega)
    have e : 561+(j-561) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31271_aux

theorem PEqualNP.Outside.L_lib_31271 :
    let N : List (List ℕ) := [[1, 3], [2, 17], [0, 20], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [1, 2], [2, 18], [0, 19], [0, 2], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [0, 1]]
    ∀ M : List (List ℕ), M.length = 36 →
      (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 15 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31271_aux.verified M hM
