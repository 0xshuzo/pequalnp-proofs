import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_31283_aux
def base : List (List ℕ) := [[1, 3], [2, 26], [0, 27], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 24], [2, 25], [1, 2], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 1]]
def n : ℕ := 36
def s : ℕ := 16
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
  [73, 81],
  [73, 85],
  [73, 87],
  [73, 89],
  [73, 91],
  [73, 93],
  [73, 95],
  [73, 97],
  [73, 99],
  [73, 101],
  [73, 103],
  [73, 105],
  [73, 117],
  [73, 119],
  [73, 121],
  [73, 123],
  [73, 127],
  [73, 129],
  [73, 131],
  [73, 133]
]

def rowsAtPart1 : Array (List ℕ) := #[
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
  [79, 99],
  [79, 101],
  [79, 103],
  [79, 105],
  [79, 117],
  [79, 119],
  [79, 121],
  [79, 123]
]

def rowsAtPart2 : Array (List ℕ) := #[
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
  [81, 99],
  [81, 101],
  [81, 103],
  [81, 105]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [81, 117],
  [81, 119],
  [81, 121],
  [81, 123],
  [81, 127],
  [81, 129],
  [81, 131],
  [81, 133],
  [81, 135],
  [81, 137],
  [81, 139],
  [81, 141],
  [81, 143],
  [83, 101],
  [83, 103],
  [83, 105],
  [85, 101],
  [85, 103],
  [85, 105],
  [87, 101]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [87, 103],
  [87, 105],
  [89, 101],
  [89, 103],
  [89, 105],
  [91, 101],
  [91, 103],
  [91, 105],
  [93, 101],
  [93, 103],
  [93, 105],
  [95, 101],
  [95, 103],
  [95, 105],
  [97, 101],
  [97, 103],
  [97, 105],
  [101, 103],
  [101, 109],
  [101, 111]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [101, 113],
  [101, 115],
  [101, 117],
  [101, 119],
  [101, 121],
  [101, 123],
  [101, 131],
  [101, 133],
  [101, 135],
  [101, 143],
  [103, 105],
  [103, 109],
  [103, 111],
  [103, 113],
  [103, 115],
  [103, 117],
  [103, 119],
  [103, 121],
  [103, 123],
  [103, 131]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [103, 133],
  [103, 135],
  [103, 143],
  [105, 109],
  [105, 111],
  [105, 113],
  [105, 115],
  [105, 117],
  [105, 119],
  [105, 121],
  [105, 123],
  [105, 131],
  [105, 133],
  [105, 135],
  [105, 143],
  [117, 121],
  [117, 123],
  [117, 143],
  [121, 127],
  [121, 129]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [121, 131],
  [123, 127],
  [123, 129],
  [123, 131],
  [127, 143],
  [129, 143],
  [131, 143],
  [1225, 1229],
  [1225, 1279],
  [1225, 1281],
  [1229, 1231],
  [1229, 1263],
  [1229, 1265],
  [1229, 1267],
  [1229, 1277],
  [1231, 1279],
  [1231, 1281],
  [1233, 1265],
  [1233, 1267],
  [1235, 1265]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [1235, 1267],
  [1237, 1265],
  [1237, 1267],
  [1239, 1265],
  [1239, 1267],
  [1241, 1265],
  [1241, 1267],
  [1243, 1265],
  [1243, 1267],
  [1245, 1265],
  [1245, 1267],
  [1247, 1265],
  [1247, 1267],
  [1263, 1277],
  [1263, 1279],
  [1263, 1281],
  [1265, 1271],
  [1265, 1277],
  [1267, 1271],
  [1267, 1277]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [1269, 1277],
  [1271, 1277],
  [1273, 1277],
  [1275, 1277],
  [1277, 1279],
  [1277, 1281],
  [1277, 1283],
  [1277, 1285],
  [1277, 1287],
  [1277, 1289],
  [1801, 1837],
  [1801, 1855],
  [1801, 1857],
  [1807, 1837],
  [1807, 1855],
  [1807, 1857],
  [1809, 1837],
  [1809, 1855],
  [1809, 1857],
  [1811, 1837]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [1811, 1855],
  [1811, 1857],
  [1813, 1837],
  [1813, 1855],
  [1813, 1857],
  [1815, 1837],
  [1815, 1855],
  [1815, 1857],
  [1817, 1837],
  [1817, 1855],
  [1817, 1857],
  [1819, 1837],
  [1819, 1855],
  [1819, 1857],
  [1821, 1837],
  [1821, 1855],
  [1821, 1857],
  [1823, 1837],
  [1823, 1855],
  [1823, 1857]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [1825, 1837],
  [1825, 1855],
  [1825, 1857],
  [1827, 1837],
  [1827, 1855],
  [1827, 1857],
  [1829, 1837],
  [1829, 1855],
  [1829, 1857],
  [1831, 1837],
  [1831, 1855],
  [1831, 1857],
  [1833, 1837],
  [1833, 1853],
  [1833, 1855],
  [1833, 1857],
  [1835, 1837],
  [1837, 1853],
  [1837, 1859],
  [1837, 1861]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [1837, 1863],
  [1837, 1865],
  [1837, 1867],
  [1837, 1869],
  [1837, 1871],
  [1853, 1855],
  [1853, 1857],
  [2525, 2555],
  [2527, 2541],
  [2527, 2555],
  [2527, 2557],
  [2527, 2559],
  [2527, 2561],
  [2527, 2563],
  [2527, 2565],
  [2527, 2567],
  [2527, 2573],
  [2529, 2555],
  [2529, 2557],
  [2529, 2559]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [2529, 2573],
  [2531, 2555],
  [2531, 2557],
  [2531, 2559],
  [2531, 2573],
  [2533, 2555],
  [2533, 2557],
  [2533, 2559],
  [2535, 2555],
  [2535, 2557],
  [2535, 2559],
  [2537, 2555],
  [2537, 2557],
  [2537, 2559],
  [2539, 2555],
  [2539, 2557],
  [2539, 2559],
  [2541, 2555],
  [2541, 2557],
  [2541, 2559]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [2541, 2573],
  [2543, 2555],
  [2543, 2557],
  [2543, 2559],
  [2545, 2555],
  [2545, 2557],
  [2545, 2559],
  [2547, 2555],
  [2547, 2557],
  [2547, 2559],
  [2549, 2555],
  [2549, 2557],
  [2549, 2559],
  [2551, 2555],
  [2551, 2557],
  [2551, 2559],
  [2553, 2555],
  [2553, 2557],
  [2553, 2559],
  [2555, 2557]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [2555, 2559],
  [2555, 2561],
  [2555, 2563],
  [2555, 2565],
  [2555, 2567],
  [2555, 2573],
  [2557, 2567],
  [2557, 2569],
  [2557, 2571],
  [2557, 2573],
  [2559, 2567],
  [2559, 2569],
  [2559, 2571],
  [2559, 2573],
  [2561, 2573],
  [2563, 2573],
  [2554, 2556, 2558, 2560, 2562, 2564, 2566, 2572],
  [1224, 1230, 1262, 1264, 1266, 1276, 2526, 2556, 2558, 2560, 2562, 2572],
  [2526, 2554, 2556, 2558, 2572],
  [2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2552, 2554, 2566, 2568, 2570, 2572]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 116, 118, 120, 122, 126, 128, 130, 132, 134, 136, 138, 140, 142, 2526, 2528, 2530, 2554, 2556, 2558, 2560, 2562],
  [72, 78, 80, 100, 102, 104, 120, 122, 142],
  [72, 78, 80, 100, 102, 104, 126, 128, 130],
  [72, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 108, 110, 112, 114, 116, 118, 120, 130, 132, 134],
  [1224, 1230, 1232, 1234, 1236, 1238, 1240, 1242, 1244, 1246, 1262, 1270, 1276, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2556, 2558, 2566, 2572],
  [1800, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824, 1826, 1828, 1830, 1832, 1834, 1852, 1854, 1856, 1858, 1860, 1862, 1864, 1866, 1868, 1870],
  [1228, 1276, 1278, 1280, 1836, 1852, 1854, 1856],
  [1228, 1278, 1280, 1836, 1854, 1856],
  [1228, 1262, 1264, 1266, 1268, 1270, 1272, 1274, 1278, 1280, 1282, 1284, 1286, 1288],
  [1800, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824, 1826, 1828, 1830, 1832, 1852, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2552, 2572],
  [1229, 2526, 2556, 2558, 2560, 2562, 2572],
  [1266, 1264, 1262, 1230, 1224, 2526, 2556, 2558, 2560, 2562, 2572],
  [1267, 1262, 1224, 1230, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2556, 2558, 2566, 2572],
  [1262, 1224, 1230, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2556, 2558, 2566, 2572, 2560, 2562],
  [1855, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2552, 2572],
  [1833, 1280, 1228, 1276, 1278],
  [1856, 1852, 1832, 1854, 1228, 1280, 1278],
  [1852, 1832, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2552, 2572, 1228, 1280, 1278],
  [1263, 2524, 2572, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2544, 2546, 2548, 2550, 2552],
  [1279, 1262, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2556, 2558, 2566, 2572, 2560, 2562]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [1281, 1262, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2540, 2542, 2556, 2558, 2566, 2572, 2560, 2562],
  [1853, 1228, 1280, 1278],
  [2556, 2558, 2572, 2566, 2560, 2562, 2564],
  [2557],
  [2541],
  [2554, 2526, 2572],
  [2555],
  [2572],
  [85, 100, 72, 102, 104, 120, 122, 142],
  [79, 84, 100, 102, 104, 116, 118, 120, 122, 126, 128, 130, 132, 134, 136, 138, 140, 142],
  [100, 102, 104, 116, 118, 120, 122, 126, 128, 130, 132, 134, 136, 138, 140, 142, 72],
  [117],
  [80, 72, 78, 120, 100, 104, 122, 142],
  [81],
  [73, 102, 100, 104, 120, 122, 134, 142],
  [102, 134, 104, 120, 122, 100, 142],
  [103],
  [100, 122, 104, 120, 142],
  [122, 120, 104, 142],
  [123]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [143],
  [104],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else rowsAtPart3[i-60]?.getD [])) else (if i < 120 then (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []) else (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])))) else (if i < 280 then (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD []))) else (if i < 320 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []) else (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 1, 0, 4),
  (1, 1, 0, 6),
  (1, 1, 0, 7),
  (1, 1, 0, 8),
  (1, 1, 0, 9),
  (1, 1, 0, 10),
  (1, 1, 0, 11),
  (1, 1, 0, 12),
  (1, 1, 0, 13),
  (1, 1, 0, 14),
  (1, 1, 0, 15),
  (1, 1, 0, 16),
  (1, 1, 0, 22),
  (1, 1, 0, 23),
  (1, 1, 0, 24),
  (1, 1, 0, 25),
  (1, 1, 0, 27),
  (1, 1, 0, 28),
  (1, 1, 0, 29),
  (1, 1, 0, 30)
]

def keysAtPart1 : Array (Key) := #[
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
  (1, 1, 3, 13),
  (1, 1, 3, 14),
  (1, 1, 3, 15),
  (1, 1, 3, 16),
  (1, 1, 3, 22),
  (1, 1, 3, 23),
  (1, 1, 3, 24),
  (1, 1, 3, 25)
]

def keysAtPart2 : Array (Key) := #[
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
  (1, 1, 4, 13),
  (1, 1, 4, 14),
  (1, 1, 4, 15),
  (1, 1, 4, 16)
]

def keysAtPart3 : Array (Key) := #[
  (1, 1, 4, 22),
  (1, 1, 4, 23),
  (1, 1, 4, 24),
  (1, 1, 4, 25),
  (1, 1, 4, 27),
  (1, 1, 4, 28),
  (1, 1, 4, 29),
  (1, 1, 4, 30),
  (1, 1, 4, 31),
  (1, 1, 4, 32),
  (1, 1, 4, 33),
  (1, 1, 4, 34),
  (1, 1, 4, 35),
  (1, 1, 5, 14),
  (1, 1, 5, 15),
  (1, 1, 5, 16),
  (1, 1, 6, 14),
  (1, 1, 6, 15),
  (1, 1, 6, 16),
  (1, 1, 7, 14)
]

def keysAtPart4 : Array (Key) := #[
  (1, 1, 7, 15),
  (1, 1, 7, 16),
  (1, 1, 8, 14),
  (1, 1, 8, 15),
  (1, 1, 8, 16),
  (1, 1, 9, 14),
  (1, 1, 9, 15),
  (1, 1, 9, 16),
  (1, 1, 10, 14),
  (1, 1, 10, 15),
  (1, 1, 10, 16),
  (1, 1, 11, 14),
  (1, 1, 11, 15),
  (1, 1, 11, 16),
  (1, 1, 12, 14),
  (1, 1, 12, 15),
  (1, 1, 12, 16),
  (1, 1, 14, 15),
  (1, 1, 14, 18),
  (1, 1, 14, 19)
]

def keysAtPart5 : Array (Key) := #[
  (1, 1, 14, 20),
  (1, 1, 14, 21),
  (1, 1, 14, 22),
  (1, 1, 14, 23),
  (1, 1, 14, 24),
  (1, 1, 14, 25),
  (1, 1, 14, 29),
  (1, 1, 14, 30),
  (1, 1, 14, 31),
  (1, 1, 14, 35),
  (1, 1, 15, 16),
  (1, 1, 15, 18),
  (1, 1, 15, 19),
  (1, 1, 15, 20),
  (1, 1, 15, 21),
  (1, 1, 15, 22),
  (1, 1, 15, 23),
  (1, 1, 15, 24),
  (1, 1, 15, 25),
  (1, 1, 15, 29)
]

def keysAtPart6 : Array (Key) := #[
  (1, 1, 15, 30),
  (1, 1, 15, 31),
  (1, 1, 15, 35),
  (1, 1, 16, 18),
  (1, 1, 16, 19),
  (1, 1, 16, 20),
  (1, 1, 16, 21),
  (1, 1, 16, 22),
  (1, 1, 16, 23),
  (1, 1, 16, 24),
  (1, 1, 16, 25),
  (1, 1, 16, 29),
  (1, 1, 16, 30),
  (1, 1, 16, 31),
  (1, 1, 16, 35),
  (1, 1, 22, 24),
  (1, 1, 22, 25),
  (1, 1, 22, 35),
  (1, 1, 24, 27),
  (1, 1, 24, 28)
]

def keysAtPart7 : Array (Key) := #[
  (1, 1, 24, 29),
  (1, 1, 25, 27),
  (1, 1, 25, 28),
  (1, 1, 25, 29),
  (1, 1, 27, 35),
  (1, 1, 28, 35),
  (1, 1, 29, 35),
  (1, 17, 0, 2),
  (1, 17, 0, 27),
  (1, 17, 0, 28),
  (1, 17, 2, 3),
  (1, 17, 2, 19),
  (1, 17, 2, 20),
  (1, 17, 2, 21),
  (1, 17, 2, 26),
  (1, 17, 3, 27),
  (1, 17, 3, 28),
  (1, 17, 4, 20),
  (1, 17, 4, 21),
  (1, 17, 5, 20)
]

def keysAtPart8 : Array (Key) := #[
  (1, 17, 5, 21),
  (1, 17, 6, 20),
  (1, 17, 6, 21),
  (1, 17, 7, 20),
  (1, 17, 7, 21),
  (1, 17, 8, 20),
  (1, 17, 8, 21),
  (1, 17, 9, 20),
  (1, 17, 9, 21),
  (1, 17, 10, 20),
  (1, 17, 10, 21),
  (1, 17, 11, 20),
  (1, 17, 11, 21),
  (1, 17, 19, 26),
  (1, 17, 19, 27),
  (1, 17, 19, 28),
  (1, 17, 20, 23),
  (1, 17, 20, 26),
  (1, 17, 21, 23),
  (1, 17, 21, 26)
]

def keysAtPart9 : Array (Key) := #[
  (1, 17, 22, 26),
  (1, 17, 23, 26),
  (1, 17, 24, 26),
  (1, 17, 25, 26),
  (1, 17, 26, 27),
  (1, 17, 26, 28),
  (1, 17, 26, 29),
  (1, 17, 26, 30),
  (1, 17, 26, 31),
  (1, 17, 26, 32),
  (1, 25, 0, 18),
  (1, 25, 0, 27),
  (1, 25, 0, 28),
  (1, 25, 3, 18),
  (1, 25, 3, 27),
  (1, 25, 3, 28),
  (1, 25, 4, 18),
  (1, 25, 4, 27),
  (1, 25, 4, 28),
  (1, 25, 5, 18)
]

def keysAtPart10 : Array (Key) := #[
  (1, 25, 5, 27),
  (1, 25, 5, 28),
  (1, 25, 6, 18),
  (1, 25, 6, 27),
  (1, 25, 6, 28),
  (1, 25, 7, 18),
  (1, 25, 7, 27),
  (1, 25, 7, 28),
  (1, 25, 8, 18),
  (1, 25, 8, 27),
  (1, 25, 8, 28),
  (1, 25, 9, 18),
  (1, 25, 9, 27),
  (1, 25, 9, 28),
  (1, 25, 10, 18),
  (1, 25, 10, 27),
  (1, 25, 10, 28),
  (1, 25, 11, 18),
  (1, 25, 11, 27),
  (1, 25, 11, 28)
]

def keysAtPart11 : Array (Key) := #[
  (1, 25, 12, 18),
  (1, 25, 12, 27),
  (1, 25, 12, 28),
  (1, 25, 13, 18),
  (1, 25, 13, 27),
  (1, 25, 13, 28),
  (1, 25, 14, 18),
  (1, 25, 14, 27),
  (1, 25, 14, 28),
  (1, 25, 15, 18),
  (1, 25, 15, 27),
  (1, 25, 15, 28),
  (1, 25, 16, 18),
  (1, 25, 16, 26),
  (1, 25, 16, 27),
  (1, 25, 16, 28),
  (1, 25, 17, 18),
  (1, 25, 18, 26),
  (1, 25, 18, 29),
  (1, 25, 18, 30)
]

def keysAtPart12 : Array (Key) := #[
  (1, 25, 18, 31),
  (1, 25, 18, 32),
  (1, 25, 18, 33),
  (1, 25, 18, 34),
  (1, 25, 18, 35),
  (1, 25, 26, 27),
  (1, 25, 26, 28),
  (1, 35, 2, 17),
  (1, 35, 3, 10),
  (1, 35, 3, 17),
  (1, 35, 3, 18),
  (1, 35, 3, 19),
  (1, 35, 3, 20),
  (1, 35, 3, 21),
  (1, 35, 3, 22),
  (1, 35, 3, 23),
  (1, 35, 3, 26),
  (1, 35, 4, 17),
  (1, 35, 4, 18),
  (1, 35, 4, 19)
]

def keysAtPart13 : Array (Key) := #[
  (1, 35, 4, 26),
  (1, 35, 5, 17),
  (1, 35, 5, 18),
  (1, 35, 5, 19),
  (1, 35, 5, 26),
  (1, 35, 6, 17),
  (1, 35, 6, 18),
  (1, 35, 6, 19),
  (1, 35, 7, 17),
  (1, 35, 7, 18),
  (1, 35, 7, 19),
  (1, 35, 8, 17),
  (1, 35, 8, 18),
  (1, 35, 8, 19),
  (1, 35, 9, 17),
  (1, 35, 9, 18),
  (1, 35, 9, 19),
  (1, 35, 10, 17),
  (1, 35, 10, 18),
  (1, 35, 10, 19)
]

def keysAtPart14 : Array (Key) := #[
  (1, 35, 10, 26),
  (1, 35, 11, 17),
  (1, 35, 11, 18),
  (1, 35, 11, 19),
  (1, 35, 12, 17),
  (1, 35, 12, 18),
  (1, 35, 12, 19),
  (1, 35, 13, 17),
  (1, 35, 13, 18),
  (1, 35, 13, 19),
  (1, 35, 14, 17),
  (1, 35, 14, 18),
  (1, 35, 14, 19),
  (1, 35, 15, 17),
  (1, 35, 15, 18),
  (1, 35, 15, 19),
  (1, 35, 16, 17),
  (1, 35, 16, 18),
  (1, 35, 16, 19),
  (1, 35, 17, 18)
]

def keysAtPart15 : Array (Key) := #[
  (1, 35, 17, 19),
  (1, 35, 17, 20),
  (1, 35, 17, 21),
  (1, 35, 17, 22),
  (1, 35, 17, 23),
  (1, 35, 17, 26),
  (1, 35, 18, 23),
  (1, 35, 18, 24),
  (1, 35, 18, 25),
  (1, 35, 18, 26),
  (1, 35, 19, 23),
  (1, 35, 19, 24),
  (1, 35, 19, 25),
  (1, 35, 19, 26),
  (1, 35, 20, 26),
  (1, 35, 21, 26),
  (2, 68635721724, 0, 0),
  (2, 68648435700, 0, 0),
  (2, 68651450356, 0, 0),
  (2, 126091259, 0, 0)
]

def keysAtPart16 : Array (Key) := #[
  (2, 68715413444, 0, 0),
  (2, 34477293597, 0, 0),
  (2, 1006747677, 0, 0),
  (2, 64860971010, 0, 0),
  (2, 68643188740, 0, 0),
  (2, 68652630015, 0, 0),
  (2, 68249452537, 0, 0),
  (2, 68316561401, 0, 0),
  (2, 60196913145, 0, 0),
  (2, 67239935, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 160 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0)))) else (if i < 240 then (if i < 200 then (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else keysAtPart9[i-180]?.getD (3,0,0,0)) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))) else (if i < 280 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(147, 1225), (150, 1231), (151, 1263), (152, 1265), (153, 1267), (154, 1277), (317, 0)],
  [(317, 1276), (330, 1229), (180, 1269), (181, 1271), (182, 1273), (183, 1275), (184, 1279), (185, 1281), (186, 1283), (187, 1285), (188, 1287), (189, 1289), (328, 0)],
  [(158, 1233), (160, 1235), (162, 1237), (164, 1239), (166, 1241), (168, 1243), (170, 1245), (172, 1247), (178, 1271), (179, 1277), (324, 0)],
  [(332, 1267), (331, 1264), (157, 1233), (159, 1235), (161, 1237), (163, 1239), (165, 1241), (167, 1243), (169, 1245), (171, 1247), (176, 1271), (177, 1277), (324, 0)],
  [(191, 1801), (194, 1807), (197, 1809), (200, 1811), (203, 1813), (206, 1815), (209, 1817), (212, 1819), (215, 1821), (218, 1823), (221, 1825), (224, 1827), (227, 1829), (230, 1831), (234, 1833), (245, 1853), (329, 0)],
  [(232, 1837), (233, 1853), (234, 1855), (235, 1857), (326, 0)],
  [(327, 1836), (190, 1801), (193, 1807), (196, 1809), (199, 1811), (202, 1813), (205, 1815), (208, 1817), (211, 1819), (214, 1821), (217, 1823), (220, 1825), (223, 1827), (226, 1829), (229, 1831), (236, 1835), (238, 1859), (239, 1861), (240, 1863), (241, 1865), (242, 1867), (243, 1869), (244, 1871), (325, 0)],
  [(334, 1855), (336, 1856), (192, 1801), (195, 1807), (198, 1809), (201, 1811), (204, 1813), (207, 1815), (210, 1817), (213, 1819), (216, 1821), (219, 1823), (222, 1825), (225, 1827), (228, 1829), (231, 1831), (329, 0)],
  [(151, 1229), (173, 1277), (174, 1279), (175, 1281), (334, 1855), (335, 1833), (337, 1852), (237, 1837), (246, 1857), (327, 0)],
  [(148, 1225), (155, 1231), (333, 0)],
  [(149, 1225), (156, 1231), (333, 0)],
  [(237, 1837), (245, 1855), (246, 1857), (327, 0)],
  [(316, 2554), (247, 2525), (249, 2527), (257, 2529), (261, 2531), (265, 2533), (268, 2535), (271, 2537), (274, 2539), (277, 2541), (281, 2543), (284, 2545), (287, 2547), (290, 2549), (293, 2551), (296, 2553), (330, 1229), (334, 1855), (338, 1263), (339, 1279), (340, 1281), (341, 1853), (337, 1832), (232, 1837), (235, 1857), (327, 0)],
  [(250, 2527), (258, 2529), (262, 2531), (266, 2533), (269, 2535), (272, 2537), (275, 2539), (278, 2541), (282, 2543), (285, 2545), (288, 2547), (291, 2549), (294, 2551), (297, 2553), (299, 2555), (306, 2567), (307, 2569), (308, 2571), (309, 2573), (319, 0)],
  [(343, 2557), (248, 2527), (277, 2555), (279, 2559), (280, 2573), (318, 0)],
  [(343, 2557), (344, 2541), (318, 2558), (259, 2529), (263, 2531), (267, 2533), (270, 2535), (273, 2537), (276, 2539), (283, 2543), (286, 2545), (289, 2547), (292, 2549), (295, 2551), (298, 2553), (310, 2567), (311, 2569), (312, 2571), (319, 0)],
  [(343, 2557), (300, 2559), (301, 2561), (302, 2563), (303, 2565), (304, 2567), (305, 2573), (342, 0)],
  [(343, 2557), (346, 2555), (345, 2526), (251, 2559), (252, 2561), (253, 2563), (254, 2565), (255, 2567), (316, 0)],
  [(25, 79), (49, 81), (321, 0)],
  [(343, 2557), (346, 2555), (347, 2572), (26, 87), (27, 89), (28, 91), (29, 93), (30, 95), (31, 97), (32, 99), (256, 2527), (260, 2529), (264, 2531), (313, 2559), (314, 2561), (315, 2563), (320, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(343, 2557), (346, 2555), (347, 2572), (348, 85), (256, 2527), (260, 2529), (264, 2531), (313, 2559), (314, 2561), (315, 2563), (349, 79), (321, 80), (50, 87), (51, 89), (52, 91), (53, 93), (54, 95), (55, 97), (56, 99), (320, 0)],
  [(12, 73), (36, 79), (60, 81), (102, 101), (115, 103), (127, 105), (135, 121), (136, 123), (137, 143), (321, 0)],
  [(351, 117), (321, 102), (74, 83), (77, 85), (80, 87), (83, 89), (86, 91), (89, 93), (92, 95), (95, 97), (111, 109), (112, 111), (113, 113), (114, 115), (116, 119), (119, 131), (120, 133), (121, 135), (323, 0)],
  [(351, 117), (0, 73), (57, 101), (58, 103), (59, 105), (61, 119), (62, 121), (63, 123), (64, 127), (65, 129), (66, 131), (67, 133), (68, 135), (69, 137), (70, 139), (71, 141), (72, 143), (350, 0)],
  [(343, 2557), (346, 2555), (347, 2572), (351, 117), (1, 85), (2, 87), (3, 89), (4, 91), (5, 93), (6, 95), (7, 97), (8, 99), (13, 119), (16, 127), (17, 129), (18, 131), (19, 133), (21, 137), (22, 139), (23, 141), (256, 2527), (260, 2529), (264, 2531), (313, 2559), (314, 2561), (315, 2563), (320, 0)],
  [(343, 2557), (346, 2555), (347, 2572), (351, 117), (353, 81), (354, 73), (256, 2527), (260, 2529), (264, 2531), (313, 2559), (314, 2561), (315, 2563), (321, 78), (348, 85), (26, 87), (27, 89), (28, 91), (29, 93), (30, 95), (31, 97), (32, 99), (37, 119), (40, 127), (41, 129), (42, 131), (43, 133), (45, 137), (46, 139), (47, 141), (320, 0)],
  [(353, 81), (10, 73), (34, 79), (97, 101), (110, 105), (117, 121), (118, 123), (122, 143), (352, 0)],
  [(353, 81), (356, 103), (355, 134), (20, 73), (44, 79), (321, 0)],
  [(351, 117), (353, 81), (357, 100), (9, 73), (33, 79), (73, 83), (76, 85), (79, 87), (82, 89), (85, 91), (88, 93), (91, 95), (94, 97), (98, 109), (99, 111), (100, 113), (101, 115), (103, 119), (106, 131), (107, 133), (108, 135), (323, 0)],
  [(353, 81), (356, 103), (15, 73), (39, 79), (105, 101), (130, 105), (141, 127), (142, 129), (143, 131), (322, 0)],
  [(353, 81), (356, 103), (24, 73), (48, 79), (109, 101), (134, 105), (144, 127), (145, 129), (146, 131), (322, 0)],
  [(353, 81), (356, 103), (359, 123), (360, 143), (358, 120), (14, 73), (38, 79), (104, 101), (138, 127), (139, 129), (140, 131), (322, 0)],
  [(351, 117), (353, 81), (361, 104), (11, 73), (35, 79), (75, 83), (78, 85), (81, 87), (84, 89), (87, 91), (90, 93), (93, 95), (96, 97), (123, 109), (124, 111), (125, 113), (126, 115), (128, 119), (129, 121), (131, 131), (132, 133), (133, 135), (323, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 350 then hintsAtPart0[i-330]?.getD [] else hintsAtPart1[i-350]?.getD [])

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (330+i)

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
theorem allSeedsChunk320 : (List.range' 320 10).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 330) : testSeed i = true := by
  have partition : List.range 330 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 10) := by decide +kernel
  have all : (List.range 330).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk0 : (List.range' 0 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk12 : (List.range' 12 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk24 : (List.range' 24 9).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 33) : testRup i = true := by
  have partition : List.range 33 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 9) := by decide +kernel
  have all : (List.range 33).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 330 362 allSeeds
  · intro j lo hi
    have check := allRup (j-330) (by omega)
    have e : 330+(j-330) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_31283_aux

theorem PEqualNP.Outside.L_lib_31283 :
    let N : List (List ℕ) := [[1, 3], [2, 26], [0, 27], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [2, 13], [1, 14], [2, 15], [1, 16], [2, 17], [1, 18], [2, 19], [1, 20], [2, 21], [1, 22], [2, 23], [1, 24], [2, 25], [1, 2], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 1]]
    ∀ M : List (List ℕ), M.length = 36 →
      (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 16 ∧ q 0 = 18 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_31283_aux.verified M hM
