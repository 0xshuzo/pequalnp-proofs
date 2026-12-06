import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30666_aux
def base : List (List ℕ) := [[3, 9], [0, 9, 16], [0, 4, 6, 7, 8], [4, 10], [5, 11], [6, 12], [7, 13], [8, 14], [1, 15], [10, 16], [11, 17], [12, 18], [13, 19], [14, 20], [15, 21], [1, 22], [2, 17], [2, 18], [2, 19], [2, 20], [2, 21], [2, 22], [1, 2]]
def n : ℕ := 23
def s : ℕ := 1
def t : ℕ := 2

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
  [323, 325],
  [323, 341],
  [323, 343],
  [323, 345],
  [323, 347],
  [323, 349],
  [323, 353],
  [325, 327],
  [325, 341],
  [325, 343],
  [325, 345],
  [325, 347],
  [325, 349],
  [325, 353],
  [325, 355],
  [325, 357],
  [325, 359],
  [325, 361],
  [325, 363],
  [325, 365]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [325, 367],
  [327, 353],
  [329, 341],
  [329, 343],
  [329, 345],
  [329, 347],
  [329, 349],
  [331, 341],
  [331, 343],
  [331, 345],
  [331, 347],
  [331, 349],
  [333, 341],
  [333, 343],
  [333, 345],
  [333, 347],
  [333, 349],
  [335, 341],
  [335, 343],
  [335, 345]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [335, 347],
  [341, 353],
  [341, 367],
  [343, 349],
  [343, 353],
  [343, 367],
  [345, 349],
  [345, 353],
  [345, 367],
  [347, 349],
  [347, 353],
  [347, 367],
  [349, 353],
  [349, 357],
  [349, 359],
  [349, 361],
  [349, 363],
  [349, 365],
  [349, 367],
  [353, 355]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [353, 357],
  [353, 359],
  [353, 361],
  [353, 363],
  [353, 365],
  [353, 367],
  [369, 387],
  [369, 389],
  [369, 391],
  [369, 393],
  [369, 395],
  [369, 397],
  [369, 403],
  [369, 405],
  [369, 407],
  [369, 409],
  [369, 411],
  [369, 413],
  [375, 387],
  [375, 389]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [375, 391],
  [375, 393],
  [375, 395],
  [375, 397],
  [375, 403],
  [375, 405],
  [375, 407],
  [375, 409],
  [375, 411],
  [375, 413],
  [377, 387],
  [377, 389],
  [377, 391],
  [377, 393],
  [377, 395],
  [377, 397],
  [377, 403],
  [377, 405],
  [377, 407],
  [377, 409]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [377, 411],
  [377, 413],
  [379, 387],
  [379, 389],
  [379, 391],
  [379, 393],
  [379, 395],
  [379, 397],
  [379, 403],
  [379, 405],
  [379, 407],
  [379, 409],
  [379, 411],
  [379, 413],
  [381, 387],
  [381, 389],
  [381, 391],
  [381, 393],
  [381, 395],
  [381, 397]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [381, 403],
  [381, 405],
  [381, 407],
  [381, 409],
  [381, 411],
  [381, 413],
  [383, 387],
  [383, 389],
  [383, 391],
  [383, 393],
  [383, 395],
  [383, 397],
  [383, 403],
  [383, 405],
  [383, 407],
  [383, 409],
  [383, 411],
  [383, 413],
  [389, 397],
  [391, 397]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [393, 397],
  [397, 403],
  [397, 409],
  [397, 411],
  [397, 413],
  [599, 613],
  [601, 603],
  [601, 613],
  [601, 631],
  [601, 633],
  [601, 641],
  [603, 609],
  [603, 611],
  [603, 613],
  [603, 615],
  [603, 617],
  [603, 619],
  [603, 621],
  [603, 623],
  [603, 629]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [603, 631],
  [603, 633],
  [603, 635],
  [603, 637],
  [603, 641],
  [603, 643],
  [605, 613],
  [607, 613],
  [607, 635],
  [607, 637],
  [609, 613],
  [609, 631],
  [609, 633],
  [609, 635],
  [609, 637],
  [609, 641],
  [611, 631],
  [611, 633],
  [611, 635],
  [611, 637]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [611, 641],
  [613, 615],
  [613, 619],
  [613, 621],
  [613, 623],
  [613, 629],
  [613, 633],
  [613, 635],
  [613, 637],
  [613, 641],
  [613, 643],
  [615, 631],
  [615, 633],
  [615, 641],
  [617, 631],
  [617, 633],
  [617, 635],
  [617, 637],
  [617, 641],
  [619, 631]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [619, 633],
  [619, 641],
  [621, 631],
  [621, 633],
  [621, 641],
  [629, 631],
  [629, 633],
  [629, 641],
  [631, 635],
  [631, 637],
  [631, 643],
  [633, 635],
  [633, 637],
  [633, 643],
  [635, 641],
  [637, 641],
  [641, 643],
  [875, 883],
  [875, 885],
  [875, 887]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [875, 899],
  [875, 901],
  [875, 907],
  [875, 909],
  [883, 893],
  [883, 895],
  [883, 897],
  [883, 899],
  [883, 901],
  [883, 903],
  [883, 917],
  [885, 893],
  [885, 895],
  [885, 897],
  [885, 899],
  [885, 901],
  [885, 903],
  [885, 917],
  [887, 893],
  [887, 899]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [887, 901],
  [887, 917],
  [889, 901],
  [893, 899],
  [893, 901],
  [893, 907],
  [893, 909],
  [895, 899],
  [895, 907],
  [895, 909],
  [897, 899],
  [897, 907],
  [897, 909],
  [899, 907],
  [899, 909],
  [899, 911],
  [899, 917],
  [901, 903],
  [901, 907],
  [901, 909]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [901, 917],
  [903, 907],
  [903, 909],
  [907, 917],
  [909, 917],
  [921, 949],
  [927, 949],
  [929, 935],
  [929, 939],
  [929, 941],
  [929, 943],
  [929, 945],
  [929, 949],
  [929, 953],
  [929, 955],
  [929, 957],
  [929, 959],
  [931, 935],
  [931, 939],
  [931, 941]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [931, 943],
  [931, 945],
  [931, 949],
  [931, 953],
  [931, 955],
  [931, 957],
  [931, 959],
  [933, 935],
  [933, 939],
  [933, 941],
  [933, 943],
  [933, 945],
  [933, 949],
  [933, 953],
  [933, 955],
  [933, 957],
  [933, 959],
  [935, 947],
  [935, 949],
  [935, 951]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [935, 965],
  [939, 947],
  [939, 951],
  [939, 965],
  [941, 947],
  [941, 949],
  [941, 951],
  [941, 965],
  [943, 947],
  [943, 949],
  [943, 951],
  [943, 965],
  [945, 947],
  [945, 949],
  [945, 951],
  [945, 965],
  [947, 949],
  [947, 953],
  [947, 955],
  [947, 957]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [947, 959],
  [949, 951],
  [949, 953],
  [949, 955],
  [949, 959],
  [949, 965],
  [951, 953],
  [951, 955],
  [951, 957],
  [951, 959],
  [953, 965],
  [955, 965],
  [957, 965],
  [959, 965],
  [928, 930, 932, 946, 948, 950, 964],
  [386, 388, 390, 392, 394, 396, 402, 404, 406, 408, 410, 412],
  [326, 340, 342, 344, 346, 348, 352, 354, 356, 358, 360, 362, 364, 366],
  [934, 938, 940, 942, 944, 948, 952, 954, 956, 958],
  [882, 884, 892, 898, 900, 906, 908, 916],
  [874, 892, 894, 896, 898, 900, 902, 916]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [602, 612, 614, 616, 618, 620, 622, 628, 630, 632, 634, 636, 640, 642],
  [886, 892, 894, 896, 900, 906, 908, 910, 916],
  [326, 340, 342, 344, 346, 348, 354, 356, 358, 360, 362, 364, 366, 368, 374, 376, 378, 380, 382],
  [368, 374, 376, 378, 380, 382, 396, 410, 412],
  [368, 374, 376, 378, 380, 382, 396],
  [324, 340, 342, 344, 346, 348, 352],
  [600, 610, 612, 614, 616, 618, 620, 628, 634, 636, 642, 920, 926, 928, 930, 944, 946, 952, 954],
  [322, 324, 328, 330, 332, 342, 344, 346, 352, 356, 358, 360, 362, 364, 366, 598, 600, 604, 606, 608, 614, 618, 620, 622, 628, 632, 634, 636, 640, 642],
  [602, 612, 630, 632, 634, 636, 640],
  [602, 606, 608, 610, 612, 616, 630, 632, 640, 882, 884, 886, 888, 892, 902, 906, 908, 916],
  [882, 884, 886, 898, 900, 906, 908],
  [322, 324, 328, 330, 332, 334, 348, 352, 366],
  [935],
  [965],
  [959],
  [951],
  [955],
  [933],
  [943],
  [931]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [941],
  [929],
  [948],
  [893],
  [883],
  [875],
  [885],
  [917],
  [907],
  [898, 900],
  [900],
  [612, 614, 616, 618, 620, 628, 634, 636, 642, 622, 630, 632, 640],
  [391],
  [381],
  [389],
  [383],
  [393],
  [377],
  [409],
  [379]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [403],
  [369],
  [396, 410, 412],
  [411],
  [413],
  [344, 358, 342, 346, 348, 340, 356, 326, 360, 324],
  [345],
  [323],
  [346, 342, 326, 348, 340, 356, 358, 366, 352],
  [325],
  [348, 346, 342, 352, 366],
  [353],
  [347],
  [348, 366],
  [613, 366],
  [609],
  [603, 366],
  [366, 636, 634, 632, 640],
  [367],
  [632, 640, 636]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [633],
  [636, 634],
  [637],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 360 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 7, 0, 1),
  (1, 7, 0, 9),
  (1, 7, 0, 10),
  (1, 7, 0, 11),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 15),
  (1, 7, 1, 2),
  (1, 7, 1, 9),
  (1, 7, 1, 10),
  (1, 7, 1, 11),
  (1, 7, 1, 12),
  (1, 7, 1, 13),
  (1, 7, 1, 15),
  (1, 7, 1, 16),
  (1, 7, 1, 17),
  (1, 7, 1, 18),
  (1, 7, 1, 19),
  (1, 7, 1, 20),
  (1, 7, 1, 21)
]

def keysAtPart1 : Array (Key) := #[
  (1, 7, 1, 22),
  (1, 7, 2, 15),
  (1, 7, 3, 9),
  (1, 7, 3, 10),
  (1, 7, 3, 11),
  (1, 7, 3, 12),
  (1, 7, 3, 13),
  (1, 7, 4, 9),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 5, 9),
  (1, 7, 5, 10),
  (1, 7, 5, 11),
  (1, 7, 5, 12),
  (1, 7, 5, 13),
  (1, 7, 6, 9),
  (1, 7, 6, 10),
  (1, 7, 6, 11)
]

def keysAtPart2 : Array (Key) := #[
  (1, 7, 6, 12),
  (1, 7, 9, 15),
  (1, 7, 9, 22),
  (1, 7, 10, 13),
  (1, 7, 10, 15),
  (1, 7, 10, 22),
  (1, 7, 11, 13),
  (1, 7, 11, 15),
  (1, 7, 11, 22),
  (1, 7, 12, 13),
  (1, 7, 12, 15),
  (1, 7, 12, 22),
  (1, 7, 13, 15),
  (1, 7, 13, 17),
  (1, 7, 13, 18),
  (1, 7, 13, 19),
  (1, 7, 13, 20),
  (1, 7, 13, 21),
  (1, 7, 13, 22),
  (1, 7, 15, 16)
]

def keysAtPart3 : Array (Key) := #[
  (1, 7, 15, 17),
  (1, 7, 15, 18),
  (1, 7, 15, 19),
  (1, 7, 15, 20),
  (1, 7, 15, 21),
  (1, 7, 15, 22),
  (1, 8, 0, 9),
  (1, 8, 0, 10),
  (1, 8, 0, 11),
  (1, 8, 0, 12),
  (1, 8, 0, 13),
  (1, 8, 0, 14),
  (1, 8, 0, 17),
  (1, 8, 0, 18),
  (1, 8, 0, 19),
  (1, 8, 0, 20),
  (1, 8, 0, 21),
  (1, 8, 0, 22),
  (1, 8, 3, 9),
  (1, 8, 3, 10)
]

def keysAtPart4 : Array (Key) := #[
  (1, 8, 3, 11),
  (1, 8, 3, 12),
  (1, 8, 3, 13),
  (1, 8, 3, 14),
  (1, 8, 3, 17),
  (1, 8, 3, 18),
  (1, 8, 3, 19),
  (1, 8, 3, 20),
  (1, 8, 3, 21),
  (1, 8, 3, 22),
  (1, 8, 4, 9),
  (1, 8, 4, 10),
  (1, 8, 4, 11),
  (1, 8, 4, 12),
  (1, 8, 4, 13),
  (1, 8, 4, 14),
  (1, 8, 4, 17),
  (1, 8, 4, 18),
  (1, 8, 4, 19),
  (1, 8, 4, 20)
]

def keysAtPart5 : Array (Key) := #[
  (1, 8, 4, 21),
  (1, 8, 4, 22),
  (1, 8, 5, 9),
  (1, 8, 5, 10),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 14),
  (1, 8, 5, 17),
  (1, 8, 5, 18),
  (1, 8, 5, 19),
  (1, 8, 5, 20),
  (1, 8, 5, 21),
  (1, 8, 5, 22),
  (1, 8, 6, 9),
  (1, 8, 6, 10),
  (1, 8, 6, 11),
  (1, 8, 6, 12),
  (1, 8, 6, 13),
  (1, 8, 6, 14)
]

def keysAtPart6 : Array (Key) := #[
  (1, 8, 6, 17),
  (1, 8, 6, 18),
  (1, 8, 6, 19),
  (1, 8, 6, 20),
  (1, 8, 6, 21),
  (1, 8, 6, 22),
  (1, 8, 7, 9),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 12),
  (1, 8, 7, 13),
  (1, 8, 7, 14),
  (1, 8, 7, 17),
  (1, 8, 7, 18),
  (1, 8, 7, 19),
  (1, 8, 7, 20),
  (1, 8, 7, 21),
  (1, 8, 7, 22),
  (1, 8, 10, 14),
  (1, 8, 11, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 8, 12, 14),
  (1, 8, 14, 17),
  (1, 8, 14, 20),
  (1, 8, 14, 21),
  (1, 8, 14, 22),
  (1, 13, 0, 7),
  (1, 13, 1, 2),
  (1, 13, 1, 7),
  (1, 13, 1, 16),
  (1, 13, 1, 17),
  (1, 13, 1, 21),
  (1, 13, 2, 5),
  (1, 13, 2, 6),
  (1, 13, 2, 7),
  (1, 13, 2, 8),
  (1, 13, 2, 9),
  (1, 13, 2, 10),
  (1, 13, 2, 11),
  (1, 13, 2, 12),
  (1, 13, 2, 15)
]

def keysAtPart8 : Array (Key) := #[
  (1, 13, 2, 16),
  (1, 13, 2, 17),
  (1, 13, 2, 18),
  (1, 13, 2, 19),
  (1, 13, 2, 21),
  (1, 13, 2, 22),
  (1, 13, 3, 7),
  (1, 13, 4, 7),
  (1, 13, 4, 18),
  (1, 13, 4, 19),
  (1, 13, 5, 7),
  (1, 13, 5, 16),
  (1, 13, 5, 17),
  (1, 13, 5, 18),
  (1, 13, 5, 19),
  (1, 13, 5, 21),
  (1, 13, 6, 16),
  (1, 13, 6, 17),
  (1, 13, 6, 18),
  (1, 13, 6, 19)
]

def keysAtPart9 : Array (Key) := #[
  (1, 13, 6, 21),
  (1, 13, 7, 8),
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 12),
  (1, 13, 7, 15),
  (1, 13, 7, 17),
  (1, 13, 7, 18),
  (1, 13, 7, 19),
  (1, 13, 7, 21),
  (1, 13, 7, 22),
  (1, 13, 8, 16),
  (1, 13, 8, 17),
  (1, 13, 8, 21),
  (1, 13, 9, 16),
  (1, 13, 9, 17),
  (1, 13, 9, 18),
  (1, 13, 9, 19),
  (1, 13, 9, 21),
  (1, 13, 10, 16)
]

def keysAtPart10 : Array (Key) := #[
  (1, 13, 10, 17),
  (1, 13, 10, 21),
  (1, 13, 11, 16),
  (1, 13, 11, 17),
  (1, 13, 11, 21),
  (1, 13, 15, 16),
  (1, 13, 15, 17),
  (1, 13, 15, 21),
  (1, 13, 16, 18),
  (1, 13, 16, 19),
  (1, 13, 16, 22),
  (1, 13, 17, 18),
  (1, 13, 17, 19),
  (1, 13, 17, 22),
  (1, 13, 18, 21),
  (1, 13, 19, 21),
  (1, 13, 21, 22),
  (1, 19, 0, 4),
  (1, 19, 0, 5),
  (1, 19, 0, 6)
]

def keysAtPart11 : Array (Key) := #[
  (1, 19, 0, 12),
  (1, 19, 0, 13),
  (1, 19, 0, 16),
  (1, 19, 0, 17),
  (1, 19, 4, 9),
  (1, 19, 4, 10),
  (1, 19, 4, 11),
  (1, 19, 4, 12),
  (1, 19, 4, 13),
  (1, 19, 4, 14),
  (1, 19, 4, 21),
  (1, 19, 5, 9),
  (1, 19, 5, 10),
  (1, 19, 5, 11),
  (1, 19, 5, 12),
  (1, 19, 5, 13),
  (1, 19, 5, 14),
  (1, 19, 5, 21),
  (1, 19, 6, 9),
  (1, 19, 6, 12)
]

def keysAtPart12 : Array (Key) := #[
  (1, 19, 6, 13),
  (1, 19, 6, 21),
  (1, 19, 7, 13),
  (1, 19, 9, 12),
  (1, 19, 9, 13),
  (1, 19, 9, 16),
  (1, 19, 9, 17),
  (1, 19, 10, 12),
  (1, 19, 10, 16),
  (1, 19, 10, 17),
  (1, 19, 11, 12),
  (1, 19, 11, 16),
  (1, 19, 11, 17),
  (1, 19, 12, 16),
  (1, 19, 12, 17),
  (1, 19, 12, 18),
  (1, 19, 12, 21),
  (1, 19, 13, 14),
  (1, 19, 13, 16),
  (1, 19, 13, 17)
]

def keysAtPart13 : Array (Key) := #[
  (1, 19, 13, 21),
  (1, 19, 14, 16),
  (1, 19, 14, 17),
  (1, 19, 16, 21),
  (1, 19, 17, 21),
  (1, 20, 0, 14),
  (1, 20, 3, 14),
  (1, 20, 4, 7),
  (1, 20, 4, 9),
  (1, 20, 4, 10),
  (1, 20, 4, 11),
  (1, 20, 4, 12),
  (1, 20, 4, 14),
  (1, 20, 4, 16),
  (1, 20, 4, 17),
  (1, 20, 4, 18),
  (1, 20, 4, 19),
  (1, 20, 5, 7),
  (1, 20, 5, 9),
  (1, 20, 5, 10)
]

def keysAtPart14 : Array (Key) := #[
  (1, 20, 5, 11),
  (1, 20, 5, 12),
  (1, 20, 5, 14),
  (1, 20, 5, 16),
  (1, 20, 5, 17),
  (1, 20, 5, 18),
  (1, 20, 5, 19),
  (1, 20, 6, 7),
  (1, 20, 6, 9),
  (1, 20, 6, 10),
  (1, 20, 6, 11),
  (1, 20, 6, 12),
  (1, 20, 6, 14),
  (1, 20, 6, 16),
  (1, 20, 6, 17),
  (1, 20, 6, 18),
  (1, 20, 6, 19),
  (1, 20, 7, 13),
  (1, 20, 7, 14),
  (1, 20, 7, 15)
]

def keysAtPart15 : Array (Key) := #[
  (1, 20, 7, 22),
  (1, 20, 9, 13),
  (1, 20, 9, 15),
  (1, 20, 9, 22),
  (1, 20, 10, 13),
  (1, 20, 10, 14),
  (1, 20, 10, 15),
  (1, 20, 10, 22),
  (1, 20, 11, 13),
  (1, 20, 11, 14),
  (1, 20, 11, 15),
  (1, 20, 11, 22),
  (1, 20, 12, 13),
  (1, 20, 12, 14),
  (1, 20, 12, 15),
  (1, 20, 12, 22),
  (1, 20, 13, 14),
  (1, 20, 13, 16),
  (1, 20, 13, 17),
  (1, 20, 13, 18)
]

def keysAtPart16 : Array (Key) := #[
  (1, 20, 13, 19),
  (1, 20, 14, 15),
  (1, 20, 14, 16),
  (1, 20, 14, 17),
  (1, 20, 14, 19),
  (1, 20, 14, 22),
  (1, 20, 15, 16),
  (1, 20, 15, 17),
  (1, 20, 15, 18),
  (1, 20, 15, 19),
  (1, 20, 16, 22),
  (1, 20, 17, 22),
  (1, 20, 18, 22),
  (1, 20, 19, 22),
  (2, 2039691, 0, 0),
  (2, 8322562, 0, 0),
  (2, 251, 0, 0),
  (2, 5284219, 0, 0),
  (2, 5033419, 0, 0),
  (2, 5210618, 0, 0)
]

def keysAtPart17 : Array (Key) := #[
  (2, 8315, 0, 0),
  (2, 4772283, 0, 0),
  (2, 33019, 0, 0),
  (2, 6340859, 0, 0),
  (2, 49403, 0, 0),
  (2, 65282, 0, 0),
  (2, 6082498, 0, 0),
  (2, 8314171, 0, 0),
  (2, 4243323, 0, 0),
  (2, 5029131, 0, 0),
  (2, 7131019, 0, 0),
  (2, 4252027, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(267, 929), (277, 931), (287, 933), (297, 947), (298, 949), (299, 951), (300, 965), (334, 0)],
  [(352, 935), (303, 939), (307, 941), (311, 943), (315, 945), (325, 949), (330, 953), (331, 955), (332, 957), (333, 959), (337, 0)],
  [(353, 965), (276, 929), (286, 931), (296, 933), (320, 947), (324, 949), (329, 951), (334, 0)],
  [(352, 935), (354, 959), (302, 939), (306, 941), (310, 943), (314, 945), (321, 949), (326, 953), (327, 955), (328, 957), (337, 0)],
  [(353, 965), (355, 951), (274, 929), (284, 931), (294, 933), (318, 947), (323, 949), (334, 0)],
  [(352, 935), (354, 959), (356, 955), (288, 939), (289, 941), (290, 943), (291, 945), (292, 949), (293, 953), (295, 957), (337, 0)],
  [(353, 965), (355, 951), (357, 933), (270, 929), (280, 931), (308, 947), (309, 949), (334, 0)],
  [(352, 935), (354, 959), (356, 955), (358, 943), (278, 939), (279, 941), (281, 945), (282, 949), (283, 953), (285, 957), (337, 0)],
  [(353, 965), (355, 951), (357, 933), (359, 931), (269, 929), (304, 947), (305, 949), (334, 0)],
  [(352, 935), (354, 959), (356, 955), (358, 943), (360, 941), (268, 939), (271, 945), (272, 949), (273, 953), (275, 957), (337, 0)],
  [(352, 935), (353, 965), (354, 959), (355, 951), (356, 955), (357, 933), (358, 943), (359, 931), (360, 941), (361, 929), (334, 946), (301, 939), (312, 945), (317, 953), (319, 957), (337, 0)],
  [(224, 883), (231, 885), (238, 887), (243, 899), (244, 901), (245, 907), (246, 909), (350, 0)],
  [(363, 893), (217, 875), (225, 895), (226, 897), (227, 899), (228, 901), (229, 903), (230, 917), (339, 0)],
  [(364, 883), (218, 885), (219, 887), (220, 899), (221, 901), (222, 907), (223, 909), (350, 0)],
  [(363, 893), (365, 875), (232, 895), (233, 897), (234, 899), (235, 901), (236, 903), (237, 917), (339, 0)],
  [(364, 883), (366, 885), (241, 887), (256, 899), (260, 901), (263, 907), (264, 909), (350, 0)],
  [(363, 893), (365, 875), (367, 917), (248, 895), (251, 897), (253, 899), (258, 901), (261, 903), (339, 0)],
  [(363, 893), (364, 883), (365, 875), (366, 885), (367, 917), (368, 907), (338, 908), (249, 895), (252, 897), (262, 903), (339, 0)],
  [(363, 893), (367, 917), (368, 907), (369, 898), (239, 887), (247, 895), (250, 897), (254, 909), (255, 911), (341, 0)],
  [(356, 955), (359, 931), (361, 929), (362, 948), (340, 602), (265, 921), (266, 927), (313, 945), (316, 947), (322, 953), (146, 601), (152, 611), (346, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(68, 369), (80, 375), (92, 377), (104, 379), (116, 381), (128, 383), (139, 397), (344, 0)],
  [(372, 391), (114, 387), (115, 389), (117, 393), (118, 395), (119, 397), (120, 403), (121, 405), (122, 407), (123, 409), (124, 411), (125, 413), (335, 0)],
  [(373, 381), (67, 369), (79, 375), (91, 377), (103, 379), (127, 383), (138, 397), (344, 0)],
  [(372, 391), (374, 389), (126, 387), (129, 393), (130, 395), (131, 397), (132, 403), (133, 405), (134, 407), (135, 409), (136, 411), (137, 413), (335, 0)],
  [(373, 381), (375, 383), (69, 369), (81, 375), (93, 377), (105, 379), (140, 397), (344, 0)],
  [(372, 391), (374, 389), (376, 393), (90, 387), (94, 395), (95, 397), (96, 403), (97, 405), (98, 407), (99, 409), (100, 411), (101, 413), (335, 0)],
  [(373, 381), (375, 383), (377, 377), (75, 369), (87, 375), (111, 379), (142, 397), (344, 0)],
  [(372, 391), (374, 389), (376, 393), (378, 409), (102, 387), (106, 395), (107, 397), (108, 403), (109, 405), (110, 407), (112, 411), (113, 413), (335, 0)],
  [(373, 381), (375, 383), (377, 377), (379, 379), (72, 369), (84, 375), (141, 397), (344, 0)],
  [(372, 391), (374, 389), (376, 393), (378, 409), (380, 403), (66, 387), (70, 395), (71, 397), (73, 405), (74, 407), (76, 411), (77, 413), (335, 0)],
  [(372, 391), (373, 381), (374, 389), (375, 383), (376, 393), (377, 377), (378, 409), (379, 379), (380, 403), (381, 369), (343, 374), (78, 387), (82, 395), (85, 405), (86, 407), (335, 0)],
  [(373, 381), (375, 383), (377, 377), (379, 379), (381, 369), (88, 375), (143, 397), (344, 0)],
  [(373, 381), (375, 383), (377, 377), (379, 379), (381, 369), (89, 375), (144, 397), (344, 0)],
  [(373, 381), (375, 383), (377, 377), (379, 379), (381, 369), (383, 411), (384, 413), (345, 352), (382, 396), (59, 355), (63, 363), (64, 365), (65, 367), (83, 375), (342, 0)],
  [(3, 323), (10, 325), (24, 329), (29, 331), (34, 333), (39, 335), (46, 349), (47, 353), (48, 367), (351, 0)],
  [(386, 345), (0, 325), (1, 341), (2, 343), (4, 347), (5, 349), (6, 353), (345, 0)],
  [(386, 345), (345, 324), (14, 355), (17, 361), (18, 363), (19, 365), (336, 0)],
  [(7, 327), (8, 341), (9, 343), (11, 347), (12, 349), (13, 353), (15, 357), (16, 359), (20, 367), (388, 0)],
  [(386, 345), (387, 323), (389, 325), (345, 340), (22, 329), (27, 331), (32, 333), (37, 335), (351, 0)],
  [(386, 345), (389, 325), (21, 327), (41, 341), (44, 343), (50, 347), (52, 349), (60, 357), (61, 359), (62, 361), (385, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(387, 323), (389, 325), (391, 353), (25, 329), (30, 331), (35, 333), (40, 335), (49, 349), (51, 367), (351, 0)],
  [(387, 323), (389, 325), (391, 353), (392, 347), (390, 342), (23, 329), (28, 331), (33, 333), (38, 335), (351, 0)],
  [(386, 345), (387, 323), (389, 325), (391, 353), (392, 347), (145, 599), (147, 601), (166, 605), (167, 607), (170, 609), (181, 615), (182, 619), (183, 621), (184, 623), (185, 629), (186, 633), (187, 635), (188, 637), (189, 641), (190, 643), (393, 348), (26, 329), (31, 331), (36, 333), (43, 343), (53, 357), (54, 359), (55, 361), (56, 363), (57, 365), (347, 0)],
  [(151, 603), (170, 613), (171, 631), (172, 633), (173, 635), (174, 637), (175, 641), (348, 0)],
  [(153, 613), (154, 615), (155, 617), (156, 619), (157, 621), (158, 623), (159, 629), (160, 631), (161, 633), (162, 635), (163, 637), (164, 641), (165, 643), (371, 0)],
  [(356, 955), (359, 931), (361, 929), (362, 948), (394, 613), (396, 603), (265, 921), (266, 927), (313, 945), (316, 947), (322, 953), (348, 630), (148, 601), (176, 611), (191, 615), (194, 617), (199, 619), (202, 621), (205, 629), (210, 643), (346, 0)],
  [(386, 345), (389, 325), (391, 353), (392, 347), (42, 341), (45, 343), (58, 349), (345, 0)],
  [(363, 893), (364, 883), (366, 885), (367, 917), (368, 907), (370, 900), (395, 609), (398, 367), (240, 887), (242, 889), (257, 903), (259, 909), (394, 613), (396, 603), (397, 634), (168, 607), (178, 611), (196, 617), (208, 631), (349, 0)],
  [(356, 955), (359, 931), (361, 929), (362, 948), (149, 601), (177, 611), (186, 613), (192, 615), (195, 617), (200, 619), (203, 621), (206, 629), (211, 635), (212, 637), (213, 643), (265, 921), (266, 927), (313, 945), (316, 947), (322, 953), (346, 0)],
  [(356, 955), (359, 931), (361, 929), (362, 948), (398, 367), (400, 633), (265, 921), (266, 927), (313, 945), (316, 947), (322, 953), (394, 613), (397, 640), (150, 601), (180, 611), (193, 615), (198, 617), (201, 619), (204, 621), (207, 629), (216, 643), (346, 0)],
  [(363, 893), (364, 883), (366, 885), (367, 917), (368, 907), (370, 900), (395, 609), (400, 633), (163, 603), (169, 607), (179, 611), (188, 613), (197, 617), (209, 631), (215, 641), (240, 887), (242, 889), (257, 903), (259, 909), (349, 0)],
  [(400, 633), (402, 637), (399, 640), (401, 634), (214, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 372 then hintsAtPart0[i-352]?.getD [] else (if i < 392 then hintsAtPart1[i-372]?.getD [] else hintsAtPart2[i-392]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (352+i)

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
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 352) : testSeed i = true := by
  have partition : List.range 352 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) := by decide +kernel
  have all : (List.range 352).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336]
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
theorem allRupChunk48 : (List.range' 48 4).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 52) : testRup i = true := by
  have partition : List.range 52 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 4) := by decide +kernel
  have all : (List.range 52).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 352 403 allSeeds
  · intro j lo hi
    have check := allRup (j-352) (by omega)
    have e : 352+(j-352) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30666_aux

theorem PEqualNP.Outside.L_lib_30666 :
    let N : List (List ℕ) := [[3, 9], [0, 9, 16], [0, 4, 6, 7, 8], [4, 10], [5, 11], [6, 12], [7, 13], [8, 14], [1, 15], [10, 16], [11, 17], [12, 18], [13, 19], [14, 20], [15, 21], [1, 22], [2, 17], [2, 18], [2, 19], [2, 20], [2, 21], [2, 22], [1, 2]]
    ∀ M : List (List ℕ), M.length = 23 →
      (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30666_aux.verified M hM
