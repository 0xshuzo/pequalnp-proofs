import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30680_aux
def base : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [16, 17], [6, 18], [7, 19], [8, 9], [9, 20], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6, 17], [5, 6], [6, 7], [7, 8], [9, 10], [0, 10]]
def n : ℕ := 22
def s : ℕ := 13
def t : ℕ := 16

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
  [309, 313],
  [309, 317],
  [309, 321],
  [309, 331],
  [309, 337],
  [309, 341],
  [309, 343],
  [309, 347],
  [309, 349],
  [309, 351],
  [311, 321],
  [311, 341],
  [311, 347],
  [313, 321],
  [313, 329],
  [313, 333],
  [313, 341],
  [313, 347],
  [313, 349],
  [313, 351]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [315, 321],
  [315, 347],
  [317, 321],
  [317, 329],
  [317, 333],
  [317, 341],
  [317, 347],
  [317, 349],
  [317, 351],
  [319, 321],
  [319, 347],
  [321, 329],
  [321, 331],
  [321, 333],
  [321, 335],
  [321, 337],
  [321, 339],
  [321, 343],
  [321, 345],
  [321, 349]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [321, 351],
  [329, 333],
  [329, 337],
  [329, 339],
  [329, 341],
  [329, 343],
  [329, 347],
  [331, 333],
  [331, 341],
  [331, 343],
  [331, 347],
  [333, 337],
  [333, 341],
  [333, 347],
  [333, 349],
  [333, 351],
  [335, 341],
  [335, 347],
  [337, 341],
  [337, 347]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [337, 349],
  [337, 351],
  [339, 341],
  [339, 347],
  [339, 349],
  [341, 343],
  [341, 349],
  [341, 351],
  [343, 347],
  [343, 349],
  [343, 351],
  [345, 347],
  [347, 349],
  [347, 351],
  [349, 351],
  [397, 399],
  [397, 403],
  [397, 407],
  [397, 411],
  [397, 419]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [397, 423],
  [397, 427],
  [397, 433],
  [399, 401],
  [399, 405],
  [399, 409],
  [399, 411],
  [399, 413],
  [399, 421],
  [399, 425],
  [399, 427],
  [399, 429],
  [399, 435],
  [399, 437],
  [401, 403],
  [401, 407],
  [401, 411],
  [401, 419],
  [401, 423],
  [401, 427]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [401, 433],
  [403, 405],
  [403, 409],
  [403, 413],
  [403, 419],
  [403, 421],
  [403, 425],
  [403, 427],
  [403, 429],
  [403, 435],
  [403, 437],
  [405, 407],
  [405, 411],
  [405, 419],
  [405, 423],
  [405, 427],
  [405, 433],
  [407, 409],
  [407, 413],
  [407, 421]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [407, 425],
  [407, 429],
  [407, 435],
  [407, 437],
  [409, 411],
  [409, 419],
  [409, 423],
  [409, 427],
  [409, 433],
  [411, 413],
  [411, 421],
  [411, 425],
  [411, 429],
  [411, 435],
  [411, 437],
  [413, 419],
  [413, 423],
  [413, 427],
  [413, 433],
  [419, 421]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [419, 423],
  [419, 425],
  [419, 427],
  [419, 429],
  [419, 431],
  [419, 435],
  [419, 437],
  [421, 423],
  [421, 427],
  [421, 433],
  [423, 425],
  [423, 429],
  [423, 435],
  [423, 437],
  [425, 427],
  [425, 433],
  [427, 429],
  [427, 435],
  [427, 437],
  [429, 433]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [433, 435],
  [433, 437],
  [535, 537],
  [535, 541],
  [535, 545],
  [535, 549],
  [535, 555],
  [535, 563],
  [535, 567],
  [535, 569],
  [537, 539],
  [537, 541],
  [537, 543],
  [537, 545],
  [537, 549],
  [537, 551],
  [537, 555],
  [537, 557],
  [537, 559],
  [537, 561]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [537, 563],
  [537, 567],
  [537, 569],
  [539, 541],
  [539, 545],
  [539, 549],
  [539, 555],
  [539, 563],
  [539, 567],
  [539, 569],
  [541, 543],
  [541, 551],
  [541, 555],
  [541, 557],
  [541, 559],
  [541, 563],
  [541, 565],
  [543, 545],
  [543, 549],
  [543, 555]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [543, 563],
  [543, 567],
  [543, 569],
  [545, 551],
  [545, 555],
  [545, 557],
  [545, 559],
  [545, 563],
  [545, 565],
  [549, 551],
  [549, 555],
  [549, 557],
  [549, 559],
  [549, 563],
  [549, 565],
  [551, 557],
  [551, 559],
  [551, 561],
  [551, 567],
  [551, 569]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [555, 557],
  [555, 559],
  [555, 561],
  [555, 567],
  [555, 569],
  [557, 559],
  [557, 563],
  [557, 567],
  [557, 569],
  [559, 563],
  [559, 567],
  [559, 569],
  [561, 563],
  [563, 567],
  [563, 569],
  [565, 567],
  [565, 569],
  [661, 663],
  [661, 673],
  [661, 677]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [661, 681],
  [661, 683],
  [661, 687],
  [661, 695],
  [661, 699],
  [661, 701],
  [663, 671],
  [663, 675],
  [663, 679],
  [663, 685],
  [663, 689],
  [663, 693],
  [663, 697],
  [663, 703],
  [671, 673],
  [671, 677],
  [671, 681],
  [671, 687],
  [671, 695],
  [671, 699]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [671, 701],
  [673, 675],
  [673, 679],
  [673, 685],
  [673, 689],
  [673, 693],
  [673, 697],
  [673, 703],
  [675, 677],
  [675, 681],
  [675, 687],
  [675, 695],
  [675, 699],
  [675, 701],
  [677, 679],
  [677, 685],
  [677, 687],
  [677, 689],
  [677, 697],
  [677, 703]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [679, 681],
  [679, 683],
  [679, 687],
  [679, 695],
  [679, 699],
  [679, 701],
  [681, 685],
  [681, 687],
  [681, 689],
  [681, 695],
  [681, 697],
  [681, 703],
  [683, 689],
  [683, 697],
  [685, 687],
  [685, 695],
  [685, 699],
  [685, 701],
  [687, 689],
  [687, 693]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [687, 697],
  [687, 699],
  [687, 701],
  [687, 703],
  [689, 695],
  [689, 699],
  [689, 701],
  [693, 695],
  [695, 697],
  [695, 699],
  [695, 701],
  [695, 703],
  [697, 699],
  [697, 701],
  [699, 703],
  [701, 703],
  [793, 825],
  [793, 831],
  [795, 825],
  [797, 825]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [797, 831],
  [799, 825],
  [801, 825],
  [801, 831],
  [809, 825],
  [809, 831],
  [811, 825],
  [811, 831],
  [813, 825],
  [815, 825],
  [817, 825],
  [817, 831],
  [819, 825],
  [821, 825],
  [821, 831],
  [823, 825],
  [825, 827],
  [825, 831],
  [825, 833],
  [825, 835]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [827, 831],
  [831, 835],
  [927, 929],
  [927, 933],
  [927, 937],
  [927, 941],
  [927, 947],
  [927, 953],
  [927, 955],
  [927, 957],
  [927, 959],
  [927, 963],
  [927, 965],
  [929, 931],
  [929, 935],
  [929, 939],
  [929, 949],
  [929, 951],
  [929, 955],
  [929, 959]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [929, 961],
  [931, 933],
  [931, 937],
  [931, 939],
  [931, 941],
  [931, 947],
  [931, 953],
  [931, 963],
  [931, 965],
  [933, 935],
  [933, 939],
  [933, 949],
  [933, 951],
  [933, 955],
  [933, 959],
  [933, 961],
  [935, 937],
  [935, 941],
  [935, 947],
  [935, 953]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [935, 963],
  [935, 965],
  [937, 939],
  [937, 949],
  [937, 951],
  [937, 955],
  [937, 959],
  [937, 961],
  [939, 941],
  [939, 947],
  [939, 953],
  [939, 963],
  [939, 965],
  [941, 949],
  [941, 951],
  [941, 955],
  [941, 959],
  [941, 961],
  [947, 949],
  [947, 951]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [947, 955],
  [947, 959],
  [947, 961],
  [949, 951],
  [949, 953],
  [949, 957],
  [949, 959],
  [949, 961],
  [949, 963],
  [949, 965],
  [951, 953],
  [951, 955],
  [951, 957],
  [951, 963],
  [951, 965],
  [953, 955],
  [953, 959],
  [953, 961],
  [955, 959],
  [955, 961]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [955, 963],
  [955, 965],
  [957, 959],
  [957, 961],
  [959, 963],
  [959, 965],
  [961, 963],
  [961, 965],
  [536, 540, 544, 548, 550, 554, 558, 562, 566, 568],
  [662, 672, 676, 680, 682, 686, 694, 698, 700],
  [928, 932, 936, 940, 946, 948, 952, 954, 956, 958, 962, 964],
  [308, 310, 312, 316, 320, 328, 330, 332, 334, 338, 342, 346, 348, 350],
  [308, 312, 316, 320, 332, 336, 338, 340, 342, 346, 350],
  [308, 312, 316, 320, 328, 330, 336, 340, 346, 348, 350],
  [396, 400, 404, 408, 412, 418, 420, 424, 426, 428, 434, 436],
  [308, 320, 328, 332, 340, 346, 348, 350, 534, 536, 538, 542, 550, 554, 556, 558, 562, 564],
  [312, 316, 320, 330, 336, 340, 342, 346, 348, 350, 926, 930, 934, 938, 948, 950, 954, 960],
  [926, 928, 932, 936, 940, 946, 948, 950, 952, 958, 962, 964],
  [536, 540, 544, 548, 556, 558, 560, 566, 568],
  [536, 540, 544, 548, 554, 556, 562, 566, 568]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [396, 398, 400, 404, 408, 412, 418, 420, 424, 428, 434, 436],
  [396, 400, 404, 408, 412, 420, 424, 426, 428, 430, 434, 436],
  [540, 544, 548, 550, 556, 558, 560, 566, 568, 660, 670, 674, 678, 684, 686, 694, 696, 702],
  [926, 928, 932, 936, 940, 946, 948, 952, 954, 956, 962, 964],
  [792, 796, 800, 810, 816, 820, 824, 826, 834],
  [308, 312, 316, 320, 332, 336, 340, 342, 346, 348, 398, 402, 406, 410, 418, 422, 426, 432],
  [928, 932, 936, 940, 946, 952, 956, 958, 962, 964],
  [662, 672, 676, 680, 686, 694, 698, 700],
  [550, 554, 558, 660, 670, 672, 674, 676, 678, 680, 684, 688, 692, 694, 696, 698, 700, 702],
  [540, 544, 548, 550, 554, 558, 562, 566, 568, 660, 670, 674, 678, 684, 688, 692, 696, 702],
  [308, 310, 312, 314, 316, 318, 328, 330, 332, 334, 336, 338, 342, 344, 348, 350, 824, 830],
  [792, 794, 796, 798, 800, 808, 810, 812, 814, 816, 818, 820, 822, 826, 830, 832, 834],
  [551],
  [397, 410, 320, 332, 336, 308, 342, 346, 312, 340, 348, 422, 418, 402, 316, 426, 432],
  [403],
  [340, 348, 316, 320, 336, 308, 346, 312, 422, 406, 342, 398, 418, 410, 426, 432],
  [679],
  [689],
  [558, 684, 680, 672, 674, 676, 670, 660, 692, 694, 696, 698, 700, 702],
  [559]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [568, 548, 536, 540, 544, 566, 554, 556],
  [687, 670, 680, 676, 674, 672, 692, 694, 696, 698, 700],
  [670, 674, 680, 676, 672, 692, 694, 696, 698, 700],
  [671, 680, 672, 676, 694, 698, 700],
  [663, 680, 676, 672, 694, 698, 700],
  [680, 676, 672, 694, 698, 700],
  [427],
  [423],
  [413, 346, 320, 336, 308, 316, 312, 340, 348, 342, 398, 418, 410],
  [407, 412, 418, 398, 400, 396, 420],
  [346, 340, 418, 398, 400, 420, 348, 320, 336, 308, 316, 312, 396, 342, 410],
  [697],
  [400, 420, 418, 398, 412, 396, 340, 346, 348, 320, 336, 308, 316, 312, 342],
  [401, 320, 348, 336, 308, 316, 312, 340, 346, 342],
  [432, 398, 346, 410, 348, 320, 336, 308, 316, 312, 418, 342, 340, 332],
  [398, 418, 346, 410, 348, 320, 336, 308, 316, 312, 342, 340, 332],
  [418, 410, 346, 348, 320, 336, 308, 316, 312, 342, 340, 332],
  [419],
  [699, 560, 548, 568, 556, 544, 566, 540],
  [673, 554, 540, 562, 548, 544, 566, 568]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [695, 562, 568, 540, 548, 544, 566, 554],
  [661],
  [681, 568, 548, 556, 544, 566, 540, 560],
  [701, 568, 548, 556, 544, 566, 540, 560],
  [537, 694, 674, 670],
  [351, 332, 348, 320, 308, 346, 410],
  [316, 336, 308, 330, 332, 320, 346, 348, 342, 410, 312],
  [539],
  [569, 554, 348, 320, 308, 332, 340, 350, 328, 536, 346, 562],
  [543],
  [567, 328, 348, 320, 308, 340, 332, 350, 536, 554, 346, 562],
  [535],
  [329, 350, 346, 320, 340, 308, 332],
  [541, 350, 348, 308, 340, 320, 332, 536, 554, 346, 562],
  [565, 540, 562, 554, 568, 566, 536],
  [350, 332, 562, 554, 568, 566, 346, 348, 308, 340, 320, 536],
  [332, 320, 348, 308, 340, 346, 562, 554, 568, 566, 536],
  [320, 308, 346, 348, 340, 562, 554, 568, 566, 536],
  [411],
  [548, 544, 554, 536, 568, 566, 540]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [824, 792, 800, 834, 312, 314, 316, 318, 328, 330, 332, 334, 336, 338, 310, 344, 348, 342, 308, 350],
  [809, 350, 308, 312, 314, 316, 318, 328, 330, 332, 334, 336, 338, 310, 344, 348, 342],
  [824, 312, 314, 316, 318, 328, 330, 332, 334, 336, 338, 310, 344, 348, 342, 308, 350],
  [568, 566, 536, 554, 320, 350, 346, 348, 308, 340, 332],
  [569, 554, 348, 308, 332, 340, 350, 328, 536, 346, 320],
  [554, 340, 328, 308, 348, 332, 350, 536, 320, 346],
  [955, 932, 936, 940, 946, 948, 950, 952, 958, 926, 964],
  [932, 938, 940, 946, 948, 952, 958, 964, 320, 350, 348, 336, 340, 342, 312, 330, 346, 316, 926, 934, 950, 936, 960],
  [342, 312, 350, 346, 340, 320, 316, 336, 926, 938, 348, 930, 934, 948, 950, 954, 960],
  [312, 316, 350, 320, 340, 348, 346, 336, 926, 938, 930, 934, 948, 950, 954, 960],
  [555],
  [537],
  [313],
  [333, 336, 348, 320, 340, 346, 316, 308, 350],
  [332, 308, 350, 320, 340, 346, 348],
  [308, 340, 320, 348, 346, 350],
  [953, 930, 348, 320, 340, 346, 926, 934, 948, 950, 954, 350],
  [929, 950, 348, 340, 346, 926, 948, 350, 320],
  [965, 934, 348, 320, 340, 346, 350, 926, 948, 950, 954],
  [347]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [959],
  [308, 320, 348, 350],
  [321],
  [350, 308],
  [308],
  [941],
  [961],
  [936, 932, 948, 950, 952, 946, 926, 964],
  [937],
  [930, 934, 950, 926, 954, 948],
  [934, 950, 948, 926, 954],
  [950, 926, 948, 954],
  [951],
  [948, 954],
  [949],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 260 then (if i < 120 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 80 then rowsAtPart3[i-60]?.getD [] else (if i < 100 then rowsAtPart4[i-80]?.getD [] else rowsAtPart5[i-100]?.getD []))) else (if i < 180 then (if i < 140 then rowsAtPart6[i-120]?.getD [] else (if i < 160 then rowsAtPart7[i-140]?.getD [] else rowsAtPart8[i-160]?.getD [])) else (if i < 220 then (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD []) else (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD [])))) else (if i < 400 then (if i < 320 then (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD [])) else (if i < 360 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD []) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else rowsAtPart19[i-380]?.getD []))) else (if i < 460 then (if i < 420 then rowsAtPart20[i-400]?.getD [] else (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD [])) else (if i < 500 then (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD []) else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 7, 0, 2),
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 11),
  (1, 7, 0, 14),
  (1, 7, 0, 16),
  (1, 7, 0, 17),
  (1, 7, 0, 19),
  (1, 7, 0, 20),
  (1, 7, 0, 21),
  (1, 7, 1, 6),
  (1, 7, 1, 16),
  (1, 7, 1, 19),
  (1, 7, 2, 6),
  (1, 7, 2, 10),
  (1, 7, 2, 12),
  (1, 7, 2, 16),
  (1, 7, 2, 19),
  (1, 7, 2, 20),
  (1, 7, 2, 21)
]

def keysAtPart1 : Array (Key) := #[
  (1, 7, 3, 6),
  (1, 7, 3, 19),
  (1, 7, 4, 6),
  (1, 7, 4, 10),
  (1, 7, 4, 12),
  (1, 7, 4, 16),
  (1, 7, 4, 19),
  (1, 7, 4, 20),
  (1, 7, 4, 21),
  (1, 7, 5, 6),
  (1, 7, 5, 19),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 6, 15),
  (1, 7, 6, 17),
  (1, 7, 6, 18),
  (1, 7, 6, 20)
]

def keysAtPart2 : Array (Key) := #[
  (1, 7, 6, 21),
  (1, 7, 10, 12),
  (1, 7, 10, 14),
  (1, 7, 10, 15),
  (1, 7, 10, 16),
  (1, 7, 10, 17),
  (1, 7, 10, 19),
  (1, 7, 11, 12),
  (1, 7, 11, 16),
  (1, 7, 11, 17),
  (1, 7, 11, 19),
  (1, 7, 12, 14),
  (1, 7, 12, 16),
  (1, 7, 12, 19),
  (1, 7, 12, 20),
  (1, 7, 12, 21),
  (1, 7, 13, 16),
  (1, 7, 13, 19),
  (1, 7, 14, 16),
  (1, 7, 14, 19)
]

def keysAtPart3 : Array (Key) := #[
  (1, 7, 14, 20),
  (1, 7, 14, 21),
  (1, 7, 15, 16),
  (1, 7, 15, 19),
  (1, 7, 15, 20),
  (1, 7, 16, 17),
  (1, 7, 16, 20),
  (1, 7, 16, 21),
  (1, 7, 17, 19),
  (1, 7, 17, 20),
  (1, 7, 17, 21),
  (1, 7, 18, 19),
  (1, 7, 19, 20),
  (1, 7, 19, 21),
  (1, 7, 20, 21),
  (1, 9, 0, 1),
  (1, 9, 0, 3),
  (1, 9, 0, 5),
  (1, 9, 0, 7),
  (1, 9, 0, 11)
]

def keysAtPart4 : Array (Key) := #[
  (1, 9, 0, 13),
  (1, 9, 0, 15),
  (1, 9, 0, 18),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 7),
  (1, 9, 1, 8),
  (1, 9, 1, 12),
  (1, 9, 1, 14),
  (1, 9, 1, 15),
  (1, 9, 1, 16),
  (1, 9, 1, 19),
  (1, 9, 1, 20),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 7),
  (1, 9, 2, 11),
  (1, 9, 2, 13),
  (1, 9, 2, 15)
]

def keysAtPart5 : Array (Key) := #[
  (1, 9, 2, 18),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 11),
  (1, 9, 3, 12),
  (1, 9, 3, 14),
  (1, 9, 3, 15),
  (1, 9, 3, 16),
  (1, 9, 3, 19),
  (1, 9, 3, 20),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 11),
  (1, 9, 4, 13),
  (1, 9, 4, 15),
  (1, 9, 4, 18),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 9, 5, 14),
  (1, 9, 5, 16),
  (1, 9, 5, 19),
  (1, 9, 5, 20),
  (1, 9, 6, 7),
  (1, 9, 6, 11),
  (1, 9, 6, 13),
  (1, 9, 6, 15),
  (1, 9, 6, 18),
  (1, 9, 7, 8),
  (1, 9, 7, 12),
  (1, 9, 7, 14),
  (1, 9, 7, 16),
  (1, 9, 7, 19),
  (1, 9, 7, 20),
  (1, 9, 8, 11),
  (1, 9, 8, 13),
  (1, 9, 8, 15),
  (1, 9, 8, 18),
  (1, 9, 11, 12)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 11, 13),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 11, 16),
  (1, 9, 11, 17),
  (1, 9, 11, 19),
  (1, 9, 11, 20),
  (1, 9, 12, 13),
  (1, 9, 12, 15),
  (1, 9, 12, 18),
  (1, 9, 13, 14),
  (1, 9, 13, 16),
  (1, 9, 13, 19),
  (1, 9, 13, 20),
  (1, 9, 14, 15),
  (1, 9, 14, 18),
  (1, 9, 15, 16),
  (1, 9, 15, 19),
  (1, 9, 15, 20),
  (1, 9, 16, 18)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 18, 19),
  (1, 9, 18, 20),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 13),
  (1, 12, 3, 17),
  (1, 12, 3, 19),
  (1, 12, 3, 20),
  (1, 12, 4, 5),
  (1, 12, 4, 6),
  (1, 12, 4, 7),
  (1, 12, 4, 8),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 15),
  (1, 12, 4, 16)
]

def keysAtPart9 : Array (Key) := #[
  (1, 12, 4, 17),
  (1, 12, 4, 19),
  (1, 12, 4, 20),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 13),
  (1, 12, 5, 17),
  (1, 12, 5, 19),
  (1, 12, 5, 20),
  (1, 12, 6, 7),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15),
  (1, 12, 6, 17),
  (1, 12, 6, 18),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 13)
]

def keysAtPart10 : Array (Key) := #[
  (1, 12, 7, 17),
  (1, 12, 7, 19),
  (1, 12, 7, 20),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 8, 17),
  (1, 12, 8, 18),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 10, 17),
  (1, 12, 10, 18),
  (1, 12, 11, 14),
  (1, 12, 11, 15),
  (1, 12, 11, 16),
  (1, 12, 11, 19),
  (1, 12, 11, 20)
]

def keysAtPart11 : Array (Key) := #[
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 16),
  (1, 12, 13, 19),
  (1, 12, 13, 20),
  (1, 12, 14, 15),
  (1, 12, 14, 17),
  (1, 12, 14, 19),
  (1, 12, 14, 20),
  (1, 12, 15, 17),
  (1, 12, 15, 19),
  (1, 12, 15, 20),
  (1, 12, 16, 17),
  (1, 12, 17, 19),
  (1, 12, 17, 20),
  (1, 12, 18, 19),
  (1, 12, 18, 20),
  (1, 15, 0, 1),
  (1, 15, 0, 6),
  (1, 15, 0, 8)
]

def keysAtPart12 : Array (Key) := #[
  (1, 15, 0, 10),
  (1, 15, 0, 11),
  (1, 15, 0, 13),
  (1, 15, 0, 17),
  (1, 15, 0, 19),
  (1, 15, 0, 20),
  (1, 15, 1, 5),
  (1, 15, 1, 7),
  (1, 15, 1, 9),
  (1, 15, 1, 12),
  (1, 15, 1, 14),
  (1, 15, 1, 16),
  (1, 15, 1, 18),
  (1, 15, 1, 21),
  (1, 15, 5, 6),
  (1, 15, 5, 8),
  (1, 15, 5, 10),
  (1, 15, 5, 13),
  (1, 15, 5, 17),
  (1, 15, 5, 19)
]

def keysAtPart13 : Array (Key) := #[
  (1, 15, 5, 20),
  (1, 15, 6, 7),
  (1, 15, 6, 9),
  (1, 15, 6, 12),
  (1, 15, 6, 14),
  (1, 15, 6, 16),
  (1, 15, 6, 18),
  (1, 15, 6, 21),
  (1, 15, 7, 8),
  (1, 15, 7, 10),
  (1, 15, 7, 13),
  (1, 15, 7, 17),
  (1, 15, 7, 19),
  (1, 15, 7, 20),
  (1, 15, 8, 9),
  (1, 15, 8, 12),
  (1, 15, 8, 13),
  (1, 15, 8, 14),
  (1, 15, 8, 18),
  (1, 15, 8, 21)
]

def keysAtPart14 : Array (Key) := #[
  (1, 15, 9, 10),
  (1, 15, 9, 11),
  (1, 15, 9, 13),
  (1, 15, 9, 17),
  (1, 15, 9, 19),
  (1, 15, 9, 20),
  (1, 15, 10, 12),
  (1, 15, 10, 13),
  (1, 15, 10, 14),
  (1, 15, 10, 17),
  (1, 15, 10, 18),
  (1, 15, 10, 21),
  (1, 15, 11, 14),
  (1, 15, 11, 18),
  (1, 15, 12, 13),
  (1, 15, 12, 17),
  (1, 15, 12, 19),
  (1, 15, 12, 20),
  (1, 15, 13, 14),
  (1, 15, 13, 16)
]

def keysAtPart15 : Array (Key) := #[
  (1, 15, 13, 18),
  (1, 15, 13, 19),
  (1, 15, 13, 20),
  (1, 15, 13, 21),
  (1, 15, 14, 17),
  (1, 15, 14, 19),
  (1, 15, 14, 20),
  (1, 15, 16, 17),
  (1, 15, 17, 18),
  (1, 15, 17, 19),
  (1, 15, 17, 20),
  (1, 15, 17, 21),
  (1, 15, 18, 19),
  (1, 15, 18, 20),
  (1, 15, 19, 21),
  (1, 15, 20, 21),
  (1, 18, 0, 16),
  (1, 18, 0, 19),
  (1, 18, 1, 16),
  (1, 18, 2, 16)
]

def keysAtPart16 : Array (Key) := #[
  (1, 18, 2, 19),
  (1, 18, 3, 16),
  (1, 18, 4, 16),
  (1, 18, 4, 19),
  (1, 18, 8, 16),
  (1, 18, 8, 19),
  (1, 18, 9, 16),
  (1, 18, 9, 19),
  (1, 18, 10, 16),
  (1, 18, 11, 16),
  (1, 18, 12, 16),
  (1, 18, 12, 19),
  (1, 18, 13, 16),
  (1, 18, 14, 16),
  (1, 18, 14, 19),
  (1, 18, 15, 16),
  (1, 18, 16, 17),
  (1, 18, 16, 19),
  (1, 18, 16, 20),
  (1, 18, 16, 21)
]

def keysAtPart17 : Array (Key) := #[
  (1, 18, 17, 19),
  (1, 18, 19, 21),
  (1, 21, 1, 2),
  (1, 21, 1, 4),
  (1, 21, 1, 6),
  (1, 21, 1, 8),
  (1, 21, 1, 11),
  (1, 21, 1, 14),
  (1, 21, 1, 15),
  (1, 21, 1, 16),
  (1, 21, 1, 17),
  (1, 21, 1, 19),
  (1, 21, 1, 20),
  (1, 21, 2, 3),
  (1, 21, 2, 5),
  (1, 21, 2, 7),
  (1, 21, 2, 12),
  (1, 21, 2, 13),
  (1, 21, 2, 15),
  (1, 21, 2, 17)
]

def keysAtPart18 : Array (Key) := #[
  (1, 21, 2, 18),
  (1, 21, 3, 4),
  (1, 21, 3, 6),
  (1, 21, 3, 7),
  (1, 21, 3, 8),
  (1, 21, 3, 11),
  (1, 21, 3, 14),
  (1, 21, 3, 19),
  (1, 21, 3, 20),
  (1, 21, 4, 5),
  (1, 21, 4, 7),
  (1, 21, 4, 12),
  (1, 21, 4, 13),
  (1, 21, 4, 15),
  (1, 21, 4, 17),
  (1, 21, 4, 18),
  (1, 21, 5, 6),
  (1, 21, 5, 8),
  (1, 21, 5, 11),
  (1, 21, 5, 14)
]

def keysAtPart19 : Array (Key) := #[
  (1, 21, 5, 19),
  (1, 21, 5, 20),
  (1, 21, 6, 7),
  (1, 21, 6, 12),
  (1, 21, 6, 13),
  (1, 21, 6, 15),
  (1, 21, 6, 17),
  (1, 21, 6, 18),
  (1, 21, 7, 8),
  (1, 21, 7, 11),
  (1, 21, 7, 14),
  (1, 21, 7, 19),
  (1, 21, 7, 20),
  (1, 21, 8, 12),
  (1, 21, 8, 13),
  (1, 21, 8, 15),
  (1, 21, 8, 17),
  (1, 21, 8, 18),
  (1, 21, 11, 12),
  (1, 21, 11, 13)
]

def keysAtPart20 : Array (Key) := #[
  (1, 21, 11, 15),
  (1, 21, 11, 17),
  (1, 21, 11, 18),
  (1, 21, 12, 13),
  (1, 21, 12, 14),
  (1, 21, 12, 16),
  (1, 21, 12, 17),
  (1, 21, 12, 18),
  (1, 21, 12, 19),
  (1, 21, 12, 20),
  (1, 21, 13, 14),
  (1, 21, 13, 15),
  (1, 21, 13, 16),
  (1, 21, 13, 19),
  (1, 21, 13, 20),
  (1, 21, 14, 15),
  (1, 21, 14, 17),
  (1, 21, 14, 18),
  (1, 21, 15, 17),
  (1, 21, 15, 18)
]

def keysAtPart21 : Array (Key) := #[
  (1, 21, 15, 19),
  (1, 21, 15, 20),
  (1, 21, 16, 17),
  (1, 21, 16, 18),
  (1, 21, 17, 19),
  (1, 21, 17, 20),
  (1, 21, 18, 19),
  (1, 21, 18, 20),
  (2, 1748310, 0, 0),
  (2, 1715546, 0, 0),
  (2, 2368170, 0, 0),
  (2, 3850071, 0, 0),
  (2, 1322154, 0, 0),
  (2, 438442, 0, 0),
  (2, 402090, 0, 0),
  (2, 452798, 0, 0),
  (2, 308395, 0, 0),
  (2, 1736023, 0, 0),
  (2, 2505385, 0, 0),
  (2, 1729878, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 434856, 0, 0),
  (2, 273066, 0, 0),
  (2, 2503353, 0, 0),
  (2, 2499240, 0, 0),
  (2, 1879338, 0, 0),
  (2, 2403498, 0, 0),
  (2, 2405034, 0, 0),
  (2, 1713498, 0, 0),
  (2, 43014, 0, 0),
  (2, 1748294, 0, 0),
  (2, 3604287, 0, 0),
  (2, 3866591, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 340 then (if i < 280 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))) else (if i < 400 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(175, 537), (191, 541), (203, 545), (209, 549), (215, 557), (216, 559), (217, 561), (218, 567), (219, 569), (438, 0)],
  [(75, 399), (77, 407), (445, 0)],
  [(76, 397), (94, 401), (101, 405), (102, 409), (103, 413), (104, 419), (105, 421), (106, 425), (107, 427), (108, 429), (109, 435), (110, 437), (434, 0)],
  [(454, 403), (445, 332), (41, 329), (47, 331), (55, 351), (433, 0)],
  [(248, 663), (262, 673), (274, 677), (280, 681), (281, 683), (282, 687), (283, 695), (284, 699), (285, 701), (429, 0)],
  [(250, 663), (264, 673), (277, 677), (288, 681), (292, 683), (298, 687), (304, 695), (305, 699), (306, 701), (429, 0)],
  [(452, 551), (456, 679), (457, 689), (448, 554), (176, 537), (192, 541), (204, 545), (210, 549), (220, 557), (222, 561), (223, 567), (224, 569), (438, 0)],
  [(178, 537), (194, 541), (206, 545), (212, 549), (221, 555), (225, 557), (229, 563), (230, 567), (231, 569), (439, 0)],
  [(459, 559), (439, 562), (438, 560), (232, 0)],
  [(459, 559), (242, 661), (294, 685), (303, 703), (458, 0)],
  [(459, 559), (461, 687), (447, 662), (237, 661), (249, 685), (253, 703), (458, 0)],
  [(246, 663), (257, 687), (447, 0)],
  [(246, 671), (247, 675), (251, 693), (252, 697), (462, 0)],
  [(463, 671), (464, 663), (447, 686), (270, 675), (299, 693), (300, 697), (461, 0)],
  [(81, 397), (90, 399), (99, 401), (115, 405), (127, 409), (137, 413), (142, 419), (148, 421), (154, 425), (156, 429), (157, 435), (158, 437), (440, 0)],
  [(466, 427), (80, 397), (98, 401), (114, 405), (126, 409), (136, 413), (140, 419), (147, 421), (150, 425), (151, 429), (152, 435), (153, 437), (434, 0)],
  [(466, 427), (467, 423), (118, 407), (138, 433), (455, 0)],
  [(466, 427), (111, 405), (117, 409), (120, 425), (121, 429), (122, 435), (123, 437), (434, 0)],
  [(466, 427), (467, 423), (468, 413), (469, 407), (455, 432), (116, 405), (128, 409), (155, 425), (159, 429), (160, 435), (161, 437), (434, 0)],
  [(252, 663), (266, 673), (278, 677), (290, 681), (293, 683), (300, 687), (308, 695), (312, 699), (313, 701), (429, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(466, 427), (470, 410), (112, 405), (124, 409), (131, 425), (132, 429), (133, 435), (134, 437), (434, 0)],
  [(466, 427), (467, 423), (83, 399), (95, 407), (96, 411), (97, 419), (100, 433), (455, 0)],
  [(454, 403), (466, 427), (467, 423), (468, 413), (473, 401), (445, 406), (453, 397), (119, 421), (469, 0)],
  [(473, 401), (474, 432), (82, 397), (149, 421), (470, 0)],
  [(466, 427), (473, 401), (475, 398), (75, 397), (84, 405), (85, 409), (87, 413), (88, 421), (89, 425), (91, 429), (92, 435), (93, 437), (434, 0)],
  [(466, 427), (79, 397), (97, 401), (113, 405), (125, 409), (135, 413), (139, 421), (141, 425), (143, 429), (144, 431), (145, 435), (146, 437), (441, 0)],
  [(452, 551), (456, 679), (459, 559), (471, 697), (244, 661), (259, 671), (272, 675), (296, 685), (301, 687), (309, 695), (314, 703), (442, 0)],
  [(452, 551), (456, 679), (457, 689), (459, 559), (471, 697), (238, 661), (254, 671), (261, 675), (263, 685), (265, 693), (267, 703), (449, 0)],
  [(452, 551), (456, 679), (457, 689), (459, 559), (471, 697), (243, 661), (258, 671), (271, 675), (295, 685), (307, 693), (311, 703), (449, 0)],
  [(237, 663), (238, 673), (239, 677), (240, 681), (241, 683), (242, 687), (243, 695), (244, 699), (245, 701), (429, 0)],
  [(452, 551), (456, 679), (459, 559), (471, 697), (481, 661), (256, 671), (269, 675), (286, 685), (287, 687), (289, 695), (291, 703), (442, 0)],
  [(452, 551), (456, 679), (459, 559), (471, 697), (481, 661), (260, 671), (273, 675), (297, 685), (302, 687), (310, 695), (315, 703), (442, 0)],
  [(452, 551), (456, 679), (459, 559), (471, 697), (481, 661), (171, 541), (173, 545), (174, 549), (176, 555), (177, 557), (179, 561), (180, 563), (181, 567), (182, 569), (478, 699), (479, 673), (482, 681), (483, 701), (465, 676), (275, 685), (276, 687), (279, 703), (442, 0)],
  [(477, 419), (19, 313), (28, 317), (61, 337), (67, 341), (70, 343), (476, 0)],
  [(477, 419), (485, 351), (476, 340), (11, 311), (44, 329), (56, 335), (62, 339), (431, 0)],
  [(452, 551), (459, 559), (170, 537), (183, 541), (184, 545), (185, 549), (186, 555), (187, 563), (188, 567), (189, 569), (428, 0)],
  [(452, 551), (459, 559), (487, 539), (169, 535), (202, 543), (228, 557), (236, 565), (435, 0)],
  [(452, 551), (459, 559), (172, 537), (190, 541), (197, 545), (198, 549), (199, 555), (200, 563), (201, 567), (202, 569), (428, 0)],
  [(452, 551), (459, 559), (487, 539), (489, 543), (168, 535), (227, 557), (235, 565), (435, 0)],
  [(452, 551), (459, 559), (162, 537), (163, 541), (164, 545), (165, 549), (166, 555), (167, 563), (168, 567), (169, 569), (428, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(14, 313), (23, 317), (42, 337), (43, 339), (45, 343), (432, 0)],
  [(452, 551), (459, 559), (487, 539), (489, 543), (491, 535), (193, 557), (196, 565), (492, 329), (435, 0)],
  [(452, 551), (459, 559), (208, 545), (214, 549), (428, 0)],
  [(452, 551), (459, 559), (487, 539), (489, 543), (491, 535), (492, 329), (493, 541), (494, 565), (435, 556), (205, 545), (211, 549), (428, 0)],
  [(477, 419), (495, 350), (19, 313), (28, 317), (61, 337), (70, 343), (485, 410), (473, 401), (78, 397), (86, 399), (129, 413), (130, 421), (472, 0)],
  [(496, 332), (15, 313), (24, 317), (41, 329), (47, 331), (51, 337), (55, 351), (433, 0)],
  [(466, 427), (477, 419), (78, 397), (96, 401), (112, 405), (124, 409), (129, 413), (130, 421), (131, 425), (132, 429), (133, 435), (134, 437), (434, 0)],
  [(452, 551), (459, 559), (460, 556), (428, 562), (226, 0)],
  [(450, 830), (320, 797), (327, 811), (331, 817), (334, 821), (340, 827), (444, 0)],
  [(324, 825), (325, 831), (450, 0)],
  [(450, 830), (317, 793), (323, 801), (341, 835), (500, 0)],
  [(497, 562), (195, 541), (207, 545), (213, 549), (499, 0)],
  [(234, 563), (488, 0)],
  [(504, 569), (503, 566), (233, 563), (490, 0)],
  [(358, 929), (420, 963), (437, 0)],
  [(506, 955), (436, 930), (353, 929), (367, 963), (437, 0)],
  [(477, 419), (498, 411), (436, 330), (3, 309), (47, 333), (476, 0)],
  [(508, 342), (6, 309), (45, 329), (49, 331), (433, 0)],
  [(459, 559), (176, 537), (192, 541), (204, 545), (210, 549), (220, 557), (222, 561), (223, 567), (224, 569), (438, 0)],
  [(510, 555), (171, 541), (173, 545), (174, 549), (177, 557), (179, 561), (180, 563), (181, 567), (182, 569), (478, 699), (479, 673), (480, 695), (482, 681), (483, 701), (465, 676), (255, 671), (268, 675), (484, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(510, 555), (511, 537), (0, 309), (13, 321), (14, 329), (15, 333), (16, 341), (17, 347), (18, 349), (19, 351), (505, 0)],
  [(512, 313), (41, 329), (47, 331), (433, 0)],
  [(510, 555), (511, 537), (492, 329), (505, 0)],
  [(514, 332), (24, 317), (51, 337), (513, 0)],
  [(512, 313), (390, 939), (417, 961), (515, 308), (1, 317), (4, 337), (509, 0)],
  [(512, 313), (353, 931), (354, 935), (355, 939), (358, 955), (360, 961), (515, 308), (1, 317), (4, 337), (509, 0)],
  [(512, 313), (368, 931), (392, 939), (427, 961), (515, 308), (1, 317), (4, 337), (509, 0)],
  [(512, 313), (7, 309), (12, 311), (21, 315), (26, 317), (30, 319), (46, 329), (50, 331), (53, 333), (57, 335), (59, 337), (63, 339), (68, 343), (71, 345), (72, 349), (73, 351), (501, 809), (502, 824), (316, 793), (318, 795), (319, 797), (321, 799), (322, 801), (326, 811), (328, 813), (329, 815), (330, 817), (332, 819), (333, 821), (335, 823), (336, 827), (337, 831), (338, 833), (339, 835), (451, 0)],
  [(350, 927), (359, 929), (374, 933), (386, 937), (396, 941), (401, 947), (406, 949), (416, 953), (418, 955), (422, 957), (424, 963), (425, 965), (443, 0)],
  [(498, 411), (512, 313), (519, 347), (515, 340), (25, 317), (48, 331), (52, 333), (58, 337), (65, 343), (486, 0)],
  [(512, 313), (2, 309), (10, 311), (20, 315), (22, 317), (29, 319), (31, 329), (32, 331), (33, 333), (34, 335), (35, 337), (36, 339), (37, 343), (38, 345), (39, 349), (40, 351), (501, 809), (502, 824), (316, 793), (318, 795), (319, 797), (321, 799), (322, 801), (326, 811), (328, 813), (329, 815), (330, 817), (332, 819), (333, 821), (335, 823), (336, 827), (337, 831), (338, 833), (339, 835), (451, 0)],
  [(512, 313), (519, 347), (522, 321), (521, 348), (27, 317), (54, 333), (60, 337), (64, 339), (66, 341), (69, 343), (432, 0)],
  [(498, 411), (519, 347), (522, 321), (523, 350), (55, 333), (74, 349), (485, 0)],
  [(512, 313), (519, 347), (522, 321), (524, 308), (345, 927), (364, 931), (377, 935), (388, 939), (393, 949), (394, 951), (395, 955), (397, 961), (1, 317), (3, 331), (4, 337), (5, 341), (6, 343), (8, 349), (9, 351), (436, 0)],
  [(520, 959), (525, 941), (360, 929), (375, 933), (387, 937), (402, 947), (407, 949), (417, 953), (419, 955), (423, 957), (426, 963), (427, 965), (430, 0)],
  [(512, 313), (519, 347), (520, 959), (522, 321), (524, 308), (525, 941), (526, 961), (1, 317), (3, 331), (4, 337), (5, 341), (6, 343), (8, 349), (9, 351), (506, 955), (517, 929), (437, 962), (367, 931), (380, 935), (391, 939), (436, 0)],
  [(512, 313), (519, 347), (522, 321), (524, 308), (526, 961), (344, 927), (362, 931), (376, 935), (382, 939), (383, 949), (384, 951), (385, 955), (1, 317), (3, 331), (4, 337), (5, 341), (6, 343), (8, 349), (9, 351), (436, 0)],
  [(512, 313), (519, 347), (522, 321), (524, 308), (526, 961), (528, 937), (1, 317), (3, 331), (4, 337), (5, 341), (6, 343), (8, 349), (9, 351), (436, 938), (516, 953), (518, 965), (370, 933), (389, 947), (527, 0)],
  [(512, 313), (519, 347), (520, 959), (522, 321), (524, 308), (525, 941), (526, 961), (528, 937), (529, 930), (1, 317), (3, 331), (4, 337), (5, 341), (6, 343), (8, 349), (9, 351), (361, 933), (363, 939), (365, 947), (366, 953), (368, 965), (507, 0)],
  [(528, 937), (530, 934), (369, 933), (378, 947), (379, 953), (381, 965), (527, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(520, 959), (525, 941), (528, 937), (357, 929), (372, 933), (399, 947), (403, 949), (410, 953), (411, 955), (412, 957), (413, 963), (414, 965), (430, 0)],
  [(520, 959), (525, 941), (528, 937), (532, 951), (531, 926), (342, 929), (343, 933), (346, 947), (347, 953), (349, 957), (351, 963), (352, 965), (430, 0)],
  [(520, 959), (525, 941), (528, 937), (356, 929), (371, 933), (398, 947), (404, 953), (405, 957), (408, 963), (409, 965), (446, 0)],
  [(520, 959), (525, 941), (528, 937), (532, 951), (534, 949), (533, 954), (348, 927), (373, 933), (400, 947), (415, 953), (421, 965), (506, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 492 then (if i < 472 then hintsAtPart0[i-452]?.getD [] else hintsAtPart1[i-472]?.getD []) else (if i < 512 then hintsAtPart2[i-492]?.getD [] else (if i < 532 then hintsAtPart3[i-512]?.getD [] else hintsAtPart4[i-532]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (452+i)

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
theorem allSeedsChunk448 : (List.range' 448 4).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 452) : testSeed i = true := by
  have partition : List.range 452 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 4) := by decide +kernel
  have all : (List.range 452).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448]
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
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 84) : testRup i = true := by
  have partition : List.range 84 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) := by decide +kernel
  have all : (List.range 84).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 452 535 allSeeds
  · intro j lo hi
    have check := allRup (j-452) (by omega)
    have e : 452+(j-452) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30680_aux

theorem PEqualNP.Outside.L_lib_30680 :
    let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [16, 17], [6, 18], [7, 19], [8, 9], [9, 20], [10, 21], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6, 17], [5, 6], [6, 7], [7, 8], [9, 10], [0, 10]]
    ∀ M : List (List ℕ), M.length = 22 →
      (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 16 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30680_aux.verified M hM
