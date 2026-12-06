import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30669_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [6, 7], [7, 18], [19, 20], [21, 22], [0, 10], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [7, 8], [8, 9, 20], [8, 9], [9, 10, 22], [9, 10], [0, 1]]
def n : ℕ := 24
def s : ℕ := 2
def t : ℕ := 21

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
  [241, 243],
  [241, 247],
  [241, 249],
  [241, 257],
  [241, 259],
  [241, 261],
  [241, 263],
  [241, 267],
  [241, 269],
  [241, 273],
  [241, 275],
  [241, 277],
  [241, 279],
  [241, 281],
  [241, 283],
  [241, 285],
  [241, 287],
  [243, 245],
  [243, 249],
  [243, 259]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [243, 265],
  [243, 271],
  [245, 257],
  [245, 259],
  [245, 261],
  [245, 263],
  [245, 267],
  [245, 269],
  [245, 277],
  [245, 279],
  [245, 281],
  [245, 283],
  [245, 285],
  [245, 287],
  [247, 259],
  [249, 257],
  [249, 259],
  [249, 261],
  [249, 263],
  [249, 267]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [249, 269],
  [249, 277],
  [249, 279],
  [249, 281],
  [249, 283],
  [249, 285],
  [249, 287],
  [257, 259],
  [257, 271],
  [259, 261],
  [259, 263],
  [259, 265],
  [259, 267],
  [259, 269],
  [259, 271],
  [259, 273],
  [259, 275],
  [259, 277],
  [259, 279],
  [259, 281]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [259, 283],
  [259, 287],
  [261, 265],
  [261, 271],
  [261, 275],
  [263, 265],
  [263, 267],
  [263, 271],
  [265, 267],
  [265, 269],
  [265, 275],
  [265, 277],
  [265, 279],
  [265, 281],
  [265, 283],
  [265, 287],
  [267, 269],
  [267, 271],
  [267, 275],
  [267, 279]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [267, 287],
  [269, 271],
  [269, 281],
  [271, 277],
  [271, 279],
  [271, 281],
  [271, 283],
  [271, 285],
  [271, 287],
  [273, 277],
  [273, 279],
  [273, 283],
  [273, 287],
  [275, 281],
  [279, 281],
  [281, 283],
  [281, 287],
  [387, 399],
  [387, 403],
  [387, 423]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [387, 425],
  [391, 399],
  [391, 403],
  [391, 423],
  [391, 425],
  [395, 399],
  [395, 403],
  [395, 405],
  [395, 423],
  [395, 425],
  [399, 403],
  [399, 405],
  [399, 407],
  [399, 411],
  [399, 417],
  [399, 425],
  [399, 431],
  [403, 405],
  [403, 411],
  [403, 417]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [403, 423],
  [403, 425],
  [403, 431],
  [405, 419],
  [405, 423],
  [405, 425],
  [407, 423],
  [407, 425],
  [411, 423],
  [413, 425],
  [417, 423],
  [419, 425],
  [423, 425],
  [423, 431],
  [425, 431],
  [435, 437],
  [435, 441],
  [435, 445],
  [435, 449],
  [435, 461]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [435, 463],
  [435, 469],
  [435, 477],
  [437, 439],
  [437, 441],
  [437, 443],
  [437, 445],
  [437, 447],
  [437, 449],
  [437, 455],
  [437, 457],
  [437, 459],
  [437, 463],
  [437, 465],
  [437, 469],
  [437, 471],
  [437, 473],
  [437, 475],
  [437, 477],
  [437, 479]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [439, 441],
  [439, 445],
  [439, 449],
  [439, 461],
  [439, 463],
  [439, 469],
  [439, 477],
  [441, 443],
  [441, 447],
  [441, 455],
  [441, 457],
  [441, 459],
  [441, 461],
  [441, 465],
  [441, 471],
  [441, 473],
  [441, 475],
  [441, 477],
  [441, 479],
  [443, 445]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [443, 449],
  [443, 457],
  [443, 461],
  [443, 463],
  [443, 469],
  [443, 477],
  [445, 447],
  [445, 455],
  [445, 457],
  [445, 459],
  [445, 461],
  [445, 465],
  [445, 471],
  [445, 473],
  [445, 475],
  [445, 477],
  [445, 479],
  [447, 449],
  [447, 461],
  [447, 463]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [447, 469],
  [447, 477],
  [449, 455],
  [449, 457],
  [449, 459],
  [449, 461],
  [449, 465],
  [449, 471],
  [449, 473],
  [449, 475],
  [449, 477],
  [449, 479],
  [455, 457],
  [455, 461],
  [455, 463],
  [455, 469],
  [455, 477],
  [457, 461],
  [457, 463],
  [457, 465]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [457, 469],
  [457, 473],
  [457, 475],
  [457, 477],
  [457, 479],
  [459, 461],
  [459, 463],
  [459, 469],
  [459, 477],
  [461, 463],
  [461, 465],
  [461, 469],
  [461, 471],
  [461, 473],
  [461, 475],
  [461, 477],
  [461, 479],
  [463, 465],
  [463, 471],
  [463, 473]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [463, 475],
  [463, 477],
  [463, 479],
  [465, 469],
  [465, 477],
  [467, 477],
  [469, 471],
  [469, 473],
  [469, 475],
  [469, 477],
  [469, 479],
  [471, 477],
  [473, 477],
  [475, 477],
  [477, 479],
  [583, 585],
  [583, 589],
  [583, 593],
  [583, 597],
  [583, 607]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [583, 613],
  [583, 621],
  [583, 623],
  [585, 587],
  [585, 591],
  [585, 595],
  [585, 599],
  [585, 603],
  [585, 605],
  [585, 609],
  [585, 611],
  [585, 615],
  [585, 617],
  [585, 621],
  [585, 623],
  [587, 589],
  [587, 593],
  [587, 597],
  [587, 607],
  [587, 613]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [587, 621],
  [587, 623],
  [589, 591],
  [589, 595],
  [589, 599],
  [589, 603],
  [589, 605],
  [589, 609],
  [589, 611],
  [589, 613],
  [589, 615],
  [589, 617],
  [589, 621],
  [589, 623],
  [591, 593],
  [591, 597],
  [591, 607],
  [591, 613],
  [591, 621],
  [591, 623]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [593, 595],
  [593, 599],
  [593, 603],
  [593, 605],
  [593, 609],
  [593, 611],
  [593, 615],
  [593, 617],
  [595, 597],
  [595, 607],
  [595, 613],
  [595, 621],
  [595, 623],
  [597, 599],
  [597, 603],
  [597, 605],
  [597, 609],
  [597, 611],
  [597, 615],
  [597, 617]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [599, 603],
  [599, 607],
  [599, 613],
  [599, 621],
  [599, 623],
  [603, 605],
  [603, 607],
  [603, 611],
  [603, 613],
  [603, 615],
  [603, 617],
  [603, 621],
  [603, 623],
  [605, 607],
  [605, 613],
  [605, 621],
  [605, 623],
  [607, 609],
  [607, 611],
  [607, 613]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [607, 615],
  [607, 617],
  [607, 621],
  [607, 623],
  [609, 613],
  [609, 621],
  [609, 623],
  [611, 613],
  [611, 621],
  [611, 623],
  [613, 615],
  [613, 617],
  [613, 621],
  [613, 623],
  [615, 621],
  [615, 623],
  [617, 621],
  [617, 623],
  [673, 681],
  [673, 683]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [673, 685],
  [673, 687],
  [673, 689],
  [673, 693],
  [673, 695],
  [673, 697],
  [673, 699],
  [673, 703],
  [673, 705],
  [673, 707],
  [673, 709],
  [673, 713],
  [673, 717],
  [673, 719],
  [681, 683],
  [681, 687],
  [681, 691],
  [681, 695],
  [681, 699],
  [681, 711]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [683, 687],
  [683, 691],
  [683, 695],
  [683, 697],
  [683, 699],
  [683, 703],
  [683, 705],
  [683, 707],
  [683, 711],
  [683, 713],
  [685, 691],
  [687, 691],
  [687, 695],
  [687, 697],
  [687, 699],
  [687, 703],
  [687, 705],
  [687, 707],
  [687, 717],
  [689, 691]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [691, 693],
  [691, 695],
  [691, 697],
  [691, 699],
  [691, 703],
  [691, 705],
  [691, 707],
  [691, 709],
  [691, 713],
  [691, 717],
  [691, 719],
  [695, 697],
  [695, 703],
  [695, 705],
  [695, 713],
  [697, 699],
  [697, 707],
  [697, 711],
  [697, 717],
  [699, 703]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [699, 705],
  [699, 713],
  [703, 707],
  [703, 711],
  [705, 707],
  [705, 711],
  [707, 713],
  [711, 713],
  [817, 819],
  [817, 821],
  [817, 829],
  [817, 831],
  [817, 833],
  [817, 835],
  [817, 837],
  [817, 845],
  [817, 847],
  [817, 853],
  [817, 855],
  [817, 857]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [817, 859],
  [817, 861],
  [817, 863],
  [819, 821],
  [819, 829],
  [819, 831],
  [819, 835],
  [819, 839],
  [819, 841],
  [819, 845],
  [819, 847],
  [819, 855],
  [821, 829],
  [821, 831],
  [821, 833],
  [821, 835],
  [821, 837],
  [821, 841],
  [821, 845],
  [821, 853]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [821, 855],
  [821, 857],
  [821, 859],
  [821, 861],
  [821, 863],
  [829, 831],
  [829, 835],
  [829, 839],
  [829, 841],
  [829, 843],
  [829, 847],
  [829, 849],
  [829, 857],
  [831, 833],
  [831, 837],
  [831, 841],
  [831, 843],
  [831, 845],
  [831, 847],
  [831, 853]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [831, 857],
  [831, 859],
  [831, 861],
  [831, 863],
  [833, 835],
  [833, 841],
  [833, 843],
  [833, 847],
  [833, 849],
  [835, 837],
  [835, 839],
  [835, 841],
  [835, 843],
  [835, 845],
  [835, 847],
  [835, 853],
  [835, 855],
  [835, 857],
  [835, 859],
  [835, 861]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [835, 863],
  [837, 841],
  [837, 843],
  [837, 847],
  [837, 849],
  [839, 849],
  [839, 857],
  [841, 845],
  [841, 847],
  [841, 853],
  [841, 855],
  [841, 857],
  [841, 859],
  [841, 861],
  [841, 863],
  [843, 845],
  [843, 853],
  [843, 855],
  [843, 857],
  [843, 859]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [843, 861],
  [843, 863],
  [845, 847],
  [845, 849],
  [845, 857],
  [847, 853],
  [847, 855],
  [847, 857],
  [847, 859],
  [847, 861],
  [847, 863],
  [849, 853],
  [849, 855],
  [849, 857],
  [849, 859],
  [849, 861],
  [849, 863],
  [853, 857],
  [855, 857],
  [857, 861]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [857, 863],
  [961, 963],
  [961, 967],
  [961, 971],
  [961, 981],
  [961, 985],
  [961, 989],
  [961, 995],
  [961, 1003],
  [961, 1005],
  [961, 1007],
  [963, 965],
  [963, 969],
  [963, 973],
  [963, 983],
  [963, 987],
  [963, 991],
  [963, 997],
  [965, 967],
  [965, 971]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [965, 981],
  [965, 985],
  [965, 989],
  [965, 993],
  [965, 995],
  [965, 999],
  [965, 1003],
  [965, 1005],
  [965, 1007],
  [967, 969],
  [967, 973],
  [967, 983],
  [967, 987],
  [967, 991],
  [967, 997],
  [969, 971],
  [969, 981],
  [969, 985],
  [969, 989],
  [969, 993]
]

def rowsAtPart29 : Array (List ℕ) := #[
  [969, 995],
  [969, 1003],
  [969, 1005],
  [969, 1007],
  [971, 973],
  [971, 983],
  [971, 987],
  [971, 991],
  [971, 997],
  [973, 981],
  [973, 985],
  [973, 989],
  [973, 993],
  [973, 995],
  [973, 1003],
  [973, 1005],
  [973, 1007],
  [981, 983],
  [981, 987],
  [981, 991]
]

def rowsAtPart30 : Array (List ℕ) := #[
  [981, 997],
  [983, 985],
  [983, 989],
  [983, 995],
  [983, 1003],
  [983, 1005],
  [983, 1007],
  [985, 987],
  [985, 991],
  [985, 993],
  [985, 997],
  [985, 999],
  [985, 1005],
  [987, 989],
  [987, 995],
  [987, 1003],
  [987, 1007],
  [989, 991],
  [989, 993],
  [989, 997]
]

def rowsAtPart31 : Array (List ℕ) := #[
  [989, 999],
  [989, 1005],
  [991, 993],
  [991, 995],
  [991, 1003],
  [991, 1005],
  [991, 1007],
  [993, 995],
  [993, 997],
  [993, 999],
  [993, 1003],
  [993, 1007],
  [995, 997],
  [995, 1005],
  [997, 1003],
  [997, 1005],
  [997, 1007],
  [999, 1005],
  [1003, 1005],
  [1005, 1007]
]

def rowsAtPart32 : Array (List ℕ) := #[
  [1109, 1111],
  [1109, 1115],
  [1109, 1119],
  [1109, 1123],
  [1109, 1127],
  [1109, 1129],
  [1109, 1131],
  [1109, 1137],
  [1109, 1139],
  [1109, 1143],
  [1109, 1145],
  [1109, 1147],
  [1111, 1123],
  [1111, 1127],
  [1111, 1129],
  [1111, 1133],
  [1111, 1139],
  [1111, 1143],
  [1111, 1147],
  [1115, 1127]
]

def rowsAtPart33 : Array (List ℕ) := #[
  [1115, 1129],
  [1115, 1131],
  [1115, 1133],
  [1115, 1137],
  [1115, 1139],
  [1119, 1127],
  [1119, 1129],
  [1119, 1131],
  [1119, 1133],
  [1119, 1137],
  [1119, 1139],
  [1123, 1127],
  [1123, 1129],
  [1123, 1131],
  [1123, 1133],
  [1123, 1137],
  [1123, 1139],
  [1127, 1129],
  [1127, 1131],
  [1127, 1137]
]

def rowsAtPart34 : Array (List ℕ) := #[
  [1127, 1139],
  [1127, 1143],
  [1127, 1145],
  [1127, 1147],
  [1129, 1131],
  [1129, 1139],
  [1129, 1143],
  [1129, 1145],
  [1129, 1147],
  [1131, 1133],
  [1131, 1139],
  [1131, 1143],
  [1131, 1145],
  [1131, 1147],
  [1133, 1139],
  [1133, 1143],
  [1133, 1145],
  [1133, 1147],
  [1135, 1139],
  [1137, 1139]
]

def rowsAtPart35 : Array (List ℕ) := #[
  [1137, 1143],
  [1137, 1145],
  [1137, 1147],
  [1139, 1145],
  [386, 390, 394, 398, 402, 404, 406, 412, 418, 422, 430],
  [436, 440, 444, 448, 456, 460, 462, 468, 476],
  [584, 588, 592, 596, 602, 606, 612, 620, 622],
  [1110, 1114, 1118, 1122, 1126, 1128, 1130, 1136, 1138, 1142, 1144, 1146],
  [434, 438, 442, 446, 454, 458, 464, 470, 472, 474, 478, 964, 968, 972, 984, 988, 990, 994, 996, 1004],
  [240, 242, 256, 258, 260, 262, 268, 276, 278, 280, 282, 284, 286, 680, 682, 696, 698, 702, 704, 706],
  [672, 682, 686, 690, 694, 698, 704, 712, 716],
  [672, 682, 686, 690, 696, 702, 704, 712],
  [672, 682, 686, 690, 694, 698, 706, 710],
  [240, 244, 248, 258, 264, 266, 270, 276, 280],
  [240, 244, 248, 258, 264, 266, 270, 272, 280],
  [240, 244, 248, 258, 262, 266, 270, 274, 276, 280],
  [240, 244, 248, 258, 262, 264, 268, 270, 274, 276, 280],
  [440, 444, 448, 456, 462, 468, 474, 582, 586, 590, 594, 598, 602, 604, 608, 610, 614, 616, 620, 622],
  [436, 440, 444, 448, 454, 460, 462, 464, 468, 476, 478],
  [816, 820, 830, 834, 840, 842, 846, 848, 856]
]

def rowsAtPart36 : Array (List ℕ) := #[
  [816, 820, 828, 830, 834, 838, 840, 842, 846, 848, 854],
  [1110, 1114, 1118, 1122, 1128, 1130, 1136, 1138, 1142, 1144, 1146],
  [1110, 1114, 1118, 1122, 1126, 1130, 1138, 1142, 1144, 1146],
  [240, 244, 248, 258, 264, 268, 270, 274, 278],
  [584, 588, 592, 596, 598, 604, 606, 612, 620, 622],
  [448, 456, 470, 474, 476, 478, 582, 584, 586, 588, 590, 594, 598, 602, 604, 606, 608, 610, 612, 616],
  [448, 456, 468, 470, 474, 478, 582, 584, 586, 588, 590, 594, 598, 602, 604, 606, 608, 610, 616, 620],
  [434, 436, 438, 442, 446, 454, 456, 458, 460, 464, 472, 476, 478, 968, 972, 990, 994, 996, 998, 1002],
  [694, 698, 702, 704, 706, 816, 818, 828, 830, 832, 834, 836, 840, 844, 852, 854, 856, 858, 860, 862],
  [816, 820, 828, 830, 834, 838, 844, 846, 852, 854],
  [1108, 1110, 1114, 1118, 1122, 1126, 1128, 1130, 1132, 1134, 1136, 1144],
  [242, 246, 256, 258, 260, 268, 272, 274, 276, 278, 280, 282, 284, 286, 816, 820, 838, 840, 842, 846],
  [828, 830, 832, 834, 836, 846, 852, 854, 856, 858, 860, 862, 1108, 1110, 1126, 1128, 1130, 1132, 1136, 1138],
  [1110, 1114, 1118, 1122, 1128, 1132, 1138, 1142, 1144, 1146],
  [672, 686, 690, 694, 696, 698, 702, 704, 706, 710, 712, 818, 828, 832, 836, 844, 852, 858, 860, 862],
  [242, 248, 256, 260, 268, 276, 278, 280, 282, 286, 672, 682, 690, 694, 696, 698, 702, 704, 706, 716],
  [242, 246, 256, 260, 262, 268, 272, 274, 276, 278, 282, 286, 816, 820, 834, 840, 842, 846, 856, 860],
  [680, 682, 684, 686, 688, 692, 698, 702, 704, 706, 708, 712, 716, 718, 1122, 1126, 1128, 1132, 1142, 1146],
  [456, 474, 582, 584, 586, 588, 590, 592, 594, 598, 602, 604, 606, 608, 610, 612, 614, 616, 620, 622],
  [240, 244, 248, 262, 266, 270, 274, 276, 278, 280, 962, 966, 970, 980, 984, 988, 992, 1002, 1004, 1006]
]

def rowsAtPart37 : Array (List ℕ) := #[
  [960, 964, 968, 972, 982, 986, 990, 992, 996, 1004],
  [386, 390, 394, 398, 404, 410, 416, 424, 430, 960, 964, 968, 972, 982, 984, 988, 990, 994, 996, 998],
  [394, 398, 402, 418, 422, 424, 434, 436, 438, 440, 444, 448, 454, 456, 458, 460, 462, 464, 468, 478],
  [398, 402, 422, 424, 434, 436, 438, 440, 442, 444, 448, 454, 456, 458, 460, 462, 464, 466, 468, 478],
  [240, 244, 248, 256, 264, 268, 270, 274, 276, 278, 386, 390, 394, 402, 404, 406, 410, 416, 424, 430],
  [707],
  [682, 694, 690, 686, 672, 702, 704, 712],
  [863],
  [861],
  [857, 694, 690, 672, 704, 702, 712, 686],
  [853],
  [830, 816, 702, 694, 856, 698, 834, 840, 704, 820, 842, 846],
  [831, 694, 672, 704, 690, 712, 702, 686],
  [819, 694, 702, 704, 698],
  [847, 840, 702, 694, 856, 698, 830, 834, 704, 816],
  [859, 840, 694, 856, 698, 830, 834, 704, 816, 702],
  [821, 858, 672, 704, 690, 712, 702, 694, 686],
  [840, 816, 834, 702, 694, 856, 704, 672, 690, 712, 686],
  [816, 834, 702, 694, 856, 704, 672, 690, 712, 686],
  [817, 694, 672, 704, 690, 712, 702, 686]
]

def rowsAtPart38 : Array (List ℕ) := #[
  [694, 702, 672, 704, 690, 712, 686, 856],
  [462, 464, 448, 440, 444, 468, 476, 478, 474, 582, 586, 590, 594, 598, 602, 604, 608, 610, 614, 616, 620, 622],
  [464, 468, 442, 434, 472, 476, 478, 968, 972, 990, 994, 996, 998, 1002, 448, 440, 444, 438, 474, 582, 586, 590, 594, 598, 602, 604, 608, 610, 614, 616, 620, 622],
  [473],
  [623, 616, 474, 476, 478, 456, 470, 586, 582, 590, 594, 598, 602, 604, 608, 610, 448],
  [616, 614, 474, 476, 478, 456, 470, 586, 582, 590, 594, 598, 602, 604, 608, 610, 464, 440, 444, 468, 462, 448],
  [617],
  [615, 584, 588, 602, 606, 612, 620, 622],
  [584, 612, 476, 478, 474, 588, 586, 582, 590, 594, 598, 602, 604, 606, 608, 610, 448, 622, 620, 464, 468, 444, 440],
  [287],
  [691, 258, 242, 260, 268, 276, 278, 280, 282, 284, 240, 256, 262],
  [681],
  [673, 682, 260, 268, 276, 278, 280, 282, 284, 240, 256, 262, 242, 258, 702, 704],
  [697],
  [249, 698, 260, 276, 278, 280, 282, 284, 240, 256, 258, 682, 702, 704],
  [243, 248, 276, 266, 258, 240, 280],
  [687, 260, 266, 258, 240, 280, 672, 276, 690, 282, 278, 256, 682, 702, 704, 284],
  [686, 690, 682, 672, 702, 704],
  [271, 266, 240, 280, 672, 276, 690, 258, 256, 682, 702, 704, 284],
  [279, 270, 248, 276, 266, 258, 240, 280]
]

def rowsAtPart39 : Array (List ℕ) := #[
  [245, 266, 240, 280, 672, 276, 690, 258, 278, 256, 682, 702, 704, 284],
  [266, 248, 240, 280, 672, 276, 690, 256, 682, 702, 704, 284, 258],
  [248, 690, 258, 276, 280, 672, 240, 256, 682, 702, 704, 284],
  [690, 284, 280, 276, 240, 256, 258, 682, 702, 704, 672],
  [267],
  [699, 248, 280, 276, 240, 256, 682, 702, 704, 284, 258],
  [283],
  [261, 270, 248, 268, 258, 240, 278],
  [245, 260, 280, 240, 276, 682, 702, 704, 258, 278, 248],
  [270, 268, 248, 258, 276, 280, 682, 702, 704, 278, 240],
  [271, 682, 280, 240, 276, 248, 702, 704, 258, 278],
  [682, 702, 248, 258, 240, 280, 276, 704, 278],
  [702, 704, 248, 258, 240, 280, 276, 278],
  [703],
  [705],
  [280, 248, 240, 258, 682, 278],
  [248, 278, 258, 240, 682],
  [278, 240, 682, 258],
  [240, 258, 682],
  [699]
]

def rowsAtPart40 : Array (List ℕ) := #[
  [857],
  [1109],
  [1138, 832, 1126, 1128, 1130, 1136, 834, 846, 836, 854, 858, 828, 830, 1110],
  [833],
  [1139],
  [837],
  [859],
  [695],
  [1130, 1128, 1126, 834, 1110, 854, 846, 828, 830],
  [1128, 1126, 1110, 834, 854, 846, 828, 830],
  [1126, 1110, 834, 854, 846, 828, 830],
  [673, 1122, 1142, 1146, 1128, 1126, 1132],
  [686, 682, 1142, 1122, 1126, 1132, 1128, 1146],
  [241, 716, 672, 690, 682],
  [682, 1142, 1122, 1126, 1132, 1128, 1146],
  [1111, 834],
  [683, 834],
  [847],
  [855, 242, 260, 268, 272, 274, 276, 278, 246, 262, 256],
  [259, 830, 834, 1126, 816]
]

def rowsAtPart41 : Array (List ℕ) := #[
  [830, 816, 834, 1126, 682],
  [241, 274, 842, 260, 268, 242, 276, 278, 820, 256, 816, 834, 840],
  [274, 242, 842, 260, 268, 820, 276, 278, 256, 816, 834, 840, 682],
  [275, 682],
  [816, 834, 268, 242, 276, 278, 256, 260, 682, 1126],
  [834, 854, 268, 242, 276, 278, 256, 260, 1126],
  [969, 240, 248, 244, 270, 276, 278, 280, 262, 274],
  [992, 966, 240, 248, 244, 270, 276, 278, 280, 262, 274, 962, 970, 984, 988, 1004, 1002, 1006],
  [447, 460, 448, 436, 456, 468, 476],
  [463, 460, 990, 434, 456, 464, 454, 968, 446, 476, 478, 436, 972, 994, 996, 998, 1002],
  [443, 460, 454, 462, 448, 436, 464, 468, 476, 478],
  [441, 460, 990, 434, 456, 464, 454, 968, 446, 476, 478, 436, 442, 972, 994, 996, 998, 1002],
  [460, 436, 990, 434, 456, 464, 454, 476, 478, 968, 972, 994, 996, 998, 1002, 448, 468],
  [461, 454, 964, 434, 464, 470, 968, 478, 972, 984, 988, 990, 994, 996, 1004],
  [454, 470, 964, 434, 464, 968, 478, 972, 984, 988, 990, 994, 996, 1004, 456, 476, 998, 1002, 448, 468],
  [455],
  [999, 994, 458, 434, 464, 470, 446, 478, 442, 438, 474, 972, 990, 968, 996],
  [248, 280, 992, 240, 276, 278, 966, 262, 274, 962, 970, 984, 988, 1004, 1002, 1006],
  [281],
  [683]
]

def rowsAtPart42 : Array (List ℕ) := #[
  [475],
  [973, 992, 276, 278, 240, 262, 248, 984, 988, 1004, 1002],
  [1007],
  [989],
  [971, 968, 992, 972, 990, 996, 1004],
  [983, 240, 278, 276, 248, 992, 970, 1004],
  [963, 968, 992, 972, 982, 990, 996, 1004],
  [987, 240, 278, 276, 248, 992, 970, 1004, 962],
  [967, 968, 992, 972, 982, 990, 986, 996, 1004],
  [961, 240, 276, 278, 248, 992, 970, 962, 966, 1004],
  [240, 276, 248, 278, 992, 1004, 972, 990, 996],
  [835, 258, 242, 272, 268, 260, 276, 278, 284, 246, 256],
  [277],
  [258],
  [1004, 998, 470, 478, 464, 990, 972, 994, 996, 434, 456, 476, 1002, 448, 468],
  [611],
  [593, 612, 588, 478, 468, 584, 606, 602, 456, 620, 476, 448, 622, 464, 444],
  [612, 606, 584, 588, 456, 622, 602, 620, 478, 468, 476, 448, 464, 444],
  [606, 588, 478, 434, 476, 972, 994, 996, 998, 1002, 468, 464, 448, 442, 438, 444, 602, 620, 622, 990, 584, 456],
  [441, 442, 990, 434, 464, 476, 478, 972, 456, 994, 996, 998, 1002]
]

def rowsAtPart43 : Array (List ℕ) := #[
  [607, 614, 478, 434, 476, 972, 994, 996, 998, 1002, 468, 464, 448, 442, 440, 444, 602, 990, 620, 622],
  [614, 612, 478, 434, 476, 972, 994, 996, 998, 1002, 468, 464, 448, 442, 444, 602, 620, 622, 584, 990, 456],
  [612, 442, 602, 620, 622, 478, 434, 476, 972, 994, 996, 998, 1002, 468, 464, 448, 584, 444, 990, 456],
  [442, 456, 434, 476, 972, 994, 996, 998, 1002, 468, 464, 448, 444, 602, 620, 622, 990, 584, 478],
  [443],
  [445, 434, 990, 468, 464, 478, 448, 972, 996, 1002, 998, 994, 476],
  [615],
  [995],
  [1003],
  [471, 440, 448, 444, 456, 468, 476],
  [623, 470, 478, 456, 476, 448],
  [602, 464, 476, 478, 584, 456, 972, 996, 468, 998, 434, 448, 990, 444],
  [465],
  [603],
  [599],
  [457],
  [997],
  [435],
  [479],
  [990, 972, 1004, 470, 476, 448, 468]
]

def rowsAtPart44 : Array (List ℕ) := #[
  [991],
  [1004, 992],
  [468, 448, 998, 476, 972],
  [469, 998, 972],
  [476, 972, 998],
  [471],
  [973],
  [476, 448, 468],
  [449],
  [398, 402, 404, 422, 468],
  [402, 416, 404, 422, 468],
  [416, 422, 960, 964, 982, 984, 404, 468],
  [422, 404, 960, 964, 982, 984, 468],
  [404, 960, 964, 982, 984, 468],
  [405, 468],
  [964, 984, 468],
  [984, 468],
  [985],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 440 then (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 160 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else (if i < 140 then rowsAtPart6[i-120]?.getD [] else rowsAtPart7[i-140]?.getD [])) else (if i < 180 then rowsAtPart8[i-160]?.getD [] else (if i < 200 then rowsAtPart9[i-180]?.getD [] else rowsAtPart10[i-200]?.getD [])))) else (if i < 320 then (if i < 260 then (if i < 240 then rowsAtPart11[i-220]?.getD [] else rowsAtPart12[i-240]?.getD []) else (if i < 280 then rowsAtPart13[i-260]?.getD [] else (if i < 300 then rowsAtPart14[i-280]?.getD [] else rowsAtPart15[i-300]?.getD []))) else (if i < 380 then (if i < 340 then rowsAtPart16[i-320]?.getD [] else (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD [])) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else (if i < 420 then rowsAtPart20[i-400]?.getD [] else rowsAtPart21[i-420]?.getD []))))) else (if i < 660 then (if i < 540 then (if i < 480 then (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD []) else (if i < 500 then rowsAtPart24[i-480]?.getD [] else (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []))) else (if i < 600 then (if i < 560 then rowsAtPart27[i-540]?.getD [] else (if i < 580 then rowsAtPart28[i-560]?.getD [] else rowsAtPart29[i-580]?.getD [])) else (if i < 620 then rowsAtPart30[i-600]?.getD [] else (if i < 640 then rowsAtPart31[i-620]?.getD [] else rowsAtPart32[i-640]?.getD [])))) else (if i < 780 then (if i < 720 then (if i < 680 then rowsAtPart33[i-660]?.getD [] else (if i < 700 then rowsAtPart34[i-680]?.getD [] else rowsAtPart35[i-700]?.getD [])) else (if i < 740 then rowsAtPart36[i-720]?.getD [] else (if i < 760 then rowsAtPart37[i-740]?.getD [] else rowsAtPart38[i-760]?.getD []))) else (if i < 840 then (if i < 800 then rowsAtPart39[i-780]?.getD [] else (if i < 820 then rowsAtPart40[i-800]?.getD [] else rowsAtPart41[i-820]?.getD [])) else (if i < 860 then rowsAtPart42[i-840]?.getD [] else (if i < 880 then rowsAtPart43[i-860]?.getD [] else rowsAtPart44[i-880]?.getD []))))))

def keysAtPart0 : Array (Key) := #[
  (1, 5, 0, 1),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 8),
  (1, 5, 0, 9),
  (1, 5, 0, 10),
  (1, 5, 0, 11),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 0, 19),
  (1, 5, 0, 20),
  (1, 5, 0, 21),
  (1, 5, 0, 22),
  (1, 5, 0, 23),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 9)
]

def keysAtPart1 : Array (Key) := #[
  (1, 5, 1, 12),
  (1, 5, 1, 15),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10),
  (1, 5, 2, 11),
  (1, 5, 2, 13),
  (1, 5, 2, 14),
  (1, 5, 2, 18),
  (1, 5, 2, 19),
  (1, 5, 2, 20),
  (1, 5, 2, 21),
  (1, 5, 2, 22),
  (1, 5, 2, 23),
  (1, 5, 3, 9),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 5, 4, 14),
  (1, 5, 4, 18),
  (1, 5, 4, 19),
  (1, 5, 4, 20),
  (1, 5, 4, 21),
  (1, 5, 4, 22),
  (1, 5, 4, 23),
  (1, 5, 8, 9),
  (1, 5, 8, 15),
  (1, 5, 9, 10),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 16),
  (1, 5, 9, 17),
  (1, 5, 9, 18),
  (1, 5, 9, 19),
  (1, 5, 9, 20)
]

def keysAtPart3 : Array (Key) := #[
  (1, 5, 9, 21),
  (1, 5, 9, 23),
  (1, 5, 10, 12),
  (1, 5, 10, 15),
  (1, 5, 10, 17),
  (1, 5, 11, 12),
  (1, 5, 11, 13),
  (1, 5, 11, 15),
  (1, 5, 12, 13),
  (1, 5, 12, 14),
  (1, 5, 12, 17),
  (1, 5, 12, 18),
  (1, 5, 12, 19),
  (1, 5, 12, 20),
  (1, 5, 12, 21),
  (1, 5, 12, 23),
  (1, 5, 13, 14),
  (1, 5, 13, 15),
  (1, 5, 13, 17),
  (1, 5, 13, 19)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 13, 23),
  (1, 5, 14, 15),
  (1, 5, 14, 20),
  (1, 5, 15, 18),
  (1, 5, 15, 19),
  (1, 5, 15, 20),
  (1, 5, 15, 21),
  (1, 5, 15, 22),
  (1, 5, 15, 23),
  (1, 5, 16, 18),
  (1, 5, 16, 19),
  (1, 5, 16, 21),
  (1, 5, 16, 23),
  (1, 5, 17, 20),
  (1, 5, 19, 20),
  (1, 5, 20, 21),
  (1, 5, 20, 23),
  (1, 8, 1, 7),
  (1, 8, 1, 9),
  (1, 8, 1, 19)
]

def keysAtPart5 : Array (Key) := #[
  (1, 8, 1, 20),
  (1, 8, 3, 7),
  (1, 8, 3, 9),
  (1, 8, 3, 19),
  (1, 8, 3, 20),
  (1, 8, 5, 7),
  (1, 8, 5, 9),
  (1, 8, 5, 10),
  (1, 8, 5, 19),
  (1, 8, 5, 20),
  (1, 8, 7, 9),
  (1, 8, 7, 10),
  (1, 8, 7, 11),
  (1, 8, 7, 13),
  (1, 8, 7, 16),
  (1, 8, 7, 20),
  (1, 8, 7, 23),
  (1, 8, 9, 10),
  (1, 8, 9, 13),
  (1, 8, 9, 16)
]

def keysAtPart6 : Array (Key) := #[
  (1, 8, 9, 19),
  (1, 8, 9, 20),
  (1, 8, 9, 23),
  (1, 8, 10, 17),
  (1, 8, 10, 19),
  (1, 8, 10, 20),
  (1, 8, 11, 19),
  (1, 8, 11, 20),
  (1, 8, 13, 19),
  (1, 8, 14, 20),
  (1, 8, 16, 19),
  (1, 8, 17, 20),
  (1, 8, 19, 20),
  (1, 8, 19, 23),
  (1, 8, 20, 23),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 9, 1, 15),
  (1, 9, 1, 18),
  (1, 9, 1, 22),
  (1, 9, 2, 3),
  (1, 9, 2, 4),
  (1, 9, 2, 5),
  (1, 9, 2, 6),
  (1, 9, 2, 7),
  (1, 9, 2, 8),
  (1, 9, 2, 11),
  (1, 9, 2, 12),
  (1, 9, 2, 13),
  (1, 9, 2, 15),
  (1, 9, 2, 16),
  (1, 9, 2, 18),
  (1, 9, 2, 19),
  (1, 9, 2, 20),
  (1, 9, 2, 21),
  (1, 9, 2, 22),
  (1, 9, 2, 23)
]

def keysAtPart8 : Array (Key) := #[
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 14),
  (1, 9, 3, 15),
  (1, 9, 3, 18),
  (1, 9, 3, 22),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 11),
  (1, 9, 4, 12),
  (1, 9, 4, 13),
  (1, 9, 4, 14),
  (1, 9, 4, 16),
  (1, 9, 4, 19),
  (1, 9, 4, 20),
  (1, 9, 4, 21),
  (1, 9, 4, 22),
  (1, 9, 4, 23),
  (1, 9, 5, 6)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 5, 8),
  (1, 9, 5, 12),
  (1, 9, 5, 14),
  (1, 9, 5, 15),
  (1, 9, 5, 18),
  (1, 9, 5, 22),
  (1, 9, 6, 7),
  (1, 9, 6, 11),
  (1, 9, 6, 12),
  (1, 9, 6, 13),
  (1, 9, 6, 14),
  (1, 9, 6, 16),
  (1, 9, 6, 19),
  (1, 9, 6, 20),
  (1, 9, 6, 21),
  (1, 9, 6, 22),
  (1, 9, 6, 23),
  (1, 9, 7, 8),
  (1, 9, 7, 14),
  (1, 9, 7, 15)
]

def keysAtPart10 : Array (Key) := #[
  (1, 9, 7, 18),
  (1, 9, 7, 22),
  (1, 9, 8, 11),
  (1, 9, 8, 12),
  (1, 9, 8, 13),
  (1, 9, 8, 14),
  (1, 9, 8, 16),
  (1, 9, 8, 19),
  (1, 9, 8, 20),
  (1, 9, 8, 21),
  (1, 9, 8, 22),
  (1, 9, 8, 23),
  (1, 9, 11, 12),
  (1, 9, 11, 14),
  (1, 9, 11, 15),
  (1, 9, 11, 18),
  (1, 9, 11, 22),
  (1, 9, 12, 14),
  (1, 9, 12, 15),
  (1, 9, 12, 16)
]

def keysAtPart11 : Array (Key) := #[
  (1, 9, 12, 18),
  (1, 9, 12, 20),
  (1, 9, 12, 21),
  (1, 9, 12, 22),
  (1, 9, 12, 23),
  (1, 9, 13, 14),
  (1, 9, 13, 15),
  (1, 9, 13, 18),
  (1, 9, 13, 22),
  (1, 9, 14, 15),
  (1, 9, 14, 16),
  (1, 9, 14, 18),
  (1, 9, 14, 19),
  (1, 9, 14, 20),
  (1, 9, 14, 21),
  (1, 9, 14, 22),
  (1, 9, 14, 23),
  (1, 9, 15, 16),
  (1, 9, 15, 19),
  (1, 9, 15, 20)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 15, 21),
  (1, 9, 15, 22),
  (1, 9, 15, 23),
  (1, 9, 16, 18),
  (1, 9, 16, 22),
  (1, 9, 17, 22),
  (1, 9, 18, 19),
  (1, 9, 18, 20),
  (1, 9, 18, 21),
  (1, 9, 18, 22),
  (1, 9, 18, 23),
  (1, 9, 19, 22),
  (1, 9, 20, 22),
  (1, 9, 21, 22),
  (1, 9, 22, 23),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 15)
]

def keysAtPart13 : Array (Key) := #[
  (1, 12, 3, 18),
  (1, 12, 3, 22),
  (1, 12, 3, 23),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 9),
  (1, 12, 4, 11),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 16),
  (1, 12, 4, 17),
  (1, 12, 4, 19),
  (1, 12, 4, 20),
  (1, 12, 4, 22),
  (1, 12, 4, 23),
  (1, 12, 5, 6),
  (1, 12, 5, 8),
  (1, 12, 5, 10),
  (1, 12, 5, 15),
  (1, 12, 5, 18)
]

def keysAtPart14 : Array (Key) := #[
  (1, 12, 5, 22),
  (1, 12, 5, 23),
  (1, 12, 6, 7),
  (1, 12, 6, 9),
  (1, 12, 6, 11),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 16),
  (1, 12, 6, 17),
  (1, 12, 6, 18),
  (1, 12, 6, 19),
  (1, 12, 6, 20),
  (1, 12, 6, 22),
  (1, 12, 6, 23),
  (1, 12, 7, 8),
  (1, 12, 7, 10),
  (1, 12, 7, 15),
  (1, 12, 7, 18),
  (1, 12, 7, 22),
  (1, 12, 7, 23)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 8, 9),
  (1, 12, 8, 11),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 16),
  (1, 12, 8, 17),
  (1, 12, 8, 19),
  (1, 12, 8, 20),
  (1, 12, 9, 10),
  (1, 12, 9, 15),
  (1, 12, 9, 18),
  (1, 12, 9, 22),
  (1, 12, 9, 23),
  (1, 12, 10, 11),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 16),
  (1, 12, 10, 17),
  (1, 12, 10, 19),
  (1, 12, 10, 20)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 11, 13),
  (1, 12, 11, 15),
  (1, 12, 11, 18),
  (1, 12, 11, 22),
  (1, 12, 11, 23),
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 17),
  (1, 12, 13, 18),
  (1, 12, 13, 19),
  (1, 12, 13, 20),
  (1, 12, 13, 22),
  (1, 12, 13, 23),
  (1, 12, 14, 15),
  (1, 12, 14, 18),
  (1, 12, 14, 22),
  (1, 12, 14, 23),
  (1, 12, 15, 16),
  (1, 12, 15, 17),
  (1, 12, 15, 18)
]

def keysAtPart17 : Array (Key) := #[
  (1, 12, 15, 19),
  (1, 12, 15, 20),
  (1, 12, 15, 22),
  (1, 12, 15, 23),
  (1, 12, 16, 18),
  (1, 12, 16, 22),
  (1, 12, 16, 23),
  (1, 12, 17, 18),
  (1, 12, 17, 22),
  (1, 12, 17, 23),
  (1, 12, 18, 19),
  (1, 12, 18, 20),
  (1, 12, 18, 22),
  (1, 12, 18, 23),
  (1, 12, 19, 22),
  (1, 12, 19, 23),
  (1, 12, 20, 22),
  (1, 12, 20, 23),
  (1, 14, 0, 4),
  (1, 14, 0, 5)
]

def keysAtPart18 : Array (Key) := #[
  (1, 14, 0, 6),
  (1, 14, 0, 7),
  (1, 14, 0, 8),
  (1, 14, 0, 10),
  (1, 14, 0, 11),
  (1, 14, 0, 12),
  (1, 14, 0, 13),
  (1, 14, 0, 15),
  (1, 14, 0, 16),
  (1, 14, 0, 17),
  (1, 14, 0, 18),
  (1, 14, 0, 20),
  (1, 14, 0, 22),
  (1, 14, 0, 23),
  (1, 14, 4, 5),
  (1, 14, 4, 7),
  (1, 14, 4, 9),
  (1, 14, 4, 11),
  (1, 14, 4, 13),
  (1, 14, 4, 19)
]

def keysAtPart19 : Array (Key) := #[
  (1, 14, 5, 7),
  (1, 14, 5, 9),
  (1, 14, 5, 11),
  (1, 14, 5, 12),
  (1, 14, 5, 13),
  (1, 14, 5, 15),
  (1, 14, 5, 16),
  (1, 14, 5, 17),
  (1, 14, 5, 19),
  (1, 14, 5, 20),
  (1, 14, 6, 9),
  (1, 14, 7, 9),
  (1, 14, 7, 11),
  (1, 14, 7, 12),
  (1, 14, 7, 13),
  (1, 14, 7, 15),
  (1, 14, 7, 16),
  (1, 14, 7, 17),
  (1, 14, 7, 22),
  (1, 14, 8, 9)
]

def keysAtPart20 : Array (Key) := #[
  (1, 14, 9, 10),
  (1, 14, 9, 11),
  (1, 14, 9, 12),
  (1, 14, 9, 13),
  (1, 14, 9, 15),
  (1, 14, 9, 16),
  (1, 14, 9, 17),
  (1, 14, 9, 18),
  (1, 14, 9, 20),
  (1, 14, 9, 22),
  (1, 14, 9, 23),
  (1, 14, 11, 12),
  (1, 14, 11, 15),
  (1, 14, 11, 16),
  (1, 14, 11, 20),
  (1, 14, 12, 13),
  (1, 14, 12, 17),
  (1, 14, 12, 19),
  (1, 14, 12, 22),
  (1, 14, 13, 15)
]

def keysAtPart21 : Array (Key) := #[
  (1, 14, 13, 16),
  (1, 14, 13, 20),
  (1, 14, 15, 17),
  (1, 14, 15, 19),
  (1, 14, 16, 17),
  (1, 14, 16, 19),
  (1, 14, 17, 20),
  (1, 14, 19, 20),
  (1, 17, 0, 1),
  (1, 17, 0, 2),
  (1, 17, 0, 6),
  (1, 17, 0, 7),
  (1, 17, 0, 8),
  (1, 17, 0, 9),
  (1, 17, 0, 10),
  (1, 17, 0, 14),
  (1, 17, 0, 15),
  (1, 17, 0, 18),
  (1, 17, 0, 19),
  (1, 17, 0, 20)
]

def keysAtPart22 : Array (Key) := #[
  (1, 17, 0, 21),
  (1, 17, 0, 22),
  (1, 17, 0, 23),
  (1, 17, 1, 2),
  (1, 17, 1, 6),
  (1, 17, 1, 7),
  (1, 17, 1, 9),
  (1, 17, 1, 11),
  (1, 17, 1, 12),
  (1, 17, 1, 14),
  (1, 17, 1, 15),
  (1, 17, 1, 19),
  (1, 17, 2, 6),
  (1, 17, 2, 7),
  (1, 17, 2, 8),
  (1, 17, 2, 9),
  (1, 17, 2, 10),
  (1, 17, 2, 12),
  (1, 17, 2, 14),
  (1, 17, 2, 18)
]

def keysAtPart23 : Array (Key) := #[
  (1, 17, 2, 19),
  (1, 17, 2, 20),
  (1, 17, 2, 21),
  (1, 17, 2, 22),
  (1, 17, 2, 23),
  (1, 17, 6, 7),
  (1, 17, 6, 9),
  (1, 17, 6, 11),
  (1, 17, 6, 12),
  (1, 17, 6, 13),
  (1, 17, 6, 15),
  (1, 17, 6, 16),
  (1, 17, 6, 20),
  (1, 17, 7, 8),
  (1, 17, 7, 10),
  (1, 17, 7, 12),
  (1, 17, 7, 13),
  (1, 17, 7, 14),
  (1, 17, 7, 15),
  (1, 17, 7, 18)
]

def keysAtPart24 : Array (Key) := #[
  (1, 17, 7, 20),
  (1, 17, 7, 21),
  (1, 17, 7, 22),
  (1, 17, 7, 23),
  (1, 17, 8, 9),
  (1, 17, 8, 12),
  (1, 17, 8, 13),
  (1, 17, 8, 15),
  (1, 17, 8, 16),
  (1, 17, 9, 10),
  (1, 17, 9, 11),
  (1, 17, 9, 12),
  (1, 17, 9, 13),
  (1, 17, 9, 14),
  (1, 17, 9, 15),
  (1, 17, 9, 18),
  (1, 17, 9, 19),
  (1, 17, 9, 20),
  (1, 17, 9, 21),
  (1, 17, 9, 22)
]

def keysAtPart25 : Array (Key) := #[
  (1, 17, 9, 23),
  (1, 17, 10, 12),
  (1, 17, 10, 13),
  (1, 17, 10, 15),
  (1, 17, 10, 16),
  (1, 17, 11, 16),
  (1, 17, 11, 20),
  (1, 17, 12, 14),
  (1, 17, 12, 15),
  (1, 17, 12, 18),
  (1, 17, 12, 19),
  (1, 17, 12, 20),
  (1, 17, 12, 21),
  (1, 17, 12, 22),
  (1, 17, 12, 23),
  (1, 17, 13, 14),
  (1, 17, 13, 18),
  (1, 17, 13, 19),
  (1, 17, 13, 20),
  (1, 17, 13, 21)
]

def keysAtPart26 : Array (Key) := #[
  (1, 17, 13, 22),
  (1, 17, 13, 23),
  (1, 17, 14, 15),
  (1, 17, 14, 16),
  (1, 17, 14, 20),
  (1, 17, 15, 18),
  (1, 17, 15, 19),
  (1, 17, 15, 20),
  (1, 17, 15, 21),
  (1, 17, 15, 22),
  (1, 17, 15, 23),
  (1, 17, 16, 18),
  (1, 17, 16, 19),
  (1, 17, 16, 20),
  (1, 17, 16, 21),
  (1, 17, 16, 22),
  (1, 17, 16, 23),
  (1, 17, 18, 20),
  (1, 17, 19, 20),
  (1, 17, 20, 22)
]

def keysAtPart27 : Array (Key) := #[
  (1, 17, 20, 23),
  (1, 20, 0, 1),
  (1, 20, 0, 3),
  (1, 20, 0, 5),
  (1, 20, 0, 10),
  (1, 20, 0, 12),
  (1, 20, 0, 14),
  (1, 20, 0, 17),
  (1, 20, 0, 21),
  (1, 20, 0, 22),
  (1, 20, 0, 23),
  (1, 20, 1, 2),
  (1, 20, 1, 4),
  (1, 20, 1, 6),
  (1, 20, 1, 11),
  (1, 20, 1, 13),
  (1, 20, 1, 15),
  (1, 20, 1, 18),
  (1, 20, 2, 3),
  (1, 20, 2, 5)
]

def keysAtPart28 : Array (Key) := #[
  (1, 20, 2, 10),
  (1, 20, 2, 12),
  (1, 20, 2, 14),
  (1, 20, 2, 16),
  (1, 20, 2, 17),
  (1, 20, 2, 19),
  (1, 20, 2, 21),
  (1, 20, 2, 22),
  (1, 20, 2, 23),
  (1, 20, 3, 4),
  (1, 20, 3, 6),
  (1, 20, 3, 11),
  (1, 20, 3, 13),
  (1, 20, 3, 15),
  (1, 20, 3, 18),
  (1, 20, 4, 5),
  (1, 20, 4, 10),
  (1, 20, 4, 12),
  (1, 20, 4, 14),
  (1, 20, 4, 16)
]

def keysAtPart29 : Array (Key) := #[
  (1, 20, 4, 17),
  (1, 20, 4, 21),
  (1, 20, 4, 22),
  (1, 20, 4, 23),
  (1, 20, 5, 6),
  (1, 20, 5, 11),
  (1, 20, 5, 13),
  (1, 20, 5, 15),
  (1, 20, 5, 18),
  (1, 20, 6, 10),
  (1, 20, 6, 12),
  (1, 20, 6, 14),
  (1, 20, 6, 16),
  (1, 20, 6, 17),
  (1, 20, 6, 21),
  (1, 20, 6, 22),
  (1, 20, 6, 23),
  (1, 20, 10, 11),
  (1, 20, 10, 13),
  (1, 20, 10, 15)
]

def keysAtPart30 : Array (Key) := #[
  (1, 20, 10, 18),
  (1, 20, 11, 12),
  (1, 20, 11, 14),
  (1, 20, 11, 17),
  (1, 20, 11, 21),
  (1, 20, 11, 22),
  (1, 20, 11, 23),
  (1, 20, 12, 13),
  (1, 20, 12, 15),
  (1, 20, 12, 16),
  (1, 20, 12, 18),
  (1, 20, 12, 19),
  (1, 20, 12, 22),
  (1, 20, 13, 14),
  (1, 20, 13, 17),
  (1, 20, 13, 21),
  (1, 20, 13, 23),
  (1, 20, 14, 15),
  (1, 20, 14, 16),
  (1, 20, 14, 18)
]

def keysAtPart31 : Array (Key) := #[
  (1, 20, 14, 19),
  (1, 20, 14, 22),
  (1, 20, 15, 16),
  (1, 20, 15, 17),
  (1, 20, 15, 21),
  (1, 20, 15, 22),
  (1, 20, 15, 23),
  (1, 20, 16, 17),
  (1, 20, 16, 18),
  (1, 20, 16, 19),
  (1, 20, 16, 21),
  (1, 20, 16, 23),
  (1, 20, 17, 18),
  (1, 20, 17, 22),
  (1, 20, 18, 21),
  (1, 20, 18, 22),
  (1, 20, 18, 23),
  (1, 20, 19, 22),
  (1, 20, 21, 22),
  (1, 20, 22, 23)
]

def keysAtPart32 : Array (Key) := #[
  (1, 23, 2, 3),
  (1, 23, 2, 5),
  (1, 23, 2, 7),
  (1, 23, 2, 9),
  (1, 23, 2, 11),
  (1, 23, 2, 12),
  (1, 23, 2, 13),
  (1, 23, 2, 16),
  (1, 23, 2, 17),
  (1, 23, 2, 19),
  (1, 23, 2, 20),
  (1, 23, 2, 21),
  (1, 23, 3, 9),
  (1, 23, 3, 11),
  (1, 23, 3, 12),
  (1, 23, 3, 14),
  (1, 23, 3, 17),
  (1, 23, 3, 19),
  (1, 23, 3, 21),
  (1, 23, 5, 11)
]

def keysAtPart33 : Array (Key) := #[
  (1, 23, 5, 12),
  (1, 23, 5, 13),
  (1, 23, 5, 14),
  (1, 23, 5, 16),
  (1, 23, 5, 17),
  (1, 23, 7, 11),
  (1, 23, 7, 12),
  (1, 23, 7, 13),
  (1, 23, 7, 14),
  (1, 23, 7, 16),
  (1, 23, 7, 17),
  (1, 23, 9, 11),
  (1, 23, 9, 12),
  (1, 23, 9, 13),
  (1, 23, 9, 14),
  (1, 23, 9, 16),
  (1, 23, 9, 17),
  (1, 23, 11, 12),
  (1, 23, 11, 13),
  (1, 23, 11, 16)
]

def keysAtPart34 : Array (Key) := #[
  (1, 23, 11, 17),
  (1, 23, 11, 19),
  (1, 23, 11, 20),
  (1, 23, 11, 21),
  (1, 23, 12, 13),
  (1, 23, 12, 17),
  (1, 23, 12, 19),
  (1, 23, 12, 20),
  (1, 23, 12, 21),
  (1, 23, 13, 14),
  (1, 23, 13, 17),
  (1, 23, 13, 19),
  (1, 23, 13, 20),
  (1, 23, 13, 21),
  (1, 23, 14, 17),
  (1, 23, 14, 19),
  (1, 23, 14, 20),
  (1, 23, 14, 21),
  (1, 23, 15, 17),
  (1, 23, 16, 17)
]

def keysAtPart35 : Array (Key) := #[
  (1, 23, 16, 19),
  (1, 23, 16, 20),
  (1, 23, 16, 21),
  (1, 23, 17, 20),
  (2, 1421653, 0, 0),
  (2, 4511061, 0, 0),
  (2, 12887382, 0, 0),
  (2, 12895572, 0, 0),
  (2, 4641620, 0, 0),
  (2, 241724, 0, 0),
  (2, 5319341, 0, 0),
  (2, 1151661, 0, 0),
  (2, 666285, 0, 0),
  (2, 1356501, 0, 0),
  (2, 1159893, 0, 0),
  (2, 1485525, 0, 0),
  (2, 1497813, 0, 0),
  (2, 14379694, 0, 0),
  (2, 12963157, 0, 0),
  (2, 1159861, 0, 0)
]

def keysAtPart36 : Array (Key) := #[
  (2, 637685, 0, 0),
  (2, 12897620, 0, 0),
  (2, 12965204, 0, 0),
  (2, 709333, 0, 0),
  (2, 12897622, 0, 0),
  (2, 1567486, 0, 0),
  (2, 5499646, 0, 0),
  (2, 13728943, 0, 0),
  (2, 239628, 0, 0),
  (2, 838389, 0, 0),
  (2, 1178287, 0, 0),
  (2, 47157, 0, 0),
  (2, 227343, 0, 0),
  (2, 12954964, 0, 0),
  (2, 1817229, 0, 0),
  (2, 4438573, 0, 0),
  (2, 5288501, 0, 0),
  (2, 14132732, 0, 0),
  (2, 14674942, 0, 0),
  (2, 2009301, 0, 0)
]

def keysAtPart37 : Array (Key) := #[
  (2, 4565845, 0, 0),
  (2, 973653, 0, 0),
  (2, 8781151, 0, 0),
  (2, 8912255, 0, 0),
  (2, 971221, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 380 then (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 280 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0)))) else (if i < 320 then (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else keysAtPart15[i-300]?.getD (3,0,0,0)) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else keysAtPart18[i-360]?.getD (3,0,0,0)))))) else (if i < 560 then (if i < 460 then (if i < 420 then (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0)) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))) else (if i < 500 then (if i < 480 then keysAtPart23[i-460]?.getD (3,0,0,0) else keysAtPart24[i-480]?.getD (3,0,0,0)) else (if i < 520 then keysAtPart25[i-500]?.getD (3,0,0,0) else (if i < 540 then keysAtPart26[i-520]?.getD (3,0,0,0) else keysAtPart27[i-540]?.getD (3,0,0,0))))) else (if i < 660 then (if i < 600 then (if i < 580 then keysAtPart28[i-560]?.getD (3,0,0,0) else keysAtPart29[i-580]?.getD (3,0,0,0)) else (if i < 620 then keysAtPart30[i-600]?.getD (3,0,0,0) else (if i < 640 then keysAtPart31[i-620]?.getD (3,0,0,0) else keysAtPart32[i-640]?.getD (3,0,0,0)))) else (if i < 700 then (if i < 680 then keysAtPart33[i-660]?.getD (3,0,0,0) else keysAtPart34[i-680]?.getD (3,0,0,0)) else (if i < 720 then keysAtPart35[i-700]?.getD (3,0,0,0) else (if i < 740 then keysAtPart36[i-720]?.getD (3,0,0,0) else keysAtPart37[i-740]?.getD (3,0,0,0)))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(369, 673), (387, 683), (397, 687), (406, 691), (416, 697), (422, 703), (424, 705), (426, 713), (711, 0)],
  [(711, 696), (415, 699), (418, 717), (710, 0)],
  [(442, 817), (464, 821), (483, 831), (500, 835), (514, 841), (521, 843), (530, 847), (536, 849), (540, 857), (719, 0)],
  [(441, 817), (463, 821), (482, 831), (499, 835), (513, 841), (520, 843), (529, 847), (535, 849), (539, 857), (719, 0)],
  [(439, 817), (461, 821), (472, 829), (480, 831), (497, 835), (506, 839), (511, 841), (518, 843), (527, 847), (533, 849), (538, 855), (720, 0)],
  [(437, 817), (459, 821), (479, 831), (495, 835), (509, 841), (516, 843), (525, 847), (531, 849), (537, 857), (719, 0)],
  [(750, 853), (719, 848), (471, 829), (505, 839), (523, 845), (532, 855), (729, 0)],
  [(745, 707), (747, 863), (748, 861), (750, 853), (445, 819), (465, 829), (473, 833), (474, 837), (477, 845), (481, 859), (746, 682), (383, 697), (384, 699), (388, 711), (734, 0)],
  [(750, 853), (428, 817), (443, 821), (444, 829), (445, 831), (446, 835), (447, 839), (449, 845), (450, 847), (451, 855), (729, 0)],
  [(745, 707), (747, 863), (748, 861), (750, 853), (450, 819), (470, 829), (487, 833), (503, 837), (522, 845), (526, 855), (528, 859), (728, 0)],
  [(462, 821), (519, 843), (528, 847), (751, 0)],
  [(745, 707), (747, 863), (748, 861), (750, 853), (429, 817), (443, 819), (452, 829), (453, 831), (454, 833), (455, 835), (456, 837), (457, 841), (458, 845), (460, 855), (461, 857), (746, 682), (728, 698), (384, 0)],
  [(745, 707), (747, 863), (748, 861), (750, 853), (746, 682), (752, 831), (383, 697), (384, 699), (388, 711), (753, 819), (754, 847), (755, 859), (756, 821), (751, 842), (469, 829), (486, 833), (502, 837), (515, 845), (734, 0)],
  [(745, 707), (747, 863), (748, 861), (750, 853), (746, 682), (757, 840), (383, 697), (384, 699), (388, 711), (448, 819), (468, 829), (485, 833), (501, 837), (507, 845), (512, 859), (734, 0)],
  [(745, 707), (747, 863), (748, 861), (750, 853), (428, 819), (430, 829), (432, 833), (434, 837), (435, 845), (440, 859), (746, 682), (383, 697), (384, 699), (388, 711), (734, 0)],
  [(745, 707), (747, 863), (748, 861), (750, 853), (746, 682), (759, 817), (383, 697), (384, 699), (388, 711), (758, 834), (753, 819), (466, 829), (484, 833), (489, 837), (493, 845), (498, 859), (734, 0)],
  [(717, 456), (150, 437), (212, 455), (217, 461), (718, 0)],
  [(761, 462), (152, 437), (199, 447), (214, 455), (218, 457), (226, 459), (229, 461), (727, 0)],
  [(156, 437), (175, 441), (193, 445), (208, 449), (221, 457), (233, 461), (239, 463), (247, 469), (252, 477), (705, 0)],
  [(274, 585), (293, 589), (343, 607), (353, 613), (725, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(764, 623), (717, 620), (273, 585), (292, 589), (342, 607), (352, 613), (725, 0)],
  [(272, 585), (291, 589), (307, 593), (319, 597), (330, 603), (341, 607), (351, 613), (356, 621), (357, 623), (706, 0)],
  [(306, 593), (318, 597), (706, 0)],
  [(766, 617), (767, 615), (761, 462), (218, 457), (238, 471), (725, 0)],
  [(16, 241), (33, 245), (46, 249), (61, 259), (75, 265), (80, 267), (88, 271), (92, 273), (96, 281), (714, 0)],
  [(745, 707), (769, 287), (376, 681), (381, 683), (402, 697), (403, 699), (404, 703), (405, 705), (709, 0)],
  [(745, 707), (358, 673), (374, 683), (375, 687), (376, 691), (377, 695), (378, 699), (379, 711), (712, 0)],
  [(745, 707), (769, 287), (771, 681), (365, 697), (366, 699), (709, 0)],
  [(745, 707), (365, 673), (383, 683), (393, 687), (402, 691), (411, 695), (415, 699), (417, 711), (712, 0)],
  [(745, 707), (769, 287), (771, 681), (773, 697), (18, 243), (38, 263), (40, 269), (709, 0)],
  [(17, 245), (20, 265), (21, 271), (713, 0)],
  [(745, 707), (769, 287), (773, 697), (392, 695), (394, 699), (398, 717), (774, 249), (775, 243), (735, 268), (27, 245), (69, 265), (81, 271), (713, 0)],
  [(745, 707), (773, 697), (711, 712), (414, 695), (421, 699), (427, 711), (712, 0)],
  [(63, 261), (84, 279), (86, 283), (777, 686), (776, 0)],
  [(29, 245), (72, 265), (713, 0)],
  [(24, 261), (31, 283), (777, 686), (776, 0)],
  [(777, 686), (778, 271), (779, 279), (780, 245), (713, 264), (62, 261), (74, 283), (776, 0)],
  [(781, 266), (26, 245), (66, 263), (68, 265), (76, 269), (77, 271), (78, 275), (716, 0)],
  [(745, 707), (769, 287), (771, 681), (773, 697), (777, 686), (782, 248), (394, 699), (18, 243), (37, 261), (38, 263), (40, 269), (42, 279), (44, 283), (709, 0)],
  [(7, 241), (26, 245), (39, 249), (52, 259), (68, 265), (76, 269), (77, 271), (78, 275), (79, 279), (723, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(784, 267), (366, 673), (403, 691), (781, 0)],
  [(784, 267), (14, 241), (31, 245), (44, 249), (60, 259), (74, 265), (86, 271), (91, 273), (95, 281), (714, 0)],
  [(24, 245), (62, 265), (64, 275), (723, 0)],
  [(745, 707), (769, 287), (771, 681), (773, 697), (786, 283), (17, 243), (22, 257), (25, 263), (27, 269), (32, 285), (709, 698), (785, 0)],
  [(784, 267), (787, 261), (788, 245), (713, 264), (65, 263), (70, 275), (715, 0)],
  [(745, 707), (769, 287), (771, 681), (773, 697), (786, 283), (21, 243), (48, 257), (63, 261), (67, 263), (81, 269), (87, 285), (709, 698), (785, 0)],
  [(784, 267), (790, 271), (789, 268), (27, 245), (69, 265), (713, 0)],
  [(791, 682), (359, 673), (380, 687), (381, 691), (382, 695), (389, 713), (749, 857), (760, 0)],
  [(745, 707), (367, 673), (385, 683), (395, 687), (404, 691), (412, 695), (419, 699), (423, 711), (712, 0)],
  [(745, 707), (368, 673), (386, 683), (396, 687), (405, 691), (413, 695), (420, 699), (425, 711), (712, 0)],
  [(784, 267), (793, 703), (794, 705), (791, 276), (28, 245), (71, 265), (83, 271), (89, 273), (714, 0)],
  [(795, 280), (30, 245), (73, 265), (82, 269), (85, 271), (93, 275), (723, 0)],
  [(786, 283), (793, 703), (794, 705), (796, 248), (18, 243), (35, 257), (37, 261), (38, 263), (40, 269), (41, 277), (43, 281), (45, 285), (770, 691), (772, 673), (783, 0)],
  [(784, 267), (797, 278), (29, 245), (42, 249), (72, 265), (84, 271), (90, 273), (94, 281), (714, 0)],
  [(793, 703), (794, 705), (366, 673), (384, 683), (394, 687), (403, 691), (777, 0)],
  [(750, 853), (439, 817), (461, 821), (472, 829), (480, 831), (497, 835), (506, 839), (524, 845), (527, 847), (538, 855), (729, 0)],
  [(640, 1111), (641, 1115), (642, 1119), (643, 1123), (644, 1127), (645, 1129), (646, 1131), (647, 1137), (648, 1139), (649, 1143), (650, 1145), (651, 1147), (707, 0)],
  [(747, 863), (748, 861), (750, 853), (800, 857), (801, 1109), (732, 1132), (662, 1115), (668, 1119), (674, 1123), (695, 1143), (696, 1145), (697, 1147), (707, 0)],
  [(800, 857), (432, 817), (454, 821), (473, 831), (484, 835), (485, 841), (486, 843), (487, 847), (488, 849), (719, 0)],
  [(801, 1109), (656, 1111), (664, 1115), (670, 1119), (676, 1123), (680, 1127), (685, 1129), (690, 1131), (694, 1133), (698, 1135), (699, 1137), (703, 1145), (730, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(800, 857), (434, 817), (456, 821), (474, 831), (489, 835), (501, 841), (502, 843), (503, 847), (504, 849), (719, 0)],
  [(800, 857), (440, 817), (462, 821), (481, 831), (498, 835), (512, 841), (519, 843), (528, 847), (534, 849), (719, 0)],
  [(793, 703), (794, 705), (364, 673), (382, 683), (392, 687), (401, 691), (777, 0)],
  [(803, 833), (804, 1139), (805, 837), (806, 859), (802, 1136), (663, 1115), (669, 1119), (675, 1123), (700, 1143), (701, 1145), (702, 1147), (722, 0)],
  [(804, 1139), (808, 1130), (661, 1115), (667, 1119), (673, 1123), (689, 1133), (691, 1143), (692, 1145), (693, 1147), (733, 0)],
  [(804, 1139), (809, 1128), (660, 1115), (666, 1119), (672, 1123), (684, 1131), (686, 1143), (687, 1145), (688, 1147), (722, 0)],
  [(745, 707), (771, 681), (793, 703), (794, 705), (799, 699), (359, 683), (360, 685), (361, 687), (362, 689), (363, 693), (370, 709), (371, 713), (372, 717), (373, 719), (737, 0)],
  [(745, 707), (771, 681), (793, 703), (794, 705), (799, 699), (811, 673), (777, 690), (390, 685), (399, 689), (400, 693), (407, 709), (408, 713), (409, 717), (410, 719), (737, 0)],
  [(745, 707), (769, 287), (773, 697), (786, 283), (793, 703), (794, 705), (799, 699), (807, 695), (0, 243), (2, 249), (3, 257), (5, 261), (8, 269), (11, 277), (12, 279), (13, 281), (735, 0)],
  [(745, 707), (769, 287), (773, 697), (786, 283), (793, 703), (794, 705), (799, 699), (807, 695), (811, 673), (812, 686), (391, 691), (398, 717), (813, 241), (798, 258), (19, 243), (36, 249), (47, 257), (49, 261), (53, 269), (57, 277), (58, 279), (59, 281), (735, 0)],
  [(793, 703), (794, 705), (800, 857), (807, 695), (652, 1123), (653, 1127), (654, 1129), (655, 1133), (657, 1143), (658, 1147), (811, 673), (814, 682), (380, 687), (381, 691), (389, 713), (760, 0)],
  [(793, 703), (794, 705), (800, 857), (807, 695), (359, 673), (380, 687), (381, 691), (389, 713), (760, 0)],
  [(793, 703), (794, 705), (799, 699), (800, 857), (807, 695), (436, 817), (478, 831), (494, 835), (508, 841), (754, 0)],
  [(748, 861), (769, 287), (786, 283), (800, 857), (817, 847), (438, 817), (460, 821), (496, 835), (510, 841), (517, 843), (736, 0)],
  [(748, 861), (769, 287), (786, 283), (800, 857), (817, 847), (19, 243), (34, 247), (47, 257), (49, 261), (50, 263), (53, 269), (55, 273), (56, 275), (57, 277), (58, 279), (815, 1111), (818, 855), (810, 828), (452, 821), (468, 841), (469, 843), (736, 0)],
  [(769, 287), (786, 283), (817, 847), (815, 1111), (819, 259), (798, 240), (0, 243), (1, 247), (3, 257), (5, 261), (6, 263), (8, 269), (9, 273), (10, 275), (11, 277), (12, 279), (13, 281), (15, 285), (818, 855), (810, 828), (452, 821), (467, 839), (468, 841), (469, 843), (731, 0)],
  [(748, 861), (769, 287), (786, 283), (800, 857), (817, 847), (1, 247), (6, 263), (9, 273), (736, 0)],
  [(748, 861), (769, 287), (786, 283), (800, 857), (817, 847), (821, 241), (797, 258), (34, 247), (50, 263), (55, 273), (736, 0)],
  [(10, 241), (56, 259), (798, 0)],
  [(823, 275), (820, 830), (453, 821), (475, 841), (476, 843), (822, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(817, 847), (815, 1111), (816, 683), (824, 816), (430, 829), (431, 831), (810, 0)],
  [(784, 267), (552, 963), (569, 967), (575, 971), (576, 981), (577, 985), (578, 989), (579, 993), (581, 1003), (582, 1005), (583, 1007), (739, 0)],
  [(784, 267), (826, 969), (739, 980), (544, 961), (560, 965), (589, 973), (597, 983), (598, 987), (599, 991), (600, 997), (740, 0)],
  [(168, 441), (186, 445), (199, 463), (705, 0)],
  [(763, 473), (164, 439), (183, 443), (226, 459), (727, 0)],
  [(167, 441), (179, 445), (718, 0)],
  [(763, 473), (160, 439), (171, 459), (727, 0)],
  [(763, 473), (828, 447), (829, 463), (830, 443), (831, 441), (705, 444), (161, 439), (189, 459), (727, 0)],
  [(763, 473), (163, 439), (182, 443), (198, 447), (225, 459), (234, 475), (708, 0)],
  [(763, 473), (833, 461), (832, 436), (143, 439), (145, 443), (147, 447), (151, 459), (157, 475), (708, 0)],
  [(149, 437), (169, 441), (187, 445), (202, 449), (212, 457), (213, 461), (214, 463), (215, 469), (216, 477), (705, 0)],
  [(763, 473), (835, 455), (565, 965), (611, 985), (620, 989), (637, 1005), (708, 0)],
  [(793, 703), (794, 705), (792, 258), (23, 245), (54, 271), (827, 0)],
  [(13, 241), (30, 245), (43, 249), (59, 259), (73, 265), (82, 269), (85, 271), (93, 275), (94, 279), (723, 0)],
  [(793, 703), (794, 705), (800, 857), (807, 695), (359, 673), (380, 687), (381, 691), (389, 713), (760, 0)],
  [(157, 437), (176, 441), (194, 445), (209, 449), (222, 457), (234, 461), (240, 463), (248, 469), (253, 477), (705, 0)],
  [(838, 281), (839, 683), (553, 963), (570, 967), (584, 971), (596, 1007), (823, 275), (837, 0)],
  [(550, 961), (568, 965), (583, 969), (596, 973), (606, 983), (616, 987), (626, 991), (631, 993), (636, 997), (639, 1005), (740, 0)],
  [(546, 961), (562, 965), (578, 969), (591, 973), (602, 983), (613, 987), (617, 991), (618, 993), (619, 997), (621, 1005), (740, 0)],
  [(543, 961), (559, 965), (585, 983), (586, 987), (740, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(793, 703), (794, 705), (838, 281), (839, 683), (842, 1007), (843, 989), (554, 963), (571, 967), (601, 985), (604, 1003), (792, 258), (823, 275), (50, 263), (837, 0)],
  [(541, 961), (551, 965), (555, 987), (740, 0)],
  [(793, 703), (794, 705), (838, 281), (839, 683), (842, 1007), (843, 989), (572, 967), (607, 985), (615, 1003), (792, 258), (823, 275), (50, 263), (837, 0)],
  [(542, 961), (558, 965), (740, 0)],
  [(793, 703), (794, 705), (838, 281), (839, 683), (842, 1007), (843, 989), (545, 985), (548, 1003), (792, 258), (823, 275), (50, 263), (837, 0)],
  [(784, 267), (793, 703), (794, 705), (838, 281), (839, 683), (842, 1007), (843, 989), (792, 258), (823, 275), (23, 245), (50, 263), (54, 271), (826, 969), (844, 971), (845, 983), (846, 963), (847, 987), (848, 967), (849, 961), (740, 964), (560, 981), (561, 985), (566, 1003), (739, 0)],
  [(769, 287), (786, 283), (817, 847), (838, 281), (839, 683), (433, 817), (455, 821), (490, 839), (491, 841), (492, 843), (823, 275), (731, 0)],
  [(839, 683), (11, 241), (57, 259), (798, 0)],
  [(804, 1139), (839, 683), (852, 277), (798, 240), (823, 275), (0, 243), (1, 247), (3, 257), (5, 261), (6, 263), (8, 269), (9, 273), (12, 279), (15, 285), (818, 855), (851, 835), (815, 1111), (825, 1126), (659, 1115), (665, 1119), (671, 1123), (677, 1129), (678, 1131), (679, 1137), (681, 1143), (682, 1145), (683, 1147), (721, 0)],
  [(835, 455), (838, 281), (839, 683), (843, 989), (852, 277), (853, 258), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (826, 969), (850, 992), (563, 965), (609, 985), (834, 0)],
  [(270, 585), (288, 589), (305, 593), (317, 597), (327, 603), (338, 607), (347, 613), (348, 621), (349, 623), (706, 0)],
  [(766, 617), (840, 475), (855, 611), (257, 583), (276, 587), (294, 591), (300, 595), (301, 599), (303, 605), (304, 609), (725, 470), (768, 440), (174, 0)],
  [(766, 617), (840, 475), (855, 611), (767, 615), (856, 593), (706, 596), (258, 583), (277, 587), (295, 591), (308, 595), (313, 599), (315, 605), (316, 609), (738, 0)],
  [(763, 473), (766, 617), (838, 281), (839, 683), (840, 475), (852, 277), (853, 258), (855, 611), (857, 612), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (260, 583), (279, 587), (297, 591), (310, 595), (322, 599), (334, 605), (344, 609), (350, 615), (826, 969), (726, 470), (762, 440), (174, 0)],
  [(763, 473), (835, 455), (838, 281), (839, 683), (852, 277), (853, 258), (144, 437), (160, 439), (168, 447), (171, 459), (172, 461), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (727, 968), (826, 0)],
  [(763, 473), (766, 617), (838, 281), (839, 683), (840, 475), (852, 277), (853, 258), (855, 611), (259, 583), (278, 587), (296, 591), (309, 595), (321, 599), (333, 605), (337, 609), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (761, 462), (826, 969), (164, 439), (762, 0)],
  [(763, 473), (766, 617), (838, 281), (839, 683), (840, 475), (852, 277), (853, 258), (855, 611), (859, 441), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (860, 607), (826, 969), (857, 588), (256, 583), (275, 587), (282, 591), (283, 595), (284, 599), (286, 605), (287, 609), (717, 462), (762, 438), (164, 0)],
  [(861, 614), (290, 589), (340, 607), (767, 0)],
  [(766, 617), (840, 475), (855, 611), (859, 441), (862, 612), (260, 583), (279, 587), (289, 589), (297, 591), (310, 595), (322, 599), (334, 605), (339, 607), (344, 609), (350, 615), (858, 438), (717, 462), (164, 0)],
  [(145, 437), (167, 441), (179, 445), (180, 449), (181, 457), (182, 461), (183, 463), (184, 469), (185, 477), (705, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(763, 473), (835, 455), (838, 281), (839, 683), (852, 277), (853, 258), (864, 443), (146, 437), (161, 439), (186, 447), (188, 457), (189, 459), (190, 461), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (727, 968), (826, 0)],
  [(271, 585), (290, 589), (306, 593), (318, 597), (329, 603), (340, 607), (350, 613), (354, 621), (355, 623), (706, 0)],
  [(547, 961), (564, 965), (580, 969), (593, 973), (603, 983), (614, 987), (623, 991), (627, 993), (632, 997), (633, 1005), (740, 0)],
  [(548, 961), (566, 965), (581, 969), (594, 973), (604, 983), (615, 987), (624, 991), (630, 993), (634, 997), (638, 1005), (740, 0)],
  [(155, 437), (232, 461), (238, 463), (705, 0)],
  [(766, 617), (840, 475), (855, 611), (262, 583), (281, 587), (299, 591), (312, 595), (324, 599), (332, 603), (336, 605), (346, 609), (764, 0)],
  [(766, 617), (840, 475), (855, 611), (864, 443), (867, 995), (868, 1003), (859, 441), (869, 471), (870, 623), (863, 620), (261, 583), (280, 587), (292, 589), (298, 591), (311, 595), (323, 599), (335, 605), (342, 607), (345, 609), (352, 613), (725, 0)],
  [(153, 437), (173, 441), (191, 445), (206, 449), (219, 457), (230, 461), (237, 463), (243, 469), (244, 477), (705, 0)],
  [(267, 585), (285, 589), (302, 593), (314, 597), (320, 599), (325, 605), (326, 607), (328, 613), (331, 621), (332, 623), (724, 0)],
  [(873, 603), (266, 585), (284, 589), (301, 593), (313, 597), (321, 607), (322, 613), (323, 621), (324, 623), (706, 0)],
  [(835, 455), (872, 465), (150, 437), (170, 441), (188, 445), (203, 449), (217, 461), (218, 463), (220, 469), (223, 477), (224, 479), (718, 0)],
  [(838, 281), (839, 683), (842, 1007), (843, 989), (852, 277), (853, 258), (868, 1003), (557, 963), (574, 967), (588, 971), (610, 985), (628, 993), (635, 1005), (823, 275), (4, 241), (36, 249), (50, 263), (58, 279), (837, 0)],
  [(875, 457), (135, 437), (136, 441), (137, 445), (138, 449), (139, 461), (140, 463), (141, 469), (142, 477), (705, 0)],
  [(875, 457), (159, 437), (178, 441), (196, 445), (211, 449), (236, 461), (242, 463), (250, 469), (254, 477), (705, 0)],
  [(852, 277), (853, 258), (867, 995), (868, 1003), (872, 465), (875, 457), (876, 997), (877, 435), (878, 479), (4, 241), (36, 249), (58, 279), (854, 998), (850, 992), (629, 0)],
  [(838, 281), (839, 683), (842, 1007), (843, 989), (852, 277), (853, 258), (868, 1003), (556, 963), (573, 967), (587, 971), (608, 985), (622, 993), (625, 1005), (823, 275), (4, 241), (36, 249), (50, 263), (58, 279), (837, 0)],
  [(843, 989), (852, 277), (853, 258), (868, 1003), (876, 997), (880, 991), (4, 241), (36, 249), (50, 263), (58, 279), (850, 972), (590, 985), (841, 0)],
  [(763, 473), (766, 617), (838, 281), (839, 683), (840, 475), (852, 277), (853, 258), (855, 611), (864, 443), (866, 615), (867, 995), (868, 1003), (872, 465), (873, 603), (874, 599), (875, 457), (876, 997), (877, 435), (878, 479), (880, 991), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (859, 441), (865, 445), (826, 969), (869, 471), (871, 584), (870, 623), (255, 583), (263, 587), (264, 591), (265, 595), (268, 605), (269, 609), (273, 621), (765, 462), (762, 438), (164, 0)],
  [(763, 473), (835, 455), (838, 281), (839, 683), (852, 277), (853, 258), (864, 443), (867, 995), (868, 1003), (872, 465), (875, 457), (876, 997), (877, 435), (878, 479), (880, 991), (154, 437), (165, 439), (200, 447), (227, 459), (231, 461), (249, 477), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (727, 968), (826, 0)],
  [(763, 473), (835, 455), (838, 281), (839, 683), (852, 277), (853, 258), (864, 443), (867, 995), (868, 1003), (872, 465), (875, 457), (876, 997), (877, 435), (878, 479), (880, 991), (883, 469), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (882, 448), (826, 969), (148, 437), (162, 439), (197, 447), (204, 459), (205, 461), (727, 0)]
]

def hintsAtPart7 : Array (List (ℕ × ℕ)) := #[
  [(875, 457), (155, 437), (174, 441), (192, 445), (207, 449), (232, 461), (238, 463), (246, 469), (251, 477), (705, 0)],
  [(592, 993), (595, 1005), (881, 0)],
  [(880, 991), (885, 471), (886, 973), (879, 1004), (882, 998), (637, 0)],
  [(838, 281), (839, 683), (840, 475), (852, 277), (853, 258), (864, 443), (867, 995), (872, 465), (876, 997), (877, 435), (878, 479), (880, 991), (885, 471), (886, 973), (162, 439), (197, 447), (204, 459), (210, 477), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (884, 998), (826, 969), (836, 0)],
  [(835, 455), (864, 443), (872, 465), (875, 457), (877, 435), (878, 479), (888, 449), (887, 476), (158, 437), (166, 439), (177, 441), (195, 445), (228, 459), (235, 461), (241, 463), (245, 467), (743, 424), (100, 387), (104, 391), (109, 395), (127, 407), (129, 413), (131, 419), (134, 431), (704, 0)],
  [(839, 683), (852, 277), (853, 258), (889, 398), (823, 275), (4, 241), (23, 245), (36, 249), (47, 257), (51, 265), (53, 269), (54, 271), (58, 279), (97, 387), (101, 391), (105, 395), (112, 407), (113, 411), (115, 425), (116, 431), (744, 0)],
  [(838, 281), (839, 683), (840, 475), (843, 989), (852, 277), (853, 258), (864, 443), (867, 995), (872, 465), (876, 997), (877, 435), (878, 479), (880, 991), (885, 471), (886, 973), (888, 449), (890, 402), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (887, 476), (98, 387), (102, 391), (106, 395), (110, 399), (118, 411), (121, 425), (122, 431), (826, 969), (166, 439), (201, 447), (228, 459), (741, 998), (836, 0)],
  [(891, 416), (114, 399), (119, 403), (889, 0)],
  [(839, 683), (852, 277), (853, 258), (892, 422), (823, 275), (4, 241), (23, 245), (36, 249), (47, 257), (51, 265), (53, 269), (54, 271), (58, 279), (99, 387), (103, 391), (108, 395), (120, 403), (126, 407), (128, 411), (130, 417), (132, 425), (133, 431), (744, 0)],
  [(835, 455), (872, 465), (875, 457), (877, 435), (878, 479), (888, 449), (107, 395), (111, 399), (117, 403), (123, 419), (124, 423), (125, 425), (887, 476), (158, 437), (166, 439), (177, 441), (195, 445), (228, 459), (235, 461), (241, 463), (742, 0)],
  [(763, 473), (835, 455), (838, 281), (839, 683), (840, 475), (843, 989), (852, 277), (853, 258), (864, 443), (867, 995), (872, 465), (876, 997), (877, 435), (878, 479), (880, 991), (885, 471), (886, 973), (888, 449), (894, 405), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (887, 476), (826, 969), (166, 439), (201, 447), (228, 459), (708, 1004), (549, 961), (605, 983), (893, 0)],
  [(784, 267), (838, 281), (839, 683), (842, 1007), (843, 989), (852, 277), (853, 258), (868, 1003), (895, 964), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (551, 963), (558, 967), (559, 971), (560, 981), (563, 993), (567, 1005), (739, 0)],
  [(876, 997), (880, 991), (886, 973), (545, 961), (561, 965), (577, 969), (601, 983), (607, 987), (609, 993), (612, 1005), (740, 0)],
  [(838, 281), (839, 683), (840, 475), (852, 277), (853, 258), (864, 443), (867, 995), (872, 465), (876, 997), (877, 435), (878, 479), (880, 991), (885, 471), (886, 973), (897, 985), (823, 275), (4, 241), (23, 245), (36, 249), (50, 263), (54, 271), (58, 279), (896, 468), (826, 969), (165, 439), (200, 447), (227, 459), (883, 998), (836, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 825 then (if i < 785 then (if i < 765 then hintsAtPart0[i-745]?.getD [] else hintsAtPart1[i-765]?.getD []) else (if i < 805 then hintsAtPart2[i-785]?.getD [] else hintsAtPart3[i-805]?.getD [])) else (if i < 865 then (if i < 845 then hintsAtPart4[i-825]?.getD [] else hintsAtPart5[i-845]?.getD []) else (if i < 885 then hintsAtPart6[i-865]?.getD [] else hintsAtPart7[i-885]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (745+i)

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
theorem allSeedsChunk560 : (List.range' 560 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk576 : (List.range' 576 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk592 : (List.range' 592 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk608 : (List.range' 608 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk624 : (List.range' 624 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk640 : (List.range' 640 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk656 : (List.range' 656 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk672 : (List.range' 672 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk688 : (List.range' 688 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk704 : (List.range' 704 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk720 : (List.range' 720 16).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allSeedsChunk736 : (List.range' 736 9).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 745) : testSeed i = true := by
  have partition : List.range 745 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 16) ++ (List.range' 464 16) ++ (List.range' 480 16) ++ (List.range' 496 16) ++ (List.range' 512 16) ++ (List.range' 528 16) ++ (List.range' 544 16) ++ (List.range' 560 16) ++ (List.range' 576 16) ++ (List.range' 592 16) ++ (List.range' 608 16) ++ (List.range' 624 16) ++ (List.range' 640 16) ++ (List.range' 656 16) ++ (List.range' 672 16) ++ (List.range' 688 16) ++ (List.range' 704 16) ++ (List.range' 720 16) ++ (List.range' 736 9) := by decide +kernel
  have all : (List.range 745).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432, allSeedsChunk448, allSeedsChunk464, allSeedsChunk480, allSeedsChunk496, allSeedsChunk512, allSeedsChunk528, allSeedsChunk544, allSeedsChunk560, allSeedsChunk576, allSeedsChunk592, allSeedsChunk608, allSeedsChunk624, allSeedsChunk640, allSeedsChunk656, allSeedsChunk672, allSeedsChunk688, allSeedsChunk704, allSeedsChunk720, allSeedsChunk736]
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
theorem allRupChunk132 : (List.range' 132 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk144 : (List.range' 144 10).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 154) : testRup i = true := by
  have partition : List.range 154 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 12) ++ (List.range' 132 12) ++ (List.range' 144 10) := by decide +kernel
  have all : (List.range 154).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120, allRupChunk132, allRupChunk144]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 745 898 allSeeds
  · intro j lo hi
    have check := allRup (j-745) (by omega)
    have e : 745+(j-745) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30669_aux

theorem PEqualNP.Outside.L_lib_30669 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [3, 15], [16, 17], [5, 6], [6, 7], [7, 18], [19, 20], [21, 22], [0, 10], [0, 23], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4], [4, 5, 17], [4, 5], [7, 8], [8, 9, 20], [8, 9], [9, 10, 22], [9, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 24 →
      (∀ v : ℕ, v < 24 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 24 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 21 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30669_aux.verified M hM
