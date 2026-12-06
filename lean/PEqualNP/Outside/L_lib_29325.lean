import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_29325_aux
def base : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 5], [5, 14], [6, 7], [7, 8], [8, 9], [9, 15], [10, 16], [0, 1], [1, 2, 12], [1, 2], [3, 4], [5, 6], [9, 10], [0, 10]]
def n : ℕ := 17
def s : ℕ := 1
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
  [71, 77],
  [71, 79],
  [71, 81],
  [71, 83],
  [71, 85],
  [71, 89],
  [71, 97],
  [71, 99],
  [77, 79],
  [77, 83],
  [77, 93],
  [79, 89],
  [79, 93],
  [79, 97],
  [79, 99],
  [83, 89],
  [83, 93],
  [83, 97],
  [83, 99],
  [91, 93]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [93, 97],
  [137, 139],
  [137, 143],
  [137, 149],
  [137, 153],
  [137, 157],
  [137, 167],
  [139, 141],
  [139, 149],
  [139, 151],
  [139, 153],
  [139, 155],
  [139, 159],
  [139, 163],
  [139, 167],
  [139, 169],
  [141, 143],
  [141, 149],
  [141, 151],
  [141, 153]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [141, 157],
  [141, 159],
  [141, 167],
  [143, 149],
  [143, 151],
  [143, 153],
  [143, 155],
  [143, 159],
  [143, 163],
  [143, 167],
  [143, 169],
  [149, 151],
  [149, 155],
  [149, 157],
  [149, 159],
  [149, 161],
  [149, 163],
  [149, 169],
  [151, 153],
  [151, 157]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [151, 159],
  [151, 167],
  [153, 155],
  [153, 157],
  [153, 159],
  [153, 161],
  [153, 163],
  [153, 169],
  [155, 157],
  [155, 167],
  [157, 159],
  [157, 163],
  [157, 167],
  [157, 169],
  [159, 161],
  [159, 167],
  [161, 167],
  [163, 167],
  [167, 169],
  [205, 211]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [205, 215],
  [205, 225],
  [205, 235],
  [209, 211],
  [209, 215],
  [209, 225],
  [209, 235],
  [211, 213],
  [211, 223],
  [211, 225],
  [211, 229],
  [211, 231],
  [211, 233],
  [211, 235],
  [211, 237],
  [213, 215],
  [213, 225],
  [213, 235],
  [215, 223],
  [215, 225]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [215, 229],
  [215, 231],
  [215, 233],
  [215, 235],
  [215, 237],
  [223, 225],
  [223, 235],
  [225, 229],
  [225, 231],
  [225, 233],
  [225, 237],
  [229, 235],
  [231, 235],
  [233, 235],
  [235, 237],
  [239, 243],
  [239, 247],
  [239, 251],
  [239, 259],
  [239, 261]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [239, 263],
  [239, 265],
  [239, 267],
  [239, 269],
  [239, 271],
  [243, 247],
  [243, 251],
  [243, 259],
  [243, 261],
  [243, 263],
  [243, 265],
  [243, 267],
  [243, 269],
  [243, 271],
  [247, 251],
  [247, 259],
  [247, 261],
  [247, 263],
  [247, 265],
  [247, 267]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [247, 269],
  [247, 271],
  [251, 259],
  [251, 261],
  [251, 263],
  [251, 265],
  [251, 267],
  [251, 269],
  [251, 271],
  [259, 263],
  [259, 265],
  [259, 267],
  [259, 271],
  [261, 263],
  [261, 265],
  [261, 267],
  [261, 269],
  [261, 271],
  [263, 265],
  [263, 267]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [265, 267],
  [265, 269],
  [265, 271],
  [267, 269],
  [267, 271],
  [269, 271],
  [307, 309],
  [307, 313],
  [307, 317],
  [307, 321],
  [307, 331],
  [309, 311],
  [309, 315],
  [309, 319],
  [309, 323],
  [309, 329],
  [309, 333],
  [309, 335],
  [309, 337],
  [311, 313]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [311, 317],
  [311, 321],
  [311, 331],
  [313, 315],
  [313, 319],
  [313, 323],
  [313, 329],
  [313, 333],
  [313, 335],
  [313, 337],
  [315, 317],
  [315, 321],
  [315, 331],
  [317, 319],
  [317, 323],
  [317, 329],
  [317, 333],
  [317, 335],
  [317, 337],
  [319, 321]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [319, 331],
  [321, 323],
  [321, 329],
  [321, 333],
  [321, 335],
  [321, 337],
  [323, 331],
  [329, 331],
  [331, 333],
  [331, 335],
  [331, 337],
  [345, 347],
  [345, 351],
  [345, 355],
  [345, 359],
  [345, 373],
  [347, 349],
  [347, 351],
  [347, 353],
  [347, 355]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [347, 359],
  [347, 363],
  [347, 365],
  [347, 367],
  [347, 369],
  [347, 373],
  [349, 351],
  [349, 355],
  [349, 359],
  [349, 373],
  [351, 353],
  [351, 355],
  [351, 359],
  [351, 363],
  [351, 365],
  [351, 367],
  [351, 369],
  [351, 373],
  [353, 355],
  [353, 359]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [353, 373],
  [355, 359],
  [355, 363],
  [355, 365],
  [355, 367],
  [355, 369],
  [355, 373],
  [359, 363],
  [359, 365],
  [359, 367],
  [359, 369],
  [363, 365],
  [363, 373],
  [365, 373],
  [367, 373],
  [369, 373],
  [415, 417],
  [415, 421],
  [415, 429],
  [415, 431]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [415, 435],
  [415, 437],
  [415, 439],
  [417, 419],
  [417, 423],
  [417, 429],
  [417, 431],
  [417, 439],
  [419, 429],
  [419, 431],
  [419, 435],
  [419, 437],
  [419, 439],
  [421, 429],
  [421, 431],
  [423, 429],
  [423, 431],
  [423, 435],
  [423, 437],
  [423, 439]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [429, 435],
  [429, 437],
  [431, 435],
  [431, 437],
  [435, 439],
  [445, 453],
  [445, 455],
  [445, 457],
  [445, 459],
  [445, 463],
  [445, 471],
  [445, 473],
  [453, 463],
  [453, 465],
  [453, 471],
  [453, 473],
  [455, 463],
  [455, 465],
  [455, 471],
  [455, 473]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [457, 463],
  [457, 465],
  [457, 471],
  [457, 473],
  [459, 465],
  [459, 471],
  [463, 465],
  [463, 471],
  [465, 471],
  [465, 473],
  [467, 471],
  [471, 473],
  [477, 483],
  [477, 491],
  [477, 493],
  [477, 497],
  [477, 507],
  [479, 491],
  [479, 493],
  [479, 497]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [479, 507],
  [481, 483],
  [481, 491],
  [481, 493],
  [481, 497],
  [481, 507],
  [483, 491],
  [483, 493],
  [483, 495],
  [483, 497],
  [483, 499],
  [483, 501],
  [483, 503],
  [483, 507],
  [483, 509],
  [491, 497],
  [491, 499],
  [491, 507],
  [493, 497],
  [493, 499]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [493, 507],
  [495, 497],
  [495, 507],
  [497, 499],
  [497, 501],
  [497, 503],
  [497, 509],
  [499, 507],
  [501, 507],
  [503, 507],
  [507, 509],
  [547, 549],
  [547, 553],
  [547, 557],
  [547, 561],
  [547, 571],
  [547, 573],
  [547, 575],
  [549, 551],
  [549, 555]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [549, 557],
  [549, 559],
  [549, 569],
  [549, 575],
  [551, 553],
  [551, 557],
  [551, 561],
  [551, 571],
  [551, 573],
  [551, 575],
  [553, 555],
  [553, 557],
  [553, 559],
  [553, 567],
  [553, 569],
  [553, 575],
  [555, 557],
  [555, 561],
  [555, 571],
  [555, 573]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [555, 575],
  [557, 559],
  [557, 567],
  [557, 569],
  [557, 571],
  [557, 573],
  [557, 575],
  [559, 561],
  [559, 571],
  [559, 573],
  [559, 575],
  [561, 567],
  [561, 569],
  [567, 569],
  [567, 573],
  [567, 575],
  [569, 571],
  [569, 573],
  [569, 575],
  [571, 575]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [573, 575],
  [346, 350, 354, 358, 362, 372],
  [548, 552, 556, 560, 568, 570, 572, 574],
  [142, 148, 152, 156, 166, 344, 348, 354, 358, 362, 364, 366, 372],
  [344, 348, 354, 358, 362, 364, 366, 368, 372, 482, 492, 496, 506],
  [76, 78, 80, 82, 84, 88, 96, 98, 344, 358, 362, 364, 372],
  [346, 350, 354, 358, 364, 372],
  [222, 224, 234, 236, 344, 346, 348, 350, 352, 362, 364, 366, 368],
  [344, 358, 362, 364, 366, 372, 452, 454, 456, 458, 462, 470, 472],
  [210, 214, 224, 234, 344, 348, 352, 358, 362, 364, 366, 368, 372],
  [306, 310, 314, 318, 322, 328, 332, 334, 336],
  [70, 76, 88, 92, 96, 98, 476, 480, 490, 492, 494, 498, 508],
  [138, 142, 150, 156, 158, 238, 242, 246, 250, 262, 264, 268, 270],
  [70, 76, 78, 82, 90, 96, 238, 242, 250, 258, 262, 268, 270],
  [238, 242, 250, 258, 262, 264, 266, 268, 270, 444, 452, 456, 464],
  [204, 208, 222, 224, 228, 230, 234, 236, 444, 452, 454, 464, 470],
  [70, 76, 78, 82, 92, 238, 242, 250, 258, 260, 266, 268, 270],
  [548, 552, 556, 560, 566, 570, 572, 574],
  [242, 246, 250, 260, 264, 266, 270, 546, 550, 554, 558, 568, 574],
  [238, 242, 246, 250, 262, 264, 266, 268, 270]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [204, 208, 212, 222, 228, 230, 232, 236, 478, 482, 496, 498, 506],
  [138, 142, 148, 156, 158, 166, 204, 208, 212, 222, 228, 230, 236],
  [344, 348, 358, 362, 364, 366, 368, 372, 482, 490, 492, 496, 506],
  [214, 224, 234, 344, 346, 348, 352, 358, 362, 364, 366, 368, 372],
  [250, 268, 270, 546, 548, 550, 552, 554, 558, 566, 568, 570, 572],
  [138, 142, 148, 150, 156, 160, 238, 242, 246, 260, 264, 268, 270],
  [444, 462, 464, 470, 476, 480, 490, 492, 494, 500, 502, 506, 508],
  [204, 210, 214, 222, 228, 236, 416, 420, 428, 430, 434, 436, 438],
  [238, 242, 246, 250, 260, 264, 266, 268, 308, 312, 316, 320, 330],
  [238, 246, 250, 262, 264, 266, 270, 414, 418, 422, 428, 430, 438],
  [238, 242, 246, 250, 260, 264, 266, 270],
  [238, 242, 246, 258, 260, 264, 266, 268, 270, 478, 482, 490, 500],
  [238, 242, 258, 260, 262, 264, 268, 270, 444, 452, 454, 456, 470],
  [238, 258, 260, 262, 268, 270, 414, 416, 418, 420, 422, 434, 436],
  [268, 270, 546, 548, 550, 552, 554, 556, 558, 566, 568, 570, 572],
  [258, 268, 270, 344, 346, 348, 350, 352, 354, 362, 364, 366, 368],
  [344, 346, 348, 362, 364, 366, 368, 372, 490, 492, 494, 496, 506],
  [414, 416, 428, 430, 434, 436, 476, 490, 492, 494, 500, 506, 508],
  [416, 428, 430, 434, 436, 476, 482, 490, 492, 494, 500, 506, 508],
  [246, 250, 266, 268, 270, 546, 548, 550, 554, 558, 566, 568, 570]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [136, 140, 148, 150, 152, 154, 158, 162, 166, 168, 444, 462, 466],
  [416, 428, 430, 434, 436, 438, 476, 482, 490, 492, 494, 500, 508],
  [238, 250, 262, 266, 268, 270, 414, 416, 418, 422, 428, 430, 434],
  [70, 78, 82, 92, 238, 242, 246, 250, 258, 260, 266, 268, 270],
  [136, 138, 140, 150, 154, 158, 160, 162, 168, 344, 350, 354, 358, 362, 364, 366, 368, 372, 454, 458, 462, 472],
  [444, 462, 464, 470, 472, 476, 480, 490, 492, 494, 500, 502, 508],
  [365],
  [159, 344, 372, 348, 354, 358, 362, 366],
  [313],
  [317],
  [139, 466, 462, 444],
  [268, 258, 320, 330, 350, 344, 346, 348, 308, 352, 354, 362, 366, 368],
  [269],
  [321],
  [159, 242, 238, 270, 246, 260, 264],
  [141, 238, 242, 270, 264, 262, 246, 250],
  [157, 466, 444, 462],
  [150, 462, 444, 158, 466, 238, 242, 246, 250, 262, 264, 270],
  [507, 464, 470, 444, 462, 472],
  [235, 156, 158, 138, 166, 142, 148]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [223, 352, 344, 346, 348, 234, 358, 362, 366, 368, 372],
  [224, 352, 344, 346, 348, 234, 358, 362, 366, 368, 372, 350],
  [358, 372, 156, 138, 166, 142, 148, 344, 346, 348, 362, 366, 368, 158, 152],
  [349],
  [225, 166, 156, 138, 158, 142, 148, 222],
  [166, 148, 156, 138, 142, 158, 344, 346, 352, 358, 362, 366, 368, 372],
  [491, 208, 222, 228, 230, 212, 236, 232, 204],
  [482, 496, 222, 228, 230, 212, 236, 232, 506, 208, 204, 354, 362, 358, 366, 368, 372, 344],
  [309],
  [497, 462, 472, 444, 470, 464],
  [233, 346, 344, 352, 358, 362, 366, 368, 372],
  [229, 344, 346, 352, 358, 362, 366, 368, 372],
  [213, 344, 346, 352, 358, 362, 366, 368, 372],
  [345],
  [549, 242, 250, 264, 266, 270, 260, 246],
  [569],
  [570, 572, 548, 556, 552, 566, 270, 574],
  [225, 204, 436, 228, 222, 236, 420, 428, 430, 434, 416, 438],
  [205, 346, 352, 358, 362, 366, 368, 372],
  [235, 228, 436, 420, 204, 428, 430, 434, 416, 438]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [363],
  [270, 352, 346, 354, 350, 366, 368],
  [331],
  [359],
  [350, 354, 346],
  [271],
  [238, 242, 266, 246, 264, 250],
  [225, 222, 228, 204, 436, 420, 428, 430, 434, 416, 438],
  [551],
  [547],
  [373],
  [259],
  [571, 250, 242, 260, 266, 246, 264],
  [557, 250],
  [575],
  [552, 548, 572, 556, 570],
  [463, 238, 260, 262, 264, 242],
  [366, 156, 138, 142, 158, 148, 166, 152],
  [367],
  [148, 166, 156, 142, 346, 354]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [429, 414, 416, 422, 238, 262, 418, 434, 260],
  [507, 428, 434, 416, 438, 430, 436],
  [497, 436, 416, 434, 430, 506, 428],
  [215, 496, 478, 482, 506, 498],
  [231, 368, 346, 352],
  [235, 478, 482, 506, 498, 496],
  [496, 506, 482, 346, 354],
  [445],
  [473, 224, 222, 234, 208, 204, 230, 236, 228],
  [347, 464, 462, 470, 236, 230, 208, 222, 204, 228, 234, 214, 224],
  [483, 464, 462, 470, 472],
  [355, 224, 234],
  [346, 224, 214, 234],
  [464, 482, 208, 230, 232, 354, 212, 236, 222, 204, 228, 368, 462, 470, 472],
  [465],
  [225, 354, 368, 462, 470, 472],
  [347, 472, 462, 470],
  [234, 506, 482, 496, 346],
  [472, 462, 470],
  [506, 482, 228, 212, 232, 236, 222, 230, 496, 208, 204, 368]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [559],
  [548, 570, 266, 246, 250, 552],
  [473, 242, 238, 260, 262, 264],
  [267, 466, 462],
  [264, 242, 250, 238, 471],
  [151],
  [346, 368, 142, 166, 148, 158, 138, 156],
  [368, 148, 158, 454, 458, 462, 472, 142, 166, 138, 156],
  [369],
  [70, 78, 82, 76, 238, 242, 250, 260, 266, 96, 262],
  [78, 82, 76, 88, 96, 238, 242, 250, 260, 266, 262],
  [79, 508, 498, 494, 476, 480, 490, 492],
  [76, 96, 70, 476, 480, 490, 492, 494, 498, 508, 238, 242, 250, 260, 266, 262],
  [77, 70, 78, 238, 242, 246, 250, 260, 266],
  [70, 476, 242, 246, 250, 260, 266, 238, 480, 490, 492, 494, 498, 508, 262],
  [507, 250, 246, 242, 260, 266, 238, 262],
  [71],
  [263],
  [261],
  [481]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [477],
  [483, 246, 238, 242, 250, 490, 492, 266],
  [246, 506, 238, 242, 250, 490, 492, 266],
  [264, 250, 242, 238, 266],
  [250, 242, 238, 490, 492, 266],
  [482, 506, 490, 251, 492],
  [482, 242, 266, 238, 490, 492],
  [149, 350, 472, 354, 462],
  [143, 466, 462],
  [242, 266, 492, 490, 238],
  [483, 346],
  [435, 264, 250, 246, 266, 238],
  [422, 428, 250, 264, 266, 238, 246, 418, 430, 414],
  [428, 418, 492, 430, 414, 266, 238, 490],
  [418, 430, 238, 492, 414, 266, 490],
  [430, 414, 492, 490, 238, 266],
  [414, 266, 492, 490, 238],
  [462, 347, 500, 492, 506, 490, 494, 502, 508],
  [548, 570, 246, 266, 250],
  [236, 222, 430, 428, 228, 204, 434, 420, 416, 436, 438, 454, 470, 230, 452]
]

def rowsAtPart28 : Array (List ℕ) := #[
  [222, 204, 430, 428, 228, 352, 434, 420, 416, 436, 438, 454, 470, 230, 452],
  [204, 230, 430, 428, 228, 434, 420, 416, 436, 438, 454, 470, 352, 452],
  [205, 352],
  [211, 430, 428, 452, 434, 420, 416, 436, 438, 454, 470],
  [228, 224, 352, 430, 428, 434, 420, 416, 436, 438, 454, 470, 452],
  [224, 352, 430, 428, 434, 420, 416, 436, 438, 454, 470, 452],
  [266, 238, 490, 492],
  [238, 492, 490],
  [239],
  [225],
  [493, 228, 204],
  [492],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 500 then (if i < 460 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else rowsAtPart22[i-440]?.getD []) else (if i < 480 then rowsAtPart23[i-460]?.getD [] else rowsAtPart24[i-480]?.getD [])) else (if i < 540 then (if i < 520 then rowsAtPart25[i-500]?.getD [] else rowsAtPart26[i-520]?.getD []) else (if i < 560 then rowsAtPart27[i-540]?.getD [] else rowsAtPart28[i-560]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 2, 1, 4),
  (1, 2, 1, 5),
  (1, 2, 1, 6),
  (1, 2, 1, 7),
  (1, 2, 1, 8),
  (1, 2, 1, 10),
  (1, 2, 1, 14),
  (1, 2, 1, 15),
  (1, 2, 4, 5),
  (1, 2, 4, 7),
  (1, 2, 4, 12),
  (1, 2, 5, 10),
  (1, 2, 5, 12),
  (1, 2, 5, 14),
  (1, 2, 5, 15),
  (1, 2, 7, 10),
  (1, 2, 7, 12),
  (1, 2, 7, 14),
  (1, 2, 7, 15),
  (1, 2, 11, 12)
]

def keysAtPart1 : Array (Key) := #[
  (1, 2, 12, 14),
  (1, 4, 0, 1),
  (1, 4, 0, 3),
  (1, 4, 0, 6),
  (1, 4, 0, 8),
  (1, 4, 0, 10),
  (1, 4, 0, 15),
  (1, 4, 1, 2),
  (1, 4, 1, 6),
  (1, 4, 1, 7),
  (1, 4, 1, 8),
  (1, 4, 1, 9),
  (1, 4, 1, 11),
  (1, 4, 1, 13),
  (1, 4, 1, 15),
  (1, 4, 1, 16),
  (1, 4, 2, 3),
  (1, 4, 2, 6),
  (1, 4, 2, 7),
  (1, 4, 2, 8)
]

def keysAtPart2 : Array (Key) := #[
  (1, 4, 2, 10),
  (1, 4, 2, 11),
  (1, 4, 2, 15),
  (1, 4, 3, 6),
  (1, 4, 3, 7),
  (1, 4, 3, 8),
  (1, 4, 3, 9),
  (1, 4, 3, 11),
  (1, 4, 3, 13),
  (1, 4, 3, 15),
  (1, 4, 3, 16),
  (1, 4, 6, 7),
  (1, 4, 6, 9),
  (1, 4, 6, 10),
  (1, 4, 6, 11),
  (1, 4, 6, 12),
  (1, 4, 6, 13),
  (1, 4, 6, 16),
  (1, 4, 7, 8),
  (1, 4, 7, 10)
]

def keysAtPart3 : Array (Key) := #[
  (1, 4, 7, 11),
  (1, 4, 7, 15),
  (1, 4, 8, 9),
  (1, 4, 8, 10),
  (1, 4, 8, 11),
  (1, 4, 8, 12),
  (1, 4, 8, 13),
  (1, 4, 8, 16),
  (1, 4, 9, 10),
  (1, 4, 9, 15),
  (1, 4, 10, 11),
  (1, 4, 10, 13),
  (1, 4, 10, 15),
  (1, 4, 10, 16),
  (1, 4, 11, 12),
  (1, 4, 11, 15),
  (1, 4, 12, 15),
  (1, 4, 13, 15),
  (1, 4, 15, 16),
  (1, 6, 0, 3)
]

def keysAtPart4 : Array (Key) := #[
  (1, 6, 0, 5),
  (1, 6, 0, 10),
  (1, 6, 0, 15),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 10),
  (1, 6, 2, 15),
  (1, 6, 3, 4),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 12),
  (1, 6, 3, 13),
  (1, 6, 3, 14),
  (1, 6, 3, 15),
  (1, 6, 3, 16),
  (1, 6, 4, 5),
  (1, 6, 4, 10),
  (1, 6, 4, 15),
  (1, 6, 5, 9),
  (1, 6, 5, 10)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 14),
  (1, 6, 5, 15),
  (1, 6, 5, 16),
  (1, 6, 9, 10),
  (1, 6, 9, 15),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 14),
  (1, 6, 10, 16),
  (1, 6, 12, 15),
  (1, 6, 13, 15),
  (1, 6, 14, 15),
  (1, 6, 15, 16),
  (1, 7, 0, 2),
  (1, 7, 0, 4),
  (1, 7, 0, 6),
  (1, 7, 0, 10),
  (1, 7, 0, 11)
]

def keysAtPart6 : Array (Key) := #[
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 0, 15),
  (1, 7, 0, 16),
  (1, 7, 2, 4),
  (1, 7, 2, 6),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 12),
  (1, 7, 2, 13),
  (1, 7, 2, 14),
  (1, 7, 2, 15),
  (1, 7, 2, 16),
  (1, 7, 4, 6),
  (1, 7, 4, 10),
  (1, 7, 4, 11),
  (1, 7, 4, 12),
  (1, 7, 4, 13),
  (1, 7, 4, 14)
]

def keysAtPart7 : Array (Key) := #[
  (1, 7, 4, 15),
  (1, 7, 4, 16),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 12),
  (1, 7, 6, 13),
  (1, 7, 6, 14),
  (1, 7, 6, 15),
  (1, 7, 6, 16),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 10, 16),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 14),
  (1, 7, 11, 15),
  (1, 7, 11, 16),
  (1, 7, 12, 13),
  (1, 7, 12, 14)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 13, 14),
  (1, 7, 13, 15),
  (1, 7, 13, 16),
  (1, 7, 14, 15),
  (1, 7, 14, 16),
  (1, 7, 15, 16),
  (1, 9, 0, 1),
  (1, 9, 0, 3),
  (1, 9, 0, 5),
  (1, 9, 0, 7),
  (1, 9, 0, 12),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 11),
  (1, 9, 1, 13),
  (1, 9, 1, 14),
  (1, 9, 1, 15),
  (1, 9, 2, 3)
]

def keysAtPart9 : Array (Key) := #[
  (1, 9, 2, 5),
  (1, 9, 2, 7),
  (1, 9, 2, 12),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 11),
  (1, 9, 3, 13),
  (1, 9, 3, 14),
  (1, 9, 3, 15),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 12),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 11),
  (1, 9, 5, 13),
  (1, 9, 5, 14),
  (1, 9, 5, 15),
  (1, 9, 6, 7)
]

def keysAtPart10 : Array (Key) := #[
  (1, 9, 6, 12),
  (1, 9, 7, 8),
  (1, 9, 7, 11),
  (1, 9, 7, 13),
  (1, 9, 7, 14),
  (1, 9, 7, 15),
  (1, 9, 8, 12),
  (1, 9, 11, 12),
  (1, 9, 12, 13),
  (1, 9, 12, 14),
  (1, 9, 12, 15),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 16),
  (1, 10, 3, 4),
  (1, 10, 3, 5),
  (1, 10, 3, 6),
  (1, 10, 3, 7)
]

def keysAtPart11 : Array (Key) := #[
  (1, 10, 3, 9),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 14),
  (1, 10, 3, 16),
  (1, 10, 4, 5),
  (1, 10, 4, 7),
  (1, 10, 4, 9),
  (1, 10, 4, 16),
  (1, 10, 5, 6),
  (1, 10, 5, 7),
  (1, 10, 5, 9),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 14),
  (1, 10, 5, 16),
  (1, 10, 6, 7),
  (1, 10, 6, 9)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 6, 16),
  (1, 10, 7, 9),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 14),
  (1, 10, 7, 16),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 14),
  (1, 10, 11, 12),
  (1, 10, 11, 16),
  (1, 10, 12, 16),
  (1, 10, 13, 16),
  (1, 10, 14, 16),
  (1, 12, 3, 4),
  (1, 12, 3, 6),
  (1, 12, 3, 10),
  (1, 12, 3, 11)
]

def keysAtPart13 : Array (Key) := #[
  (1, 12, 3, 13),
  (1, 12, 3, 14),
  (1, 12, 3, 15),
  (1, 12, 4, 5),
  (1, 12, 4, 7),
  (1, 12, 4, 10),
  (1, 12, 4, 11),
  (1, 12, 4, 15),
  (1, 12, 5, 10),
  (1, 12, 5, 11),
  (1, 12, 5, 13),
  (1, 12, 5, 14),
  (1, 12, 5, 15),
  (1, 12, 6, 10),
  (1, 12, 6, 11),
  (1, 12, 7, 10),
  (1, 12, 7, 11),
  (1, 12, 7, 13),
  (1, 12, 7, 14),
  (1, 12, 7, 15)
]

def keysAtPart14 : Array (Key) := #[
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 11, 13),
  (1, 12, 11, 14),
  (1, 12, 13, 15),
  (1, 13, 1, 5),
  (1, 13, 1, 6),
  (1, 13, 1, 7),
  (1, 13, 1, 8),
  (1, 13, 1, 10),
  (1, 13, 1, 14),
  (1, 13, 1, 15),
  (1, 13, 5, 10),
  (1, 13, 5, 11),
  (1, 13, 5, 14),
  (1, 13, 5, 15),
  (1, 13, 6, 10),
  (1, 13, 6, 11),
  (1, 13, 6, 14),
  (1, 13, 6, 15)
]

def keysAtPart15 : Array (Key) := #[
  (1, 13, 7, 10),
  (1, 13, 7, 11),
  (1, 13, 7, 14),
  (1, 13, 7, 15),
  (1, 13, 8, 11),
  (1, 13, 8, 14),
  (1, 13, 10, 11),
  (1, 13, 10, 14),
  (1, 13, 11, 14),
  (1, 13, 11, 15),
  (1, 13, 12, 14),
  (1, 13, 14, 15),
  (1, 14, 0, 3),
  (1, 14, 0, 7),
  (1, 14, 0, 8),
  (1, 14, 0, 10),
  (1, 14, 0, 15),
  (1, 14, 1, 7),
  (1, 14, 1, 8),
  (1, 14, 1, 10)
]

def keysAtPart16 : Array (Key) := #[
  (1, 14, 1, 15),
  (1, 14, 2, 3),
  (1, 14, 2, 7),
  (1, 14, 2, 8),
  (1, 14, 2, 10),
  (1, 14, 2, 15),
  (1, 14, 3, 7),
  (1, 14, 3, 8),
  (1, 14, 3, 9),
  (1, 14, 3, 10),
  (1, 14, 3, 11),
  (1, 14, 3, 12),
  (1, 14, 3, 13),
  (1, 14, 3, 15),
  (1, 14, 3, 16),
  (1, 14, 7, 10),
  (1, 14, 7, 11),
  (1, 14, 7, 15),
  (1, 14, 8, 10),
  (1, 14, 8, 11)
]

def keysAtPart17 : Array (Key) := #[
  (1, 14, 8, 15),
  (1, 14, 9, 10),
  (1, 14, 9, 15),
  (1, 14, 10, 11),
  (1, 14, 10, 12),
  (1, 14, 10, 13),
  (1, 14, 10, 16),
  (1, 14, 11, 15),
  (1, 14, 12, 15),
  (1, 14, 13, 15),
  (1, 14, 15, 16),
  (1, 16, 1, 2),
  (1, 16, 1, 4),
  (1, 16, 1, 6),
  (1, 16, 1, 8),
  (1, 16, 1, 13),
  (1, 16, 1, 14),
  (1, 16, 1, 15),
  (1, 16, 2, 3),
  (1, 16, 2, 5)
]

def keysAtPart18 : Array (Key) := #[
  (1, 16, 2, 6),
  (1, 16, 2, 7),
  (1, 16, 2, 12),
  (1, 16, 2, 15),
  (1, 16, 3, 4),
  (1, 16, 3, 6),
  (1, 16, 3, 8),
  (1, 16, 3, 13),
  (1, 16, 3, 14),
  (1, 16, 3, 15),
  (1, 16, 4, 5),
  (1, 16, 4, 6),
  (1, 16, 4, 7),
  (1, 16, 4, 11),
  (1, 16, 4, 12),
  (1, 16, 4, 15),
  (1, 16, 5, 6),
  (1, 16, 5, 8),
  (1, 16, 5, 13),
  (1, 16, 5, 14)
]

def keysAtPart19 : Array (Key) := #[
  (1, 16, 5, 15),
  (1, 16, 6, 7),
  (1, 16, 6, 11),
  (1, 16, 6, 12),
  (1, 16, 6, 13),
  (1, 16, 6, 14),
  (1, 16, 6, 15),
  (1, 16, 7, 8),
  (1, 16, 7, 13),
  (1, 16, 7, 14),
  (1, 16, 7, 15),
  (1, 16, 8, 11),
  (1, 16, 8, 12),
  (1, 16, 11, 12),
  (1, 16, 11, 14),
  (1, 16, 11, 15),
  (1, 16, 12, 13),
  (1, 16, 12, 14),
  (1, 16, 12, 15),
  (1, 16, 13, 15)
]

def keysAtPart20 : Array (Key) := #[
  (1, 16, 14, 15),
  (2, 68267, 0, 0),
  (2, 68266, 0, 0),
  (2, 80535, 0, 0),
  (2, 96919, 0, 0),
  (2, 72199, 0, 0),
  (2, 70315, 0, 0),
  (2, 30847, 0, 0),
  (2, 80391, 0, 0),
  (2, 96855, 0, 0),
  (2, 4778, 0, 0),
  (2, 62490, 0, 0),
  (2, 19626, 0, 0),
  (2, 26810, 0, 0),
  (2, 2234, 0, 0),
  (2, 18554, 0, 0),
  (2, 12474, 0, 0),
  (2, 70314, 0, 0),
  (2, 38059, 0, 0),
  (2, 3242, 0, 0)
]

def keysAtPart21 : Array (Key) := #[
  (2, 35946, 0, 0),
  (2, 52330, 0, 0),
  (2, 96791, 0, 0),
  (2, 96863, 0, 0),
  (2, 31935, 0, 0),
  (2, 21738, 0, 0),
  (2, 19482, 0, 0),
  (2, 60502, 0, 0),
  (2, 70826, 0, 0),
  (2, 36014, 0, 0),
  (2, 38058, 0, 0),
  (2, 4330, 0, 0),
  (2, 16634, 0, 0),
  (2, 24830, 0, 0),
  (2, 31999, 0, 0),
  (2, 30975, 0, 0),
  (2, 96287, 0, 0),
  (2, 27678, 0, 0),
  (2, 27670, 0, 0),
  (2, 15535, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 5146, 0, 0),
  (2, 60438, 0, 0),
  (2, 11454, 0, 0),
  (2, 12458, 0, 0),
  (2, 96935, 0, 0),
  (2, 52250, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 220 then (if i < 100 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else keysAtPart4[i-80]?.getD (3,0,0,0)))) else (if i < 160 then (if i < 120 then keysAtPart5[i-100]?.getD (3,0,0,0) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else keysAtPart7[i-140]?.getD (3,0,0,0))) else (if i < 180 then keysAtPart8[i-160]?.getD (3,0,0,0) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0))))) else (if i < 340 then (if i < 280 then (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else keysAtPart13[i-260]?.getD (3,0,0,0))) else (if i < 300 then keysAtPart14[i-280]?.getD (3,0,0,0) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else keysAtPart16[i-320]?.getD (3,0,0,0)))) else (if i < 400 then (if i < 360 then keysAtPart17[i-340]?.getD (3,0,0,0) else (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else keysAtPart19[i-380]?.getD (3,0,0,0))) else (if i < 420 then keysAtPart20[i-400]?.getD (3,0,0,0) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else keysAtPart22[i-440]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(222, 347), (234, 351), (243, 355), (248, 359), (251, 363), (253, 373), (401, 0)],
  [(446, 365), (47, 143), (54, 149), (64, 153), (70, 157), (75, 167), (403, 0)],
  [(167, 307), (179, 311), (183, 315), (184, 319), (185, 323), (186, 329), (187, 333), (188, 335), (189, 337), (410, 0)],
  [(168, 307), (180, 311), (190, 315), (193, 319), (194, 323), (195, 329), (196, 333), (197, 335), (198, 337), (410, 0)],
  [(21, 137), (27, 141), (28, 149), (29, 151), (30, 153), (31, 155), (32, 159), (33, 163), (34, 167), (35, 169), (440, 0)],
  [(446, 365), (448, 313), (449, 317), (435, 270), (124, 239), (133, 243), (141, 247), (148, 251), (157, 261), (162, 265), (164, 267), (428, 0)],
  [(123, 239), (132, 243), (140, 247), (147, 251), (156, 261), (161, 265), (163, 267), (165, 271), (430, 0)],
  [(169, 307), (181, 311), (191, 315), (199, 319), (201, 323), (202, 329), (203, 333), (204, 335), (205, 337), (410, 0)],
  [(452, 269), (32, 139), (47, 143), (54, 149), (60, 151), (70, 157), (74, 161), (425, 0)],
  [(452, 269), (27, 139), (36, 143), (38, 151), (40, 157), (41, 159), (412, 0)],
  [(25, 137), (40, 141), (53, 149), (59, 151), (63, 153), (68, 155), (70, 159), (71, 163), (72, 167), (73, 169), (440, 0)],
  [(452, 269), (450, 139), (456, 157), (455, 141), (412, 142), (22, 137), (43, 149), (45, 153), (46, 155), (48, 163), (49, 167), (50, 169), (440, 0)],
  [(316, 477), (325, 481), (337, 491), (340, 493), (342, 495), (348, 501), (349, 503), (350, 509), (445, 0)],
  [(82, 205), (86, 209), (97, 213), (106, 223), (111, 229), (112, 231), (114, 237), (421, 0)],
  [(446, 365), (88, 211), (98, 215), (105, 225), (409, 0)],
  [(446, 365), (460, 223), (423, 214), (407, 236), (104, 0)],
  [(446, 365), (459, 235), (403, 354), (231, 351), (238, 353), (460, 223), (461, 224), (81, 205), (85, 209), (96, 213), (107, 229), (108, 231), (110, 237), (421, 0)],
  [(446, 365), (216, 347), (226, 351), (227, 355), (228, 359), (229, 373), (406, 0)],
  [(81, 205), (85, 209), (96, 213), (107, 229), (108, 231), (110, 237), (421, 0)],
  [(446, 365), (463, 349), (459, 235), (460, 223), (464, 225), (423, 214), (80, 205), (84, 209), (95, 213), (100, 229), (101, 231), (104, 237), (421, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(317, 479), (326, 483), (335, 497), (336, 499), (337, 507), (420, 0)],
  [(446, 365), (463, 349), (404, 492), (318, 479), (339, 499), (420, 0)],
  [(166, 307), (171, 311), (172, 315), (173, 319), (174, 323), (175, 329), (176, 333), (177, 335), (178, 337), (410, 0)],
  [(315, 477), (324, 481), (335, 491), (338, 493), (341, 495), (344, 501), (345, 503), (346, 509), (445, 0)],
  [(446, 365), (463, 349), (92, 211), (102, 215), (109, 225), (113, 235), (409, 0)],
  [(446, 365), (463, 349), (90, 211), (100, 215), (107, 225), (111, 235), (409, 0)],
  [(446, 365), (463, 349), (87, 211), (95, 215), (96, 225), (97, 235), (409, 0)],
  [(446, 365), (211, 347), (212, 351), (213, 355), (214, 359), (215, 373), (406, 0)],
  [(351, 547), (358, 551), (359, 555), (361, 559), (362, 569), (363, 575), (418, 0)],
  [(362, 549), (374, 553), (383, 557), (392, 561), (393, 567), (396, 571), (397, 573), (398, 575), (417, 0)],
  [(452, 269), (475, 569), (417, 560), (354, 547), (366, 551), (377, 555), (387, 559), (434, 0)],
  [(89, 211), (99, 215), (427, 0)],
  [(446, 365), (463, 349), (473, 345), (79, 211), (80, 215), (81, 225), (82, 235), (409, 0)],
  [(93, 211), (103, 215), (106, 223), (114, 237), (427, 0)],
  [(446, 365), (221, 347), (233, 351), (242, 355), (247, 359), (252, 373), (406, 0)],
  [(446, 365), (452, 269), (463, 349), (473, 345), (480, 363), (435, 258), (118, 239), (127, 243), (135, 247), (142, 251), (149, 263), (150, 265), (151, 267), (419, 0)],
  [(170, 307), (182, 311), (192, 315), (200, 319), (206, 323), (207, 329), (208, 333), (209, 335), (210, 337), (410, 0)],
  [(452, 269), (453, 321), (463, 349), (468, 309), (473, 345), (480, 363), (482, 331), (220, 347), (232, 351), (239, 353), (241, 355), (249, 367), (250, 369), (451, 258), (481, 270), (152, 0)],
  [(452, 269), (453, 321), (463, 349), (468, 309), (473, 345), (480, 363), (482, 331), (483, 359), (401, 372), (240, 353), (254, 367), (255, 369), (451, 258), (481, 270), (152, 0)],
  [(448, 313), (449, 317), (452, 269), (453, 321), (468, 309), (482, 331), (124, 239), (133, 243), (141, 247), (148, 251), (157, 261), (162, 265), (164, 267), (428, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(448, 313), (449, 317), (452, 269), (453, 321), (468, 309), (482, 331), (485, 271), (428, 260), (419, 262), (153, 0)],
  [(110, 237), (477, 0)],
  [(475, 569), (358, 549), (364, 553), (365, 557), (366, 561), (367, 571), (368, 573), (369, 575), (402, 0)],
  [(475, 569), (351, 549), (352, 553), (353, 557), (354, 561), (355, 571), (356, 573), (357, 575), (402, 0)],
  [(225, 347), (237, 351), (246, 355), (484, 0)],
  [(452, 269), (485, 271), (118, 239), (127, 243), (135, 247), (142, 251), (149, 263), (150, 265), (151, 267), (419, 0)],
  [(475, 569), (485, 271), (488, 551), (489, 547), (378, 555), (388, 559), (399, 575), (418, 0)],
  [(452, 269), (475, 569), (485, 271), (488, 551), (489, 547), (360, 549), (371, 553), (376, 555), (381, 559), (382, 567), (384, 571), (385, 573), (424, 0)],
  [(452, 269), (475, 569), (485, 271), (488, 551), (489, 547), (363, 549), (375, 553), (380, 555), (386, 557), (390, 559), (395, 567), (399, 571), (400, 573), (434, 0)],
  [(475, 569), (485, 271), (494, 575), (402, 560), (476, 566), (391, 0)],
  [(452, 269), (485, 271), (491, 259), (289, 445), (292, 453), (296, 455), (300, 457), (307, 471), (432, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (403, 354), (219, 347), (245, 369), (462, 0)],
  [(480, 363), (483, 359), (490, 373), (223, 347), (235, 351), (244, 355), (401, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (484, 350), (403, 152), (447, 159), (230, 353), (236, 369), (30, 139), (465, 0)],
  [(452, 269), (485, 271), (491, 259), (273, 421), (281, 437), (433, 0)],
  [(316, 477), (333, 483), (337, 491), (340, 493), (342, 495), (348, 501), (350, 509), (441, 0)],
  [(315, 477), (329, 483), (335, 491), (338, 493), (341, 495), (344, 501), (346, 509), (438, 0)],
  [(80, 205), (84, 209), (95, 213), (98, 223), (100, 229), (101, 231), (102, 233), (104, 237), (420, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (91, 211), (101, 215), (108, 225), (112, 235), (409, 0)],
  [(82, 205), (86, 209), (97, 213), (106, 223), (111, 229), (112, 231), (113, 233), (114, 237), (420, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (484, 350), (230, 353), (236, 369), (404, 492), (470, 233), (471, 229), (472, 213), (478, 205), (504, 231), (318, 479), (339, 499), (503, 215), (505, 235), (423, 224), (460, 223), (85, 209), (110, 237), (420, 0)],
  [(446, 365), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (285, 453), (286, 455), (287, 457), (288, 459), (289, 463), (290, 471), (291, 473), (408, 0)],
  [(507, 445), (295, 453), (299, 455), (309, 465), (311, 471), (415, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (507, 445), (218, 353), (219, 355), (224, 369), (508, 473), (409, 210), (458, 507), (469, 497), (87, 213), (92, 233), (466, 491), (467, 482), (312, 477), (321, 481), (327, 493), (328, 495), (331, 501), (332, 503), (334, 509), (426, 0)],
  [(507, 445), (312, 477), (321, 481), (326, 491), (327, 493), (328, 495), (331, 501), (332, 503), (334, 509), (445, 0)],
  [(463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (219, 347), (231, 351), (238, 353), (245, 369), (461, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (511, 355), (401, 350), (230, 353), (236, 369), (423, 0)],
  [(473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (507, 445), (458, 507), (469, 497), (467, 0)],
  [(446, 365), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (293, 453), (297, 455), (301, 457), (304, 459), (306, 463), (308, 471), (309, 473), (408, 0)],
  [(514, 465), (81, 205), (85, 209), (96, 213), (105, 223), (107, 229), (108, 231), (109, 233), (110, 237), (510, 483), (513, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (507, 445), (514, 465), (218, 353), (219, 355), (224, 369), (458, 507), (469, 497), (510, 483), (515, 225), (404, 492), (318, 479), (339, 499), (503, 215), (505, 235), (409, 210), (79, 205), (83, 209), (88, 223), (90, 229), (91, 231), (94, 237), (509, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (506, 354), (238, 353), (245, 369), (511, 224), (460, 223), (470, 233), (471, 229), (472, 213), (478, 205), (504, 231), (85, 209), (110, 237), (466, 491), (422, 492), (318, 479), (339, 499), (420, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (507, 445), (514, 465), (516, 347), (458, 507), (469, 497), (510, 483), (506, 354), (517, 234), (245, 369), (82, 205), (86, 209), (97, 213), (106, 223), (111, 229), (112, 231), (113, 233), (114, 237), (466, 491), (422, 492), (318, 479), (339, 499), (420, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (466, 491), (422, 492), (318, 479), (339, 499), (420, 0)],
  [(475, 569), (494, 575), (361, 549), (372, 553), (381, 557), (387, 561), (388, 571), (389, 573), (402, 0)],
  [(452, 269), (475, 569), (485, 271), (488, 551), (489, 547), (520, 559), (493, 557), (495, 572), (379, 555), (394, 567), (439, 0)],
  [(452, 269), (485, 271), (491, 259), (507, 445), (295, 453), (299, 455), (303, 457), (311, 471), (432, 0)],
  [(485, 271), (498, 367), (507, 445), (122, 239), (131, 243), (139, 247), (146, 251), (155, 261), (159, 263), (160, 265), (450, 139), (456, 157), (454, 159), (457, 150), (44, 143), (51, 149), (58, 153), (61, 167), (497, 0)],
  [(452, 269), (485, 271), (491, 259), (507, 445), (514, 465), (294, 453), (302, 457), (307, 463), (310, 467), (523, 267), (414, 262), (486, 246), (137, 0)],
  [(498, 367), (29, 139), (44, 143), (51, 149), (58, 153), (59, 157), (60, 159), (61, 167), (497, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (499, 354), (465, 352), (238, 0)],
  [(446, 365), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (525, 151), (526, 346), (497, 152), (217, 351), (219, 355), (24, 137), (39, 141), (62, 155), (65, 161), (66, 163), (67, 169), (444, 0)],
  [(480, 363), (483, 359), (490, 373), (224, 347), (236, 351), (245, 355), (401, 0)],
  [(452, 269), (485, 271), (491, 259), (413, 90), (416, 92), (19, 0)],
  [(446, 365), (473, 345), (480, 363), (483, 359), (490, 373), (529, 70), (2, 81), (4, 85), (7, 99), (405, 0)],
  [(1, 71), (8, 77), (11, 89), (12, 93), (13, 97), (14, 99), (411, 0)],
  [(531, 79), (529, 82), (15, 89), (16, 93), (18, 99), (411, 0)],
  [(452, 269), (485, 271), (491, 259), (9, 83), (10, 93), (443, 0)],
  [(452, 269), (485, 271), (491, 259), (531, 79), (533, 77), (532, 96), (17, 83), (20, 93), (416, 0)],
  [(316, 477), (325, 481), (337, 491), (340, 493), (342, 495), (347, 499), (350, 509), (531, 79), (534, 70), (0, 77), (3, 83), (5, 89), (6, 97), (530, 0)],
  [(446, 365), (473, 345), (480, 363), (483, 359), (490, 373), (0, 77), (1, 79), (2, 81), (3, 83), (4, 85), (5, 89), (6, 97), (7, 99), (405, 0)],
  [(448, 313), (449, 317), (452, 269), (453, 321), (468, 309), (482, 331), (120, 239), (129, 243), (137, 247), (144, 251), (153, 261), (158, 265), (159, 267), (428, 0)],
  [(452, 269), (485, 271), (537, 263), (119, 239), (128, 243), (136, 247), (143, 251), (154, 265), (155, 267), (419, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (321, 483), (322, 491), (323, 493), (324, 497), (325, 507), (422, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (312, 483), (313, 491), (314, 493), (315, 497), (316, 507), (422, 0)],
  [(536, 71), (537, 263), (538, 261), (539, 481), (540, 477), (328, 495), (330, 499), (334, 509), (534, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (536, 71), (537, 263), (538, 261), (539, 481), (540, 477), (541, 483), (422, 496), (341, 495), (343, 499), (346, 509), (534, 0)],
  [(537, 263), (538, 261), (524, 471), (496, 463), (522, 473), (518, 0)],
  [(537, 263), (538, 261), (543, 264), (138, 247), (535, 507), (542, 0)],
  [(446, 365), (452, 269), (463, 349), (473, 345), (480, 363), (483, 359), (485, 271), (490, 373), (491, 259), (498, 367), (528, 369), (538, 261), (117, 239), (126, 243), (134, 247), (145, 265), (146, 267), (422, 496), (319, 479), (344, 501), (431, 0)]
]

def hintsAtPart5 : Array (List (ℕ × ℕ)) := #[
  [(452, 269), (485, 271), (491, 259), (538, 261), (544, 250), (134, 247), (145, 265), (545, 506), (320, 479), (348, 501), (431, 0)],
  [(446, 365), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (525, 151), (528, 369), (23, 137), (28, 139), (37, 141), (52, 155), (54, 159), (55, 161), (56, 163), (57, 169), (518, 470), (298, 455), (305, 459), (444, 0)],
  [(507, 445), (525, 151), (22, 137), (36, 141), (43, 149), (45, 153), (46, 155), (47, 159), (48, 163), (49, 167), (50, 169), (440, 0)],
  [(446, 365), (452, 269), (463, 349), (473, 345), (480, 363), (485, 271), (490, 373), (498, 367), (507, 445), (514, 465), (525, 151), (528, 369), (537, 263), (538, 261), (539, 481), (540, 477), (544, 250), (546, 482), (134, 247), (145, 265), (328, 495), (329, 497), (331, 501), (332, 503), (333, 507), (334, 509), (454, 159), (496, 463), (522, 473), (436, 346), (426, 470), (217, 351), (219, 355), (298, 455), (305, 459), (310, 467), (547, 149), (450, 139), (456, 157), (548, 143), (425, 160), (527, 166), (76, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (490, 373), (498, 367), (528, 369), (326, 491), (327, 493), (328, 495), (329, 497), (333, 507), (436, 0)],
  [(485, 271), (537, 263), (260, 415), (270, 419), (277, 423), (280, 429), (282, 431), (284, 439), (429, 0)],
  [(452, 269), (485, 271), (537, 263), (551, 435), (429, 438), (442, 416), (267, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (540, 477), (549, 242), (125, 247), (126, 251), (130, 265), (551, 435), (552, 422), (264, 417), (278, 437), (279, 439), (501, 507), (502, 497), (422, 482), (328, 495), (331, 501), (334, 509), (437, 0)],
  [(537, 263), (538, 261), (553, 428), (265, 417), (275, 423), (280, 435), (500, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (540, 477), (554, 418), (263, 417), (268, 429), (270, 435), (271, 437), (272, 439), (501, 507), (502, 497), (422, 482), (328, 495), (331, 501), (334, 509), (437, 0)],
  [(452, 269), (485, 271), (491, 259), (537, 263), (538, 261), (555, 430), (266, 417), (269, 419), (274, 421), (276, 423), (282, 435), (283, 437), (433, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (507, 445), (514, 465), (525, 151), (528, 369), (539, 481), (540, 477), (217, 351), (219, 355), (426, 470), (447, 159), (298, 455), (305, 459), (310, 467), (311, 473), (450, 139), (456, 157), (548, 143), (547, 149), (527, 166), (26, 137), (42, 141), (69, 155), (76, 161), (77, 163), (78, 169), (444, 0)],
  [(452, 269), (475, 569), (485, 271), (488, 551), (489, 547), (520, 559), (521, 552), (370, 555), (373, 567), (439, 0)],
  [(507, 445), (514, 465), (477, 225), (479, 235), (415, 208), (83, 211), (84, 215), (427, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (479, 235), (487, 225), (559, 236), (94, 211), (104, 215), (409, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (479, 235), (560, 222), (88, 211), (98, 215), (105, 225), (409, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (79, 211), (80, 215), (81, 225), (82, 235), (409, 0)],
  [(79, 205), (88, 223), (90, 229), (91, 231), (94, 237), (559, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (562, 205), (563, 211), (479, 235), (561, 230), (409, 214), (101, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (563, 211), (564, 228), (100, 215), (111, 235), (409, 0)]
]

def hintsAtPart6 : Array (List (ℕ × ℕ)) := #[
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (556, 414), (256, 417), (257, 421), (258, 429), (259, 431), (260, 435), (261, 437), (262, 439), (501, 507), (502, 497), (422, 482), (328, 495), (331, 501), (332, 503), (334, 509), (550, 346), (218, 353), (557, 462), (562, 205), (292, 453), (296, 455), (307, 471), (565, 224), (105, 223), (107, 229), (487, 0)],
  [(537, 263), (538, 261), (566, 266), (131, 243), (146, 251), (160, 265), (496, 463), (522, 473), (524, 471), (518, 0)],
  [(485, 271), (538, 261), (115, 243), (116, 247), (117, 251), (121, 265), (122, 267), (474, 549), (492, 571), (558, 0)],
  [(528, 369), (568, 239), (81, 205), (85, 209), (96, 213), (105, 223), (107, 229), (108, 231), (109, 233), (110, 237), (466, 491), (567, 492), (327, 483), (338, 497), (340, 507), (519, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (569, 225), (318, 479), (327, 483), (338, 497), (339, 499), (340, 507), (503, 215), (505, 235), (512, 346), (218, 353), (409, 210), (83, 209), (87, 213), (88, 223), (91, 231), (92, 233), (94, 237), (420, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (568, 239), (569, 225), (567, 490), (317, 479), (326, 483), (335, 497), (336, 499), (337, 507), (404, 354), (505, 235), (511, 0)],
  [(446, 365), (463, 349), (473, 345), (480, 363), (483, 359), (490, 373), (498, 367), (528, 369), (569, 225), (571, 492), (318, 479), (327, 483), (338, 497), (339, 499), (340, 507), (503, 215), (505, 235), (512, 346), (218, 353), (409, 210), (562, 205), (90, 229), (570, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 506 then (if i < 466 then hintsAtPart0[i-446]?.getD [] else (if i < 486 then hintsAtPart1[i-466]?.getD [] else hintsAtPart2[i-486]?.getD [])) else (if i < 546 then (if i < 526 then hintsAtPart3[i-506]?.getD [] else hintsAtPart4[i-526]?.getD []) else (if i < 566 then hintsAtPart5[i-546]?.getD [] else hintsAtPart6[i-566]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (446+i)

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
theorem allSeedsChunk432 : (List.range' 432 14).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 446) : testSeed i = true := by
  have partition : List.range 446 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 14) := by decide +kernel
  have all : (List.range 446).all testSeed = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allSeedsChunk0, allSeedsChunk16, allSeedsChunk32, allSeedsChunk48, allSeedsChunk64, allSeedsChunk80, allSeedsChunk96, allSeedsChunk112, allSeedsChunk128, allSeedsChunk144, allSeedsChunk160, allSeedsChunk176, allSeedsChunk192, allSeedsChunk208, allSeedsChunk224, allSeedsChunk240, allSeedsChunk256, allSeedsChunk272, allSeedsChunk288, allSeedsChunk304, allSeedsChunk320, allSeedsChunk336, allSeedsChunk352, allSeedsChunk368, allSeedsChunk384, allSeedsChunk400, allSeedsChunk416, allSeedsChunk432]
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
theorem allRupChunk120 : (List.range' 120 7).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 127) : testRup i = true := by
  have partition : List.range 127 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 12) ++ (List.range' 96 12) ++ (List.range' 108 12) ++ (List.range' 120 7) := by decide +kernel
  have all : (List.range 127).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84, allRupChunk96, allRupChunk108, allRupChunk120]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 446 572 allSeeds
  · intro j lo hi
    have check := allRup (j-446) (by omega)
    have e : 446+(j-446) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_29325_aux

theorem PEqualNP.Outside.L_lib_29325 :
    let N : List (List ℕ) := [[11, 12], [2, 3], [3, 13], [4, 5], [5, 14], [6, 7], [7, 8], [8, 9], [9, 15], [10, 16], [0, 1], [1, 2, 12], [1, 2], [3, 4], [5, 6], [9, 10], [0, 10]]
    ∀ M : List (List ℕ), M.length = 17 →
      (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_29325_aux.verified M hM
