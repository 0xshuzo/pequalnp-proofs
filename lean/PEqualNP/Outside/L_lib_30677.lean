import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30677_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [18, 19], [6, 20], [7, 8], [8, 21], [9, 22], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6, 19], [5, 6], [6, 7], [8, 9], [9, 10]]
def n : ℕ := 23
def s : ℕ := 13
def t : ℕ := 20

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
  [277, 279],
  [277, 283],
  [277, 287],
  [277, 297],
  [277, 305],
  [277, 307],
  [277, 311],
  [277, 317],
  [277, 321],
  [279, 281],
  [279, 283],
  [279, 285],
  [279, 287],
  [279, 295],
  [279, 299],
  [279, 301],
  [279, 303],
  [279, 307],
  [279, 309],
  [279, 313]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [279, 315],
  [279, 319],
  [279, 321],
  [281, 283],
  [281, 287],
  [281, 297],
  [281, 301],
  [281, 305],
  [281, 311],
  [281, 317],
  [283, 285],
  [283, 295],
  [283, 297],
  [283, 299],
  [283, 301],
  [283, 307],
  [283, 313],
  [283, 315],
  [283, 319],
  [283, 321]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [285, 287],
  [285, 297],
  [285, 305],
  [285, 311],
  [285, 317],
  [287, 295],
  [287, 297],
  [287, 299],
  [287, 301],
  [287, 303],
  [287, 307],
  [287, 309],
  [287, 313],
  [287, 315],
  [287, 319],
  [287, 321],
  [295, 297],
  [295, 305],
  [295, 307],
  [295, 311]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [295, 317],
  [297, 299],
  [297, 301],
  [297, 303],
  [297, 307],
  [297, 309],
  [297, 313],
  [297, 315],
  [297, 319],
  [297, 321],
  [299, 305],
  [299, 311],
  [299, 317],
  [301, 305],
  [301, 307],
  [301, 311],
  [301, 317],
  [301, 321],
  [303, 305],
  [303, 311]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [303, 317],
  [305, 307],
  [305, 309],
  [305, 313],
  [305, 315],
  [305, 319],
  [305, 321],
  [307, 311],
  [307, 315],
  [307, 317],
  [307, 319],
  [309, 311],
  [309, 317],
  [311, 313],
  [311, 315],
  [311, 319],
  [311, 321],
  [313, 317],
  [315, 317],
  [315, 321]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [317, 319],
  [317, 321],
  [319, 321],
  [369, 371],
  [369, 375],
  [369, 379],
  [369, 383],
  [369, 389],
  [369, 397],
  [369, 403],
  [369, 409],
  [369, 411],
  [371, 373],
  [371, 377],
  [371, 381],
  [371, 391],
  [371, 395],
  [371, 399],
  [371, 401],
  [371, 405]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [373, 375],
  [373, 379],
  [373, 383],
  [373, 389],
  [373, 397],
  [373, 403],
  [373, 409],
  [373, 411],
  [375, 377],
  [375, 381],
  [375, 391],
  [375, 395],
  [375, 399],
  [375, 401],
  [375, 405],
  [377, 379],
  [377, 383],
  [377, 389],
  [377, 397],
  [377, 403]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [377, 409],
  [377, 411],
  [379, 381],
  [379, 391],
  [379, 393],
  [379, 395],
  [379, 399],
  [379, 401],
  [379, 403],
  [379, 405],
  [379, 407],
  [379, 411],
  [381, 383],
  [381, 389],
  [381, 397],
  [381, 403],
  [381, 409],
  [381, 411],
  [383, 391],
  [383, 393]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [383, 395],
  [383, 399],
  [383, 401],
  [383, 405],
  [389, 391],
  [389, 395],
  [389, 399],
  [389, 401],
  [389, 405],
  [391, 397],
  [391, 403],
  [391, 409],
  [391, 411],
  [393, 403],
  [393, 409],
  [393, 411],
  [395, 397],
  [395, 403],
  [395, 409],
  [395, 411]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [397, 399],
  [397, 401],
  [397, 405],
  [399, 403],
  [399, 409],
  [399, 411],
  [401, 403],
  [401, 409],
  [401, 411],
  [403, 405],
  [405, 409],
  [405, 411],
  [407, 409],
  [465, 467],
  [465, 471],
  [465, 475],
  [465, 479],
  [465, 489],
  [465, 495],
  [465, 501]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [465, 503],
  [467, 483],
  [467, 485],
  [467, 487],
  [467, 493],
  [467, 497],
  [471, 483],
  [471, 485],
  [471, 487],
  [471, 493],
  [471, 497],
  [475, 483],
  [475, 485],
  [475, 487],
  [475, 493],
  [475, 497],
  [479, 483],
  [479, 485],
  [479, 487],
  [479, 493]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [479, 497],
  [483, 485],
  [483, 489],
  [483, 493],
  [483, 495],
  [483, 501],
  [483, 503],
  [485, 489],
  [485, 493],
  [485, 495],
  [485, 501],
  [485, 503],
  [487, 489],
  [487, 495],
  [487, 501],
  [487, 503],
  [489, 493],
  [489, 497],
  [493, 495],
  [493, 497]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [493, 501],
  [493, 503],
  [495, 497],
  [497, 501],
  [497, 503],
  [739, 747],
  [739, 749],
  [739, 751],
  [739, 753],
  [739, 755],
  [739, 757],
  [739, 763],
  [739, 765],
  [739, 767],
  [739, 771],
  [739, 773],
  [739, 775],
  [739, 777],
  [739, 779],
  [739, 781]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [747, 757],
  [747, 759],
  [747, 763],
  [747, 765],
  [749, 757],
  [749, 763],
  [749, 771],
  [749, 775],
  [751, 757],
  [751, 759],
  [751, 763],
  [753, 757],
  [753, 763],
  [753, 771],
  [753, 775],
  [757, 761],
  [757, 765],
  [757, 767],
  [757, 771],
  [757, 773]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [757, 775],
  [757, 777],
  [757, 779],
  [757, 781],
  [759, 765],
  [759, 771],
  [759, 775],
  [759, 777],
  [763, 765],
  [763, 771],
  [763, 773],
  [763, 775],
  [763, 777],
  [763, 781],
  [765, 771],
  [765, 775],
  [767, 771],
  [767, 775],
  [771, 773],
  [771, 781]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [773, 775],
  [775, 781],
  [875, 877],
  [875, 881],
  [875, 891],
  [875, 895],
  [875, 897],
  [875, 901],
  [875, 909],
  [875, 919],
  [877, 879],
  [877, 889],
  [877, 891],
  [877, 893],
  [877, 897],
  [877, 899],
  [877, 901],
  [877, 903],
  [877, 905],
  [877, 907]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [877, 911],
  [877, 915],
  [877, 917],
  [877, 919],
  [879, 881],
  [879, 895],
  [879, 909],
  [881, 889],
  [881, 891],
  [881, 893],
  [881, 897],
  [881, 899],
  [881, 901],
  [881, 903],
  [881, 905],
  [881, 907],
  [881, 911],
  [881, 915],
  [881, 917],
  [881, 919]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [889, 895],
  [889, 901],
  [889, 909],
  [891, 895],
  [891, 899],
  [891, 901],
  [891, 903],
  [891, 907],
  [891, 909],
  [891, 915],
  [893, 895],
  [893, 901],
  [893, 909],
  [895, 897],
  [895, 899],
  [895, 901],
  [895, 903],
  [895, 905],
  [895, 907],
  [895, 911]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [895, 915],
  [895, 917],
  [895, 919],
  [897, 899],
  [897, 901],
  [897, 903],
  [897, 907],
  [897, 909],
  [897, 915],
  [899, 901],
  [899, 909],
  [899, 919],
  [901, 903],
  [901, 905],
  [901, 907],
  [901, 909],
  [901, 915],
  [901, 917],
  [901, 919],
  [903, 909]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [903, 919],
  [905, 909],
  [907, 909],
  [907, 919],
  [909, 911],
  [909, 915],
  [909, 917],
  [909, 919],
  [915, 919],
  [1013, 1015],
  [1013, 1019],
  [1013, 1023],
  [1013, 1027],
  [1013, 1037],
  [1013, 1041],
  [1013, 1047],
  [1013, 1051],
  [1013, 1053],
  [1013, 1055],
  [1015, 1017]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [1015, 1035],
  [1015, 1039],
  [1015, 1045],
  [1017, 1019],
  [1017, 1023],
  [1017, 1027],
  [1017, 1037],
  [1017, 1041],
  [1017, 1047],
  [1017, 1051],
  [1017, 1053],
  [1017, 1055],
  [1019, 1035],
  [1019, 1039],
  [1019, 1045],
  [1023, 1035],
  [1023, 1039],
  [1023, 1045],
  [1027, 1035],
  [1027, 1039]
]

def rowsAtPart21 : Array (List ℕ) := #[
  [1027, 1045],
  [1035, 1037],
  [1035, 1041],
  [1035, 1047],
  [1035, 1051],
  [1035, 1053],
  [1035, 1055],
  [1037, 1039],
  [1037, 1045],
  [1039, 1041],
  [1039, 1047],
  [1039, 1051],
  [1039, 1053],
  [1039, 1055],
  [1041, 1045],
  [1045, 1047],
  [1045, 1051],
  [1045, 1053],
  [1045, 1055],
  [278, 282, 286, 294, 296, 300, 304, 310, 314, 316, 318, 320]
]

def rowsAtPart22 : Array (List ℕ) := #[
  [1014, 1018, 1022, 1026, 1036, 1040, 1046, 1050, 1052, 1054],
  [370, 374, 378, 382, 388, 396, 402, 408, 410],
  [466, 470, 474, 478, 484, 488, 492, 494, 500, 502],
  [738, 746, 748, 750, 752, 756, 764, 770, 772, 774, 776, 780],
  [282, 286, 304, 310, 314, 316, 318, 368, 370, 372, 376, 380, 388, 390, 392, 394, 398, 400, 404],
  [276, 278, 280, 284, 294, 296, 298, 300, 304, 306, 312, 314, 316, 318, 320, 880, 900, 906, 908],
  [874, 876, 880, 888, 890, 892, 894, 896, 898, 902, 904, 908, 914, 916, 918],
  [738, 748, 752, 756, 758, 762, 764, 766, 772, 780],
  [738, 746, 748, 752, 756, 758, 762, 766, 770, 772, 774, 780],
  [466, 470, 474, 478, 482, 488, 492, 494, 500, 502],
  [738, 756, 762, 770, 774, 874, 878, 888, 890, 892, 896, 898, 902, 904, 906, 910, 914, 916, 918],
  [316, 318, 368, 370, 372, 374, 376, 378, 380, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406],
  [278, 282, 286, 296, 304, 306, 310, 316, 320],
  [286, 316, 368, 370, 372, 374, 376, 380, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 410],
  [466, 470, 474, 478, 484, 488, 494, 496, 500, 502],
  [278, 282, 286, 296, 300, 304, 310, 314, 316, 318, 368, 372, 376, 380, 390, 394, 398, 400, 404],
  [276, 280, 284, 294, 298, 300, 302, 306, 308, 312, 314, 318, 320, 876, 880, 894, 902, 908, 914],
  [876, 880, 890, 894, 896, 900, 908, 918],
  [738, 746, 748, 750, 752, 760, 764, 766, 770, 772, 774, 776, 778, 780, 1012, 1016, 1034, 1038, 1044],
  [464, 482, 484, 486, 488, 492, 746, 748, 750, 752, 754, 756, 766, 770, 772, 774, 776, 778, 780]
]

def rowsAtPart23 : Array (List ℕ) := #[
  [464, 482, 484, 486, 492, 746, 748, 750, 752, 754, 756, 764, 766, 770, 772, 774, 776, 778, 780],
  [465, 484, 488, 492, 494, 500, 502],
  [484, 486, 492, 494, 500, 502, 488, 746, 748, 750, 752, 754, 756, 766, 770, 772, 774, 776, 778, 780],
  [485],
  [401, 396, 382, 378, 374, 370, 388],
  [405, 396, 382, 378, 374, 370, 388],
  [399, 396, 382, 378, 374, 370, 388],
  [277],
  [278, 310, 316, 304, 286, 320, 296, 282],
  [395, 382, 388, 378, 374, 370, 396],
  [411, 394, 404, 398, 400, 304, 282, 370, 318, 316, 388, 286, 310, 314],
  [391, 382, 388, 378, 374, 370, 396, 410],
  [403, 394, 404, 398, 400, 304, 282, 370, 318, 316, 390, 388, 286, 310, 314],
  [382, 378, 370, 374, 316, 388, 396, 400, 404, 398, 318, 304, 282, 286, 310, 314],
  [378, 374, 370, 316, 388, 396, 400, 404, 398, 318, 304, 282, 286, 310, 314],
  [374, 318, 370, 388, 396, 400, 404, 398, 286, 316, 304, 282, 310, 314],
  [321, 394, 404, 398, 400, 390, 380, 376, 372, 368],
  [775],
  [747, 738, 748, 756, 762, 780, 766, 772, 752],
  [758, 738, 752, 780, 756, 762, 766, 772, 748]
]

def rowsAtPart24 : Array (List ℕ) := #[
  [738, 780, 748, 752, 756, 772, 762, 766],
  [780, 772, 492, 752, 748, 756, 766, 486, 494, 488, 502, 762],
  [895, 874, 756, 770, 738, 898, 762, 902, 914],
  [909, 874, 756, 770, 738, 898, 762, 902, 914],
  [381],
  [756, 762, 738, 902, 914, 898, 888, 892, 896, 874, 890, 904, 906, 910, 878, 916, 918],
  [382, 378, 374, 402, 370, 316, 388, 396, 318, 410],
  [497],
  [880, 908, 320, 294, 316, 304, 318, 287, 906],
  [1015, 748, 738, 752, 746, 764, 766, 770, 772, 776, 778, 750, 760, 780],
  [1045],
  [877, 756, 770, 738, 762],
  [909, 914, 770, 738, 898, 762, 902, 756],
  [901, 874, 756, 762, 738, 898, 902, 914, 896, 770, 890, 906, 918],
  [881, 914, 762, 738, 898, 902, 756, 896, 890, 906, 770, 918],
  [875],
  [898, 880, 762, 738, 902, 914, 896, 770, 890, 918, 756],
  [880, 738, 896, 918, 762, 890, 902, 914, 770, 756],
  [738, 762, 756, 902, 914, 896, 890, 770, 918],
  [483]
]

def rowsAtPart25 : Array (List ℕ) := #[
  [503, 748, 756, 764, 746, 752, 750, 780, 754, 778, 766, 770, 772, 776],
  [492, 486, 748, 764, 746, 752, 750, 780, 754, 756, 766, 770, 772, 776, 778],
  [493],
  [915],
  [739, 486],
  [903],
  [486, 756, 770, 896, 890, 918],
  [487],
  [1013],
  [1037, 776, 746, 752, 764, 770, 772, 766, 778, 750, 760, 780, 748],
  [1039],
  [401],
  [373, 318, 316],
  [379, 396, 286, 316, 374, 372, 388, 370],
  [909, 756, 770, 762],
  [898, 756, 762, 770, 320, 280, 294, 300, 284, 314, 318, 312, 302, 306, 308, 298],
  [1035],
  [757],
  [901, 770, 762],
  [881, 770, 762]
]

def rowsAtPart26 : Array (List ℕ) := #[
  [405],
  [895, 770],
  [877],
  [909],
  [771],
  [281, 300, 294, 314, 316, 318, 320],
  [283, 304, 320, 316, 294, 880, 300, 284, 314, 318, 900, 906],
  [317, 898, 762],
  [305, 280, 898, 294, 320, 314, 318, 762],
  [280, 296, 898, 294, 320, 314, 318, 310, 286, 762, 282],
  [281, 310, 294, 314, 316, 318, 320],
  [310, 282, 898, 294, 320, 314, 318, 762, 906],
  [311, 314, 898, 294, 320, 762, 318],
  [314, 318, 294, 320, 906, 898, 762],
  [315],
  [899],
  [907],
  [763],
  [319],
  [320, 304]
]

def rowsAtPart27 : Array (List ℕ) := #[
  [396, 374, 370, 388, 304],
  [397, 321],
  [377, 304],
  [375, 321],
  [395],
  [389, 296, 286, 304, 278, 282, 310, 300],
  [321],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 280 then (if i < 140 then (if i < 60 then (if i < 20 then rowsAtPart0[i]?.getD [] else (if i < 40 then rowsAtPart1[i-20]?.getD [] else rowsAtPart2[i-40]?.getD [])) else (if i < 100 then (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []) else (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []))) else (if i < 200 then (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])) else (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else rowsAtPart13[i-260]?.getD [])))) else (if i < 420 then (if i < 340 then (if i < 300 then rowsAtPart14[i-280]?.getD [] else (if i < 320 then rowsAtPart15[i-300]?.getD [] else rowsAtPart16[i-320]?.getD [])) else (if i < 380 then (if i < 360 then rowsAtPart17[i-340]?.getD [] else rowsAtPart18[i-360]?.getD []) else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD []))) else (if i < 480 then (if i < 440 then rowsAtPart21[i-420]?.getD [] else (if i < 460 then rowsAtPart22[i-440]?.getD [] else rowsAtPart23[i-460]?.getD [])) else (if i < 520 then (if i < 500 then rowsAtPart24[i-480]?.getD [] else rowsAtPart25[i-500]?.getD []) else (if i < 540 then rowsAtPart26[i-520]?.getD [] else rowsAtPart27[i-540]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 6, 0, 1),
  (1, 6, 0, 3),
  (1, 6, 0, 5),
  (1, 6, 0, 10),
  (1, 6, 0, 14),
  (1, 6, 0, 15),
  (1, 6, 0, 17),
  (1, 6, 0, 20),
  (1, 6, 0, 22),
  (1, 6, 1, 2),
  (1, 6, 1, 3),
  (1, 6, 1, 4),
  (1, 6, 1, 5),
  (1, 6, 1, 9),
  (1, 6, 1, 11),
  (1, 6, 1, 12),
  (1, 6, 1, 13),
  (1, 6, 1, 15),
  (1, 6, 1, 16),
  (1, 6, 1, 18)
]

def keysAtPart1 : Array (Key) := #[
  (1, 6, 1, 19),
  (1, 6, 1, 21),
  (1, 6, 1, 22),
  (1, 6, 2, 3),
  (1, 6, 2, 5),
  (1, 6, 2, 10),
  (1, 6, 2, 12),
  (1, 6, 2, 14),
  (1, 6, 2, 17),
  (1, 6, 2, 20),
  (1, 6, 3, 4),
  (1, 6, 3, 9),
  (1, 6, 3, 10),
  (1, 6, 3, 11),
  (1, 6, 3, 12),
  (1, 6, 3, 15),
  (1, 6, 3, 18),
  (1, 6, 3, 19),
  (1, 6, 3, 21),
  (1, 6, 3, 22)
]

def keysAtPart2 : Array (Key) := #[
  (1, 6, 4, 5),
  (1, 6, 4, 10),
  (1, 6, 4, 14),
  (1, 6, 4, 17),
  (1, 6, 4, 20),
  (1, 6, 5, 9),
  (1, 6, 5, 10),
  (1, 6, 5, 11),
  (1, 6, 5, 12),
  (1, 6, 5, 13),
  (1, 6, 5, 15),
  (1, 6, 5, 16),
  (1, 6, 5, 18),
  (1, 6, 5, 19),
  (1, 6, 5, 21),
  (1, 6, 5, 22),
  (1, 6, 9, 10),
  (1, 6, 9, 14),
  (1, 6, 9, 15),
  (1, 6, 9, 17)
]

def keysAtPart3 : Array (Key) := #[
  (1, 6, 9, 20),
  (1, 6, 10, 11),
  (1, 6, 10, 12),
  (1, 6, 10, 13),
  (1, 6, 10, 15),
  (1, 6, 10, 16),
  (1, 6, 10, 18),
  (1, 6, 10, 19),
  (1, 6, 10, 21),
  (1, 6, 10, 22),
  (1, 6, 11, 14),
  (1, 6, 11, 17),
  (1, 6, 11, 20),
  (1, 6, 12, 14),
  (1, 6, 12, 15),
  (1, 6, 12, 17),
  (1, 6, 12, 20),
  (1, 6, 12, 22),
  (1, 6, 13, 14),
  (1, 6, 13, 17)
]

def keysAtPart4 : Array (Key) := #[
  (1, 6, 13, 20),
  (1, 6, 14, 15),
  (1, 6, 14, 16),
  (1, 6, 14, 18),
  (1, 6, 14, 19),
  (1, 6, 14, 21),
  (1, 6, 14, 22),
  (1, 6, 15, 17),
  (1, 6, 15, 19),
  (1, 6, 15, 20),
  (1, 6, 15, 21),
  (1, 6, 16, 17),
  (1, 6, 16, 20),
  (1, 6, 17, 18),
  (1, 6, 17, 19),
  (1, 6, 17, 21),
  (1, 6, 17, 22),
  (1, 6, 18, 20),
  (1, 6, 19, 20),
  (1, 6, 19, 22)
]

def keysAtPart5 : Array (Key) := #[
  (1, 6, 20, 21),
  (1, 6, 20, 22),
  (1, 6, 21, 22),
  (1, 8, 0, 1),
  (1, 8, 0, 3),
  (1, 8, 0, 5),
  (1, 8, 0, 7),
  (1, 8, 0, 10),
  (1, 8, 0, 14),
  (1, 8, 0, 17),
  (1, 8, 0, 20),
  (1, 8, 0, 21),
  (1, 8, 1, 2),
  (1, 8, 1, 4),
  (1, 8, 1, 6),
  (1, 8, 1, 11),
  (1, 8, 1, 13),
  (1, 8, 1, 15),
  (1, 8, 1, 16),
  (1, 8, 1, 18)
]

def keysAtPart6 : Array (Key) := #[
  (1, 8, 2, 3),
  (1, 8, 2, 5),
  (1, 8, 2, 7),
  (1, 8, 2, 10),
  (1, 8, 2, 14),
  (1, 8, 2, 17),
  (1, 8, 2, 20),
  (1, 8, 2, 21),
  (1, 8, 3, 4),
  (1, 8, 3, 6),
  (1, 8, 3, 11),
  (1, 8, 3, 13),
  (1, 8, 3, 15),
  (1, 8, 3, 16),
  (1, 8, 3, 18),
  (1, 8, 4, 5),
  (1, 8, 4, 7),
  (1, 8, 4, 10),
  (1, 8, 4, 14),
  (1, 8, 4, 17)
]

def keysAtPart7 : Array (Key) := #[
  (1, 8, 4, 20),
  (1, 8, 4, 21),
  (1, 8, 5, 6),
  (1, 8, 5, 11),
  (1, 8, 5, 12),
  (1, 8, 5, 13),
  (1, 8, 5, 15),
  (1, 8, 5, 16),
  (1, 8, 5, 17),
  (1, 8, 5, 18),
  (1, 8, 5, 19),
  (1, 8, 5, 21),
  (1, 8, 6, 7),
  (1, 8, 6, 10),
  (1, 8, 6, 14),
  (1, 8, 6, 17),
  (1, 8, 6, 20),
  (1, 8, 6, 21),
  (1, 8, 7, 11),
  (1, 8, 7, 12)
]

def keysAtPart8 : Array (Key) := #[
  (1, 8, 7, 13),
  (1, 8, 7, 15),
  (1, 8, 7, 16),
  (1, 8, 7, 18),
  (1, 8, 10, 11),
  (1, 8, 10, 13),
  (1, 8, 10, 15),
  (1, 8, 10, 16),
  (1, 8, 10, 18),
  (1, 8, 11, 14),
  (1, 8, 11, 17),
  (1, 8, 11, 20),
  (1, 8, 11, 21),
  (1, 8, 12, 17),
  (1, 8, 12, 20),
  (1, 8, 12, 21),
  (1, 8, 13, 14),
  (1, 8, 13, 17),
  (1, 8, 13, 20),
  (1, 8, 13, 21)
]

def keysAtPart9 : Array (Key) := #[
  (1, 8, 14, 15),
  (1, 8, 14, 16),
  (1, 8, 14, 18),
  (1, 8, 15, 17),
  (1, 8, 15, 20),
  (1, 8, 15, 21),
  (1, 8, 16, 17),
  (1, 8, 16, 20),
  (1, 8, 16, 21),
  (1, 8, 17, 18),
  (1, 8, 18, 20),
  (1, 8, 18, 21),
  (1, 8, 19, 20),
  (1, 10, 2, 3),
  (1, 10, 2, 5),
  (1, 10, 2, 7),
  (1, 10, 2, 9),
  (1, 10, 2, 14),
  (1, 10, 2, 17),
  (1, 10, 2, 20)
]

def keysAtPart10 : Array (Key) := #[
  (1, 10, 2, 21),
  (1, 10, 3, 11),
  (1, 10, 3, 12),
  (1, 10, 3, 13),
  (1, 10, 3, 16),
  (1, 10, 3, 18),
  (1, 10, 5, 11),
  (1, 10, 5, 12),
  (1, 10, 5, 13),
  (1, 10, 5, 16),
  (1, 10, 5, 18),
  (1, 10, 7, 11),
  (1, 10, 7, 12),
  (1, 10, 7, 13),
  (1, 10, 7, 16),
  (1, 10, 7, 18),
  (1, 10, 9, 11),
  (1, 10, 9, 12),
  (1, 10, 9, 13),
  (1, 10, 9, 16)
]

def keysAtPart11 : Array (Key) := #[
  (1, 10, 9, 18),
  (1, 10, 11, 12),
  (1, 10, 11, 14),
  (1, 10, 11, 16),
  (1, 10, 11, 17),
  (1, 10, 11, 20),
  (1, 10, 11, 21),
  (1, 10, 12, 14),
  (1, 10, 12, 16),
  (1, 10, 12, 17),
  (1, 10, 12, 20),
  (1, 10, 12, 21),
  (1, 10, 13, 14),
  (1, 10, 13, 17),
  (1, 10, 13, 20),
  (1, 10, 13, 21),
  (1, 10, 14, 16),
  (1, 10, 14, 18),
  (1, 10, 16, 17),
  (1, 10, 16, 18)
]

def keysAtPart12 : Array (Key) := #[
  (1, 10, 16, 20),
  (1, 10, 16, 21),
  (1, 10, 17, 18),
  (1, 10, 18, 20),
  (1, 10, 18, 21),
  (1, 16, 1, 5),
  (1, 16, 1, 6),
  (1, 16, 1, 7),
  (1, 16, 1, 8),
  (1, 16, 1, 9),
  (1, 16, 1, 10),
  (1, 16, 1, 13),
  (1, 16, 1, 14),
  (1, 16, 1, 15),
  (1, 16, 1, 17),
  (1, 16, 1, 18),
  (1, 16, 1, 19),
  (1, 16, 1, 20),
  (1, 16, 1, 21),
  (1, 16, 1, 22)
]

def keysAtPart13 : Array (Key) := #[
  (1, 16, 5, 10),
  (1, 16, 5, 11),
  (1, 16, 5, 13),
  (1, 16, 5, 14),
  (1, 16, 6, 10),
  (1, 16, 6, 13),
  (1, 16, 6, 17),
  (1, 16, 6, 19),
  (1, 16, 7, 10),
  (1, 16, 7, 11),
  (1, 16, 7, 13),
  (1, 16, 8, 10),
  (1, 16, 8, 13),
  (1, 16, 8, 17),
  (1, 16, 8, 19),
  (1, 16, 10, 12),
  (1, 16, 10, 14),
  (1, 16, 10, 15),
  (1, 16, 10, 17),
  (1, 16, 10, 18)
]

def keysAtPart14 : Array (Key) := #[
  (1, 16, 10, 19),
  (1, 16, 10, 20),
  (1, 16, 10, 21),
  (1, 16, 10, 22),
  (1, 16, 11, 14),
  (1, 16, 11, 17),
  (1, 16, 11, 19),
  (1, 16, 11, 20),
  (1, 16, 13, 14),
  (1, 16, 13, 17),
  (1, 16, 13, 18),
  (1, 16, 13, 19),
  (1, 16, 13, 20),
  (1, 16, 13, 22),
  (1, 16, 14, 17),
  (1, 16, 14, 19),
  (1, 16, 15, 17),
  (1, 16, 15, 19),
  (1, 16, 17, 18),
  (1, 16, 17, 22)
]

def keysAtPart15 : Array (Key) := #[
  (1, 16, 18, 19),
  (1, 16, 19, 22),
  (1, 19, 0, 1),
  (1, 19, 0, 3),
  (1, 19, 0, 8),
  (1, 19, 0, 10),
  (1, 19, 0, 11),
  (1, 19, 0, 13),
  (1, 19, 0, 17),
  (1, 19, 0, 22),
  (1, 19, 1, 2),
  (1, 19, 1, 7),
  (1, 19, 1, 8),
  (1, 19, 1, 9),
  (1, 19, 1, 11),
  (1, 19, 1, 12),
  (1, 19, 1, 13),
  (1, 19, 1, 14),
  (1, 19, 1, 15),
  (1, 19, 1, 16)
]

def keysAtPart16 : Array (Key) := #[
  (1, 19, 1, 18),
  (1, 19, 1, 20),
  (1, 19, 1, 21),
  (1, 19, 1, 22),
  (1, 19, 2, 3),
  (1, 19, 2, 10),
  (1, 19, 2, 17),
  (1, 19, 3, 7),
  (1, 19, 3, 8),
  (1, 19, 3, 9),
  (1, 19, 3, 11),
  (1, 19, 3, 12),
  (1, 19, 3, 13),
  (1, 19, 3, 14),
  (1, 19, 3, 15),
  (1, 19, 3, 16),
  (1, 19, 3, 18),
  (1, 19, 3, 20),
  (1, 19, 3, 21),
  (1, 19, 3, 22)
]

def keysAtPart17 : Array (Key) := #[
  (1, 19, 7, 10),
  (1, 19, 7, 13),
  (1, 19, 7, 17),
  (1, 19, 8, 10),
  (1, 19, 8, 12),
  (1, 19, 8, 13),
  (1, 19, 8, 14),
  (1, 19, 8, 16),
  (1, 19, 8, 17),
  (1, 19, 8, 20),
  (1, 19, 9, 10),
  (1, 19, 9, 13),
  (1, 19, 9, 17),
  (1, 19, 10, 11),
  (1, 19, 10, 12),
  (1, 19, 10, 13),
  (1, 19, 10, 14),
  (1, 19, 10, 15),
  (1, 19, 10, 16),
  (1, 19, 10, 18)
]

def keysAtPart18 : Array (Key) := #[
  (1, 19, 10, 20),
  (1, 19, 10, 21),
  (1, 19, 10, 22),
  (1, 19, 11, 12),
  (1, 19, 11, 13),
  (1, 19, 11, 14),
  (1, 19, 11, 16),
  (1, 19, 11, 17),
  (1, 19, 11, 20),
  (1, 19, 12, 13),
  (1, 19, 12, 17),
  (1, 19, 12, 22),
  (1, 19, 13, 14),
  (1, 19, 13, 15),
  (1, 19, 13, 16),
  (1, 19, 13, 17),
  (1, 19, 13, 20),
  (1, 19, 13, 21),
  (1, 19, 13, 22),
  (1, 19, 14, 17)
]

def keysAtPart19 : Array (Key) := #[
  (1, 19, 14, 22),
  (1, 19, 15, 17),
  (1, 19, 16, 17),
  (1, 19, 16, 22),
  (1, 19, 17, 18),
  (1, 19, 17, 20),
  (1, 19, 17, 21),
  (1, 19, 17, 22),
  (1, 19, 20, 22),
  (1, 22, 0, 1),
  (1, 22, 0, 3),
  (1, 22, 0, 5),
  (1, 22, 0, 7),
  (1, 22, 0, 12),
  (1, 22, 0, 14),
  (1, 22, 0, 17),
  (1, 22, 0, 19),
  (1, 22, 0, 20),
  (1, 22, 0, 21),
  (1, 22, 1, 2)
]

def keysAtPart20 : Array (Key) := #[
  (1, 22, 1, 11),
  (1, 22, 1, 13),
  (1, 22, 1, 16),
  (1, 22, 2, 3),
  (1, 22, 2, 5),
  (1, 22, 2, 7),
  (1, 22, 2, 12),
  (1, 22, 2, 14),
  (1, 22, 2, 17),
  (1, 22, 2, 19),
  (1, 22, 2, 20),
  (1, 22, 2, 21),
  (1, 22, 3, 11),
  (1, 22, 3, 13),
  (1, 22, 3, 16),
  (1, 22, 5, 11),
  (1, 22, 5, 13),
  (1, 22, 5, 16),
  (1, 22, 7, 11),
  (1, 22, 7, 13)
]

def keysAtPart21 : Array (Key) := #[
  (1, 22, 7, 16),
  (1, 22, 11, 12),
  (1, 22, 11, 14),
  (1, 22, 11, 17),
  (1, 22, 11, 19),
  (1, 22, 11, 20),
  (1, 22, 11, 21),
  (1, 22, 12, 13),
  (1, 22, 12, 16),
  (1, 22, 13, 14),
  (1, 22, 13, 17),
  (1, 22, 13, 19),
  (1, 22, 13, 20),
  (1, 22, 13, 21),
  (1, 22, 14, 16),
  (1, 22, 16, 17),
  (1, 22, 16, 19),
  (1, 22, 16, 20),
  (1, 22, 16, 21),
  (2, 370773, 0, 0)
]

def keysAtPart22 : Array (Key) := #[
  (2, 4565333, 0, 0),
  (2, 899413, 0, 0),
  (2, 5025108, 0, 0),
  (2, 2210309, 0, 0),
  (2, 4570711, 0, 0),
  (2, 204904, 0, 0),
  (2, 860180, 0, 0),
  (2, 4517210, 0, 0),
  (2, 5156218, 0, 0),
  (2, 5027156, 0, 0),
  (2, 664602, 0, 0),
  (2, 5242495, 0, 0),
  (2, 2964053, 0, 0),
  (2, 7339615, 0, 0),
  (2, 4828500, 0, 0),
  (2, 4565589, 0, 0),
  (2, 7191445, 0, 0),
  (2, 4337002, 0, 0),
  (2, 77317, 0, 0),
  (2, 96263, 0, 0)
]

def keysAtPart23 : Array (Key) := #[
  (2, 79879, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 240 then (if i < 120 then (if i < 60 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else (if i < 40 then keysAtPart1[i-20]?.getD (3,0,0,0) else keysAtPart2[i-40]?.getD (3,0,0,0))) else (if i < 80 then keysAtPart3[i-60]?.getD (3,0,0,0) else (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)))) else (if i < 180 then (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))) else (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else (if i < 220 then keysAtPart10[i-200]?.getD (3,0,0,0) else keysAtPart11[i-220]?.getD (3,0,0,0))))) else (if i < 360 then (if i < 300 then (if i < 260 then keysAtPart12[i-240]?.getD (3,0,0,0) else (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0))) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0)))) else (if i < 420 then (if i < 380 then keysAtPart18[i-360]?.getD (3,0,0,0) else (if i < 400 then keysAtPart19[i-380]?.getD (3,0,0,0) else keysAtPart20[i-400]?.getD (3,0,0,0))) else (if i < 440 then keysAtPart21[i-420]?.getD (3,0,0,0) else (if i < 460 then keysAtPart22[i-440]?.getD (3,0,0,0) else keysAtPart23[i-460]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(193, 467), (194, 471), (195, 475), (196, 479), (442, 0)],
  [(461, 465), (459, 482), (201, 467), (206, 471), (211, 475), (216, 479), (442, 0)],
  [(202, 467), (207, 471), (212, 475), (217, 479), (221, 483), (227, 489), (228, 493), (229, 495), (230, 501), (231, 503), (449, 0)],
  [(186, 403), (187, 409), (188, 411), (441, 0)],
  [(189, 403), (190, 409), (191, 411), (441, 0)],
  [(183, 403), (184, 409), (185, 411), (441, 0)],
  [(0, 279), (1, 283), (2, 287), (3, 297), (4, 305), (5, 307), (6, 311), (7, 317), (8, 321), (452, 0)],
  [(452, 306), (58, 295), (74, 301), (88, 315), (90, 319), (439, 0)],
  [(177, 403), (178, 409), (179, 411), (441, 0)],
  [(111, 369), (127, 373), (141, 377), (157, 381), (172, 391), (175, 393), (444, 0)],
  [(170, 403), (171, 409), (441, 0)],
  [(109, 369), (125, 373), (139, 377), (155, 381), (173, 393), (444, 0)],
  [(469, 395), (470, 411), (471, 391), (472, 403), (441, 408), (110, 369), (126, 373), (140, 377), (156, 381), (174, 393), (444, 0)],
  [(473, 382), (106, 369), (122, 373), (136, 377), (152, 381), (158, 391), (159, 393), (160, 395), (444, 0)],
  [(474, 378), (105, 369), (121, 373), (135, 377), (142, 381), (143, 391), (144, 393), (145, 395), (444, 0)],
  [(22, 279), (39, 283), (55, 287), (69, 297), (77, 301), (86, 305), (96, 311), (99, 315), (101, 317), (102, 319), (455, 0)],
  [(256, 739), (267, 749), (274, 753), (280, 757), (286, 759), (291, 763), (295, 765), (297, 767), (300, 773), (301, 781), (447, 0)],
  [(261, 759), (263, 765), (447, 0)],
  [(477, 775), (447, 764), (478, 747), (294, 771), (448, 0)],
  [(477, 775), (478, 747), (479, 758), (269, 751), (284, 765), (285, 771), (287, 777), (443, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(463, 485), (477, 775), (480, 738), (245, 747), (247, 751), (249, 755), (254, 771), (257, 777), (258, 779), (462, 500), (199, 465), (225, 483), (459, 0)],
  [(477, 775), (325, 879), (340, 889), (343, 891), (350, 893), (353, 897), (357, 905), (358, 907), (359, 911), (361, 917), (362, 919), (450, 0)],
  [(477, 775), (326, 879), (342, 889), (348, 891), (352, 893), (367, 897), (381, 905), (382, 907), (384, 911), (386, 917), (387, 919), (450, 0)],
  [(114, 371), (129, 375), (142, 379), (152, 383), (153, 389), (154, 397), (155, 403), (156, 409), (157, 411), (441, 0)],
  [(477, 775), (450, 770), (266, 749), (273, 753), (285, 759), (294, 765), (296, 767), (298, 773), (299, 781), (447, 0)],
  [(484, 381), (464, 401), (465, 405), (466, 399), (469, 395), (441, 408), (471, 391), (110, 369), (126, 373), (140, 377), (174, 393), (192, 407), (451, 0)],
  [(463, 485), (205, 467), (210, 471), (215, 475), (220, 479), (237, 489), (239, 493), (242, 495), (243, 501), (244, 503), (442, 0)],
  [(467, 277), (12, 279), (24, 281), (40, 285), (46, 297), (47, 299), (48, 301), (49, 303), (50, 307), (51, 309), (52, 313), (53, 315), (445, 900), (316, 877), (355, 895), (372, 903), (376, 915), (456, 0)],
  [(477, 775), (389, 1013), (399, 1017), (400, 1035), (401, 1039), (402, 1045), (458, 0)],
  [(402, 1015), (414, 1019), (417, 1023), (420, 1027), (428, 1037), (434, 1041), (435, 1047), (436, 1051), (437, 1053), (438, 1055), (440, 0)],
  [(477, 775), (302, 875), (310, 879), (311, 889), (312, 891), (313, 893), (314, 897), (315, 899), (317, 903), (318, 905), (319, 907), (320, 911), (321, 915), (322, 917), (323, 919), (450, 0)],
  [(308, 875), (483, 0)],
  [(316, 877), (332, 881), (341, 889), (351, 893), (355, 895), (373, 905), (375, 909), (377, 917), (446, 0)],
  [(477, 775), (303, 875), (324, 879), (327, 889), (329, 893), (334, 905), (336, 911), (338, 917), (450, 0)],
  [(302, 877), (303, 881), (304, 891), (305, 895), (306, 897), (307, 901), (308, 909), (309, 919), (457, 0)],
  [(495, 875), (491, 877), (492, 909), (482, 895), (457, 900), (374, 907), (493, 0)],
  [(491, 877), (496, 898), (354, 895), (369, 901), (370, 909), (457, 0)],
  [(497, 880), (331, 899), (335, 907), (494, 0)],
  [(463, 485), (201, 467), (206, 471), (211, 475), (216, 479), (222, 489), (223, 493), (224, 495), (225, 501), (226, 503), (442, 0)],
  [(463, 485), (477, 775), (499, 483), (200, 465), (235, 487), (241, 493), (460, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(463, 485), (477, 775), (499, 483), (500, 503), (443, 738), (460, 464), (251, 763), (197, 489), (198, 495), (481, 0)],
  [(463, 485), (487, 497), (204, 467), (209, 471), (214, 475), (219, 479), (236, 489), (238, 495), (240, 501), (241, 503), (454, 0)],
  [(321, 877), (337, 881), (349, 891), (360, 895), (368, 897), (376, 901), (385, 909), (388, 919), (457, 0)],
  [(502, 493), (245, 747), (246, 749), (247, 751), (248, 753), (249, 755), (250, 757), (252, 765), (253, 767), (254, 771), (255, 773), (257, 777), (258, 779), (259, 781), (501, 0)],
  [(317, 877), (333, 881), (346, 891), (356, 895), (365, 897), (372, 901), (379, 909), (380, 919), (457, 0)],
  [(477, 775), (503, 915), (505, 903), (504, 739), (498, 762), (262, 747), (265, 749), (270, 751), (272, 753), (288, 765), (290, 773), (292, 777), (293, 781), (443, 0)],
  [(463, 485), (502, 493), (203, 467), (208, 471), (213, 475), (218, 479), (232, 489), (233, 495), (234, 501), (235, 503), (442, 0)],
  [(389, 1015), (390, 1019), (391, 1023), (392, 1027), (393, 1037), (394, 1041), (395, 1047), (396, 1051), (397, 1053), (398, 1055), (440, 0)],
  [(477, 775), (490, 1045), (507, 487), (508, 1013), (406, 1017), (421, 1035), (427, 1039), (504, 739), (458, 0)],
  [(401, 1015), (413, 1019), (416, 1023), (419, 1027), (427, 1037), (429, 1041), (430, 1047), (431, 1051), (432, 1053), (433, 1055), (440, 0)],
  [(118, 371), (133, 375), (147, 379), (162, 383), (167, 389), (181, 397), (464, 0)],
  [(112, 371), (120, 375), (121, 379), (122, 383), (123, 389), (124, 397), (125, 403), (127, 411), (486, 0)],
  [(484, 381), (511, 401), (105, 369), (135, 377), (143, 391), (144, 393), (145, 395), (146, 399), (148, 403), (149, 405), (150, 407), (151, 411), (453, 0)],
  [(507, 487), (348, 891), (367, 897), (387, 919), (506, 0)],
  [(467, 277), (495, 875), (503, 915), (505, 903), (507, 487), (514, 909), (504, 739), (482, 895), (491, 877), (456, 880), (328, 891), (330, 897), (339, 919), (498, 0)],
  [(400, 1015), (412, 1019), (415, 1023), (418, 1027), (421, 1037), (422, 1041), (423, 1047), (424, 1051), (425, 1053), (426, 1055), (440, 0)],
  [(477, 775), (490, 1045), (508, 1013), (510, 1039), (516, 1035), (250, 739), (260, 747), (264, 749), (268, 751), (271, 753), (275, 761), (276, 765), (277, 767), (278, 771), (279, 773), (281, 777), (282, 779), (283, 781), (458, 1016), (489, 1015), (509, 1037), (403, 1019), (404, 1023), (405, 1027), (407, 1041), (408, 1047), (409, 1051), (410, 1053), (411, 1055), (440, 0)],
  [(507, 487), (517, 757), (345, 891), (364, 897), (378, 919), (506, 0)],
  [(507, 487), (517, 757), (328, 891), (330, 897), (339, 919), (506, 0)],
  [(119, 371), (134, 375), (149, 379), (163, 383), (168, 389), (182, 397), (465, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(507, 487), (517, 757), (343, 891), (353, 897), (362, 919), (506, 0)],
  [(495, 875), (503, 915), (505, 903), (507, 487), (517, 757), (310, 879), (311, 889), (312, 891), (313, 893), (314, 897), (315, 899), (318, 905), (319, 907), (320, 911), (322, 917), (323, 919), (504, 739), (506, 770), (485, 762), (289, 0)],
  [(495, 875), (503, 915), (505, 903), (507, 487), (517, 757), (326, 879), (342, 889), (348, 891), (352, 893), (367, 897), (370, 899), (381, 905), (382, 907), (384, 911), (386, 917), (387, 919), (504, 739), (506, 770), (485, 762), (289, 0)],
  [(517, 757), (254, 739), (266, 749), (273, 753), (285, 759), (289, 763), (294, 765), (296, 767), (298, 773), (299, 781), (447, 0)],
  [(9, 279), (23, 283), (24, 287), (25, 297), (27, 305), (28, 311), (439, 0)],
  [(467, 277), (523, 909), (10, 279), (23, 281), (32, 297), (33, 299), (35, 307), (36, 313), (445, 0)],
  [(517, 757), (524, 771), (29, 281), (44, 285), (60, 295), (72, 299), (76, 301), (80, 303), (89, 307), (92, 309), (97, 313), (98, 315), (100, 319), (101, 321), (515, 0)],
  [(517, 757), (524, 771), (42, 285), (70, 299), (73, 301), (78, 303), (81, 307), (82, 309), (83, 313), (515, 0)],
  [(467, 277), (503, 915), (505, 903), (522, 877), (523, 909), (524, 771), (527, 317), (528, 305), (519, 881), (521, 895), (468, 278), (11, 285), (14, 299), (15, 301), (16, 303), (17, 307), (18, 309), (19, 313), (456, 0)],
  [(26, 301), (525, 0)],
  [(467, 277), (503, 915), (505, 903), (522, 877), (523, 909), (524, 771), (527, 317), (519, 881), (521, 895), (530, 281), (528, 305), (488, 287), (529, 296), (41, 285), (61, 299), (62, 301), (63, 303), (64, 307), (65, 309), (66, 313), (456, 0)],
  [(517, 757), (524, 771), (28, 281), (43, 285), (71, 299), (75, 301), (79, 303), (87, 307), (91, 309), (93, 313), (515, 0)],
  [(524, 771), (527, 317), (532, 311), (518, 901), (519, 881), (530, 281), (531, 282), (528, 305), (30, 285), (34, 301), (526, 0)],
  [(20, 279), (37, 283), (53, 287), (67, 297), (84, 305), (88, 307), (94, 311), (98, 317), (99, 321), (452, 0)],
  [(507, 487), (517, 757), (524, 771), (344, 891), (363, 897), (371, 919), (506, 0)],
  [(507, 487), (517, 757), (524, 771), (347, 891), (366, 897), (383, 919), (506, 0)],
  [(477, 775), (517, 757), (524, 771), (251, 739), (262, 747), (265, 749), (270, 751), (272, 753), (288, 765), (290, 773), (292, 777), (293, 781), (443, 0)],
  [(21, 279), (38, 283), (54, 287), (68, 297), (85, 305), (90, 307), (95, 311), (100, 317), (102, 321), (452, 0)],
  [(534, 315), (535, 899), (536, 907), (537, 763), (538, 319), (527, 317), (533, 294), (13, 279), (31, 283), (45, 287), (56, 297), (59, 311), (468, 0)],
  [(511, 401), (520, 405), (534, 315), (535, 899), (537, 763), (538, 319), (539, 320), (527, 317), (39, 283), (55, 287), (96, 311), (512, 373), (475, 398), (513, 379), (161, 383), (466, 0)]
]

def hintsAtPart4 : Array (List (ℕ × ℕ)) := #[
  [(484, 381), (511, 401), (520, 405), (108, 369), (124, 373), (138, 377), (169, 391), (176, 395), (180, 399), (476, 0)],
  [(113, 371), (128, 375), (137, 389), (138, 397), (540, 0)],
  [(484, 381), (511, 401), (520, 405), (104, 369), (120, 373), (128, 377), (130, 391), (131, 395), (132, 399), (476, 0)],
  [(116, 371), (131, 375), (145, 379), (160, 383), (165, 389), (176, 397), (469, 0)],
  [(484, 381), (511, 401), (520, 405), (534, 315), (535, 899), (537, 763), (538, 319), (544, 395), (107, 369), (123, 373), (137, 377), (164, 391), (166, 399), (527, 317), (455, 0)],
  [(484, 381), (511, 401), (520, 405), (534, 315), (538, 319), (544, 395), (22, 279), (39, 283), (55, 287), (69, 297), (77, 301), (86, 305), (96, 311), (101, 317), (541, 397), (543, 375), (542, 377), (545, 389), (512, 373), (540, 370), (103, 369), (115, 391), (117, 399), (455, 0)],
  [(534, 315), (535, 899), (536, 907), (537, 763), (538, 319), (546, 321), (533, 294), (539, 304), (57, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 501 then (if i < 481 then hintsAtPart0[i-461]?.getD [] else hintsAtPart1[i-481]?.getD []) else (if i < 521 then hintsAtPart2[i-501]?.getD [] else (if i < 541 then hintsAtPart3[i-521]?.getD [] else hintsAtPart4[i-541]?.getD [])))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (461+i)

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
theorem allSeedsChunk448 : (List.range' 448 13).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 461) : testSeed i = true := by
  have partition : List.range 461 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 16) ++ (List.range' 352 16) ++ (List.range' 368 16) ++ (List.range' 384 16) ++ (List.range' 400 16) ++ (List.range' 416 16) ++ (List.range' 432 16) ++ (List.range' 448 13) := by decide +kernel
  have all : (List.range 461).all testSeed = true := by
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
set_option maxHeartbeats 10000000 in
theorem allRupChunk84 : (List.range' 84 3).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 87) : testRup i = true := by
  have partition : List.range 87 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 12) ++ (List.range' 72 12) ++ (List.range' 84 3) := by decide +kernel
  have all : (List.range 87).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60, allRupChunk72, allRupChunk84]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 461 547 allSeeds
  · intro j lo hi
    have check := allRup (j-461) (by omega)
    have e : 461+(j-461) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30677_aux

theorem PEqualNP.Outside.L_lib_30677 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 17], [18, 19], [6, 20], [7, 8], [8, 21], [9, 22], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [4, 5], [5, 6, 19], [5, 6], [6, 7], [8, 9], [9, 10]]
    ∀ M : List (List ℕ), M.length = 23 →
      (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 20 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30677_aux.verified M hM
