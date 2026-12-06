import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

namespace PEqualNP.Outside.L_lib_30658_aux
def base : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [5, 17], [6, 7], [7, 8], [8, 9], [18, 19], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [5, 6], [9, 10, 19], [9, 10], [0, 1]]
def n : ℕ := 21
def s : ℕ := 11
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
  [127, 131],
  [127, 151],
  [127, 153],
  [127, 157],
  [127, 159],
  [127, 161],
  [129, 157],
  [131, 139],
  [131, 141],
  [131, 143],
  [131, 145],
  [131, 147],
  [131, 149],
  [131, 151],
  [131, 153],
  [131, 157],
  [131, 159],
  [131, 161],
  [131, 163],
  [131, 165]
]

def rowsAtPart1 : Array (List ℕ) := #[
  [131, 167],
  [139, 151],
  [139, 153],
  [139, 157],
  [141, 151],
  [141, 153],
  [141, 157],
  [141, 159],
  [141, 161],
  [143, 151],
  [143, 153],
  [143, 157],
  [145, 151],
  [145, 153],
  [145, 157],
  [145, 159],
  [145, 161],
  [147, 157],
  [149, 151],
  [149, 153]
]

def rowsAtPart2 : Array (List ℕ) := #[
  [149, 157],
  [151, 155],
  [151, 157],
  [151, 161],
  [151, 163],
  [153, 155],
  [153, 157],
  [153, 161],
  [153, 163],
  [155, 157],
  [157, 159],
  [157, 161],
  [157, 163],
  [157, 165],
  [157, 167],
  [211, 213],
  [211, 215],
  [211, 217],
  [211, 219],
  [211, 233]
]

def rowsAtPart3 : Array (List ℕ) := #[
  [211, 235],
  [211, 237],
  [211, 239],
  [211, 241],
  [211, 243],
  [211, 245],
  [211, 247],
  [213, 215],
  [213, 219],
  [213, 229],
  [213, 235],
  [213, 237],
  [213, 241],
  [213, 243],
  [213, 245],
  [213, 249],
  [215, 217],
  [215, 227],
  [215, 229],
  [215, 231]
]

def rowsAtPart4 : Array (List ℕ) := #[
  [215, 233],
  [215, 239],
  [215, 247],
  [215, 249],
  [215, 251],
  [217, 219],
  [217, 229],
  [217, 235],
  [217, 237],
  [217, 241],
  [217, 243],
  [217, 245],
  [217, 249],
  [219, 227],
  [219, 229],
  [219, 231],
  [219, 233],
  [219, 239],
  [219, 247],
  [219, 249]
]

def rowsAtPart5 : Array (List ℕ) := #[
  [219, 251],
  [227, 235],
  [227, 237],
  [227, 241],
  [227, 243],
  [227, 245],
  [229, 233],
  [229, 235],
  [229, 237],
  [229, 239],
  [229, 241],
  [229, 243],
  [229, 245],
  [229, 247],
  [231, 235],
  [231, 237],
  [231, 241],
  [231, 243],
  [231, 245],
  [233, 235]
]

def rowsAtPart6 : Array (List ℕ) := #[
  [233, 237],
  [233, 241],
  [233, 243],
  [233, 245],
  [233, 249],
  [235, 239],
  [235, 247],
  [235, 249],
  [235, 251],
  [237, 239],
  [237, 247],
  [237, 249],
  [237, 251],
  [239, 241],
  [239, 243],
  [239, 245],
  [239, 249],
  [241, 247],
  [241, 249],
  [241, 251]
]

def rowsAtPart7 : Array (List ℕ) := #[
  [243, 247],
  [243, 249],
  [243, 251],
  [245, 247],
  [245, 249],
  [245, 251],
  [247, 249],
  [295, 299],
  [295, 301],
  [295, 303],
  [295, 305],
  [295, 307],
  [295, 319],
  [295, 321],
  [295, 323],
  [295, 325],
  [295, 329],
  [295, 331],
  [297, 299],
  [297, 303]
]

def rowsAtPart8 : Array (List ℕ) := #[
  [297, 307],
  [297, 325],
  [297, 329],
  [297, 331],
  [299, 301],
  [299, 305],
  [299, 315],
  [299, 317],
  [299, 323],
  [299, 331],
  [299, 333],
  [299, 335],
  [301, 303],
  [301, 307],
  [301, 317],
  [301, 325],
  [301, 329],
  [301, 331],
  [303, 305],
  [303, 315]
]

def rowsAtPart9 : Array (List ℕ) := #[
  [303, 317],
  [303, 323],
  [303, 331],
  [303, 333],
  [303, 335],
  [305, 307],
  [305, 317],
  [305, 325],
  [305, 329],
  [305, 331],
  [307, 315],
  [307, 317],
  [307, 323],
  [307, 331],
  [307, 333],
  [307, 335],
  [315, 319],
  [315, 321],
  [315, 323],
  [315, 325]
]

def rowsAtPart10 : Array (List ℕ) := #[
  [315, 329],
  [315, 331],
  [317, 319],
  [317, 321],
  [317, 325],
  [317, 329],
  [317, 331],
  [317, 333],
  [319, 323],
  [319, 331],
  [319, 335],
  [321, 323],
  [321, 331],
  [321, 335],
  [323, 325],
  [323, 329],
  [323, 331],
  [323, 333],
  [325, 331],
  [325, 333]
]

def rowsAtPart11 : Array (List ℕ) := #[
  [325, 335],
  [329, 331],
  [329, 333],
  [329, 335],
  [331, 333],
  [381, 383],
  [381, 387],
  [381, 391],
  [381, 395],
  [381, 401],
  [381, 407],
  [381, 409],
  [381, 413],
  [381, 415],
  [383, 385],
  [383, 389],
  [383, 393],
  [383, 401],
  [383, 407],
  [383, 411]
]

def rowsAtPart12 : Array (List ℕ) := #[
  [383, 417],
  [383, 419],
  [385, 387],
  [385, 391],
  [385, 395],
  [385, 403],
  [385, 413],
  [385, 415],
  [387, 389],
  [387, 393],
  [387, 401],
  [387, 407],
  [387, 411],
  [387, 417],
  [387, 419],
  [389, 391],
  [389, 395],
  [389, 403],
  [389, 413],
  [389, 415]
]

def rowsAtPart13 : Array (List ℕ) := #[
  [391, 393],
  [391, 401],
  [391, 407],
  [391, 411],
  [391, 417],
  [391, 419],
  [393, 395],
  [393, 401],
  [393, 407],
  [393, 409],
  [393, 413],
  [393, 415],
  [395, 401],
  [395, 407],
  [395, 411],
  [395, 417],
  [395, 419],
  [401, 403],
  [401, 405],
  [401, 413]
]

def rowsAtPart14 : Array (List ℕ) := #[
  [401, 415],
  [403, 407],
  [403, 409],
  [403, 417],
  [405, 407],
  [405, 409],
  [405, 417],
  [407, 413],
  [407, 415],
  [409, 411],
  [409, 417],
  [409, 419],
  [411, 413],
  [411, 415],
  [413, 417],
  [413, 419],
  [415, 417],
  [415, 419],
  [511, 513],
  [511, 517]
]

def rowsAtPart15 : Array (List ℕ) := #[
  [511, 521],
  [511, 525],
  [511, 531],
  [511, 537],
  [511, 539],
  [511, 541],
  [511, 545],
  [513, 531],
  [513, 533],
  [513, 535],
  [517, 531],
  [517, 533],
  [517, 535],
  [521, 531],
  [521, 533],
  [521, 535],
  [525, 531],
  [525, 533],
  [525, 535],
  [527, 531]
]

def rowsAtPart16 : Array (List ℕ) := #[
  [531, 533],
  [531, 535],
  [531, 539],
  [531, 541],
  [531, 543],
  [531, 545],
  [533, 537],
  [533, 539],
  [533, 541],
  [533, 545],
  [535, 537],
  [535, 539],
  [535, 543],
  [535, 545],
  [382, 386, 390, 394, 400, 406, 408, 412, 414, 416],
  [512, 516, 520, 524, 526, 532, 534, 538, 540, 542, 544],
  [298, 302, 306, 318, 320, 324, 328, 330, 380, 384, 388, 392, 400, 406, 410, 416, 418],
  [214, 218, 234, 236, 240, 242, 244, 294, 296, 300, 304, 314, 316, 322, 330, 332, 334],
  [130, 150, 152, 156, 158, 160, 210, 212, 216, 226, 228, 230, 232, 238, 246, 248, 250],
  [210, 214, 218, 228, 234, 236, 240, 242, 244, 248]
]

def rowsAtPart17 : Array (List ℕ) := #[
  [294, 298, 302, 306, 314, 318, 320, 324, 328, 330, 332],
  [382, 386, 390, 394, 402, 404, 410, 412, 414, 416, 418],
  [126, 130, 140, 144, 150, 152, 156],
  [126, 128, 130, 138, 140, 142, 144, 146, 148, 150, 154, 158, 160, 162, 164, 166],
  [382, 386, 390, 394, 402, 404, 408, 412, 414],
  [126, 130, 138, 140, 142, 144, 148, 154, 156, 160, 162],
  [294, 298, 302, 306, 316, 322, 324, 328, 330],
  [512, 516, 520, 524, 530, 536, 538, 542, 544],
  [126, 138, 140, 142, 144, 146, 148, 150, 158, 160, 162, 164, 166, 510, 530, 532, 534],
  [512, 516, 520, 524, 530, 534, 536, 538, 540, 544],
  [294, 298, 302, 306, 316, 318, 322, 324, 328, 332],
  [151],
  [153],
  [130, 126, 140, 144, 148, 160],
  [535],
  [513, 140, 144, 146, 148, 158, 160, 162, 164, 166, 138, 142, 126],
  [511],
  [533],
  [140, 160, 148, 144, 126, 530],
  [239]
]

def rowsAtPart18 : Array (List ℕ) := #[
  [245, 160, 130, 158, 156],
  [213],
  [157],
  [241, 158, 130, 210, 228, 160, 248],
  [217],
  [159],
  [219, 130, 160],
  [233],
  [243, 130, 160],
  [247],
  [237, 130, 160],
  [231, 244, 218, 228, 210, 240, 242, 236, 248],
  [215, 130, 160],
  [130, 240, 228, 160, 248, 218, 210, 242],
  [131],
  [248, 228, 160, 210],
  [332, 330, 314, 294, 244, 234, 236, 240, 242, 214, 218, 300, 296, 304, 316, 322],
  [330, 322, 316, 294, 314, 244, 234, 236, 240, 242, 214, 218, 300, 296, 304],
  [322, 316, 294, 314, 244, 234, 236, 240, 242, 214, 218, 300, 296, 304],
  [323]
]

def rowsAtPart19 : Array (List ℕ) := #[
  [298, 328, 294, 314, 302, 306, 324, 332, 330],
  [161],
  [235],
  [241],
  [299],
  [305],
  [303],
  [301],
  [329],
  [316, 294, 330, 314],
  [294, 314, 332, 330],
  [417],
  [409, 382, 394, 402, 390, 386, 412, 414],
  [382, 412, 394, 390, 386, 414, 402],
  [321],
  [314, 294, 330],
  [315, 406, 418, 380, 388, 392, 400, 384, 410],
  [330, 406, 418, 388, 392, 400, 384, 410, 380],
  [383],
  [331]
]

def rowsAtPart20 : Array (List ℕ) := #[
  [381],
  [393],
  [390, 412, 394, 400, 386, 406, 414],
  [391],
  [413],
  [385],
  [415],
  [389],
  [387],
  [406, 400],
  [407],
  []
]

def rowsAt (i : ℕ) : List ℕ :=
  (if i < 200 then (if i < 100 then (if i < 40 then (if i < 20 then rowsAtPart0[i]?.getD [] else rowsAtPart1[i-20]?.getD []) else (if i < 60 then rowsAtPart2[i-40]?.getD [] else (if i < 80 then rowsAtPart3[i-60]?.getD [] else rowsAtPart4[i-80]?.getD []))) else (if i < 140 then (if i < 120 then rowsAtPart5[i-100]?.getD [] else rowsAtPart6[i-120]?.getD []) else (if i < 160 then rowsAtPart7[i-140]?.getD [] else (if i < 180 then rowsAtPart8[i-160]?.getD [] else rowsAtPart9[i-180]?.getD [])))) else (if i < 300 then (if i < 240 then (if i < 220 then rowsAtPart10[i-200]?.getD [] else rowsAtPart11[i-220]?.getD []) else (if i < 260 then rowsAtPart12[i-240]?.getD [] else (if i < 280 then rowsAtPart13[i-260]?.getD [] else rowsAtPart14[i-280]?.getD []))) else (if i < 360 then (if i < 320 then rowsAtPart15[i-300]?.getD [] else (if i < 340 then rowsAtPart16[i-320]?.getD [] else rowsAtPart17[i-340]?.getD [])) else (if i < 380 then rowsAtPart18[i-360]?.getD [] else (if i < 400 then rowsAtPart19[i-380]?.getD [] else rowsAtPart20[i-400]?.getD [])))))

def keysAtPart0 : Array (Key) := #[
  (1, 3, 0, 2),
  (1, 3, 0, 12),
  (1, 3, 0, 13),
  (1, 3, 0, 15),
  (1, 3, 0, 16),
  (1, 3, 0, 17),
  (1, 3, 1, 15),
  (1, 3, 2, 6),
  (1, 3, 2, 7),
  (1, 3, 2, 8),
  (1, 3, 2, 9),
  (1, 3, 2, 10),
  (1, 3, 2, 11),
  (1, 3, 2, 12),
  (1, 3, 2, 13),
  (1, 3, 2, 15),
  (1, 3, 2, 16),
  (1, 3, 2, 17),
  (1, 3, 2, 18),
  (1, 3, 2, 19)
]

def keysAtPart1 : Array (Key) := #[
  (1, 3, 2, 20),
  (1, 3, 6, 12),
  (1, 3, 6, 13),
  (1, 3, 6, 15),
  (1, 3, 7, 12),
  (1, 3, 7, 13),
  (1, 3, 7, 15),
  (1, 3, 7, 16),
  (1, 3, 7, 17),
  (1, 3, 8, 12),
  (1, 3, 8, 13),
  (1, 3, 8, 15),
  (1, 3, 9, 12),
  (1, 3, 9, 13),
  (1, 3, 9, 15),
  (1, 3, 9, 16),
  (1, 3, 9, 17),
  (1, 3, 10, 15),
  (1, 3, 11, 12),
  (1, 3, 11, 13)
]

def keysAtPart2 : Array (Key) := #[
  (1, 3, 11, 15),
  (1, 3, 12, 14),
  (1, 3, 12, 15),
  (1, 3, 12, 17),
  (1, 3, 12, 18),
  (1, 3, 13, 14),
  (1, 3, 13, 15),
  (1, 3, 13, 17),
  (1, 3, 13, 18),
  (1, 3, 14, 15),
  (1, 3, 15, 16),
  (1, 3, 15, 17),
  (1, 3, 15, 18),
  (1, 3, 15, 19),
  (1, 3, 15, 20),
  (1, 5, 0, 1),
  (1, 5, 0, 2),
  (1, 5, 0, 3),
  (1, 5, 0, 4),
  (1, 5, 0, 11)
]

def keysAtPart3 : Array (Key) := #[
  (1, 5, 0, 12),
  (1, 5, 0, 13),
  (1, 5, 0, 14),
  (1, 5, 0, 15),
  (1, 5, 0, 16),
  (1, 5, 0, 17),
  (1, 5, 0, 18),
  (1, 5, 1, 2),
  (1, 5, 1, 4),
  (1, 5, 1, 9),
  (1, 5, 1, 12),
  (1, 5, 1, 13),
  (1, 5, 1, 15),
  (1, 5, 1, 16),
  (1, 5, 1, 17),
  (1, 5, 1, 19),
  (1, 5, 2, 3),
  (1, 5, 2, 8),
  (1, 5, 2, 9),
  (1, 5, 2, 10)
]

def keysAtPart4 : Array (Key) := #[
  (1, 5, 2, 11),
  (1, 5, 2, 14),
  (1, 5, 2, 18),
  (1, 5, 2, 19),
  (1, 5, 2, 20),
  (1, 5, 3, 4),
  (1, 5, 3, 9),
  (1, 5, 3, 12),
  (1, 5, 3, 13),
  (1, 5, 3, 15),
  (1, 5, 3, 16),
  (1, 5, 3, 17),
  (1, 5, 3, 19),
  (1, 5, 4, 8),
  (1, 5, 4, 9),
  (1, 5, 4, 10),
  (1, 5, 4, 11),
  (1, 5, 4, 14),
  (1, 5, 4, 18),
  (1, 5, 4, 19)
]

def keysAtPart5 : Array (Key) := #[
  (1, 5, 4, 20),
  (1, 5, 8, 12),
  (1, 5, 8, 13),
  (1, 5, 8, 15),
  (1, 5, 8, 16),
  (1, 5, 8, 17),
  (1, 5, 9, 11),
  (1, 5, 9, 12),
  (1, 5, 9, 13),
  (1, 5, 9, 14),
  (1, 5, 9, 15),
  (1, 5, 9, 16),
  (1, 5, 9, 17),
  (1, 5, 9, 18),
  (1, 5, 10, 12),
  (1, 5, 10, 13),
  (1, 5, 10, 15),
  (1, 5, 10, 16),
  (1, 5, 10, 17),
  (1, 5, 11, 12)
]

def keysAtPart6 : Array (Key) := #[
  (1, 5, 11, 13),
  (1, 5, 11, 15),
  (1, 5, 11, 16),
  (1, 5, 11, 17),
  (1, 5, 11, 19),
  (1, 5, 12, 14),
  (1, 5, 12, 18),
  (1, 5, 12, 19),
  (1, 5, 12, 20),
  (1, 5, 13, 14),
  (1, 5, 13, 18),
  (1, 5, 13, 19),
  (1, 5, 13, 20),
  (1, 5, 14, 15),
  (1, 5, 14, 16),
  (1, 5, 14, 17),
  (1, 5, 14, 19),
  (1, 5, 15, 18),
  (1, 5, 15, 19),
  (1, 5, 15, 20)
]

def keysAtPart7 : Array (Key) := #[
  (1, 5, 16, 18),
  (1, 5, 16, 19),
  (1, 5, 16, 20),
  (1, 5, 17, 18),
  (1, 5, 17, 19),
  (1, 5, 17, 20),
  (1, 5, 18, 19),
  (1, 7, 0, 2),
  (1, 7, 0, 3),
  (1, 7, 0, 4),
  (1, 7, 0, 5),
  (1, 7, 0, 6),
  (1, 7, 0, 12),
  (1, 7, 0, 13),
  (1, 7, 0, 14),
  (1, 7, 0, 15),
  (1, 7, 0, 17),
  (1, 7, 0, 18),
  (1, 7, 1, 2),
  (1, 7, 1, 4)
]

def keysAtPart8 : Array (Key) := #[
  (1, 7, 1, 6),
  (1, 7, 1, 15),
  (1, 7, 1, 17),
  (1, 7, 1, 18),
  (1, 7, 2, 3),
  (1, 7, 2, 5),
  (1, 7, 2, 10),
  (1, 7, 2, 11),
  (1, 7, 2, 14),
  (1, 7, 2, 18),
  (1, 7, 2, 19),
  (1, 7, 2, 20),
  (1, 7, 3, 4),
  (1, 7, 3, 6),
  (1, 7, 3, 11),
  (1, 7, 3, 15),
  (1, 7, 3, 17),
  (1, 7, 3, 18),
  (1, 7, 4, 5),
  (1, 7, 4, 10)
]

def keysAtPart9 : Array (Key) := #[
  (1, 7, 4, 11),
  (1, 7, 4, 14),
  (1, 7, 4, 18),
  (1, 7, 4, 19),
  (1, 7, 4, 20),
  (1, 7, 5, 6),
  (1, 7, 5, 11),
  (1, 7, 5, 15),
  (1, 7, 5, 17),
  (1, 7, 5, 18),
  (1, 7, 6, 10),
  (1, 7, 6, 11),
  (1, 7, 6, 14),
  (1, 7, 6, 18),
  (1, 7, 6, 19),
  (1, 7, 6, 20),
  (1, 7, 10, 12),
  (1, 7, 10, 13),
  (1, 7, 10, 14),
  (1, 7, 10, 15)
]

def keysAtPart10 : Array (Key) := #[
  (1, 7, 10, 17),
  (1, 7, 10, 18),
  (1, 7, 11, 12),
  (1, 7, 11, 13),
  (1, 7, 11, 15),
  (1, 7, 11, 17),
  (1, 7, 11, 18),
  (1, 7, 11, 19),
  (1, 7, 12, 14),
  (1, 7, 12, 18),
  (1, 7, 12, 20),
  (1, 7, 13, 14),
  (1, 7, 13, 18),
  (1, 7, 13, 20),
  (1, 7, 14, 15),
  (1, 7, 14, 17),
  (1, 7, 14, 18),
  (1, 7, 14, 19),
  (1, 7, 15, 18),
  (1, 7, 15, 19)
]

def keysAtPart11 : Array (Key) := #[
  (1, 7, 15, 20),
  (1, 7, 17, 18),
  (1, 7, 17, 19),
  (1, 7, 17, 20),
  (1, 7, 18, 19),
  (1, 9, 1, 2),
  (1, 9, 1, 4),
  (1, 9, 1, 6),
  (1, 9, 1, 8),
  (1, 9, 1, 11),
  (1, 9, 1, 14),
  (1, 9, 1, 15),
  (1, 9, 1, 17),
  (1, 9, 1, 18),
  (1, 9, 2, 3),
  (1, 9, 2, 5),
  (1, 9, 2, 7),
  (1, 9, 2, 11),
  (1, 9, 2, 14),
  (1, 9, 2, 16)
]

def keysAtPart12 : Array (Key) := #[
  (1, 9, 2, 19),
  (1, 9, 2, 20),
  (1, 9, 3, 4),
  (1, 9, 3, 6),
  (1, 9, 3, 8),
  (1, 9, 3, 12),
  (1, 9, 3, 17),
  (1, 9, 3, 18),
  (1, 9, 4, 5),
  (1, 9, 4, 7),
  (1, 9, 4, 11),
  (1, 9, 4, 14),
  (1, 9, 4, 16),
  (1, 9, 4, 19),
  (1, 9, 4, 20),
  (1, 9, 5, 6),
  (1, 9, 5, 8),
  (1, 9, 5, 12),
  (1, 9, 5, 17),
  (1, 9, 5, 18)
]

def keysAtPart13 : Array (Key) := #[
  (1, 9, 6, 7),
  (1, 9, 6, 11),
  (1, 9, 6, 14),
  (1, 9, 6, 16),
  (1, 9, 6, 19),
  (1, 9, 6, 20),
  (1, 9, 7, 8),
  (1, 9, 7, 11),
  (1, 9, 7, 14),
  (1, 9, 7, 15),
  (1, 9, 7, 17),
  (1, 9, 7, 18),
  (1, 9, 8, 11),
  (1, 9, 8, 14),
  (1, 9, 8, 16),
  (1, 9, 8, 19),
  (1, 9, 8, 20),
  (1, 9, 11, 12),
  (1, 9, 11, 13),
  (1, 9, 11, 17)
]

def keysAtPart14 : Array (Key) := #[
  (1, 9, 11, 18),
  (1, 9, 12, 14),
  (1, 9, 12, 15),
  (1, 9, 12, 19),
  (1, 9, 13, 14),
  (1, 9, 13, 15),
  (1, 9, 13, 19),
  (1, 9, 14, 17),
  (1, 9, 14, 18),
  (1, 9, 15, 16),
  (1, 9, 15, 19),
  (1, 9, 15, 20),
  (1, 9, 16, 17),
  (1, 9, 16, 18),
  (1, 9, 17, 19),
  (1, 9, 17, 20),
  (1, 9, 18, 19),
  (1, 9, 18, 20),
  (1, 12, 3, 4),
  (1, 12, 3, 6)
]

def keysAtPart15 : Array (Key) := #[
  (1, 12, 3, 8),
  (1, 12, 3, 10),
  (1, 12, 3, 13),
  (1, 12, 3, 16),
  (1, 12, 3, 17),
  (1, 12, 3, 18),
  (1, 12, 3, 20),
  (1, 12, 4, 13),
  (1, 12, 4, 14),
  (1, 12, 4, 15),
  (1, 12, 6, 13),
  (1, 12, 6, 14),
  (1, 12, 6, 15),
  (1, 12, 8, 13),
  (1, 12, 8, 14),
  (1, 12, 8, 15),
  (1, 12, 10, 13),
  (1, 12, 10, 14),
  (1, 12, 10, 15),
  (1, 12, 11, 13)
]

def keysAtPart16 : Array (Key) := #[
  (1, 12, 13, 14),
  (1, 12, 13, 15),
  (1, 12, 13, 17),
  (1, 12, 13, 18),
  (1, 12, 13, 19),
  (1, 12, 13, 20),
  (1, 12, 14, 16),
  (1, 12, 14, 17),
  (1, 12, 14, 18),
  (1, 12, 14, 20),
  (1, 12, 15, 16),
  (1, 12, 15, 17),
  (1, 12, 15, 19),
  (1, 12, 15, 20),
  (2, 970069, 0, 0),
  (2, 2018646, 0, 0),
  (2, 1658027, 0, 0),
  (2, 1855275, 0, 0),
  (2, 1855435, 0, 0),
  (2, 1330474, 0, 0)
]

def keysAtPart17 : Array (Key) := #[
  (2, 1132714, 0, 0),
  (2, 51882, 0, 0),
  (2, 2051402, 0, 0),
  (2, 2056183, 0, 0),
  (2, 1657514, 0, 0),
  (2, 445429, 0, 0),
  (2, 445269, 0, 0),
  (2, 318121, 0, 0),
  (2, 2039793, 0, 0),
  (2, 547497, 0, 0),
  (2, 711509, 0, 0)
]

def keysAt (i : ℕ) : Key :=
  (if i < 180 then (if i < 80 then (if i < 40 then (if i < 20 then keysAtPart0[i]?.getD (3,0,0,0) else keysAtPart1[i-20]?.getD (3,0,0,0)) else (if i < 60 then keysAtPart2[i-40]?.getD (3,0,0,0) else keysAtPart3[i-60]?.getD (3,0,0,0))) else (if i < 120 then (if i < 100 then keysAtPart4[i-80]?.getD (3,0,0,0) else keysAtPart5[i-100]?.getD (3,0,0,0)) else (if i < 140 then keysAtPart6[i-120]?.getD (3,0,0,0) else (if i < 160 then keysAtPart7[i-140]?.getD (3,0,0,0) else keysAtPart8[i-160]?.getD (3,0,0,0))))) else (if i < 260 then (if i < 220 then (if i < 200 then keysAtPart9[i-180]?.getD (3,0,0,0) else keysAtPart10[i-200]?.getD (3,0,0,0)) else (if i < 240 then keysAtPart11[i-220]?.getD (3,0,0,0) else keysAtPart12[i-240]?.getD (3,0,0,0))) else (if i < 300 then (if i < 280 then keysAtPart13[i-260]?.getD (3,0,0,0) else keysAtPart14[i-280]?.getD (3,0,0,0)) else (if i < 320 then keysAtPart15[i-300]?.getD (3,0,0,0) else (if i < 340 then keysAtPart16[i-320]?.getD (3,0,0,0) else keysAtPart17[i-340]?.getD (3,0,0,0))))))

def hintsAtPart0 : Array (List (ℕ × ℕ)) := #[
  [(1, 127), (13, 131), (21, 139), (24, 141), (29, 143), (32, 145), (38, 149), (41, 155), (42, 157), (43, 161), (44, 163), (345, 0)],
  [(2, 127), (14, 131), (22, 139), (25, 141), (30, 143), (33, 145), (39, 149), (45, 155), (46, 157), (47, 161), (48, 163), (345, 0)],
  [(351, 151), (352, 153), (342, 156), (6, 129), (23, 139), (31, 143), (37, 147), (49, 155), (50, 159), (52, 163), (53, 165), (54, 167), (343, 0)],
  [(309, 513), (312, 517), (315, 521), (318, 525), (321, 531), (330, 537), (331, 539), (332, 543), (333, 545), (347, 0)],
  [(351, 151), (354, 535), (298, 511), (307, 531), (308, 533), (348, 0)],
  [(354, 535), (298, 513), (299, 517), (300, 521), (301, 525), (302, 531), (303, 537), (304, 539), (305, 541), (306, 545), (349, 0)],
  [(354, 535), (308, 513), (311, 517), (314, 521), (317, 525), (320, 531), (326, 537), (327, 539), (328, 541), (329, 545), (349, 0)],
  [(351, 151), (354, 535), (356, 511), (357, 533), (353, 130), (7, 139), (9, 143), (11, 147), (16, 159), (18, 163), (19, 165), (20, 167), (348, 0)],
  [(62, 211), (81, 215), (97, 219), (109, 229), (125, 235), (129, 237), (133, 241), (134, 243), (135, 245), (136, 249), (339, 0)],
  [(351, 151), (352, 153), (359, 239), (65, 211), (74, 213), (91, 217), (105, 227), (112, 229), (118, 231), (123, 233), (143, 247), (144, 249), (145, 251), (338, 0)],
  [(55, 211), (67, 215), (68, 219), (69, 229), (70, 235), (71, 237), (72, 241), (73, 243), (74, 245), (75, 249), (339, 0)],
  [(3, 127), (15, 131), (26, 141), (34, 145), (40, 149), (51, 161), (353, 0)],
  [(351, 151), (352, 153), (359, 239), (361, 213), (362, 157), (89, 217), (103, 227), (116, 231), (121, 233), (137, 247), (139, 251), (338, 0)],
  [(57, 211), (76, 215), (85, 219), (86, 229), (87, 235), (88, 237), (89, 241), (90, 243), (91, 245), (92, 249), (339, 0)],
  [(351, 151), (352, 153), (362, 157), (4, 127), (16, 131), (27, 141), (35, 145), (342, 0)],
  [(351, 151), (352, 153), (359, 239), (361, 213), (362, 157), (364, 217), (365, 159), (58, 211), (93, 227), (94, 229), (95, 231), (96, 233), (98, 247), (99, 249), (100, 251), (338, 0)],
  [(59, 211), (80, 215), (96, 219), (106, 229), (119, 235), (120, 237), (121, 241), (122, 243), (123, 245), (124, 249), (339, 0)],
  [(351, 151), (352, 153), (359, 239), (361, 213), (362, 157), (364, 217), (365, 159), (367, 233), (64, 211), (104, 227), (111, 229), (117, 231), (140, 247), (141, 249), (142, 251), (338, 0)],
  [(66, 211), (82, 215), (98, 219), (113, 229), (126, 235), (130, 237), (137, 241), (140, 243), (143, 245), (146, 249), (339, 0)],
  [(351, 151), (352, 153), (359, 239), (361, 213), (362, 157), (364, 217), (365, 159), (367, 233), (369, 247), (61, 211), (102, 227), (108, 229), (115, 231), (131, 249), (132, 251), (338, 0)]
]

def hintsAtPart1 : Array (List (ℕ × ℕ)) := #[
  [(79, 215), (114, 235), (339, 0)],
  [(351, 151), (352, 153), (359, 239), (361, 213), (362, 157), (364, 217), (365, 159), (367, 233), (369, 247), (56, 211), (77, 227), (78, 229), (79, 231), (83, 249), (84, 251), (338, 0)],
  [(351, 151), (352, 153), (359, 239), (361, 213), (362, 157), (364, 217), (365, 159), (367, 233), (369, 247), (370, 237), (372, 215), (360, 245), (339, 234), (371, 231), (101, 227), (128, 251), (338, 0)],
  [(354, 535), (357, 533), (365, 159), (0, 127), (7, 139), (8, 141), (9, 143), (10, 145), (11, 147), (12, 149), (17, 161), (18, 163), (19, 165), (20, 167), (358, 530), (355, 513), (310, 517), (313, 521), (316, 525), (319, 527), (322, 539), (323, 541), (324, 543), (325, 545), (335, 0)],
  [(365, 159), (374, 131), (363, 241), (366, 219), (368, 243), (373, 0)],
  [(337, 334), (171, 299), (184, 303), (195, 307), (210, 319), (213, 321), (220, 325), (223, 329), (340, 0)],
  [(376, 332), (170, 299), (183, 303), (194, 307), (219, 325), (222, 329), (346, 0)],
  [(377, 330), (169, 299), (182, 303), (193, 307), (209, 319), (218, 325), (221, 329), (224, 333), (350, 0)],
  [(154, 295), (168, 299), (181, 303), (192, 307), (198, 315), (208, 319), (211, 321), (214, 325), (215, 329), (216, 331), (217, 333), (340, 0)],
  [(379, 323), (346, 316), (202, 319), (203, 321), (340, 0)],
  [(351, 151), (352, 153), (362, 157), (374, 131), (5, 127), (28, 141), (36, 145), (342, 0)],
  [(381, 161), (60, 211), (107, 229), (127, 249), (375, 0)],
  [(365, 159), (374, 131), (381, 161), (63, 211), (110, 229), (138, 249), (363, 0)],
  [(362, 157), (365, 159), (374, 131), (379, 323), (381, 161), (382, 235), (383, 241), (147, 295), (158, 297), (164, 301), (165, 305), (166, 315), (167, 317), (169, 331), (170, 333), (171, 335), (360, 245), (366, 219), (368, 243), (370, 237), (372, 215), (337, 0)],
  [(379, 323), (384, 299), (150, 295), (178, 303), (185, 307), (186, 317), (187, 325), (188, 329), (189, 331), (346, 0)],
  [(362, 157), (365, 159), (374, 131), (379, 323), (381, 161), (382, 235), (383, 241), (385, 305), (149, 295), (159, 297), (172, 301), (179, 315), (180, 317), (182, 331), (183, 333), (184, 335), (360, 245), (366, 219), (368, 243), (370, 237), (372, 215), (337, 0)],
  [(379, 323), (384, 299), (386, 303), (148, 295), (173, 307), (174, 317), (175, 325), (176, 329), (177, 331), (346, 0)],
  [(362, 157), (365, 159), (374, 131), (379, 323), (381, 161), (382, 235), (383, 241), (385, 305), (387, 301), (156, 295), (162, 297), (200, 315), (205, 317), (221, 331), (222, 333), (223, 335), (360, 245), (366, 219), (368, 243), (370, 237), (372, 215), (337, 0)],
  [(362, 157), (365, 159), (374, 131), (379, 323), (381, 161), (382, 235), (383, 241), (384, 299), (385, 305), (386, 303), (387, 301), (388, 329), (360, 245), (366, 219), (368, 243), (370, 237), (372, 215), (377, 296), (160, 307), (161, 325), (346, 0)],
  [(384, 299), (386, 303), (388, 329), (389, 316), (191, 307), (204, 325), (380, 0)]
]

def hintsAtPart2 : Array (List (ℕ × ℕ)) := #[
  [(240, 383), (253, 387), (264, 391), (275, 395), (283, 403), (286, 405), (290, 409), (294, 413), (296, 415), (344, 0)],
  [(391, 417), (285, 405), (289, 411), (291, 419), (341, 0)],
  [(391, 417), (392, 409), (344, 404), (278, 401), (284, 407), (334, 0)],
  [(153, 295), (197, 315), (203, 317), (212, 331), (389, 0)],
  [(389, 316), (390, 332), (207, 0)],
  [(384, 299), (386, 303), (388, 329), (391, 417), (394, 321), (190, 307), (196, 319), (199, 325), (201, 331), (336, 0)],
  [(384, 299), (386, 303), (388, 329), (391, 417), (394, 321), (396, 315), (395, 294), (151, 307), (152, 319), (155, 325), (336, 0)],
  [(362, 157), (365, 159), (374, 131), (379, 323), (381, 161), (382, 235), (383, 241), (385, 305), (387, 301), (225, 381), (234, 385), (235, 389), (236, 393), (237, 401), (238, 407), (239, 411), (241, 419), (360, 245), (366, 219), (368, 243), (370, 237), (372, 215), (396, 315), (397, 330), (157, 295), (163, 297), (206, 317), (378, 0)],
  [(379, 323), (384, 299), (386, 303), (388, 329), (157, 295), (193, 307), (206, 317), (209, 319), (218, 325), (224, 333), (350, 0)],
  [(391, 417), (398, 383), (226, 387), (227, 391), (228, 395), (229, 401), (230, 407), (231, 409), (232, 413), (233, 415), (334, 0)],
  [(391, 417), (398, 383), (249, 387), (260, 391), (266, 395), (267, 401), (268, 407), (269, 409), (270, 413), (271, 415), (334, 0)],
  [(391, 417), (398, 383), (334, 408), (393, 402), (282, 0)],
  [(399, 331), (400, 381), (401, 393), (243, 385), (255, 389), (261, 401), (262, 407), (263, 411), (265, 419), (397, 0)],
  [(399, 331), (400, 381), (401, 393), (246, 385), (258, 389), (279, 401), (287, 407), (292, 411), (295, 419), (397, 0)],
  [(398, 383), (403, 391), (404, 413), (242, 387), (244, 395), (245, 403), (247, 415), (393, 0)],
  [(399, 331), (400, 381), (401, 393), (405, 385), (259, 389), (280, 401), (288, 407), (293, 411), (297, 419), (397, 0)],
  [(398, 383), (403, 391), (404, 413), (406, 415), (248, 387), (256, 395), (257, 403), (393, 0)],
  [(399, 331), (400, 381), (401, 393), (405, 385), (407, 389), (250, 401), (251, 407), (252, 411), (254, 419), (397, 0)],
  [(399, 331), (400, 381), (401, 393), (403, 391), (404, 413), (405, 385), (406, 415), (407, 389), (408, 387), (402, 394), (274, 411), (276, 419), (397, 0)],
  [(398, 383), (403, 391), (404, 413), (406, 415), (408, 387), (273, 395), (281, 403), (393, 0)]
]

def hintsAtPart3 : Array (List (ℕ × ℕ)) := #[
  [(398, 383), (403, 391), (404, 413), (406, 415), (408, 387), (410, 407), (409, 400), (272, 395), (277, 403), (393, 0)]
]

def hintsAt (i : ℕ) : List (ℕ × ℕ) :=
  (if i < 391 then (if i < 371 then hintsAtPart0[i-351]?.getD [] else hintsAtPart1[i-371]?.getD []) else (if i < 411 then hintsAtPart2[i-391]?.getD [] else hintsAtPart3[i-411]?.getD []))

def testSeed (i : ℕ) : Bool := seedCheck (keysAt i) (rowsAt i)

def testRup (i : ℕ) : Bool := replayCheck rowsAt hintsAt (351+i)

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
theorem allSeedsChunk336 : (List.range' 336 15).all testSeed = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allSeeds (i : ℕ) (hi : i < 351) : testSeed i = true := by
  have partition : List.range 351 = (List.range' 0 16) ++ (List.range' 16 16) ++ (List.range' 32 16) ++ (List.range' 48 16) ++ (List.range' 64 16) ++ (List.range' 80 16) ++ (List.range' 96 16) ++ (List.range' 112 16) ++ (List.range' 128 16) ++ (List.range' 144 16) ++ (List.range' 160 16) ++ (List.range' 176 16) ++ (List.range' 192 16) ++ (List.range' 208 16) ++ (List.range' 224 16) ++ (List.range' 240 16) ++ (List.range' 256 16) ++ (List.range' 272 16) ++ (List.range' 288 16) ++ (List.range' 304 16) ++ (List.range' 320 16) ++ (List.range' 336 15) := by decide +kernel
  have all : (List.range 351).all testSeed = true := by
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
theorem allRupChunk48 : (List.range' 48 12).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem allRupChunk60 : (List.range' 60 1).all testRup = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem allRup (i : ℕ) (hi : i < 61) : testRup i = true := by
  have partition : List.range 61 = (List.range' 0 12) ++ (List.range' 12 12) ++ (List.range' 24 12) ++ (List.range' 36 12) ++ (List.range' 48 12) ++ (List.range' 60 1) := by decide +kernel
  have all : (List.range 61).all testRup = true := by
    simp only [partition, List.all_append, List.all_nil, Bool.true_and, allRupChunk0, allRupChunk12, allRupChunk24, allRupChunk36, allRupChunk48, allRupChunk60]
  exact List.all_eq_true.mp all i (List.mem_range.mpr hi)
set_option maxRecDepth 16000 in
theorem verified (M : List (List ℕ)) (hM : Extends M) : Win M := by
  apply replayChecked M hM rowsAt keysAt hintsAt 351 411 allSeeds
  · intro j lo hi
    have check := allRup (j-351) (by omega)
    have e : 351+(j-351) = j := by omega
    simpa only [testRup,e] using check
  · decide +kernel
end PEqualNP.Outside.L_lib_30658_aux

theorem PEqualNP.Outside.L_lib_30658 :
    let N : List (List ℕ) := [[11, 12], [13, 14], [15, 16], [4, 5], [5, 17], [6, 7], [7, 8], [8, 9], [18, 19], [0, 10], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [3, 4, 16], [3, 4], [5, 6], [9, 10, 19], [9, 10], [0, 1]]
    ∀ M : List (List ℕ), M.length = 21 →
      (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  exact PEqualNP.Outside.L_lib_30658_aux.verified M hM
