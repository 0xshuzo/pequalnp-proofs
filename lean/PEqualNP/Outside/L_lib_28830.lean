import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28830

abbrev V := Fin 12
abbrev Domain := V → ℕ

def base : List (List ℕ) := [[1, 8], [2, 9], [3, 10], [4, 5], [5, 7], [6, 11], [0, 1], [5, 6], [1, 2], [2, 3], [3, 4], [0, 6]]

def initial : Domain := fun v =>
  4095 ^^^ (([258,516,1032,48,160,2112,3,96,6,12,24,65] : List ℕ).getD v 0 ||| 2 ^ v.val)

def narrow (d : Domain) (i : V) (s : ℕ) : Domain :=
  fun v => if v = i then d v &&& s else d v

def closed (d : Domain) (s : ℕ) : Bool := decide (∀ v : V, s.testBit v = true →
  (base.getD v []).any s.testBit = true ∨ ∀ w : V, (d v).testBit w = true → s.testBit w = true)

def good (d : Domain) (p q : ℕ) : Bool := p.testBit 1 && q.testBit 7 &&
  decide (∀ v : V, p.testBit v = true → q.testBit v = false) && closed d p && closed d q

inductive Tree where
  | leaf (p q : ℕ)
  | fork (i : V) (s : ℕ) (left right : Tree)

def check : Tree → Domain → Bool
  | .leaf p q, d => good d p q
  | .fork i s l r, d => check l (narrow d i s) && check r (narrow d i (4095 ^^^ s))

def rule (p q : ℕ) (i : V) (r : Tree) : Tree :=
  .fork i (if p.testBit i then p else q) (.leaf p q) r

def branchA : Tree :=
  rule 538 1477 4 <| rule 1106 2477 1 <| rule 594 2477 9 <| rule 1094 2729 0 <|
  rule 770 1237 9 <| rule 778 1237 3 <| rule 810 1237 5 <| rule 1094 2985 8 <|
  rule 46 1489 5 <| rule 518 1489 2 <| rule 1546 469 3 <| rule 3127 712 6 <|
  rule 1578 469 5 <| rule 2094 1489 11 <| rule 2858 1237 11 <| .leaf 3626 469

def branchB : Tree :=
  rule 1542 232 6 <| rule 2095 2000 9 <| rule 2107 1732 1 <| rule 1294 736 3 <| .leaf 3127 712

def branchC : Tree :=
  rule 106 1684 1 <| rule 110 656 9 <| rule 70 664 2 <| rule 1094 664 10 <|
  rule 1542 232 6 <| rule 1142 648 3 <| rule 1542 449 8 <| rule 110 1936 9 <| .leaf 1294 736

def cert : Tree :=
  rule 618 3477 7 <| rule 2603 1492 6 <| rule 1303 2792 4 <| rule 2602 1493 11 <|
  rule 587 3508 3 <| rule 1287 2792 10 <| rule 554 1493 5 <| rule 263 2792 2 <|
  rule 579 3508 9 <| rule 67 3508 1 <| rule 258 2792 1 <| rule 2114 1461 1 <|
  rule 2626 1461 9 <| rule 2634 1461 3 <| rule 2650 160 5 <| rule 1335 2240 6 <|
  rule 2055 744 2 <| rule 3079 744 10 <| rule 3095 744 4 <| rule 602 2465 8 <|
  rule 602 2209 0 <| rule 602 2469 2 <| rule 602 3493 10 <| rule 1606 2224 11 <|
  rule 1606 2233 0 <| rule 1606 2489 8 <| rule 1602 2477 9 <| rule 1606 152 7 <|
  rule 1606 176 5 <| rule 3374 193 0 <| rule 14 2033 3 <|
  .fork 7 2 (.fork 10 64 branchA branchB) branchC

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem certified : check cert initial = true := by decide +kernel

def Fits (x : V → V) (d : Domain) := ∀ v, (d v).testBit (x v) = true

theorem narrowFits {x : V → V} {d : Domain} (h : Fits x d) (i : V) (s : ℕ)
    (hs : s.testBit (x i) = true) : Fits x (narrow d i s) := by
  intro v
  by_cases e : v = i
  · subst v
    simp [narrow, Nat.testBit_and, h i, hs]
  · simpa [narrow, e] using h v

theorem extract (x : V → V) (t : Tree) (d : Domain) (hf : Fits x d) (hc : check t d = true) :
    ∃ d' p q, Fits x d' ∧ good d' p q = true := by
  induction t generalizing d with
  | leaf p q => exact ⟨d, p, q, hf, hc⟩
  | fork i s l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hc
    cases e : s.testBit (x i) with
    | true => exact hl _ (narrowFits hf i s e) a
    | false =>
      have full : ∀ v : V, Nat.testBit 4095 v = true := by decide
      exact hr _ (narrowFits hf i _ (by simp [Nat.testBit_xor, full, e])) b

theorem walk {M : List (List ℕ)} {x : V → V} {d : Domain}
    (hx : ∀ v : V, (x v).val ∈ M.getD v []) (hd : Fits x d)
    (hb : ∀ v : V, ∀ w ∈ base.getD v [], w ∈ M.getD v [] ∧ w < 12)
    (s : ℕ) (a : V) (ha : s.testBit a = true) (hc : closed d s = true) :
    ∃ f : ℕ → V, f 0 = a ∧ (∀ i, (f (i+1)).val ∈ M.getD (f i) []) ∧
      ∀ i, s.testBit (f i) = true := by
  let T := {v : V // s.testBit v = true}
  have next (v : T) : ∃ w : T, w.val.val ∈ M.getD v.val [] := by
    rcases of_decide_eq_true hc v.val v.property with h | h
    · obtain ⟨w, hw, hs⟩ := List.any_eq_true.mp h
      obtain ⟨hm, hlt⟩ := hb _ _ hw
      exact ⟨⟨⟨w, hlt⟩, hs⟩, hm⟩
    · exact ⟨⟨x v.val, h _ (hd _)⟩, hx _⟩
  let f : ℕ → T := Nat.rec ⟨a, ha⟩ (fun _ v => (next v).choose)
  exact ⟨fun i => (f i).val, rfl, fun i => (next (f i)).choose_spec, fun i => (f i).property⟩

end PEqualNP.Outside.L_lib_28830

open PEqualNP.Outside.L_lib_28830

theorem PEqualNP.Outside.L_lib_28830 : (let N : List (List ℕ) := [[1, 8], [2, 9], [3, 10], [4, 5], [5, 7], [6, 11], [0, 1], [5, 6], [1, 2], [2, 3], [3, 4], [0, 6]]
∀ M : List (List ℕ), M.length = 12 →
  (∀ v : ℕ, v < 12 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 7 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  change ∀ v : ℕ, v < 12 → (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 12 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card at h
  have small : ∀ v : V, (base.getD v []).toFinset.card ≤ 2 := by decide
  have initialOK : ∀ v w : V, w ≠ v → w.val ∉ base.getD v [] → (initial v).testBit w = true := by
    decide +kernel
  have extra (v : V) : ∃ w : V, w.val ∈ M.getD v [] ∧ (initial v).testBit w = true := by
    obtain ⟨_, hb, hc⟩ := h v v.isLt
    have ex : ∃ w ∈ M.getD v [], w ∉ base.getD v [] := by
      by_contra! hn
      have sub : (M.getD v []).toFinset ⊆ (base.getD v []).toFinset := by
        intro w hw
        exact List.mem_toFinset.mpr (hn w (List.mem_toFinset.mp hw))
      have := Finset.card_le_card sub
      have := small v
      omega
    obtain ⟨w, hw, hn⟩ := ex
    obtain ⟨hlt, hne⟩ := hb _ hw
    exact ⟨⟨w, hlt⟩, hw, initialOK v _ (fun e => hne (congrArg Fin.val e)) hn⟩
  let x := fun v => (extra v).choose
  obtain ⟨d, p, q, hd, hg⟩ := extract x cert initial (fun v => (extra v).choose_spec.2) certified
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hp,hq⟩,hne⟩,hcp⟩,hcq⟩ := hg
  have hb (v : V) (w : ℕ) (hw : w ∈ base.getD v []) : w ∈ M.getD v [] ∧ w < 12 := by
    have hm := (h v v.isLt).1 _ hw
    exact ⟨hm, ((h v v.isLt).2.1 w hm).1⟩
  obtain ⟨f, hf, fs, fm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb p 1 hp hcp
  obtain ⟨g, hg, gs, gm⟩ := walk (fun v => (extra v).choose_spec.1) hd hb q 7 hq hcq
  refine ⟨fun i => (f i).val, fun i => (g i).val, congrArg Fin.val hf, congrArg Fin.val hg,
    fun i => ⟨fs i, gs i⟩, ?_⟩
  intro i j e
  change (f i).val = (g j).val at e
  have hn := hne (f i) (fm i)
  rw [e, gm j] at hn
  contradiction
