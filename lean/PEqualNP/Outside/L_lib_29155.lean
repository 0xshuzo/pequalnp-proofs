import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_29155_aux

abbrev Vertex := Fin 14

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [4, 5], [11, 12], [6, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [5, 6, 12], [5, 6], [0, 6]]

def baseEdge (v w : Vertex) : Prop := w.val ∈ base.getD v.val []

instance (v w : Vertex) : Decidable (baseEdge v w) := by
  unfold baseEdge
  infer_instance

abbrev Domains := Vertex → Nat

def inMask (mask : Nat) (v : Vertex) : Prop := mask.testBit v.val = true

instance (mask : Nat) (v : Vertex) : Decidable (inMask mask v) := by
  unfold inMask
  infer_instance

def initial : Domains := fun v =>
  ([15998, 15865, 15347, 16327, 10223, 8095, 16316, 128, 16121, 15859, 15335, 2048, 12191, 8126] : List Nat).getD v.val 0

def color (mask : Nat) (v : Vertex) : Bool := mask.testBit v.val

def Anchors (mask : Nat) : Prop := color mask 0 = true ∧ color mask 2 = false

instance (mask : Nat) : Decidable (Anchors mask) := by
  unfold Anchors
  infer_instance

abbrev Fits (D : Domains) (extra : Vertex → Vertex) : Prop :=
  ∀ v, inMask (D v) (extra v)

abbrev HasArc (extra : Vertex → Vertex) (v w : Vertex) : Prop :=
  baseEdge v w ∨ (v ≠ 7 ∧ v ≠ 11 ∧ w = extra v)

def Stable (extra : Vertex → Vertex) (mask : Nat) : Prop :=
  Anchors mask ∧ ∀ v, ∃ w, HasArc extra v w ∧ color mask v = color mask w

def complement (mask : Nat) : Nat := 16383 ^^^ mask

theorem bit_complement (mask : Nat) (w : Vertex) :
    (complement mask).testBit w.val = !(mask.testBit w.val) := by
  have h : (16383 : Nat).testBit w.val = true :=
    (by decide +kernel : ∀ w : Vertex, (16383 : Nat).testBit w.val = true) w
  rw [complement, Nat.testBit_xor, h, Bool.true_xor]

def outside (mask : Nat) (v : Vertex) : Nat :=
  if color mask v then complement mask else mask

theorem bit_outside (mask : Nat) (v w : Vertex) :
    inMask (outside mask v) w ↔ color mask v ≠ color mask w := by
  unfold inMask outside
  cases hv : color mask v
  · change color mask w = true ↔ false ≠ color mask w
    cases color mask w <;> decide
  · change (complement mask).testBit w.val = true ↔ true ≠ color mask w
    rw [bit_complement]
    change (!color mask w) = true ↔ true ≠ color mask w
    cases color mask w <;> decide

-- Only vertices without an original arc of their own color need their new arc.
def Covered (D : Domains) (mask : Nat) (v : Vertex) : Prop :=
  (∃ w, baseEdge v w ∧ color mask v = color mask w) ∨
    (v ≠ 7 ∧ v ≠ 11 ∧ D v &&& outside mask v = 0)

instance (D : Domains) (mask : Nat) (v : Vertex) : Decidable (Covered D mask v) := by
  unfold Covered
  infer_instance

theorem internal_arc {D : Domains} {extra : Vertex → Vertex} (hf : Fits D extra)
    {mask : Nat} {v : Vertex} (h : Covered D mask v) :
    ∃ w, HasArc extra v w ∧ color mask v = color mask w := by
  rcases h with ⟨w, he, hc⟩ | ⟨h7, h11, hzero⟩
  · exact ⟨w, Or.inl he, hc⟩
  · refine ⟨extra v, Or.inr ⟨h7, h11, rfl⟩, ?_⟩
    by_contra hn
    have hb := (bit_outside mask v (extra v)).mpr hn
    have hf' := hf v
    unfold inMask at hb hf'
    have hz := congrArg (fun n : Nat => n.testBit (extra v).val) hzero
    simp [Nat.testBit_and, hf', hb] at hz

def restrict (D : Domains) (picks : Nat) (i : Vertex) : Domains := fun v =>
  if v = i then D v &&& picks else D v

theorem fits_restrict {D : Domains} {extra : Vertex → Vertex} {i : Vertex}
    {picks : Nat} (hf : Fits D extra) (hp : inMask picks (extra i)) :
    Fits (restrict D picks i) extra := by
  intro v
  by_cases hv : v = i
  · subst v
    have hi := hf i
    unfold inMask at hi hp ⊢
    simp [restrict, Nat.testBit_and, hi, hp]
  · simpa only [restrict, if_neg hv] using hf v

def StepOK (D : Domains) (mask : Nat) (i : Vertex) : Prop :=
  Anchors mask ∧ i ≠ 7 ∧ i ≠ 11 ∧ ∀ v, v ≠ i → Covered D mask v

instance (D : Domains) (mask : Nat) (i : Vertex) : Decidable (StepOK D mask i) := by
  unfold StepOK
  infer_instance

def Finish (D : Domains) (mask : Nat) : Prop := Anchors mask ∧ ∀ v, Covered D mask v

instance (D : Domains) (mask : Nat) : Decidable (Finish D mask) := by
  unfold Finish
  infer_instance

-- A step removes choices that already supply a stable partition.
-- A split checks its two complementary restrictions independently.
inductive Certificate where
  | finish (mask : Nat)
  | step (mask : Nat) (i : Vertex) (rest : Certificate)
  | split (picks : Nat) (i : Vertex) (inside outside : Certificate)

def verify (D : Domains) : Certificate → Bool
  | .finish mask => decide (Finish D mask)
  | .step mask i rest => decide (StepOK D mask i) &&
      verify (restrict D (outside mask i) i) rest
  | .split picks i yes no => verify (restrict D picks i) yes &&
      verify (restrict D (complement picks) i) no

theorem certificate_sound (D : Domains) (C : Certificate) (h : verify D C = true)
    (extra : Vertex → Vertex) (hf : Fits D extra) : ∃ mask, Stable extra mask := by
  induction C generalizing D with
  | finish mask =>
    have hfin : Finish D mask := of_decide_eq_true h
    exact ⟨mask, hfin.1, fun v => internal_arc hf (hfin.2 v)⟩
  | step mask i rest ih =>
    obtain ⟨hcheck, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hc : StepOK D mask i := of_decide_eq_true hcheck
    obtain ⟨ha, h7, h11, hcover⟩ := hc
    by_cases he : color mask i = color mask (extra i)
    · refine ⟨mask, ha, fun v => ?_⟩
      by_cases hv : v = i
      · subst v
        exact ⟨extra i, Or.inr ⟨h7, h11, rfl⟩, he⟩
      · exact internal_arc hf (hcover v hv)
    · exact ih (restrict D (outside mask i) i) hrest
        (fits_restrict hf ((bit_outside mask i (extra i)).mpr he))
  | split picks i yes no ihyes ihno =>
    obtain ⟨hyes, hno⟩ := Bool.and_eq_true_iff.mp h
    cases hp : picks.testBit (extra i).val
    · have hp' : inMask (complement picks) (extra i) := by
        simp [inMask, bit_complement, hp]
      exact ihno (restrict D (complement picks) i) hno (fits_restrict hf hp')
    · exact ihyes (restrict D picks i) hyes (fits_restrict hf hp)

def steps (seq : List (Nat × Vertex)) (last : Certificate) : Certificate :=
  seq.foldr (fun step rest => .step step.1 step.2 rest) last

def branch1 : Certificate :=
  steps [(14817, 4), (10721, 12), (15377, 0), (14841, 10), (12737, 5),
    (7571, 1), (4545, 13), (5851, 2), (4827, 10), (7891, 9),
    (15347, 3), (13219, 6), (13195, 6), (4523, 1), (15763, 6)] (.finish 811)

def branch2 : Certificate :=
  steps [(12729, 10), (14833, 3), (13259, 5), (5067, 13), (2779, 10),
    (1923, 6), (13707, 2), (16115, 9), (15603, 1)] (.finish 267)

def branch3 : Certificate :=
  steps [(12257, 10), (10121, 2), (14275, 5), (6051, 6), (14241, 10),
    (12259, 12), (16275, 6), (15763, 1)] (.finish 8363)

def branch4 : Certificate :=
  steps [(6073, 2), (15761, 12), (12217, 2), (9617, 4), (7601, 3),
    (15091, 9), (14579, 1), (16355, 4), (16273, 12), (14449, 0),
    (10129, 4)] (.split 16 8 branch2 branch3)

-- After the initial cuts, vertex 8 only needs cases for extra arcs to 6, 4, and 10.
def branch5 : Certificate :=
  steps [(13225, 8), (3409, 13), (11601, 5), (9003, 6), (4811, 3),
    (747, 12), (12841, 0), (4803, 9), (4291, 1), (15737, 2),
    (15211, 4), (15227, 10), (16371, 3), (16123, 2), (15099, 10),
    (15083, 4), (12971, 6), (11177, 8), (13777, 5), (11115, 12),
    (10793, 0), (5585, 13), (6891, 4), (4161, 0), (2763, 3),
    (2755, 9), (2243, 1), (387, 1)] (.split 64 8 branch1 branch4)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem verified_propagation : verify initial branch5 = true := by
  decide +kernel

theorem initial_edges (v w : Vertex) :
    inMask (initial v) w ↔
      (if v = 7 ∨ v = 11 then w = v else w ≠ v ∧ ¬ baseEdge v w) :=
  (by decide +kernel : ∀ v w : Vertex, inMask (initial v) w ↔
    (if v = 7 ∨ v = 11 then w = v else w ≠ v ∧ ¬ baseEdge v w)) v w

theorem choose_extra_arcs (M : List (List Nat)) (hM : ∀ v : Nat, v < 14 →
    (∀ w ∈ base.getD v [], w ∈ M.getD v []) ∧
    (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ extra : Vertex → Vertex, Fits initial extra ∧
      ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val [] := by
  classical
  have pick (v : Vertex) : ∃ w : Vertex, inMask (initial v) w ∧
      (v ≠ 7 → v ≠ 11 → w.val ∈ M.getD v.val []) := by
    by_cases hv : v = 7 ∨ v = 11
    · refine ⟨v, (initial_edges v v).mpr (by simp [hv]), ?_⟩
      exact fun h7 h11 => (hv.elim h7 h11).elim
    · have hsmall : (base.getD v.val []).toFinset.card = 2 :=
        (by decide +kernel : ∀ v : Vertex, ¬ (v = 7 ∨ v = 11) → (base.getD v.val []).toFinset.card = 2) v hv
      have hlarge := (hM v.val v.isLt).2.2
      have hcard : (base.getD v.val []).toFinset.card < (M.getD v.val []).toFinset.card := by omega
      obtain ⟨w,hwm,hwn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have hm := List.mem_toFinset.mp hwm
      obtain ⟨hw,hd⟩ := (hM v.val v.isLt).2.1 w hm
      let u : Vertex := ⟨w,hw⟩
      have hne : u ≠ v := fun he => hd (congrArg Fin.val he)
      have hbase : ¬ baseEdge v u := fun h => hwn (List.mem_toFinset.mpr h)
      exact ⟨u,(initial_edges v u).mpr (by simp [hv,hne,hbase]),fun _ _ => hm⟩
  let extra (v : Vertex) := Classical.choose (pick v)
  have he (v : Vertex) := Classical.choose_spec (pick v)
  refine ⟨extra,fun v => (he v).1,fun v w hw => ?_⟩
  rcases hw with h | ⟨h7,h11,rfl⟩
  · exact (hM v.val v.isLt).1 _ h
  · exact (he v).2 h7 h11

theorem two_walks (M : List (List Nat)) {extra : Vertex → Vertex} {mask : Nat}
    (h : Stable extra mask) (hM : ∀ v w, HasArc extra v w → w.val ∈ M.getD v.val []) :
    ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i, p (i+1) ∈ M.getD (p i) [] ∧ q (i+1) ∈ M.getD (q i) []) ∧
      ∀ i j, p i ≠ q j := by
  classical
  let step (v : Vertex) := Classical.choose (h.2 v)
  have hs (v : Vertex) := Classical.choose_spec (h.2 v)
  let walk (v : Vertex) (i : Nat) : Vertex := Nat.rec v (fun _ x => step x) i
  have hcol (v : Vertex) (i : Nat) : color mask (walk v i) = color mask v := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hs (walk v i)).2.symm.trans ih
  refine ⟨fun i => (walk 0 i).val,fun i => (walk 2 i).val,rfl,rfl,?_,?_⟩
  · intro i
    exact ⟨hM (walk 0 i) (step (walk 0 i)) (hs (walk 0 i)).1,
      hM (walk 2 i) (step (walk 2 i)) (hs (walk 2 i)).1⟩
  · intro i j heq
    have hv : walk 0 i = walk 2 j := Fin.ext heq
    have hh := (hcol 0 i).symm.trans ((congrArg (color mask) hv).trans (hcol 2 j))
    rw [h.1.1,h.1.2] at hh
    contradiction

end PEqualNP.Outside.L_lib_29155_aux

open PEqualNP.Outside.L_lib_29155_aux in
theorem PEqualNP.Outside.L_lib_29155 :
  let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [4, 5], [11, 12], [6, 13], [0, 1], [1, 2, 8], [1, 2], [2, 3], [3, 4], [5, 6, 12], [5, 6], [0, 6]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M hLength hM
  obtain ⟨extra, hfit, hArc⟩ := choose_extra_arcs M hM
  obtain ⟨mask, hstable⟩ := certificate_sound initial branch5 verified_propagation extra hfit
  exact two_walks M hstable hArc
