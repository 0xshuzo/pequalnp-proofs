import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17440.Sibling

namespace Evaluation

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read {N : ℕ} (x : Fin N → Bool) (i : Fin N) : (List.ofFn x).getD i.val false = x i := by
  simp [List.getD_eq_getElem?_getD]

def part (w : List Bool) (v : ℕ) (rest : List ℕ) (i : ℕ) : Bool :=
  w.getD v false || (rest.take i).any fun r => w.getD r false

def acc (w : List Bool) (v : ℕ) (rest : List ℕ) (k : ℕ) : List Bool :=
  w ++ (List.range k).map fun i => part w v rest (i + 1)

theorem acc_length (w v rest k) : (acc w v rest k).length = w.length + k := by simp [acc]

theorem acc_low (w v rest k) (i : ℕ) (h : i < w.length) :
    (acc w v rest k).getD i false = w.getD i false := List.getD_append _ _ _ _ h

theorem acc_chain (w : List Bool) (v : ℕ) (rest : List ℕ) (k : ℕ) (hv : v < w.length)
    (hk : k ≤ rest.length) :
    (acc w v rest k).getD ((v :: (List.range rest.length).map (fun j => w.length + j)).getD k 0) false =
      part w v rest k := by
  cases k with
  | zero =>
    rw [List.getD_cons_zero, acc_low _ _ _ _ _ hv]
    simp [part]
  | succ k =>
    rw [List.getD_cons_succ]
    have : ((List.range rest.length).map (fun j => w.length + j)).getD k 0 = w.length + k := by
      rw [List.getD_eq_getElem?_getD]
      simp [show k < rest.length by omega]
    rw [this, acc, List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_eq_getElem?_getD]
    simp

theorem chain_run (w : List Bool) (v : ℕ) (rest : List ℕ) (hv : v < w.length)
    (hr : ∀ r ∈ rest, r < w.length) (k : ℕ) (hk : k ≤ rest.length) :
    ((List.range k).map (fun i => (⟨GateOp.or,
      [(v :: (List.range rest.length).map (fun j => w.length + j)).getD i 0, rest.getD i 0]⟩ : Gate))).foldl
        step w = acc w v rest k := by
  induction k with
  | zero => simp [acc]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, step, GateOp.eval]
    rw [acc_chain w v rest k hv (by omega)]
    have hk' : k < rest.length := by omega
    have g : rest.getD k 0 = rest[k] := by
      rw [List.getD_eq_getElem?_getD]
      simp [hk']
    rw [g, acc_low _ _ _ _ _ (hr _ (List.getElem_mem hk'))]
    rw [acc, acc, List.range_succ, List.map_append, List.append_assoc]
    congr 2
    simp only [List.map_cons, List.map_nil, part, List.any_cons, List.any_nil, id, Bool.or_false]
    rw [List.take_succ_eq_append_getElem hk', List.any_append]
    simp [Bool.or_assoc]

theorem block_length (B a t v : ℕ) (rest : List ℕ) (lead : Bool) :
    (blockGates B a t v rest lead).length = rest.length + 1 + if lead then 0 else 1 := by
  cases lead <;> simp [blockGates]

theorem block_run (w : List Bool) (a t v : ℕ) (rest : List ℕ) (lead : Bool)
    (ha : lead = false → a < w.length) (ht : t < w.length) (hv : v < w.length)
    (hr : ∀ r ∈ rest, r < w.length) :
    ((blockGates w.length a t v rest lead).foldl step w).length =
        w.length + (blockGates w.length a t v rest lead).length ∧
      (∀ i < w.length, ((blockGates w.length a t v rest lead).foldl step w).getD i false = w.getD i false) ∧
      ((blockGates w.length a t v rest lead).foldl step w).getD
        (w.length + (blockGates w.length a t v rest lead).length - 1) false =
        ((!lead && w.getD a false) || (w.getD t false && (v :: rest).any fun r => w.getD r false)) := by
  have full : part w v rest rest.length = (v :: rest).any fun r => w.getD r false := by
    simp [part]
  let w1 := acc w v rest rest.length
  let b : Bool := w.getD t false && (v :: rest).any fun r => w.getD r false
  have l1 : w1.length = w.length + rest.length := acc_length _ _ _ _
  have first : step w1 ⟨GateOp.and, [t, (v :: (List.range rest.length).map
      (fun j => w.length + j)).getD rest.length 0]⟩ = w1 ++ [b] := by
    simp only [step, GateOp.eval, List.map_cons, List.map_nil, w1]
    rw [acc_chain w v rest _ hv le_rfl, acc_low _ _ _ _ _ ht, full]
    simp [b]
  have low (i : ℕ) (hi : i < w.length) (l : List Bool) : (w1 ++ l).getD i false = w.getD i false := by
    rw [List.getD_append _ _ _ _ (by omega)]
    exact acc_low _ _ _ _ _ hi
  have last (u : List Bool) (c : Bool) (j : ℕ) (hj : j = u.length) : (u ++ [c]).getD j false = c := by
    rw [hj, List.getD_append_right _ _ _ _ le_rfl]
    simp
  cases lead with
  | true =>
    have run : (blockGates w.length a t v rest true).foldl step w = w1 ++ [b] := by
      rw [blockGates, List.foldl_append, chain_run w v rest hv hr _ le_rfl]
      simp only [if_true, List.foldl_cons, List.foldl_nil]
      exact first
    rw [run, block_length]
    refine ⟨by simp [l1]; omega, fun i hi => low i hi _, ?_⟩
    rw [last _ _ _ (by rw [l1]; simp)]
    simp [b]
  | false =>
    have run : (blockGates w.length a t v rest false).foldl step w = (w1 ++ [b]) ++ [w.getD a false || b] := by
      rw [blockGates, List.foldl_append, chain_run w v rest hv hr _ le_rfl]
      simp only [Bool.false_eq_true, if_false, List.foldl_cons, List.foldl_nil]
      rw [show step (acc w v rest rest.length) _ = _ from first]
      simp only [step, GateOp.eval, List.map_cons, List.map_nil]
      rw [low a (ha rfl), last w1 b _ (by rw [l1])]
      simp
    rw [run, block_length]
    refine ⟨by simp [l1]; omega, fun i hi => ?_, ?_⟩
    · rw [List.append_assoc]
      exact low i hi _
    · rw [last _ _ _ (by simp [l1]; omega)]
      simp [b]

def hit (w : List Bool) (own : List (ℕ × List ℕ)) : Bool :=
  own.any fun o => w.getD o.1 false && o.2.any fun r => w.getD r false

theorem hit_congr (w w' : List Bool) (n : ℕ) (own : List (ℕ × List ℕ))
    (h : ∀ i < n, w.getD i false = w'.getD i false) (ho : ∀ o ∈ own, o.1 < n ∧ ∀ r ∈ o.2, r < n) :
    hit w own = hit w' own := by
  rw [Bool.eq_iff_iff]
  simp only [hit, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨o, hm, h1, r, hr, h2⟩
    exact ⟨o, hm, by rw [← h _ (ho o hm).1]; exact h1, r, hr, by rw [← h _ ((ho o hm).2 r hr)]; exact h2⟩
  · rintro ⟨o, hm, h1, r, hr, h2⟩
    exact ⟨o, hm, by rw [h _ (ho o hm).1]; exact h1, r, hr, by rw [h _ ((ho o hm).2 r hr)]; exact h2⟩

theorem cover_run (n : ℕ) (own : List (ℕ × List ℕ)) (ho : ∀ o ∈ own, o.1 < n ∧ ∀ r ∈ o.2, r < n)
    (w : List Bool) (hw : n ≤ w.length) (a : ℕ) (ha : a < w.length) :
    ((coverGatesB w.length false a own).foldl step w).getD
      (if (coverGatesB w.length false a own).length = 0 then a
        else w.length + (coverGatesB w.length false a own).length - 1) false =
      (w.getD a false || hit w own) := by
  induction own generalizing w a with
  | nil => simp [coverGatesB, hit]
  | cons o os ih =>
    have hos : ∀ o ∈ os, o.1 < n ∧ ∀ r ∈ o.2, r < n := fun o h => ho o (List.mem_cons_of_mem _ h)
    obtain ⟨t, l⟩ := o
    cases l with
    | nil =>
      rw [coverGatesB, ih hos w hw a ha]
      simp [hit]
    | cons v rest =>
      obtain ⟨h1, h2⟩ := ho (t, v :: rest) List.mem_cons_self
      have ht : t < w.length := by have : t < n := h1; omega
      have hr : ∀ r ∈ v :: rest, r < w.length := fun r h => lt_of_lt_of_le (h2 r h) hw
      obtain ⟨q1, q2, q3⟩ := block_run w a t v rest false (fun _ => ha) ht (hr v List.mem_cons_self)
        (fun r h => hr r (List.mem_cons_of_mem _ h))
      have pos : 0 < (blockGates w.length a t v rest false).length := by rw [block_length]; omega
      rw [coverGatesB, List.foldl_append]
      generalize hbg : blockGates w.length a t v rest false = bg at *
      have key := ih hos (bg.foldl step w) (by omega) (w.length + bg.length - 1) (by omega)
      rw [q1] at key
      rw [q3] at key
      rw [List.length_append]
      have idx : (if bg.length + (coverGatesB (w.length + bg.length) false (w.length + bg.length - 1) os).length = 0
          then a else w.length + (bg.length +
            (coverGatesB (w.length + bg.length) false (w.length + bg.length - 1) os).length) - 1) =
          if (coverGatesB (w.length + bg.length) false (w.length + bg.length - 1) os).length = 0
            then w.length + bg.length - 1 else w.length + bg.length +
            (coverGatesB (w.length + bg.length) false (w.length + bg.length - 1) os).length - 1 := by
        rw [if_neg (by omega)]
        split <;> omega
      rw [idx, key, hit_congr _ w n os (fun i hi => q2 i (by omega)) hos]
      simp [hit, Bool.or_assoc]

theorem cover_length (own : List (ℕ × List ℕ)) (ho : ∀ o ∈ own, o.2 ≠ []) (B a : ℕ) :
    (coverGatesB B false a own).length = (own.map fun o => o.2.length).sum + own.length := by
  induction own generalizing B a with
  | nil => simp [coverGatesB]
  | cons o os ih =>
    obtain ⟨t, l⟩ := o
    cases l with
    | nil => exact absurd rfl (ho (t, []) List.mem_cons_self)
    | cons v rest =>
      rw [coverGatesB, List.length_append, ih (fun o h => ho o (List.mem_cons_of_mem _ h)), block_length]
      simp
      omega

theorem cover_all (n : ℕ) (own : List (ℕ × List ℕ)) (ho : ∀ o ∈ own, o.1 < n ∧ ∀ r ∈ o.2, r < n)
    (hne : ∀ o ∈ own, o.2 ≠ []) :
    (coverCircuitB n own).size = (own.map fun o => o.2.length).sum + own.length - 1 ∧
      ∀ w : List Bool, w.length = n → (coverCircuitB n own).eval w = hit w own := by
  cases own with
  | nil =>
    refine ⟨by simp [coverCircuitB, coverGatesB, Circuit.size], ?_⟩
    intro w hw
    simp only [coverCircuitB, coverGatesB, if_true]
    change w.getD n false = false
    exact List.getD_eq_default _ _ hw.le
  | cons o os =>
    obtain ⟨t, l⟩ := o
    cases l with
    | nil => exact absurd rfl (hne (t, []) List.mem_cons_self)
    | cons v rest =>
      have hos : ∀ o ∈ os, o.1 < n ∧ ∀ r ∈ o.2, r < n := fun o h => ho o (List.mem_cons_of_mem _ h)
      have len := block_length n 0 t v rest true
      rw [coverCircuitB, if_neg (by
        rw [coverGatesB]
        intro h
        have := congrArg List.length h
        rw [List.length_append, len] at this
        simp at this)]
      constructor
      · change (coverGatesB n true 0 ((t, v :: rest) :: os)).length = _
        rw [coverGatesB, List.length_append, cover_length os (fun o h => hne o (List.mem_cons_of_mem _ h)), len]
        simp
        omega
      · intro w hw
        subst hw
        obtain ⟨h1, h2⟩ := ho (t, v :: rest) List.mem_cons_self
        obtain ⟨q1, q2, q3⟩ := block_run w 0 t v rest true (fun h => by cases h) h1
          (h2 v List.mem_cons_self) (fun r h => h2 r (List.mem_cons_of_mem _ h))
        change ((coverGatesB w.length true 0 ((t, v :: rest) :: os)).foldl step w).getD _ false = _
        rw [coverGatesB, List.foldl_append, List.length_append]
        generalize hbg : blockGates w.length 0 t v rest true = bg at *
        have pos : 0 < bg.length := by rw [len]; omega
        have key := cover_run w.length os hos (bg.foldl step w) (by omega) (w.length + bg.length - 1) (by omega)
        rw [q1, q3] at key
        have idx : w.length + (bg.length +
            (coverGatesB (w.length + bg.length) false (w.length + bg.length - 1) os).length) - 1 =
          if (coverGatesB (w.length + bg.length) false (w.length + bg.length - 1) os).length = 0
            then w.length + bg.length - 1 else w.length + bg.length +
            (coverGatesB (w.length + bg.length) false (w.length + bg.length - 1) os).length - 1 := by
          split <;> omega
        rw [idx, key, hit_congr _ w w.length os q2 hos]
        simp [hit]

theorem main : ∀ (x1 x2 : ℕ) (x3 : Fin x1 → Fin x2 → Prop) [x4 : DecidableRel x3] (x5 : List (ℕ × List ℕ)),   let x6 : ℕ := x1 + x2;   (∀ x7 ∈ x5, x7.2 ≠ [] ∧ ((x7.1 < x1 ∧ ∀ x9 ∈ x7.2, x1 ≤ x9 ∧ x9 < x6) ∨ x1 ≤ x7.1 ∧ x7.1 < x6 ∧ ∀ x9 ∈ x7.2, x9 < x1)) →     (∀ (x8 : Fin x1) (x9 : Fin x2), x3 x8 x9 ↔ ∃ x10 ∈ x5, x10.1 = ↑x8 ∧ x1 + ↑x9 ∈ x10.2 ∨ x10.1 = x1 + ↑x9 ∧ ↑x8 ∈ x10.2) →       have x9 : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.MetaComplexity.coverCircuitB x6 x5;       x9.size = (List.map (fun (x10 : ℕ × List ℕ) => x10.2.length) x5).sum + x5.length - (1 : ℕ) ∧ ∀ (x10 : Fin x6 → Bool), PEqualNP.MetaComplexity.circuitFun x6 x9 x10 = Decidable.decide (∃ (x11 : Fin x1) (x12 : Fin x2), x3 x11 x12 ∧ x10 (Fin.castAdd x2 x11) = Bool.true ∧ x10 (Fin.natAdd x1 x12) = Bool.true) := by
  intro n m R _ own N hshape hedge
  have hlt : ∀ o ∈ own, o.1 < n + m ∧ ∀ r ∈ o.2, r < n + m := by
    intro o ho
    rcases (hshape o ho).2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨by omega, fun r hr => (h2 r hr).2⟩
    · exact ⟨h2, fun r hr => by have := h3 r hr; omega⟩
  obtain ⟨hs, hv⟩ := cover_all (n + m) own hlt (fun o h => (hshape o h).1)
  refine ⟨hs, fun x => ?_⟩
  change (coverCircuitB (n + m) own).eval (List.ofFn x) = _
  rw [hv _ List.length_ofFn, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [hit, List.any_eq_true, Bool.and_eq_true]
  have pt (p : Fin n) : (List.ofFn x).getD p.val false = x (Fin.castAdd m p) := read x (Fin.castAdd m p)
  have ln (l : Fin m) : (List.ofFn x).getD (n + l.val) false = x (Fin.natAdd n l) := read x (Fin.natAdd n l)
  constructor
  · rintro ⟨o, ho, h1, r, hr, h2⟩
    rcases (hshape o ho).2 with ⟨s1, s2⟩ | ⟨s1, s2, s3⟩
    · obtain ⟨r1, r2⟩ := s2 r hr
      obtain ⟨l, hl⟩ : ∃ l : Fin m, n + l.val = r := ⟨⟨r - n, by omega⟩, by simp; omega⟩
      refine ⟨⟨o.1, s1⟩, l, (hedge _ _).mpr ⟨o, ho, Or.inl ⟨rfl, hl ▸ hr⟩⟩, ?_, ?_⟩
      · rw [← pt]
        exact h1
      · rw [← ln, hl]
        exact h2
    · obtain ⟨l, hl⟩ : ∃ l : Fin m, n + l.val = o.1 := ⟨⟨o.1 - n, by omega⟩, by simp; omega⟩
      refine ⟨⟨r, s3 r hr⟩, l, (hedge _ _).mpr ⟨o, ho, Or.inr ⟨hl.symm, hr⟩⟩, ?_, ?_⟩
      · rw [← pt]
        exact h2
      · rw [← ln, hl]
        exact h1
  · rintro ⟨p, l, hR, h1, h2⟩
    obtain ⟨o, ho, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := (hedge p l).mp hR
    · exact ⟨o, ho, by rw [e1, pt]; exact h1, _, e2, by rw [ln]; exact h2⟩
    · exact ⟨o, ho, by rw [e1, ln]; exact h2, _, e2, by rw [pt]; exact h1⟩

end Evaluation

theorem Evaluation : ∀ (x1 x2 : ℕ) (x3 : Fin x1 → Fin x2 → Prop) [x4 : DecidableRel x3] (x5 : List (ℕ × List ℕ)),   let x6 : ℕ := x1 + x2;   (∀ x7 ∈ x5, x7.2 ≠ [] ∧ ((x7.1 < x1 ∧ ∀ x9 ∈ x7.2, x1 ≤ x9 ∧ x9 < x6) ∨ x1 ≤ x7.1 ∧ x7.1 < x6 ∧ ∀ x9 ∈ x7.2, x9 < x1)) →     (∀ (x8 : Fin x1) (x9 : Fin x2), x3 x8 x9 ↔ ∃ x10 ∈ x5, x10.1 = ↑x8 ∧ x1 + ↑x9 ∈ x10.2 ∨ x10.1 = x1 + ↑x9 ∧ ↑x8 ∈ x10.2) →       have x9 : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.MetaComplexity.coverCircuitB x6 x5;       x9.size = (List.map (fun (x10 : ℕ × List ℕ) => x10.2.length) x5).sum + x5.length - (1 : ℕ) ∧ ∀ (x10 : Fin x6 → Bool), PEqualNP.MetaComplexity.circuitFun x6 x9 x10 = Decidable.decide (∃ (x11 : Fin x1) (x12 : Fin x2), x3 x11 x12 ∧ x10 (Fin.castAdd x2 x11) = Bool.true ∧ x10 (Fin.natAdd x1 x12) = Bool.true) :=
  Evaluation.main

namespace Topology.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def Inv (p q : ℕ → Prop) (B : ℕ) (L : List Gate) (S T : Finset ℕ) : Prop :=
  (∀ (k : ℕ) (g : Gate), L[k]? = some g → (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2 ∧
    ∀ i ∈ g.inputs, i < B + k) ∧
  (∀ w ∈ S, ∃ (k : ℕ) (g : Gate), L[k]? = some g ∧ w = B + k ∧ g.op = GateOp.or ∧ ∀ i ∈ g.inputs, p i ∨ i ∈ S) ∧
  (∀ w ∈ T, ∃ (k : ℕ) (g : Gate), L[k]? = some g ∧ w = B + k ∧ g.op = GateOp.or ∧ ∀ i ∈ g.inputs, q i ∨ i ∈ T) ∧
  (∀ (k : ℕ) (g : Gate), L[k]? = some g → g.op = GateOp.and → ∃ a b, g.inputs = [a, b] ∧
     (((p a ∨ a ∈ S) ∧ (q b ∨ b ∈ T)) ∨ ((q a ∨ a ∈ T) ∧ (p b ∨ b ∈ S))))

theorem inv_swap {p q : ℕ → Prop} {B : ℕ} {L : List Gate} {S T : Finset ℕ}
    (h : Inv p q B L S T) : Inv q p B L T S := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h3, h2, ?_⟩
  intro k g hk ho
  obtain ⟨a, b, e, h⟩ := h4 k g hk ho
  exact ⟨a, b, e, h.symm⟩

theorem inv_nil (p q : ℕ → Prop) (B : ℕ) : Inv p q B [] ∅ ∅ := by
  simp [Inv]

theorem app_cases {L1 L2 : List Gate} {k : ℕ} {g : Gate} (h : (L1 ++ L2)[k]? = some g) :
    L1[k]? = some g ∨ ∃ k2, k = L1.length + k2 ∧ L2[k2]? = some g := by
  rw [List.getElem?_append] at h
  split at h
  · exact Or.inl h
  · exact Or.inr ⟨k - L1.length, by omega, h⟩

theorem app_left {L1 L2 : List Gate} {k : ℕ} {g : Gate} (h : L1[k]? = some g) :
    (L1 ++ L2)[k]? = some g := by
  have hk : k < L1.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hk]
  exact h

theorem app_right {L1 L2 : List Gate} {k : ℕ} {g : Gate} (h : L2[k]? = some g) :
    (L1 ++ L2)[L1.length + k]? = some g := by
  rw [List.getElem?_append_right (by omega)]
  simpa using h

theorem inv_app {p q : ℕ → Prop} {B : ℕ} {L1 L2 : List Gate} {S1 T1 S2 T2 : Finset ℕ}
    (h : Inv p q B L1 S1 T1) (h' : Inv p q (B + L1.length) L2 S2 T2) :
    Inv p q B (L1 ++ L2) (S1 ∪ S2) (T1 ∪ T2) := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := h'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k g hk
    rcases app_cases hk with h | ⟨k2, rfl, h⟩
    · exact a1 k g h
    · obtain ⟨x, y, z⟩ := b1 k2 g h
      exact ⟨x, y, fun i hi => by have := z i hi; omega⟩
  · intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨k, g, e1, e2, e3, e4⟩ := a2 w hw
      exact ⟨k, g, app_left e1, e2, e3, fun i hi => (e4 i hi).imp id (fun h => Finset.mem_union_left _ h)⟩
    · obtain ⟨k, g, e1, e2, e3, e4⟩ := b2 w hw
      exact ⟨L1.length + k, g, app_right e1, by omega, e3,
        fun i hi => (e4 i hi).imp id (fun h => Finset.mem_union_right _ h)⟩
  · intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨k, g, e1, e2, e3, e4⟩ := a3 w hw
      exact ⟨k, g, app_left e1, e2, e3, fun i hi => (e4 i hi).imp id (fun h => Finset.mem_union_left _ h)⟩
    · obtain ⟨k, g, e1, e2, e3, e4⟩ := b3 w hw
      exact ⟨L1.length + k, g, app_right e1, by omega, e3,
        fun i hi => (e4 i hi).imp id (fun h => Finset.mem_union_right _ h)⟩
  · intro k g hk ho
    rcases app_cases hk with h | ⟨k2, rfl, h⟩
    · obtain ⟨a, b, e, hh⟩ := a4 k g h ho
      refine ⟨a, b, e, ?_⟩
      simp only [Finset.mem_union]
      tauto
    · obtain ⟨a, b, e, hh⟩ := b4 k2 g h ho
      refine ⟨a, b, e, ?_⟩
      simp only [Finset.mem_union]
      tauto

theorem cval (B v1 m i : ℕ) (hi : i ≤ m) :
    (i = 0 ∧ (v1 :: (List.range m).map (fun j => B + j)).getD i 0 = v1) ∨
    (0 < i ∧ (v1 :: (List.range m).map (fun j => B + j)).getD i 0 = B + (i - 1)) := by
  cases i with
  | zero => left; simp
  | succ j =>
    right
    have hj : j < m := by omega
    simp [List.getD_eq_getElem?_getD, hj]

theorem block_get {B a t v1 : ℕ} {rest : List ℕ} {lead : Bool} {k : ℕ} {g : Gate}
    (h : (blockGates B a t v1 rest lead)[k]? = some g) :
    (k < rest.length ∧ g = ⟨GateOp.or,
      [(v1 :: (List.range rest.length).map (fun j => B + j)).getD k 0, rest.getD k 0]⟩) ∨
    (k = rest.length ∧ g = ⟨GateOp.and,
      [t, (v1 :: (List.range rest.length).map (fun j => B + j)).getD rest.length 0]⟩) ∨
    (k = rest.length + 1 ∧ lead = false ∧ g = ⟨GateOp.or, [a, B + rest.length]⟩) := by
  unfold blockGates at h
  rcases app_cases h with h | ⟨k2, hk, h⟩
  · left
    have hk : k < rest.length := by
      have := (List.getElem?_eq_some_iff.mp h).1
      simpa using this
    refine ⟨hk, ?_⟩
    simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at h
    exact h.symm
  · right
    simp only [List.length_map, List.length_range] at hk
    cases k2 with
    | zero =>
      left
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨by omega, h.symm⟩
    | succ k3 =>
      right
      cases lead with
      | true => simp at h
      | false =>
        cases k3 with
        | zero =>
          simp only [List.getElem?_cons_succ, Bool.false_eq_true, ite_false,
            List.getElem?_cons_zero, Option.some.injEq] at h
          exact ⟨by omega, rfl, h.symm⟩
        | succ k4 => simp at h

theorem block_chain {B a t v1 : ℕ} {rest : List ℕ} {lead : Bool} {k : ℕ} (hk : k < rest.length) :
    (blockGates B a t v1 rest lead)[k]? = some ⟨GateOp.or,
      [(v1 :: (List.range rest.length).map (fun j => B + j)).getD k 0, rest.getD k 0]⟩ := by
  unfold blockGates
  apply app_left
  simp [hk]

theorem rest_mem {rest : List ℕ} {k : ℕ} (hk : k < rest.length) : rest.getD k 0 ∈ rest := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem inv_block {p q : ℕ → Prop} {B a t v1 : ℕ} {rest : List ℕ} {lead : Bool}
    (hp : ∀ i, p i → i < B) (hq : ∀ i, q i → i < B) (ha : lead = false → a < B)
    (ht : q t) (hv : p v1) (hr : ∀ v ∈ rest, p v) :
    Inv p q B (blockGates B a t v1 rest lead)
      ((Finset.range rest.length).image (fun j => B + j)) ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k g hk
    rcases block_get hk with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
    · refine ⟨Or.inr rfl, rfl, ?_⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · rcases cval B v1 rest.length k (by omega) with ⟨_, e⟩ | ⟨h0, e⟩
        · rw [e]; have := hp _ hv; omega
        · rw [e]; omega
      · have := hp _ (hr _ (rest_mem h1)); omega
    · refine ⟨Or.inl rfl, rfl, ?_⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have := hq _ ht; omega
      · rcases cval B v1 rest.length rest.length (le_refl _) with ⟨_, e⟩ | ⟨h0, e⟩
        · rw [e]; have := hp _ hv; omega
        · rw [e]; omega
    · refine ⟨Or.inr rfl, rfl, ?_⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have := ha h2
      rcases hi with rfl | rfl <;> omega
  · intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    have hk : k < rest.length := Finset.mem_range.mp hk
    refine ⟨k, _, block_chain hk, rfl, rfl, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rcases cval B v1 rest.length k (by omega) with ⟨_, e⟩ | ⟨h0, e⟩
      · rw [e]; exact Or.inl hv
      · rw [e]; right
        exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · exact Or.inl (hr _ (rest_mem hk))
  · intro w hw
    simp at hw
  · intro k g hk ho
    rcases block_get hk with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
    · simp at ho
    · refine ⟨_, _, rfl, Or.inr ⟨Or.inl ht, ?_⟩⟩
      rcases cval B v1 rest.length rest.length (le_refl _) with ⟨_, e⟩ | ⟨h0, e⟩
      · rw [e]; exact Or.inl hv
      · rw [e]; right
        exact Finset.mem_image.mpr ⟨rest.length - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · simp at ho

theorem block_len (B a t v1 : ℕ) (rest : List ℕ) (lead : Bool) :
    1 ≤ (blockGates B a t v1 rest lead).length := by
  unfold blockGates
  simp
  omega

theorem inv_cover (p q : ℕ → Prop) (own : List (ℕ × List ℕ)) :
    ∀ (B : ℕ) (lead : Bool) (a : ℕ), (∀ i, p i → i < B) → (∀ i, q i → i < B) →
      (lead = false → a < B) →
      (∀ o ∈ own, (q o.1 ∧ ∀ v ∈ o.2, p v) ∨ (p o.1 ∧ ∀ v ∈ o.2, q v)) →
      ∃ S T, Inv p q B (coverGatesB B lead a own) S T := by
  induction own with
  | nil =>
    intro B lead a _ _ _ _
    exact ⟨∅, ∅, by simpa [coverGatesB] using inv_nil p q B⟩
  | cons o os ih =>
    intro B lead a hp hq ha ho
    obtain ⟨t, l⟩ := o
    have hos : ∀ o ∈ os, (q o.1 ∧ ∀ v ∈ o.2, p v) ∨ (p o.1 ∧ ∀ v ∈ o.2, q v) :=
      fun o h => ho o (List.mem_cons_of_mem _ h)
    cases l with
    | nil =>
      simp only [coverGatesB]
      exact ih B lead a hp hq ha hos
    | cons v1 rest =>
      simp only [coverGatesB]
      have hl := block_len B a t v1 rest lead
      obtain ⟨S2, T2, h2⟩ := ih (B + (blockGates B a t v1 rest lead).length) false
        (B + (blockGates B a t v1 rest lead).length - 1)
        (fun i h => by have := hp i h; omega) (fun i h => by have := hq i h; omega)
        (fun _ => by omega) hos
      have h0 := ho (t, v1 :: rest) List.mem_cons_self
      simp only [List.mem_cons, forall_eq_or_imp] at h0
      rcases h0 with ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩
      · exact ⟨_, _, inv_app (inv_block hp hq ha h1 h3 h4) h2⟩
      · exact ⟨_, _, inv_app (inv_swap (inv_block hq hp ha h1 h3 h4)) h2⟩

theorem gates_eq (n : ℕ) (own : List (ℕ × List ℕ)) :
    (coverCircuitB n own).gates = coverGatesB n true 0 own := by
  unfold coverCircuitB
  split <;> simp_all

theorem gateAt_get (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    C.gates[j]? = some (PEqualNP.MetaComplexity.NestedCover.gateAt C j) := by
  unfold PEqualNP.MetaComplexity.NestedCover.gateAt
  simp [List.getD_eq_getElem?_getD, hj]

end Topology.Helpers

open Topology.Helpers in
theorem Topology : ∀ (x1 x2 : ℕ) (x3 : List (ℕ × List ℕ)),   have x4 : ℕ := x1 + x2;   (∀ x5 ∈ x3, x5.2 ≠ [] ∧ ((x5.1 < x1 ∧ ∀ x7 ∈ x5.2, x1 ≤ x7 ∧ x7 < x4) ∨ x1 ≤ x5.1 ∧ x5.1 < x4 ∧ ∀ x7 ∈ x5.2, x7 < x1)) →     have x6 : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.MetaComplexity.coverCircuitB x4 x3;     have x7 : ℕ → PEqualNP.CircuitLowerBounds.Gate := PEqualNP.MetaComplexity.NestedCover.gateAt x6;     ∃ (x8 : Finset ℕ) (x9 : Finset ℕ), PEqualNP.TopForm.IsAO2 x4 x6 ∧ (∀ x10 ∈ x8, x10 < x1 ∨ ∃ x12 < x6.gates.length, x10 = x4 + x12 ∧ (x7 x12).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ ∀ x13 ∈ (x7 x12).inputs, x13 ∈ x8) ∧ (∀ x10 ∈ x9, x1 ≤ x10 ∧ x10 < x4 ∨ ∃ x12 < x6.gates.length, x10 = x4 + x12 ∧ (x7 x12).op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ ∀ x13 ∈ (x7 x12).inputs, x13 ∈ x9) ∧ ∀ x10 < x6.gates.length, (x7 x10).op = PEqualNP.CircuitLowerBounds.GateOp.and → ∃ (x13 : ℕ) (x14 : ℕ), (x7 x10).inputs = [x13, x14] ∧ (x13 ∈ x8 ∧ x14 ∈ x9 ∨ x13 ∈ x9 ∧ x14 ∈ x8) := by
  intro x1 x2 x3 x4 hyp x6 x7
  obtain ⟨S, T, h1, h2, h3, h4⟩ := inv_cover (fun i => i < x1) (fun i => x1 ≤ i ∧ i < x4) x3 x4 true 0
    (fun i h => by show i < x1 + x2; omega) (fun i h => h.2) (fun h => by simp at h)
    (fun o ho => by
      rcases (hyp o ho).2 with h | h
      · exact Or.inr h
      · exact Or.inl ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  have hg : x6.gates = PEqualNP.MetaComplexity.coverGatesB x4 true 0 x3 := gates_eq x4 x3
  rw [← hg] at h1 h2 h3 h4
  have key : ∀ k g, x6.gates[k]? = some g → k < x6.gates.length ∧ x7 k = g := by
    intro k g h
    have hk : k < x6.gates.length := (List.getElem?_eq_some_iff.mp h).1
    refine ⟨hk, ?_⟩
    have := gateAt_get x6 k hk
    rw [h] at this
    exact (Option.some.inj this).symm
  refine ⟨Finset.range x1 ∪ S, Finset.Ico x1 x4 ∪ T, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg2
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hg2
    exact (h1 k g hk).1
  · intro j hj i hi
    exact (h1 j _ (gateAt_get x6 j hj)).2.2 i hi
  · intro g hg2
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hg2
    exact (h1 k g hk).2.1
  · intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Or.inl (Finset.mem_range.mp hw)
    · right
      obtain ⟨k, g, e1, e2, e3, e4⟩ := h2 w hw
      obtain ⟨hk, rfl⟩ := key k g e1
      refine ⟨k, hk, e2, e3, fun i hi => ?_⟩
      rcases e4 i hi with h | h
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
      · exact Finset.mem_union_right _ h
  · intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Or.inl (Finset.mem_Ico.mp hw)
    · right
      obtain ⟨k, g, e1, e2, e3, e4⟩ := h3 w hw
      obtain ⟨hk, rfl⟩ := key k g e1
      refine ⟨k, hk, e2, e3, fun i hi => ?_⟩
      rcases e4 i hi with h | h
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr h)
      · exact Finset.mem_union_right _ h
  · intro k hk ho
    obtain ⟨a, b, e, h⟩ := h4 k _ (gateAt_get x6 k hk) ho
    refine ⟨a, b, e, ?_⟩
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    exact h

namespace Construction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

noncomputable def groups {α β : Type} [DecidableEq β] (E : Finset α) (key : α → β)
    (center : β → ℕ) (leaf : α → ℕ) : List (ℕ × List ℕ) :=
  (E.image key).toList.map fun k =>
    (center k, ((E.filter fun e => key e = k).toList.map leaf))

theorem groups_length {α β : Type} [DecidableEq β] (E : Finset α) (key : α → β)
    (center : β → ℕ) (leaf : α → ℕ) :
    (groups E key center leaf).length = (E.image key).card := by simp [groups]

theorem groups_leaves {α β : Type} [DecidableEq β] (E : Finset α) (key : α → β)
    (center : β → ℕ) (leaf : α → ℕ) :
    ((groups E key center leaf).map fun t => t.2.length).sum = E.card := by
  simpa [groups, List.map_map, Function.comp_def, Finset.sum_map_toList] using
    (Finset.card_eq_sum_card_image key E).symm

theorem groups_tag {α β : Type} [DecidableEq β] (E : Finset α) (key : α → β)
    (center : β → ℕ) (leaf : α → ℕ) (p q : ℕ → Prop)
    (hc : ∀ k ∈ E.image key, p (center k)) (hl : ∀ e ∈ E, q (leaf e)) :
    ∀ t ∈ groups E key center leaf, t.2 ≠ [] ∧ p t.1 ∧ ∀ w ∈ t.2, q w := by
  intro t ht
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  have inKey : k ∈ E.image key := Finset.mem_toList.mp hk
  obtain ⟨e,he,ek⟩ := Finset.mem_image.mp inKey
  refine ⟨?_, hc k inKey, ?_⟩
  · intro empty
    have mem : leaf e ∈ (E.filter fun a => key a = k).toList.map leaf :=
      List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨he,ek⟩), rfl⟩
    simp only at empty
    rw [empty] at mem
    exact List.not_mem_nil mem
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact hl a (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1

theorem groups_edge {α β : Type} [DecidableEq β] (E : Finset α) (key : α → β)
    (center : β → ℕ) (leaf : α → ℕ) (u v : ℕ) :
    (∃ t ∈ groups E key center leaf, t.1 = u ∧ v ∈ t.2) ↔
      ∃ e ∈ E, center (key e) = u ∧ leaf e = v := by
  constructor
  · rintro ⟨t,ht,hu,hv⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    obtain ⟨e,he,hv⟩ := List.mem_map.mp hv
    obtain ⟨he,ek⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp he)
    exact ⟨e,he,ek ▸ hu,hv⟩
  · rintro ⟨e,he,rfl,rfl⟩
    let k := key e
    refine ⟨_, List.mem_map.mpr ⟨k, Finset.mem_toList.mpr (Finset.mem_image_of_mem key he), rfl⟩, rfl, ?_⟩
    exact List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨he,rfl⟩), rfl⟩

theorem makeOwners (n m : ℕ) (A B : Finset (Fin n × Fin m)) :
    ∃ own : List (ℕ × List ℕ),
      (∀ tx ∈ own, tx.2 ≠ [] ∧ ((tx.1 < n ∧ ∀ u ∈ tx.2, n ≤ u ∧ u < n+m) ∨
        n ≤ tx.1 ∧ tx.1 < n+m ∧ ∀ u ∈ tx.2, u < n)) ∧
      (∀ p : Fin n, ∀ l : Fin m, (p,l) ∈ A ∪ B ↔ ∃ tx ∈ own,
        (tx.1 = p.val ∧ n+l.val ∈ tx.2) ∨ (tx.1 = n+l.val ∧ p.val ∈ tx.2)) ∧
      (own.map fun tx => tx.2.length).sum = A.card + B.card ∧
      own.length = (A.image Prod.fst).card + (B.image Prod.snd).card := by
  classical
  let left := groups A Prod.fst Fin.val (fun e => n+e.2.val)
  let right := groups B Prod.snd (fun j => n+j.val) (fun e => e.1.val)
  have tagL := groups_tag A Prod.fst Fin.val (fun e => n+e.2.val)
      (fun w => w < n) (fun w => n ≤ w ∧ w < n+m)
      (fun k _ => k.isLt) (fun e _ => ⟨by omega, by have := e.2.isLt; omega⟩)
  have tagR := groups_tag B Prod.snd (fun j => n+j.val) (fun e => e.1.val)
      (fun w => n ≤ w ∧ w < n+m) (fun w => w < n)
      (fun k _ => ⟨by omega, by have := k.isLt; omega⟩) (fun e _ => e.1.isLt)
  have leftHit (p : Fin n) (l : Fin m) :
      (∃ t ∈ left, t.1 = p.val ∧ n+l.val ∈ t.2) ↔ (p,l) ∈ A := by
    rw [groups_edge]
    constructor
    · rintro ⟨⟨i,j⟩,h,e,f⟩
      have hi : i = p := Fin.ext e
      have hj : j = l := Fin.ext (Nat.add_left_cancel f)
      simpa [hi,hj] using h
    · intro h
      exact ⟨(p,l),h,rfl,rfl⟩
  have rightHit (p : Fin n) (l : Fin m) :
      (∃ t ∈ right, t.1 = n+l.val ∧ p.val ∈ t.2) ↔ (p,l) ∈ B := by
    rw [groups_edge]
    constructor
    · rintro ⟨⟨i,j⟩,h,e,f⟩
      have hi : i = p := Fin.ext f
      have hj : j = l := Fin.ext (Nat.add_left_cancel e)
      simpa [hi,hj] using h
    · intro h
      exact ⟨(p,l),h,rfl,rfl⟩
  refine ⟨left ++ right, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact ⟨(tagL _ h).1, Or.inl (tagL _ h).2⟩
    · obtain ⟨ne,⟨lo,hi⟩,s⟩ := tagR _ h
      exact ⟨ne, Or.inr ⟨lo,hi,s⟩⟩
  · intro p l
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨t,ht,hit⟩ := (leftHit p l).mpr h
        exact ⟨t,List.mem_append_left _ ht,Or.inl hit⟩
      · obtain ⟨t,ht,hit⟩ := (rightHit p l).mpr h
        exact ⟨t,List.mem_append_right _ ht,Or.inr hit⟩
    · rintro ⟨t,ht,hit⟩
      rcases List.mem_append.mp ht with hl | hr
      · rcases hit with hit | hit
        · exact Finset.mem_union_left _ ((leftHit p l).mp ⟨t,hl,hit⟩)
        · have small := (tagL t hl).2.1
          omega
      · rcases hit with hit | hit
        · have large := (tagR t hr).2.1.1
          have := p.isLt
          omega
        · exact Finset.mem_union_right _ ((rightHit p l).mp ⟨t,hr,hit⟩)
  · simp only [List.map_append, List.sum_append, left, right, groups_leaves]
  · simp only [List.length_append, left, right, groups_length]

def turn (P L : Finset ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if g.inputs.headD 0 ∈ L ∧ g.inputs.getD 1 0 ∈ P then g
            else ⟨.and, g.inputs.reverse⟩
  | _ => g

theorem turn_op (P L : Finset ℕ) (g : Gate) : (turn P L g).op = g.op := by
  obtain ⟨op,ins⟩ := g
  cases op <;> simp [turn] <;> split <;> rfl

theorem turn_inputs (P L : Finset ℕ) (g : Gate) :
    (turn P L g).inputs = g.inputs ∨ (turn P L g).inputs = g.inputs.reverse := by
  obtain ⟨op,ins⟩ := g
  cases op <;> simp [turn] <;> split <;> simp

theorem turn_or (P L : Finset ℕ) (g : Gate) (h : g.op = .or) : turn P L g = g := by
  simp [turn,h]

theorem turn_value (P L : Finset ℕ) (g : Gate) (f : ℕ → Bool) :
    (turn P L g).op.eval ((turn P L g).inputs.map f) = g.op.eval (g.inputs.map f) := by
  obtain ⟨op,ins⟩ := g
  cases op <;> simp [turn] <;> split <;> simp [GateOp.eval, List.map_reverse]

def normalize (P L : Finset ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.map (turn P L), C.output⟩

theorem normalize_at (P L : Finset ℕ) (C : Circuit) (j : ℕ) :
    gateAt (normalize P L C) j = turn P L (gateAt C j) := by
  exact List.getD_map C.gates ⟨.or, []⟩ (turn P L)

theorem normalize_eval (P L : Finset ℕ) (C : Circuit) (x : List Bool) :
    (normalize P L C).eval x = C.eval x := by
  simp only [Circuit.eval, Circuit.wires, normalize, List.foldl_map, turn_value]

theorem normalize_model (n : ℕ) (P L : Finset ℕ) (C : Circuit)
    (legal : PEqualNP.TopForm.IsAO2 n C) : PEqualNP.TopForm.IsAO2 n (normalize P L C) := by
  obtain ⟨op,back,arity⟩ := legal
  refine ⟨?_,?_,?_⟩
  · intro g hg
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
    rw [turn_op]
    exact op k hk
  · intro j hj i hi
    have bound : j < C.gates.length := by simpa [normalize] using hj
    apply back j bound i
    rw [normalize_at] at hi
    rcases turn_inputs P L (gateAt C j) with h | h
    · rwa [h] at hi
    · simpa [h] using hi
  · intro g hg
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
    rcases turn_inputs P L k with h | h <;> simp [h, arity k hk]

theorem turn_orient (P L : Finset ℕ) (g : Gate) (hg : g.op = .and) (u v : ℕ)
    (ins : g.inputs = [u,v]) (side : (u ∈ P ∧ v ∈ L) ∨ (u ∈ L ∧ v ∈ P)) :
    ∃ a ∈ L, ∃ b ∈ P, (turn P L g).inputs = [a,b] := by
  by_cases ready : u ∈ L ∧ v ∈ P
  · exact ⟨u,ready.1,v,ready.2,by simp [turn,hg,ins,ready]⟩
  · have uv := side.resolve_right ready
    exact ⟨v,uv.2,u,uv.1,by simp [turn,hg,ins,ready]⟩

theorem compileStars (n m : ℕ) (A B : Finset (Fin n × Fin m)) :
    ∃ D : Circuit, ∃ S : Bool → Finset ℕ,
      PEqualNP.TopForm.IsAO2 (n+m) D ∧
      (∀ z : Fin (n+m) → Bool, circuitFun (n+m) D z =
        decide (∃ i j, (i,j) ∈ A ∪ B ∧ z (Fin.castAdd m i) = true ∧ z (Fin.natAdd n j) = true)) ∧
      D.size ≤ A.card + B.card + (A.image Prod.fst).card + (B.image Prod.snd).card - 1 ∧
      (let g := gateAt D
       ∀ side, ∀ w ∈ S side,
         (if side then n ≤ w ∧ w < n+m else w < n) ∨
         ∃ j < D.gates.length, w = n+m+j ∧
           (g j).op = GateOp.or ∧ ∀ u ∈ (g j).inputs, u ∈ S side) ∧
      (let g := gateAt D
       ∀ j < D.gates.length, (g j).op = GateOp.and →
         ∃ a ∈ S true, ∃ b ∈ S false, (g j).inputs = [a,b]) := by
  classical
  obtain ⟨own,tag,edges,sum,len⟩ := makeOwners n m A B
  let C := coverCircuitB (n+m) own
  obtain ⟨size,eval⟩ := Evaluation n m (fun i j => (i,j) ∈ A ∪ B) own tag edges
  obtain ⟨P,L,model,lc,rc,gates⟩ := Topology n m own tag
  let D := normalize P L C
  have length : D.gates.length = C.gates.length := by simp [D,normalize]
  have fixed (j : ℕ) (op : (gateAt C j).op = GateOp.or) : gateAt D j = gateAt C j :=
    (normalize_at P L C j).trans (turn_or P L _ op)
  refine ⟨D, (fun s => if s then L else P), normalize_model _ _ _ _ model, ?_, ?_, ?_, ?_⟩
  · intro z
    exact (normalize_eval P L C (List.ofFn z)).trans (eval z)
  · change D.gates.length ≤ _
    rw [length]
    change C.size ≤ _
    rw [show C.size = _ from size,sum,len]
    omega
  · dsimp only
    intro s w hw
    cases s with
    | false =>
      rcases lc w hw with source | ⟨j,hj,eq,op,ins⟩
      · exact Or.inl source
      · exact Or.inr ⟨j,length ▸ hj,eq,by rw [fixed j op]; exact op,by rw [fixed j op]; exact ins⟩
    | true =>
      rcases rc w hw with source | ⟨j,hj,eq,op,ins⟩
      · exact Or.inl source
      · exact Or.inr ⟨j,length ▸ hj,eq,by rw [fixed j op]; exact op,by rw [fixed j op]; exact ins⟩
  · dsimp only
    intro j hj op
    have opC : (gateAt C j).op = .and := by
      simpa only [D,normalize_at,turn_op] using op
    obtain ⟨a,b,ins,side⟩ := gates j (length ▸ hj) opC
    rw [normalize_at]
    exact turn_orient P L _ opC a b ins side

end Construction

end PEqualNP.Outside.L_meta_17440.Sibling

namespace PEqualNP.Outside.L_meta_17440
open Finset PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity
abbrev Edges (n m : Nat) := Finset (Fin n × Fin m)
def Linear {n m} (E : Edges n m) := ∀ a b i j, a ≠ b → i ≠ j →
  ¬ ((a,i) ∈ E ∧ (a,j) ∈ E ∧ (b,i) ∈ E ∧ (b,j) ∈ E)
def Flags {n m} (E : Edges n m) (x : Fin (n+m) → Bool) :=
  decide (∃ e ∈ E, x (Fin.castAdd m e.1) = true ∧ x (Fin.natAdd n e.2) = true)
def Budget {n m} (E : Edges n m) (s : Nat) := ∃ A : Finset (Fin n), ∃ B : Finset (Fin m),
  (∀ e∈E, e.1∈A ∨ e.2∈B) ∧ E.card+A.card+B.card ≤ s+1
namespace GridCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
def Good (base : ℕ) (gs : List Gate) := ∀ j (hj : j<gs.length),
  (gs[j].op = .and ∨ gs[j].op = .or) ∧ gs[j].inputs.length = 2 ∧ ∀ i ∈ gs[j].inputs, i < base+j
theorem good_iff (n) (C : Circuit) : Good n C.gates ↔ IsAO2 n C := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).1
    · intro j hj k hk
      have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
      exact (h j hj).2.2 k (eq ▸ hk)
    · intro g hg; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg; exact (h j hj).2.1
  · rintro ⟨hm,hb,ha⟩ j hj
    have eq : gateAt C j = C.gates[j] := by simp [gateAt,List.getD,hj]
    exact ⟨hm _ (List.getElem_mem hj),ha _ (List.getElem_mem hj),fun k hk => hb j hj k (eq ▸ hk)⟩

theorem good_append {n} {a b : List Gate} (ha : Good n a) (hb : Good (n+a.length) b) : Good n (a++b) := by
  intro j hj
  by_cases h : j<a.length
  · simpa only [List.getElem_append_left h] using ha j h
  · have hy : j-a.length < b.length := by simp at hj; omega
    have h1 := hb (j-a.length) hy
    rw [show n+a.length+(j-a.length)=n+j by omega] at h1
    simpa only [List.getElem_append_right (by omega : a.length≤j)] using h1

def name {n m} (f : Fin n → Fin m) (base i : ℕ) :=
  if hi : i<n then (f ⟨i,hi⟩).val else base+(i-n)
def renameG {n m} (f : Fin n → Fin m) (base : ℕ) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (name f base)⟩
theorem name_lt {n m} (f : Fin n → Fin m) {base j i : ℕ} (hb : m≤base) (hi : i<n+j) :
    name f base i < base+j := by
  unfold name
  split
  next h => have := (f ⟨i,h⟩).isLt; omega
  next => omega

theorem good_rename {n m base gs} (f : Fin n → Fin m) (hb : m≤base) (h : Good n gs) :
    Good base (gs.map (renameG f base)) := by
  intro j hj
  have hj' : j<gs.length := by simpa using hj
  simp only [List.getElem_map,renameG,List.length_map]
  obtain ⟨ho,hl,hi⟩ := h j hj'
  refine ⟨ho,hl,?_⟩
  intro k hk
  obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hk
  exact name_lt f hb (hi i hi')

def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def run (gs : List Gate) (w : List Bool) := gs.foldl step w
theorem len (gs : List Gate) (w : List Bool) : (run gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = _
    rw [ih]; simp [step]; omega
theorem old (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k<w.length) : (run gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (step w g)).getD k false = _
    rw [ih (step w g) (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hk

theorem lookup {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m ≤ W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (z : List Bool) (i : Nat) :
    (W++z).getD (name f W.length i) false = (List.ofFn x++z).getD i false := by
  unfold name
  split
  next hi =>
    rw [List.getD_append _ _ _ _ (by have := (f ⟨i,hi⟩).isLt; omega),List.getD_append _ _ _ _ (by simpa)]
    simpa [List.getD,hi] using ag ⟨i,hi⟩
  next hi =>
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : W.length ≤ W.length+(i-n)),
      List.getElem?_append_right (by simp;omega : (List.ofFn x).length ≤ i),List.length_ofFn,Nat.add_sub_cancel_left]

theorem sim {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m≤W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (gs : List Gate) (z : List Bool) :
    ∃ endBits, run gs (List.ofFn x ++ z) = List.ofFn x ++ endBits ∧
      run (gs.map (renameG f W.length)) (W++z) = W++endBits := by
  induction gs generalizing z with
  | nil => exact ⟨z,rfl,rfl⟩
  | cons g gs ih =>
    let bit := g.op.eval (g.inputs.map fun i => (List.ofFn x ++ z).getD i false)
    obtain ⟨t,h1,h2⟩ := ih (z++[bit])
    refine ⟨t,?_,?_⟩
    · simpa [run,step,bit,List.append_assoc] using h1
    · have hstep : step (W++z) (renameG f W.length g) = W++(z++[bit]) := by
        simp only [step,renameG,List.map_map,Function.comp_def,lookup f W hw x ag,List.append_assoc,bit]
      change run _ (step (W++z) (renameG f W.length g)) = _
      rw [hstep];exact h2

theorem copy_val {n m} (f : Fin n → Fin m) (W : List Bool) (hw : m≤W.length)
    (x : Fin n → Bool) (ag : ∀ p, W.getD (f p).val false = x p) (C : Circuit) :
    (run (C.gates.map (renameG f W.length)) W).getD (name f W.length C.output) false = circuitFun n C x := by
  obtain ⟨z,h1,h2⟩ := sim f W hw x ag C.gates []
  simp only [List.append_nil] at h1 h2
  change _ = (run C.gates (List.ofFn x)).getD C.output false
  rw [h1,h2,lookup _ _ hw x ag]

def Gadget {n} (f : (Fin n → Bool) → Bool) (k : ℕ) := ∃ C : Circuit, IsAO2 n C ∧
  C.output < n + C.gates.length ∧ C.size = k ∧ circuitFun n C = f

theorem output_valid {n} (C : Circuit) (yes : ∃ x, circuitFun n C x = true) :
    C.output<n+C.gates.length := by
  by_contra! h
  obtain ⟨x,hx⟩ := yes
  change (run C.gates (List.ofFn x)).getD C.output false = true at hx
  rw [List.getD_eq_default _ _ (by simpa [len] using h)] at hx;contradiction

theorem relabel {n m} (C : Circuit) (ok : IsAO2 n C) (valid : C.output<n+C.gates.length)
    (f : Fin n → Fin m) :
    Gadget (fun x => circuitFun n C (x ∘ f)) C.size := by
  let D : Circuit := ⟨C.gates.map (renameG f m),name f m C.output⟩
  refine ⟨D,(good_iff m D).mp (good_rename f le_rfl ((good_iff n C).mpr ok)),?_,?_,?_⟩
  · simpa only [D,List.length_map] using name_lt f le_rfl valid
  · simp [Circuit.size,D]
  · funext x
    have h := copy_val f (List.ofFn x) (by simp) (x ∘ f) (fun i => by simp [List.getD]) C
    change (run (C.gates.map (renameG f m)) (List.ofFn x)).getD (name f m C.output) false = _
    simpa only [List.length_ofFn] using h

def op (b : Bool) : GateOp := if b then .and else .or
def bop (b p q : Bool) : Bool := if b then p && q else p || q

theorem last_ok (base i j) (b : Bool) (hi : i<base) (hj : j<base) :
    Good base [⟨op b,[i,j]⟩] := by
  intro k hk
  have eq : k=0 := by simp at hk;omega
  subst k; cases b <;> simp [op,hi,hj]

theorem last_eval (g : Gate) (W : List Bool) : (run [g] W).getD W.length false =
    g.op.eval (g.inputs.map fun i => W.getD i false) := by simp [run,step,List.getD]

theorem append_run (a b : List Gate) (w : List Bool) : run (a++b) w = run b (run a w) := List.foldl_append

theorem join {n k l} {f g : (Fin n → Bool) → Bool} (b : Bool)
    (hA : Gadget f k) (hB : Gadget g l) : Gadget (fun x => bop b (f x) (g x)) (k+l+1) := by
  obtain ⟨A,ao,ab,asz,ae⟩ := hA
  obtain ⟨B,bo,bb,bsz,be⟩ := hB
  let base := n+A.gates.length
  let bs := B.gates.map (renameG (id : Fin n → Fin n) base)
  let bi := name (id : Fin n → Fin n) base B.output
  let ov := base+bs.length
  let newGate : Gate := ⟨op b,[A.output,bi]⟩
  let D : Circuit := ⟨A.gates ++ bs ++ [newGate],ov⟩
  have bl : bs.length = B.gates.length := by simp [bs]
  have bn : n≤base := by simp [base]
  have blo : bi<ov := by unfold ov; rw [bl]; exact name_lt id bn bb
  have alo : A.output<ov := Nat.lt_of_lt_of_le ab (Nat.le_add_right _ _)
  have og : Good base bs := good_rename id bn ((good_iff n B).mpr bo)
  have wa : n+(A.gates++bs).length=ov := by simp [ov,base,Nat.add_assoc]
  refine ⟨D,(good_iff n D).mp (good_append (good_append ((good_iff _ _).mpr ao) og)
    (wa ▸ last_ok ov A.output bi b alo blo)),?_,?_,?_⟩
  · simp [D,ov,base,List.length_append]; omega
  · change A.gates.length=k at asz
    change B.gates.length=l at bsz
    simp [Circuit.size,D,bl,asz,bsz,Nat.add_assoc]
  · funext x
    let W := run A.gates (List.ofFn x)
    let Y := run bs W
    have wl : W.length=base := by simp [W,len,base]
    have yl : Y.length=ov := by simp [Y,len,wl,ov]
    have ah : Y.getD A.output false = f x := by
      rw [show Y.getD A.output false = W.getD A.output false from old bs W A.output (wl ▸ ab)]
      exact congrFun ae x
    have inh (p : Fin n) : W.getD ((id : Fin n → Fin n) p).val false = x p := by
      change (run A.gates (List.ofFn x)).getD p.val false = x p
      rw [old A.gates _ _ (by simp)]
      simp [List.getD]
    have bv := copy_val (id : Fin n → Fin n) W (wl ▸ bn) x inh B
    have bh : Y.getD bi false = g x := by
      change (run (B.gates.map (renameG id base)) W).getD (name id base B.output) false = _
      rw [←wl]
      exact bv.trans (congrFun be x)
    change (run (A.gates++bs++[newGate]) (List.ofFn x)).getD ov false = _
    rw [append_run,append_run]
    change (run [newGate] Y).getD ov false = _
    rw [←yl,last_eval]
    simp only [newGate,List.map_cons,List.map_nil,ah,bh]
    cases b <;> simp [op,bop,GateOp.eval]

theorem atom {n} (u : Fin n) : Gadget (fun x => x u) 0 := by
  let C : Circuit := ⟨[],u.val⟩
  refine ⟨C,(good_iff _ _).mp (by intro j hj; simp [C] at hj),by simpa [C] using u.isLt,rfl,?_⟩
  funext x
  simp [circuitFun,Circuit.eval,Circuit.wires,C,List.getD]

theorem gather {n} {α : Type} (val : α → (Fin n → Bool) → Bool) (cost : α → ℕ) (l : List α)
    (exist : l≠[]) (ok : ∀ a∈l, Gadget (val a) (cost a)) :
    Gadget (fun x => l.any (fun a => val a x)) ((l.map cost).sum+(l.length-1)) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have head := ok a List.mem_cons_self
    by_cases hz : l=[]
    · subst l; simpa using head
    have tail := ih hz (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    have both := join false head tail
    have hl : 0<l.length := List.length_pos_iff.mpr hz
    have cnt : cost a+((l.map cost).sum+(l.length-1))+1 =
        ((a::l).map cost).sum+((a::l).length-1) := by simp;omega
    rw [←cnt]
    simpa [bop] using both

def star {n} (st : Fin n × List (Fin n)) (x : Fin n → Bool) := x st.1 && st.2.any x
theorem star_ok {n} (st : Fin n × List (Fin n)) (nonempty : st.2≠[]) : Gadget (star st) st.2.length := by
  have hl : 0<st.2.length := List.length_pos_iff.mpr nonempty
  have g := gather (fun (i : Fin n) (x : Fin n → Bool) => x i) (fun _ => 0)
    st.2 nonempty (fun i _ => atom i)
  have gz : (st.2.map fun _ => (0 : ℕ)).sum=0 := by simp
  rw [gz,Nat.zero_add] at g
  have h := join true (atom st.1) g
  have cnt : 0 + (st.2.length - 1) + 1 = st.2.length := by omega
  rw [cnt] at h
  exact h

theorem sum_constant {α} (l : List α) (k : Nat) : (l.map fun _ => k).sum = l.length*k := by
  induction l with
  | nil => simp
  | cons h t ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih];omega

theorem assemble {n m : ℕ} (C : Circuit) (ok : IsAO2 n C) (valid : C.output < n+C.gates.length)
    (copies : List (Fin n → Fin m)) (hc : copies ≠ []) (stars : List (Fin m × List (Fin m)))
    (hs : ∀ st ∈ stars, st.2 ≠ []) :
    ∃ D : Circuit, IsAO2 m D ∧ D.output < m+D.gates.length ∧
      D.size ≤ copies.length*C.size+(copies.length-1)+(stars.map (fun st => st.2.length)).sum+stars.length ∧
      ∀ x, circuitFun m D x = true ↔
        (∃ f ∈ copies, circuitFun n C (x ∘ f) = true) ∨
        ∃ st ∈ stars, x st.1=true ∧ ∃ leaf ∈ st.2, x leaf=true := by
  let A : List (((Fin m → Bool) → Bool) × ℕ) :=
    copies.map (fun f => (fun x => circuitFun n C (x ∘ f),C.size))
  let B : List (((Fin m → Bool) → Bool) × ℕ) := stars.map (fun st => (star st,st.2.length))
  have nne : A++B ≠ [] := by simpa [A,B] using (show ¬(copies=[] ∧ stars=[]) from fun h => hc h.1)
  have hg (q) (hq : q ∈ A++B) : Gadget q.1 q.2 := by
    rcases List.mem_append.mp hq with hh|hh
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp hh
      exact relabel C ok valid f
    · obtain ⟨st,hst,rfl⟩ := List.mem_map.mp hh
      exact star_ok st (hs st hst)
  obtain ⟨D,hd,hb,sz,eval⟩ := gather (fun q => q.1) (fun q => q.2) (A++B) nne hg
  refine ⟨D,hd,hb,?_,?_⟩
  · rw [sz]
    have hl := List.length_pos_iff.mpr hc
    simp only [A,B,List.map_append,List.map_map,Function.comp_def,List.sum_append,
      List.length_append,List.length_map,sum_constant]
    omega
  · intro x
    rw [eval]
    simp [A,B,star,List.any_eq_true]

end GridCircuit
namespace PaidFabric
open GridCircuit

def fn {n m} (E : Edges n m) (x : Fin (n+m) → Bool) :=
  decide (∃ a : Fin n, ∃ b : Fin m, (a,b)∈E ∧ x (Fin.castAdd m a)=true ∧ x (Fin.natAdd n b)=true)

theorem pos {n m} {E : Edges n m} (ne : E.Nonempty) : fn E (fun _ => true)=true := by
  obtain ⟨⟨a,b⟩,ab⟩ := ne
  exact decide_eq_true ⟨a,b,ab,rfl,rfl⟩

theorem sum_fn {n m} (E F : Edges n m) (x : Fin (n+m) → Bool) :
    fn (E∪F) x = (fn E x || fn F x) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true]
  simp only [fn,decide_eq_true_eq,mem_union]
  constructor
  · rintro ⟨a,b,ab|ab,ha,hb⟩
    · exact Or.inl ⟨a,b,ab,ha,hb⟩
    · exact Or.inr ⟨a,b,ab,ha,hb⟩
  · rintro (⟨a,b,ab,ha,hb⟩|⟨a,b,ab,ha,hb⟩)
    · exact ⟨a,b,Or.inl ab,ha,hb⟩
    · exact ⟨a,b,Or.inr ab,ha,hb⟩

theorem joined {n m} (E A B : Edges n m) (C : Circuit) (ne : E.Nonempty) (nf : (A∪B).Nonempty)
    (ao : IsAO2 (n+m) C) (spec : circuitFun (n+m) C=fn E) :
    ∃ D : Circuit, IsAO2 (n+m) D ∧ circuitFun (n+m) D=fn (E∪(A∪B)) ∧
    D.size ≤ C.size+A.card+B.card+(A.image Prod.fst).card+(B.image Prod.snd).card := by
  obtain ⟨T,_,ht,funT,sz,_⟩ := Sibling.Construction.compileStars n m A B
  have sem : circuitFun (n+m) T=fn (A∪B) := funext funT
  have validC := output_valid C ⟨fun _ => true,spec ▸ pos ne⟩
  have validT := output_valid T ⟨fun _ => true,sem ▸ pos nf⟩
  have hC : Gadget (fn E) C.size := ⟨C,ao,validC,rfl,spec⟩
  have hT : Gadget (fn (A∪B)) T.size := ⟨T,ht,validT,rfl,sem⟩
  obtain ⟨D,hd,_,count,fg⟩ := join false hC hT
  have posAB : 0<A.card+B.card := by
    obtain ⟨e,he⟩ := nf
    rcases mem_union.mp he with ha|hb
    · have := card_pos.mpr (show A.Nonempty from ⟨e,ha⟩); omega
    · have := card_pos.mpr (show B.Nonempty from ⟨e,hb⟩); omega
  refine ⟨D,hd,?_,by omega⟩
  rw [fg]
  funext x
  exact (sum_fn E (A∪B) x).symm

theorem pull {n m k} (E F : Edges n m) (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin m)
    (matchF : ∀ i, (r i,c i)∈F) (outside : ∀ e∈E, ∀ i, e.1≠r i ∧ e.2≠c i)
    (X : Finset (Fin n)) (Y : Finset (Fin m)) (cov : ∀ e∈E∪F,e.1∈X ∨ e.2∈Y) :
    ∃ U : Finset (Fin n), ∃ V : Finset (Fin m),
      (∀ e∈E,e.1∈U ∨ e.2∈V) ∧ U.card+V.card+k=X.card+Y.card := by
  classical
  let I := univ.filter (fun i : Fin k => r i∈X)
  let J := univ \ I
  let P := I.image r
  let Q := J.image c
  have px : P⊆X := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hi).2
  have qy : Q⊆Y := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have h := cov (r i,c i) (mem_union_right E (matchF i))
    exact h.resolve_left (fun x => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,x⟩))
  have psize : P.card=I.card := card_image_of_injective _ r.injective
  have qsize : Q.card=J.card := card_image_of_injective _ c.injective
  have js : J.card=k-I.card := by simp [J,card_sdiff_of_subset (subset_univ I)]
  have isz : I.card≤k := by simpa using card_le_card (subset_univ I)
  have ps := card_le_card px
  have qs := card_le_card qy
  refine ⟨X\P,Y\Q,?_,?_⟩
  · intro e he
    rcases cov e (mem_union_left _ he) with h|h
    · left; apply mem_sdiff.mpr; refine ⟨h,?_⟩
      rintro hx; obtain ⟨i,_,eq⟩ := mem_image.mp hx; exact (outside e he i).1 eq.symm
    · right; apply mem_sdiff.mpr; refine ⟨h,?_⟩
      rintro hy; obtain ⟨i,_,eq⟩ := mem_image.mp hy; exact (outside e he i).2 eq.symm
  · rw [card_sdiff_of_subset px,card_sdiff_of_subset qy]; omega

theorem extension {n m k} (E A B : Edges n m) (C : Circuit) (ne : E.Nonempty)
    (nf : (A∪B).Nonempty) (ao : IsAO2 (n+m) C) (spec : circuitFun (n+m) C=fn E)
    (apart : Disjoint E (A∪B)) (split : Disjoint A B)
    (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin m) (matchF : ∀ i,(r i,c i)∈A∪B)
    (outside : ∀ e∈E, ∀ i, e.1≠r i ∧ e.2≠c i)
    (centers : (A.image Prod.fst).card+(B.image Prod.snd).card≤k) :
    ∃ D : Circuit, IsAO2 (n+m) D ∧ circuitFun (n+m) D=fn (E∪(A∪B)) ∧
      (Budget (E∪(A∪B)) D.size → Budget E C.size) := by
  obtain ⟨D,hd,fg,cost⟩ := joined E A B C ne nf ao spec
  refine ⟨D,hd,fg,?_⟩
  rintro ⟨X,Y,cov,budget⟩
  obtain ⟨U,V,cover,eq⟩ := pull E (A∪B) r c matchF outside X Y cov
  rw [card_union_of_disjoint apart,card_union_of_disjoint split] at budget
  exact ⟨U,V,cover,by omega⟩
end PaidFabric
namespace Padding
open PaidFabric GridCircuit
variable {n m N M : Nat}

def forRows (r : Fin n ↪ Fin N) (c : Fin m ↪ Fin M) (e : Fin n × Fin m) := (r e.1,c e.2)
def embed (r : Fin n ↪ Fin N) (c : Fin m ↪ Fin M) (E : Edges n m) := E.image (forRows r c)

theorem inject (r : Fin n ↪ Fin N) (c : Fin m ↪ Fin M) : Function.Injective (forRows r c) := by
  rintro ⟨a,b⟩ ⟨v,w⟩ h
  exact Prod.ext (r.injective (congrArg Prod.fst h)) (c.injective (congrArg Prod.snd h))

def wire (r : Fin n ↪ Fin N) (c : Fin m ↪ Fin M) : Fin (n+m) → Fin (N+M) :=
  Fin.addCases (fun a => Fin.castAdd M (r a)) (fun b => Fin.natAdd N (c b))

theorem flags (r : Fin n ↪ Fin N) (c : Fin m ↪ Fin M) (E : Edges n m) (x : Fin (N+M) → Bool) :
    fn (embed r c E) x=fn E (x ∘ wire r c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [fn,decide_eq_true_eq,embed,mem_image,forRows,Function.comp_apply,wire,
    Fin.addCases_left,Fin.addCases_right]
  constructor
  · rintro ⟨a,b,⟨⟨u,v⟩,he,eq⟩,ha,hb⟩
    have aa : r u=a := congrArg Prod.fst eq
    have bb : c v=b := congrArg Prod.snd eq
    exact ⟨u,v,he,aa ▸ ha,bb ▸ hb⟩
  · rintro ⟨a,b,he,ha,hb⟩
    exact ⟨r a,c b,⟨(a,b),he,rfl⟩,ha,hb⟩

theorem pull (r : Fin n ↪ Fin N) (c : Fin m ↪ Fin M) (E : Edges n m) {s : Nat}
    (h : Budget (embed r c E) s) : Budget E s := by
  classical
  obtain ⟨X,Y,cover,sz⟩ := h
  let U := univ.filter (fun a => r a∈X)
  let V := univ.filter (fun b => c b∈Y)
  have ux : U.image r⊆X := by simpa [U,Finset.image_subset_iff]
  have vy : V.image c⊆Y := by simpa [V,Finset.image_subset_iff]
  have hu : U.card≤X.card := (card_image_of_injective U r.injective) ▸ card_le_card ux
  have hv : V.card≤Y.card := (card_image_of_injective V c.injective) ▸ card_le_card vy
  have same : (embed r c E).card=E.card := card_image_of_injective _ (inject r c)
  refine ⟨U,V,?_,by omega⟩
  intro e he
  have := cover (forRows r c e) (mem_image.mpr ⟨e,he,rfl⟩)
  simpa [U,V,forRows] using this

def bad {n m} (E : Edges n m) := ∃ C : Circuit, IsAO2 (n+m) C ∧ circuitFun (n+m) C=fn E ∧ ¬Budget E C.size

theorem forward (r : Fin n ↪ Fin N) (c : Fin m ↪ Fin M) (E : Edges n m) (h : bad E) : bad (embed r c E) := by
  obtain ⟨C,ok,spec,cost⟩ := h
  have ne : E.Nonempty := by
    by_contra h
    have empty : E=∅ := not_nonempty_iff_eq_empty.mp h
    apply cost
    simp only [empty]; exact ⟨∅,∅,by simp,by simp⟩
  have valid := output_valid C ⟨fun _ => true,spec ▸ pos ne⟩
  obtain ⟨D,good,_,sz,sm⟩ := relabel C ok valid (wire r c)
  refine ⟨D,good,?_,?_⟩
  · funext x
    rw [sm,flags,spec]
  · intro price
    rw [sz] at price
    exact cost (pull r c E price)

end Padding
end PEqualNP.Outside.L_meta_17440
namespace PEqualNP.Outside.L_meta_17440.Fabric

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [Fintype K] [DecidableEq K]

def Flags (s : I ↪ K) (l p : I × K) : Prop := p.2 = s l.1 * s p.1 + l.2

def Square {P L : Type} (e : P → L → Prop) : Prop :=
  ∀ a b x y, e a x → e a y → e b x → e b y → a=b ∨ x=y

theorem square (s : I ↪ K) : Square (Flags s) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ ⟨x,h⟩ ⟨y,k⟩ ax ay bx by'
  change h = s a * s x + u at ax
  change h = s b * s x + v at bx
  change k = s a * s y + u at ay
  change k = s b * s y + v at by'
  have prod0 : (s a-s b)*(s x-s y)=0 := by linear_combination bx-ax+ay-by'
  rcases mul_eq_zero.mp prod0 with eq|eq
  · have ab := s.injective (sub_eq_zero.mp eq)
    subst b
    have uv : u=v := add_left_cancel (ax.symm.trans bx)
    subst v
    exact Or.inl rfl
  · have xy := s.injective (sub_eq_zero.mp eq)
    subst y
    have hk : h=k := ax.trans ay.symm
    exact Or.inr (congrArg (Prod.mk x) hk)

def points (s : I ↪ K) (l : I × K) : Finset (I × K) :=
  Finset.univ.image (fun i : I => (i,s l.1 * s i+l.2))
def lines (s : I ↪ K) (p : I × K) : Finset (I × K) :=
  Finset.univ.image (fun i : I => (i,p.2-s i * s p.1))

theorem point_mem (s : I ↪ K) (l p : I × K) : p∈points s l ↔ Flags s l p := by
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  · intro h
    exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,Prod.ext rfl h.symm⟩

theorem line_mem (s : I ↪ K) (l p : I × K) : l∈lines s p ↔ Flags s l p := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    unfold Flags
    dsimp
    ring
  · intro h
    refine Finset.mem_image.mpr ⟨l.1,Finset.mem_univ _,Prod.ext rfl ?_⟩
    change p.2-s l.1*s p.1=l.2
    rw [show p.2=s l.1*s p.1+l.2 from h]
    ring

theorem point_count (s : I ↪ K) (l : I × K) : (points s l).card=Fintype.card I := by
  unfold points
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

theorem line_count (s : I ↪ K) (p : I × K) : (lines s p).card=Fintype.card I := by
  unfold lines
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

def matching (s : I ↪ K) : (I × K) ≃ (I × K) where
  toFun l := (l.1,s l.1 * s l.1 + l.2)
  invFun p := (p.1,p.2 - s p.1 * s p.1)
  left_inv := by rintro ⟨i,b⟩; dsimp; congr 1 <;> ring
  right_inv := by rintro ⟨i,b⟩; dsimp; congr 1 <;> ring

theorem matching_flags (s : I ↪ K) (l : I × K) : Flags s l (matching s l) := rfl

variable {P L V W : Type}

def extend (E : P → L → Prop) (F : V → W → Prop) (v : V) (c : L) : P ⊕ V → L ⊕ W → Prop
  | .inl a,.inl b => E a b
  | .inl _,.inr _ => False
  | .inr a,.inl b => a=v ∧ b=c
  | .inr a,.inr b => F a b

theorem extend_square {E : P → L → Prop} {F : V → W → Prop} (hE : Square E) (hF : Square F)
    (v : V) (c : L) : Square (extend E F v c) := by
  intro a b x y ax ay bx by'
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [extend,Square] <;> grind

end PEqualNP.Outside.L_meta_17440.Fabric
namespace PEqualNP.Outside.L_meta_17440.Layer
open Finset
variable {P L U V J : Type}

def Square {P L : Type} (E : P → L → Prop) := ∀ a b x y, E a x → E a y → E b x → E b y → a=b ∨ x=y

def relation (E : P → L → Prop) (H : U → V → Prop) (toOld : J → L) (port : U) :
    P ⊕ (J × U) → L ⊕ (J × V) → Prop
  | .inl a,.inl b => E a b
  | .inl _,.inr _ => False
  | .inr (j,u),.inl b => u=port ∧ b=toOld j
  | .inr (j,u),.inr (k,v) => j=k ∧ H u v

theorem square {E : P → L → Prop} {H : U → V → Prop} (toOld : J → L) (port : U)
    (olde : Square E) (newh : Square H) : Square (relation E H toOld port) := by
  rintro (a|⟨i,a⟩) (b|⟨j,b⟩) (x|⟨k,x⟩) (y|⟨t,y⟩) ax ay bx by' <;>
    simp only [relation,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at * <;>
    first | contradiction | grind [Square]

variable [Fintype P] [Fintype L] [Fintype U] [Fintype V] [Fintype J]
variable [DecidableEq P] [DecidableEq L] [DecidableEq U] [DecidableEq V] [DecidableEq J]

noncomputable def row {A B : Type} [Fintype B] (f : A → B → Prop) (a : A) : Finset B := by
  classical exact univ.filter (f a)
noncomputable def col {A B : Type} [Fintype A] (f : A → B → Prop) (b : B) : Finset A := by
  classical exact univ.filter (fun a => f a b)
@[simp] theorem rowmem {A B : Type} [Fintype B] (f : A → B → Prop) (a : A) (b : B) : b∈row f a ↔ f a b := by classical simp [row]
@[simp] theorem colmem {A B : Type} [Fintype A] (f : A → B → Prop) (a : A) (b : B) : a∈col f b ↔ f a b := by classical simp [col]

theorem old_row (E : P → L → Prop) (H : U → V → Prop) (t : J → L) (p : U) (a : P) :
    (row (relation E H t p) (.inl a)).card=(row E a).card := by
  classical
  have eq : row (relation E H t p) (.inl a) = (row E a).image Sum.inl := by
    ext z; cases z <;> simp [Finset.mem_image,relation]
  rw [eq,card_image_of_injective _ Sum.inl_injective]

theorem fresh_col (E : P → L → Prop) (H : U → V → Prop) (t : J → L) (p : U) (j : J) (v : V) :
    (col (relation E H t p) (.inr (j,v))).card=(col H v).card := by
  classical
  let emb := fun a : U => Sum.inr (α:=P) (j,a)
  have inj : Function.Injective emb := by intro a b h; exact congrArg Prod.snd (Sum.inr.inj h)
  have eq : col (relation E H t p) (.inr (j,v)) = (col H v).image emb := by
    ext z; rcases z with a|⟨k,u⟩ <;> simp [Finset.mem_image,relation,emb,eq_comm,and_comm]
  rw [eq,card_image_of_injective _ inj]

theorem fresh_row (E : P → L → Prop) (H : U → V → Prop) (t : J → L) (p : U) (j : J) (a : U) :
    (row (relation E H t p) (.inr (j,a))).card=(row H a).card+(if a=p then 1 else 0) := by
  classical
  let emb := fun v : V => Sum.inr (α:=L) (j,v)
  have inj : Function.Injective emb := by intro x y h; exact congrArg Prod.snd (Sum.inr.inj h)
  let src := (row H a).image emb
  have nmem : Sum.inl (t j) ∉ src := by simp [src,emb]
  have size : src.card=(row H a).card := card_image_of_injective _ inj
  by_cases h : a=p
  · have eq : row (relation E H t p) (.inr (j,a))=insert (.inl (t j)) src := by
      ext z; rcases z with l|⟨k,v⟩ <;> simp [relation,src,emb,h,Finset.mem_image,eq_comm,and_comm]
    rw [eq,card_insert_of_notMem nmem,size,if_pos h]
  · have eq : row (relation E H t p) (.inr (j,a))=src := by
      ext z; rcases z with l|⟨k,v⟩ <;> simp [relation,src,emb,h,Finset.mem_image,eq_comm,and_comm]
    rw [eq,size,if_neg h,Nat.add_zero]

theorem old_col (E : P → L → Prop) (H : U → V → Prop) (t : J → L) (p : U) (b : L) :
    (col (relation E H t p) (.inl b)).card=(col E b).card+(univ.filter (fun j => t j=b)).card := by
  classical
  let emb := fun j : J => Sum.inr (α:=P) (j,p)
  have inj : Function.Injective emb := by intro x y h; exact congrArg Prod.fst (Sum.inr.inj h)
  let A := (col E b).image (Sum.inl (β:=J × U))
  let B := (univ.filter (fun j => t j=b)).image emb
  have dis : Disjoint A B := by apply Finset.disjoint_left.mpr; simp [A,B,emb]
  have eq : col (relation E H t p) (.inl b)=A∪B := by
    ext z; rcases z with a|⟨k,u⟩ <;> simp [relation,A,B,emb,Finset.mem_image,eq_comm,and_comm]
  rw [eq,card_union_of_disjoint dis,show A.card=(col E b).card from card_image_of_injective _ Sum.inl_injective,
    show B.card=_ from card_image_of_injective _ inj]

end PEqualNP.Outside.L_meta_17440.Layer
namespace PEqualNP.Outside.L_meta_17440.Layer
open Finset
variable {P L U V : Type} [Fintype P] [Fintype L] [Fintype U] [Fintype V]
variable [DecidableEq P] [DecidableEq L] [DecidableEq U] [DecidableEq V]

abbrev Need (E : P → L → Prop) (d : Nat) := (b : L) × Fin (d-(col E b).card)

theorem need_count (E : P → L → Prop) (d : Nat) (b : L) :
    (univ.filter (fun j : Need E d => j.1=b)).card=d-(col E b).card := by
  classical
  let f := fun i : Fin (d-(col E b).card) => (⟨b,i⟩ : Need E d)
  have inj : Function.Injective f := by intro i j h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have eq : (univ.filter (fun j : Need E d => j.1=b))=univ.image f := by
    ext j; obtain ⟨c,i⟩ := j
    simp only [mem_filter,mem_univ,true_and,mem_image,mem_univ,true_and] -- image witnesses reduce on the indicated fiber
    constructor
    · rintro rfl; exact ⟨i,rfl⟩
    · rintro ⟨w,h⟩; exact (congrArg Sigma.fst h).symm
  rw [eq,card_image_of_injective _ inj]; simp

noncomputable def raise (E : P → L → Prop) (H : U → V → Prop) (d : Nat) (port : U) :=
  relation E H (fun j : Need E d => j.1) port

def regularRows (E : P → L → Prop) (d : Nat) := ∀ a, (row E a).card=d ∨ (row E a).card=d+1
def regularCols (E : P → L → Prop) (d : Nat) := ∀ b, (col E b).card=d ∨ (col E b).card=d+1

theorem raise_cols (E : P → L → Prop) (H : U → V → Prop) (d : Nat) (port : U)
    (low : ∀ b,(col E b).card≤d+1) (reg : ∀ v,(col H v).card=d) : regularCols (raise E H d port) d := by
  rintro (b|⟨j,v⟩)
  · change (col (relation E H _ port) (.inl b)).card=_ ∨ _
    rw [old_col,need_count]; have := low b; omega
  · left; exact (fresh_col E H _ port j v).trans (reg v)

theorem raise_rows (E : P → L → Prop) (H : U → V → Prop) (d : Nat) (port : U)
    (old : regularRows E d) (reg : ∀ u,(row H u).card=d) : regularRows (raise E H d port) d := by
  rintro (a|⟨j,u⟩)
  · simpa only [raise,old_row] using old a
  · simp only [raise,fresh_row,reg]; split <;> omega

theorem ceil_rows (E : P → L → Prop) (H : U → V → Prop) (d : Nat) (port : U)
    (old : ∀ a,(row E a).card≤d+1) (reg : ∀ u,(row H u).card=d) : ∀ a,(row (raise E H d port) a).card≤d+1 := by
  rintro (a|⟨j,u⟩)
  · simpa only [raise,old_row] using old a
  · simp only [raise,fresh_row,reg]; split <;> omega

theorem flip_row (E : P → L → Prop) (b : L) : row (fun y x => E x y) b = col E b := rfl

theorem flip_col (E : P → L → Prop) (a : P) : col (fun y x => E x y) a = row E a := rfl

theorem flip_square {E : P → L → Prop} (h : Square E) : Square (fun b a => E a b) := by
  intro b c a d ab db ac dc
  exact (h a d b c ab ac db dc).symm

end PEqualNP.Outside.L_meta_17440.Layer
namespace PEqualNP.Outside.L_meta_17440.Board
open Finset PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity Padding PaidFabric

noncomputable def code {P L : Type} {n m : Nat} (r : P ≃ Fin n) (c : L ≃ Fin m) (E : P → L → Prop) : Edges n m := by
  classical exact univ.filter (fun e => E (r.symm e.1) (c.symm e.2))
@[simp] theorem labeled {P L : Type} {n m : Nat} (r : P ≃ Fin n) (c : L ≃ Fin m) (E : P → L → Prop) (a : P) (b : L) :
    (r a,c b)∈code r c E ↔ E a b := by classical simp [code]

def badOn {P L : Type} (E : P → L → Prop) := ∃ n m, ∃ r : P ≃ Fin n, ∃ c : L ≃ Fin m, bad (code r c E)

variable {P L U V J : Type} [Fintype P] [Fintype L] [Fintype U] [Fintype V] [Fintype J]

private def liftLeft {A B : Type} {n m : Nat} (old : A ≃ Fin n) (big : (A ⊕ B) ≃ Fin m) : Fin n ↪ Fin m where
  toFun i := big (Sum.inl (old.symm i))
  inj' := fun _ _ h => old.symm.injective (Sum.inl.inj (big.injective h))

theorem raise_bad {E : P → L → Prop} (h : badOn E) (H : U → V → Prop) (t : J → L) (p : U)
    (matchU : U ≃ V) (hm : ∀ a,H a (matchU a)) : badOn (Layer.relation E H t p) := by
  classical
  obtain ⟨n,m,r,c,old⟩ := h
  let N := Fintype.card (P ⊕ (J × U))
  let M := Fintype.card (L ⊕ (J × V))
  let R : (P ⊕ (J × U)) ≃ Fin N := Fintype.equivFin _
  let B : (L ⊕ (J × V)) ≃ Fin M := Fintype.equivFin _
  let e := code r c E
  let X := embed (liftLeft r R) (liftLeft c B) e
  let F := code R B (fun a b => match a with
    | .inl _ => False
    | .inr (j,u) => Layer.relation E H t p (.inr (j,u)) b)
  let G := code R B (Layer.relation E H t p)
  have xmem (a : P ⊕ (J × U)) (b : L ⊕ (J × V)) :
      (R a,B b)∈X ↔ (match a,b with | .inl a,.inl b => E a b | _,_ => False) := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        constructor
        · intro ha
          obtain ⟨⟨i,l⟩,he,eq⟩ := mem_image.mp ha
          have h1 := R.injective (congrArg Prod.fst eq)
          have h2 := B.injective (congrArg Prod.snd eq)
          have ai : r.symm i=a := Sum.inl.inj h1
          have bl : c.symm l=b := Sum.inl.inj h2
          subst a; subst b
          simpa [e,code] using he
        · intro he
          exact mem_image.mpr ⟨(r a,c b),(labeled ..).mpr he,by simp [forRows,liftLeft]⟩
      | inr v =>
        constructor
        · rintro he; obtain ⟨⟨i,l⟩,_,eq⟩ := mem_image.mp he
          exact Sum.noConfusion (B.injective (congrArg Prod.snd eq))
        · exact False.elim
    | inr u =>
      constructor
      · rintro he; obtain ⟨⟨i,l⟩,_,eq⟩ := mem_image.mp he
        exact Sum.noConfusion (R.injective (congrArg Prod.fst eq))
      · exact False.elim
  have unionG : X∪F=G := by
    ext z; obtain ⟨a,b⟩ := z
    obtain ⟨a,rfl⟩ := R.surjective a; obtain ⟨b,rfl⟩ := B.surjective b
    rw [mem_union,xmem]
    simp only [F,G,labeled]
    cases a <;> cases b <;> simp [Layer.relation]
  have apart : Disjoint X F := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ hx hf
    obtain ⟨a,rfl⟩ := R.surjective a; obtain ⟨b,rfl⟩ := B.surjective b
    rw [xmem] at hx
    cases a <;> cases b <;> simp_all [F]
  refine ⟨N,M,R,B,?_⟩
  change bad G
  rw [←unionG]
  have whole : bad X := forward _ _ e old
  by_cases noF : F=∅
  · simpa [noF] using whole
  have nf := nonempty_iff_ne_empty.mpr noF
  obtain ⟨C,good,sem,imp⟩ := whole
  have ne : X.Nonempty := by
    by_contra hh
    have zero := not_nonempty_iff_eq_empty.mp hh
    apply imp; rw [zero]; exact ⟨∅,∅,by simp,by simp⟩
  let k := Fintype.card (J × U)
  let enc : (J × U) ≃ Fin k := Fintype.equivFin _
  let rr : Fin k ↪ Fin N := ⟨fun i => R (.inr (enc.symm i)),fun _ _ h => enc.symm.injective (Sum.inr.inj (R.injective h))⟩
  let applyMatch : (J × U) ≃ (J × V) := Equiv.prodCongr (Equiv.refl _) matchU
  let cc : Fin k ↪ Fin M := ⟨fun i => B (.inr (applyMatch (enc.symm i))),
    fun _ _ h => enc.symm.injective (applyMatch.injective (Sum.inr.inj (B.injective h)))⟩
  have matched (i) : (rr i,cc i)∈F := by
    change (R (.inr (enc.symm i)),B (.inr (applyMatch (enc.symm i))))∈F
    simp only [F,labeled]
    obtain ⟨j,u⟩ := enc.symm i
    exact ⟨rfl,hm u⟩
  have outside (z) (hz : z∈X) (i) : z.1≠rr i ∧ z.2≠cc i := by
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hz
    exact ⟨fun eq => Sum.noConfusion (R.injective eq),fun eq => Sum.noConfusion (B.injective eq)⟩
  have sub : F.image Prod.fst ⊆ univ.image rr := by
    intro a ha
    obtain ⟨⟨a,b⟩,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨a,rfl⟩ := R.surjective a; obtain ⟨b,rfl⟩ := B.surjective b
    cases a with
    | inl a => exfalso; simpa [F] using hz
    | inr u => exact mem_image.mpr ⟨enc u,mem_univ _,by simp [rr]⟩
  have count : (F.image Prod.fst).card≤k := by simpa [card_image_of_injective _ rr.injective] using card_le_card sub
  obtain ⟨D,ao,df,back⟩ := PaidFabric.extension X F ∅ C ne (by simpa using nf) good sem (by simpa using apart)
      (by simp) rr cc (by simpa using matched) outside (by simpa using count)
  refine ⟨D,ao,by simpa using df,?_⟩
  intro bb; exact imp (back (by simpa using bb))

end PEqualNP.Outside.L_meta_17440.Board
namespace PEqualNP.Outside.L_meta_17440.Board
open Finset PaidFabric Padding GridCircuit PEqualNP.TopForm PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem transpose_bad {P L : Type} {E : P → L → Prop} (h : badOn E) : badOn fun b a => E a b := by
  classical
  obtain ⟨n,m,r,c,C,ao,sem,unpaid⟩ := h
  let A := code r c E
  let B := code c r (fun b a => E a b)
  have flip (i : Fin n) (j : Fin m) : (i,j)∈A ↔ (j,i)∈B := by simp [A,B,code]
  have eq : A.image Prod.swap = B := by
    ext z; obtain ⟨b,a⟩ := z
    constructor
    · intro he; obtain ⟨⟨u,v⟩,uv,eq⟩ := mem_image.mp he
      cases eq; exact (flip u v).mp uv
    · intro he; exact mem_image.mpr ⟨(a,b),(flip a b).mpr he,rfl⟩
  have card : A.card=B.card := by
    rw [←eq,card_image_of_injective _ (fun u v h => by simpa using congrArg Prod.swap h)]
  have ne : A.Nonempty := by
    by_contra hh
    have hz := not_nonempty_iff_eq_empty.mp hh
    apply unpaid; change Budget A C.size
    rw [hz]; exact ⟨∅,∅,by simp,by simp⟩
  let f : Fin (n+m) → Fin (m+n) := Fin.addCases (Fin.natAdd m) (Fin.castAdd n)
  have valid := output_valid C ⟨fun _ => true,sem ▸ pos ne⟩
  obtain ⟨D,good,_,sz,fg⟩ := relabel C ao valid f
  refine ⟨m,n,c,r,D,good,?_,?_⟩
  · funext x
    rw [fg,sem]
    apply Bool.eq_iff_iff.mpr
    simp only [fn,decide_eq_true_eq,Function.comp_apply,f,Fin.addCases_left,Fin.addCases_right]
    constructor
    · rintro ⟨i,j,he,a,b⟩; exact ⟨j,i,(flip i j).mp he,b,a⟩
    · rintro ⟨j,i,he,b,a⟩; exact ⟨i,j,(flip i j).mpr he,a,b⟩
  · rintro ⟨Y,X,cover,bound⟩
    apply unpaid
    refine ⟨X,Y,?_,?_⟩
    · rintro ⟨a,b⟩ he; exact (cover (b,a) ((flip a b).mp he)).symm
    · change B.card+Y.card+X.card≤D.size+1 at bound
      change A.card+X.card+Y.card≤C.size+1; omega

end PEqualNP.Outside.L_meta_17440.Board
namespace PEqualNP.Outside.L_meta_17440
abbrev Price17440 : Prop := ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), (∀ (x5 x6 : Fin x1) (x7 x8 : Fin x2), x5 ≠ x6 → x7 ≠ x8 → ¬((x5, x7) ∈ x3 ∧ (x5, x8) ∈ x3 ∧ (x6, x7) ∈ x3 ∧ (x6, x8) ∈ x3)) → PEqualNP.TopForm.IsAO2 (x1 + x2) x4 → (∀ (x7 : Fin (x1 + x2) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 x7 = Decidable.decide (∃ (x8 : Fin x1) (x9 : Fin x2), (x8, x9) ∈ x3 ∧ x7 (Fin.castAdd x2 x8) = Bool.true ∧ x7 (Fin.natAdd x1 x9) = Bool.true)) → ∃ (x8 : Finset (Fin x1)) (x9 : Finset (Fin x2)), (∀ x10 ∈ x3, x10.1 ∈ x8 ∨ x10.2 ∈ x9) ∧ x3.card + x8.card + x9.card ≤ x4.size + (1 : ℕ)
end PEqualNP.Outside.L_meta_17440
namespace PEqualNP.Outside.L_meta_17440.Board
open Finset Layer PaidFabric Padding PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity

abbrev Near (K : Nat) : Prop := ∀ (P L : Type) [Fintype P] [Fintype L] (E : P → L → Prop) (q : Nat),
  K≤q → q.Prime → Square E → regularRows E q → regularCols E q → ¬badOn E

theorem from_near (K : Nat) (test : Near K) {P L : Type} [Fintype P] [Fintype L]
    (E : P → L → Prop) (linear : Square E) : ¬badOn E := by
  classical
  intro old
  obtain ⟨q,large,prime⟩ := Nat.exists_infinite_primes (K+Fintype.card P+Fintype.card L+1)
  letI : Fact q.Prime := ⟨prime⟩
  letI : NeZero q := ⟨prime.ne_zero⟩
  let s : ZMod q ↪ ZMod q := Function.Embedding.refl _
  let H := Fabric.Flags s
  let p : ZMod q × ZMod q := (0,0)
  have sq : Square H := Fabric.square s
  have hr (u) : (row H u).card=q := by
    have eq : row H u=Fabric.points s u := by ext v; simpa only [rowmem] using (Fabric.point_mem s u v).symm
    rw [eq,Fabric.point_count,ZMod.card]
  have hc (v) : (col H v).card=q := by
    have eq : col H v=Fabric.lines s v := by ext u; simpa only [colmem] using (Fabric.line_mem s u v).symm
    rw [eq,Fabric.line_count,ZMod.card]
  let A := raise E H q p
  have ba : badOn A := raise_bad old H (fun j : Need E q => j.1) p (Fabric.matching s) (Fabric.matching_flags s)
  have sa : Square A := Layer.square _ _ linear sq
  have ac : regularCols A q := raise_cols E H q p (fun b => by have := (col E b).card_le_univ; omega) hc
  have ar : ∀ a,(row A a).card≤q+1 := ceil_rows E H q p (fun a => by have := (row E a).card_le_univ; omega) hr
  let T := fun b a => A a b
  have bt : badOn T := transpose_bad ba
  have st : Square T := flip_square sa
  have tr : regularRows T q := ac
  have tc : ∀ b,(col T b).card≤q+1 := ar
  let B := raise T H q p
  have bb : badOn B := raise_bad bt H (fun j : Need T q => j.1) p (Fabric.matching s) (Fabric.matching_flags s)
  exact test _ _ B q (by omega) prime (Layer.square _ _ st sq) (raise_rows T H q p tr hr) (raise_cols T H q p tc hc) bb

theorem characterization (K : Nat) : Price17440 ↔ Near K := by
  classical
  constructor
  · intro all P L _ _ E q _ _ lin _ _ badg
    obtain ⟨n,m,r,c,C,hc,sem,cost⟩ := badg
    apply cost
    apply all n m (code r c E) C ?_ hc (congrFun sem)
    rintro a b x y ab xy ⟨ax,ay,bx,by'⟩
    have f := lin (r.symm a) (r.symm b) (c.symm x) (c.symm y)
    simp only [code,mem_filter,mem_univ,true_and] at ax ay bx by'
    exact (f ax ay bx by').elim (fun h => ab (r.symm.injective h)) (fun h => xy (c.symm.injective h))
  · intro test n m E C linear ao funC
    by_contra unpaid
    let f := fun a : Fin n => fun b : Fin m => (a,b)∈E
    have es : Square f := by
      intro a b x y ax ay bx by'
      by_cases h : a=b
      · exact Or.inl h
      by_cases g : x=y
      · exact Or.inr g
      exact False.elim (linear a b x y h g ⟨ax,ay,bx,by'⟩)
    apply from_near K test f es
    have eq : code (Equiv.refl _) (Equiv.refl _) f=E := by ext z; simp [code,f]
    refine ⟨n,m,Equiv.refl _,Equiv.refl _,?_⟩
    rw [eq]
    exact ⟨C,ao,funext funC,unpaid⟩

end PEqualNP.Outside.L_meta_17440.Board
