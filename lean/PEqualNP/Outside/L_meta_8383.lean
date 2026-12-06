import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_8383_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.ReadK

private lemma getD_append_eq {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

private lemma getD_append_self {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD]

private lemma foldl_append_len_and_getD {α β : Type*} (f : List α → β → α)
    (l₀ : List α) (bs : List β) :
    (bs.foldl (fun l b => l ++ [f l b]) l₀).length = l₀.length + bs.length ∧
    ∀ (i : ℕ) (d : α), i < l₀.length →
      (bs.foldl (fun l b => l ++ [f l b]) l₀).getD i d = l₀.getD i d := by
  induction bs generalizing l₀ with
  | nil => simp
  | cons b bs ih =>
    have ⟨hlen, hget⟩ := ih (l₀ ++ [f l₀ b])
    refine ⟨by simp [hlen, Nat.add_assoc, Nat.add_comm 1], fun i d hi => ?_⟩
    rw [List.foldl_cons, hget i d (by simp; omega)]
    exact getD_append_eq l₀ [f l₀ b] i d hi

private def wStep (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

private lemma wires_eq_foldl (C : Circuit) (xs : List Bool) :
    C.wires xs = C.gates.foldl (fun w g => w ++ [wStep w g]) xs := rfl

private lemma wires_len (C : Circuit) (xs : List Bool) :
    (C.wires xs).length = xs.length + C.gates.length :=
  (foldl_append_len_and_getD wStep xs C.gates).1

private def rvStep (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) (g : Gate) : List (List ℕ) :=
  let ins := g.inputs.map fun i => R.getD i []
  match g.op with
  | GateOp.or => ins.foldl (fun acc A => A.foldl insertNew acc) []
  | GateOp.and => ins.foldl (andStep k) [S.map fun _ => 0]
  | _ => []

private lemma readVectors_eq_foldl (C : Circuit) (n : ℕ) (S : List ℕ) (k : ℕ) :
    readVectors C n S k =
      C.gates.foldl (fun R g => R ++ [rvStep S k R g]) ((List.range n).map (leafVectors S k)) :=
  rfl

private lemma readVectors_len (C : Circuit) (n : ℕ) (S : List ℕ) (k : ℕ) :
    (readVectors C n S k).length = n + C.gates.length := by
  rw [readVectors_eq_foldl]
  simpa [List.length_map, List.length_range] using
    (foldl_append_len_and_getD (rvStep S k) ((List.range n).map (leafVectors S k)) C.gates).1

private lemma mem_foldl_insertNew {A B : List (List ℕ)} {v : List ℕ} (hv : v ∈ A) :
    v ∈ B.foldl insertNew A := by
  induction B generalizing A with
  | nil => exact hv
  | cons b bs ih =>
    apply ih
    simp only [insertNew]
    split_ifs <;> simp [hv]

private lemma mem_foldl_insertNew_right {A B : List (List ℕ)} {v : List ℕ} (hv : v ∈ B) :
    v ∈ B.foldl insertNew A := by
  induction B generalizing A with
  | nil => simp at hv
  | cons b bs ih =>
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · rw [List.foldl_cons]
      apply mem_foldl_insertNew
      simp only [insertNew]
      split_ifs with h
      · exact h
      · exact List.mem_append_right _ (List.mem_singleton_self _)
    · exact ih hv

private lemma mem_or_fold {R1 R2 : List (List ℕ)} {v : List ℕ} (h : v ∈ R1 ∨ v ∈ R2) :
    v ∈ ([R1, R2].foldl (fun acc A => A.foldl insertNew acc) []) := by
  simp only [List.foldl_cons, List.foldl_nil]
  rcases h with h1 | h2
  · exact mem_foldl_insertNew (mem_foldl_insertNew_right h1)
  · exact mem_foldl_insertNew_right h2

private lemma setList_pair {n : ℕ} (u v : Fin n) (huv : u < v) :
    setList ({u, v} : Finset (Fin n)) = [u.val, v.val] := by
  let L := (List.finRange n).filter (fun i => decide (i ∈ ({u, v} : Finset (Fin n))))
  have h1 : ∀ a ∈ L, a = u ∨ a = v := by
    intro a ha
    simpa [L, List.mem_filter, Finset.mem_insert, Finset.mem_singleton] using ha
  have hp_finRange : (List.finRange n).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.2 fun i j _ _ hij => by simpa [Fin.lt_def] using hij
  have hp : L.Pairwise (· < ·) := hp_finRange.filter _
  have hmemu : u ∈ L := by simp [L, List.mem_filter, List.mem_finRange]
  have hmemv : v ∈ L := by simp [L, List.mem_filter, List.mem_finRange]
  unfold setList
  change L.map Fin.val = [u.val, v.val]
  match hL : L with
  | [] => simp at hmemu
  | [_] =>
    simp only [List.mem_singleton] at hmemu hmemv
    subst hmemu hmemv
    exact absurd huv (lt_irrefl _)
  | [a, b] =>
    rw [List.pairwise_cons] at hp
    have hab : a < b := hp.1 b (by simp)
    have ha : a = u ∨ a = v := h1 a (by simp)
    have hb : b = u ∨ b = v := h1 b (by simp)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · rfl
    · exact absurd (lt_trans huv hab) (lt_irrefl _)
    · exact absurd hab (lt_irrefl _)
  | a :: b :: c :: rest =>
    rw [List.pairwise_cons] at hp
    have hab : a < b := hp.1 b (by simp)
    have hbc : b < c := (List.pairwise_cons.1 hp.2).1 c (by simp)
    have ha := h1 a (by simp)
    have hb := h1 b (by simp)
    have hc := h1 c (by simp)
    omega

private lemma eval_addEdge {n : ℕ} (C : Circuit) (hout : C.output < n + C.gates.length)
    (u v : Fin n) (xs : List Bool) (hx : xs.length = n) :
    (Circuit.mk (C.gates ++ [{op := .and, inputs := [u.val, v.val]},
        {op := .or, inputs := [C.output, n + C.gates.length]}])
      (n + C.gates.length + 1)).eval xs =
    (C.eval xs || (xs.getD u.val false && xs.getD v.val false)) := by
  set gAnd : Gate := {op := .and, inputs := [u.val, v.val]}
  set gOr : Gate := {op := .or, inputs := [C.output, n + C.gates.length]}
  unfold Circuit.eval
  rw [wires_eq_foldl, List.foldl_append]
  set w0 := C.gates.foldl (fun w g => w ++ [wStep w g]) xs
  have hw0_len : w0.length = n + C.gates.length := by
    change (C.wires xs).length = n + C.gates.length
    rw [wires_len, hx]
  have hget_out : w0.getD C.output false = C.eval xs := rfl
  simp only [List.foldl_cons, List.foldl_nil]
  set vAnd := wStep w0 gAnd
  set w1 := w0 ++ [vAnd]
  have hw1_len : w1.length = n + C.gates.length + 1 := by simp [w1, hw0_len]
  have hu_eq : w0.getD u.val false = xs.getD u.val false :=
    (foldl_append_len_and_getD wStep xs C.gates).2 u.val false (by omega)
  have hv_eq : w0.getD v.val false = xs.getD v.val false :=
    (foldl_append_len_and_getD wStep xs C.gates).2 v.val false (by omega)
  have hAnd_val : vAnd = (xs.getD u.val false && xs.getD v.val false) := by
    simp only [vAnd, wStep, gAnd, GateOp.eval, List.map_cons, List.map_nil]
    rw [hu_eq, hv_eq]
    simp
  have hget_out1 : w1.getD C.output false = C.eval xs := by
    rw [← hget_out]
    exact getD_append_eq w0 [vAnd] C.output false (by omega)
  have hget_and1 : w1.getD (n + C.gates.length) false =
      (xs.getD u.val false && xs.getD v.val false) := by
    rw [← hw0_len, getD_append_self]
    exact hAnd_val
  have hOr_val : wStep w1 gOr =
      (C.eval xs || (xs.getD u.val false && xs.getD v.val false)) := by
    simp only [wStep, gOr, GateOp.eval, List.map_cons, List.map_nil]
    rw [hget_out1, hget_and1]
    simp
  rw [← hw1_len, getD_append_self]
  exact hOr_val

private lemma readVectors_addEdge_mono {n : ℕ} (C : Circuit)
    (hout : C.output < n + C.gates.length) (p : Fin n × Fin n) (S : List ℕ) (vec : List ℕ)
    (hvec : vec ∈ (readVectors C n S 1).getD C.output []) :
    vec ∈ (readVectors
      {gates := C.gates ++ [{op := .and, inputs := [p.1.val, p.2.val]},
          {op := .or, inputs := [C.output, n + C.gates.length]}],
       output := n + C.gates.length + 1} n S 1).getD (n + C.gates.length + 1) [] := by
  set gAnd : Gate := {op := .and, inputs := [p.1.val, p.2.val]}
  set gOr : Gate := {op := .or, inputs := [C.output, n + C.gates.length]}
  rw [readVectors_eq_foldl, List.foldl_append]
  set R0 := C.gates.foldl (fun R g => R ++ [rvStep S 1 R g]) ((List.range n).map (leafVectors S 1))
  have hR0_len : R0.length = n + C.gates.length := readVectors_len C n S 1
  simp only [List.foldl_cons, List.foldl_nil]
  set R1 := R0 ++ [rvStep S 1 R0 gAnd]
  have hR1_len : R1.length = n + C.gates.length + 1 := by simp [R1, hR0_len]
  have hget_out1 : R1.getD C.output [] = R0.getD C.output [] :=
    getD_append_eq R0 [rvStep S 1 R0 gAnd] C.output [] (by omega)
  rw [← hR1_len, getD_append_self]
  simp only [rvStep, gOr, List.map_cons, List.map_nil]
  apply mem_or_fold
  left
  rw [hget_out1]
  exact hvec

private lemma readVectors_addEdge_pair {n : ℕ} (C : Circuit)
    (u v : Fin n) (huv : u < v) :
    [1, 1] ∈ (readVectors
      {gates := C.gates ++ [{op := .and, inputs := [u.val, v.val]},
          {op := .or, inputs := [C.output, n + C.gates.length]}],
       output := n + C.gates.length + 1} n [u.val, v.val] 1).getD
        (n + C.gates.length + 1) [] := by
  set S : List ℕ := [u.val, v.val]
  set gAnd : Gate := {op := .and, inputs := [u.val, v.val]}
  set gOr : Gate := {op := .or, inputs := [C.output, n + C.gates.length]}
  rw [readVectors_eq_foldl, List.foldl_append]
  set R0 := C.gates.foldl (fun R g => R ++ [rvStep S 1 R g]) ((List.range n).map (leafVectors S 1))
  have hR0_len : R0.length = n + C.gates.length := readVectors_len C n S 1
  have hstep := (foldl_append_len_and_getD (rvStep S 1)
    ((List.range n).map (leafVectors S 1)) C.gates).2
  have hu_lt : u.val < ((List.range n).map (leafVectors S 1)).length := by simp
  have hv_lt : v.val < ((List.range n).map (leafVectors S 1)).length := by simp
  have hne_uv : u.val ≠ v.val := Fin.val_ne_of_ne huv.ne
  have hne_vu : v.val ≠ u.val := hne_uv.symm
  have hRu : R0.getD u.val [] = [[1, 0]] := by
    change (C.gates.foldl (fun R g => R ++ [rvStep S 1 R g])
      ((List.range n).map (leafVectors S 1))).getD u.val [] = [[1, 0]]
    rw [hstep u.val [] hu_lt]
    simp [List.getD, leafVectors, S, hne_uv, hne_vu]
  have hRv : R0.getD v.val [] = [[0, 1]] := by
    change (C.gates.foldl (fun R g => R ++ [rvStep S 1 R g])
      ((List.range n).map (leafVectors S 1))).getD v.val [] = [[0, 1]]
    rw [hstep v.val [] hv_lt]
    simp [List.getD, leafVectors, S, hne_uv, hne_vu]
  simp only [List.foldl_cons, List.foldl_nil]
  have hvAnd : rvStep S 1 R0 gAnd = [[1, 1]] := by
    simp only [rvStep, gAnd, List.map_cons, List.map_nil]
    rw [hRu, hRv]
    simp [S, andStep, capAdd, insertNew]
  set R1 := R0 ++ [rvStep S 1 R0 gAnd]
  have hR1_len : R1.length = n + C.gates.length + 1 := by simp [R1, hR0_len]
  have hget_and : R1.getD (n + C.gates.length) [] = [[1, 1]] := by
    rw [← hR0_len, getD_append_self]
    exact hvAnd
  rw [← hR1_len, getD_append_self]
  simp only [rvStep, gOr, List.map_cons, List.map_nil]
  apply mem_or_fold
  right
  rw [hget_and]
  simp

private def addEdge (n : ℕ) (C : Circuit) (p : Fin n × Fin n) : Circuit :=
  { gates := C.gates ++ [{op := .and, inputs := [p.1.val, p.2.val]},
      {op := .or, inputs := [C.output, n + C.gates.length]}]
    output := n + C.gates.length + 1 }

private lemma foldl_addEdge_props {n : ℕ} (ps : List (Fin n × Fin n)) (C : Circuit)
    (hout : C.output < n + C.gates.length) (hmono : Monotone2 C)
    (hps : ∀ p ∈ ps, p.1 < p.2) :
    (ps.foldl (addEdge n) C).output < n + (ps.foldl (addEdge n) C).gates.length ∧
    Monotone2 (ps.foldl (addEdge n) C) ∧
    (ps.foldl (addEdge n) C).size = C.size + 2 * ps.length ∧
    (∀ xs, xs.length = n →
      (ps.foldl (addEdge n) C).eval xs =
        (C.eval xs || ps.any (fun p => xs.getD p.1.val false && xs.getD p.2.val false))) ∧
    (∀ (S : List ℕ) (vec : List ℕ),
      vec ∈ (readVectors C n S 1).getD C.output [] →
      vec ∈ (readVectors (ps.foldl (addEdge n) C) n S 1).getD
        (ps.foldl (addEdge n) C).output []) ∧
    (∀ p ∈ ps,
      [1, 1] ∈ (readVectors (ps.foldl (addEdge n) C) n [p.1.val, p.2.val] 1).getD
        (ps.foldl (addEdge n) C).output []) := by
  induction ps generalizing C with
  | nil =>
    refine ⟨hout, hmono, by simp, fun xs _ => by simp, fun _ _ h => h, fun p hp => by simp at hp⟩
  | cons p ps ih =>
    have hp_lt : p.1 < p.2 := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.1 < q.2 := fun q hq => hps q (by simp [hq])
    have hout1 : (addEdge n C p).output < n + (addEdge n C p).gates.length := by
      simp [addEdge]
      omega
    have hmono1 : Monotone2 (addEdge n C p) := by
      intro g hg
      simp only [addEdge, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with hg | rfl | rfl
      · exact hmono g hg
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr rfl, by simp⟩
    obtain ⟨o1, m1, s1, e1, v1, p1⟩ := ih (addEdge n C p) hout1 hmono1 hps'
    refine ⟨o1, m1, ?_, ?_, ?_, ?_⟩
    · rw [List.foldl_cons, s1]
      change (addEdge n C p).gates.length + 2 * ps.length = C.gates.length + 2 * (ps.length + 1)
      simp [addEdge]
      omega
    · intro xs hx
      have hev : (addEdge n C p).eval xs =
          (C.eval xs || (xs.getD p.1.val false && xs.getD p.2.val false)) :=
        eval_addEdge C hout p.1 p.2 xs hx
      rw [List.foldl_cons, e1 xs hx, hev]
      simp [Bool.or_assoc]
    · intro S vec hvec
      rw [List.foldl_cons]
      exact v1 S vec (readVectors_addEdge_mono C hout p S vec hvec)
    · intro q hq
      rw [List.foldl_cons]
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact v1 [q.1.val, q.2.val] [1, 1] (readVectors_addEdge_pair C q.1 q.2 hp_lt)
      · exact p1 q hq

private lemma prime_implicant_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : Circuit)
    (heval : ∀ f : Fin n → Bool,
      C.eval (List.ofFn f) =
        Decidable.decide (∃ u v : Fin n, G.Adj u v ∧ f u = true ∧ f v = true))
    (S : Finset (Fin n)) (hprime : IsPrimeImplicant n C S) :
    ∃ u v : Fin n, u < v ∧ G.Adj u v ∧ S = {u, v} := by
  obtain ⟨hS_true, hS_min⟩ := hprime
  have hS_ex : ∃ u v : Fin n, G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
    have h1 := heval (setInput S)
    change C.eval (List.ofFn (setInput S)) = true at hS_true
    rw [hS_true] at h1
    simpa [setInput] using h1.symm
  obtain ⟨u, v, huv, huS, hvS⟩ := hS_ex
  have huv_ne : u ≠ v := G.ne_of_adj huv
  rcases lt_or_gt_of_ne huv_ne with hlt | hgt
  · have hsubS : ({u, v} : Finset (Fin n)) ⊆ S := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hSeq : S = {u, v} := by
      by_contra hne
      have hss : ({u, v} : Finset (Fin n)) ∈ S.ssubsets :=
        Finset.mem_ssubsets.mpr ⟨hsubS, fun h => hne (Finset.Subset.antisymm h hsubS)⟩
      have hfalse := hS_min {u, v} hss
      change C.eval (List.ofFn (setInput {u, v})) = false at hfalse
      have htrue : C.eval (List.ofFn (setInput {u, v})) = true := by
        rw [heval]
        exact decide_eq_true ⟨u, v, huv, by simp [setInput], by simp [setInput]⟩
      exact absurd (hfalse.symm.trans htrue) Bool.false_ne_true
    exact ⟨u, v, hlt, huv, hSeq⟩
  · have hsubS : ({v, u} : Finset (Fin n)) ⊆ S := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hSeq : S = {v, u} := by
      by_contra hne
      have hss : ({v, u} : Finset (Fin n)) ∈ S.ssubsets :=
        Finset.mem_ssubsets.mpr ⟨hsubS, fun h => hne (Finset.Subset.antisymm h hsubS)⟩
      have hfalse := hS_min {v, u} hss
      change C.eval (List.ofFn (setInput {v, u})) = false at hfalse
      have htrue : C.eval (List.ofFn (setInput {v, u})) = true := by
        rw [heval]
        exact decide_eq_true ⟨v, u, huv.symm, by simp [setInput], by simp [setInput]⟩
      exact absurd (hfalse.symm.trans htrue) Bool.false_ne_true
    exact ⟨v, u, hgt, huv.symm, hSeq⟩

end PEqualNP.Outside.L_meta_8383_aux

theorem PEqualNP.Outside.L_meta_8383 : (∀ (x1 : ℕ) (x2 x3 : SimpleGraph (Fin x1)) [x4 : DecidableRel x2.Adj] [x5 : DecidableRel x3.Adj], x3 ≤ x2 → ∀ (x7 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x7 → PEqualNP.ReadK.IsReadK x1 x7 (1 : ℕ) → (∀ (x10 : Fin x1 → Bool), x7.eval (List.ofFn x10) = Decidable.decide (∃ (x11 : Fin x1) (x12 : Fin x1), x3.Adj x11 x12 ∧ x10 x11 = Bool.true ∧ x10 x12 = Bool.true)) → ∃ (x11 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x11 ∧ PEqualNP.ReadK.IsReadK x1 x11 (1 : ℕ) ∧ x11.size ≤ x7.size + (2 : ℕ) * (x2.edgeFinset \ x3.edgeFinset).card + (1 : ℕ) ∧ ∀ (x12 : Fin x1 → Bool), x11.eval (List.ofFn x12) = Decidable.decide (∃ (x13 : Fin x1) (x14 : Fin x1), x2.Adj x13 x14 ∧ x12 x13 = Bool.true ∧ x12 x14 = Bool.true)) := by
  intro x1 x2 x3 _ _ hsub x7 hmono7 hrk7 heval7
  open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.ReadK PEqualNP.Outside.L_meta_8383_aux in
  let D : Finset (Fin x1 × Fin x1) :=
    Finset.univ.filter (fun p : Fin x1 × Fin x1 => p.1 < p.2 ∧ x2.Adj p.1 p.2 ∧ ¬ x3.Adj p.1 p.2)
  have hDcard : D.card = (x2.edgeFinset \ x3.edgeFinset).card := by
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_sdiff, hp.2.1, hp.2.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · rw [h1] at hp₁
        rw [← h2] at hp₂
        exact absurd (lt_trans hp₁.1 hp₂.1) (lt_irrefl _)
    · intro e he
      induction e using Sym2.inductionOn with
      | hf a b =>
        simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hab : a ≠ b := x2.ne_of_adj he.1
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), by simp [D, hlt, he.1, he.2], rfl⟩
        · exact ⟨(b, a), by simp [D, hgt, he.1.symm, show ¬ x3.Adj b a from fun h => he.2 h.symm], Sym2.eq_swap⟩
  let ps := D.toList
  have hps_len : ps.length = (x2.edgeFinset \ x3.edgeFinset).card := by
    simp [ps, Finset.length_toList, hDcard]
  have hps_lt : ∀ p ∈ ps, p.1 < p.2 := by
    intro p hp
    have hpD : p ∈ D := Finset.mem_toList.mp hp
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hpD
    exact hpD.1
  have hps_iff : ∀ (f : Fin x1 → Bool),
      (ps.any (fun p => (List.ofFn f).getD p.1.val false && (List.ofFn f).getD p.2.val false)) =
        Decidable.decide (∃ u v : Fin x1, (x2.Adj u v ∧ ¬ x3.Adj u v) ∧ f u = true ∧ f v = true) := by
    intro f
    have hget : ∀ i : Fin x1, (List.ofFn f).getD i.val false = f i := by
      intro i
      simp [List.getD]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp, hpf⟩
      have hpD : p ∈ D := Finset.mem_toList.mp hp
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hpD
      simp only [hget, Bool.and_eq_true] at hpf
      exact ⟨p.1, p.2, hpD.2, hpf.1, hpf.2⟩
    · rintro ⟨u, v, ⟨h2, h3⟩, hfu, hfv⟩
      have huv : u ≠ v := x2.ne_of_adj h2
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨(u, v), Finset.mem_toList.mpr (by simp [D, hlt, h2, h3]), ?_⟩
        simp [hfu, hfv]
      · refine ⟨(v, u), Finset.mem_toList.mpr
          (by simp [D, hgt, h2.symm, show ¬ x3.Adj v u from fun h => h3 h.symm]), ?_⟩
        simp [hfu, hfv]
  by_cases hvalid : x7.output < x1 + x7.gates.length
  · obtain ⟨_, hmono, hsize, heval, hmono_rv, hpair_rv⟩ :=
      foldl_addEdge_props ps x7 hvalid hmono7 hps_lt
    let C := ps.foldl (addEdge x1) x7
    have heval_C : ∀ f : Fin x1 → Bool,
        C.eval (List.ofFn f) =
          Decidable.decide (∃ u v : Fin x1, x2.Adj u v ∧ f u = true ∧ f v = true) := by
      intro f
      rw [heval (List.ofFn f) (List.length_ofFn), heval7 f, hps_iff f, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨u, v, h3, hu, hv⟩ | ⟨u, v, ⟨h2, _⟩, hu, hv⟩)
        · exact ⟨u, v, hsub h3, hu, hv⟩
        · exact ⟨u, v, h2, hu, hv⟩
      · rintro ⟨u, v, h2, hu, hv⟩
        by_cases h3 : x3.Adj u v
        · left; exact ⟨u, v, h3, hu, hv⟩
        · right; exact ⟨u, v, ⟨h2, h3⟩, hu, hv⟩
    refine ⟨C, hmono, ?_, ?_, heval_C⟩
    · intro S hprime
      obtain ⟨u, v, hlt, huv2, rfl⟩ := prime_implicant_edge x2 C heval_C S hprime
      unfold readsAtMost
      rw [setList_pair u v hlt, List.any_eq_true]
      by_cases huv3 : x3.Adj u v
      · have hprime7 : IsPrimeImplicant x1 x7 {u, v} := by
          refine ⟨?_, fun T hT => ?_⟩
          · change x7.eval (List.ofFn (setInput {u, v})) = true
            rw [heval7]
            simp only [decide_eq_true_eq, setInput]
            exact ⟨u, v, huv3, by simp, by simp⟩
          · change x7.eval (List.ofFn (setInput T)) = false
            rw [heval7]
            simp only [decide_eq_false_iff_not, not_exists, not_and, setInput, decide_eq_true_eq]
            intro a b hab3 haT hbT
            have haS := (Finset.mem_ssubsets.mp hT).1 haT
            have hbS := (Finset.mem_ssubsets.mp hT).1 hbT
            have hab_ne : a ≠ b := x3.ne_of_adj hab3
            simp only [Finset.mem_insert, Finset.mem_singleton] at haS hbS
            have hsubT : ({u, v} : Finset (Fin x1)) ⊆ T := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases haS with rfl | rfl <;> rcases hbS with rfl | rfl
              · exact absurd rfl hab_ne
              · rcases hw with rfl | rfl <;> assumption
              · rcases hw with rfl | rfl <;> assumption
              · exact absurd rfl hab_ne
            exact (Finset.mem_ssubsets.mp hT).2 hsubT
        have hr := hrk7 {u, v} hprime7
        unfold readsAtMost at hr
        rw [setList_pair u v hlt, List.any_eq_true] at hr
        obtain ⟨vec, hvec_mem, hvec_le⟩ := hr
        exact ⟨vec, hmono_rv [u.val, v.val] vec hvec_mem, hvec_le⟩
      · have hpD : (u, v) ∈ ps := Finset.mem_toList.mpr (by simp [D, hlt, huv2, huv3])
        exact ⟨[1, 1], hpair_rv (u, v) hpD, by simp⟩
    · change (ps.foldl (addEdge x1) x7).size ≤ x7.size + 2 * (x2.edgeFinset \ x3.edgeFinset).card + 1
      rw [hsize, hps_len]
      omega
  · have hfalse7 : ∀ f : Fin x1 → Bool, x7.eval (List.ofFn f) = false := by
      intro f
      unfold Circuit.eval
      have hlen : (x7.wires (List.ofFn f)).length ≤ x7.output := by
        rw [wires_len, List.length_ofFn]
        omega
      exact List.getD_eq_default _ _ hlen
    let C0 : Circuit := {gates := [{op := .or, inputs := []}], output := x1}
    have hout0 : C0.output < x1 + C0.gates.length := by simp [C0]
    have hmono0 : Monotone2 C0 := by
      intro g hg
      simp only [C0, List.mem_singleton] at hg
      subst hg
      exact ⟨Or.inr rfl, by simp⟩
    have heval0 : ∀ xs, xs.length = x1 → C0.eval xs = false := by
      intro xs hxs
      simp [C0, Circuit.eval, Circuit.wires, GateOp.eval, List.getD, hxs]
    obtain ⟨_, hmono, hsize, heval, _, hpair_rv⟩ :=
      foldl_addEdge_props ps C0 hout0 hmono0 hps_lt
    let C := ps.foldl (addEdge x1) C0
    have hx3_no : ∀ u v, ¬ x3.Adj u v := by
      intro u v huv
      have h1 := heval7 (fun i => decide (i = u ∨ i = v))
      rw [hfalse7] at h1
      have h2 := h1.symm
      rw [decide_eq_false_iff_not] at h2
      exact h2 ⟨u, v, huv, by simp, by simp⟩
    have heval_C : ∀ f : Fin x1 → Bool,
        C.eval (List.ofFn f) =
          Decidable.decide (∃ u v : Fin x1, x2.Adj u v ∧ f u = true ∧ f v = true) := by
      intro f
      rw [heval (List.ofFn f) (List.length_ofFn), heval0 _ (List.length_ofFn), Bool.false_or,
        hps_iff f, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨u, v, ⟨h2, _⟩, hu, hv⟩ => ⟨u, v, h2, hu, hv⟩,
             fun ⟨u, v, h2, hu, hv⟩ => ⟨u, v, ⟨h2, hx3_no u v⟩, hu, hv⟩⟩
    refine ⟨C, hmono, ?_, ?_, heval_C⟩
    · intro S hprime
      obtain ⟨u, v, hlt, huv2, rfl⟩ := prime_implicant_edge x2 C heval_C S hprime
      unfold readsAtMost
      rw [setList_pair u v hlt, List.any_eq_true]
      have hpD : (u, v) ∈ ps := Finset.mem_toList.mpr (by simp [D, hlt, huv2, hx3_no u v])
      exact ⟨[1, 1], hpair_rv (u, v) hpD, by simp⟩
    · have hC0size : C0.size = 1 := rfl
      rw [hsize, hC0size, hps_len]
      omega
