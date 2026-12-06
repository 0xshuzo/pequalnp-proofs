import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_2501_aux

open Finset PEqualNP.CircuitLowerBounds PEqualNP.SharedBlockCost PEqualNP.BicliqueBlockCost

private abbrev Program := List (ℕ × ℕ)

private def toGate (p : ℕ × ℕ) : Gate := ⟨.or, [p.1, p.2]⟩

private def valid (n : ℕ) (P : Program) : Prop :=
  ∀ j (hj : j < P.length), P[j].1 < n + j ∧ P[j].2 < n + j

private theorem valid_append {n : ℕ} {P : Program} {p : ℕ × ℕ} (ok : valid n P)
    (hp : p.1 < n + P.length ∧ p.2 < n + P.length) : valid n (P ++ [p]) := by
  intro j hj
  by_cases h : j < P.length
  · rw [List.getElem_append_left h]
    exact ok j h
  · have eq : j = P.length := by simp only [List.length_append, List.length_singleton] at hj; omega
    subst j
    simpa using hp

private theorem valid_prefix {n : ℕ} {P : Program} {p : ℕ × ℕ} (ok : valid n (P ++ [p])) :
    valid n P ∧ p.1 < n + P.length ∧ p.2 < n + P.length := by
  refine ⟨?_, ?_⟩
  · intro j hj
    have h := ok j (by simp; omega)
    rw [List.getElem_append_left hj] at h
    exact h
  · simpa using ok P.length (by simp)

private theorem valid_or (n : ℕ) (P : Program) (ok : valid n P) :
    IsOrCircuit n ⟨P.map toGate, 0⟩ := by
  intro j hj
  have hp : j < P.length := by simpa using hj
  have bound := ok j hp
  simp only [List.getElem_map, toGate, isOrOp, List.length_cons, List.length_nil, true_and,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  omega

private theorem from_or (n : ℕ) (C : Circuit) (ok : IsOrCircuit n C) :
    ∃ P : Program, valid n P ∧ P.map toGate = C.gates := by
  let P := C.gates.map fun g => (g.inputs.getD 0 0, g.inputs.getD 1 0)
  have hAt (j : ℕ) (hj : j < C.gates.length) :
      ∃ a b, C.gates[j].op = .or ∧ C.gates[j].inputs = [a, b] ∧ a < n + j ∧ b < n + j := by
    obtain ⟨op, arity, deps⟩ := ok j hj
    obtain ⟨a, b, eq⟩ := List.length_eq_two.mp arity
    have hOp : C.gates[j].op = .or := by
      cases e : C.gates[j].op <;> simp [isOrOp, e] at op ⊢
    exact ⟨a, b, hOp, eq, deps a (by simp [eq]), deps b (by simp [eq])⟩
  refine ⟨P, ?_, ?_⟩
  · intro j hj
    have h : j < C.gates.length := by simpa [P] using hj
    obtain ⟨a, b, _, eq, ha, hb⟩ := hAt j h
    simpa [P, eq, List.getD_cons_succ] using And.intro ha hb
  · apply List.ext_getElem
    · simp [P]
    · intro j _ hj
      obtain ⟨a, b, op, eq, _, _⟩ := hAt j hj
      simp only [P, List.getElem_map, toGate]
      rw [eq]
      cases h : C.gates[j]
      simp [h] at op eq
      simp [op, eq]

private def addSet {n : ℕ} (xs : List (Finset (Fin n))) (p : ℕ × ℕ) :
    List (Finset (Fin n)) :=
  xs ++ [xs.getD p.1 ∅ ∪ xs.getD p.2 ∅]

private def words (n : ℕ) (P : Program) : List (Finset (Fin n)) :=
  P.foldl addSet (List.ofFn fun j : Fin n => {j})

private def addValue (xs : List Bool) (p : ℕ × ℕ) : List Bool :=
  xs ++ [xs.getD p.1 false || xs.getD p.2 false]

private theorem words_size (n : ℕ) (P : Program) : (words n P).length = n + P.length := by
  induction P using List.reverseRecOn with
  | nil => simp [words]
  | append_singleton P p ih => simp [words, List.foldl_append, addSet] at ih ⊢; omega

private theorem words_append (n : ℕ) (P : Program) (p : ℕ × ℕ) :
    words n (P ++ [p]) = addSet (words n P) p := by simp [words, List.foldl_append]

private theorem wire_eval {n : ℕ} (P : Program) (x : Fin n → Bool) :
    Circuit.wires ⟨P.map toGate, 0⟩ (List.ofFn x) = P.foldl addValue (List.ofFn x) := by
  have same (g : ℕ × ℕ) (xs : List Bool) :
      xs ++ [(toGate g).op.eval ((toGate g).inputs.map fun i => xs.getD i false)] =
        addValue xs g := by simp [toGate, GateOp.eval, addValue]
  simp only [Circuit.wires, List.foldl_map, same]

private def anyOn {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) : Bool :=
  decide (∃ i ∈ S, x i = true)

private theorem any_empty {n : ℕ} (x : Fin n → Bool) : anyOn x ∅ = false := by simp [anyOn]

private theorem any_union {n : ℕ} (x : Fin n → Bool) (A B : Finset (Fin n)) :
    anyOn x (A ∪ B) = (anyOn x A || anyOn x B) := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyOn, Bool.or_eq_true_iff, decide_eq_true_eq, mem_union]
  constructor
  · rintro ⟨i, h | h, hi⟩
    · exact Or.inl ⟨i, h, hi⟩
    · exact Or.inr ⟨i, h, hi⟩
  · rintro (⟨i, hi, hx⟩ | ⟨i, hi, hx⟩)
    · exact ⟨i, Or.inl hi, hx⟩
    · exact ⟨i, Or.inr hi, hx⟩

private theorem fold_support {n : ℕ} (P : Program) (x : Fin n → Bool)
    (S : List (Finset (Fin n))) :
    (P.foldl addSet S).map (anyOn x) = P.foldl addValue (S.map (anyOn x)) := by
  induction P generalizing S with
  | nil => rfl
  | cons p P ih =>
    simp only [List.foldl_cons, ih]
    congr 1
    have get (i : ℕ) : (S.map (anyOn x)).getD i false = anyOn x (S.getD i ∅) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases S[i]? <;> simp [any_empty]
    simp only [addSet, addValue, List.map_append, List.map_cons, List.map_nil, get, any_union]

private theorem circuit_support (n : ℕ) (P : Program) (x : Fin n → Bool) :
    Circuit.wires ⟨P.map toGate, 0⟩ (List.ofFn x) = (words n P).map (anyOn x) := by
  rw [wire_eval, words, fold_support]
  have eq : (List.ofFn (fun i : Fin n => ({i} : Finset (Fin n)))).map (anyOn x) = List.ofFn x := by
    rw [List.map_ofFn]
    congr 1
    funext i
    cases h : x i <;> simp [anyOn, h]
  rw [eq]

private theorem computes_support {n : ℕ} (P : Program) {w : ℕ} {S : Finset (Fin n)}
    (hw : w < n + P.length) :
    ComputesOr n ⟨P.map toGate, 0⟩ w S ↔ (words n P).getD w ∅ = S := by
  have get (x : Fin n → Bool) :
      ((words n P).map (anyOn x)).getD w false = anyOn x ((words n P).getD w ∅) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (words n P)[w]? <;> simp [any_empty]
  constructor
  · intro h
    ext i
    have eq := h.2 (fun j => decide (j = i))
    rw [PEqualNP.BlindGate.wireValue, circuit_support, get] at eq
    simpa [anyOn, and_comm] using eq
  · intro hs
    refine ⟨by simpa using hw, fun x => ?_⟩
    rw [PEqualNP.BlindGate.wireValue, circuit_support, get, hs]
    simp [anyOn]

private def charge {n : ℕ} (U V : Finset (Fin n)) : Prop :=
  V ⊆ U ∧ 2 ≤ V.card

private instance {n : ℕ} (U V : Finset (Fin n)) : Decidable (charge U V) := by
  unfold charge
  infer_instance

private theorem count_inputs {n : ℕ} (W : Finset (Finset (Fin n)))
    (one : ∀ s ∈ W, s.card ≤ 1) : (W.biUnion id).card ≤ W.card := by
  exact (card_biUnion_le (t := id)).trans (by
    simpa using sum_le_sum (f := fun s : Finset (Fin n) => s.card) (g := fun _ => 1) one)

private theorem union_budget {n : ℕ} (U : Finset (Fin n)) (P : Program) (ok : valid n P)
    (W : Finset (Finset (Fin n))) (found : ∀ s ∈ W, s ∈ words n P)
    (inside : ∀ s ∈ W, s ⊆ U) :
    (W.biUnion id).card ≤ W.card + ((words n P).filter (charge U)).length := by
  classical
  induction P using List.reverseRecOn generalizing W with
  | nil =>
    refine (count_inputs W ?_).trans (Nat.le_add_right _ _)
    intro s hs
    have m := found s hs
    simp [words, List.mem_ofFn] at m
    obtain ⟨i, rfl⟩ := m
    simp
  | append_singleton P p ih =>
    obtain ⟨validP, ha, hb⟩ := valid_prefix ok
    let X := words n P
    let A := X.getD p.1 ∅
    let B := X.getD p.2 ∅
    let s := A ∪ B
    have hWords : words n (P ++ [p]) = X ++ [s] := words_append n P p
    have goOld (V : Finset (Finset (Fin n))) (hV : V ⊆ W)
        (hs : s ∉ V) : ∀ u ∈ V, u ∈ X := by
      intro u hu
      rcases List.mem_append.mp (hWords ▸ found u (hV hu)) with hx | hx
      · exact hx
      · exact False.elim (hs ((List.mem_singleton.mp hx) ▸ hu))
    by_cases hW : s ∈ W
    · by_cases hs : 2 ≤ s.card
      · let V := insert A (insert B (W.erase s))
        have haMem : A ∈ X := by
          have h : p.1 < X.length := by simpa [X, words_size] using ha
          dsimp only [A]
          rw [List.getD_eq_getElem _ _ h]
          exact List.getElem_mem _
        have hbMem : B ∈ X := by
          have h : p.2 < X.length := by simpa [X, words_size] using hb
          dsimp only [B]
          rw [List.getD_eq_getElem _ _ h]
          exact List.getElem_mem _
        have hV : ∀ u ∈ V, u ∈ X := by
          intro u hu
          rcases mem_insert.mp hu with rfl | hu
          · exact haMem
          rcases mem_insert.mp hu with rfl | hu
          · exact hbMem
          · exact goOld _ (erase_subset s W) (notMem_erase _ _) u hu
        have hIn : ∀ u ∈ V, u ⊆ U := by
          intro u hu
          rcases mem_insert.mp hu with rfl | hu
          · exact subset_union_left.trans (inside s hW)
          rcases mem_insert.mp hu with rfl | hu
          · exact subset_union_right.trans (inside s hW)
          · exact inside u (mem_of_mem_erase hu)
        have insertEq : (insert s (W.erase s)).biUnion id = W.biUnion id := by rw [insert_erase hW]
        have eq : V.biUnion id = W.biUnion id := by
          simpa only [V, s, biUnion_insert, id_eq, union_assoc] using insertEq
        have cV : V.card ≤ W.card + 1 := by
          have h1 := card_insert_le A (insert B (W.erase s))
          have h2 := card_insert_le B (W.erase s)
          rw [card_erase_of_mem hW] at h2
          change V.card ≤ _ at h1
          have hn := card_pos.mpr ⟨s, hW⟩
          omega
        have counted : charge U s := ⟨inside s hW, hs⟩
        rw [hWords, List.filter_append, List.filter_cons, List.filter_nil,
          ite_eq_left (decide_eq_true counted), List.length_append]
        have h := ih validP V hV hIn
        rw [eq] at h
        simp only [List.length_singleton]
        dsimp only [X] at *
        omega
      · let V := W.erase s
        have h := ih validP V (goOld V (erase_subset s W) (notMem_erase _ _))
          (fun u hu => inside u (mem_of_mem_erase hu))
        have eq : W.biUnion id = s ∪ V.biUnion id := by
          have hInsert : (insert s V).biUnion id = W.biUnion id := by
            dsimp only [V]
            rw [insert_erase hW]
          simpa only [biUnion_insert, id_eq] using hInsert.symm
        have small := card_union_le s (V.biUnion id)
        have hv : V.card = W.card - 1 := card_erase_of_mem hW
        have cW := card_pos.mpr ⟨s, hW⟩
        rw [eq, hWords, List.filter_append, List.length_append]
        dsimp only [X] at *
        omega
    · have h := ih validP W (goOld W subset_rfl hW) inside
      rw [hWords, List.filter_append, List.length_append]
      dsimp only [X] at *
      omega


private theorem words_keep (n : ℕ) (P Q : Program) (w : ℕ) (hw : w < n + P.length) :
    (words n (P ++ Q)).getD w ∅ = (words n P).getD w ∅ := by
  induction Q using List.reverseRecOn with
  | nil => simp
  | append_singleton Q p ih =>
    rw [← List.append_assoc, words_append, addSet]
    rw [List.getD_append _ _ _ _ (by rw [words_size, List.length_append]; omega)]
    exact ih

private theorem raw_word (n : ℕ) (P : Program) (i : Fin n) :
    (words n P).getD i.val ∅ = {i} := by
  have h := words_keep n [] P i.val (by simp)
  rw [List.nil_append] at h
  rw [h]
  dsimp [words]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem last_word (n : ℕ) (P : Program) (p : ℕ × ℕ) :
    (words n (P ++ [p])).getD (n + P.length) ∅ =
       (words n P).getD p.1 ∅ ∪ (words n P).getD p.2 ∅ := by
  rw [words_append, addSet, List.getD_append_right _ _ _ _ (by rw [words_size]),
    words_size, Nat.sub_self, List.getD_cons_zero]

private def chain (n : ℕ) : Program → ℕ → List (Fin n) → Program × ℕ
  | P, w, [] => (P, w)
  | P, w, i :: rest => chain n (P ++ [(w, i.val)]) (n + P.length) rest

private theorem chain_spec {n : ℕ} (P : Program) (w : ℕ) (L : List (Fin n))
    (ok : valid n P) (hw : w < n + P.length) :
    let Q := chain n P w L
    valid n Q.1 ∧ Q.1.length = P.length + L.length ∧ (∃ tail, Q.1 = P ++ tail) ∧
      Q.2 < n + Q.1.length ∧
      (words n Q.1).getD Q.2 ∅ = (words n P).getD w ∅ ∪ L.toFinset := by
  induction L generalizing P w with
  | nil => simpa [chain] using And.intro ok hw
  | cons i rest ih =>
    let Q := P ++ [(w, i.val)]
    let new := n + P.length
    have ie := i.isLt
    have okQ : valid n Q := valid_append ok ⟨hw, by omega⟩
    have len : Q.length = P.length + 1 := by simp [Q]
    have hnew : new < n + Q.length := by dsimp only [new]; omega
    obtain ⟨legal, hSize, ⟨tail, hPre⟩, ho, hWord⟩ := ih Q new okQ hnew
    simp only [chain]
    dsimp only [Q, new] at legal hSize hPre ho hWord
    refine ⟨legal, by rw [hSize, len, List.length_cons]; omega, ?_, ho, ?_⟩
    · exact ⟨(w, i.val) :: tail, by rw [hPre, List.append_assoc]; rfl⟩
    · rw [hWord, last_word, raw_word, List.toFinset_cons]
      ext x
      simp

private theorem schedule {n : ℕ} (W : Finset (Finset (Fin n))) (nonempty : ∀ S ∈ W, S.Nonempty) :
    ∃ P : Program, valid n P ∧ P.length ≤ ∑ S ∈ W, (S.card - 1) ∧
      ∀ S ∈ W, ∃ w < n + P.length, (words n P).getD w ∅ = S := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    refine ⟨[], ?_, ?_, ?_⟩
    · simp [valid]
    · simp
    · simp
  | @insert S W hSW ih =>
    obtain ⟨P, ok, limit, outputs⟩ := ih (fun U hU => nonempty U (mem_insert_of_mem hU))
    have hs : S.Nonempty := nonempty S (mem_insert_self _ _)
    have notNil : S.toList ≠ [] := by
      intro he
      have hn := card_pos.mpr hs
      have := S.length_toList
      rw [he] at this
      simp at this
      omega
    obtain ⟨i, rest, hList⟩ := List.exists_cons_of_ne_nil notNil
    have hlen : rest.length = S.card - 1 := by
      have h := S.length_toList
      rw [hList, List.length_cons] at h
      omega
    let Q := chain n P i.val rest
    obtain ⟨okQ, size, ⟨tail, appendProof⟩, out, val⟩ :=
      chain_spec P i.val rest ok (by have := i.isLt; omega)
    change Q.1.length = P.length + rest.length at size
    change Q.1 = P ++ tail at appendProof
    refine ⟨Q.1, okQ, ?_, ?_⟩
    · rw [size, hlen, sum_insert hSW]
      omega
    · intro U hU
      obtain h | h := mem_insert.mp hU
      · subst U
        refine ⟨Q.2, out, ?_⟩
        change (words n Q.1).getD Q.2 ∅ = _ at val
        rw [val, raw_word]
        simpa [List.toFinset_cons, singleton_union] using congrArg List.toFinset hList.symm
      · obtain ⟨w, hw, he⟩ := outputs U h
        refine ⟨w, by rw [size]; omega, ?_⟩
        rw [appendProof, words_keep n P tail w hw, he]

private theorem cost_upper {n : ℕ} (W : Finset (Finset (Fin n))) (hs : ∀ S ∈ W, S.Nonempty) :
    HasOrCost n W (∑ S ∈ W, (S.card - 1)) := by
  obtain ⟨P, ok, length, targets⟩ := schedule W hs
  refine ⟨⟨P.map toGate, 0⟩, ⟨valid_or n P ok, ?_⟩, by simpa using length⟩
  intro s hs
  obtain ⟨w, hw, eq⟩ := targets s hs
  exact ⟨w, by simpa using hw, (computes_support P hw).mpr eq⟩


private def nbr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Finset (Fin n) :=
  univ.filter (G.Adj v)

private theorem one_center {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hf : PEqualNP.TopForm.NoFourCycle G) (S : Finset (Fin n)) :
    ((univ : Finset (Fin n)).filter (fun v => charge (nbr G v) S)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra h
  have A := (mem_filter.mp ha).2
  have B := (mem_filter.mp hb).2
  have sub : S ⊆ (univ : Finset (Fin n)).filter (fun v => G.Adj a v ∧ G.Adj b v) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (A.1 hv)).2, (mem_filter.mp (B.1 hv)).2⟩
  have hsmall := (card_le_card sub).trans (hf a b h)
  have hbig := A.2
  omega

private theorem total_budget {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hf : PEqualNP.TopForm.NoFourCycle G) (P : Program) :
    (∑ v : Fin n, ((words n P).filter (charge (nbr G v))).length) ≤ P.length := by
  induction P using List.reverseRecOn with
  | nil =>
    have h (v : Fin n) : (words n ([] : Program)).filter (charge (nbr G v)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have hx' := hx
      simp [words, List.mem_ofFn] at hx'
      obtain ⟨i, rfl⟩ := hx'
      simp [charge]
    simp [h]
  | append_singleton P p ih =>
    let X := words n P
    let S := X.getD p.1 ∅ ∪ X.getD p.2 ∅
    have step (v : Fin n) : ((words n (P ++ [p])).filter (charge (nbr G v))).length =
        ((words n P).filter (charge (nbr G v))).length +
          (if charge (nbr G v) S then 1 else 0) := by
      rw [words_append, addSet, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
      by_cases h : charge (nbr G v) S <;> simp [X, S] at h ⊢ <;> simp [h]
    rw [sum_congr rfl (fun v _ => step v), sum_add_distrib, List.length_append, List.length_singleton]
    have eq : (∑ v : Fin n, if charge (nbr G v) S then (1 : ℕ) else 0) =
        ((univ : Finset (Fin n)).filter (fun v => charge (nbr G v) S)).card := by
      rw [← sum_filter]
      simp
    have h := one_center G hf S
    omega

private theorem block_star {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hf : PEqualNP.TopForm.NoFourCycle G) (B : Block n) (hb : IsBlock G B) :
    ∃ a : Fin n, ∃ L : Finset (Fin n), L.Nonempty ∧ L ⊆ nbr G a ∧
      (B = ({a}, L) ∨ B = (L, {a})) := by
  obtain ⟨A, L⟩ := B
  obtain ⟨_, ha, hL, cross⟩ := hb
  change A.Nonempty at ha
  change L.Nonempty at hL
  by_cases hA : A.card = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hA
    exact ⟨a, L, hL, fun v hv => mem_filter.mpr ⟨mem_univ _, cross a (by simp) v hv⟩,
      Or.inl rfl⟩
  · have big : 1 < A.card := by
      have := card_pos.mpr ha
      omega
    obtain ⟨a, haA, b, hbA, ne⟩ := one_lt_card.mp big
    have sub : L ⊆ (univ : Finset (Fin n)).filter (fun v => G.Adj a v ∧ G.Adj b v) :=
      fun v hv => mem_filter.mpr ⟨mem_univ _, cross a haA v hv, cross b hbA v hv⟩
    have small := (card_le_card sub).trans (hf a b ne)
    have size : L.card = 1 := by
      have := card_pos.mpr hL
      omega
    obtain ⟨a', rfl⟩ := card_eq_one.mp size
    exact ⟨a', A, ha, fun v hv => mem_filter.mpr ⟨mem_univ _, (cross v hv a' (by simp)).symm⟩,
      Or.inr rfl⟩


private theorem normalized_cover {n : ℕ} {B : Block n} {a u v : Fin n} {L : Finset (Fin n)}
    (hs : B = ({a}, L) ∨ B = (L, {a})) (covers : BlockCovers B u v) :
    (u = a ∧ v ∈ L) ∨ (v = a ∧ u ∈ L) := by
  rcases hs with h | h
  · simpa [h, BlockCovers] using covers
  · simpa [h, BlockCovers, and_comm, or_comm] using covers

private theorem lower_cost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hf : PEqualNP.TopForm.NoFourCycle G) {t : ℕ}
    (minimum : ∀ S, PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G S → t ≤ S.card)
    (F : Finset (Block n)) (covers : IsBlockCover G F) (k : ℕ) (cost : HasOrCost n (sides F) k) :
    G.edgeFinset.card + t ≤ k + F.card + F.card := by
  classical
  choose center leaves nonempty subset shape using
    (fun b : ↥F => block_star G hf b.val (covers.1 b.val b.property))
  let A := F.attach.image center
  let group (v : Fin n) := (F.attach.filter (fun p => center p = v)).image leaves
  let neighbors (v : Fin n) := (group v).biUnion id
  have oriented {u v : Fin n} (h : G.Adj u v) :
      ∃ p : ↥F, (u = center p ∧ v ∈ leaves p) ∨ (v = center p ∧ u ∈ leaves p) := by
    obtain ⟨p, hp, edge⟩ := covers.2 u v h
    exact ⟨⟨p, hp⟩, normalized_cover (shape ⟨p, hp⟩) edge⟩
  have ac : PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G A := by
    intro u v h
    obtain ⟨p, h | h⟩ := oriented h
    · exact Or.inl (mem_image.mpr ⟨p, mem_attach F p, h.1.symm⟩)
    · exact Or.inr (mem_image.mpr ⟨p, mem_attach F p, h.1.symm⟩)
  have tF : t ≤ F.card := (minimum A ac).trans (by dsimp [A]; exact card_image_le.trans (by simp))
  have neighbor_mem (p : ↥F) (v : Fin n) (hv : v ∈ leaves p) : v ∈ neighbors (center p) := by
    refine mem_biUnion.mpr ⟨leaves p, ?_, hv⟩
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_attach F p, rfl⟩, rfl⟩
  have edgeCount : G.edgeFinset.card ≤ ∑ v : Fin n, (neighbors v).card := by
    let K := (univ : Finset (Fin n)).sigma neighbors
    let marker (p : Σ _ : Fin n, Fin n) := s(p.1, p.2)
    have incl : G.edgeFinset ⊆ K.image marker := by
      intro e
      refine Sym2.inductionOn e fun u v he => ?_
      have edge : G.Adj u v := by simpa using he
      obtain ⟨p, h | h⟩ := oriented edge
      · exact mem_image.mpr ⟨⟨u, v⟩, mem_sigma.mpr ⟨mem_univ _, h.1 ▸ neighbor_mem p v h.2⟩, rfl⟩
      · exact mem_image.mpr ⟨⟨v, u⟩, mem_sigma.mpr ⟨mem_univ _, h.1 ▸ neighbor_mem p u h.2⟩,
          Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩
    exact (card_le_card incl).trans (card_image_le.trans (by dsimp only [K]; rw [card_sigma]))
  obtain ⟨C, validity, bound⟩ := cost
  obtain ⟨P, ok, gateEq⟩ := from_or n C validity.1
  have Pk : P.length ≤ k := by rw [← gateEq, List.length_map] at bound; exact bound
  have length_family (v : Fin n) :
      (neighbors v).card ≤ (group v).card + ((words n P).filter (charge (nbr G v))).length := by
    apply union_budget (nbr G v) P ok
    · intro S hs
      obtain ⟨p, _, rfl⟩ := mem_image.mp hs
      have hSide : leaves p ∈ sides F := by
        rw [sides]
        rcases shape p with h | h
        · exact mem_union_right _ (mem_image.mpr ⟨p.val, p.property, by rw [h]⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨p.val, p.property, by rw [h]⟩)
      obtain ⟨w, hw, hCompute⟩ := validity.2 (leaves p) hSide
      have hwP : w < n + P.length := by rw [← gateEq, List.length_map] at hw; exact hw
      have rel : ComputesOr n ⟨P.map toGate, 0⟩ w (leaves p) := by
        refine ⟨by simpa using hwP, fun x => ?_⟩
        simpa [PEqualNP.BlindGate.wireValue, Circuit.wires, gateEq] using hCompute.2 x
      have hget := (computes_support P hwP).mp rel
      have hw' : w < (words n P).length := by simpa [words_size] using hwP
      rw [← hget, List.getD_eq_getElem _ _ hw']
      exact List.getElem_mem _
    · intro S hs
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hs
      rw [← (mem_filter.mp hp).2]
      exact subset p
  have hGroup : (∑ v : Fin n, (group v).card) ≤ F.card := by
    calc
      _ ≤ ∑ v : Fin n, (F.attach.filter (fun p => center p = v)).card :=
        sum_le_sum (fun _ _ => card_image_le)
      _ = _ := by rw [sum_card_fiberwise_eq_card_filter]; simp
  have hAll := sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin n))) => length_family v)
  rw [sum_add_distrib] at hAll
  have hBound := total_budget G hf P
  omega


private theorem upper_cost {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (nonisolated : ∀ v : Fin n, ∃ u, G.Adj v u) (S : Finset (Fin n))
    (cover : PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G S) :
    HasSharedBlockCost G (G.edgeFinset.card + S.card - 1) := by
  classical
  let leaves (v : Fin n) := (univ : Finset (Fin n)).filter fun u =>
    G.Adj v u ∧ v ∈ S ∧ (u ∉ S ∨ v < u)
  let ctr := S.filter (fun v => (leaves v).Nonempty)
  let star (v : Fin n) : Block n := ({v}, leaves v)
  let F := ctr.image star
  have memL {u v : Fin n} : u ∈ leaves v ↔ G.Adj v u ∧ v ∈ S ∧ (u ∉ S ∨ v < u) := by
    simp [leaves]
  have inCtr {u v : Fin n} (h : u ∈ leaves v) : v ∈ ctr :=
    mem_filter.mpr ⟨(memL.mp h).2.1, ⟨u, h⟩⟩
  have vstar {u v : Fin n} (h : u ∈ leaves v) : star v ∈ F :=
    mem_image.mpr ⟨v, inCtr h, rfl⟩
  have hCover : IsBlockCover G F := by
    constructor
    · intro b hb
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      refine ⟨disjoint_left.mpr ?_, singleton_nonempty _, (mem_filter.mp hv).2, ?_⟩
      · intro u hu h
        have eq : u = v := mem_singleton.mp hu
        subst u
        exact (memL.mp h).1.ne rfl
      · intro u hu w hw
        have eq : u = v := mem_singleton.mp hu
        subst u
        exact (memL.mp hw).1
    · intro u v huv
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · rcases lt_or_gt_of_ne huv.ne with h | h
          · have hL := memL.mpr ⟨huv, hu, Or.inr h⟩
            exact ⟨star u, vstar hL, Or.inl ⟨mem_singleton_self _, hL⟩⟩
          · have hL := memL.mpr ⟨huv.symm, hv, Or.inr h⟩
            exact ⟨star v, vstar hL, Or.inr ⟨mem_singleton_self _, hL⟩⟩
        · have hL := memL.mpr ⟨huv, hu, Or.inl hv⟩
          exact ⟨star u, vstar hL, Or.inl ⟨mem_singleton_self _, hL⟩⟩
      · have hv := (cover u v huv).resolve_left hu
        have hL := memL.mpr ⟨huv.symm, hv, Or.inl hu⟩
        exact ⟨star v, vstar hL, Or.inr ⟨mem_singleton_self _, hL⟩⟩
  have Fpos : 0 < F.card := by
    obtain ⟨v, hv⟩ := nonisolated ⟨0, hn⟩
    obtain ⟨b, hb, _⟩ := hCover.2 _ _ hv
    exact card_pos.mpr ⟨b, hb⟩
  have fc : F.card ≤ ctr.card := card_image_le
  have ct : ctr.card ≤ S.card := card_filter_le _ _
  have edgeCount : (∑ v ∈ ctr, (leaves v).card) ≤ G.edgeFinset.card := by
    let K := ctr.sigma leaves
    let marker (p : Σ _ : Fin n, Fin n) := s(p.1, p.2)
    have h : K.card ≤ G.edgeFinset.card := by
      apply card_le_card_of_injOn marker
      · intro p hp
        have adj := (memL.mp (mem_sigma.mp hp).2).1
        simpa [marker] using adj
      · rintro ⟨a, b⟩ ha ⟨v, w⟩ hb e
        have ha' := memL.mp (mem_sigma.mp ha).2
        have hb' := memL.mp (mem_sigma.mp hb).2
        rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · have h := ha'.2.2.resolve_left (fun hn => hn hb'.2.1)
          have h' := hb'.2.2.resolve_left (fun hn => hn ha'.2.1)
          exact (lt_asymm h h').elim
    simpa [K, card_sigma] using h
  let singletons := ctr.image (fun v => ({v} : Finset (Fin n)))
  let larger := ctr.image leaves
  have sideEq : sides F = singletons ∪ larger := by
    simp [sides, F, star, singletons, larger, image_image, Function.comp_def]
  have nonempty (X : Finset (Fin n)) (hx : X ∈ sides F) : X.Nonempty := by
    rw [sideEq] at hx
    rcases mem_union.mp hx with hs | hl
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
      exact singleton_nonempty _
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hl
      exact (mem_filter.mp hu).2
  let measure (X : Finset (Fin n)) := X.card - 1
  let k := ∑ X ∈ sides F, measure X
  have noCost : (∑ X ∈ singletons, measure X) = 0 := by
    apply sum_eq_zero
    intro X hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    simp [measure]
  have leafCost : (∑ X ∈ larger, measure X) ≤ ∑ v ∈ ctr, measure (leaves v) :=
    sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have sideCost : k ≤ ∑ v ∈ ctr, measure (leaves v) := by
    have unionCost := sum_union_inter (s₁ := singletons) (s₂ := larger) (f := measure)
    rw [← sideEq, noCost, zero_add] at unionCost
    dsimp only [k]
    omega
  have addBack : (∑ v ∈ ctr, measure (leaves v)) + ctr.card = ∑ v ∈ ctr, (leaves v).card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    have pos := card_pos.mpr (mem_filter.mp hv).2
    dsimp only [measure]
    omega
  refine ⟨F, hCover, k, cost_upper (sides F) nonempty, ?_⟩
  omega

theorem main (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ)
    (hn : 0 < n) (hf : PEqualNP.TopForm.NoFourCycle G)
    (nonisolated : ∀ v : Fin n, ∃ u, G.Adj v u)
    (witness : ∃ S : Finset (Fin n), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G S ∧ S.card = t)
    (minimum : ∀ S : Finset (Fin n), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G S → t ≤ S.card) :
    sbc G + 1 = G.edgeFinset.card + t := by
  obtain ⟨S, cover, hSize⟩ := witness
  have top := upper_cost G hn nonisolated S cover
  rw [hSize] at top
  let costs := {c : ℕ | HasSharedBlockCost G c}
  have nonempty : costs.Nonempty := ⟨_, top⟩
  have up : sbc G ≤ G.edgeFinset.card + t - 1 := csInf_le (OrderBot.bddBelow costs) top
  have attained : HasSharedBlockCost G (sbc G) := csInf_mem nonempty
  obtain ⟨F, coverF, k, valid, limit⟩ := attained
  have low := lower_cost G hf minimum F coverF k valid
  obtain ⟨u, hu⟩ := nonisolated ⟨0, hn⟩
  obtain ⟨p, hp, _⟩ := coverF.2 _ _ hu
  have posF := card_pos.mpr ⟨p, hp⟩
  have edge : s(⟨0, hn⟩, u) ∈ G.edgeFinset := by simpa using hu
  have posE := card_pos.mpr ⟨_, edge⟩
  omega

end PEqualNP.Outside.L_meta_2501_aux

theorem PEqualNP.Outside.L_meta_2501 :
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ), 0 < n → PEqualNP.TopForm.NoFourCycle G → (∀ v : Fin n, ∃ u : Fin n, G.Adj v u) → (∃ S : Finset (Fin n), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G S ∧ S.card = t) → (∀ S2 : Finset (Fin n), PEqualNP.MetaComplexity.CoverPromise.IsVertexCover G S2 → t ≤ S2.card) → PEqualNP.SharedBlockCost.sbc G + 1 = G.edgeFinset.card + t := by
  exact PEqualNP.Outside.L_meta_2501_aux.main
