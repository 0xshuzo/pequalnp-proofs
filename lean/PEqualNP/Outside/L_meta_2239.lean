import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_2239

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.TopForm PEqualNP.ReadK PEqualNP.EdgeOwnership

section GenericFold

private def foldAppend {α β : Type*} (f : List α → β → α) (init : List α) (gs : List β) : List α :=
  gs.foldl (fun acc g => acc ++ [f acc g]) init

private lemma foldAppend_length {α β : Type*} (f : List α → β → α) (init : List α) (gs : List β) :
    (foldAppend f init gs).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [foldAppend]
  | cons g gs ih =>
    simp only [foldAppend, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private lemma foldAppend_append {α β : Type*} (f : List α → β → α) (init : List α)
    (gs1 gs2 : List β) :
    foldAppend f init (gs1 ++ gs2) = foldAppend f (foldAppend f init gs1) gs2 := by
  simp [foldAppend, List.foldl_append]

private lemma foldAppend_getD_lt {α β : Type*} (f : List α → β → α) (init : List α) (gs : List β)
    (i : ℕ) (d : α) (hi : i < init.length) :
    (foldAppend f init gs).getD i d = init.getD i d := by
  induction gs generalizing init with
  | nil => rfl
  | cons g gs ih =>
    simp only [foldAppend, List.foldl_cons] at ih ⊢
    have hi' : i < (init ++ [f init g]).length := by simp; omega
    rw [ih (init ++ [f init g]) hi']
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma foldAppend_take_getD {α β : Type*} (f : List α → β → α) (init : List α)
    (gs : List β) (k i : ℕ) (d : α) (hk : k ≤ gs.length) (hi : i < init.length + k) :
    (foldAppend f init gs).getD i d = (foldAppend f init (gs.take k)).getD i d := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  conv_lhs => rw [hsplit, foldAppend_append]
  apply foldAppend_getD_lt
  rw [foldAppend_length, List.length_take, Nat.min_eq_left hk]
  exact hi

private lemma foldAppend_getD_step {α β : Type*} (f : List α → β → α) (init : List α)
    (gs : List β) (j : ℕ) (d : α) (dβ : β) (hj : j < gs.length) :
    (foldAppend f init gs).getD (init.length + j) d =
      f (foldAppend f init (gs.take j)) (gs.getD j dβ) := by
  have h1 : gs.take (j + 1) = gs.take j ++ [gs.getD j dβ] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp [List.getD_eq_getElem?_getD, hj]
  have hlt : init.length + j < init.length + (j + 1) := by omega
  rw [foldAppend_take_getD f init gs (j + 1) (init.length + j) d hj hlt]
  rw [h1, foldAppend_append]
  have hstep : foldAppend f (foldAppend f init (gs.take j)) [gs.getD j dβ] =
      foldAppend f init (gs.take j) ++ [f (foldAppend f init (gs.take j)) (gs.getD j dβ)] := rfl
  rw [hstep]
  have hlen : (foldAppend f init (gs.take j)).length = init.length + j := by
    rw [foldAppend_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

private lemma circuit_wires_eq (C : Circuit) (x : List Bool) :
    C.wires x = foldAppend (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) x C.gates :=
  rfl

private lemma circuit_wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := by
  rw [circuit_wires_eq, foldAppend_length]

private lemma circuit_wires_getD_input (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false := by
  rw [circuit_wires_eq, foldAppend_getD_lt _ _ _ _ _ hi]

private lemma circuit_wires_getD_gate (n : ℕ) (C : Circuit) (hR : ReadsBack n C)
    (x : List Bool) (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (n + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  rw [circuit_wires_eq]
  have hst := foldAppend_getD_step
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
    x C.gates j false ⟨GateOp.or, []⟩ hj
  rw [hx] at hst
  rw [hst]
  change (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        (foldAppend (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
          x (C.gates.take j)).getD i false) =
    (gateAt C j).op.eval
      ((gateAt C j).inputs.map fun i =>
        (foldAppend (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
          x C.gates).getD i false)
  congr 1
  apply List.map_congr_left
  intro i hi
  have hlt : i < n + j := hR j hj i hi
  rw [foldAppend_take_getD _ _ _ j i false (Nat.le_of_lt hj) (by omega)]

private def rvStep (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) (g : Gate) : List (List ℕ) :=
  let ins := g.inputs.map fun i => R.getD i []
  match g.op with
  | GateOp.or => ins.foldl (fun acc A => A.foldl insertNew acc) []
  | GateOp.and => ins.foldl (andStep k) [S.map fun _ => 0]
  | _ => []

private lemma readVectors_eq (C : Circuit) (n : ℕ) (S : List ℕ) (k : ℕ) :
    readVectors C n S k = foldAppend (rvStep S k) ((List.range n).map (leafVectors S k)) C.gates :=
  rfl

private lemma readVectors_length (C : Circuit) (n : ℕ) (S : List ℕ) (k : ℕ) :
    (readVectors C n S k).length = n + C.gates.length := by
  rw [readVectors_eq, foldAppend_length]
  simp

private lemma readVectors_getD_input (C : Circuit) (n : ℕ) (S : List ℕ) (k i : ℕ) (hi : i < n) :
    (readVectors C n S k).getD i [] = leafVectors S k i := by
  rw [readVectors_eq, foldAppend_getD_lt _ _ _ _ _ (by simp [hi])]
  simp [List.getD_eq_getElem?_getD, hi]

private lemma readVectors_getD_gate (C : Circuit) (n : ℕ) (hR : ReadsBack n C)
    (S : List ℕ) (k j : ℕ) (hj : j < C.gates.length) :
    (readVectors C n S k).getD (n + j) [] =
      rvStep S k (readVectors C n S k) (gateAt C j) := by
  rw [readVectors_eq]
  have hlen : ((List.range n).map (leafVectors S k)).length = n := by simp
  have hst := foldAppend_getD_step (rvStep S k) ((List.range n).map (leafVectors S k))
    C.gates j [] ⟨GateOp.or, []⟩ hj
  rw [hlen] at hst
  rw [hst]
  change rvStep S k (foldAppend (rvStep S k) ((List.range n).map (leafVectors S k)) (C.gates.take j))
      (gateAt C j) =
    rvStep S k (foldAppend (rvStep S k) ((List.range n).map (leafVectors S k)) C.gates) (gateAt C j)
  have hmap :
      (gateAt C j).inputs.map (fun i =>
        (foldAppend (rvStep S k) ((List.range n).map (leafVectors S k)) (C.gates.take j)).getD i []) =
      (gateAt C j).inputs.map (fun i =>
        (foldAppend (rvStep S k) ((List.range n).map (leafVectors S k)) C.gates).getD i []) := by
    apply List.map_congr_left
    intro i hi
    have hlt : i < n + j := hR j hj i hi
    rw [foldAppend_take_getD _ _ _ j i [] (Nat.le_of_lt hj) (by omega)]
  have hcongr : ∀ R1 R2 : List (List (List ℕ)), ∀ g : Gate,
      g.inputs.map (fun i => R1.getD i []) = g.inputs.map (fun i => R2.getD i []) →
      rvStep S k R1 g = rvStep S k R2 g := by
    intro R1 R2 g hm
    unfold rvStep
    rw [hm]
  exact hcongr _ _ (gateAt C j) hmap

private lemma readVectors_getD_ge (C : Circuit) (n : ℕ) (S : List ℕ) (k w : ℕ)
    (hw : n + C.gates.length ≤ w) :
    (readVectors C n S k).getD w [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [readVectors_length]; exact hw)]
  rfl

end GenericFold

section ProjectivePlane

private lemma plane_point_deg {q N : ℕ} {I : Fin N → Fin N → Prop} [DecidableRel I]
    (hq : 2 ≤ q) (hN : N = q ^ 2 + q + 1)
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpair : ∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1)
    (p : Fin N) :
    (Finset.univ.filter (fun l => I p l)).card = q + 1 := by
  let S : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun x => x.1 ≠ p ∧ I p x.2 ∧ I x.1 x.2)
  have h1 : S.card = N - 1 := by
    have hbi : S = (Finset.univ.erase p).biUnion
        (fun p' => (Finset.univ.filter (fun l => I p l ∧ I p' l)).map
          ⟨fun l => (p', l), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨p', l⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase, Finset.mem_map]
      constructor
      · rintro ⟨hne, hpl, hp'l⟩
        exact ⟨p', ⟨hne, trivial⟩, l, ⟨hpl, hp'l⟩, rfl⟩
      · rintro ⟨a, ⟨hne, _⟩, l', ⟨hpl', hal'⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨hne, hpl', hal'⟩
    rw [hbi, Finset.card_biUnion]
    · have hsum : ∀ p' ∈ Finset.univ.erase p,
          ((Finset.univ.filter (fun l => I p l ∧ I p' l)).map
            ⟨fun l => (p', l), fun _ _ h => (Prod.mk.inj h).2⟩).card = 1 := by
        intro p' hp'
        rw [Finset.card_map]
        have hne : p ≠ p' := (Finset.mem_erase.mp hp').1.symm
        obtain ⟨l0, hl0, huniq⟩ := hpair p p' hne
        have heq : Finset.univ.filter (fun l => I p l ∧ I p' l) = {l0} := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => huniq l h, fun h => h ▸ hl0⟩
        rw [heq, Finset.card_singleton]
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  have h2 : S.card = (Finset.univ.filter (fun l => I p l)).card * q := by
    have hbi : S = (Finset.univ.filter (fun l => I p l)).biUnion
        (fun l => ((Finset.univ.filter (fun p' => I p' l)).erase p).map
          ⟨fun p' => (p', l), fun _ _ h => (Prod.mk.inj h).1⟩) := by
      ext ⟨p', l⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_erase]
      constructor
      · rintro ⟨hne, hpl, hp'l⟩
        exact ⟨l, hpl, p', ⟨hne, hp'l⟩, rfl⟩
      · rintro ⟨l', hl', p'', ⟨hne, hp''⟩, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨hne, hl', hp''⟩
    rw [hbi, Finset.card_biUnion]
    · have hsum : ∀ l ∈ Finset.univ.filter (fun l => I p l),
          (((Finset.univ.filter (fun p' => I p' l)).erase p).map
            ⟨fun p' => (p', l), fun _ _ h => (Prod.mk.inj h).1⟩).card = q := by
        intro l hl
        rw [Finset.card_map]
        have hmem : p ∈ Finset.univ.filter (fun p' => I p' l) := by
          simpa using hl
        rw [Finset.card_erase_of_mem hmem, hline l]
        omega
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
      exact hab (Prod.mk.inj h).2.symm
  have hN1 : N - 1 = (q + 1) * q := by
    rw [hN]
    ring_nf
    omega
  have hmul : (Finset.univ.filter (fun l => I p l)).card * q = (q + 1) * q := by
    rw [← h2, h1, hN1]
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

private lemma plane_edge_card {q N : ℕ} {I : Fin N → Fin N → Prop} [DecidableRel I]
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1) :
    (Finset.univ.filter (fun pl : Fin N × Fin N => I pl.1 pl.2)).card = N * (q + 1) := by
  have hbi : Finset.univ.filter (fun pl : Fin N × Fin N => I pl.1 pl.2) =
      Finset.univ.biUnion (fun l : Fin N =>
        (Finset.univ.filter (fun p => I p l)).map
          ⟨fun p => (p, l), fun _ _ h => (Prod.mk.inj h).1⟩) := by
    ext ⟨p, l⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · intro h; exact ⟨l, p, h, rfl⟩
    · rintro ⟨l', p', h', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact h'
  rw [hbi, Finset.card_biUnion]
  · simp [hline]
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
    exact hab (Prod.mk.inj h).2.symm

private def bipAdj {N : ℕ} (I : Fin N → Fin N → Prop) (u v : Fin (N + N)) : Prop :=
  (∃ p l : Fin N, u = Fin.castAdd N p ∧ v = Fin.natAdd N l ∧ I p l) ∨
  (∃ p l : Fin N, v = Fin.castAdd N p ∧ u = Fin.natAdd N l ∧ I p l)

private lemma castAdd_ne_natAdd {N : ℕ} (p l : Fin N) :
    Fin.castAdd N p ≠ Fin.natAdd N l := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private lemma bipAdj_c4_free {N : ℕ} {I : Fin N → Fin N → Prop}
    (hpair : ∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1)
    {u1 u2 v1 v2 : Fin (N + N)} (hu : u1 ≠ u2) (hv : v1 ≠ v2)
    (h11 : bipAdj I u1 v1) (h12 : bipAdj I u1 v2)
    (h21 : bipAdj I u2 v1) (h22 : bipAdj I u2 v2) : False := by
  rcases h11 with ⟨p1, l1, rfl, rfl, hp1l1⟩ | ⟨p1, l1, rfl, rfl, hp1l1⟩
  · rcases h12 with ⟨p1', l2, hp1', rfl, hp1l2⟩ | ⟨_, _, _, hbad, _⟩
    · have hp1eq : p1 = p1' := Fin.castAdd_injective N N hp1'
      subst hp1eq
      rcases h21 with ⟨p2, l1', rfl, hl1', hp2l1⟩ | ⟨_, _, hbad, _, _⟩
      · have hl1eq : l1 = l1' := Fin.natAdd_injective N N hl1'
        subst hl1eq
        rcases h22 with ⟨p2', l2', hp2', hl2', hp2l2⟩ | ⟨_, _, hbad, _, _⟩
        · have hp2eq : p2 = p2' := Fin.castAdd_injective N N hp2'
          have hl2eq : l2 = l2' := Fin.natAdd_injective N N hl2'
          subst hp2eq; subst hl2eq
          have hpne : p1 ≠ p2 := fun h => hu (congrArg (Fin.castAdd N) h)
          have hlne : l1 ≠ l2 := fun h => hv (congrArg (Fin.natAdd N) h)
          obtain ⟨l0, _, huniq⟩ := hpair p1 p2 hpne
          exact hlne ((huniq l1 ⟨hp1l1, hp2l1⟩).trans (huniq l2 ⟨hp1l2, hp2l2⟩).symm)
        · exact castAdd_ne_natAdd _ _ hbad.symm
      · exact castAdd_ne_natAdd _ _ hbad.symm
    · exact castAdd_ne_natAdd _ _ hbad
  · rcases h12 with ⟨_, _, hbad, _, _⟩ | ⟨p2, l1', rfl, hl1', hp2l1⟩
    · exact castAdd_ne_natAdd _ _ hbad.symm
    · have hl1eq : l1 = l1' := Fin.natAdd_injective N N hl1'
      subst hl1eq
      rcases h21 with ⟨_, _, _, hbad, _⟩ | ⟨p1', l2, hp1', rfl, hp1l2⟩
      · exact castAdd_ne_natAdd _ _ hbad
      · have hp1eq : p1 = p1' := Fin.castAdd_injective N N hp1'
        subst hp1eq
        rcases h22 with ⟨_, _, hbad, _, _⟩ | ⟨p2', l2', hp2', hl2', hp2l2⟩
        · exact castAdd_ne_natAdd _ _ hbad.symm
        · have hp2eq : p2 = p2' := Fin.castAdd_injective N N hp2'
          have hl2eq : l2 = l2' := Fin.natAdd_injective N N hl2'
          subst hp2eq; subst hl2eq
          have hpne : p1 ≠ p2 := fun h => hv (congrArg (Fin.castAdd N) h)
          have hlne : l1 ≠ l2 := fun h => hu (congrArg (Fin.natAdd N) h)
          obtain ⟨l0, _, huniq⟩ := hpair p1 p2 hpne
          exact hlne ((huniq l1 ⟨hp1l1, hp2l1⟩).trans (huniq l2 ⟨hp1l2, hp2l2⟩).symm)

private lemma plane_cover_ge {q N : ℕ} {I : Fin N → Fin N → Prop} [DecidableRel I]
    (hq : 2 ≤ q) (hN : N = q ^ 2 + q + 1)
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpair : ∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1)
    (T : Finset (Fin (N + N)))
    (hcov : ∀ p l : Fin N, I p l → Fin.castAdd N p ∈ T ∨ Fin.natAdd N l ∈ T) :
    N ≤ T.card := by
  let E : Finset (Fin N × Fin N) := Finset.univ.filter (fun pl => I pl.1 pl.2)
  let inc (v : Fin (N + N)) : Finset (Fin N × Fin N) :=
    E.filter (fun pl => Fin.castAdd N pl.1 = v ∨ Fin.natAdd N pl.2 = v)
  have hsub : E ⊆ T.biUnion inc := by
    intro pl hpl
    simp only [Finset.mem_biUnion, inc, Finset.mem_filter]
    have hI : I pl.1 pl.2 := (Finset.mem_filter.mp hpl).2
    rcases hcov pl.1 pl.2 hI with hp | hl
    · exact ⟨Fin.castAdd N pl.1, hp, hpl, Or.inl rfl⟩
    · exact ⟨Fin.natAdd N pl.2, hl, hpl, Or.inr rfl⟩
  have hinc : ∀ v : Fin (N + N), (inc v).card = q + 1 := by
    intro v
    by_cases hv : v.val < N
    · let p : Fin N := ⟨v.val, hv⟩
      have hvp : v = Fin.castAdd N p := by ext; rfl
      rw [hvp]
      have heq : inc (Fin.castAdd N p) =
          (Finset.univ.filter (fun l => I p l)).map
            ⟨fun l => (p, l), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨p', l'⟩
        simp only [inc, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨hI, hp' | hbad⟩
          · have : p' = p := Fin.castAdd_injective N N hp'
            subst this
            exact ⟨l', hI, rfl⟩
          · exact False.elim (castAdd_ne_natAdd p l' hbad.symm)
        · rintro ⟨l, hI, h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨hI, Or.inl rfl⟩
      rw [heq, Finset.card_map]
      exact plane_point_deg hq hN hline hpair p
    · let l : Fin N := ⟨v.val - N, by omega⟩
      have hvl : v = Fin.natAdd N l := by ext; simp [l]; omega
      rw [hvl]
      have heq : inc (Fin.natAdd N l) =
          (Finset.univ.filter (fun p => I p l)).map
            ⟨fun p => (p, l), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        ext ⟨p', l'⟩
        simp only [inc, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨hI, hbad | hl'⟩
          · exact False.elim (castAdd_ne_natAdd p' l hbad)
          · have : l' = l := Fin.natAdd_injective N N hl'
            subst this
            exact ⟨p', hI, rfl⟩
        · rintro ⟨p, hI, h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨hI, Or.inr rfl⟩
      rw [heq, Finset.card_map]
      exact hline l
  have hle : N * (q + 1) ≤ T.card * (q + 1) := by
    calc N * (q + 1) = E.card := (plane_edge_card hline).symm
      _ ≤ (T.biUnion inc).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ T, (inc v).card := Finset.card_biUnion_le
      _ = ∑ _v ∈ T, (q + 1) := Finset.sum_congr rfl (fun v _ => hinc v)
      _ = T.card * (q + 1) := by rw [Finset.sum_const, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_right hle (by omega)

end ProjectivePlane

section OrPathAndReadK

private def OrStep (n : ℕ) (C : Circuit) (w1 w2 : ℕ) : Prop :=
  ∃ j < C.gates.length, w1 = n + j ∧ (gateAt C j).op = GateOp.or ∧ w2 ∈ (gateAt C j).inputs

private def OrPath (n : ℕ) (C : Circuit) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (OrStep n C)

private lemma orPath_eval (n : ℕ) (C : Circuit) (hR : ReadsBack n C)
    (x : List Bool) (hx : x.length = n) {w1 w2 : ℕ} (hp : OrPath n C w1 w2) :
    (C.wires x).getD w2 false = true → (C.wires x).getD w1 false = true := by
  induction hp with
  | refl => exact id
  | tail _ hstep ih =>
    intro h
    apply ih
    rcases hstep with ⟨j, hj, rfl, hop, hmem⟩
    rw [circuit_wires_getD_gate n C hR x hx j hj, hop]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    exact ⟨_, ⟨_, hmem, rfl⟩, h⟩

private lemma orPath_ne_step (n : ℕ) (C : Circuit) {w1 w2 : ℕ}
    (hp : OrPath n C w1 w2) (hne : w1 ≠ w2) :
    ∃ g < C.gates.length, (gateAt C g).op = GateOp.or ∧
      OrPath n C w1 (n + g) ∧ w2 ∈ (gateAt C g).inputs := by
  rcases Relation.ReflTransGen.cases_tail hp with heq | ⟨u, h1u, g, hg, rfl, hop, hmem⟩
  · exact False.elim (hne heq.symm)
  · exact ⟨g, hg, hop, h1u, hmem⟩

private lemma orPath_input_eq (n : ℕ) (C : Circuit) {i w : ℕ} (hi : i < n)
    (hp : OrPath n C i w) : w = i := by
  rcases Relation.ReflTransGen.cases_head hp with heq | ⟨_, ⟨j, _, hbad, _, _⟩, _⟩
  · exact heq.symm
  · omega

private lemma orPath_non_or_eq (n : ℕ) (C : Circuit) {j w : ℕ}
    (hop : (gateAt C j).op ≠ GateOp.or) (hp : OrPath n C (n + j) w) : w = n + j := by
  rcases Relation.ReflTransGen.cases_head hp with heq | ⟨_, ⟨j', _, heq, hop', _⟩, _⟩
  · exact heq.symm
  · have : j = j' := by omega
    subst this
    exact False.elim (hop hop')

private lemma orPath_or_iff (n : ℕ) (C : Circuit) {j w : ℕ} (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) (hne : w ≠ n + j) :
    OrPath n C (n + j) w ↔ ∃ u ∈ (gateAt C j).inputs, OrPath n C u w := by
  constructor
  · intro hp
    rcases Relation.ReflTransGen.cases_head hp with heq | ⟨u, ⟨j', _, heq, _, hu⟩, hrest⟩
    · exact False.elim (hne heq.symm)
    · have : j = j' := by omega
      subst this
      exact ⟨u, hu, hrest⟩
  · rintro ⟨u, hu, hrest⟩
    exact Relation.ReflTransGen.head ⟨j, hj, rfl, hop, hu⟩ hrest

private lemma mem_insertNew (A : List (List ℕ)) (v x : List ℕ) :
    x ∈ insertNew A v ↔ x ∈ A ∨ x = v := by
  unfold insertNew
  split_ifs with hv
  · constructor
    · intro h; exact Or.inl h
    · rintro (h | rfl); exact h; exact hv
  · simp

private lemma mem_foldl_insertNew (l acc : List (List ℕ)) (x : List ℕ) :
    x ∈ l.foldl insertNew acc ↔ x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, mem_insertNew, List.mem_cons]
    tauto

private lemma mem_andStep (k : ℕ) (A B : List (List ℕ)) (x : List ℕ) :
    x ∈ andStep k A B ↔ ∃ u ∈ A, ∃ v ∈ B, x = capAdd k u v := by
  unfold andStep
  rw [mem_foldl_insertNew]
  simp only [List.not_mem_nil, false_or, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩

private lemma rvStep_or_mem (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) (g : Gate)
    (hop : g.op = GateOp.or) (w0 w1 : ℕ) (hins : g.inputs = [w0, w1]) (v : List ℕ) :
    v ∈ rvStep S k R g ↔ v ∈ R.getD w0 [] ∨ v ∈ R.getD w1 [] := by
  simp only [rvStep, hop, hins, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    mem_foldl_insertNew, List.not_mem_nil, false_or]

private lemma rvStep_and_mem (S : List ℕ) (k : ℕ) (R : List (List (List ℕ))) (g : Gate)
    (hop : g.op = GateOp.and) (w0 w1 : ℕ) (hins : g.inputs = [w0, w1]) (v : List ℕ) :
    v ∈ rvStep S k R g ↔
      ∃ x ∈ R.getD w0 [], ∃ y ∈ R.getD w1 [],
        v = capAdd k (capAdd k (S.map fun _ => 0) x) y := by
  simp only [rvStep, hop, hins, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
    mem_andStep]
  constructor
  · rintro ⟨u, ⟨z, hz, x, hx, rfl⟩, y, hy, rfl⟩
    simp only [List.mem_singleton] at hz
    subst hz
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨capAdd k (S.map fun _ => 0) x, ⟨S.map fun _ => 0, by simp, x, hx, rfl⟩, y, hy, rfl⟩

private lemma readVectors_pair_inv (n : ℕ) (C : Circuit) (hAO : IsAO2 n C)
    (a b : ℕ) (hab : a < b) (hbn : b < n) :
    ∀ w : ℕ, ∀ v ∈ (readVectors C n [a, b] 1).getD w [],
      (∃ c0 c1 : ℕ, v = [c0, c1] ∧ c0 ≤ 2 ∧ c1 ≤ 2 ∧ 1 ≤ c0 + c1) ∧
      (v = [1, 0] → OrPath n C w a) ∧
      (v = [0, 1] → OrPath n C w b) ∧
      (v = [1, 1] → ∃ g < C.gates.length, OrPath n C w (n + g) ∧
        (gateAt C g).op = GateOp.and ∧
        ((OrPath n C (opnd C g 0) a ∧ OrPath n C (opnd C g 1) b) ∨
         (OrPath n C (opnd C g 0) b ∧ OrPath n C (opnd C g 1) a))) := by
  rcases hAO with ⟨hAndOr, hR, hLen2⟩
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro v hv
    by_cases hwn : w < n
    · rw [readVectors_getD_input C n [a, b] 1 w hwn] at hv
      unfold leafVectors at hv
      split_ifs at hv with hmem
      · simp only [List.mem_singleton, List.map_cons, List.map_nil] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · have hne : b ≠ w := Nat.ne_of_gt hab
          simp only [hne, ite_true, ite_false] at hv
          subst hv
          refine ⟨⟨1, 0, rfl, by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
          · intro _; exact Relation.ReflTransGen.refl
          · intro h; simp at h
          · intro h; simp at h
        · have hne : a ≠ w := Nat.ne_of_lt hab
          simp only [hne, ite_false, ite_true] at hv
          subst hv
          refine ⟨⟨0, 1, rfl, by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
          · intro h; simp at h
          · intro _; exact Relation.ReflTransGen.refl
          · intro h; simp at h
      · simp at hv
    · by_cases hwlt : w < n + C.gates.length
      · let j := w - n
        have hj : j < C.gates.length := by omega
        have hwj : w = n + j := by omega
        rw [hwj] at hv ⊢
        rw [readVectors_getD_gate C n hR [a, b] 1 j hj] at hv
        have hgmem : gateAt C j ∈ C.gates := by
          unfold gateAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          exact List.getElem_mem hj
        have hlen : (gateAt C j).inputs.length = 2 := hLen2 (gateAt C j) hgmem
        rcases List.length_eq_two.mp hlen with ⟨w0, w1, hins⟩
        have hw0 : w0 < n + j := hR j hj w0 (by rw [hins]; simp)
        have hw1 : w1 < n + j := hR j hj w1 (by rw [hins]; simp)
        rcases hAndOr (gateAt C j) hgmem with hop | hop
        · rw [rvStep_and_mem [a, b] 1 _ (gateAt C j) hop w0 w1 hins v] at hv
          rcases hv with ⟨x, hx, y, hy, rfl⟩
          have ihx := ih w0 (by omega) x hx
          have ihy := ih w1 (by omega) y hy
          rcases ihx.1 with ⟨x0, x1, rfl, hx0, hx1, hxsum⟩
          rcases ihy.1 with ⟨y0, y1, rfl, hy0, hy1, hysum⟩
          have hcap : capAdd 1 (capAdd 1 ([a, b].map fun _ => 0) [x0, x1]) [y0, y1] =
              [min (x0 + y0) 2, min (x1 + y1) 2] := by
            simp only [capAdd, List.map_cons, List.map_nil, List.zipWith_cons_cons,
              List.zipWith_nil_left, Nat.zero_add]
            have h1 : min x0 2 = x0 := Nat.min_eq_left hx0
            have h2 : min x1 2 = x1 := Nat.min_eq_left hx1
            rw [h1, h2]
          rw [hcap]
          refine ⟨⟨min (x0 + y0) 2, min (x1 + y1) 2, rfl, Nat.min_le_right _ _,
            Nat.min_le_right _ _, by omega⟩, ?_, ?_, ?_⟩
          · intro h
            simp only [List.cons.injEq, and_true] at h
            omega
          · intro h
            simp only [List.cons.injEq, and_true] at h
            omega
          · intro h
            simp only [List.cons.injEq, and_true] at h
            have hsum0 : x0 + y0 = 1 := by omega
            have hsum1 : x1 + y1 = 1 := by omega
            refine ⟨j, hj, Relation.ReflTransGen.refl, hop, ?_⟩
            have hop0 : opnd C j 0 = w0 := by simp [opnd, hins]
            have hop1 : opnd C j 1 = w1 := by simp [opnd, hins]
            rw [hop0, hop1]
            by_cases hx01 : x0 = 1
            · have hx10 : x1 = 0 := by omega
              have hy00 : y0 = 0 := by omega
              have hy11 : y1 = 1 := by omega
              subst hx01; subst hx10; subst hy00; subst hy11
              exact Or.inl ⟨ihx.2.1 rfl, ihy.2.2.1 rfl⟩
            · have hx00 : x0 = 0 := by omega
              have hx11 : x1 = 1 := by omega
              have hy01 : y0 = 1 := by omega
              have hy10 : y1 = 0 := by omega
              subst hx00; subst hx11; subst hy01; subst hy10
              exact Or.inr ⟨ihx.2.2.1 rfl, ihy.2.1 rfl⟩
        · rw [rvStep_or_mem [a, b] 1 _ (gateAt C j) hop w0 w1 hins v] at hv
          rcases hv with hx | hy
          · have ihx := ih w0 (by omega) v hx
            have hst : OrStep n C (n + j) w0 := ⟨j, hj, rfl, hop, by rw [hins]; simp⟩
            refine ⟨ihx.1, fun h => Relation.ReflTransGen.head hst (ihx.2.1 h),
              fun h => Relation.ReflTransGen.head hst (ihx.2.2.1 h), ?_⟩
            intro h
            rcases ihx.2.2.2 h with ⟨g, hg, hp, hgap, hside⟩
            exact ⟨g, hg, Relation.ReflTransGen.head hst hp, hgap, hside⟩
          · have ihy := ih w1 (by omega) v hy
            have hst : OrStep n C (n + j) w1 := ⟨j, hj, rfl, hop, by rw [hins]; simp⟩
            refine ⟨ihy.1, fun h => Relation.ReflTransGen.head hst (ihy.2.1 h),
              fun h => Relation.ReflTransGen.head hst (ihy.2.2.1 h), ?_⟩
            intro h
            rcases ihy.2.2.2 h with ⟨g, hg, hp, hgap, hside⟩
            exact ⟨g, hg, Relation.ReflTransGen.head hst hp, hgap, hside⟩
      · rw [readVectors_getD_ge C n [a, b] 1 w (by omega)] at hv
        simp at hv

private lemma setList_pair {n : ℕ} (u v : Fin n) (huv : u.val < v.val) :
    setList ({u, v} : Finset (Fin n)) = [u.val, v.val] := by
  unfold setList
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hfilt : ((List.finRange n).filter (fun i => decide (i ∈ ({u, v} : Finset (Fin n))))) =
      [u, v] := by
    have hsorted : ((List.finRange n).filter
        (fun i => decide (i ∈ ({u, v} : Finset (Fin n))))).Pairwise (· < ·) :=
      List.Pairwise.filter _ (List.pairwise_lt_finRange n)
    have hmem : ∀ i : Fin n,
        i ∈ (List.finRange n).filter (fun i => decide (i ∈ ({u, v} : Finset (Fin n)))) ↔
          i = u ∨ i = v := by
      intro i
      simp [Finset.mem_insert, Finset.mem_singleton]
    have hlen : ((List.finRange n).filter
        (fun i => decide (i ∈ ({u, v} : Finset (Fin n))))).length = 2 := by
      have hnd := List.Nodup.filter (fun i => decide (i ∈ ({u, v} : Finset (Fin n)))) hnodup
      have hto : ((List.finRange n).filter
          (fun i => decide (i ∈ ({u, v} : Finset (Fin n))))).toFinset = {u, v} := by
        ext i; simp
      rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_pair (fun h => by omega)]
    rcases List.length_eq_two.mp hlen with ⟨x, y, hxy⟩
    rw [hxy] at hsorted hmem
    have hlt : x < y := by
      rw [List.pairwise_cons] at hsorted
      exact hsorted.1 y (by simp)
    have hx : x = u ∨ x = v := (hmem x).mp (by simp)
    have hy : y = u ∨ y = v := (hmem y).mp (by simp)
    have hux : x = u := by
      rcases hx with rfl | rfl
      · rfl
      · rcases hy with rfl | rfl
        · exact False.elim (Nat.not_lt_of_gt huv hlt)
        · exact False.elim (lt_irrefl _ hlt)
    have hvy : y = v := by
      subst hux
      rcases hy with rfl | rfl
      · exact False.elim (lt_irrefl _ hlt)
      · rfl
    subst hux; subst hvy
    exact hxy
  rw [hfilt]
  rfl

private lemma isPrimeImplicant_edge {N : ℕ} {I : Fin N → Fin N → Prop} [DecidableRel I]
    (C : Circuit)
    (hfun : ∀ z : Fin (N + N) → Bool,
      circuitFun (N + N) C z =
        decide (∃ p l : Fin N, I p l ∧ z (Fin.castAdd N p) = true ∧ z (Fin.natAdd N l) = true))
    (p l : Fin N) (hI : I p l) :
    IsPrimeImplicant (N + N) C {Fin.castAdd N p, Fin.natAdd N l} := by
  constructor
  · rw [hfun, decide_eq_true_iff]
    exact ⟨p, l, hI, by simp [setInput], by simp [setInput]⟩
  · intro T hT
    rw [Finset.mem_ssubsets] at hT
    rw [hfun, decide_eq_false_iff_not]
    rintro ⟨p', l', _, hp', hl'⟩
    simp only [setInput, decide_eq_true_eq] at hp' hl'
    have hp_in := hT.1 hp'
    have hl_in := hT.1 hl'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hl_in
    have hp_eq : p' = p := by
      rcases hp_in with h | h
      · exact Fin.castAdd_injective N N h
      · exact False.elim (castAdd_ne_natAdd p' l h)
    have hl_eq : l' = l := by
      rcases hl_in with h | h
      · exact False.elim (castAdd_ne_natAdd p l' h.symm)
      · exact Fin.natAdd_injective N N h
    subst hp_eq; subst hl_eq
    apply hT.2
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp'
    · exact hl'

end OrPathAndReadK

section LowerBound

open Classical in
private noncomputable def orInSet (n : ℕ) (C : Circuit) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => OrPath n C w i.val)

open Classical in
private lemma orInSet_input (n : ℕ) (C : Circuit) (i : Fin n) :
    orInSet n C i.val = {i} := by
  ext x
  simp only [orInSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hp
    exact Fin.ext (orPath_input_eq n C i.isLt hp)
  · rintro rfl
    exact Relation.ReflTransGen.refl

open Classical in
private lemma orInSet_or_gate (n : ℕ) (C : Circuit) (j : ℕ) (hj : j < C.gates.length)
    (hop : (gateAt C j).op = GateOp.or) (w0 w1 : ℕ) (hins : (gateAt C j).inputs = [w0, w1]) :
    orInSet n C (n + j) = orInSet n C w0 ∪ orInSet n C w1 := by
  ext x
  simp only [orInSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : x.val ≠ n + j := by omega
  rw [orPath_or_iff n C hj hop hne, hins]
  simp

open Classical in
private lemma orInSet_non_or (n : ℕ) (C : Circuit) (j : ℕ) (hop : (gateAt C j).op ≠ GateOp.or) :
    orInSet n C (n + j) = ∅ := by
  ext x
  simp only [orInSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hp
  have heq := orPath_non_or_eq n C hop hp
  omega

open Classical in
private lemma orInSet_ge (n : ℕ) (C : Circuit) (w : ℕ) (hw : n + C.gates.length ≤ w) :
    orInSet n C w = ∅ := by
  ext x
  simp only [orInSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hp
  rcases Relation.ReflTransGen.cases_head hp with heq | ⟨_, ⟨j, hj, heq, _, _⟩, _⟩
  · omega
  · omega

open Classical in
private lemma or_expand_bound (n : ℕ) (C : Circuit) (hAO : IsAO2 n C)
    (Roots : Finset ℕ) (O : Finset ℕ)
    (hO : ∀ g < C.gates.length, (gateAt C g).op = GateOp.or →
      2 ≤ (orInSet n C (n + g)).card → (∃ r ∈ Roots, OrPath n C r (n + g)) → g ∈ O) :
    ∀ m : ℕ, ∀ W : Finset ℕ,
      (∀ w ∈ W, w < n + m) →
      (∀ w ∈ W, ∃ r ∈ Roots, OrPath n C r w) →
      (W.biUnion (orInSet n C)).card ≤ W.card + (O.filter (fun g => g < m)).card := by
  rcases hAO with ⟨_, hR, hLen2⟩
  intro m
  induction m with
  | zero =>
    intro W hlt _
    have hcard1 : ∀ w ∈ W, (orInSet n C w).card ≤ 1 := by
      intro w hw
      have hwn : w < n := by simpa using hlt w hw
      rw [orInSet_input n C ⟨w, hwn⟩, Finset.card_singleton]
    calc (W.biUnion (orInSet n C)).card
        ≤ ∑ w ∈ W, (orInSet n C w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ W, 1 := Finset.sum_le_sum hcard1
      _ = W.card := by simp
      _ ≤ W.card + (O.filter (fun g => g < 0)).card := Nat.le_add_right _ _
  | succ m ih =>
    intro W hlt hreach
    by_cases hmem : n + m ∈ W
    · let W' := W.erase (n + m)
      have hW'lt : ∀ w ∈ W', w < n + m := by
        intro w hw
        have hwW := Finset.mem_of_mem_erase hw
        have hne := Finset.ne_of_mem_erase hw
        have := hlt w hwW
        omega
      have hW'reach : ∀ w ∈ W', ∃ r ∈ Roots, OrPath n C r w :=
        fun w hw => hreach w (Finset.mem_of_mem_erase hw)
      have hW'card : W'.card + 1 = W.card := Finset.card_erase_add_one hmem
      have hOmono : (O.filter (fun g => g < m)).card ≤ (O.filter (fun g => g < m + 1)).card :=
        Finset.card_le_card (fun g hg => by
          simp only [Finset.mem_filter] at hg ⊢; exact ⟨hg.1, Nat.lt_succ_of_lt hg.2⟩)
      by_cases hm_lt : m < C.gates.length
      · by_cases hop : (gateAt C m).op = GateOp.or
        · have hgmem : gateAt C m ∈ C.gates := by
            unfold gateAt
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]
            exact List.getElem_mem hm_lt
          rcases List.length_eq_two.mp (hLen2 (gateAt C m) hgmem) with ⟨w0, w1, hins⟩
          have hw0lt : w0 < n + m := hR m hm_lt w0 (by rw [hins]; simp)
          have hw1lt : w1 < n + m := hR m hm_lt w1 (by rw [hins]; simp)
          have hor_eq := orInSet_or_gate n C m hm_lt hop w0 w1 hins
          rcases hreach (n + m) hmem with ⟨r0, hr0, hpr0⟩
          have hreach0 : ∃ r ∈ Roots, OrPath n C r w0 :=
            ⟨r0, hr0, Relation.ReflTransGen.tail hpr0 ⟨m, hm_lt, rfl, hop, by rw [hins]; simp⟩⟩
          have hreach1 : ∃ r ∈ Roots, OrPath n C r w1 :=
            ⟨r0, hr0, Relation.ReflTransGen.tail hpr0 ⟨m, hm_lt, rfl, hop, by rw [hins]; simp⟩⟩
          by_cases hcard2 : 2 ≤ (orInSet n C (n + m)).card
          · have hmO : m ∈ O := hO m hm_lt hop hcard2 ⟨r0, hr0, hpr0⟩
            have hOstep : O.filter (fun g => g < m + 1) = insert m (O.filter (fun g => g < m)) := by
              ext g
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hgO, hglt⟩
                by_cases hgm : g = m
                · exact Or.inl hgm
                · exact Or.inr ⟨hgO, by omega⟩
              · rintro (rfl | ⟨hgO, hglt⟩)
                · exact ⟨hmO, by omega⟩
                · exact ⟨hgO, by omega⟩
            have hmnot : m ∉ O.filter (fun g => g < m) := by simp
            have hOcard : (O.filter (fun g => g < m + 1)).card =
                (O.filter (fun g => g < m)).card + 1 := by
              rw [hOstep, Finset.card_insert_of_notMem hmnot]
            let W'' := insert w0 (insert w1 W')
            have hW''lt : ∀ w ∈ W'', w < n + m := by
              intro w hw
              simp only [W'', Finset.mem_insert] at hw
              rcases hw with rfl | rfl | hw'
              · exact hw0lt
              · exact hw1lt
              · exact hW'lt w hw'
            have hW''reach : ∀ w ∈ W'', ∃ r ∈ Roots, OrPath n C r w := by
              intro w hw
              simp only [W'', Finset.mem_insert] at hw
              rcases hw with rfl | rfl | hw'
              · exact hreach0
              · exact hreach1
              · exact hW'reach w hw'
            have hUsub : W.biUnion (orInSet n C) ⊆ W''.biUnion (orInSet n C) := by
              intro x hx
              rw [Finset.mem_biUnion] at hx ⊢
              rcases hx with ⟨w, hwW, hxw⟩
              by_cases hwm : w = n + m
              · subst hwm
                rw [hor_eq, Finset.mem_union] at hxw
                rcases hxw with hx0 | hx1
                · exact ⟨w0, by simp [W''], hx0⟩
                · exact ⟨w1, by simp [W''], hx1⟩
              · exact ⟨w, by simp [W'', W', hwm, hwW], hxw⟩
            have hW''card : W''.card ≤ W.card + 1 := by
              have h1 := Finset.card_insert_le w0 (insert w1 W')
              have h2 := Finset.card_insert_le w1 W'
              show (insert w0 (insert w1 W')).card ≤ W.card + 1
              omega
            have hih := ih W'' hW''lt hW''reach
            have hUcard := Finset.card_le_card hUsub
            omega
          · by_cases hcard0 : (orInSet n C (n + m)).card = 0
            · have hempty : orInSet n C (n + m) = ∅ := Finset.card_eq_zero.mp hcard0
              have hUsub : W.biUnion (orInSet n C) ⊆ W'.biUnion (orInSet n C) := by
                intro x hx
                rw [Finset.mem_biUnion] at hx ⊢
                rcases hx with ⟨w, hwW, hxw⟩
                by_cases hwm : w = n + m
                · subst hwm; rw [hempty] at hxw; simp at hxw
                · exact ⟨w, Finset.mem_erase.mpr ⟨hwm, hwW⟩, hxw⟩
              have hih := ih W' hW'lt hW'reach
              have hUcard := Finset.card_le_card hUsub
              omega
            · have hcard1 : (orInSet n C (n + m)).card = 1 := by omega
              obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hcard1
              have hmemx : x0 ∈ orInSet n C w0 ∪ orInSet n C w1 := by
                rw [← hor_eq, hx0]; simp
              rw [Finset.mem_union] at hmemx
              rcases hmemx with hx0w | hx0w
              · let W'' := insert w0 W'
                have hUsub : W.biUnion (orInSet n C) ⊆ W''.biUnion (orInSet n C) := by
                  intro x hx
                  rw [Finset.mem_biUnion] at hx ⊢
                  rcases hx with ⟨w, hwW, hxw⟩
                  by_cases hwm : w = n + m
                  · subst hwm
                    rw [hx0, Finset.mem_singleton] at hxw
                    subst hxw
                    exact ⟨w0, by simp [W''], hx0w⟩
                  · exact ⟨w, by simp [W'', W', hwm, hwW], hxw⟩
                have hW''lt : ∀ w ∈ W'', w < n + m := by
                  intro w hw
                  simp only [W'', Finset.mem_insert] at hw
                  rcases hw with rfl | hw'; exact hw0lt; exact hW'lt w hw'
                have hW''reach : ∀ w ∈ W'', ∃ r ∈ Roots, OrPath n C r w := by
                  intro w hw
                  simp only [W'', Finset.mem_insert] at hw
                  rcases hw with rfl | hw'; exact hreach0; exact hW'reach w hw'
                have hW''card : W''.card ≤ W.card := by
                  have h1 := Finset.card_insert_le w0 W'
                  show (insert w0 W').card ≤ W.card
                  omega
                have hih := ih W'' hW''lt hW''reach
                have hUcard := Finset.card_le_card hUsub
                omega
              · let W'' := insert w1 W'
                have hUsub : W.biUnion (orInSet n C) ⊆ W''.biUnion (orInSet n C) := by
                  intro x hx
                  rw [Finset.mem_biUnion] at hx ⊢
                  rcases hx with ⟨w, hwW, hxw⟩
                  by_cases hwm : w = n + m
                  · subst hwm
                    rw [hx0, Finset.mem_singleton] at hxw
                    subst hxw
                    exact ⟨w1, by simp [W''], hx0w⟩
                  · exact ⟨w, by simp [W'', W', hwm, hwW], hxw⟩
                have hW''lt : ∀ w ∈ W'', w < n + m := by
                  intro w hw
                  simp only [W'', Finset.mem_insert] at hw
                  rcases hw with rfl | hw'; exact hw1lt; exact hW'lt w hw'
                have hW''reach : ∀ w ∈ W'', ∃ r ∈ Roots, OrPath n C r w := by
                  intro w hw
                  simp only [W'', Finset.mem_insert] at hw
                  rcases hw with rfl | hw'; exact hreach1; exact hW'reach w hw'
                have hW''card : W''.card ≤ W.card := by
                  have h1 := Finset.card_insert_le w1 W'
                  show (insert w1 W').card ≤ W.card
                  omega
                have hih := ih W'' hW''lt hW''reach
                have hUcard := Finset.card_le_card hUsub
                omega
        · have hempty := orInSet_non_or n C m hop
          have hUsub : W.biUnion (orInSet n C) ⊆ W'.biUnion (orInSet n C) := by
            intro x hx
            rw [Finset.mem_biUnion] at hx ⊢
            rcases hx with ⟨w, hwW, hxw⟩
            by_cases hwm : w = n + m
            · subst hwm; rw [hempty] at hxw; simp at hxw
            · exact ⟨w, Finset.mem_erase.mpr ⟨hwm, hwW⟩, hxw⟩
          have hih := ih W' hW'lt hW'reach
          have hUcard := Finset.card_le_card hUsub
          omega
      · have hempty := orInSet_ge n C (n + m) (by omega)
        have hUsub : W.biUnion (orInSet n C) ⊆ W'.biUnion (orInSet n C) := by
          intro x hx
          rw [Finset.mem_biUnion] at hx ⊢
          rcases hx with ⟨w, hwW, hxw⟩
          by_cases hwm : w = n + m
          · subst hwm; rw [hempty] at hxw; simp at hxw
          · exact ⟨w, Finset.mem_erase.mpr ⟨hwm, hwW⟩, hxw⟩
        have hih := ih W' hW'lt hW'reach
        have hUcard := Finset.card_le_card hUsub
        omega
    · have hlt' : ∀ w ∈ W, w < n + m := by
        intro w hw
        have := hlt w hw
        have hne : w ≠ n + m := fun heq => hmem (heq ▸ hw)
        omega
      have hih := ih W hlt' hreach
      have hOmono : (O.filter (fun g => g < m)).card ≤ (O.filter (fun g => g < m + 1)).card :=
        Finset.card_le_card (fun g hg => by
          simp only [Finset.mem_filter] at hg ⊢; exact ⟨hg.1, Nat.lt_succ_of_lt hg.2⟩)
      omega

open Classical in
private lemma lower_bound {q N : ℕ} (I : Fin N → Fin N → Prop) [DecidableRel I]
    (hq : 2 ≤ q) (hN : N = q ^ 2 + q + 1)
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpair : ∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1)
    (C : Circuit) (hAO : IsAO2 (N + N) C)
    (hfun : ∀ z : Fin (N + N) → Bool,
      circuitFun (N + N) C z =
        decide (∃ p l : Fin N, I p l ∧ z (Fin.castAdd N p) = true ∧ z (Fin.natAdd N l) = true))
    (hRK : IsReadK (N + N) C 1) :
    N * (q + 2) ≤ C.size + 1 := by
  let n := N + N
  have hR : ReadsBack n C := hAO.2.1
  have hLen2 : ∀ g ∈ C.gates, g.inputs.length = 2 := hAO.2.2
  have hnoSingle : ∀ i : Fin n, ¬ OrPath n C C.output i.val := by
    intro i hp
    have hev : C.eval (List.ofFn (setInput ({i} : Finset (Fin n)))) = true := by
      unfold Circuit.eval
      apply orPath_eval n C hR _ (by simp) hp
      rw [circuit_wires_getD_input C _ i.val (by simp)]
      simp [List.getD_eq_getElem?_getD, setInput]
    have hf : circuitFun n C (setInput ({i} : Finset (Fin n))) = true := hev
    rw [hfun, decide_eq_true_iff] at hf
    rcases hf with ⟨p, l, _, hp', hl'⟩
    simp only [setInput, decide_eq_true_eq, Finset.mem_singleton] at hp' hl'
    exact castAdd_ne_natAdd p l (hp'.trans hl'.symm)
  let A_top : Finset ℕ := (Finset.range C.gates.length).filter (fun g =>
    (gateAt C g).op = GateOp.and ∧ OrPath n C C.output (n + g) ∧
    (orInSet n C (opnd C g 0)).Nonempty ∧ (orInSet n C (opnd C g 1)).Nonempty)
  let R_or : Finset ℕ := (Finset.range C.gates.length).filter (fun g =>
    (gateAt C g).op = GateOp.or ∧ OrPath n C C.output (n + g))
  let O_bot : Finset ℕ := (Finset.range C.gates.length).filter (fun g =>
    (gateAt C g).op = GateOp.or ∧ (orInSet n C (n + g)).Nonempty)
  have hdisj_AR : Disjoint A_top R_or := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    have ha := (Finset.mem_filter.mp h1).2.1
    have ho := (Finset.mem_filter.mp h2).2.1
    rw [ha] at ho
    exact GateOp.noConfusion ho
  have hdisj_AO : Disjoint A_top O_bot := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    have ha := (Finset.mem_filter.mp h1).2.1
    have ho := (Finset.mem_filter.mp h2).2.1
    rw [ha] at ho
    exact GateOp.noConfusion ho
  have hdisj_RO : Disjoint R_or O_bot := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    have hp1 := (Finset.mem_filter.mp h1).2.2
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp h2).2.2
    have hp2 : OrPath n C (n + g) i.val := (Finset.mem_filter.mp hi).2
    exact hnoSingle i (Relation.ReflTransGen.trans hp1 hp2)
  have hsum_le_size : A_top.card + R_or.card + O_bot.card ≤ C.size := by
    have hsub : A_top ∪ R_or ∪ O_bot ⊆ Finset.range C.gates.length := by
      intro g hg
      simp only [Finset.mem_union] at hg
      rcases hg with (hg | hg) | hg
      · exact (Finset.mem_filter.mp hg).1
      · exact (Finset.mem_filter.mp hg).1
      · exact (Finset.mem_filter.mp hg).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_AO, hdisj_RO⟩),
        Finset.card_union_of_disjoint hdisj_AR] at hcard
    exact hcard
  have hedge_cov : ∀ p l : Fin N, I p l →
      ∃ g ∈ A_top,
        (Fin.castAdd N p ∈ orInSet n C (opnd C g 0) ∧ Fin.natAdd N l ∈ orInSet n C (opnd C g 1)) ∨
        (Fin.castAdd N p ∈ orInSet n C (opnd C g 1) ∧ Fin.natAdd N l ∈ orInSet n C (opnd C g 0)) := by
    intro p l hI
    let u : Fin n := Fin.castAdd N p
    let v : Fin n := Fin.natAdd N l
    have huv : u.val < v.val := by simp [u, v]; omega
    have hpi : IsPrimeImplicant n C {u, v} := isPrimeImplicant_edge C hfun p l hI
    have hreads := hRK {u, v} hpi
    unfold readsAtMost at hreads
    rw [setList_pair u v huv, List.any_eq_true] at hreads
    rcases hreads with ⟨vec, hvec_mem, hvec_le⟩
    have hinv := readVectors_pair_inv n C hAO u.val v.val huv v.isLt C.output vec hvec_mem
    rcases hinv.1 with ⟨c0, c1, rfl, _, _, hcsum⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hvec_le
    have hc11 : [c0, c1] = [1, 1] := by
      by_cases hc0 : c0 = 1
      · by_cases hc1 : c1 = 1
        · subst hc0; subst hc1; rfl
        · have hc10 : c1 = 0 := by omega
          subst hc0; subst hc10
          exact False.elim (hnoSingle u (hinv.2.1 rfl))
      · have hc00 : c0 = 0 := by omega
        have hc11' : c1 = 1 := by omega
        subst hc00; subst hc11'
        exact False.elim (hnoSingle v (hinv.2.2.1 rfl))
    rcases hinv.2.2.2 hc11 with ⟨g, hg, hpout, hgop, hside⟩
    refine ⟨g, ?_, ?_⟩
    · simp only [A_top, Finset.mem_filter, Finset.mem_range]
      refine ⟨hg, hgop, hpout, ?_, ?_⟩
      · rcases hside with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      · rcases hside with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    · rcases hside with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  have hA_nonempty : A_top.Nonempty := by
    have hNpos : 0 < N := by rw [hN]; omega
    let l0 : Fin N := ⟨0, hNpos⟩
    have hc : 0 < (Finset.univ.filter (fun p => I p l0)).card := by rw [hline l0]; omega
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hc
    obtain ⟨g, hg, _⟩ := hedge_cov p0 l0 (Finset.mem_filter.mp hp0).2
    exact ⟨g, hg⟩
  have hR_ge : A_top.card ≤ R_or.card + 1 := by
    let V : Finset ℕ := (R_or ∪ A_top).image (fun g => n + g)
    have hout_mem : C.output ∈ V := by
      obtain ⟨a, ha⟩ := hA_nonempty
      have hp : OrPath n C C.output (n + a) := (Finset.mem_filter.mp ha).2.2.1
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨_, ⟨j, hj, heq, hop, _⟩, _⟩
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_union_right _ ha, heq.symm⟩
      · have hjR : j ∈ R_or := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hj, hop, heq ▸ Relation.ReflTransGen.refl⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_union_left _ hjR, heq.symm⟩
    have hVsub : V.erase C.output ⊆ R_or.biUnion (fun g => (gateAt C g).inputs.toFinset) := by
      intro w hw
      have hne := Finset.ne_of_mem_erase hw
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hw) with ⟨x, hx, rfl⟩
      have hpx : OrPath n C C.output (n + x) := by
        rcases Finset.mem_union.mp hx with hxR | hxA
        · exact (Finset.mem_filter.mp hxR).2.2
        · exact (Finset.mem_filter.mp hxA).2.2.1
      rcases orPath_ne_step n C hpx hne.symm with ⟨g, hg, hop, hpg, hmem⟩
      have hgR : g ∈ R_or := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, hop, hpg⟩
      exact Finset.mem_biUnion.mpr ⟨g, hgR, List.mem_toFinset.mpr hmem⟩
    have hVcard : V.card = R_or.card + A_top.card := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),
          Finset.card_union_of_disjoint hdisj_AR.symm]
    have hbi : (V.erase C.output).card ≤ 2 * R_or.card := by
      calc (V.erase C.output).card
          ≤ (R_or.biUnion (fun g => (gateAt C g).inputs.toFinset)).card := Finset.card_le_card hVsub
        _ ≤ ∑ g ∈ R_or, (gateAt C g).inputs.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ R_or, 2 := by
            apply Finset.sum_le_sum
            intro g hg
            have hglt : g < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hg).1
            have hgmem : gateAt C g ∈ C.gates := by
              unfold gateAt
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hglt]
              exact List.getElem_mem hglt
            exact (List.toFinset_card_le _).trans (le_of_eq (hLen2 (gateAt C g) hgmem))
        _ = 2 * R_or.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have herase : (V.erase C.output).card + 1 = V.card := Finset.card_erase_add_one hout_mem
    omega
  have htop_adj : ∀ g ∈ A_top, ∀ u ∈ orInSet n C (opnd C g 0), ∀ v ∈ orInSet n C (opnd C g 1),
      bipAdj I u v := by
    intro g hg u hu v hv
    have hginfo := Finset.mem_filter.mp hg
    have hglt : g < C.gates.length := Finset.mem_range.mp hginfo.1
    have hgop : (gateAt C g).op = GateOp.and := hginfo.2.1
    have hpout : OrPath n C C.output (n + g) := hginfo.2.2.1
    have hpu : OrPath n C (opnd C g 0) u.val := (Finset.mem_filter.mp hu).2
    have hpv : OrPath n C (opnd C g 1) v.val := (Finset.mem_filter.mp hv).2
    have hgmem : gateAt C g ∈ C.gates := by
      unfold gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hglt]
      exact List.getElem_mem hglt
    rcases List.length_eq_two.mp (hLen2 (gateAt C g) hgmem) with ⟨w0, w1, hins⟩
    have hop0 : opnd C g 0 = w0 := by simp [opnd, hins]
    have hop1 : opnd C g 1 = w1 := by simp [opnd, hins]
    rw [hop0] at hpu
    rw [hop1] at hpv
    let z : Fin n → Bool := setInput ({u, v} : Finset (Fin n))
    have hwu : (C.wires (List.ofFn z)).getD u.val false = true := by
      rw [circuit_wires_getD_input C _ u.val (by simp)]
      simp [List.getD_eq_getElem?_getD, z, setInput]
    have hwv : (C.wires (List.ofFn z)).getD v.val false = true := by
      rw [circuit_wires_getD_input C _ v.val (by simp)]
      simp [List.getD_eq_getElem?_getD, z, setInput]
    have hw0t := orPath_eval n C hR (List.ofFn z) (by simp) hpu hwu
    have hw1t := orPath_eval n C hR (List.ofFn z) (by simp) hpv hwv
    have hgt : (C.wires (List.ofFn z)).getD (n + g) false = true := by
      rw [circuit_wires_getD_gate n C hR _ (by simp) g hglt, hgop, hins]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
        Bool.and_true]
      rw [hw0t, hw1t]
      rfl
    have houtt : circuitFun n C z = true :=
      orPath_eval n C hR (List.ofFn z) (by simp) hpout hgt
    rw [hfun, decide_eq_true_iff] at houtt
    rcases houtt with ⟨p, l, hI, hpz, hlz⟩
    simp only [z, setInput, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at hpz hlz
    rcases hpz with hp_u | hp_v
    · rcases hlz with hl_u | hl_v
      · exact False.elim (castAdd_ne_natAdd p l (hp_u.trans hl_u.symm))
      · exact Or.inl ⟨p, l, hp_u.symm, hl_v.symm, hI⟩
    · rcases hlz with hl_u | hl_v
      · exact Or.inr ⟨p, l, hp_v.symm, hl_u.symm, hI⟩
      · exact False.elim (castAdd_ne_natAdd p l (hp_v.trans hl_v.symm))
  have hstar : ∀ g ∈ A_top,
      (orInSet n C (opnd C g 0)).card = 1 ∨ (orInSet n C (opnd C g 1)).card = 1 := by
    intro g hg
    by_contra h
    push Not at h
    have h0ne := (Finset.mem_filter.mp hg).2.2.2.1
    have h1ne := (Finset.mem_filter.mp hg).2.2.2.2
    have h0ge : 1 < (orInSet n C (opnd C g 0)).card := by
      have := Finset.Nonempty.card_pos h0ne; omega
    have h1ge : 1 < (orInSet n C (opnd C g 1)).card := by
      have := Finset.Nonempty.card_pos h1ne; omega
    obtain ⟨u1, hu1, u2, hu2, hune⟩ := Finset.one_lt_card.mp h0ge
    obtain ⟨v1, hv1, v2, hv2, hvne⟩ := Finset.one_lt_card.mp h1ge
    exact bipAdj_c4_free hpair hune hvne
      (htop_adj g hg u1 hu1 v1 hv1) (htop_adj g hg u1 hu1 v2 hv2)
      (htop_adj g hg u2 hu2 v1 hv1) (htop_adj g hg u2 hu2 v2 hv2)
  have hcenter_ex : ∀ g ∈ A_top,
      ∃ (c : Fin n) (lw : ℕ),
        (lw = opnd C g 0 ∨ lw = opnd C g 1) ∧
        (∀ v ∈ orInSet n C lw, bipAdj I c v) ∧
        (∀ u v, ((u ∈ orInSet n C (opnd C g 0) ∧ v ∈ orInSet n C (opnd C g 1)) ∨
                 (u ∈ orInSet n C (opnd C g 1) ∧ v ∈ orInSet n C (opnd C g 0))) →
          (c = u ∧ v ∈ orInSet n C lw) ∨ (c = v ∧ u ∈ orInSet n C lw)) := by
    intro g hg
    rcases hstar g hg with hc0 | hc1
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc0
      refine ⟨c, opnd C g 1, Or.inr rfl, ?_, ?_⟩
      · intro v hv
        exact htop_adj g hg c (by rw [hc]; simp) v hv
      · intro u v huv
        rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hc, Finset.mem_singleton] at hu
          exact Or.inl ⟨hu.symm, hv⟩
        · rw [hc, Finset.mem_singleton] at hv
          exact Or.inr ⟨hv.symm, hu⟩
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc1
      refine ⟨c, opnd C g 0, Or.inl rfl, ?_, ?_⟩
      · intro v hv
        have := htop_adj g hg v hv c (by rw [hc]; simp)
        rcases this with ⟨p, l, h1, h2, hI⟩ | ⟨p, l, h1, h2, hI⟩
        · exact Or.inr ⟨p, l, h1, h2, hI⟩
        · exact Or.inl ⟨p, l, h1, h2, hI⟩
      · intro u v huv
        rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [hc, Finset.mem_singleton] at hv
          exact Or.inr ⟨hv.symm, hu⟩
        · rw [hc, Finset.mem_singleton] at hu
          exact Or.inl ⟨hu.symm, hv⟩
  let center (g : ℕ) : Fin n :=
    if hg : g ∈ A_top then (hcenter_ex g hg).choose else ⟨0, by simp only [n]; rw [hN]; omega⟩
  let leafWire (g : ℕ) : ℕ :=
    if hg : g ∈ A_top then (hcenter_ex g hg).choose_spec.choose else 0
  have hlw_opnd : ∀ g ∈ A_top, leafWire g = opnd C g 0 ∨ leafWire g = opnd C g 1 := by
    intro g hg; simp only [leafWire, hg, ↓reduceDIte]; exact (hcenter_ex g hg).choose_spec.choose_spec.1
  have hlw_adj : ∀ g ∈ A_top, ∀ v ∈ orInSet n C (leafWire g), bipAdj I (center g) v := by
    intro g hg; simp only [center, leafWire, hg, ↓reduceDIte]
    exact (hcenter_ex g hg).choose_spec.choose_spec.2.1
  have hlw_cov : ∀ p l : Fin N, I p l →
      ∃ g ∈ A_top,
        (center g = Fin.castAdd N p ∧ Fin.natAdd N l ∈ orInSet n C (leafWire g)) ∨
        (center g = Fin.natAdd N l ∧ Fin.castAdd N p ∈ orInSet n C (leafWire g)) := by
    intro p l hI
    obtain ⟨g, hg, hside⟩ := hedge_cov p l hI
    refine ⟨g, hg, ?_⟩
    simp only [center, leafWire, hg, ↓reduceDIte]
    exact (hcenter_ex g hg).choose_spec.choose_spec.2.2 _ _ hside
  have hA_ge_N : N ≤ A_top.card := by
    let T : Finset (Fin n) := A_top.image center
    have hTcov : ∀ p l : Fin N, I p l → Fin.castAdd N p ∈ T ∨ Fin.natAdd N l ∈ T := by
      intro p l hI
      obtain ⟨g, hg, h1 | h2⟩ := hlw_cov p l hI
      · exact Or.inl (Finset.mem_image.mpr ⟨g, hg, h1.1⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨g, hg, h2.1⟩)
    exact (plane_cover_ge hq hN hline hpair T hTcov).trans Finset.card_image_le
  let Ac (c : Fin n) : Finset ℕ := A_top.filter (fun g => center g = c)
  let Ec (c : Fin n) : Finset (Fin n) := (Ac c).biUnion (fun g => orInSet n C (leafWire g))
  let Oc (c : Fin n) : Finset ℕ := O_bot.filter (fun j =>
    2 ≤ (orInSet n C (n + j)).card ∧ ∃ g ∈ Ac c, OrPath n C (leafWire g) (n + j))
  have hOc_disj : ∀ c1 c2 : Fin n, c1 ≠ c2 → Disjoint (Oc c1) (Oc c2) := by
    intro c1 c2 hne
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hinfo1 := (Finset.mem_filter.mp hj1).2
    have hinfo2 := (Finset.mem_filter.mp hj2).2
    obtain ⟨v1, hv1, v2, hv2, hvne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by omega) hinfo1.1)
    rcases hinfo1.2 with ⟨g1, hg1, hp1⟩
    rcases hinfo2.2 with ⟨g2, hg2, hp2⟩
    have hg1A := (Finset.mem_filter.mp hg1).1
    have hg1c := (Finset.mem_filter.mp hg1).2
    have hg2A := (Finset.mem_filter.mp hg2).1
    have hg2c := (Finset.mem_filter.mp hg2).2
    have hv1_g1 : v1 ∈ orInSet n C (leafWire g1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.trans hp1 (Finset.mem_filter.mp hv1).2⟩
    have hv2_g1 : v2 ∈ orInSet n C (leafWire g1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.trans hp1 (Finset.mem_filter.mp hv2).2⟩
    have hv1_g2 : v1 ∈ orInSet n C (leafWire g2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.trans hp2 (Finset.mem_filter.mp hv1).2⟩
    have hv2_g2 : v2 ∈ orInSet n C (leafWire g2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.trans hp2 (Finset.mem_filter.mp hv2).2⟩
    exact bipAdj_c4_free hpair hne hvne
      (hg1c ▸ hlw_adj g1 hg1A v1 hv1_g1) (hg1c ▸ hlw_adj g1 hg1A v2 hv2_g1)
      (hg2c ▸ hlw_adj g2 hg2A v1 hv1_g2) (hg2c ▸ hlw_adj g2 hg2A v2 hv2_g2)
  have hsum_Oc : ∑ c : Fin n, (Oc c).card ≤ O_bot.card := by
    rw [← Finset.card_biUnion (fun c1 _ c2 _ h => hOc_disj c1 c2 h)]
    apply Finset.card_le_card
    intro j hj
    rcases Finset.mem_biUnion.mp hj with ⟨c, _, hjc⟩
    exact (Finset.mem_filter.mp hjc).1
  have hsum_Ac : ∑ c : Fin n, (Ac c).card = A_top.card := by
    have hdisj : ∀ c1 ∈ (Finset.univ : Finset (Fin n)), ∀ c2 ∈ (Finset.univ : Finset (Fin n)),
        c1 ≠ c2 → Disjoint (Ac c1) (Ac c2) := by
      intro c1 _ c2 _ hne
      rw [Finset.disjoint_left]
      intro g h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext g
    simp [Ac]
  have hEc_le : ∀ c : Fin n, (Ec c).card ≤ (Ac c).card + (Oc c).card := by
    intro c
    let W : Finset ℕ := (Ac c).image leafWire
    have hUeq : Ec c = W.biUnion (orInSet n C) := by
      ext v
      simp [Ec, W]
    have hWlt : ∀ w ∈ W, w < n + C.gates.length := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨g, hg, rfl⟩
      have hgA := (Finset.mem_filter.mp hg).1
      have hglt : g < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hgA).1
      have hgmem : gateAt C g ∈ C.gates := by
        unfold gateAt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hglt]
        exact List.getElem_mem hglt
      rcases List.length_eq_two.mp (hLen2 (gateAt C g) hgmem) with ⟨w0, w1, hins⟩
      rcases hlw_opnd g hgA with h0 | h1
      · have hop0 : opnd C g 0 = w0 := by simp [opnd, hins]
        rw [h0, hop0]
        have := hR g hglt w0 (by rw [hins]; simp); omega
      · have hop1 : opnd C g 1 = w1 := by simp [opnd, hins]
        rw [h1, hop1]
        have := hR g hglt w1 (by rw [hins]; simp); omega
    have hWreach : ∀ w ∈ W, ∃ r ∈ W, OrPath n C r w :=
      fun w hw => ⟨w, hw, Relation.ReflTransGen.refl⟩
    have hOcond : ∀ j < C.gates.length, (gateAt C j).op = GateOp.or →
        2 ≤ (orInSet n C (n + j)).card → (∃ r ∈ W, OrPath n C r (n + j)) → j ∈ Oc c := by
      intro j hj hop hcard2 ⟨r, hrW, hpr⟩
      rcases Finset.mem_image.mp hrW with ⟨g, hg, rfl⟩
      have hne : (orInSet n C (n + j)).Nonempty := Finset.card_pos.mp (by omega)
      have hjO : j ∈ O_bot := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hop, hne⟩
      exact Finset.mem_filter.mpr ⟨hjO, hcard2, g, hg, hpr⟩
    have hbound := or_expand_bound n C hAO W (Oc c) hOcond C.gates.length W hWlt hWreach
    have hfilt_le : ((Oc c).filter (fun g => g < C.gates.length)).card ≤ (Oc c).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [hUeq]
    have hWcard : W.card ≤ (Ac c).card := Finset.card_image_le
    omega
  have hE_le_sum : N * (q + 1) ≤ ∑ c : Fin n, (Ec c).card := by
    let E : Finset (Fin N × Fin N) := Finset.univ.filter (fun pl => I pl.1 pl.2)
    let Pairs : Finset (Fin n × Fin n) :=
      Finset.univ.biUnion (fun c : Fin n => (Ec c).map ⟨fun v => (c, v), fun _ _ h => (Prod.mk.inj h).2⟩)
    have hPairs_card : Pairs.card = ∑ c : Fin n, (Ec c).card := by
      rw [Finset.card_biUnion]
      · simp
      · intro c1 _ c2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    let f : Fin N × Fin N → Fin n × Fin n := fun pl =>
      if h : I pl.1 pl.2 then
        let g := (hlw_cov pl.1 pl.2 h).choose
        if center g = Fin.castAdd N pl.1 then (Fin.castAdd N pl.1, Fin.natAdd N pl.2)
        else (Fin.natAdd N pl.2, Fin.castAdd N pl.1)
      else (Fin.castAdd N pl.1, Fin.natAdd N pl.2)
    have hf_maps : ∀ pl ∈ E, f pl ∈ Pairs := by
      intro pl hpl
      have hI : I pl.1 pl.2 := (Finset.mem_filter.mp hpl).2
      simp only [f, hI, ↓reduceDIte]
      have hspec := (hlw_cov pl.1 pl.2 hI).choose_spec
      set g := (hlw_cov pl.1 pl.2 hI).choose
      split_ifs with hcg
      · rcases hspec.2 with ⟨hc, hv⟩ | ⟨hc, _⟩
        · refine Finset.mem_biUnion.mpr ⟨Fin.castAdd N pl.1, Finset.mem_univ _, ?_⟩
          refine Finset.mem_map.mpr ⟨Fin.natAdd N pl.2, ?_, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hspec.1, hc⟩, hv⟩
        · exact False.elim (castAdd_ne_natAdd pl.1 pl.2 (hcg.symm.trans hc))
      · rcases hspec.2 with ⟨hc, _⟩ | ⟨hc, hv⟩
        · exact False.elim (hcg hc)
        · refine Finset.mem_biUnion.mpr ⟨Fin.natAdd N pl.2, Finset.mem_univ _, ?_⟩
          refine Finset.mem_map.mpr ⟨Fin.castAdd N pl.1, ?_, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hspec.1, hc⟩, hv⟩
    have hf_inj : Set.InjOn f (E : Set (Fin N × Fin N)) := by
      intro x hx y hy hxy
      have hxI : I x.1 x.2 := (Finset.mem_filter.mp hx).2
      have hyI : I y.1 y.2 := (Finset.mem_filter.mp hy).2
      simp only [f, hxI, hyI, ↓reduceDIte] at hxy
      split_ifs at hxy with h1 h2 h2
      · rcases Prod.mk.inj hxy with ⟨h1', h2'⟩
        exact Prod.ext (Fin.castAdd_injective N N h1') (Fin.natAdd_injective N N h2')
      · exact False.elim (castAdd_ne_natAdd x.1 y.2 (Prod.mk.inj hxy).1)
      · exact False.elim (castAdd_ne_natAdd y.1 x.2 (Prod.mk.inj hxy).1.symm)
      · rcases Prod.mk.inj hxy with ⟨h1', h2'⟩
        exact Prod.ext (Fin.castAdd_injective N N h2') (Fin.natAdd_injective N N h1')
    calc N * (q + 1) = E.card := (plane_edge_card hline).symm
      _ ≤ Pairs.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ = ∑ c : Fin n, (Ec c).card := hPairs_card
  have hsum_comb : N * (q + 1) ≤ A_top.card + O_bot.card := by
    calc N * (q + 1)
        ≤ ∑ c : Fin n, (Ec c).card := hE_le_sum
      _ ≤ ∑ c : Fin n, ((Ac c).card + (Oc c).card) := Finset.sum_le_sum (fun c _ => hEc_le c)
      _ = (∑ c : Fin n, (Ac c).card) + (∑ c : Fin n, (Oc c).card) := Finset.sum_add_distrib
      _ ≤ A_top.card + O_bot.card := by rw [hsum_Ac]; exact Nat.add_le_add_left hsum_Oc _
  have hNmul : N * (q + 2) = N * (q + 1) + N := by ring
  omega

end LowerBound

section UpperBound

private def orChainAux (base cur : ℕ) : List ℕ → List Gate × ℕ
  | [] => ([], cur)
  | w :: ws =>
    let res := orChainAux (base + 1) base ws
    (⟨GateOp.or, [cur, w]⟩ :: res.1, res.2)

private lemma orChainAux_length (base cur : ℕ) (ws : List ℕ) :
    (orChainAux base cur ws).1.length = ws.length := by
  induction ws generalizing base cur with
  | nil => rfl
  | cons w ws ih => simp [orChainAux, ih]

private lemma orChainAux_out_lt (base cur : ℕ) (ws : List ℕ) (hcur : cur < base) :
    (orChainAux base cur ws).2 < base + ws.length := by
  induction ws generalizing base cur with
  | nil => simpa [orChainAux] using hcur
  | cons w ws ih =>
    simp only [orChainAux, List.length_cons]
    have h := ih (base + 1) base (by omega)
    omega

private lemma orChainAux_gates_ok (base cur : ℕ) (ws : List ℕ) :
    ∀ g ∈ (orChainAux base cur ws).1,
      g.op = GateOp.or ∧ g.inputs.length = 2 := by
  induction ws generalizing base cur with
  | nil => simp [orChainAux]
  | cons w ws ih =>
    intro g hg
    simp only [orChainAux, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨rfl, rfl⟩
    · exact ih (base + 1) base g hg

private lemma orChainAux_readsBack (base cur : ℕ) (ws : List ℕ)
    (hcur : cur < base) (hws : ∀ w ∈ ws, w < base) :
    ∀ j < (orChainAux base cur ws).1.length,
      ∀ i ∈ ((orChainAux base cur ws).1.getD j ⟨GateOp.or, []⟩).inputs, i < base + j := by
  induction ws generalizing base cur with
  | nil => simp [orChainAux]
  | cons w ws ih =>
    intro j hj i hi
    cases j with
    | zero =>
      simp only [orChainAux, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simpa using hcur
      · have := hws i (by simp); omega
    | succ j' =>
      simp only [orChainAux, List.length_cons, List.getD_cons_succ] at hj hi
      have hws' : ∀ u ∈ ws, u < base + 1 := fun u hu => by have := hws u (by simp [hu]); omega
      have h := ih (base + 1) base (by omega) hws' j' (by omega) i hi
      omega

private lemma orChainAux_eval (n base cur : ℕ) (ws : List ℕ) (C : Circuit)
    (hR : ReadsBack n C) (x : List Bool) (hx : x.length = n)
    (hbase : n ≤ base)
    (hslice : ∀ j < ws.length, gateAt C (base - n + j) = (orChainAux base cur ws).1.getD j ⟨GateOp.or, []⟩)
    (hlen : base - n + ws.length ≤ C.gates.length) :
    (C.wires x).getD (orChainAux base cur ws).2 false =
      ((C.wires x).getD cur false || ws.any (fun w => (C.wires x).getD w false)) := by
  induction ws generalizing base cur with
  | nil => simp [orChainAux]
  | cons w ws ih =>
    simp only [orChainAux, List.any_cons]
    have h0 : gateAt C (base - n) = ⟨GateOp.or, [cur, w]⟩ := by
      simpa [orChainAux] using hslice 0 (by simp)
    have hj0 : base - n < C.gates.length := by simp at hlen; omega
    have hbase_val : (C.wires x).getD base false =
        ((C.wires x).getD cur false || (C.wires x).getD w false) := by
      have heq : base = n + (base - n) := by omega
      conv_lhs => rw [heq]
      rw [circuit_wires_getD_gate n C hR x hx (base - n) hj0, h0]
      simp [GateOp.eval]
    have hslice' : ∀ j < ws.length,
        gateAt C (base + 1 - n + j) = (orChainAux (base + 1) base ws).1.getD j ⟨GateOp.or, []⟩ := by
      intro j hj
      have h1 := hslice (j + 1) (by simp; omega)
      have hidx : base - n + (j + 1) = base + 1 - n + j := by omega
      rw [hidx] at h1
      simpa [orChainAux] using h1
    have hrec := ih (base + 1) base (by omega) hslice' (by simp at hlen; omega)
    rw [hrec, hbase_val, Bool.or_assoc]

private lemma orChainAux_rv_mem (n base cur : ℕ) (ws : List ℕ) (C : Circuit)
    (hR : ReadsBack n C) (S : List ℕ) (k : ℕ) (v : List ℕ)
    (hbase : n ≤ base)
    (hslice : ∀ j < ws.length, gateAt C (base - n + j) = (orChainAux base cur ws).1.getD j ⟨GateOp.or, []⟩)
    (hlen : base - n + ws.length ≤ C.gates.length)
    (hv : v ∈ (readVectors C n S k).getD cur [] ∨
          ∃ w ∈ ws, v ∈ (readVectors C n S k).getD w []) :
    v ∈ (readVectors C n S k).getD (orChainAux base cur ws).2 [] := by
  induction ws generalizing base cur with
  | nil =>
    simp only [orChainAux, List.not_mem_nil, false_and, exists_false, or_false] at hv ⊢
    exact hv
  | cons w ws ih =>
    simp only [orChainAux]
    have h0 : gateAt C (base - n) = ⟨GateOp.or, [cur, w]⟩ := by
      simpa [orChainAux] using hslice 0 (by simp)
    have hj0 : base - n < C.gates.length := by simp at hlen; omega
    have hbase_mem : v ∈ (readVectors C n S k).getD cur [] ∨ v ∈ (readVectors C n S k).getD w [] →
        v ∈ (readVectors C n S k).getD base [] := by
      intro hcw
      have heq : base = n + (base - n) := by omega
      rw [heq, readVectors_getD_gate C n hR S k (base - n) hj0]
      rw [rvStep_or_mem S k _ (gateAt C (base - n)) (by rw [h0]) cur w (by rw [h0]) v]
      exact hcw
    have hslice' : ∀ j < ws.length,
        gateAt C (base + 1 - n + j) = (orChainAux (base + 1) base ws).1.getD j ⟨GateOp.or, []⟩ := by
      intro j hj
      have h1 := hslice (j + 1) (by simp; omega)
      have hidx : base - n + (j + 1) = base + 1 - n + j := by omega
      rw [hidx] at h1
      simpa [orChainAux] using h1
    apply ih (base + 1) base (by omega) hslice' (by simp at hlen; omega)
    rcases hv with hcur | ⟨u, hu, hvu⟩
    · exact Or.inl (hbase_mem (Or.inl hcur))
    · simp only [List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact Or.inl (hbase_mem (Or.inr hvu))
      · exact Or.inr ⟨u, hu', hvu⟩

private def pointBlock {N : ℕ} (I : Fin N → Fin N → Prop) [DecidableRel I]
    (base : ℕ) (p : Fin N) : List Gate × ℕ :=
  let lines := ((List.finRange N).filter (fun l => decide (I p l))).map (fun l => N + l.val)
  match lines with
  | [] => ([], p.val)
  | w0 :: ws =>
    let res := orChainAux base w0 ws
    let orOut := res.2
    let andWire := base + ws.length
    (res.1 ++ [⟨GateOp.and, [p.val, orOut]⟩], andWire)

private def buildPoints {N : ℕ} (I : Fin N → Fin N → Prop) [DecidableRel I]
    (base : ℕ) : List (Fin N) → List Gate × List ℕ
  | [] => ([], [])
  | p :: ps =>
    let b := pointBlock I base p
    let rest := buildPoints I (base + b.1.length) ps
    (b.1 ++ rest.1, b.2 :: rest.2)

private lemma list_lines_length {q N : ℕ} {I : Fin N → Fin N → Prop} [DecidableRel I]
    (hq : 2 ≤ q) (hN : N = q ^ 2 + q + 1)
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpair : ∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1)
    (p : Fin N) :
    (((List.finRange N).filter (fun l => decide (I p l))).map (fun l => N + l.val)).length = q + 1 := by
  rw [List.length_map]
  have hnd := List.Nodup.filter (fun l => decide (I p l)) (List.nodup_finRange N)
  have hto : ((List.finRange N).filter (fun l => decide (I p l))).toFinset =
      Finset.univ.filter (fun l => I p l) := by
    ext l; simp
  rw [← List.toFinset_card_of_nodup hnd, hto]
  exact plane_point_deg hq hN hline hpair p

private lemma pointBlock_props {q N : ℕ} {I : Fin N → Fin N → Prop} [DecidableRel I]
    (hq : 2 ≤ q) (hN : N = q ^ 2 + q + 1)
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpair : ∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1)
    (base : ℕ) (hbase : N + N ≤ base) (p : Fin N) :
    (pointBlock I base p).1.length = q + 1 ∧
    (pointBlock I base p).2 = base + q ∧
    (∀ g ∈ (pointBlock I base p).1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
    (∀ j < (pointBlock I base p).1.length,
      ∀ i ∈ ((pointBlock I base p).1.getD j ⟨GateOp.or, []⟩).inputs, i < base + j) := by
  unfold pointBlock
  set lines := ((List.finRange N).filter (fun l => decide (I p l))).map (fun l => N + l.val) with hlines
  have hlen : lines.length = q + 1 := list_lines_length hq hN hline hpair p
  cases hcases : lines with
  | nil => rw [hcases] at hlen; simp at hlen
  | cons w0 ws =>
    rw [hcases] at hlen
    have hwslen : ws.length = q := by simp at hlen; omega
    have hall_lt : ∀ w ∈ w0 :: ws, w < base := by
      intro w hw
      rw [← hcases, hlines, List.mem_map] at hw
      rcases hw with ⟨l, _, rfl⟩
      omega
    have hw0lt : w0 < base := hall_lt w0 (by simp)
    have hwslt : ∀ w ∈ ws, w < base := fun w hw => hall_lt w (by simp [hw])
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [orChainAux_length, hwslen]
    · simp [hwslen]
    · intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · have h := orChainAux_gates_ok base w0 ws g hg
        exact ⟨Or.inr h.1, h.2⟩
      · exact ⟨Or.inl rfl, rfl⟩
    · intro j hj i hi
      simp only [List.length_append, orChainAux_length, List.length_singleton] at hj
      by_cases hjlt : j < ws.length
      · have hget : ((orChainAux base w0 ws).1 ++ [(⟨GateOp.and, [p.val, (orChainAux base w0 ws).2]⟩ : Gate)]).getD j ⟨GateOp.or, []⟩ =
            (orChainAux base w0 ws).1.getD j ⟨GateOp.or, []⟩ := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by rw [orChainAux_length]; exact hjlt)]
        rw [hget] at hi
        exact orChainAux_readsBack base w0 ws hw0lt hwslt j (by rw [orChainAux_length]; exact hjlt) i hi
      · have hjeq : j = ws.length := by omega
        subst hjeq
        have hget : ((orChainAux base w0 ws).1 ++ [(⟨GateOp.and, [p.val, (orChainAux base w0 ws).2]⟩ : Gate)]).getD ws.length ⟨GateOp.or, []⟩ =
            ⟨GateOp.and, [p.val, (orChainAux base w0 ws).2]⟩ := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by rw [orChainAux_length]), orChainAux_length, Nat.sub_self]
          rfl
        rw [hget] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · omega
        · exact orChainAux_out_lt base w0 ws hw0lt

private lemma pointBlock_eval_and_rv {q N : ℕ} {I : Fin N → Fin N → Prop} [DecidableRel I]
    (hq : 2 ≤ q) (hN : N = q ^ 2 + q + 1)
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpair : ∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1)
    (base : ℕ) (hbase : N + N ≤ base) (p : Fin N) (C : Circuit) (hR : ReadsBack (N + N) C)
    (hslice : ∀ j < (pointBlock I base p).1.length,
      gateAt C (base - (N + N) + j) = (pointBlock I base p).1.getD j ⟨GateOp.or, []⟩)
    (hclen : base - (N + N) + (pointBlock I base p).1.length ≤ C.gates.length) :
    (∀ z : Fin (N + N) → Bool,
      (C.wires (List.ofFn z)).getD (pointBlock I base p).2 false =
        decide (z (Fin.castAdd N p) = true ∧ ∃ l : Fin N, I p l ∧ z (Fin.natAdd N l) = true)) ∧
    (∀ l : Fin N, I p l →
      [1, 1] ∈ (readVectors C (N + N) [p.val, N + l.val] 1).getD (pointBlock I base p).2 []) := by
  unfold pointBlock at hslice hclen ⊢
  set lines := ((List.finRange N).filter (fun l => decide (I p l))).map (fun l => N + l.val) with hlines
  have hlen : lines.length = q + 1 := list_lines_length hq hN hline hpair p
  cases hcases : lines with
  | nil => rw [hcases] at hlen; simp at hlen
  | cons w0 ws =>
    simp only [hcases] at hslice hclen ⊢
    rw [hcases] at hlen
    have hws_slice : ∀ j < ws.length,
        gateAt C (base - (N + N) + j) = (orChainAux base w0 ws).1.getD j ⟨GateOp.or, []⟩ := by
      intro j hj
      have h1 := hslice j (by simp [orChainAux_length]; omega)
      rw [h1]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [orChainAux_length]; exact hj)]
    have hand_gate : gateAt C (base - (N + N) + ws.length) =
        ⟨GateOp.and, [p.val, (orChainAux base w0 ws).2]⟩ := by
      have h1 := hslice ws.length (by simp [orChainAux_length])
      rw [h1]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [orChainAux_length]), orChainAux_length, Nat.sub_self]
      rfl
    have hand_lt : base - (N + N) + ws.length < C.gates.length := by
      simp [orChainAux_length] at hclen; omega
    have hws_clen : base - (N + N) + ws.length ≤ C.gates.length := Nat.le_of_lt hand_lt
    have hand_idx : base + ws.length = (N + N) + (base - (N + N) + ws.length) := by omega
    constructor
    · intro z
      rw [hand_idx, circuit_wires_getD_gate (N + N) C hR (List.ofFn z) (by simp) _ hand_lt, hand_gate]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
        Bool.and_true]
      have hpval : (C.wires (List.ofFn z)).getD p.val false = z (Fin.castAdd N p) := by
        rw [circuit_wires_getD_input C _ p.val (by simp; omega)]
        have hlt : p.val < N + N := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true, Option.getD_some]
        rfl
      have horval := orChainAux_eval (N + N) base w0 ws C hR (List.ofFn z) (by simp)
        hbase hws_slice hws_clen
      rw [hpval, horval]
      have hany : ((C.wires (List.ofFn z)).getD w0 false ||
          ws.any (fun w => (C.wires (List.ofFn z)).getD w false)) =
          decide (∃ l : Fin N, I p l ∧ z (Fin.natAdd N l) = true) := by
        have h1 : ((C.wires (List.ofFn z)).getD w0 false ||
            ws.any (fun w => (C.wires (List.ofFn z)).getD w false)) =
            (w0 :: ws).any (fun w => (C.wires (List.ofFn z)).getD w false) := rfl
        rw [h1, ← hcases, hlines, List.any_map]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, Function.comp_apply]
        constructor
        · rintro ⟨l, hI, hl⟩
          rw [circuit_wires_getD_input C _ (N + l.val) (by simp)] at hl
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hl
          have hlt : N + l.val < N + N := by omega
          simp only [hlt, dite_true, Option.getD_some] at hl
          exact ⟨l, hI, hl⟩
        · rintro ⟨l, hI, hl⟩
          refine ⟨l, hI, ?_⟩
          rw [circuit_wires_getD_input C _ (N + l.val) (by simp)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
          have hlt : N + l.val < N + N := by omega
          simp only [hlt, dite_true, Option.getD_some]
          exact hl
      rw [hany]
      cases z (Fin.castAdd N p) <;> simp
    · intro l hI
      rw [hand_idx, readVectors_getD_gate C (N + N) hR [p.val, N + l.val] 1 _ hand_lt]
      rw [rvStep_and_mem [p.val, N + l.val] 1 _ _ (by rw [hand_gate]) p.val (orChainAux base w0 ws).2
          (by rw [hand_gate]) [1, 1]]
      have hp_mem : [1, 0] ∈ (readVectors C (N + N) [p.val, N + l.val] 1).getD p.val [] := by
        rw [readVectors_getD_input C (N + N) [p.val, N + l.val] 1 p.val (by omega)]
        unfold leafVectors
        have hne : N + l.val ≠ p.val := by omega
        simp [hne]
      have hl_mem : [0, 1] ∈ (readVectors C (N + N) [p.val, N + l.val] 1).getD (N + l.val) [] := by
        rw [readVectors_getD_input C (N + N) [p.val, N + l.val] 1 (N + l.val) (by omega)]
        unfold leafVectors
        have hne : p.val ≠ N + l.val := by omega
        simp [hne]
      have hl_in_lines : N + l.val ∈ w0 :: ws := by
        rw [← hcases, hlines, List.mem_map]
        exact ⟨l, List.mem_filter.mpr ⟨List.mem_finRange l, decide_eq_true hI⟩, rfl⟩
      have hor_mem : [0, 1] ∈ (readVectors C (N + N) [p.val, N + l.val] 1).getD (orChainAux base w0 ws).2 [] := by
        apply orChainAux_rv_mem (N + N) base w0 ws C hR [p.val, N + l.val] 1 [0, 1] hbase hws_slice hws_clen
        simp only [List.mem_cons] at hl_in_lines
        rcases hl_in_lines with heq | hmem
        · exact Or.inl (heq ▸ hl_mem)
        · exact Or.inr ⟨N + l.val, hmem, hl_mem⟩
      exact ⟨[1, 0], hp_mem, [0, 1], hor_mem, by simp [capAdd]⟩

private lemma buildPoints_props {q N : ℕ} {I : Fin N → Fin N → Prop} [DecidableRel I]
    (hq : 2 ≤ q) (hN : N = q ^ 2 + q + 1)
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpair : ∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1)
    (ps : List (Fin N)) (base : ℕ) (hbase : N + N ≤ base) :
    (buildPoints I base ps).1.length = ps.length * (q + 1) ∧
    (buildPoints I base ps).2.length = ps.length ∧
    (∀ g ∈ (buildPoints I base ps).1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
    (∀ j < (buildPoints I base ps).1.length,
      ∀ i ∈ ((buildPoints I base ps).1.getD j ⟨GateOp.or, []⟩).inputs, i < base + j) ∧
    (∀ w ∈ (buildPoints I base ps).2, w < base + ps.length * (q + 1)) := by
  induction ps generalizing base with
  | nil => simp [buildPoints]
  | cons p ps ih =>
    simp only [buildPoints, List.length_append, List.length_cons]
    have hpb := pointBlock_props hq hN hline hpair base hbase p
    have hrec := ih (base + (pointBlock I base p).1.length) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hrec.1, hpb.1]; ring
    · rw [hrec.2.1]
    · intro g hg
      rw [List.mem_append] at hg
      rcases hg with h1 | h2
      · exact hpb.2.2.1 g h1
      · exact hrec.2.2.1 g h2
    · intro j hj i hi
      by_cases hjlt : j < (pointBlock I base p).1.length
      · have hget : ((pointBlock I base p).1 ++ (buildPoints I (base + (pointBlock I base p).1.length) ps).1).getD j ⟨GateOp.or, []⟩ =
            (pointBlock I base p).1.getD j ⟨GateOp.or, []⟩ := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left hjlt]
        rw [hget] at hi
        exact hpb.2.2.2 j hjlt i hi
      · have hget : ((pointBlock I base p).1 ++ (buildPoints I (base + (pointBlock I base p).1.length) ps).1).getD j ⟨GateOp.or, []⟩ =
            (buildPoints I (base + (pointBlock I base p).1.length) ps).1.getD (j - (pointBlock I base p).1.length) ⟨GateOp.or, []⟩ := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
        rw [hget] at hi
        have h := hrec.2.2.2.1 (j - (pointBlock I base p).1.length) (by omega) i hi
        omega
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · rw [hpb.2.1]
        have : (ps.length + 1) * (q + 1) = (q + 1) + ps.length * (q + 1) := by ring
        omega
      · have h := hrec.2.2.2.2 w hw
        rw [hpb.1] at h
        have : (ps.length + 1) * (q + 1) = (q + 1) + ps.length * (q + 1) := by ring
        omega

private lemma buildPoints_eval_and_rv {q N : ℕ} {I : Fin N → Fin N → Prop} [DecidableRel I]
    (hq : 2 ≤ q) (hN : N = q ^ 2 + q + 1)
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpair : ∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1)
    (ps : List (Fin N)) (base : ℕ) (hbase : N + N ≤ base) (C : Circuit) (hR : ReadsBack (N + N) C)
    (hslice : ∀ j < (buildPoints I base ps).1.length,
      gateAt C (base - (N + N) + j) = (buildPoints I base ps).1.getD j ⟨GateOp.or, []⟩)
    (hclen : base - (N + N) + (buildPoints I base ps).1.length ≤ C.gates.length) :
    (∀ z : Fin (N + N) → Bool,
      (buildPoints I base ps).2.any (fun w => (C.wires (List.ofFn z)).getD w false) =
        decide (∃ p ∈ ps, z (Fin.castAdd N p) = true ∧ ∃ l : Fin N, I p l ∧ z (Fin.natAdd N l) = true)) ∧
    (∀ p ∈ ps, ∀ l : Fin N, I p l →
      ∃ w ∈ (buildPoints I base ps).2,
        [1, 1] ∈ (readVectors C (N + N) [p.val, N + l.val] 1).getD w []) := by
  induction ps generalizing base with
  | nil => simp [buildPoints]
  | cons p ps ih =>
    simp only [buildPoints, List.any_cons]
    have hpb := pointBlock_props hq hN hline hpair base hbase p
    have hbp := buildPoints_props hq hN hline hpair (p :: ps) base hbase
    have hslice_p : ∀ j < (pointBlock I base p).1.length,
        gateAt C (base - (N + N) + j) = (pointBlock I base p).1.getD j ⟨GateOp.or, []⟩ := by
      intro j hj
      have h1 := hslice j (by simp [buildPoints]; omega)
      rw [h1]
      simp only [buildPoints, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hj]
    have hclen_p : base - (N + N) + (pointBlock I base p).1.length ≤ C.gates.length := by
      simp [buildPoints] at hclen; omega
    have hp_res := pointBlock_eval_and_rv hq hN hline hpair base hbase p C hR hslice_p hclen_p
    let base' := base + (pointBlock I base p).1.length
    have hslice_ps : ∀ j < (buildPoints I base' ps).1.length,
        gateAt C (base' - (N + N) + j) = (buildPoints I base' ps).1.getD j ⟨GateOp.or, []⟩ := by
      intro j hj
      have h1 := hslice ((pointBlock I base p).1.length + j) (by simp [buildPoints]; omega)
      have hidx : base - (N + N) + ((pointBlock I base p).1.length + j) = base' - (N + N) + j := by
        simp only [base']; omega
      rw [hidx] at h1
      rw [h1]
      simp only [buildPoints, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hclen_ps : base' - (N + N) + (buildPoints I base' ps).1.length ≤ C.gates.length := by
      simp only [buildPoints, List.length_append] at hclen
      simp only [base']
      omega
    have hps_res := ih base' (by simp only [base']; omega) hslice_ps hclen_ps
    constructor
    · intro z
      rw [hp_res.1 z, hps_res.1 z]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨p', hp', h1, h2⟩)
        · exact ⟨p, Or.inl rfl, h1, h2⟩
        · exact ⟨p', Or.inr hp', h1, h2⟩
      · rintro ⟨p', rfl | hp', h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨p', hp', h1, h2⟩
    · intro p' hp' l hI
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact ⟨(pointBlock I base p').2, by simp, hp_res.2 l hI⟩
      · rcases hps_res.2 p' hp' l hI with ⟨w, hw, hmem⟩
        exact ⟨w, List.mem_cons_of_mem _ hw, hmem⟩

private lemma upper_bound {q N : ℕ} (I : Fin N → Fin N → Prop) [DecidableRel I]
    (hq : 2 ≤ q) (hN : N = q ^ 2 + q + 1)
    (hline : ∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1)
    (hpair : ∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1) :
    ∃ D : Circuit,
      IsAO2 (N + N) D ∧
      (∀ z2 : Fin (N + N) → Bool,
        circuitFun (N + N) D z2 =
          decide (∃ p4 l4 : Fin N, I p4 l4 ∧
            z2 (Fin.castAdd N p4) = true ∧ z2 (Fin.natAdd N l4) = true)) ∧
      IsReadK (N + N) D 1 ∧
      D.size + 1 = N * (q + 2) := by
  let n := N + N
  let bp := buildPoints I n (List.finRange N)
  have hbp := buildPoints_props hq hN hline hpair (List.finRange N) n (le_refl n)
  have hNpos : 0 < N := by rw [hN]; omega
  have hwlen : bp.2.length = N := by simpa [bp] using hbp.2.1
  cases hws : bp.2 with
  | nil => rw [hws] at hwlen; simp at hwlen; omega
  | cons w0 ws =>
    rw [hws] at hwlen
    have hwslen : ws.length = N - 1 := by simp at hwlen; omega
    let baseTop := n + bp.1.length
    let top := orChainAux baseTop w0 ws
    let D : Circuit := ⟨bp.1 ++ top.1, top.2⟩
    have hbp_len : bp.1.length = N * (q + 1) := by simpa [bp] using hbp.1
    have htop_len : top.1.length = N - 1 := by simp [top, orChainAux_length, hwslen]
    have hDsize : D.size + 1 = N * (q + 2) := by
      simp only [Circuit.size, D, List.length_append, hbp_len, htop_len]
      have : N * (q + 1) + (N - 1) + 1 = N * (q + 2) := by
        have h1 : N - 1 + 1 = N := by omega
        calc N * (q + 1) + (N - 1) + 1 = N * (q + 1) + ((N - 1) + 1) := by omega
          _ = N * (q + 1) + N := by rw [h1]
          _ = N * (q + 2) := by ring
      exact this
    have hall_lt : ∀ w ∈ w0 :: ws, w < baseTop := by
      intro w hw
      have := hbp.2.2.2.2 w (by rw [hws]; exact hw)
      simpa [baseTop, bp, hbp_len] using this
    have hw0lt : w0 < baseTop := hall_lt w0 (by simp)
    have hwslt : ∀ w ∈ ws, w < baseTop := fun w hw => hall_lt w (by simp [hw])
    have hR : ReadsBack n D := by
      intro j hj i hi
      simp only [D, List.length_append] at hj
      by_cases hjlt : j < bp.1.length
      · have hget : gateAt D j = bp.1.getD j ⟨GateOp.or, []⟩ := by
          simp only [gateAt, D, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left hjlt]
        rw [hget] at hi
        exact hbp.2.2.2.1 j hjlt i hi
      · have hget : gateAt D j = top.1.getD (j - bp.1.length) ⟨GateOp.or, []⟩ := by
          simp only [gateAt, D, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
        rw [hget] at hi
        have h := orChainAux_readsBack baseTop w0 ws hw0lt hwslt (j - bp.1.length)
          (by show j - bp.1.length < top.1.length; omega) i hi
        simp only [baseTop] at h
        omega
    have hAO : IsAO2 n D := by
      refine ⟨?_, hR, ?_⟩
      · intro g hg
        simp only [D, List.mem_append] at hg
        rcases hg with h1 | h2
        · exact (hbp.2.2.1 g h1).1
        · exact Or.inr (orChainAux_gates_ok baseTop w0 ws g h2).1
      · intro g hg
        simp only [D, List.mem_append] at hg
        rcases hg with h1 | h2
        · exact (hbp.2.2.1 g h1).2
        · exact (orChainAux_gates_ok baseTop w0 ws g h2).2
    have hslice_bp : ∀ j < bp.1.length, gateAt D (n - n + j) = bp.1.getD j ⟨GateOp.or, []⟩ := by
      intro j hj
      simp only [Nat.sub_self, Nat.zero_add, gateAt, D, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hj]
    have hbp_eval := buildPoints_eval_and_rv hq hN hline hpair (List.finRange N) n (le_refl n) D hR
      hslice_bp (by simp [D, n, bp])
    have hslice_top : ∀ j < ws.length,
        gateAt D (baseTop - n + j) = top.1.getD j ⟨GateOp.or, []⟩ := by
      intro j hj
      have hidx : baseTop - n + j = bp.1.length + j := by simp [baseTop]
      rw [hidx]
      simp only [gateAt, D, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hfun : ∀ z2 : Fin n → Bool,
        circuitFun n D z2 =
          decide (∃ p4 l4 : Fin N, I p4 l4 ∧
            z2 (Fin.castAdd N p4) = true ∧ z2 (Fin.natAdd N l4) = true) := by
      intro z2
      unfold circuitFun Circuit.eval
      change (D.wires (List.ofFn z2)).getD top.2 false = _
      rw [orChainAux_eval n baseTop w0 ws D hR (List.ofFn z2) (by simp) (by simp [baseTop])
          hslice_top (by simp [D, baseTop, htop_len, hwslen])]
      have h1 : ((D.wires (List.ofFn z2)).getD w0 false ||
          ws.any (fun w => (D.wires (List.ofFn z2)).getD w false)) =
          bp.2.any (fun w => (D.wires (List.ofFn z2)).getD w false) := by
        rw [hws]; rfl
      rw [h1, hbp_eval.1 z2]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, List.mem_finRange, true_and]
      constructor
      · rintro ⟨p, hp, l, hI, hl⟩; exact ⟨p, l, hI, hp, hl⟩
      · rintro ⟨p, l, hI, hp, hl⟩; exact ⟨p, hp, l, hI, hl⟩
    have hRK : IsReadK n D 1 := by
      intro S hpi
      have hT := hpi.1
      rw [hfun, decide_eq_true_iff] at hT
      rcases hT with ⟨p, l, hI, hpS, hlS⟩
      simp only [setInput, decide_eq_true_eq] at hpS hlS
      let u : Fin n := Fin.castAdd N p
      let v : Fin n := Fin.natAdd N l
      have hSeq : S = {u, v} := by
        have hsub : ({u, v} : Finset (Fin n)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hpS
          · exact hlS
        by_contra hne
        have hss : ({u, v} : Finset (Fin n)) ∈ S.ssubsets :=
          Finset.mem_ssubsets.mpr ⟨hsub, fun h => hne (Finset.Subset.antisymm h hsub)⟩
        have hfalse := hpi.2 {u, v} hss
        rw [hfun, decide_eq_false_iff_not] at hfalse
        exact hfalse ⟨p, l, hI, by simp [setInput, u], by simp [setInput, v]⟩
      subst hSeq
      unfold readsAtMost
      rw [setList_pair u v (by simp [u, v]; omega), List.any_eq_true]
      refine ⟨[1, 1], ?_, by simp⟩
      rcases hbp_eval.2 p (List.mem_finRange p) l hI with ⟨w, hw, hmem⟩
      change [1, 1] ∈ (readVectors D n [p.val, N + l.val] 1).getD top.2 []
      apply orChainAux_rv_mem n baseTop w0 ws D hR [p.val, N + l.val] 1 [1, 1]
        (by simp [baseTop]) hslice_top (by simp [D, baseTop, htop_len, hwslen])
      rw [hws, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Or.inl hmem
      · exact Or.inr ⟨w, hw, hmem⟩
    exact ⟨D, hAO, hfun, hRK, hDsize⟩

end UpperBound

end PEqualNP.Outside.L_meta_2239

theorem PEqualNP.Outside.L_meta_2239 : ∀ (q N : ℕ) (I : Fin N → Fin N → Prop) [DecidableRel I], 2 ≤ q → N = q ^ 2 + q + 1 → (∀ l : Fin N, (Finset.univ.filter (fun p => I p l)).card = q + 1) → (∀ p1 p2 : Fin N, p1 ≠ p2 → ∃! l1 : Fin N, I p1 l1 ∧ I p2 l1) → (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 (N + N) C → (∀ z : Fin (N + N) → Bool, PEqualNP.MetaComplexity.circuitFun (N + N) C z = decide (∃ p3 l3 : Fin N, I p3 l3 ∧ z (Fin.castAdd N p3) = true ∧ z (Fin.natAdd N l3) = true)) → PEqualNP.ReadK.IsReadK (N + N) C 1 → N * (q + 2) ≤ C.size + 1) ∧ (∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.TopForm.IsAO2 (N + N) D ∧ (∀ z2 : Fin (N + N) → Bool, PEqualNP.MetaComplexity.circuitFun (N + N) D z2 = decide (∃ p4 l4 : Fin N, I p4 l4 ∧ z2 (Fin.castAdd N p4) = true ∧ z2 (Fin.natAdd N l4) = true)) ∧ PEqualNP.ReadK.IsReadK (N + N) D 1 ∧ D.size + 1 = N * (q + 2)) := by
  intro q N I _ hq hN hline hpair
  exact ⟨fun C hAO hfun hRK => PEqualNP.Outside.L_meta_2239.lower_bound I hq hN hline hpair C hAO hfun hRK,
    PEqualNP.Outside.L_meta_2239.upper_bound I hq hN hline hpair⟩
