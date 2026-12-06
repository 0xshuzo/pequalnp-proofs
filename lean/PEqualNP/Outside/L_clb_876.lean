import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_876

open PEqualNP.CircuitLowerBounds

private def idx (i j : ℕ) := j.choose 2 + i

private lemma idx_lt {i j n : ℕ} (h : i < j) (hj : j < n) : idx i j < n.choose 2 := by
  have H := Nat.choose_le_choose 2 hj
  rw [Nat.choose_succ_succ, Nat.choose_one_right] at H
  change j + j.choose 2 ≤ n.choose 2 at H
  unfold idx
  omega

private def clique (n k : ℕ) (x : List Bool) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card = k ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j → x.getD (idx i j) false = true

private lemma clique_spec (n k : ℕ) (x : List Bool) : clique n k x ↔
    ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
      x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
  classical
  constructor
  · rintro ⟨S, hs, hc, he⟩
    let f : (i : ℕ) → i ∈ S → Fin n := fun i hi => ⟨i, Finset.mem_range.mp (hs hi)⟩
    refine ⟨S.attach.image (fun a => f a.1 a.2), ?_, ?_⟩
    · rw [Finset.card_image_of_injective, Finset.card_attach, hc]
      intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
    · intro i hi j hj hij
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      simpa [idx, Nat.choose_two_right, f] using he a a.2 b b.2 hij
  · rintro ⟨S, hc, he⟩
    refine ⟨S.image Fin.val, ?_, by rwa [Finset.card_image_of_injective _ Fin.val_injective], ?_⟩
    · intro i hi
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr a.isLt
    · intro i hi j hj hij
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      simpa [idx, Nat.choose_two_right] using he a ha b hb hij

private def padded (a b : ℕ) (x : List Bool) := x ++ List.replicate (b-a) true

private lemma pad_clique {m n k : ℕ} (hm : m ≤ n) (hk : 3 + (n-m) = k)
    (x : List Bool) (hx : x.length = m.choose 2) :
    clique n k (padded (m.choose 2) (n.choose 2) x) ↔ clique m 3 x := by
  classical
  let U := Finset.range n \ Finset.range m
  have sub : Finset.range m ⊆ Finset.range n := Finset.range_mono hm
  have cu : U.card = n-m := by simp [U, Finset.card_sdiff_of_subset sub]
  have small (i j : ℕ) (hi : i < j) (hj : j < m) :
      (padded (m.choose 2) (n.choose 2) x).getD (idx i j) false = x.getD (idx i j) false := by
    have h : idx i j < x.length := hx ▸ idx_lt hi hj
    simp [padded, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  constructor
  · rintro ⟨S, hs, hc, he⟩
    have hsub : S \ Finset.range m ⊆ U := fun i hi =>
      Finset.mem_sdiff.mpr ⟨hs (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
    have hcard := Finset.card_le_card hsub
    have hsum := Finset.card_sdiff_add_card_inter S (Finset.range m)
    obtain ⟨T, ht, hcT⟩ := Finset.exists_subset_card_eq (s := S ∩ Finset.range m)
      (n := 3) (by omega)
    refine ⟨T, fun i hi => (Finset.mem_inter.mp (ht hi)).2, hcT, ?_⟩
    intro i hi j hj hij
    obtain ⟨hiS, _⟩ := Finset.mem_inter.mp (ht hi)
    obtain ⟨hjS, hjm⟩ := Finset.mem_inter.mp (ht hj)
    rw [← small i j hij (Finset.mem_range.mp hjm)]
    exact he i hiS j hjS hij
  · rintro ⟨T, ht, hc, he⟩
    have du : Disjoint T U := Finset.disjoint_left.mpr fun i hi hu =>
      (Finset.mem_sdiff.mp hu).2 (ht hi)
    refine ⟨T ∪ U, Finset.union_subset (ht.trans sub) Finset.sdiff_subset,
      by rwa [Finset.card_union_of_disjoint du, hc, cu], ?_⟩
    intro i hi j hj hij
    by_cases h : j < m
    · have mem (v : ℕ) (hv : v ∈ T ∪ U) (hvm : v < m) : v ∈ T :=
        (Finset.mem_union.mp hv).resolve_right fun hu =>
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_range.mpr hvm)
      rw [small i j hij h]
      exact he i (mem i hi (hij.trans h)) j (mem j hj h) hij
    · have hjn := (Finset.union_subset (ht.trans sub) (Finset.sdiff_subset : U ⊆ Finset.range n)) hj
      have H := idx_lt hij (Finset.mem_range.mp hjn)
      have H' : x.length ≤ idx i j := by
        have := Nat.choose_le_choose 2 (Nat.le_of_not_gt h)
        unfold idx
        omega
      simp [padded, List.getD_eq_getElem?_getD, List.getElem?_append_right H',
        show idx i j - x.length < n.choose 2 - m.choose 2 by omega]

private def src (a b i : ℕ) : Bool ⊕ ℕ :=
  if i < b then if i < a then .inr i else .inl true
  else if i < 2*b then if i-b < a then .inr (a+(i-b)) else .inl false
  else .inr (2*a+(i-2*b))

private def dual (x : List Bool) := x ++ x.map (!·)

private lemma app {α : Type} (u v : List α) (i : ℕ) (d : α) :
    (u ++ v).getD i d = if i < u.length then u.getD i d else v.getD (i-u.length) d := by
  split <;> rename_i h
  · exact List.getD_append _ _ _ _ h
  · exact List.getD_append_right _ _ _ _ (by omega)

private lemma src_val {a b : ℕ} (hab : a ≤ b) (x t : List Bool) (hx : x.length = a) (i : ℕ) :
    ((dual (padded a b x)) ++ t).getD i false =
      (src a b i).elim id (fun j => (dual x ++ t).getD j false) := by
  simp only [src]
  split <;> split
  all_goals try split
  all_goals simp (disch := omega) only [Sum.elim_inl, Sum.elim_inr, id_eq, dual, padded,
    List.map_append, List.map_replicate, app, List.length_append, List.length_map,
    List.length_replicate, hx, show a + (b-a) = b by omega, ite_eq_left, ite_eq_right,
    Nat.add_sub_cancel_left, List.getD_replicate, Bool.not_true]
  congr 1
  omega

private lemma src_depth {a b : ℕ} (_hab : a ≤ b) (t : List ℕ) (i : ℕ) :
    (List.replicate (2*b) 0 ++ t).getD i 0 =
      (src a b i).elim (fun _ => 0) (fun j => (List.replicate (2*a) 0 ++ t).getD j 0) := by
  unfold src
  split <;> split
  all_goals try split
  all_goals simp (disch := omega) only [Sum.elim_inl, Sum.elim_inr, app, List.length_replicate,
    ite_eq_left, ite_eq_right, List.getD_replicate, Nat.add_sub_cancel_left]

private def neutral : GateOp → Bool
  | .and => true
  | _ => false

private def expand (a : ℕ) (op : GateOp) : Bool ⊕ ℕ → List ℕ
  | .inr j => [j]
  | .inl v => if v = neutral op then [] else [0,a]

private def trans (a b : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.flatMap fun i => expand a g.op (src a b i)⟩

private lemma pair_val {a : ℕ} (ha : 0 < a) (x t : List Bool) (hx : x.length = a) :
    (dual x ++ t).getD a false = !((dual x ++ t).getD 0 false) := by
  simp (disch := omega) only [dual, app, hx, List.length_map, List.length_append, ite_eq_left,
    ite_eq_right, Nat.sub_self]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < x.length by omega)]

private lemma gate_val {a b : ℕ} (hab : a ≤ b) (ha : 0 < a) (x t : List Bool)
    (hx : x.length = a) (g : Gate) (hop : g.op = .and ∨ g.op = .or) :
    (trans a b g).op.eval ((trans a b g).inputs.map fun i => (dual x ++ t).getD i false) =
    g.op.eval (g.inputs.map fun i => (dual (padded a b x) ++ t).getD i false) := by
  obtain ⟨op, l⟩ := g
  change op = _ ∨ op = _ at hop
  rcases hop with rfl | rfl
  all_goals
    simp only [trans, GateOp.eval]
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.map_append, List.map_cons, src_val hab x t hx i]
      first | rw [List.all_append, ih] | rw [List.any_append, ih]
      cases h : src a b i with
      | inr j => simp [expand]
      | inl v =>
        cases v <;> cases H : (dual x ++ t).getD 0 false <;>
          simp only [expand, neutral, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
            List.map_cons, List.map_nil, List.all_cons, List.any_cons,
            List.all_nil, List.any_nil, Sum.elim_inl, id_eq, pair_val ha x t hx, H] <;> simp

private def height (l : List ℕ) (d : List ℕ) :=
  (l.map fun i => d.getD i 0).foldr max 0

private lemma height_app (l r d : List ℕ) :
    height (l ++ r) d = max (height l d) (height r d) := by
  induction l with
  | nil => simp [height]
  | cons i l ih => simpa [height, max_assoc] using congrArg (max (d.getD i 0)) ih

private lemma gate_depth {a b : ℕ} (hab : a ≤ b) (ha : 0 < a) (t : List ℕ) (g : Gate) :
    height (trans a b g).inputs (List.replicate (2*a) 0 ++ t) =
    height g.inputs (List.replicate (2*b) 0 ++ t) := by
  obtain ⟨op,l⟩ := g
  change height (l.flatMap _) _ = height l _
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, height_app, ih]
    change max _ _ = max ((List.replicate (2*b) 0 ++ t).getD i 0) _
    congr 1
    rw [src_depth hab]
    cases src a b i with
    | inr j => simp [expand, height]
    | inl v =>
      simp only [expand]
      split <;> simp (disch := omega) only [height, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil, app, List.length_replicate, ite_eq_left, List.getD_replicate, max_self,
        Sum.elim_inl]

private def run {α : Type} (step : Gate → List α → α) (gs : List Gate) (w : List α) :=
  gs.foldl (fun l g => l ++ [step g l]) w

private lemma simulate {α : Type} (step : Gate → List α → α) (a b : ℕ) (u v : List α)
    (gs : List Gate) (h : ∀ g ∈ gs, ∀ t : List α, step (trans a b g) (u ++ t) = step g (v ++ t))
    (t : List α) : ∃ r : List α, run step (gs.map (trans a b)) (u ++ t) = u ++ r ∧
      run step gs (v ++ t) = v ++ r := by
  induction gs generalizing t with
  | nil => exact ⟨t, rfl, rfl⟩
  | cons g gs ih =>
    simpa only [run, List.map_cons, List.foldl_cons, h g List.mem_cons_self t,
      List.append_assoc] using ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
        (t ++ [step g (v ++ t)])

private def red (a b : ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.map (trans a b), 2*a+(C.output-2*b)⟩

private lemma out_src {a b : ℕ} (C : Circuit) (ho : 2*b ≤ C.output) :
    src a b C.output = .inr (red a b C).output := by
  simp only [src, ite_eq_right (show ¬ C.output < b by omega), ite_eq_right (Nat.not_lt.mpr ho), red]

private lemma red_eval {a b : ℕ} (hab : a ≤ b) (ha : 0 < a) (C : Circuit) (ho : 2*b ≤ C.output)
    (ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or) (x : List Bool) (hx : x.length = a) :
    (red a b C).eval (dual x) = C.eval (dual (padded a b x)) := by
  let step (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
  obtain ⟨r, hu, hv⟩ := simulate step a b (dual x) (dual (padded a b x)) C.gates
    (fun g hg t => gate_val hab ha x t hx g (ops g hg)) []
  simp only [List.append_nil] at hu hv
  change (run step (C.gates.map (trans a b)) _).getD _ _ = (run step _ _).getD _ _
  rw [hu, hv, src_val hab x r hx, out_src C ho]
  rfl

private lemma red_depth {a b : ℕ} (hab : a ≤ b) (ha : 0 < a) (C : Circuit) (ho : 2*b ≤ C.output) :
    (red a b C).depth (2*a) = C.depth (2*b) := by
  let step (g : Gate) (w : List ℕ) := height g.inputs w + 1
  obtain ⟨r, hu, hv⟩ := simulate step a b (List.replicate (2*a) 0) (List.replicate (2*b) 0)
    C.gates (fun g _ t => congrArg (· + 1) (gate_depth hab ha t g)) []
  simp only [List.append_nil] at hu hv
  change (run step (C.gates.map (trans a b)) _).getD _ _ = (run step _ _).getD _ _
  rw [hu, hv, src_depth hab, out_src C ho]
  rfl

end PEqualNP.Outside.L_clb_876

open PEqualNP.Outside.L_clb_876

theorem PEqualNP.Outside.L_clb_876 : ((∃ n0 : ℕ, ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), n0 ≤ n →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = 3 ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  n.choose 3 ≤ 2 * C.size) →
∃ n0 : ℕ, ∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ k → k ≤ n → n0 ≤ n - k + 3 →
  (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
  C.depth (2 * n.choose 2) ≤ 3 →
  (2 * n.choose 2 ≤ C.output ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[C.output - 2 * n.choose 2]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.and) →
  (∀ x : List Bool, x.length = n.choose 2 →
    (C.eval (x ++ x.map (fun b => !b)) = true ↔
      ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        x.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  (n - k + 3).choose 3 ≤ 2 * C.size) := by
  rintro ⟨n0, H⟩
  refine ⟨n0, ?_⟩
  intro n k C hk hkn hn ops hd hout he
  let m := n-k+3
  have hm : m ≤ n := by dsimp [m]; omega
  let a := m.choose 2
  let b := n.choose 2
  have hab : a ≤ b := Nat.choose_le_choose 2 hm
  have ha : 0 < a := Nat.choose_pos (by dsimp [m]; omega)
  obtain ⟨ho, g, hg, hgo⟩ := hout
  let D := red a b C
  have bound := H m D hn
  have hopD : ∀ f ∈ D.gates, f.op = .and ∨ f.op = .or := by
    intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact ops p hp
  have dep : D.depth (2*a) ≤ 3 := (red_depth hab ha C ho).le.trans hd
  have hoD : 2*a ≤ D.output := Nat.le_add_right _ _
  have hgD : D.gates[D.output-2*a]? = some (trans a b g) := by
    change (C.gates.map _)[2*a+(C.output-2*b)-2*a]? = _
    simp only [Nat.add_sub_cancel_left, List.getElem?_map]
    rw [hg]
    rfl
  apply (show 2 * D.size = 2 * C.size by simp [D, red, CircuitLowerBounds.Circuit.size]) ▸
    bound hopD dep ⟨hoD, trans a b g, hgD, hgo⟩
  intro x hx
  have hy : (padded a b x).length = b := by simp [padded, hx, ← show a = m.choose 2 from rfl]; omega
  rw [← clique_spec]
  change D.eval (dual x) = true ↔ _
  rw [red_eval hab ha C ho ops x hx, show C.eval (dual (padded a b x)) = true ↔
      clique n k (padded a b x) from (he _ hy).trans (clique_spec ..).symm]
  exact pad_clique hm (by dsimp [m]; omega) x hx
