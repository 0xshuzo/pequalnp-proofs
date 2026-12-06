import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25650

open scoped Classical

section Tree

variable {n : Nat} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (root : Fin n)

noncomputable def depth (v : Fin n) : Nat := T.dist root v

noncomputable def pathToRoot (v : Fin n) : T.Walk v root :=
  (hT.existsUnique_path v root).choose

lemma pathToRoot_isPath (v : Fin n) : (pathToRoot T hT root v).IsPath :=
  (hT.existsUnique_path v root).choose_spec.1

lemma pathToRoot_unique (v : Fin n) (p : T.Walk v root) (hp : p.IsPath) :
    p = pathToRoot T hT root v :=
  (hT.existsUnique_path v root).choose_spec.2 p hp

lemma pathToRoot_length (v : Fin n) : (pathToRoot T hT root v).length = depth T root v := by
  obtain ⟨p, hp, hlen⟩ := (hT.connected v root).exists_path_of_dist
  have h1 : p = pathToRoot T hT root v := pathToRoot_unique T hT root v p hp
  rw [← h1, hlen, depth, SimpleGraph.dist_comm]

include hT in
lemma depth_lt_n (v : Fin n) : depth T root v < n := by
  have hnodup := (pathToRoot_isPath T hT root v).support_nodup
  have hlen : (pathToRoot T hT root v).support.length ≤ Fintype.card (Fin n) :=
    hnodup.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin, pathToRoot_length T hT root v] at hlen
  omega

lemma depth_root : depth T root root = 0 := by
  simp [depth]

include hT in
lemma depth_eq_zero_iff (v : Fin n) : depth T root v = 0 ↔ v = root := by
  rw [depth, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  have hr : T.Reachable root v := hT.connected root v
  simp [hr, eq_comm]

noncomputable def children (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun c => T.Adj v c ∧ depth T root c = depth T root v + 1)

lemma mem_children_iff (v c : Fin n) :
    c ∈ children T root v ↔ T.Adj v c ∧ depth T root c = depth T root v + 1 := by
  simp [children]

include hT in
lemma depth_lt_of_mem_children {v c : Fin n} (hc : c ∈ children T root v) :
    n - depth T root c < n - depth T root v := by
  have h1 := (mem_children_iff T root v c).mp hc
  have h2 := depth_lt_n T hT root c
  omega

include hT in
lemma tree_ind (P : Fin n → Prop)
    (hstep : ∀ v, (∀ u ∈ children T root v, P u) → P v) : ∀ v, P v := by
  intro v
  suffices ∀ k (x : Fin n), n - depth T root x = k → P x from
    this (n - depth T root v) v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hx
    apply hstep x
    intro u hu
    apply ih (n - depth T root u)
    · have := depth_lt_of_mem_children T hT root hu
      omega
    · rfl

lemma pathToRoot_root : pathToRoot T hT root root = SimpleGraph.Walk.nil :=
  (pathToRoot_unique T hT root root SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm

include hT in
lemma exists_parent_of_ne_root {v : Fin n} (hv : v ≠ root) :
    ∃ p : Fin n, v ∈ children T root p := by
  generalize hq : pathToRoot T hT root v = q
  have hqp : q.IsPath := hq ▸ pathToRoot_isPath T hT root v
  cases q with
  | nil => exact absurd rfl hv
  | @cons _ p _ hadj q' =>
    have hq'p : q'.IsPath := hqp.of_cons
    have hq'eq : q' = pathToRoot T hT root p := pathToRoot_unique T hT root p q' hq'p
    refine ⟨p, (mem_children_iff T root p v).mpr ⟨hadj.symm, ?_⟩⟩
    have hlen1 := pathToRoot_length T hT root v
    have hlen2 := pathToRoot_length T hT root p
    rw [hq, SimpleGraph.Walk.length_cons, hq'eq, hlen2] at hlen1
    omega

lemma pathToRoot_eq_cons_of_mem_children {p v : Fin n} (hv : v ∈ children T root p) :
    ∃ hadj : T.Adj v p, pathToRoot T hT root v = SimpleGraph.Walk.cons hadj (pathToRoot T hT root p) := by
  have ⟨hadj, hdep⟩ := (mem_children_iff T root p v).mp hv
  refine ⟨hadj.symm, (pathToRoot_unique T hT root v _ ?_).symm⟩
  rw [SimpleGraph.Walk.cons_isPath_iff]
  refine ⟨pathToRoot_isPath T hT root p, ?_⟩
  intro hmem
  have hsub := (pathToRoot_isPath T hT root p).dropUntil hmem
  have hdrop := pathToRoot_unique T hT root v ((pathToRoot T hT root p).dropUntil v hmem) hsub
  have hlen : ((pathToRoot T hT root p).dropUntil v hmem).length ≤ (pathToRoot T hT root p).length :=
    SimpleGraph.Walk.length_dropUntil_le_length _ _
  rw [hdrop, pathToRoot_length, pathToRoot_length] at hlen
  omega

include hT in
lemma parent_unique {p₁ p₂ v : Fin n} (h1 : v ∈ children T root p₁) (h2 : v ∈ children T root p₂) :
    p₁ = p₂ := by
  obtain ⟨hadj1, heq1⟩ := pathToRoot_eq_cons_of_mem_children T hT root h1
  obtain ⟨hadj2, heq2⟩ := pathToRoot_eq_cons_of_mem_children T hT root h2
  have h : SimpleGraph.Walk.cons hadj1 (pathToRoot T hT root p₁) =
      SimpleGraph.Walk.cons hadj2 (pathToRoot T hT root p₂) := heq1.symm.trans heq2
  have hsnd := congrArg SimpleGraph.Walk.snd h
  simpa using hsnd

noncomputable def parent (v : Fin n) : Fin n :=
  if hv : v = root then root else (exists_parent_of_ne_root T hT root hv).choose

lemma mem_children_parent {v : Fin n} (hv : v ≠ root) :
    v ∈ children T root (parent T hT root v) := by
  simp only [parent]
  have : (if hv : v = root then root else (exists_parent_of_ne_root T hT root hv).choose) =
      (exists_parent_of_ne_root T hT root hv).choose := by
    split_ifs with h
    · exact absurd h hv
    · rfl
  rw [this]
  exact (exists_parent_of_ne_root T hT root hv).choose_spec

lemma neRootOfMemChildren {p v : Fin n} (hv : v ∈ children T root p) : v ≠ root := by
  intro heq
  have h := ((mem_children_iff T root p v).mp hv).2
  rw [heq, depth_root] at h
  omega

lemma parent_eq_of_mem_children {p v : Fin n} (hv : v ∈ children T root p) :
    parent T hT root v = p :=
  parent_unique T hT root (mem_children_parent T hT root (neRootOfMemChildren T root hv)) hv

lemma adj_parent {v : Fin n} (hv : v ≠ root) : T.Adj (parent T hT root v) v :=
  ((mem_children_iff T root _ v).mp (mem_children_parent T hT root hv)).1

lemma depth_eq_depth_parent_add_one {v : Fin n} (hv : v ≠ root) :
    depth T root v = depth T root (parent T hT root v) + 1 :=
  ((mem_children_iff T root _ v).mp (mem_children_parent T hT root hv)).2

def inSubtree (v x : Fin n) : Prop :=
  v ∈ (pathToRoot T hT root x).support

lemma inSubtree_refl (v : Fin n) : inSubtree T hT root v v :=
  SimpleGraph.Walk.start_mem_support _

lemma inSubtree_root (x : Fin n) : inSubtree T hT root root x :=
  SimpleGraph.Walk.end_mem_support _

lemma pathToRoot_dropUntil {v x : Fin n} (h : inSubtree T hT root v x) :
    (pathToRoot T hT root x).dropUntil v h = pathToRoot T hT root v :=
  pathToRoot_unique T hT root v _ ((pathToRoot_isPath T hT root x).dropUntil h)

lemma inSubtree_trans {u v x : Fin n} (h1 : inSubtree T hT root u v) (h2 : inSubtree T hT root v x) :
    inSubtree T hT root u x := by
  have hdrop := pathToRoot_dropUntil T hT root h2
  rw [inSubtree, ← hdrop] at h1
  exact SimpleGraph.Walk.support_dropUntil_subset_support _ _ h1

lemma depth_le_of_inSubtree {v x : Fin n} (h : inSubtree T hT root v x) :
    depth T root v ≤ depth T root x := by
  have hlen : ((pathToRoot T hT root x).dropUntil v h).length ≤ (pathToRoot T hT root x).length :=
    SimpleGraph.Walk.length_dropUntil_le_length _ _
  rw [pathToRoot_dropUntil T hT root h, pathToRoot_length, pathToRoot_length] at hlen
  exact hlen

lemma eq_of_inSubtree_of_depth_eq {v x : Fin n} (h : inSubtree T hT root v x)
    (hd : depth T root v = depth T root x) : v = x := by
  have hspec := SimpleGraph.Walk.take_spec (pathToRoot T hT root x) h
  have hlen := congrArg SimpleGraph.Walk.length hspec
  rw [SimpleGraph.Walk.length_append, pathToRoot_dropUntil T hT root h,
    pathToRoot_length, pathToRoot_length, hd] at hlen
  have ht0 : ((pathToRoot T hT root x).takeUntil v h).length = 0 := by omega
  exact (SimpleGraph.Walk.eq_of_length_eq_zero ht0).symm

lemma inSubtree_antisymm {u v : Fin n} (h1 : inSubtree T hT root u v) (h2 : inSubtree T hT root v u) :
    u = v :=
  eq_of_inSubtree_of_depth_eq T hT root h1
    (le_antisymm (depth_le_of_inSubtree T hT root h1) (depth_le_of_inSubtree T hT root h2))

lemma inSubtree_parent {v : Fin n} (hv : v ≠ root) :
    inSubtree T hT root (parent T hT root v) v := by
  obtain ⟨hadj, heq⟩ := pathToRoot_eq_cons_of_mem_children T hT root (mem_children_parent T hT root hv)
  rw [inSubtree, heq, SimpleGraph.Walk.support_cons]
  exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)

lemma inSubtree_parent_of_inSubtree_of_ne {v x : Fin n} (h : inSubtree T hT root v x) (hne : x ≠ v) :
    inSubtree T hT root v (parent T hT root x) := by
  have hxne : x ≠ root := by
    intro hxr
    have h1 := depth_le_of_inSubtree T hT root h
    rw [hxr, depth_root] at h1
    have h2 : v = root := (depth_eq_zero_iff T hT root v).mp (by omega)
    exact hne (hxr.trans h2.symm)
  obtain ⟨hadj, heq⟩ := pathToRoot_eq_cons_of_mem_children T hT root (mem_children_parent T hT root hxne)
  rw [inSubtree, heq, SimpleGraph.Walk.support_cons] at h
  rcases List.mem_cons.mp h with rfl | hmem
  · exact absurd rfl hne
  · exact hmem

lemma inSubtree_iff_eq_or_exists_child (v x : Fin n) :
    inSubtree T hT root v x ↔ x = v ∨ ∃ c ∈ children T root v, inSubtree T hT root c x := by
  constructor
  · intro h
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right
      suffices ∀ (k : Nat) (y : Fin n), depth T root y = k →
          inSubtree T hT root v y → y ≠ v → ∃ c ∈ children T root v, inSubtree T hT root c y by
        exact this (depth T root x) x rfl h hxv
      intro k
      induction k with
      | zero =>
        intro y hy hvy hne
        have hyr : y = root := (depth_eq_zero_iff T hT root y).mp hy
        have h1 := depth_le_of_inSubtree T hT root hvy
        rw [hyr, depth_root] at h1
        have hv0 : v = root := (depth_eq_zero_iff T hT root v).mp (by omega)
        exact absurd (hyr.trans hv0.symm) hne
      | succ k ih =>
        intro y hy hvy hne
        have hyr : y ≠ root := by
          intro h0
          rw [h0, depth_root] at hy
          omega
        have hp : inSubtree T hT root v (parent T hT root y) :=
          inSubtree_parent_of_inSubtree_of_ne T hT root hvy hne
        by_cases hpv : parent T hT root y = v
        · refine ⟨y, hpv ▸ mem_children_parent T hT root hyr, inSubtree_refl T hT root y⟩
        · have hdp : depth T root (parent T hT root y) = k := by
            have := depth_eq_depth_parent_add_one T hT root hyr
            omega
          obtain ⟨c, hc, hcp⟩ := ih (parent T hT root y) hdp hp hpv
          exact ⟨c, hc, inSubtree_trans T hT root hcp (inSubtree_parent T hT root hyr)⟩
  · rintro (rfl | ⟨c, hc, hcx⟩)
    · exact inSubtree_refl T hT root x
    · have hvp : parent T hT root c = v := parent_eq_of_mem_children T hT root hc
      have hcr : c ≠ root := neRootOfMemChildren T root hc
      exact inSubtree_trans T hT root (hvp ▸ inSubtree_parent T hT root hcr) hcx

lemma inSubtree_of_inSubtree_of_depth_le {u v x : Fin n}
    (hu : inSubtree T hT root u x) (hv : inSubtree T hT root v x)
    (hle : depth T root u ≤ depth T root v) : inSubtree T hT root u v := by
  suffices ∀ (k : Nat) (y : Fin n), depth T root y = k →
      inSubtree T hT root u y → inSubtree T hT root v y → inSubtree T hT root u v by
    exact this (depth T root x) x rfl hu hv
  intro k
  induction k with
  | zero =>
    intro y hy huy hvy
    have hyr : y = root := (depth_eq_zero_iff T hT root y).mp hy
    have hu0 := depth_le_of_inSubtree T hT root huy
    have hv0 := depth_le_of_inSubtree T hT root hvy
    rw [hyr, depth_root] at hu0 hv0
    have hur : u = root := (depth_eq_zero_iff T hT root u).mp (by omega)
    have hvr : v = root := (depth_eq_zero_iff T hT root v).mp (by omega)
    rw [hur, hvr]
    exact inSubtree_refl T hT root root
  | succ k ih =>
    intro y hy huy hvy
    by_cases hyv : y = v
    · rw [← hyv]; exact huy
    · have hyr : y ≠ root := by
        intro h0; rw [h0, depth_root] at hy; omega
      have hvp := inSubtree_parent_of_inSubtree_of_ne T hT root hvy hyv
      have hyu : y ≠ u := by
        intro h0
        rw [h0] at hvy
        have hvle := depth_le_of_inSubtree T hT root hvy
        exact hyv (h0.trans (eq_of_inSubtree_of_depth_eq T hT root hvy (by omega)).symm)
      have hup := inSubtree_parent_of_inSubtree_of_ne T hT root huy hyu
      have hdp : depth T root (parent T hT root y) = k := by
        have := depth_eq_depth_parent_add_one T hT root hyr
        omega
      exact ih (parent T hT root y) hdp hup hvp

lemma eq_of_mem_children_of_inSubtree {v c₁ c₂ x : Fin n}
    (h1 : c₁ ∈ children T root v) (h2 : c₂ ∈ children T root v)
    (hx1 : inSubtree T hT root c₁ x) (hx2 : inSubtree T hT root c₂ x) : c₁ = c₂ := by
  have hd1 := ((mem_children_iff T root v c₁).mp h1).2
  have hd2 := ((mem_children_iff T root v c₂).mp h2).2
  have h12 := inSubtree_of_inSubtree_of_depth_le T hT root hx1 hx2 (by omega)
  exact eq_of_inSubtree_of_depth_eq T hT root h12 (by omega)

include hT in
lemma children_eq_empty_of_deg_one {v : Fin n}
    (hdeg : (Finset.univ.filter (fun u => T.Adj v u)).card = 1)
    (hne : v ≠ root) : children T root v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro c hc
  have h1 := (mem_children_iff T root v c).mp hc
  have h2 := mem_children_parent T hT root hne
  have h3 := (mem_children_iff T root _ v).mp h2
  have hcp : c ≠ parent T hT root v := by
    intro heq
    rw [heq] at h1
    omega
  have hsub : ({c, parent T hT root v} : Finset (Fin n)) ⊆ Finset.univ.filter (fun u => T.Adj v u) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hu with rfl | rfl
    · exact h1.1
    · exact h3.1.symm
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hcp, hdeg] at hcard
  omega

noncomputable def subtreeVerts (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => inSubtree T hT root v x)

lemma mem_subtreeVerts_iff (v x : Fin n) : x ∈ subtreeVerts T hT root v ↔ inSubtree T hT root v x := by
  simp [subtreeVerts]

lemma subtreeVerts_root : subtreeVerts T hT root root = Finset.univ := by
  ext x
  simp [subtreeVerts, inSubtree_root]

lemma subtreeVerts_erase_eq_biUnion (v : Fin n) :
    (subtreeVerts T hT root v).erase v = (children T root v).biUnion (subtreeVerts T hT root) := by
  ext x
  simp only [Finset.mem_erase, mem_subtreeVerts_iff, Finset.mem_biUnion]
  rw [inSubtree_iff_eq_or_exists_child T hT root v x]
  constructor
  · rintro ⟨hne, rfl | hex⟩
    · exact absurd rfl hne
    · exact hex
  · rintro ⟨c, hc, hcx⟩
    refine ⟨?_, Or.inr ⟨c, hc, hcx⟩⟩
    intro hxv
    subst hxv
    have hd1 := ((mem_children_iff T root x c).mp hc).2
    have hd2 := depth_le_of_inSubtree T hT root hcx
    omega

lemma subtreeVerts_disjoint_children (v : Fin n) :
    Set.PairwiseDisjoint (↑(children T root v) : Set (Fin n)) (subtreeVerts T hT root) := by
  intro c₁ hc₁ c₂ hc₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_subtreeVerts_iff] at hx1 hx2
  exact hne (eq_of_mem_children_of_inSubtree T hT root hc₁ hc₂ hx1 hx2)

noncomputable def edgeToParent (v : Fin n) : Fin n × Fin n :=
  (min v (parent T hT root v), max v (parent T hT root v))

noncomputable def edgeWeight (w : Fin n × Fin n → Nat) (v : Fin n) : Nat :=
  w (edgeToParent T hT root v)

noncomputable def edgeCost (c : Fin n → Nat) (U : Finset (Fin n)) (v : Fin n) : Nat :=
  if (v ∈ U ∧ parent T hT root v ∉ U) ∨ (parent T hT root v ∈ U ∧ v ∉ U) then c v else 0

noncomputable def cutCost (c : Fin n → Nat) (U : Finset (Fin n)) : Nat :=
  ∑ v ∈ Finset.univ.erase root, edgeCost T hT root c U v

noncomputable def subCutCost (c : Fin n → Nat) (U : Finset (Fin n)) (v : Fin n) : Nat :=
  ∑ x ∈ (subtreeVerts T hT root v).erase v, edgeCost T hT root c U x

lemma sum_edges_eq_cutCost (w : Fin n × Fin n → Nat) (U : Finset (Fin n)) :
    (∑ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2),
      if ((e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)) then w e else 0) =
    cutCost T hT root (edgeWeight T hT root w) U := by
  symm
  refine Finset.sum_bij (fun v _ => edgeToParent T hT root v) ?_ ?_ ?_ ?_
  · intro v hv
    have hvne : v ≠ root := (Finset.mem_erase.mp hv).1
    have hadj := adj_parent T hT root hvne
    have hne : v ≠ parent T hT root v := hadj.ne.symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, edgeToParent]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨hlt, hadj.symm⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact ⟨hgt, hadj⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have hv1 : v₁ ≠ root := (Finset.mem_erase.mp hv₁).1
    have hv2 : v₂ ≠ root := (Finset.mem_erase.mp hv₂).1
    have h1 := depth_eq_depth_parent_add_one T hT root hv1
    have h2 := depth_eq_depth_parent_add_one T hT root hv2
    simp only [edgeToParent, Prod.mk.injEq] at heq
    have hpair : ({v₁, parent T hT root v₁} : Set (Fin n)) = {v₂, parent T hT root v₂} := by
      have hm1 : ({min v₁ (parent T hT root v₁), max v₁ (parent T hT root v₁)} : Set (Fin n)) =
          {v₁, parent T hT root v₁} := by
        rcases le_total v₁ (parent T hT root v₁) with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp [min_eq_right h, max_eq_left h, Set.pair_comm]
      have hm2 : ({min v₂ (parent T hT root v₂), max v₂ (parent T hT root v₂)} : Set (Fin n)) =
          {v₂, parent T hT root v₂} := by
        rcases le_total v₂ (parent T hT root v₂) with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp [min_eq_right h, max_eq_left h, Set.pair_comm]
      rw [← hm1, ← hm2, heq.1, heq.2]
    have hmem1 : v₁ ∈ ({v₂, parent T hT root v₂} : Set (Fin n)) := hpair ▸ Set.mem_insert v₁ _
    have hmem2 : v₂ ∈ ({v₁, parent T hT root v₁} : Set (Fin n)) := hpair.symm ▸ Set.mem_insert v₂ _
    rcases hmem1 with rfl | h1p
    · rfl
    · rcases hmem2 with rfl | h2p
      · rfl
      · rw [Set.mem_singleton_iff] at h1p h2p
        have hd1 : depth T root v₁ = depth T root (parent T hT root v₂) :=
          congrArg (depth T root) h1p
        have hd2 : depth T root v₂ = depth T root (parent T hT root v₁) :=
          congrArg (depth T root) h2p
        omega
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases hT.dist_eq_dist_add_one_of_adj root he.2 with hd | hd
    · have hne : e.1 ≠ root := by
        intro h0
        have : depth T root e.1 = 0 := h0 ▸ depth_root T root
        change depth T root e.1 = depth T root e.2 + 1 at hd
        omega
      have hc : e.1 ∈ children T root e.2 := (mem_children_iff T root e.2 e.1).mpr ⟨he.2.symm, hd⟩
      have hp : parent T hT root e.1 = e.2 := parent_eq_of_mem_children T hT root hc
      refine ⟨e.1, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      simp [edgeToParent, hp, min_eq_left he.1.le, max_eq_right he.1.le]
    · have hne : e.2 ≠ root := by
        intro h0
        have : depth T root e.2 = 0 := h0 ▸ depth_root T root
        change depth T root e.2 = depth T root e.1 + 1 at hd
        omega
      have hc : e.2 ∈ children T root e.1 := (mem_children_iff T root e.1 e.2).mpr ⟨he.2, hd⟩
      have hp : parent T hT root e.2 = e.1 := parent_eq_of_mem_children T hT root hc
      refine ⟨e.2, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      simp [edgeToParent, hp, min_eq_right he.1.le, max_eq_left he.1.le]
  · intro v _
    simp only [edgeCost, edgeWeight, edgeToParent]
    rcases le_total v (parent T hT root v) with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, or_comm]

lemma subCutCost_root (c : Fin n → Nat) (U : Finset (Fin n)) :
    subCutCost T hT root c U root = cutCost T hT root c U := by
  simp [subCutCost, cutCost, subtreeVerts_root]

lemma subCutCost_eq (c : Fin n → Nat) (U : Finset (Fin n)) (v : Fin n) :
    subCutCost T hT root c U v =
      ∑ u ∈ children T root v, (edgeCost T hT root c U u + subCutCost T hT root c U u) := by
  unfold subCutCost
  rw [subtreeVerts_erase_eq_biUnion T hT root v,
    Finset.sum_biUnion (subtreeVerts_disjoint_children T hT root v)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hmem : u ∈ subtreeVerts T hT root u := (mem_subtreeVerts_iff T hT root u u).mpr (inSubtree_refl T hT root u)
  exact (Finset.add_sum_erase (subtreeVerts T hT root u) (edgeCost T hT root c U) hmem).symm

lemma subCutCost_eq_zero_of_disjoint (c : Fin n → Nat) (U : Finset (Fin n)) (v : Fin n)
    (hdisj : Disjoint U (subtreeVerts T hT root v)) :
    subCutCost T hT root c U v = 0 := by
  unfold subCutCost
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_erase, mem_subtreeVerts_iff] at hx
  have hxnot : x ∉ U := Finset.disjoint_right.mp hdisj ((mem_subtreeVerts_iff T hT root v x).mpr hx.2)
  have hpnot : parent T hT root x ∉ U := by
    apply Finset.disjoint_right.mp hdisj
    rw [mem_subtreeVerts_iff]
    exact inSubtree_parent_of_inSubtree_of_ne T hT root hx.2 hx.1
  simp [edgeCost, hxnot, hpnot]

end Tree

section TreeDP

noncomputable def g {n : Nat} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (root : Fin n)
    (c : Fin n → Nat) (R : Finset (Fin n)) (v : Fin n) : Nat :=
  if v ∈ R then c v
  else min (c v) (∑ u ∈ (children T root v).attach, g T hT root c R u.1)
termination_by n - depth T root v
decreasing_by
  exact depth_lt_of_mem_children T hT root u.2

variable {n : Nat} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (root : Fin n)

lemma g_def (c : Fin n → Nat) (R : Finset (Fin n)) (v : Fin n) :
    g T hT root c R v =
      if v ∈ R then c v else min (c v) (∑ u ∈ children T root v, g T hT root c R u) := by
  rw [g]
  split_ifs with h
  · rfl
  · congr 1
    exact Finset.sum_attach (children T root v) (fun u => g T hT root c R u)

noncomputable def dpRoot (c : Fin n → Nat) (R : Finset (Fin n)) : Nat :=
  ∑ u ∈ children T root root, g T hT root c R u

lemma g_le_c (c : Fin n → Nat) (R : Finset (Fin n)) (v : Fin n) :
    g T hT root c R v ≤ c v := by
  rw [g_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma g_le_cut_of_parent_mem (c : Fin n → Nat) (R U : Finset (Fin n))
    (hdisj : Disjoint U R) :
    ∀ v : Fin n, v ≠ root → parent T hT root v ∈ U →
      g T hT root c R v ≤ edgeCost T hT root c U v + subCutCost T hT root c U v := by
  refine tree_ind T hT root _ (fun v ih hvne hpU => ?_)
  by_cases hvU : v ∈ U
  · have hvR : v ∉ R := Finset.disjoint_left.mp hdisj hvU
    rw [g_def, ite_eq_right hvR]
    calc min (c v) (∑ u ∈ children T root v, g T hT root c R u)
        ≤ ∑ u ∈ children T root v, g T hT root c R u := min_le_right _ _
      _ ≤ ∑ u ∈ children T root v, (edgeCost T hT root c U u + subCutCost T hT root c U u) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hune : u ≠ root := neRootOfMemChildren T root hu
          have hpu : parent T hT root u = v := parent_eq_of_mem_children T hT root hu
          exact ih u hu hune (hpu.symm ▸ hvU)
      _ = subCutCost T hT root c U v := (subCutCost_eq T hT root c U v).symm
      _ ≤ edgeCost T hT root c U v + subCutCost T hT root c U v := Nat.le_add_left _ _
  · have hedge : edgeCost T hT root c U v = c v := by
      simp [edgeCost, hvU, hpU]
    rw [hedge]
    exact le_trans (g_le_c T hT root c R v) (Nat.le_add_right _ _)

lemma dpRoot_le_cutCost (c : Fin n → Nat) (R U : Finset (Fin n))
    (hroot : root ∈ U) (hdisj : Disjoint U R) :
    dpRoot T hT root c R ≤ cutCost T hT root c U := by
  rw [dpRoot, ← subCutCost_root T hT root c U, subCutCost_eq]
  refine Finset.sum_le_sum fun u hu => ?_
  have hune : u ≠ root := neRootOfMemChildren T root hu
  have hpu : parent T hT root u = root := parent_eq_of_mem_children T hT root hu
  exact g_le_cut_of_parent_mem T hT root c R U hdisj u hune (hpu.symm ▸ hroot)

end TreeDP

section TreeOpt

noncomputable def optSubU {n : Nat} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (root : Fin n)
    (c : Fin n → Nat) (R : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  if v ∈ R ∨ c v ≤ ∑ u ∈ children T root v, g T hT root c R u then ∅
  else insert v ((children T root v).attach.biUnion (fun u => optSubU T hT root c R u.1))
termination_by n - depth T root v
decreasing_by
  exact depth_lt_of_mem_children T hT root u.2

variable {n : Nat} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (root : Fin n)

lemma optSubU_def (c : Fin n → Nat) (R : Finset (Fin n)) (v : Fin n) :
    optSubU T hT root c R v =
      if v ∈ R ∨ c v ≤ ∑ u ∈ children T root v, g T hT root c R u then ∅
      else insert v ((children T root v).biUnion (optSubU T hT root c R)) := by
  rw [optSubU]
  split_ifs with h
  · rfl
  · congr 1
    ext x
    simp

lemma optSubU_subset_subtreeVerts (c : Fin n → Nat) (R : Finset (Fin n)) :
    ∀ v : Fin n, optSubU T hT root c R v ⊆ subtreeVerts T hT root v := by
  refine tree_ind T hT root _ (fun v ih => ?_)
  rw [optSubU_def]
  split_ifs
  · exact Finset.empty_subset _
  · intro x hx
    rw [mem_subtreeVerts_iff]
    rw [Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨u, hu, hxu⟩
    · exact inSubtree_refl T hT root x
    · have hsub : x ∈ subtreeVerts T hT root u := ih u hu hxu
      rw [mem_subtreeVerts_iff] at hsub
      exact (inSubtree_iff_eq_or_exists_child T hT root v x).mpr (Or.inr ⟨u, hu, hsub⟩)

lemma optSubU_disjoint (c : Fin n → Nat) (R : Finset (Fin n)) :
    ∀ v : Fin n, Disjoint (optSubU T hT root c R v) R := by
  refine tree_ind T hT root _ (fun v ih => ?_)
  rw [optSubU_def]
  split_ifs with h
  · exact Finset.disjoint_empty_left R
  · rw [Finset.disjoint_insert_left]
    refine ⟨fun hvR => h (Or.inl hvR), ?_⟩
    rw [Finset.disjoint_biUnion_left]
    exact fun u hu => ih u hu

lemma optSubU_cost (c : Fin n → Nat) (R : Finset (Fin n)) :
    ∀ v : Fin n, ∀ U : Finset (Fin n), v ≠ root → parent T hT root v ∈ U →
      (∀ x ∈ subtreeVerts T hT root v, x ∈ U ↔ x ∈ optSubU T hT root c R v) →
      edgeCost T hT root c U v + subCutCost T hT root c U v = g T hT root c R v := by
  refine tree_ind T hT root _ (fun v ih U hvne hpU hUeq => ?_)
  by_cases hcut : v ∈ R ∨ c v ≤ ∑ u ∈ children T root v, g T hT root c R u
  · have hopt : optSubU T hT root c R v = ∅ := by
      rw [optSubU_def, ite_eq_left hcut]
    have hdisj : Disjoint U (subtreeVerts T hT root v) := by
      rw [Finset.disjoint_left]
      intro x hxU hxs
      have := (hUeq x hxs).mp hxU
      rw [hopt] at this
      exact Finset.notMem_empty x this
    have hvnot : v ∉ U :=
      Finset.disjoint_right.mp hdisj ((mem_subtreeVerts_iff T hT root v v).mpr (inSubtree_refl T hT root v))
    have hedge : edgeCost T hT root c U v = c v := by simp [edgeCost, hvnot, hpU]
    have hsub : subCutCost T hT root c U v = 0 := subCutCost_eq_zero_of_disjoint T hT root c U v hdisj
    rw [hedge, hsub, add_zero, g_def]
    rcases hcut with hvR | hle
    · rw [ite_eq_left hvR]
    · split_ifs
      · rfl
      · exact (min_eq_left hle).symm
  · have hvR : v ∉ R := fun h => hcut (Or.inl h)
    have hlt : ∑ u ∈ children T root v, g T hT root c R u < c v := by
      have : ¬ (c v ≤ ∑ u ∈ children T root v, g T hT root c R u) := fun h => hcut (Or.inr h)
      omega
    have hopt : optSubU T hT root c R v = insert v ((children T root v).biUnion (optSubU T hT root c R)) := by
      rw [optSubU_def, ite_eq_right hcut]
    have hvU : v ∈ U := by
      rw [hUeq v ((mem_subtreeVerts_iff T hT root v v).mpr (inSubtree_refl T hT root v)), hopt]
      exact Finset.mem_insert_self _ _
    have hedge : edgeCost T hT root c U v = 0 := by simp [edgeCost, hvU, hpU]
    rw [hedge, zero_add, subCutCost_eq, g_def, ite_eq_right hvR, min_eq_right (Nat.le_of_lt hlt)]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hune : u ≠ root := neRootOfMemChildren T root hu
    have hpu : parent T hT root u = v := parent_eq_of_mem_children T hT root hu
    refine ih u hu U hune (hpu.symm ▸ hvU) fun x hxu => ?_
    have hxv : x ∈ subtreeVerts T hT root v := by
      rw [mem_subtreeVerts_iff] at hxu ⊢
      exact (inSubtree_iff_eq_or_exists_child T hT root v x).mpr (Or.inr ⟨u, hu, hxu⟩)
    rw [hUeq x hxv, hopt, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro (rfl | ⟨u', hu', hxu'⟩)
      · rw [mem_subtreeVerts_iff] at hxu
        have hd1 := ((mem_children_iff T root x u).mp hu).2
        have hd2 := depth_le_of_inSubtree T hT root hxu
        omega
      · have hxu's := optSubU_subset_subtreeVerts T hT root c R u' hxu'
        rw [mem_subtreeVerts_iff] at hxu hxu's
        have heq := eq_of_mem_children_of_inSubtree T hT root hu hu' hxu hxu's
        subst heq
        exact hxu'
    · intro hxu'
      exact Or.inr ⟨u, hu, hxu'⟩

noncomputable def optU (c : Fin n → Nat) (R : Finset (Fin n)) : Finset (Fin n) :=
  insert root ((children T root root).biUnion (optSubU T hT root c R))

lemma optU_valid (c : Fin n → Nat) (R : Finset (Fin n)) (hroot : root ∉ R) :
    root ∈ optU T hT root c R ∧ Disjoint (optU T hT root c R) R := by
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  rw [optU, Finset.disjoint_insert_left]
  refine ⟨hroot, ?_⟩
  rw [Finset.disjoint_biUnion_left]
  exact fun u _ => optSubU_disjoint T hT root c R u

lemma cutCost_optU (c : Fin n → Nat) (R : Finset (Fin n)) :
    cutCost T hT root c (optU T hT root c R) = dpRoot T hT root c R := by
  rw [← subCutCost_root T hT root c, subCutCost_eq, dpRoot]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hune : u ≠ root := neRootOfMemChildren T root hu
  have hpu : parent T hT root u = root := parent_eq_of_mem_children T hT root hu
  refine optSubU_cost T hT root c R u (optU T hT root c R) hune
    (hpu.symm ▸ Finset.mem_insert_self _ _) fun x hxu => ?_
  rw [optU, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · rintro (hxr | ⟨u', hu', hxu'⟩)
    · rw [mem_subtreeVerts_iff] at hxu
      have hd1 := ((mem_children_iff T root root u).mp hu).2
      have hd2 := depth_le_of_inSubtree T hT root hxu
      rw [hxr] at hd2
      omega
    · have hxu's := optSubU_subset_subtreeVerts T hT root c R u' hxu'
      rw [mem_subtreeVerts_iff] at hxu hxu's
      have heq := eq_of_mem_children_of_inSubtree T hT root hu hu' hxu hxu's
      subst heq
      exact hxu'
  · intro hxu'
    exact Or.inr ⟨u, hu, hxu'⟩

lemma iso_eq_dpRoot (w : Fin n × Fin n → Nat) (R : Finset (Fin n)) (hroot : root ∉ R) :
    sInf {B : Nat | ∃ U : Finset (Fin n), root ∈ U ∧ Disjoint U R ∧
      B = ∑ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2),
        if ((e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)) then w e else 0} =
    dpRoot T hT root (edgeWeight T hT root w) R := by
  set Sset : Set Nat := {B : Nat | ∃ U : Finset (Fin n), root ∈ U ∧ Disjoint U R ∧
      B = ∑ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2),
        if ((e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)) then w e else 0}
  have hmem : dpRoot T hT root (edgeWeight T hT root w) R ∈ Sset := by
    refine ⟨optU T hT root (edgeWeight T hT root w) R,
      (optU_valid T hT root (edgeWeight T hT root w) R hroot).1,
      (optU_valid T hT root (edgeWeight T hT root w) R hroot).2, ?_⟩
    rw [sum_edges_eq_cutCost T hT root w, cutCost_optU]
  have hlb : ∀ B ∈ Sset, dpRoot T hT root (edgeWeight T hT root w) R ≤ B := by
    rintro B ⟨U, hUroot, hUdisj, rfl⟩
    rw [sum_edges_eq_cutCost T hT root w]
    exact dpRoot_le_cutCost T hT root (edgeWeight T hT root w) R U hUroot hUdisj
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ hlb)

lemma g_empty (c : Fin n → Nat) : ∀ v : Fin n, g T hT root c ∅ v = 0 := by
  refine tree_ind T hT root _ (fun v ih => ?_)
  rw [g_def, ite_eq_right (Finset.notMem_empty v)]
  have hsum : ∑ u ∈ children T root v, g T hT root c ∅ u = 0 :=
    Finset.sum_eq_zero fun u hu => ih u hu
  rw [hsum, Nat.min_zero]

lemma dpRoot_empty (c : Fin n → Nat) : dpRoot T hT root c ∅ = 0 :=
  Finset.sum_eq_zero fun u _ => g_empty T hT root c u

lemma g_mono_c {c₁ c₂ : Fin n → Nat} (hle : ∀ x, c₁ x ≤ c₂ x) (R : Finset (Fin n)) :
    ∀ v : Fin n, g T hT root c₁ R v ≤ g T hT root c₂ R v := by
  refine tree_ind T hT root _ (fun v ih => ?_)
  rw [g_def, g_def]
  split_ifs
  · exact hle v
  · exact min_le_min (hle v) (Finset.sum_le_sum fun u hu => ih u hu)

lemma dpRoot_mono_c {c₁ c₂ : Fin n → Nat} (hle : ∀ x, c₁ x ≤ c₂ x) (R : Finset (Fin n)) :
    dpRoot T hT root c₁ R ≤ dpRoot T hT root c₂ R :=
  Finset.sum_le_sum fun u _ => g_mono_c T hT root hle R u

lemma g_mono_R (c : Fin n → Nat) {R₁ R₂ : Finset (Fin n)} (hsub : R₁ ⊆ R₂) :
    ∀ v : Fin n, g T hT root c R₁ v ≤ g T hT root c R₂ v := by
  refine tree_ind T hT root _ (fun v ih => ?_)
  rw [g_def, g_def]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hsub h1) h2
  · exact min_le_left _ _
  · exact min_le_min le_rfl (Finset.sum_le_sum fun u hu => ih u hu)

lemma dpRoot_mono_R (c : Fin n → Nat) {R₁ R₂ : Finset (Fin n)} (hsub : R₁ ⊆ R₂) :
    dpRoot T hT root c R₁ ≤ dpRoot T hT root c R₂ :=
  Finset.sum_le_sum fun u _ => g_mono_R T hT root c hsub u

noncomputable def resid (c : Fin n → Nat) (R : Finset (Fin n)) (v : Fin n) : Nat :=
  c v - g T hT root c R v

lemma g_union (c : Fin n → Nat) (R₁ R₂ : Finset (Fin n)) :
    ∀ v : Fin n, g T hT root c (R₁ ∪ R₂) v = g T hT root c R₁ v + g T hT root (resid T hT root c R₁) R₂ v := by
  refine tree_ind T hT root _ (fun v ih => ?_)
  by_cases h1 : v ∈ R₁
  · have h12 : v ∈ R₁ ∪ R₂ := Finset.mem_union_left R₂ h1
    have hg1 : g T hT root c R₁ v = c v := by rw [g_def, ite_eq_left h1]
    have hg12 : g T hT root c (R₁ ∪ R₂) v = c v := by rw [g_def, ite_eq_left h12]
    have hres0 : resid T hT root c R₁ v = 0 := by simp [resid, hg1]
    have hg2 : g T hT root (resid T hT root c R₁) R₂ v = 0 := by
      have := g_le_c T hT root (resid T hT root c R₁) R₂ v
      omega
    omega
  · by_cases h2 : v ∈ R₂
    · have h12 : v ∈ R₁ ∪ R₂ := Finset.mem_union_right R₁ h2
      have hg12 : g T hT root c (R₁ ∪ R₂) v = c v := by rw [g_def, ite_eq_left h12]
      have hg2 : g T hT root (resid T hT root c R₁) R₂ v = c v - g T hT root c R₁ v := by
        rw [g_def, ite_eq_left h2, resid]
      have hle : g T hT root c R₁ v ≤ c v := g_le_c T hT root c R₁ v
      omega
    · have h12 : v ∉ R₁ ∪ R₂ := by simp [h1, h2]
      rw [g_def, ite_eq_right h12, g_def, ite_eq_right h1, g_def, ite_eq_right h2, resid, g_def, ite_eq_right h1]
      have hsum : ∑ u ∈ children T root v, g T hT root c (R₁ ∪ R₂) u =
          (∑ u ∈ children T root v, g T hT root c R₁ u) +
          (∑ u ∈ children T root v, g T hT root (resid T hT root c R₁) R₂ u) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u hu => ih u hu
      rw [hsum]
      omega

lemma dpRoot_union (c : Fin n → Nat) (R₁ R₂ : Finset (Fin n)) :
    dpRoot T hT root c (R₁ ∪ R₂) = dpRoot T hT root c R₁ + dpRoot T hT root (resid T hT root c R₁) R₂ := by
  unfold dpRoot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => g_union T hT root c R₁ R₂ u

lemma g_subadd (c : Fin n → Nat) (R₁ R₂ : Finset (Fin n)) (v : Fin n) :
    g T hT root c (R₁ ∪ R₂) v ≤ g T hT root c R₁ v + g T hT root c R₂ v := by
  rw [g_union T hT root c R₁ R₂ v]
  have hle : ∀ x, resid T hT root c R₁ x ≤ c x := fun x => Nat.sub_le _ _
  exact Nat.add_le_add_left (g_mono_c T hT root hle R₂ v) _

lemma dpRoot_submod (c : Fin n → Nat) {R₁ R₁' : Finset (Fin n)} (hsub : R₁ ⊆ R₁') (R₂ : Finset (Fin n)) :
    dpRoot T hT root c (R₁' ∪ R₂) + dpRoot T hT root c R₁ ≤
      dpRoot T hT root c (R₁ ∪ R₂) + dpRoot T hT root c R₁' := by
  rw [dpRoot_union T hT root c R₁' R₂, dpRoot_union T hT root c R₁ R₂]
  have hres : ∀ x, resid T hT root c R₁' x ≤ resid T hT root c R₁ x := fun x =>
    Nat.sub_le_sub_left (g_mono_R T hT root c hsub x) (c x)
  have hdp := dpRoot_mono_c T hT root hres R₂
  omega

lemma g_eq_of_subtree_eq (c : Fin n → Nat) (R₁ R₂ : Finset (Fin n)) :
    ∀ v : Fin n, (∀ x, inSubtree T hT root v x → (x ∈ R₁ ↔ x ∈ R₂)) →
      g T hT root c R₁ v = g T hT root c R₂ v := by
  refine tree_ind T hT root _ (fun v ih heq => ?_)
  rw [g_def, g_def]
  have hv : v ∈ R₁ ↔ v ∈ R₂ := heq v (inSubtree_refl T hT root v)
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hv.mp h1) h2
  · exact absurd (hv.mpr h2) h1
  · congr 1
    refine Finset.sum_congr rfl fun u hu => ih u hu fun x hxu => ?_
    exact heq x ((inSubtree_iff_eq_or_exists_child T hT root v x).mpr (Or.inr ⟨u, hu, hxu⟩))

lemma g_eq_zero_of_disjoint_subtree (c : Fin n → Nat) (R : Finset (Fin n)) (v : Fin n)
    (hdisj : ∀ x ∈ R, ¬ inSubtree T hT root v x) : g T hT root c R v = 0 := by
  rw [g_eq_of_subtree_eq T hT root c R ∅ v (fun x hx => by
    simp only [Finset.notMem_empty, iff_false]
    intro hxR
    exact hdisj x hxR hx)]
  exact g_empty T hT root c v

lemma dpRoot_le_of_g_le (c : Fin n → Nat) (R₁ R₂ : Finset (Fin n)) :
    ∀ z : Fin n, z ≠ root → g T hT root c R₁ z ≤ g T hT root c R₂ z →
      (∀ x, ¬ inSubtree T hT root z x → (x ∈ R₁ ↔ x ∈ R₂)) →
      dpRoot T hT root c R₁ ≤ dpRoot T hT root c R₂ := by
  suffices ∀ (k : Nat) (z : Fin n), depth T root z = k → z ≠ root →
      g T hT root c R₁ z ≤ g T hT root c R₂ z →
      (∀ x, ¬ inSubtree T hT root z x → (x ∈ R₁ ↔ x ∈ R₂)) →
      dpRoot T hT root c R₁ ≤ dpRoot T hT root c R₂ by
    intro z hzne hle hagree
    exact this (depth T root z) z rfl hzne hle hagree
  intro k
  induction k with
  | zero =>
    intro z hz hzne
    exact absurd ((depth_eq_zero_iff T hT root z).mp hz) hzne
  | succ k ih =>
    intro z hz hzne hle hagree
    set p := parent T hT root z with hp_def
    have hzp : z ∈ children T root p := mem_children_parent T hT root hzne
    have hdp : depth T root p = k := by
      have := depth_eq_depth_parent_add_one T hT root hzne
      rw [← hp_def] at this
      omega
    have hsum : ∑ u ∈ children T root p, g T hT root c R₁ u ≤
        ∑ u ∈ children T root p, g T hT root c R₂ u := by
      refine Finset.sum_le_sum fun u hu => ?_
      by_cases huz : u = z
      · subst huz; exact hle
      · apply le_of_eq
        refine g_eq_of_subtree_eq T hT root c R₁ R₂ u fun x hxu => ?_
        apply hagree x
        intro hxz
        exact huz (eq_of_mem_children_of_inSubtree T hT root hu hzp hxu hxz)
    by_cases hpr : p = root
    · rw [hpr] at hsum
      exact hsum
    · have hpnot : ¬ inSubtree T hT root z p := by
        intro hzp'
        have := depth_le_of_inSubtree T hT root hzp'
        omega
      have hgp : g T hT root c R₁ p ≤ g T hT root c R₂ p := by
        have hpeq : p ∈ R₁ ↔ p ∈ R₂ := hagree p hpnot
        rw [g_def, g_def]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (hpeq.mp h1) h2
        · exact absurd (hpeq.mpr h2) h1
        · exact min_le_min le_rfl hsum
      refine ih p hdp hpr hgp fun x hxp => hagree x fun hxz => ?_
      exact hxp (inSubtree_trans T hT root (inSubtree_parent T hT root hzne) hxz)

lemma g_singleton_eq_min (c : Fin n → Nat) (y v : Fin n)
    (hvy : inSubtree T hT root v y) (hne : v ≠ y) :
    ∃ u ∈ children T root v, inSubtree T hT root u y ∧
      g T hT root c {y} v = min (c v) (g T hT root c {y} u) := by
  have hchild := (inSubtree_iff_eq_or_exists_child T hT root v y).mp hvy
  rcases hchild with rfl | ⟨u, hu, huy⟩
  · exact absurd rfl hne
  · refine ⟨u, hu, huy, ?_⟩
    rw [g_def, ite_eq_right (by simp [hne])]
    congr 1
    rw [Finset.sum_eq_single u]
    · intro w hw hwne
      refine g_eq_zero_of_disjoint_subtree T hT root c {y} w fun x hx => ?_
      rw [Finset.mem_singleton] at hx
      subst hx
      intro hwy
      exact hwne (eq_of_mem_children_of_inSubtree T hT root hw hu hwy huy)
    · intro hnot
      exact absurd hu hnot

lemma le_g_singleton (c : Fin n → Nat) (y : Fin n) (b : Nat) :
    ∀ v : Fin n, inSubtree T hT root v y →
      (∀ x, inSubtree T hT root v x → inSubtree T hT root x y → b ≤ c x) →
      b ≤ g T hT root c {y} v := by
  refine tree_ind T hT root _ (fun v ih hvy hle => ?_)
  by_cases hveq : v = y
  · subst hveq
    rw [g_def, ite_eq_left (Finset.mem_singleton_self v)]
    exact hle v (inSubtree_refl T hT root v) (inSubtree_refl T hT root v)
  · obtain ⟨u, hu, huy, hgeq⟩ := g_singleton_eq_min T hT root c y v hvy hveq
    rw [hgeq]
    refine le_min (hle v (inSubtree_refl T hT root v) hvy) ?_
    refine ih u hu huy fun x hux hxy => ?_
    exact hle x ((inSubtree_iff_eq_or_exists_child T hT root v x).mpr (Or.inr ⟨u, hu, hux⟩)) hxy

lemma g_singleton_le_c_of_between (c : Fin n → Nat) (y : Fin n) :
    ∀ v : Fin n, ∀ x : Fin n, inSubtree T hT root v x → inSubtree T hT root x y →
      g T hT root c {y} v ≤ c x := by
  refine tree_ind T hT root _ (fun v ih x hvx hxy => ?_)
  by_cases hveq : v = y
  · subst hveq
    have hxv : x = v := inSubtree_antisymm T hT root hxy hvx
    subst hxv
    rw [g_def, ite_eq_left (Finset.mem_singleton_self x)]
  · have hvy : inSubtree T hT root v y := inSubtree_trans T hT root hvx hxy
    obtain ⟨u, hu, huy, hgeq⟩ := g_singleton_eq_min T hT root c y v hvy hveq
    rw [hgeq]
    by_cases hxv : x = v
    · subst hxv; exact min_le_left _ _
    · have hcx := (inSubtree_iff_eq_or_exists_child T hT root v x).mp hvx
      rcases hcx with rfl | ⟨u', hu', hu'x⟩
      · exact absurd rfl hxv
      · have hu'y : inSubtree T hT root u' y := inSubtree_trans T hT root hu'x hxy
        have huu' : u' = u := eq_of_mem_children_of_inSubtree T hT root hu' hu hu'y huy
        subst huu'
        exact le_trans (min_le_right _ _) (ih u' hu' x hu'x hxy)

lemma exists_eq_g_singleton (c : Fin n → Nat) (y : Fin n) :
    ∀ v : Fin n, inSubtree T hT root v y →
      ∃ x : Fin n, inSubtree T hT root v x ∧ inSubtree T hT root x y ∧ g T hT root c {y} v = c x := by
  refine tree_ind T hT root _ (fun v ih hvy => ?_)
  by_cases hveq : v = y
  · subst hveq
    exact ⟨v, inSubtree_refl T hT root v, inSubtree_refl T hT root v,
      by rw [g_def, ite_eq_left (Finset.mem_singleton_self v)]⟩
  · obtain ⟨u, hu, huy, hgeq⟩ := g_singleton_eq_min T hT root c y v hvy hveq
    rw [hgeq]
    rcases le_total (c v) (g T hT root c {y} u) with hle | hle
    · exact ⟨v, inSubtree_refl T hT root v, hvy, min_eq_left hle⟩
    · obtain ⟨x, hux, hxy, hgx⟩ := ih u hu huy
      exact ⟨x, (inSubtree_iff_eq_or_exists_child T hT root v x).mpr (Or.inr ⟨u, hu, hux⟩),
        hxy, (min_eq_right hle).trans hgx⟩

lemma dpRoot_singleton_eq_child (c : Fin n → Nat) (y : Fin n) (hy : y ≠ root) :
    ∃ r ∈ children T root root, inSubtree T hT root r y ∧
      dpRoot T hT root c {y} = g T hT root c {y} r := by
  have hchild := (inSubtree_iff_eq_or_exists_child T hT root root y).mp (inSubtree_root T hT root y)
  rcases hchild with rfl | ⟨r, hr, hry⟩
  · exact absurd rfl hy
  · refine ⟨r, hr, hry, ?_⟩
    rw [dpRoot, Finset.sum_eq_single r]
    · intro w hw hwne
      refine g_eq_zero_of_disjoint_subtree T hT root c {y} w fun x hx => ?_
      rw [Finset.mem_singleton] at hx
      subst hx
      intro hwy
      exact hwne (eq_of_mem_children_of_inSubtree T hT root hw hr hwy hry)
    · intro hnot
      exact absurd hr hnot

lemma dpRoot_singleton_le_c (c : Fin n → Nat) (y x : Fin n) (hy : y ≠ root)
    (hxne : x ≠ root) (hxy : inSubtree T hT root x y) :
    dpRoot T hT root c {y} ≤ c x := by
  obtain ⟨r, hr, hry, hdp⟩ := dpRoot_singleton_eq_child T hT root c y hy
  rw [hdp]
  have hrchild := (inSubtree_iff_eq_or_exists_child T hT root root x).mp (inSubtree_root T hT root x)
  rcases hrchild with rfl | ⟨r', hr', hr'x⟩
  · exact absurd rfl hxne
  · have hr'y : inSubtree T hT root r' y := inSubtree_trans T hT root hr'x hxy
    have hrr' : r' = r := eq_of_mem_children_of_inSubtree T hT root hr' hr hr'y hry
    subst hrr'
    exact g_singleton_le_c_of_between T hT root c y r' x hr'x hxy

lemma exists_eq_dpRoot_singleton (c : Fin n → Nat) (y : Fin n) (hy : y ≠ root) :
    ∃ x : Fin n, x ≠ root ∧ inSubtree T hT root x y ∧ dpRoot T hT root c {y} = c x := by
  obtain ⟨r, hr, hry, hdp⟩ := dpRoot_singleton_eq_child T hT root c y hy
  obtain ⟨x, hrx, hxy, hgx⟩ := exists_eq_g_singleton T hT root c y r hry
  have hxne : x ≠ root := by
    intro h0
    have hd1 := ((mem_children_iff T root root r).mp hr).2
    have hd2 := depth_le_of_inSubtree T hT root hrx
    rw [h0] at hd2
    omega
  exact ⟨x, hxne, hxy, hdp.trans hgx⟩

lemma exchange_step (c : Fin n → Nat) (R : Finset (Fin n)) (y₀ : Fin n)
    (hRne : R.Nonempty)
    (hRleaf : ∀ x ∈ R, x ≠ root ∧ children T root x = ∅)
    (hy₀leaf : y₀ ≠ root ∧ children T root y₀ = ∅)
    (hy₀not : y₀ ∉ R)
    (hmax : ∀ y ∈ R, dpRoot T hT root c {y} ≤ dpRoot T hT root c {y₀}) :
    ∃ y ∈ R, dpRoot T hT root c R ≤ dpRoot T hT root c (insert y₀ (R.erase y)) := by
  set b₀ := dpRoot T hT root c {y₀}
  set A := Finset.univ.filter (fun v => inSubtree T hT root v y₀ ∧ ∃ y ∈ R, inSubtree T hT root v y)
  have hAroot : root ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨y, hy⟩ := hRne
    exact ⟨inSubtree_root T hT root y₀, y, hy, inSubtree_root T hT root y⟩
  obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image A (depth T root) ⟨root, hAroot⟩
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
  obtain ⟨hvy₀, y, hyR, hvy⟩ := hvA
  refine ⟨y, hyR, ?_⟩
  set R' := insert y₀ (R.erase y)
  have hvy₀ne : v ≠ y₀ := by
    intro h0
    subst h0
    have := (inSubtree_iff_eq_or_exists_child T hT root v y).mp hvy
    rcases this with rfl | ⟨u, hu, _⟩
    · exact hy₀not hyR
    · rw [hy₀leaf.2] at hu
      exact Finset.notMem_empty u hu
  have hc₀ex := (inSubtree_iff_eq_or_exists_child T hT root v y₀).mp hvy₀
  rcases hc₀ex with h0 | ⟨c₀, hc₀, hc₀y₀⟩
  · exact absurd h0.symm hvy₀ne
  have hc₀disj : ∀ x ∈ R, ¬ inSubtree T hT root c₀ x := by
    intro x hxR hc₀x
    have hc₀A : c₀ ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hc₀y₀, x, hxR, hc₀x⟩
    have hle := hvmax c₀ hc₀A
    have hd := ((mem_children_iff T root v c₀).mp hc₀).2
    omega
  have hyvne : y ≠ v := by
    intro h0
    subst h0
    have hce := (hRleaf y hyR).2
    rw [hce] at hc₀
    exact Finset.notMem_empty c₀ hc₀
  have hcyex := (inSubtree_iff_eq_or_exists_child T hT root v y).mp hvy
  rcases hcyex with h0 | ⟨c_y, hcy, hcyy⟩
  · exact absurd h0 hyvne
  have hcyne : c_y ≠ c₀ := by
    intro h0
    subst h0
    exact hc₀disj y hyR hcyy
  have hb₀c₀ : b₀ ≤ g T hT root c R' c₀ := by
    have h1 : b₀ ≤ g T hT root c {y₀} c₀ := by
      refine le_g_singleton T hT root c y₀ b₀ c₀ hc₀y₀ fun x hc₀x hxy₀ => ?_
      have hxne : x ≠ root := by
        intro h0
        have hd1 := ((mem_children_iff T root v c₀).mp hc₀).2
        have hd2 := depth_le_of_inSubtree T hT root hc₀x
        rw [h0, depth_root] at hd2
        omega
      exact dpRoot_singleton_le_c T hT root c y₀ x hy₀leaf.1 hxne hxy₀
    have hsub : ({y₀} : Finset (Fin n)) ⊆ R' := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact Finset.mem_insert_self _ _
    exact le_trans h1 (g_mono_R T hT root c hsub c₀)
  by_cases hcase : g T hT root c {y} c_y ≤ b₀
  · have hgc₀ : g T hT root c R c₀ = 0 := g_eq_zero_of_disjoint_subtree T hT root c R c₀ hc₀disj
    have hgcy : g T hT root c R c_y ≤ g T hT root c R' c_y + b₀ := by
      have hReq : R = R.erase y ∪ {y} := by
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
        by_cases hxy : x = y
        · subst hxy; simp [hyR]
        · simp [hxy]
      have hsub := g_subadd T hT root c (R.erase y) {y} c_y
      rw [← hReq] at hsub
      have hagree : g T hT root c (R.erase y) c_y = g T hT root c R' c_y := by
        refine g_eq_of_subtree_eq T hT root c (R.erase y) R' c_y fun x hxc => ?_
        simp only [R', Finset.mem_insert]
        constructor
        · intro hx; exact Or.inr hx
        · rintro (rfl | hx)
          · exact absurd (eq_of_mem_children_of_inSubtree T hT root hcy hc₀ hxc hc₀y₀) hcyne
          · exact hx
      rw [hagree] at hsub
      omega
    have hsum : ∑ u ∈ children T root v, g T hT root c R u ≤
        ∑ u ∈ children T root v, g T hT root c R' u := by
      have hsplit1 : ∑ u ∈ children T root v, g T hT root c R u =
          g T hT root c R c₀ + (g T hT root c R c_y +
            ∑ u ∈ ((children T root v).erase c₀).erase c_y, g T hT root c R u) := by
        rw [← Finset.add_sum_erase _ _ hc₀]
        congr 1
        have hcy2 : c_y ∈ (children T root v).erase c₀ := Finset.mem_erase.mpr ⟨hcyne, hcy⟩
        rw [← Finset.add_sum_erase _ _ hcy2]
      have hsplit2 : ∑ u ∈ children T root v, g T hT root c R' u =
          g T hT root c R' c₀ + (g T hT root c R' c_y +
            ∑ u ∈ ((children T root v).erase c₀).erase c_y, g T hT root c R' u) := by
        rw [← Finset.add_sum_erase _ _ hc₀]
        congr 1
        have hcy2 : c_y ∈ (children T root v).erase c₀ := Finset.mem_erase.mpr ⟨hcyne, hcy⟩
        rw [← Finset.add_sum_erase _ _ hcy2]
      have hrest : ∑ u ∈ ((children T root v).erase c₀).erase c_y, g T hT root c R u =
          ∑ u ∈ ((children T root v).erase c₀).erase c_y, g T hT root c R' u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hu
        refine g_eq_of_subtree_eq T hT root c R R' u fun x hxu => ?_
        simp only [R', Finset.mem_insert, Finset.mem_erase]
        have hxy₀ : x ≠ y₀ := by
          intro h0; subst h0
          exact hu.2.1 (eq_of_mem_children_of_inSubtree T hT root hu.2.2 hc₀ hxu hc₀y₀)
        have hxy : x ≠ y := by
          intro h0; subst h0
          exact hu.1 (eq_of_mem_children_of_inSubtree T hT root hu.2.2 hcy hxu hcyy)
        simp [hxy₀, hxy]
      rw [hsplit1, hsplit2, hrest]
      omega
    by_cases hvr : v = root
    · subst hvr
      exact hsum
    · have hvnotR : v ∉ R := by
        intro hvR
        have := (hRleaf v hvR).2
        rw [this] at hc₀
        exact Finset.notMem_empty c₀ hc₀
      have hvnotR' : v ∉ R' := by
        simp only [R', Finset.mem_insert, Finset.mem_erase]
        rintro (rfl | ⟨_, hvR⟩)
        · exact hvy₀ne rfl
        · exact hvnotR hvR
      have hgv : g T hT root c R v ≤ g T hT root c R' v := by
        rw [g_def, ite_eq_right hvnotR, g_def, ite_eq_right hvnotR']
        exact min_le_min le_rfl hsum
      refine dpRoot_le_of_g_le T hT root c R R' v hvr hgv fun x hxnot => ?_
      simp only [R', Finset.mem_insert, Finset.mem_erase]
      have hxy₀ : x ≠ y₀ := fun h0 => hxnot (h0 ▸ hvy₀)
      have hxy : x ≠ y := fun h0 => hxnot (h0 ▸ hvy)
      simp [hxy₀, hxy]
  · have hlt : dpRoot T hT root c {y} < g T hT root c {y} c_y := by
      have := hmax y hyR
      omega
    obtain ⟨z, hzne, hzy, hdz⟩ := exists_eq_dpRoot_singleton T hT root c y (hRleaf y hyR).1
    have hnotcyz : ¬ inSubtree T hT root c_y z := by
      intro hcyz
      have := g_singleton_le_c_of_between T hT root c y c_y z hcyz hzy
      omega
    have hdz_lt : depth T root z < depth T root c_y := by
      by_contra hge
      have hle : depth T root c_y ≤ depth T root z := by omega
      exact hnotcyz (inSubtree_of_inSubtree_of_depth_le T hT root hcyy hzy hle)
    have hdz_le : depth T root z ≤ depth T root v := by
      have := ((mem_children_iff T root v c_y).mp hcy).2
      omega
    have hzv : inSubtree T hT root z v :=
      inSubtree_of_inSubtree_of_depth_le T hT root hzy hvy hdz_le
    have hzy₀ : inSubtree T hT root z y₀ := inSubtree_trans T hT root hzv hvy₀
    have hgzR : g T hT root c R z ≤ b₀ := by
      have h1 := g_le_c T hT root c R z
      have h2 := hmax y hyR
      omega
    have hgzR' : b₀ ≤ g T hT root c R' z := by
      have h1 : b₀ ≤ g T hT root c {y₀} z := by
        refine le_g_singleton T hT root c y₀ b₀ z hzy₀ fun x hzx hxy₀ => ?_
        have hxne : x ≠ root := by
          intro h0
          have h2 := depth_le_of_inSubtree T hT root hzx
          rw [h0, depth_root] at h2
          exact hzne ((depth_eq_zero_iff T hT root z).mp (by omega))
        exact dpRoot_singleton_le_c T hT root c y₀ x hy₀leaf.1 hxne hxy₀
      have hsub : ({y₀} : Finset (Fin n)) ⊆ R' := by
        intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_insert_self _ _
      exact le_trans h1 (g_mono_R T hT root c hsub z)
    refine dpRoot_le_of_g_le T hT root c R R' z hzne (le_trans hgzR hgzR') fun x hxnot => ?_
    simp only [R', Finset.mem_insert, Finset.mem_erase]
    have hxy₀ : x ≠ y₀ := fun h0 => hxnot (h0 ▸ hzy₀)
    have hxy : x ≠ y := fun h0 => hxnot (h0 ▸ hzy)
    simp [hxy₀, hxy]

end TreeOpt

section Greedy

def prefixSet {m : Nat} (order : Fin m ≃ Fin m) (t : Nat) : Finset (Fin m) :=
  (Finset.univ.filter (fun j : Fin m => j.val < t)).image (fun j => order j)

def sliceSet {m : Nat} (order : Fin m ≃ Fin m) (k d : Nat) : Finset (Fin m) :=
  (Finset.univ.filter (fun j : Fin m => k ≤ j.val ∧ j.val < k + d)).image (fun j => order j)

lemma sliceSet_zero_left {m : Nat} (order : Fin m ≃ Fin m) (t : Nat) :
    sliceSet order 0 t = prefixSet order t := by
  ext x
  simp [sliceSet, prefixSet]

lemma sliceSet_zero_right {m : Nat} (order : Fin m ≃ Fin m) (k : Nat) :
    sliceSet order k 0 = ∅ := by
  ext x
  simp [sliceSet]

lemma sliceSet_succ {m : Nat} (order : Fin m ≃ Fin m) (k d : Nat) (hk : k < m) :
    sliceSet order k (d + 1) = insert (order ⟨k, hk⟩) (sliceSet order (k + 1) d) := by
  ext x
  simp only [sliceSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
    by_cases hjk : j.val = k
    · left
      congr 1
      exact Fin.ext hjk
    · right
      exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
  · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
    · exact ⟨⟨k, hk⟩, ⟨le_rfl, by dsimp; omega⟩, rfl⟩
    · exact ⟨j, ⟨by omega, by omega⟩, rfl⟩

lemma prefixSet_succ {m : Nat} (order : Fin m ≃ Fin m) (j : Fin m) :
    prefixSet order (j.val + 1) = insert (order j) (prefixSet order j.val) := by
  ext x
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hij : i = j
    · left; rw [hij]
    · right
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      exact ⟨i, by omega, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨i, by omega, rfl⟩

lemma order_notMem_prefixSet {m : Nat} (order : Fin m ≃ Fin m) (j : Fin m) :
    order j ∉ prefixSet order j.val := by
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨i, hi, heq⟩
  have hij : i = j := order.injective heq
  rw [hij] at hi
  omega

lemma exists_greedy_order {m : Nat} (f : Finset (Fin m) → Nat) :
    ∃ order : Fin m ≃ Fin m,
      ∀ j : Fin m, ∀ u : Fin m, u ∉ prefixSet order j.val →
        f (insert u (prefixSet order j.val)) ≤ f (prefixSet order (j.val + 1)) := by
  have hbuild : ∀ k : Nat, k ≤ m →
      ∃ (seq : List (Fin m)) (hlen : seq.length = k), seq.Nodup ∧
        ∀ (i : Nat) (hi : i < k), ∀ u : Fin m, u ∉ (seq.take i).toFinset →
          f (insert u (seq.take i).toFinset) ≤
            f (insert (seq[i]'(by omega)) (seq.take i).toFinset) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], rfl, List.nodup_nil, fun i hi => by omega⟩
    | succ k ih =>
      intro hkm
      obtain ⟨seq, hlen, hnodup, hgr⟩ := ih (by omega)
      set S := seq.toFinset
      have hScard : S.card = k := by
        rw [List.toFinset_card_of_nodup hnodup, hlen]
      have hne : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin m)) ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin, hScard] at hcard
        omega
      obtain ⟨u₀, hu₀mem, hu₀max⟩ :=
        Finset.exists_max_image (Finset.univ \ S) (fun u => f (insert u S)) hne
      have hu₀not : u₀ ∉ seq := by
        intro hmem
        have : u₀ ∈ S := List.mem_toFinset.mpr hmem
        exact (Finset.mem_sdiff.mp hu₀mem).2 this
      refine ⟨seq ++ [u₀], by simp [hlen], ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton u₀, ?_⟩
        intro a ha b hb heq
        rw [List.mem_singleton] at hb
        subst hb
        subst heq
        exact hu₀not ha
      · intro i hi u hu
        by_cases hik : i < k
        · have htake : (seq ++ [u₀]).take i = seq.take i := by
            rw [List.take_append_of_le_length (by omega)]
          have hget : (seq ++ [u₀])[i]'(by simp [hlen]; omega) = seq[i]'(by omega) := by
            rw [List.getElem_append_left (by omega)]
          rw [htake, hget]
          rw [htake] at hu
          exact hgr i hik u hu
        · have hik_eq : i = k := by omega
          have htake : (seq ++ [u₀]).take i = seq := by
            rw [hik_eq, List.take_append_of_le_length (by omega), ← hlen, List.take_length]
          have hget : (seq ++ [u₀])[i]'(by simp [hlen]; omega) = u₀ := by
            simp only [hik_eq]
            rw [List.getElem_append_right (by omega)]
            simp [hlen]
          rw [htake, hget]
          rw [htake] at hu
          exact hu₀max u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
  obtain ⟨seq, hlen, hnodup, hgr⟩ := hbuild m le_rfl
  let fn : Fin m → Fin m := fun j => seq[j.val]'(by omega)
  have hinj : Function.Injective fn := by
    intro a b hab
    have := (List.Nodup.getElem_inj_iff hnodup).mp hab
    exact Fin.ext this
  have hbij : Function.Bijective fn := Finite.injective_iff_bijective.mp hinj
  let order : Fin m ≃ Fin m := Equiv.ofBijective fn hbij
  refine ⟨order, ?_⟩
  have hpref : ∀ t : Nat, t ≤ m → prefixSet order t = (seq.take t).toFinset := by
    intro t ht
    ext x
    simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have horder : order j = seq[j.val]'(by omega) := rfl
      rw [horder]
      have : (seq.take t)[j.val]'(by rw [List.length_take]; omega) = seq[j.val]'(by omega) :=
        List.getElem_take
      rw [← this]
      exact List.getElem_mem _
    · intro hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨i, hi, heq⟩ := hx
      rw [List.length_take] at hi
      have him : i < m := by omega
      refine ⟨⟨i, him⟩, by dsimp; omega, ?_⟩
      change seq[i]'(by omega) = x
      rw [← heq]
      exact (List.getElem_take).symm
  intro j u hu
  rw [prefixSet_succ]
  rw [hpref j.val (by omega)] at hu ⊢
  exact hgr j.val j.isLt u hu

lemma greedy_slice_opt {n m : Nat} (T : SimpleGraph (Fin n)) (hT : T.IsTree) (root : Fin n)
    (receiver : Fin m ↪ Fin n)
    (hrec : ∀ j : Fin m, receiver j ≠ root ∧ children T root (receiver j) = ∅)
    (order : Fin m ≃ Fin m) :
    ∀ (d : Nat) (c : Fin n → Nat) (k : Nat), k + d ≤ m →
      (∀ (i : Fin m), k ≤ i.val → i.val < k + d → ∀ u : Fin m,
        dpRoot T hT root c ((insert u (sliceSet order k (i.val - k))).image receiver) ≤
          dpRoot T hT root c ((sliceSet order k (i.val - k + 1)).image receiver)) →
      ∀ S : Finset (Fin m), S.card ≤ d →
        dpRoot T hT root c (S.image receiver) ≤
          dpRoot T hT root c ((sliceSet order k d).image receiver) := by
  intro d
  induction d with
  | zero =>
    intro c k _ _ S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    rw [hSe, Finset.image_empty, dpRoot_empty]
    exact Nat.zero_le _
  | succ d ih =>
    intro c k hkd hgr S hS
    have hk : k < m := by omega
    set u_k : Fin m := order ⟨k, hk⟩
    set c' := resid T hT root c {receiver u_k}
    have hgr_step : ∀ u : Fin m,
        dpRoot T hT root c {receiver u} ≤ dpRoot T hT root c {receiver u_k} := by
      intro u
      have h0 := hgr ⟨k, hk⟩ le_rfl (by dsimp; omega) u
      have h1 : k - k = 0 := Nat.sub_self k
      rw [h1, sliceSet_zero_right, sliceSet_succ order k 0 hk, sliceSet_zero_right] at h0
      simpa using h0
    have hgr' : ∀ (i : Fin m), k + 1 ≤ i.val → i.val < k + 1 + d → ∀ u : Fin m,
        dpRoot T hT root c' ((insert u (sliceSet order (k + 1) (i.val - (k + 1)))).image receiver) ≤
          dpRoot T hT root c' ((sliceSet order (k + 1) (i.val - (k + 1) + 1)).image receiver) := by
      intro i hi1 hi2 u
      have hstep := hgr i (by omega) (by omega) u
      have hsub1 : i.val - k = (i.val - (k + 1)) + 1 := by omega
      rw [hsub1, sliceSet_succ order k _ hk, sliceSet_succ order k _ hk] at hstep
      have hL : (insert u (insert u_k (sliceSet order (k + 1) (i.val - (k + 1))))).image receiver =
          {receiver u_k} ∪ (insert u (sliceSet order (k + 1) (i.val - (k + 1)))).image receiver := by
        rw [Finset.insert_comm u u_k, Finset.image_insert, Finset.singleton_union]
      have hR : (insert u_k (sliceSet order (k + 1) (i.val - (k + 1) + 1))).image receiver =
          {receiver u_k} ∪ (sliceSet order (k + 1) (i.val - (k + 1) + 1)).image receiver := by
        rw [Finset.image_insert, Finset.singleton_union]
      rw [hL, hR, dpRoot_union, dpRoot_union] at hstep
      exact Nat.le_of_add_le_add_left hstep
    have hslice_eq : (sliceSet order k (d + 1)).image receiver =
        {receiver u_k} ∪ (sliceSet order (k + 1) d).image receiver := by
      rw [sliceSet_succ order k d hk, Finset.image_insert, Finset.singleton_union]
    rw [hslice_eq, dpRoot_union]
    by_cases hSe : S = ∅
    · rw [hSe, Finset.image_empty, dpRoot_empty]
      exact Nat.zero_le _
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      by_cases huk : u_k ∈ S
      · set S' := S.erase u_k with hS'_def
        have hS'card : S'.card ≤ d := by
          have := Finset.card_erase_of_mem huk
          rw [hS'_def]
          omega
        have hSeq : S.image receiver = {receiver u_k} ∪ S'.image receiver := by
          rw [hS'_def, Finset.singleton_union, ← Finset.image_insert, Finset.insert_erase huk]
        rw [hSeq, dpRoot_union]
        exact Nat.add_le_add_left (ih c' (k + 1) (by omega) hgr' S' hS'card) _
      · have hnotR : receiver u_k ∉ S.image receiver := by
          simp only [Finset.mem_image]
          rintro ⟨s, hs, heq⟩
          exact huk (receiver.injective heq ▸ hs)
        have hRleaf : ∀ x ∈ S.image receiver, x ≠ root ∧ children T root x = ∅ := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨s, _, rfl⟩ := hx
          exact hrec s
        have hmaxR : ∀ y ∈ S.image receiver,
            dpRoot T hT root c {y} ≤ dpRoot T hT root c {receiver u_k} := by
          intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨s, _, rfl⟩ := hy
          exact hgr_step s
        obtain ⟨y, hyimg, hex⟩ := exchange_step T hT root c (S.image receiver) (receiver u_k)
          (hSne.image receiver) hRleaf (hrec u_k) hnotR hmaxR
        rw [Finset.mem_image] at hyimg
        obtain ⟨s, hsS, rfl⟩ := hyimg
        set S' := S.erase s with hS'_def
        have hS'card : S'.card ≤ d := by
          have := Finset.card_erase_of_mem hsS
          rw [hS'_def]
          omega
        have herase : (S.image receiver).erase (receiver s) = S'.image receiver := by
          ext x
          simp only [S', Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro ⟨hne, a, ha, rfl⟩
            exact ⟨a, ⟨fun h => hne (congrArg receiver h), ha⟩, rfl⟩
          · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
            exact ⟨fun h => hne (receiver.injective h), a, ha, rfl⟩
        rw [herase, ← Finset.singleton_union, dpRoot_union] at hex
        exact le_trans hex (Nat.add_le_add_left (ih c' (k + 1) (by omega) hgr' S' hS'card) _)

end Greedy

end PEqualNP.Outside.L_lib_25650

theorem PEqualNP.Outside.L_lib_25650 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n : Nat) (T : SimpleGraph (Fin n)) (_tree : T.IsTree),
    let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ T.Adj e.1 e.2)
    let degree := fun u : Fin n => (Finset.univ.filter (fun v => T.Adj u v)).card
    let L := Finset.univ.filter (fun u => degree u = 1)
    let crosses := fun (U : Finset (Fin n)) (e : Fin n × Fin n) =>
      (e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.2 ∈ U ∧ e.1 ∉ U)
    let iso := fun (weights : Fin n × Fin n → Nat) (v : Fin n) (S : Finset (Fin n)) =>
      sInf {B : Nat | ∃ U : Finset (Fin n), v ∈ U ∧ Disjoint U S ∧
        B = ∑ e ∈ E, if crosses U e then weights e else 0}
    ∀ (w : Fin n × Fin n → Nat) (root : Fin n) (m : Nat) (receiver : Fin m ↪ Fin n),
      (∀ j, receiver j ∈ L ∧ receiver j ≠ root) →
      let score := fun (S : Finset (Fin m)) => iso w root (S.image (fun j => receiver j))
      let prefixSet := fun (order : Fin m ≃ Fin m) (t : Nat) =>
        (Finset.univ.filter (fun j : Fin m => j.val < t)).image (fun j => order j)
      let greedy := fun (order : Fin m ≃ Fin m) =>
        ∀ j : Fin m, ∀ u : Fin m, u ∉ prefixSet order j.val →
          score (insert u (prefixSet order j.val)) ≤ score (prefixSet order (j.val+1))
      (∃ order, greedy order) ∧ ∀ order, greedy order →
        (∀ t, t ≤ m → ∀ S : Finset (Fin m), S.card ≤ t → score S ≤ score (prefixSet order t)) ∧
        ∀ t, t+2 ≤ m → score (prefixSet order (t+2)) + score (prefixSet order t) ≤
          2 * score (prefixSet order (t+1))
  ) := by
  classical
  intro n T hT E degree L crosses iso w root m receiver hrec score prefixSet greedy
  set c := PEqualNP.Outside.L_lib_25650.edgeWeight T hT root w
  have hrecLeaf : ∀ j : Fin m, receiver j ≠ root ∧
      PEqualNP.Outside.L_lib_25650.children T root (receiver j) = ∅ := by
    intro j
    have hj := hrec j
    refine ⟨hj.2, ?_⟩
    have hdeg : (Finset.univ.filter (fun v => T.Adj (receiver j) v)).card = 1 := by
      have hmem := hj.1
      simp only [L, degree, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      convert hmem using 2
    exact PEqualNP.Outside.L_lib_25650.children_eq_empty_of_deg_one T hT root hdeg hj.2
  have hscore_eq : ∀ S : Finset (Fin m),
      score S = PEqualNP.Outside.L_lib_25650.dpRoot T hT root c (S.image receiver) := by
    intro S
    have hrootNot : root ∉ S.image receiver := by
      simp only [Finset.mem_image]
      rintro ⟨j, _, heq⟩
      exact (hrec j).2 heq
    have hiso := PEqualNP.Outside.L_lib_25650.iso_eq_dpRoot T hT root w (S.image receiver) hrootNot
    rw [← hiso]
    dsimp only [score, iso, E, crosses]
    congr 1
    ext B
    constructor
    · rintro ⟨U, h1, h2, h3⟩
      refine ⟨U, h1, by convert h2 using 1; ext x; simp, ?_⟩
      rw [h3]
      refine Finset.sum_congr (by ext e; simp) fun e _ => by split_ifs <;> rfl
    · rintro ⟨U, h1, h2, h3⟩
      refine ⟨U, h1, by convert h2 using 1; ext x; simp, ?_⟩
      rw [h3]
      refine Finset.sum_congr (by ext e; simp) fun e _ => by split_ifs <;> rfl
  have hpref_eq : ∀ (order : Fin m ≃ Fin m) (t : Nat),
      prefixSet order t = PEqualNP.Outside.L_lib_25650.prefixSet order t := by
    intro order t
    ext x
    simp only [prefixSet, PEqualNP.Outside.L_lib_25650.prefixSet, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · obtain ⟨order, hgr⟩ := PEqualNP.Outside.L_lib_25650.exists_greedy_order score
    refine ⟨order, ?_⟩
    intro j u hu
    rw [hpref_eq order j.val] at hu ⊢
    rw [hpref_eq order (j.val + 1)]
    convert hgr j u hu using 2
    ext x; simp
  · intro order hgr
    have hgr_all : ∀ (j : Fin m) (u : Fin m),
        PEqualNP.Outside.L_lib_25650.dpRoot T hT root c
          ((insert u (PEqualNP.Outside.L_lib_25650.prefixSet order j.val)).image receiver) ≤
        PEqualNP.Outside.L_lib_25650.dpRoot T hT root c
          ((PEqualNP.Outside.L_lib_25650.prefixSet order (j.val + 1)).image receiver) := by
      intro j u
      by_cases hu : u ∈ PEqualNP.Outside.L_lib_25650.prefixSet order j.val
      · rw [Finset.insert_eq_of_mem hu]
        refine PEqualNP.Outside.L_lib_25650.dpRoot_mono_R T hT root c (Finset.image_subset_image ?_)
        rw [PEqualNP.Outside.L_lib_25650.prefixSet_succ]
        exact Finset.subset_insert _ _
      · have h1 := hgr j u (by rwa [hpref_eq])
        rw [hscore_eq, hscore_eq, hpref_eq, hpref_eq] at h1
        convert h1 using 2
        ext x; simp
    constructor
    · intro t ht S hS
      rw [hscore_eq S, hscore_eq (prefixSet order t), hpref_eq order t,
        ← PEqualNP.Outside.L_lib_25650.sliceSet_zero_left order t]
      refine PEqualNP.Outside.L_lib_25650.greedy_slice_opt T hT root receiver hrecLeaf order
        t c 0 (by omega) ?_ S hS
      intro i _ _ u
      simp only [Nat.sub_zero, PEqualNP.Outside.L_lib_25650.sliceSet_zero_left]
      exact hgr_all i u
    · intro t ht
      rw [hscore_eq, hscore_eq, hscore_eq, hpref_eq, hpref_eq, hpref_eq]
      let j0 : Fin m := ⟨t, by omega⟩
      let j1 : Fin m := ⟨t + 1, by omega⟩
      have hP1 : PEqualNP.Outside.L_lib_25650.prefixSet order (t + 1) =
          insert (order j0) (PEqualNP.Outside.L_lib_25650.prefixSet order t) :=
        PEqualNP.Outside.L_lib_25650.prefixSet_succ order j0
      have hP2 : PEqualNP.Outside.L_lib_25650.prefixSet order (t + 2) =
          insert (order j1) (PEqualNP.Outside.L_lib_25650.prefixSet order (t + 1)) :=
        PEqualNP.Outside.L_lib_25650.prefixSet_succ order j1
      have hsub : (PEqualNP.Outside.L_lib_25650.prefixSet order t).image receiver ⊆
          (PEqualNP.Outside.L_lib_25650.prefixSet order (t + 1)).image receiver := by
        rw [hP1]
        exact Finset.image_subset_image (Finset.subset_insert _ _)
      have hsm := PEqualNP.Outside.L_lib_25650.dpRoot_submod T hT root c hsub {receiver (order j1)}
      have hL : (PEqualNP.Outside.L_lib_25650.prefixSet order (t + 1)).image receiver ∪
          {receiver (order j1)} =
          (PEqualNP.Outside.L_lib_25650.prefixSet order (t + 2)).image receiver := by
        rw [hP2, Finset.image_insert, Finset.union_comm, Finset.singleton_union]
      have hR : (PEqualNP.Outside.L_lib_25650.prefixSet order t).image receiver ∪
          {receiver (order j1)} =
          (insert (order j1) (PEqualNP.Outside.L_lib_25650.prefixSet order t)).image receiver := by
        rw [Finset.image_insert, Finset.union_comm, Finset.singleton_union]
      rw [hL, hR] at hsm
      have hgr0 : PEqualNP.Outside.L_lib_25650.dpRoot T hT root c
          ((insert (order j1) (PEqualNP.Outside.L_lib_25650.prefixSet order t)).image receiver) ≤
          PEqualNP.Outside.L_lib_25650.dpRoot T hT root c
          ((PEqualNP.Outside.L_lib_25650.prefixSet order (t + 1)).image receiver) :=
        hgr_all j0 (order j1)
      omega
