import PEqualNP.Defs

/-
  Lower bound for Res(⊕) on BPHP 5 2: no refutation has at most 111 lines.
  The ShortestDag, Collision/sample geometry, and component-mass accounting
  machinery are adapted from the merged Apache-2.0 file
  PEqualNP/Outside/L_pcx_130.lean, extended here with non-tautology pruning,
  derived-root unrolling past reused input clauses, signed sub-assignment
  potentials, and H2/H1 incoming-edge charge accounting.
-/

namespace PEqualNP.Outside.L_pcx_134.PrivateGeometryBase

namespace Dag

open PEqualNP.ProofComplexity

variable {V : Type} [DecidableEq V]

inductive Rule (F : Set (LinClause V)) (pi : List (LinClause V)) (i : Fin pi.length) : Type
  | ax (inFormula : pi.get i ∈ F)
  | res (j k : Fin pi.length) (hj : i < j) (hk : i < k)
      (valid : IsLinResolvent (pi.get j) (pi.get k) (pi.get i))
  | weak (j : Fin pi.length) (hj : i < j)
      (valid : ∀ a, LinClauseSat a (pi.get j) → LinClauseSat a (pi.get i))

def Rule.parents {F : Set (LinClause V)} {pi : List (LinClause V)}
    {i : Fin pi.length} : Rule F pi i → List (Fin pi.length)
  | .ax _ => []
  | .res j k _ _ _ => [j, k]
  | .weak j _ _ => [j]

theorem Rule.lt_of_mem_parents {F : Set (LinClause V)} {pi : List (LinClause V)}
    {i j : Fin pi.length} (r : Rule F pi i) (h : j ∈ r.parents) : i < j := by
  cases r with
  | ax _ => simp [parents] at h
  | res a b ha hb _ =>
    simp [parents] at h
    rcases h with rfl | rfl <;> assumption
  | weak a ha _ =>
    simp only [parents, List.mem_singleton] at h
    simpa [h] using ha

def Rule.cons {F : Set (LinClause V)} {pi : List (LinClause V)}
    {i : Fin pi.length} (C : LinClause V) (r : Rule F pi i) :
    Rule F (C :: pi) i.succ := by
  cases r with
  | ax h => exact .ax (by simpa using h)
  | res j k hj hk h =>
    exact .res j.succ k.succ (by simpa using hj) (by simpa using hk) (by simpa using h)
  | weak j hj h =>
    exact .weak j.succ (by simpa using hj) (by simpa using h)

theorem line_rules {F : Set (LinClause V)} {pi : List (LinClause V)}
    (deriv : IsLinDerivation F pi) : ∀ i, Nonempty (Rule F pi i) := by
  classical
  induction deriv with
  | nil => intro i; exact Fin.elim0 i
  | @ax pi C deriv hC ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨.ax (by simpa using hC)⟩
    · exact ⟨(Classical.choice (ih j)).cons C⟩
  | @res pi C D R deriv hC hD hr ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hC
      obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.mp hD
      let j' : Fin pi.length := ⟨j, hj⟩
      let k' : Fin pi.length := ⟨k, hk⟩
      refine ⟨.res j'.succ k'.succ (Fin.succ_pos _) (Fin.succ_pos _) ?_⟩
      change IsLinResolvent (pi.get j') (pi.get k') R
      rwa [show pi.get j' = C from ej, show pi.get k' = D from ek]
    · exact ⟨(Classical.choice (ih j)).cons R⟩
  | @weak pi C D deriv hC hw ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hC
      let j' : Fin pi.length := ⟨j, hj⟩
      refine ⟨.weak j'.succ (Fin.succ_pos _) ?_⟩
      change ∀ a, LinClauseSat a (pi.get j') → LinClauseSat a D
      rwa [show pi.get j' = C from ej]
    · exact ⟨(Classical.choice (ih j)).cons D⟩

noncomputable def choose_rules {F : Set (LinClause V)} {pi : List (LinClause V)}
    (deriv : IsLinDerivation F pi) (i : Fin pi.length) : Rule F pi i :=
  Classical.choice (line_rules deriv i)

theorem false_res {C D R : LinClause V} (h : IsLinResolvent C D R)
    (a : V → Bool) (hR : ¬ LinClauseSat a R) :
    ¬ LinClauseSat a C ∨ ¬ LinClauseSat a D := by
  obtain ⟨f, hC, hD, rfl⟩ := h
  by_cases hf : Odd (f.filter (fun v => a v = true)).card
  · left
    rintro ⟨q, hq, hs⟩
    refine hR ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), hs⟩
    rintro rfl
    have := hs.1 hf
    cases this
  · right
    rintro ⟨q, hq, hs⟩
    refine hR ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), hs⟩
    rintro rfl
    exact hf (hs.2 rfl)

theorem derivation_dedup {F : Set (LinClause V)} {pi : List (LinClause V)}
    (deriv : IsLinDerivation F pi) :
    ∃ rho, IsLinDerivation F rho ∧ rho.Nodup ∧ rho.Sublist pi ∧
      ∀ c, c ∈ pi ↔ c ∈ rho := by
  classical
  induction deriv with
  | nil => exact ⟨[], .nil, List.nodup_nil, .slnil, fun _ => Iff.rfl⟩
  | @ax pi C deriv hC ih =>
    obtain ⟨rho, hd, nd, sub, eq⟩ := ih
    by_cases h : C ∈ rho
    · refine ⟨rho, hd, nd, sub.cons C, fun c => ?_⟩
      simp only [List.mem_cons, eq]
      exact ⟨fun H => H.elim (fun e => e.symm ▸ h) id, Or.inr⟩
    · exact ⟨C :: rho, .ax hd hC, List.nodup_cons.mpr ⟨h, nd⟩,
        sub.cons_cons C, fun c => by simp [eq]⟩
  | @res pi C D R deriv hC hD hr ih =>
    obtain ⟨rho, hd, nd, sub, eq⟩ := ih
    by_cases h : R ∈ rho
    · refine ⟨rho, hd, nd, sub.cons R, fun c => ?_⟩
      simp only [List.mem_cons, eq]
      exact ⟨fun H => H.elim (fun e => e.symm ▸ h) id, Or.inr⟩
    · exact ⟨R :: rho, .res hd ((eq C).mp hC) ((eq D).mp hD) hr,
        List.nodup_cons.mpr ⟨h, nd⟩, sub.cons_cons R, fun c => by simp [eq]⟩
  | @weak pi C D deriv hC hw ih =>
    obtain ⟨rho, hd, nd, sub, eq⟩ := ih
    by_cases h : D ∈ rho
    · refine ⟨rho, hd, nd, sub.cons D, fun c => ?_⟩
      simp only [List.mem_cons, eq]
      exact ⟨fun H => H.elim (fun e => e.symm ▸ h) id, Or.inr⟩
    · exact ⟨D :: rho, .weak hd ((eq C).mp hC) hw,
        List.nodup_cons.mpr ⟨h, nd⟩, sub.cons_cons D, fun c => by simp [eq]⟩

def Useful (C : LinClause V) : Prop := ∃ a : V → Bool, ¬ LinClauseSat a C

theorem derivation_prune_taut {F : Set (LinClause V)} {pi : List (LinClause V)}
    (deriv : IsLinDerivation F pi) :
    ∃ rho, IsLinDerivation F rho ∧ rho.Sublist pi ∧
      (∀ c ∈ rho, Useful c) ∧ (∀ c ∈ pi, Useful c → c ∈ rho) := by
  classical
  induction deriv with
  | nil => exact ⟨[], .nil, .slnil, by simp, by simp⟩
  | @ax pi C deriv hC ih =>
    obtain ⟨rho, hd, sub, hu, hc⟩ := ih
    by_cases hU : Useful C
    · refine ⟨C :: rho, .ax hd hC, sub.cons_cons C, ?_, ?_⟩
      · intro c hm; rcases List.mem_cons.mp hm with rfl | hm; exact hU; exact hu c hm
      · intro c hm huc; rcases List.mem_cons.mp hm with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem C (hc c hm huc)
    · refine ⟨rho, hd, sub.cons C, hu, ?_⟩
      intro c hm huc
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (hU huc).elim
      · exact hc c hm huc
  | @res pi C D R deriv hC hD hr ih =>
    obtain ⟨rho, hd, sub, hu, hc⟩ := ih
    by_cases hUR : Useful R
    · by_cases hUC : Useful C
      · by_cases hUD : Useful D
        · refine ⟨R :: rho, .res hd (hc C hC hUC) (hc D hD hUD) hr, sub.cons_cons R, ?_, ?_⟩
          · intro c hm; rcases List.mem_cons.mp hm with rfl | hm; exact hUR; exact hu c hm
          · intro c hm huc; rcases List.mem_cons.mp hm with rfl | hm
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem R (hc c hm huc)
        · have hw : ∀ a, LinClauseSat a C → LinClauseSat a R := by
            intro a hs
            by_contra hn
            rcases false_res hr a hn with h1 | h2
            · exact h1 hs
            · exact hUD ⟨a, h2⟩
          refine ⟨R :: rho, .weak hd (hc C hC hUC) hw, sub.cons_cons R, ?_, ?_⟩
          · intro c hm; rcases List.mem_cons.mp hm with rfl | hm; exact hUR; exact hu c hm
          · intro c hm huc; rcases List.mem_cons.mp hm with rfl | hm
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem R (hc c hm huc)
      · have hw : ∀ a, LinClauseSat a D → LinClauseSat a R := by
          intro a hs
          by_contra hn
          rcases false_res hr a hn with h1 | h2
          · exact hUC ⟨a, h1⟩
          · exact h2 hs
        have hUD : Useful D := by
          obtain ⟨a, ha⟩ := hUR
          exact ⟨a, fun hs => ha (hw a hs)⟩
        refine ⟨R :: rho, .weak hd (hc D hD hUD) hw, sub.cons_cons R, ?_, ?_⟩
        · intro c hm; rcases List.mem_cons.mp hm with rfl | hm; exact hUR; exact hu c hm
        · intro c hm huc; rcases List.mem_cons.mp hm with rfl | hm
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem R (hc c hm huc)
    · refine ⟨rho, hd, sub.cons R, hu, ?_⟩
      intro c hm huc
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (hUR huc).elim
      · exact hc c hm huc
  | @weak pi C D deriv hC hw ih =>
    obtain ⟨rho, hd, sub, hu, hc⟩ := ih
    by_cases hUD : Useful D
    · have hUC : Useful C := by
        obtain ⟨a, ha⟩ := hUD
        exact ⟨a, fun hs => ha (hw a hs)⟩
      refine ⟨D :: rho, .weak hd (hc C hC hUC) hw, sub.cons_cons D, ?_, ?_⟩
      · intro c hm; rcases List.mem_cons.mp hm with rfl | hm; exact hUD; exact hu c hm
      · intro c hm huc; rcases List.mem_cons.mp hm with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem D (hc c hm huc)
    · refine ⟨rho, hd, sub.cons D, hu, ?_⟩
      intro c hm huc
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (hUD huc).elim
      · exact hc c hm huc

theorem derivation_trim {F : Set (LinClause V)} {pi : List (LinClause V)}
    (rules : ∀ i, Rule F pi i) (keep : List (Fin pi.length))
    (order : keep.Pairwise (· < ·))
    (closed : ∀ i ∈ keep, ∀ j ∈ (rules i).parents, j ∈ keep) :
    IsLinDerivation F (keep.map pi.get) := by
  induction keep with
  | nil => exact .nil
  | cons i keep ih =>
    obtain ⟨head, later⟩ := List.pairwise_cons.mp order
    have ht : ∀ j ∈ keep, ∀ k ∈ (rules j).parents, k ∈ keep := by
      intro j hj k hk
      have mem := closed j (List.mem_cons_of_mem i hj) k hk
      rcases List.mem_cons.mp mem with eq | hm
      · have hlt := (rules j).lt_of_mem_parents hk
        rw [eq] at hlt
        exact False.elim (not_lt_of_ge (head _ hj).le hlt)
      · exact hm
    have prev := ih later ht
    have hm : ∀ j ∈ (rules i).parents, j ∈ keep := by
      intro j hj
      have hlt := (rules i).lt_of_mem_parents hj
      have mem := closed i List.mem_cons_self j hj
      rcases List.mem_cons.mp mem with eq | mem
      · exact False.elim (hlt.ne eq.symm)
      · exact mem
    generalize eq : rules i = r at hm
    cases r with
    | ax h => exact .ax prev h
    | res j k _ _ h =>
      exact .res prev (List.mem_map_of_mem (hm j (by simp [Rule.parents])))
        (List.mem_map_of_mem (hm k (by simp [Rule.parents]))) h
    | weak j _ h =>
      exact .weak prev (List.mem_map_of_mem (hm j (by simp [Rule.parents]))) h

def Parent {F : Set (LinClause V)} {pi : List (LinClause V)}
    (rules : ∀ i, Rule F pi i) (i j : Fin pi.length) : Prop :=
  j ∈ (rules i).parents

abbrev Reaches {F : Set (LinClause V)} {pi : List (LinClause V)}
    (rules : ∀ i, Rule F pi i) := Relation.ReflTransGen (Parent rules)

theorem reachable_of_shortest {F : Set (LinClause V)} {pi : List (LinClause V)}
    (rules : ∀ i, Rule F pi i) (root : Fin pi.length) (hroot : pi.get root = ∅)
    (shortest : ∀ rho, IsLinDerivation F rho → (∅ : LinClause V) ∈ rho → pi.length ≤ rho.length) :
    ∀ i, Reaches rules root i := by
  classical
  let keep := (List.finRange pi.length).filter (fun j => decide (Reaches rules root j))
  have order : keep.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have member (j : Fin pi.length) : j ∈ keep ↔ Reaches rules root j := by
    simp [keep, List.mem_finRange]
  have closed : ∀ i ∈ keep, ∀ j ∈ (rules i).parents, j ∈ keep := by
    intro i hi j hj
    exact (member j).mpr ((member i).mp hi |>.tail hj)
  have deriv := derivation_trim rules keep order closed
  have emptyMem : (∅ : LinClause V) ∈ keep.map pi.get := by
    rw [← hroot]
    exact List.mem_map_of_mem ((member root).mpr .refl)
  have lengthBound := shortest _ deriv emptyMem
  rw [List.length_map] at lengthBound
  have sub : keep.Sublist (List.finRange pi.length) := List.filter_sublist
  have same : keep = List.finRange pi.length :=
    sub.eq_of_length (by have := sub.length_le; simp at this; simp; omega)
  intro i
  exact (member i).mp (same.symm ▸ List.mem_finRange i)

structure ShortestDag (F : Set (LinClause V)) where
  pi : List (LinClause V)
  nodup : pi.Nodup
  root : Fin pi.length
  rootEmpty : pi.get root = ∅
  rules : ∀ i, Rule F pi i
  reachable : ∀ i, Reaches rules root i
  nonTaut : ∀ i, Useful (pi.get i)
  shortest : ∀ rho, IsLinDerivation F rho → (∅ : LinClause V) ∈ rho → pi.length ≤ rho.length

theorem shortest_dag {F : Set (LinClause V)} {pi : List (LinClause V)}
    (deriv : IsLinDerivation F pi) (contains : (∅ : LinClause V) ∈ pi) :
    ∃ d : ShortestDag F, d.pi.length ≤ pi.length := by
  classical
  let P (n : Nat) := ∃ rho, IsLinDerivation F rho ∧ (∅ : LinClause V) ∈ rho ∧ rho.length = n
  have exist : ∃ n, P n := ⟨pi.length, pi, deriv, contains, rfl⟩
  obtain ⟨rho, hr, hempty, hlen⟩ := Nat.find_spec exist
  have shortest (tau : List (LinClause V)) (h : IsLinDerivation F tau)
      (he : (∅ : LinClause V) ∈ tau) : rho.length ≤ tau.length := by
    rw [hlen]
    exact Nat.find_min' exist ⟨tau, h, he, rfl⟩
  obtain ⟨delta, hd, nd, sub, eq⟩ := derivation_dedup hr
  have bdd := shortest delta hd ((eq ∅).mp hempty)
  have same : delta = rho := sub.eq_of_length (Nat.le_antisymm sub.length_le bdd)
  have noDup : rho.Nodup := same ▸ nd
  obtain ⟨tau, htd, tsub, thu, thc⟩ := derivation_prune_taut hr
  have emptyUseful : Useful (∅ : LinClause V) := ⟨fun _ => false, by simp [LinClauseSat]⟩
  have tbdd := shortest tau htd (thc ∅ hempty emptyUseful)
  have tsame : tau = rho := tsub.eq_of_length (Nat.le_antisymm tsub.length_le tbdd)
  have nonTaut : ∀ i : Fin rho.length, Useful (rho.get i) := by
    intro i
    exact thu (rho.get i) (tsame ▸ List.get_mem rho i)
  obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.mp hempty
  let root : Fin rho.length := ⟨k, hk⟩
  have rootEmpty : rho.get root = ∅ := ek
  let rules := choose_rules hr
  exact ⟨⟨rho, noDup, root, rootEmpty, rules,
    reachable_of_shortest rules root rootEmpty shortest, nonTaut, shortest⟩,
    shortest pi deriv contains⟩

abbrev Test (V : Type) := Finset V × Bool

def testParity (a : V → Bool) (f : Finset V) : Bool :=
  decide (Odd (f.filter (fun v => a v = true)).card)

noncomputable def Rule.labelled {F : Set (LinClause V)} {pi : List (LinClause V)}
    {i : Fin pi.length} : Rule F pi i → List (Fin pi.length × Option (Test V))
  | .ax _ => []
  | .weak j _ _ => [(j, none)]
  | .res j k _ _ hr =>
      let f := Classical.choose hr
      [(j, some (f, true)), (k, some (f, false))]

theorem Rule.labelled_map {F : Set (LinClause V)} {pi : List (LinClause V)}
    {i : Fin pi.length} (r : Rule F pi i) : r.labelled.map Prod.fst = r.parents := by
  cases r <;> rfl

/-- Derived-cut local tree: unrolls past reused input clauses, stopping only at
    derived nodes with incoming degree ≥ 2. -/
inductive DTree (V I : Type)
  | axUniq (i : I)
  | axRep (i : I)
  | exitDer (j : I)
  | weak (i : I) (child : DTree V I)
  | res (i : I) (pivot : Finset V) (left right : DTree V I)

inductive DTree.Route {I : Type} : DTree V I → I → List (Option (Test V)) → Prop
  | axUniq (i : I) : Route (.axUniq i) i []
  | weak {i t j qs} (h : Route t j qs) : Route (.weak i t) j (none :: qs)
  | left {i f l r j qs} (h : Route l j qs) : Route (.res i f l r) j (some (f, true) :: qs)
  | right {i f l r j qs} (h : Route r j qs) : Route (.res i f l r) j (some (f, false) :: qs)

namespace ShortestDag

variable {F : Set (LinClause V)} (d : ShortestDag F)

def children (i : Fin d.pi.length) : List (Fin d.pi.length) := (d.rules i).parents

theorem children_lt (i j : Fin d.pi.length) (h : j ∈ d.children i) : i < j :=
  (d.rules i).lt_of_mem_parents h

theorem root_val_zero : d.root.val = 0 := by
  let z : Fin d.pi.length := ⟨0, Nat.zero_lt_of_lt d.root.isLt⟩
  have h := d.reachable z
  have le : ∀ v, Reaches d.rules d.root v → d.root ≤ v := by
    intro v hr
    induction hr with
    | refl => exact le_rfl
    | @tail v w _ hp ih => exact ih.trans (d.children_lt v w hp).le
  exact Nat.eq_zero_of_le_zero (le _ h)

theorem exists_parent (j : Fin d.pi.length) (hn : j.val ≠ 0) :
    ∃ i, j ∈ d.children i := by
  have h := d.reachable j
  induction h with
  | refl => exact (hn d.root_val_zero).elim
  | @tail v w _ hp _ => exact ⟨v, hp⟩

def incoming (j : Fin d.pi.length) : ℕ :=
  ∑ i : Fin d.pi.length, (d.children i).count j

theorem incoming_pos (j : Fin d.pi.length) (hn : j.val ≠ 0) : 0 < d.incoming j := by
  obtain ⟨i, hi⟩ := d.exists_parent j hn
  have hpos : 0 < (d.children i).count j := List.count_pos_iff.mpr hi
  exact hpos.trans_le (Finset.single_le_sum (fun b _ => Nat.zero_le ((d.children b).count j))
    (Finset.mem_univ i))

theorem incoming_at_first : d.incoming d.root = 0 := by
  classical
  unfold incoming
  apply Finset.sum_eq_zero
  intro i _
  apply List.count_eq_zero_of_not_mem
  intro h
  have hp : i.val < d.root.val := d.children_lt i d.root h
  rw [d.root_val_zero] at hp
  omega

theorem children_length (i : Fin d.pi.length) : (d.children i).length ≤ 2 := by
  unfold children; cases d.rules i <;> simp [Rule.parents]

theorem axiom_of_no_children (i : Fin d.pi.length) (h : d.children i = []) :
    d.pi.get i ∈ F := by
  cases hr : d.rules i with
  | ax hf => exact hf
  | res => simp [children, hr, Rule.parents] at h
  | weak => simp [children, hr, Rule.parents] at h

def AxiomIndex := { i : Fin d.pi.length // d.children i = [] }

noncomputable abbrev labels (i : Fin d.pi.length) := (d.rules i).labelled

theorem label_child {i j : Fin d.pi.length} {q : Option (Test V)}
    (h : (j, q) ∈ d.labels i) : j ∈ d.children i := by
  rw [children, ← (d.rules i).labelled_map]
  exact List.mem_map.mpr ⟨(j, q), h, rfl⟩

theorem labelled_of_child {i j : Fin d.pi.length} (h : j ∈ d.children i) :
    ∃ q, (j, q) ∈ d.labels i := by
  rw [children, ← (d.rules i).labelled_map] at h
  obtain ⟨⟨k, q⟩, hk, he⟩ := List.mem_map.mp h
  cases he; exact ⟨q, hk⟩

theorem res_children_ne {i j k : Fin d.pi.length} (hj : i < j)
    (hr : IsLinResolvent (d.pi.get j) (d.pi.get k) (d.pi.get i)) : j ≠ k := by
  rintro rfl
  obtain ⟨f, _, _, he⟩ := hr
  have heq : (d.pi.get j).erase (f, false) ∪ (d.pi.get j).erase (f, true) = d.pi.get j := by
    ext q
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · exact fun h => h.elim And.right And.right
    · intro h
      by_cases hq : q = (f, false)
      · exact Or.inr ⟨by simp [hq], h⟩
      · exact Or.inl ⟨hq, h⟩
  exact (ne_of_lt hj) (d.nodup.injective_get (he.trans heq))

theorem labels_unique {i j : Fin d.pi.length} {q r : Option (Test V)}
    (hq : (j, q) ∈ d.labels i) (hr : (j, r) ∈ d.labels i) : q = r := by
  cases h : d.rules i with
  | ax => simp [labels, h, Rule.labelled] at hq
  | weak k hk hw => simp [labels, h, Rule.labelled] at hq hr; exact hq.2.trans hr.2.symm
  | res k l hk hl hv =>
    have hkl := d.res_children_ne hk hv
    simp [labels, h, Rule.labelled] at hq hr
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · rfl
    · exact (hkl he).elim
    · exact (hkl he.symm).elim
    · rfl

theorem parent_unique {i k j : Fin d.pi.length} (hin : d.incoming j = 1)
    (hi : j ∈ d.children i) (hk : j ∈ d.children k) : i = k := by
  classical
  by_contra h
  have hci := List.count_pos_iff.mpr hi
  have hck := List.count_pos_iff.mpr hk
  have subset : ({i, k} : Finset (Fin d.pi.length)) ⊆ Finset.univ := Finset.subset_univ _
  have lb := Finset.sum_le_sum_of_subset_of_nonneg subset (fun x _ _ =>
    Nat.zero_le ((d.children x).count j))
  rw [← incoming, hin] at lb
  simp [h] at lb
  omega

def Accepts (a : V → Bool) : Option (Test V) → Prop
  | none => True
  | some (f, b) => testParity a f = b

theorem res_false_label {i j k : Fin d.pi.length}
    (hr : IsLinResolvent (d.pi.get j) (d.pi.get k) (d.pi.get i))
    (a : V → Bool) (hf : ¬ LinClauseSat a (d.pi.get i)) :
    if testParity a (Classical.choose hr) then ¬ LinClauseSat a (d.pi.get j)
    else ¬ LinClauseSat a (d.pi.get k) := by
  let f := Classical.choose hr
  obtain ⟨_, _, he⟩ := Classical.choose_spec hr
  change (if testParity a f then ¬ LinClauseSat a (d.pi.get j)
    else ¬ LinClauseSat a (d.pi.get k))
  by_cases odd : Odd (f.filter (fun v => a v = true)).card
  · simp [testParity, odd]
    rintro ⟨q, hq, hqs⟩
    apply hf; refine ⟨q, ?_, hqs⟩; rw [he]
    refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hq⟩)
    rintro rfl; exact Bool.noConfusion (hqs.1 odd)
  · simp [testParity, odd]
    rintro ⟨q, hq, hqs⟩
    apply hf; refine ⟨q, ?_, hqs⟩; rw [he]
    refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hq⟩)
    rintro rfl; exact odd (hqs.2 rfl)

theorem false_label_or_axiom (a : V → Bool) (i : Fin d.pi.length)
    (hf : ¬ LinClauseSat a (d.pi.get i)) :
    d.children i = [] ∨ ∃ j q, (j, q) ∈ d.labels i ∧ Accepts a q ∧
      ¬ LinClauseSat a (d.pi.get j) := by
  cases h : d.rules i with
  | ax => left; simp [children, h, Rule.parents]
  | weak j hj hw =>
    exact Or.inr ⟨j, none, by simp [labels, h, Rule.labelled], trivial, fun hn => hf (hw a hn)⟩
  | res j k hj hk hr =>
    have hv := d.res_false_label hr a hf
    cases hp : testParity a (Classical.choose hr)
    · exact Or.inr ⟨k, some (Classical.choose hr, false), by simp [labels, h, Rule.labelled],
        hp, by simpa [hp] using hv⟩
    · exact Or.inr ⟨j, some (Classical.choose hr, true), by simp [labels, h, Rule.labelled],
        hp, by simpa [hp] using hv⟩

def ActiveStep (a : V → Bool) (i j : Fin d.pi.length) : Prop :=
  ∃ q, (j, q) ∈ d.labels i ∧ Accepts a q ∧
    ¬ LinClauseSat a (d.pi.get i) ∧ ¬ LinClauseSat a (d.pi.get j)

abbrev Active (a : V → Bool) := Relation.ReflTransGen (d.ActiveStep a)

theorem active_axiom (a : V → Bool) (i : Fin d.pi.length)
    (hf : ¬ LinClauseSat a (d.pi.get i)) :
    ∃ j, d.Active a i j ∧ d.children j = [] ∧ ¬ LinClauseSat a (d.pi.get j) := by
  have aux (k : ℕ) : ∀ i : Fin d.pi.length, d.pi.length - i.val = k →
      ¬ LinClauseSat a (d.pi.get i) →
      ∃ j, d.Active a i j ∧ d.children j = [] ∧ ¬ LinClauseSat a (d.pi.get j) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi hf
      rcases d.false_label_or_axiom a i hf with e | ⟨j, q, hj, ha, hn⟩
      · exact ⟨i, .refl, e, hf⟩
      · have edge : i.val < j.val := d.children_lt i j (d.label_child hj)
        have hb := j.isLt
        obtain ⟨w, hpath, he, hw⟩ := ih (d.pi.length - j.val) (by omega) j rfl hn
        exact ⟨w, hpath.head ⟨q, hj, ha, hf, hn⟩, he, hw⟩
  exact aux _ i rfl hf

theorem active_initial_clause (a : V → Bool) :
    ∃ j, d.Active a d.root j ∧ d.children j = [] ∧ ¬ LinClauseSat a (d.pi.get j) :=
  d.active_axiom a d.root (by rw [d.rootEmpty]; simp [LinClauseSat])

inductive LocalPath : Fin d.pi.length → Fin d.pi.length → List (Option (Test V)) → Prop
  | nil (i) : LocalPath i i []
  | cons {i j k q qs} (label : (j, q) ∈ d.labels i) (unique : d.incoming j = 1)
      (rest : LocalPath j k qs) : LocalPath i k (q :: qs)

theorem peel_active {a : V → Bool} {i j : Fin d.pi.length} {q : Option (Test V)}
    (h : d.Active a d.root j) (he : (j, q) ∈ d.labels i) (hu : d.incoming j = 1) :
    d.Active a d.root i ∧ Accepts a q ∧ ¬ LinClauseSat a (d.pi.get i) := by
  cases h with
  | refl => have hz := d.incoming_at_first; omega
  | @tail k j hp hs =>
    obtain ⟨r, hr, ar, hnk, _⟩ := hs
    have eq := d.parent_unique hu (d.label_child hr) (d.label_child he)
    subst k
    have eqr := d.labels_unique hr he
    exact ⟨hp, eqr ▸ ar, hnk⟩

theorem local_path_active {a : V → Bool} {i j : Fin d.pi.length} {qs}
    (hp : d.LocalPath i j qs) (ha : d.Active a d.root j)
    (hf : ¬ LinClauseSat a (d.pi.get j)) :
    d.Active a d.root i ∧ ¬ LinClauseSat a (d.pi.get i) ∧ ∀ q ∈ qs, Accepts a q := by
  induction hp with
  | nil _ => exact ⟨ha, hf, by simp⟩
  | @cons i j k q qs he hu rest ih =>
    obtain ⟨haj, hfj, acc⟩ := ih ha hf
    obtain ⟨hai, aq, hfi⟩ := d.peel_active haj he hu
    exact ⟨hai, hfi, fun r hr => (List.mem_cons.mp hr).elim (fun e => e.symm ▸ aq) (acc r)⟩

/-- Unroll a node into a DTree, stopping only at derived nodes with incoming ≠ 1
    and classifying leaf input clauses by incoming = 1 (axUniq) vs incoming ≥ 2 (axRep). -/
noncomputable def dUnroll (i : Fin d.pi.length) : DTree V (Fin d.pi.length) :=
  match d.rules i with
  | .ax _ => if d.incoming i = 1 then .axUniq i else .axRep i
  | .weak j _hj _ =>
      .weak i (if d.children j = [] then (if d.incoming j = 1 then .axUniq j else .axRep j)
               else if d.incoming j = 1 then dUnroll j else .exitDer j)
  | .res j k _hj _hk h =>
      .res i (Classical.choose h)
        (if d.children j = [] then (if d.incoming j = 1 then .axUniq j else .axRep j)
         else if d.incoming j = 1 then dUnroll j else .exitDer j)
        (if d.children k = [] then (if d.incoming k = 1 then .axUniq k else .axRep k)
         else if d.incoming k = 1 then dUnroll k else .exitDer k)
termination_by d.pi.length - i.val
decreasing_by
  all_goals
    apply Nat.sub_lt_sub_left
    · exact i.isLt
    · first | exact _hj | exact _hk

noncomputable def dCutChild (j : Fin d.pi.length) : DTree V (Fin d.pi.length) :=
  if d.children j = [] then (if d.incoming j = 1 then .axUniq j else .axRep j)
  else if d.incoming j = 1 then d.dUnroll j else .exitDer j

theorem dUnroll_ax {i : Fin d.pi.length} {h} (hr : d.rules i = .ax h) :
    d.dUnroll i = (if d.incoming i = 1 then .axUniq i else .axRep i) := by
  rw [dUnroll, hr]

theorem dUnroll_weak {i j : Fin d.pi.length} {hj hw}
    (hr : d.rules i = .weak j hj hw) :
    d.dUnroll i = .weak i (d.dCutChild j) := by
  rw [dUnroll, hr]; rfl

theorem dUnroll_res {i j k : Fin d.pi.length} {hj hk hv}
    (hr : d.rules i = .res j k hj hk hv) :
    d.dUnroll i = .res i (Classical.choose hv) (d.dCutChild j) (d.dCutChild k) := by
  rw [dUnroll, hr]; rfl

theorem route_of_dUnroll {i j : Fin d.pi.length} {qs}
    (h : DTree.Route (d.dUnroll i) j qs) :
    d.LocalPath i j qs ∧ d.children j = [] ∧ d.incoming j = 1 := by
  have aux (n : ℕ) : ∀ (i : Fin d.pi.length) qs, d.pi.length - i.val = n →
      DTree.Route (d.dUnroll i) j qs →
      d.LocalPath i j qs ∧ d.children j = [] ∧ d.incoming j = 1 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i qs hn h
      have sub (k : Fin d.pi.length) (lt : i < k) {rs}
          (hk : DTree.Route (d.dCutChild k) j rs) :
          d.incoming k = 1 ∧ d.LocalPath k j rs ∧ d.children j = [] ∧ d.incoming j = 1 := by
        unfold dCutChild at hk
        by_cases hax : d.children k = []
        · rw [ite_eq_left hax] at hk
          by_cases hin : d.incoming k = 1
          · rw [ite_eq_left hin] at hk
            cases hk
            exact ⟨hin, .nil _, hax, hin⟩
          · rw [ite_eq_right hin] at hk; cases hk
        · rw [ite_eq_right hax] at hk
          by_cases hin : d.incoming k = 1
          · rw [ite_eq_left hin] at hk
            have hlt : i.val < k.val := lt
            have hb := k.isLt
            exact ⟨hin, ih _ (by omega) k rs rfl hk⟩
          · rw [ite_eq_right hin] at hk; cases hk
      cases hr : d.rules i with
      | ax ha =>
        rw [d.dUnroll_ax hr] at h
        by_cases hin : d.incoming i = 1
        · rw [ite_eq_left hin] at h; cases h
          exact ⟨.nil _, by simp [children, hr, Rule.parents], hin⟩
        · rw [ite_eq_right hin] at h; cases h
      | weak k hlt hv =>
        rw [d.dUnroll_weak hr] at h
        cases h with
        | weak h =>
          obtain ⟨h1, h2, h3, h4⟩ := sub k hlt h
          exact ⟨.cons (by simp [labels, hr, Rule.labelled]) h1 h2, h3, h4⟩
      | res k l hk hl hrule =>
        rw [d.dUnroll_res hr] at h
        cases h with
        | left h =>
          obtain ⟨h1, h2, h3, h4⟩ := sub k hk h
          exact ⟨.cons (by simp [labels, hr, Rule.labelled]) h1 h2, h3, h4⟩
        | right h =>
          obtain ⟨h1, h2, h3, h4⟩ := sub l hl h
          exact ⟨.cons (by simp [labels, hr, Rule.labelled]) h1 h2, h3, h4⟩
  exact aux _ i qs rfl h

theorem dUnroll_route_active (a : V → Bool) {i j : Fin d.pi.length} {qs}
    (h : DTree.Route (d.dUnroll i) j qs)
    (unique : ∀ C ∈ F, ¬ LinClauseSat a C → C = d.pi.get j) :
    ¬ LinClauseSat a (d.pi.get i) ∧ ∀ q ∈ qs, Accepts a q := by
  obtain ⟨k, hk, hax, hf⟩ := d.active_initial_clause a
  have heq := d.nodup.injective_get (unique _ (d.axiom_of_no_children k hax) hf)
  subst k
  exact (d.local_path_active (d.route_of_dUnroll h).1 hk hf).2

/-- A pure (weak-free) derived node cannot be subsumed by one of its unique leaf clauses. -/
theorem nonAx_not_subsumed_by_child_ax {i j : Fin d.pi.length}
    (hres : ∃ a b ha hb hr, d.rules i = .res a b ha hb hr)
    (hsub : ∀ a, LinClauseSat a (d.pi.get j) → LinClauseSat a (d.pi.get i))
    (hij : i < j)
    (hreach : ∃ c ∈ d.children i, d.incoming c = 1 ∧ c ≠ j) : False := by
  classical
  obtain ⟨c, hc, hinc, hcj⟩ := hreach
  let rules' : ∀ u, Rule F d.pi u := fun u =>
    if h : u = i then h ▸ .weak j hij hsub else d.rules u
  -- In rules', c has no parent at all (its only parent in d was i, whose new parent is j ≠ c).
  have hno_parent : ∀ u, c ∉ (rules' u).parents := by
    intro u hu
    by_cases hui : u = i
    · subst hui
      simp [rules', Rule.parents] at hu
      exact hcj hu
    · simp only [rules', dite_eq_right hui] at hu
      have eq := d.parent_unique hinc hc hu
      exact hui eq.symm
  have hnot_reach : ¬ Reaches rules' d.root c := by
    intro hr
    cases hr with
    | refl =>
      have hz := d.incoming_at_first
      omega
    | @tail u _ _ hp => exact hno_parent u hp
  let keep := (List.finRange d.pi.length).filter (fun u => decide (Reaches rules' d.root u))
  have order : keep.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have member (u : Fin d.pi.length) : u ∈ keep ↔ Reaches rules' d.root u := by
    simp [keep, List.mem_finRange]
  have closed : ∀ u ∈ keep, ∀ v ∈ (rules' u).parents, v ∈ keep := by
    intro u hu v hv
    exact (member v).mpr ((member u).mp hu |>.tail hv)
  have deriv := derivation_trim rules' keep order closed
  have emptyMem : (∅ : LinClause V) ∈ keep.map d.pi.get := by
    rw [← d.rootEmpty]
    exact List.mem_map_of_mem ((member d.root).mpr .refl)
  have lb := d.shortest _ deriv emptyMem
  rw [List.length_map] at lb
  have hcmem : c ∉ keep := fun h => hnot_reach ((member c).mp h)
  have hlt : keep.length < (List.finRange d.pi.length).length := by
    have hsubl : keep.Sublist (List.finRange d.pi.length) := List.filter_sublist
    have hne : keep ≠ List.finRange d.pi.length := fun e => hcmem (e ▸ List.mem_finRange c)
    have hle := hsubl.length_le
    by_contra hge
    exact hne (hsubl.eq_of_length (by omega))
  simp at hlt
  omega

end ShortestDag

end Dag

namespace BPHP

open PEqualNP.ProofComplexity

abbrev Variable := Fin 5 × Fin 2
abbrev Assignment := Variable → Bool

structure Collision where
  left : Fin 5
  right : Fin 5
  hole : Fin 4
  ordered : left < right
  deriving DecidableEq

def otherHoles (h : Fin 4) : List (Fin 4) :=
  (List.finRange 4).filter (· != h)

def otherRank (i j p : Fin 5) : ℕ :=
  ((List.finRange 5).filter (fun q => decide (q < p) && q != i && q != j)).length

def sampleHole (i j : Fin 5) (h : Fin 4) (phase : Fin 3) (p : Fin 5) : Fin 4 :=
  if p = i ∨ p = j then h else (otherHoles h).getD ((otherRank i j p + phase.val) % 3) h

def sample (c : Collision) (phase : Fin 3) : Assignment :=
  fun v => (sampleHole c.left c.right c.hole phase v.1).val.testBit v.2.val

def allIn (h : Fin 4) : Assignment := fun v => h.val.testBit v.2.val

theorem sample_hole_facts : ∀ (i j : Fin 5) (h : Fin 4) (r : Fin 3), i < j →
    sampleHole i j h r i = h ∧ sampleHole i j h r j = h ∧
    ∀ p q : Fin 5, p < q →
      (sampleHole i j h r p = sampleHole i j h r q ↔ p = i ∧ q = j) := by
  decide +kernel

theorem bit_geometry : ∀ (i j : Fin 5) (h : Fin 4) (p : Fin 5) (b : Fin 2), i < j →
    ((∀ r : Fin 3, (sampleHole i j h r p).val.testBit b.val = h.val.testBit b.val) ↔
      p = i ∨ p = j) ∧
    ((sampleHole i j h 0 p).val.testBit b.val ^^
      ((sampleHole i j h 1 p).val.testBit b.val ^^
        (sampleHole i j h 2 p).val.testBit b.val)) = h.val.testBit b.val := by
  decide +kernel

theorem sample_bits_xor (c : Collision) (v : Variable) :
    (sample c 0 v ^^ (sample c 1 v ^^ sample c 2 v)) = allIn c.hole v :=
  (bit_geometry c.left c.right c.hole v.1 v.2 c.ordered).2

def parity (f : Finset Variable) (a : Assignment) : Bool :=
  decide (Odd (f.filter (fun v => a v = true)).card)

theorem parity_insert (a : Assignment) (f : Finset Variable) (v : Variable)
    (fresh : v ∉ f) : parity (insert v f) a = (a v ^^ parity f a) := by
  cases hv : a v
  · simp [parity, Finset.filter_insert, hv]
  · simp [parity, Finset.filter_insert, hv, Finset.card_insert_of_notMem,
      (show v ∉ f.filter (fun v => a v = true) from fun hm => fresh (Finset.mem_of_mem_filter v hm)),
      Nat.odd_add_one]
    let n := (f.filter (fun v => a v = true)).card
    change decide (Even n) = !decide (Odd n)
    by_cases ho : Odd n
    · have he : ¬ Even n := fun h => (Nat.not_odd_iff_even.mpr h) ho
      simp [ho, he]
    · have he : Even n := Nat.not_odd_iff_even.mp ho
      simp [ho, he]

theorem parity_xor (f : Finset Variable) (a b : Assignment) :
    parity f (fun v => a v ^^ b v) = (parity f a ^^ parity f b) := by
  classical
  induction f using Finset.induction_on with
  | empty => simp [parity]
  | insert v f fresh ih =>
    rw [parity_insert _ _ _ fresh, parity_insert _ _ _ fresh, parity_insert _ _ _ fresh, ih]
    cases a v <;> cases b v <;> cases parity f a <;> cases parity f b <;> rfl

theorem allIn_follows (c : Collision) (f : Finset Variable) (b : Bool)
    (agrees : ∀ r : Fin 3, parity f (sample c r) = b) :
    parity f (allIn c.hole) = b := by
  have eq : (fun v => sample c 0 v ^^ (sample c 1 v ^^ sample c 2 v)) = allIn c.hole :=
    funext (sample_bits_xor c)
  rw [← eq, parity_xor, parity_xor, agrees 0, agrees 1, agrees 2]
  cases b <;> rfl

theorem bit_constant (c : Collision) (v : Variable) (b : Bool)
    (agrees : ∀ r : Fin 3, sample c r v = b) :
    (v.1 = c.left ∨ v.1 = c.right) ∧ b = allIn c.hole v := by
  have eq := sample_bits_xor c v
  rw [agrees 0, agrees 1, agrees 2] at eq
  have value : b = allIn c.hole v := by cases b <;> simpa using eq
  exact ⟨(bit_geometry c.left c.right c.hole v.1 v.2 c.ordered).1.mp
    (fun r => (agrees r).trans value), value⟩

theorem parity_singleton (v : Variable) (a : Assignment) : parity {v} a = a v := by
  cases hv : a v <;> simp [parity, Finset.filter_singleton, hv]

def bits (h : Fin 4) : Fin 2 → Bool := fun b => h.val.testBit b.val

def holeOf (a : Fin 2 → Bool) : Fin 4 :=
  if a 1 then (if a 0 then 3 else 2) else (if a 0 then 1 else 0)

theorem bits_hole (a : Fin 2 → Bool) : bits (holeOf a) = a := by
  funext b
  cases h0 : a 0 <;> cases h1 : a 1 <;> fin_cases b <;> simp [holeOf, bits, h0, h1] <;> rfl

theorem hole_bits : ∀ h : Fin 4, holeOf (bits h) = h := by decide +kernel

theorem bits_injective : Function.Injective bits := by
  intro h k eq
  rw [← hole_bits h, ← hole_bits k, eq]

def pairClause (i j : Fin 5) (a : Fin 2 → Bool) : Clause Variable :=
  Finset.univ.image (fun b : Fin 2 => ((i, b), !a b)) ∪
    Finset.univ.image (fun b : Fin 2 => ((j, b), !a b))

def Collision.clause (c : Collision) : LinClause Variable :=
  linOfClause (pairClause c.left c.right (bits c.hole))

abbrev Formula := (fun C => linOfClause C) '' BPHP 5 2

theorem Collision.mem_formula (c : Collision) : c.clause ∈ Formula :=
  ⟨pairClause c.left c.right (bits c.hole), ⟨c.left, c.right, bits c.hole, c.ordered.ne, rfl⟩, rfl⟩

theorem clause_key {D : LinClause Variable} (mem : D ∈ Formula) :
    ∃ c : Collision, D = c.clause := by
  obtain ⟨D0, ⟨i, j, a, hne, rfl⟩, rfl⟩ := mem
  rcases lt_or_gt_of_ne hne with forward | backward
  · exact ⟨⟨i, j, holeOf a, forward⟩, by simp [Collision.clause, pairClause, bits_hole]⟩
  · exact ⟨⟨j, i, holeOf a, backward⟩, by simp [Collision.clause, pairClause, bits_hole, Finset.union_comm]⟩

theorem singleton_iff (v : Variable) (s : Bool) (a : Assignment) :
    LinEqSat a ({v}, s) ↔ a v = s := by
  cases hv : a v <;> cases s <;> simp [LinEqSat, Finset.filter_singleton, hv]

theorem falsifies_pair_iff (i j : Fin 5) (b : Fin 2 → Bool) (a : Assignment) :
    ¬ LinClauseSat a (linOfClause (pairClause i j b)) ↔
      (∀ q, a (i, q) = b q) ∧ (∀ q, a (j, q) = b q) := by
  have eval : LinClauseSat a (linOfClause (pairClause i j b)) ↔
      (∃ q, a (i, q) = !(b q)) ∨ (∃ q, a (j, q) = !(b q)) := by
    unfold LinClauseSat linOfClause pairClause
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨_, (⟨q, rfl⟩ | ⟨q, rfl⟩), rfl⟩, sat⟩
      · exact Or.inl ⟨q, (singleton_iff _ _ _).mp sat⟩
      · exact Or.inr ⟨q, (singleton_iff _ _ _).mp sat⟩
    · rintro (⟨q, e⟩ | ⟨q, e⟩)
      · exact ⟨_, ⟨_, Or.inl ⟨q, rfl⟩, rfl⟩, (singleton_iff _ _ _).mpr e⟩
      · exact ⟨_, ⟨_, Or.inr ⟨q, rfl⟩, rfl⟩, (singleton_iff _ _ _).mpr e⟩
  rw [eval]
  constructor
  · intro hn
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have no : a (i, q) ≠ !(b q) := fun e => hn (Or.inl ⟨q, e⟩)
      cases hv : a (i, q) <;> cases hb : b q <;> simp_all
    · have no : a (j, q) ≠ !(b q) := fun e => hn (Or.inr ⟨q, e⟩)
      cases hv : a (j, q) <;> cases hb : b q <;> simp_all
  · rintro ⟨l, r⟩ (⟨q, e⟩ | ⟨q, e⟩)
    · have eq := l q; rw [eq] at e; cases h : b q <;> simp [h] at e
    · have eq := r q; rw [eq] at e; cases h : b q <;> simp [h] at e

theorem sample_falsifies (c : Collision) (r : Fin 3) :
    ¬ LinClauseSat (sample c r) c.clause := by
  have h := sample_hole_facts c.left c.right c.hole r c.ordered
  exact (falsifies_pair_iff _ _ _ _).mpr
    ⟨fun q => by simp [sample, bits, h.1], fun q => by simp [sample, bits, h.2.1]⟩

theorem unique_collision (c d : Collision) (r : Fin 3)
    (falsified : ¬ LinClauseSat (sample c r) d.clause) : c = d := by
  obtain ⟨l, r'⟩ := (falsifies_pair_iff _ _ _ _).mp falsified
  have lh : sampleHole c.left c.right c.hole r d.left = d.hole := bits_injective (funext l)
  have rh : sampleHole c.left c.right c.hole r d.right = d.hole := bits_injective (funext r')
  have samples := sample_hole_facts c.left c.right c.hole r c.ordered
  obtain ⟨leftEq, rightEq⟩ := (samples.2.2 d.left d.right d.ordered).mp (lh.trans rh.symm)
  have holeEq : c.hole = d.hole := by rw [leftEq, samples.1] at lh; exact lh
  cases c; cases d; simp_all

theorem sample_only_axiom (c : Collision) (r : Fin 3) {D : LinClause Variable}
    (mem : D ∈ Formula) (falsified : ¬ LinClauseSat (sample c r) D) : D = c.clause := by
  obtain ⟨d, rfl⟩ := clause_key mem
  rw [← unique_collision c d r falsified]

theorem clause_injective : Function.Injective Collision.clause := by
  intro c d same
  exact unique_collision c d 0 (same ▸ sample_falsifies c 0)

abbrev CollisionData := { t : Fin 5 × Fin 5 × Fin 4 // t.1 < t.2.1 }

def collisionEquiv : Collision ≃ CollisionData where
  toFun c := ⟨⟨c.left, c.right, c.hole⟩, c.ordered⟩
  invFun t := ⟨t.val.1, t.val.2.1, t.val.2.2, t.property⟩
  left_inv := by rintro ⟨i, j, h, p⟩; rfl
  right_inv := by rintro ⟨⟨i, j, h⟩, p⟩; rfl

instance : Fintype Collision := Fintype.ofEquiv CollisionData collisionEquiv.symm

theorem collision_count : Fintype.card Collision = 40 :=
  (Fintype.card_congr collisionEquiv).trans (by decide +kernel)

theorem Collision.mem_clause_bit (c : Collision) (b : Fin 2) :
    ({(c.left, b)}, !bits c.hole b) ∈ c.clause ∧
    ({(c.right, b)}, !bits c.hole b) ∈ c.clause := by
  constructor
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩), rfl⟩
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩), rfl⟩

/-- Signed sub-assignment on the 10 variables of BPHP(5, 2). -/
abbrev State := Variable → Option Bool

def State.empty : State := fun _ => none

def State.Le (ρ₁ ρ₂ : State) : Prop :=
  ∀ v b, ρ₁ v = some b → ρ₂ v = some b

theorem State.Le.refl (ρ : State) : State.Le ρ ρ := fun _ _ h => h

theorem State.Le.trans {ρ₁ ρ₂ ρ₃ : State} (h1 : State.Le ρ₁ ρ₂) (h2 : State.Le ρ₂ ρ₃) :
    State.Le ρ₁ ρ₃ := fun v b hv => h2 v b (h1 v b hv)

def State.grant (ρ : State) (f : Finset Variable) (side : Bool) : State :=
  fun v => if f = {v} then some side else ρ v

def clauseState (C : LinClause Variable) : State :=
  fun v => if ({v}, false) ∈ C then some true
           else if ({v}, true) ∈ C then some false
           else none

theorem clauseState_empty : clauseState (∅ : LinClause Variable) = State.empty := by
  funext v; simp [clauseState, State.empty]

theorem nonTaut_not_both {C : LinClause Variable} (hU : Dag.Useful C) (v : Variable) :
    ¬ (({v}, false) ∈ C ∧ ({v}, true) ∈ C) := by
  rintro ⟨h0, h1⟩
  obtain ⟨a, ha⟩ := hU
  cases hv : a v
  · exact ha ⟨({v}, false), h0, (singleton_iff v false a).mpr hv⟩
  · exact ha ⟨({v}, true), h1, (singleton_iff v true a).mpr hv⟩

theorem clauseState_some_iff {C : LinClause Variable} (hU : Dag.Useful C) (v : Variable) (b : Bool) :
    clauseState C v = some b ↔ ({v}, !b) ∈ C := by
  have hnb := nonTaut_not_both hU v
  cases b <;> simp only [clauseState, Bool.not_false, Bool.not_true]
  · by_cases h0 : ({v}, false) ∈ C
    · simp only [ite_eq_left h0, Option.some.injEq, Bool.true_eq_false, false_iff]
      intro h1; exact hnb ⟨h0, h1⟩
    · by_cases h1 : ({v}, true) ∈ C <;> simp [h0, h1]
  · by_cases h0 : ({v}, false) ∈ C <;> simp [h0]

theorem carry_state {C D R : LinClause Variable} {f : Finset Variable} {ρ : State}
    (hUC : Dag.Useful C) (hUD : Dag.Useful D) (hUR : Dag.Useful R)
    (hres : (f, false) ∈ C ∧ (f, true) ∈ D ∧ R = C.erase (f, false) ∪ D.erase (f, true))
    (hR : State.Le (clauseState R) ρ) :
    State.Le (clauseState C) (State.grant ρ f true) ∧
    State.Le (clauseState D) (State.grant ρ f false) := by
  obtain ⟨hfC, hfD, rfl⟩ := hres
  constructor
  · intro v b hv
    have hm : ({v}, !b) ∈ C := (clauseState_some_iff hUC v b).mp hv
    unfold State.grant
    by_cases hfv : f = {v}
    · rw [ite_eq_left hfv]
      subst hfv
      cases b
      · exact False.elim (nonTaut_not_both hUC v ⟨hfC, hm⟩)
      · rfl
    · rw [ite_eq_right hfv]
      have hmR : ({v}, !b) ∈ C.erase (f, false) ∪ D.erase (f, true) :=
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => hfv (congrArg Prod.fst e).symm, hm⟩)
      exact hR v b ((clauseState_some_iff hUR v b).mpr hmR)
  · intro v b hv
    have hm : ({v}, !b) ∈ D := (clauseState_some_iff hUD v b).mp hv
    unfold State.grant
    by_cases hfv : f = {v}
    · rw [ite_eq_left hfv]
      subst hfv
      cases b
      · rfl
      · exact False.elim (nonTaut_not_both hUD v ⟨hm, hfD⟩)
    · rw [ite_eq_right hfv]
      have hmR : ({v}, !b) ∈ C.erase (f, false) ∪ D.erase (f, true) :=
        Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun e => hfv (congrArg Prod.fst e).symm, hm⟩)
      exact hR v b ((clauseState_some_iff hUR v b).mpr hmR)

def SignedShared (cs : List Collision) (ρ : State) : Prop :=
  ∀ v b, ρ v = some b → ∀ c ∈ cs, ∀ r : Fin 3, sample c r v = b

theorem signedShared_of_clause {C : LinClause Variable} (hU : Dag.Useful C)
    (cs : List Collision) (bad : ∀ c ∈ cs, ∀ r : Fin 3, ¬ LinClauseSat (sample c r) C) :
    SignedShared cs (clauseState C) := by
  intro v b hv c hc r
  have hm : ({v}, !b) ∈ C := (clauseState_some_iff hU v b).mp hv
  have hne : sample c r v ≠ !b := fun e => bad c hc r ⟨({v}, !b), hm, (singleton_iff v (!b) _).mpr e⟩
  cases hs : sample c r v <;> cases b <;> simp_all

theorem signedShared_grant {cs : List Collision} {ρ : State} {f : Finset Variable} {side : Bool}
    (hs : SignedShared cs ρ)
    (hroute : ∀ c ∈ cs, ∀ r : Fin 3, parity f (sample c r) = side) :
    SignedShared cs (State.grant ρ f side) := by
  intro v b hv c hc r
  unfold State.grant at hv
  by_cases hfv : f = {v}
  · rw [ite_eq_left hfv] at hv
    have hb : side = b := Option.some.inj hv
    subst hfv; subst hb
    exact (parity_singleton v (sample c r)).symm.trans (hroute c hc r)
  · rw [ite_eq_right hfv] at hv
    exact hs v b hv c hc r

theorem signedShared_mono {cs₁ cs₂ : List Collision} {ρ : State}
    (hs : SignedShared cs₂ ρ) (hsub : ∀ c ∈ cs₁, c ∈ cs₂) : SignedShared cs₁ ρ :=
  fun v b hv c hc r => hs v b hv c (hsub c hc) r

theorem three_holes_vary : ∀ (h k l : Fin 4) (d : Fin 2), h ≠ k → h ≠ l → k ≠ l →
    ¬ (bits h d = bits k d ∧ bits h d = bits l d) := by
  decide +kernel

theorem signedShared_const {c : Collision} {cs : List Collision} {ρ : State}
    (hs : SignedShared cs ρ) (hc : c ∈ cs) {v : Variable} {b : Bool} (hv : ρ v = some b) :
    (v.1 = c.left ∨ v.1 = c.right) ∧ b = bits c.hole v.2 :=
  bit_constant c v b (hs v b hv c hc)

theorem signedShared_three {cs : List Collision} {ρ : State}
    (nd : (cs.map Collision.hole).Nodup) (h3 : 3 ≤ cs.length)
    (hs : SignedShared cs ρ) : ρ = State.empty := by
  rcases cs with _ | ⟨c, _ | ⟨d, _ | ⟨g, rest⟩⟩⟩
  · simp at h3
  · simp at h3
  · simp at h3
  · funext v
    cases hv : ρ v with
    | none => rfl
    | some b =>
      have hc := signedShared_const (c := c) hs (by simp) hv
      have hd := signedShared_const (c := d) hs (by simp) hv
      have hg := signedShared_const (c := g) hs (by simp) hv
      have h1 := List.nodup_cons.mp nd
      have h2 := List.nodup_cons.mp h1.2
      exfalso
      apply three_holes_vary c.hole d.hole g.hole v.2
      · intro eq; exact h1.1 (by simp [eq])
      · intro eq; exact h1.1 (by simp [eq])
      · intro eq; exact h2.1 (by simp [eq])
      · exact ⟨hc.2.symm.trans hd.2, hc.2.symm.trans hg.2⟩

end BPHP

namespace Potential
open BPHP
variable {I : Type}
def dMarks (keyAt : I → Collision) : Dag.DTree Variable I → List Collision
  | .axUniq i => [keyAt i]
  | .axRep _ | .exitDer _ => []
  | .weak _ t => dMarks keyAt t
  | .res _ _ l r => dMarks keyAt r ++ dMarks keyAt l
end Potential
namespace DComponents
open PEqualNP.ProofComplexity Dag BPHP Potential
variable (d : ShortestDag Formula)

noncomputable def keyAt (i : Fin d.pi.length) : Collision :=
  if h : d.children i = [] then
    Classical.choose (clause_key (d.axiom_of_no_children i h))
  else ⟨0, 1, 0, by decide⟩

theorem keyAt_clause {i : Fin d.pi.length} (h : d.children i = []) :
    (keyAt d i).clause = d.pi.get i := by
  unfold keyAt; rw [dite_eq_left h]
  exact (Classical.choose_spec (clause_key (d.axiom_of_no_children i h))).symm
theorem dMark_route {t : DTree Variable (Fin d.pi.length)} {c : Collision}
    (hc : c ∈ dMarks (keyAt d) t) :
    ∃ j qs, DTree.Route t j qs ∧ c = keyAt d j := by
  induction t with
  | axUniq j => exact ⟨j, [], .axUniq j, by simpa [dMarks] using hc⟩
  | axRep _ | exitDer _ => simp [dMarks] at hc
  | weak i t ih =>
    obtain ⟨j, qs, path, eq⟩ := ih hc; exact ⟨j, none :: qs, .weak path, eq⟩
  | res i f l r ihl ihr =>
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨j, qs, path, eq⟩ := ihr h; exact ⟨j, some (f, false) :: qs, .right path, eq⟩
    · obtain ⟨j, qs, path, eq⟩ := ihl h; exact ⟨j, some (f, true) :: qs, .left path, eq⟩


end DComponents
end PEqualNP.Outside.L_pcx_134.PrivateGeometryBase
namespace PEqualNP.Outside.L_pcx_134_aux.Cut
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_134.PrivateGeometryBase
open Dag
open scoped Classical
variable {V : Type} [DecidableEq V] {F : Set (LinClause V)} (d : ShortestDag F)
abbrev Ix := Fin d.pi.length
abbrev Upper (r i : Ix d) := Relation.ReflTransGen (fun u v : Ix d => u ≠ r ∧ v ∈ d.children u) d.root i
abbrev Lower (r i : Ix d) := Reaches d.rules r i

theorem reach_mono {a b : Ix d} (p : Reaches d.rules a b) : a ≤ b := by
  induction p with
  | refl => exact le_rfl
  | tail h t ih => exact ih.trans (d.children_lt _ _ t).le

theorem upper_free (r : Ix d) {i : Ix d} (lt : i < r) : Upper d r i := by
  have promote {a b : Ix d} (p : Reaches d.rules a b) (h : b ≤ r) :
      Relation.ReflTransGen (fun u v : Ix d => u ≠ r ∧ v ∈ d.children u) a b := by
    induction p with
    | refl => exact .refl
    | @tail b c old step ih =>
      have le : b < r := (d.children_lt b c step).trans_le h
      exact (ih le.le).tail ⟨le.ne,step⟩
  exact promote (d.reachable i) lt.le

theorem upper_cut (r : Ix d) : Upper d r r := by
  have p := d.reachable r
  cases p with
  | refl => exact .refl
  | @tail j _ h mem =>
    have lt := d.children_lt j r mem
    exact (upper_free d r lt).tail ⟨lt.ne,mem⟩

theorem skip_active (r : Ix d) (a : V → Bool) (ok : LinClauseSat a (d.pi.get r))
    {i j : Ix d} (up : Upper d r i) (path : d.Active a i j) : Upper d r j := by
  induction path with
  | refl => exact up
  | @tail k l route edge ih =>
    obtain ⟨q,lab,_,bad,_⟩ := edge
    exact ih.tail ⟨fun eq => bad (eq ▸ ok),d.label_child lab⟩

theorem outside_private (r : Ix d) (label : LinClause V) (a : V → Bool)
    (ok : LinClauseSat a (d.pi.get r))
    (uniq : ∀ C ∈ F, ¬LinClauseSat a C → C=label) :
    ∃ j, Upper d r j ∧ d.children j = [] ∧ d.pi.get j = label := by
  obtain ⟨j,path,raw,bad⟩ := d.active_initial_clause a
  exact ⟨j,skip_active d r a ok .refl path,raw,uniq _ (d.axiom_of_no_children j raw) bad⟩

theorem disjoint_derived (r : Ix d)
    (first : ∀ j : Ix d, Lower d r j → j ≠ r → d.children j ≠ [] → d.incoming j = 1)
    {i : Ix d} (hi : Upper d r i) (lo : Lower d r i) (diff : i ≠ r) : d.children i = [] := by
  induction hi with
  | refl =>
    have h := reach_mono d lo
    have h0 := d.root_val_zero
    have er : d.root = r := Fin.ext (by change r.val ≤ d.root.val at h; omega)
    exact (diff er).elim
  | @tail a b prior step ih =>
    by_contra nonraw
    obtain ⟨ar,edge⟩ := step
    have inc := first b lo diff nonraw
    cases lo with
    | refl => exact (diff rfl).elim
    | @tail u _ path leg =>
      have same : a = u := d.parent_unique inc edge leg
      subst u
      have rawA := ih path ar
      exact (by simpa [rawA] using edge : False)
end PEqualNP.Outside.L_pcx_134_aux.Cut
namespace PEqualNP.Outside.L_pcx_134_aux.Cut
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_134.PrivateGeometryBase
open Dag
open scoped Classical
variable {V : Type} [DecidableEq V] {F : Set (LinClause V)} (d : ShortestDag F)
noncomputable def edges (r i : Ix d) : List (Ix d) := if Upper d r i ∧ i ≠ r then d.children i else []
noncomputable def inc (r i : Ix d) : Nat := ∑ j, (edges d r j).count i
noncomputable def upperSet (r : Ix d) : Finset (Ix d) := Finset.univ.filter (Upper d r)
noncomputable def sources (r : Ix d) : Finset (Ix d) := (upperSet d r).filter (fun i => edges d r i=[])
noncomputable def splits (r : Ix d) : Finset (Ix d) := Finset.univ.filter (fun i => (edges d r i).length=2)

theorem cut_inc (r : Ix d) : inc d r r = d.incoming r := by
  classical
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : r ∈ d.children j
  · have lo := d.children_lt j r h
    simp [edges,upper_free d r lo,lo.ne]
  · by_cases up : Upper d r j ∧ j ≠ r <;> simp [edges,up,List.count_eq_zero_of_not_mem h]

theorem inc_pos (r i : Ix d) (up : Upper d r i) (ne : i ≠ d.root) : 1 ≤ inc d r i := by
  classical
  cases up with
  | refl => exact (ne rfl).elim
  | @tail j _ path e =>
    have mem : i ∈ edges d r j := by simpa [edges,path,e.1] using e.2
    have pos := List.count_pos_iff.mpr mem
    exact pos.trans_le (Finset.single_le_sum (f:=fun t => (edges d r t).count i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

theorem splits_pay_sources (r : Ix d) (shared : 2 ≤ d.incoming r) : (sources d r).card ≤ (splits d r).card := by
  classical
  have neq : r ≠ d.root := by rintro rfl; rw [d.incoming_at_first] at shared; omega
  let U := upperSet d r
  have cost (i : Ix d) : (if i∈U then 1 else 0) + (if i=r then 1 else 0) ≤
      inc d r i + (if i=d.root then 1 else 0) := by
    by_cases cut : i=r
    · subst i
      have h := upper_cut d r
      simp [U,upperSet,h,neq,cut_inc]
      omega
    · by_cases root : i=d.root
      · subst i; simp [cut]; split <;> omega
      · by_cases hu : i ∈ U
        · simpa [hu,cut,root] using inc_pos d r i ((Finset.mem_filter.mp hu).2) root
        · simp [hu,cut,root]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cost i)
  simp only [Finset.sum_add_distrib] at total
  have indic (A : Finset (Ix d)) : (∑ i : Ix d, if i ∈ A then 1 else 0) = A.card := by simp
  simp [indic] at total
  have sumCount (l : List (Ix d)) : (∑ i : Ix d, l.count i) = l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [List.count_cons,Finset.sum_add_distrib,ih,Nat.add_comm]
  have mass : (∑ i : Ix d, inc d r i) = ∑ j : Ix d, (edges d r j).length := by
    unfold inc
    rw [Finset.sum_comm]
    simp_rw [sumCount]
  have localFee (i : Ix d) :
      (if i∈U then 1 else 0) + (if i∈splits d r then 1 else 0) =
      (edges d r i).length + (if i∈sources d r then 1 else 0) := by
    by_cases hu : i∈U
    · have bound : (edges d r i).length ≤ 2 := by
        unfold edges; split; exact d.children_length i; simp
      have eq : edges d r i = [] ↔ (edges d r i).length = 0 := List.length_eq_zero_iff.symm
      simp only [hu,if_true,sources,Finset.mem_filter,show upperSet d r = U from rfl,
        true_and,eq,splits,Finset.mem_univ]
      split <;> split <;> omega
    · have nu : ¬Upper d r i := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have e : edges d r i=[] := by simp [edges,nu]
      have ns : i∉splits d r := fun h => by have h2 := (Finset.mem_filter.mp h).2; simp [e] at h2
      have nsr : i∉sources d r := fun h => hu (Finset.mem_filter.mp h).1
      simp [hu,ns,nsr,e]
  have fees := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => localFee i)
  simp only [Finset.sum_add_distrib,indic] at fees
  omega
end PEqualNP.Outside.L_pcx_134_aux.Cut
namespace PEqualNP.Outside.L_pcx_134_aux.Cut
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_134.PrivateGeometryBase
open Dag
open scoped Classical
variable {V : Type} [DecidableEq V] {F : Set (LinClause V)} (d : ShortestDag F)
noncomputable def raw : Finset (Ix d) := Finset.univ.filter (fun i => d.children i = [])
noncomputable def producer (r : Ix d) : Finset (Ix d) :=
  Finset.univ.filter (fun i => Lower d r i ∧ (d.children i).length=2)

theorem distinct_counts (r : Ix d)
    (first : ∀ j : Ix d, Lower d r j → j ≠ r → d.children j ≠ [] → d.incoming j=1) :
    (raw d).card + (producer d r).card + (splits d r).card ≤ d.pi.length := by
  classical
  let R := raw d
  let P := producer d r
  let S := splits d r
  have dis : Disjoint R P := Finset.disjoint_left.mpr (by
    intro i hi h
    have e := (Finset.mem_filter.mp hi).2
    have n := (Finset.mem_filter.mp h).2.2
    simp [e] at n)
  have ds : Disjoint (R ∪ P) S := Finset.disjoint_left.mpr (by
    intro i hi h
    have e := (Finset.mem_filter.mp h).2
    change (edges d r i).length=2 at e
    by_cases ok : Upper d r i ∧ i ≠ r
    · have n : (d.children i).length=2 := by simpa [edges,ok] using e
      have nr : d.children i ≠ [] := by intro z; simp [z] at n
      rcases Finset.mem_union.mp hi with rr|pp
      · exact nr (Finset.mem_filter.mp rr).2
      · exact nr (disjoint_derived d r first ok.1 (Finset.mem_filter.mp pp).2.1 ok.2)
    · simp [edges,ok] at e)
  have cap := Finset.card_le_univ ((R ∪ P) ∪ S)
  rw [Finset.card_union_of_disjoint ds,Finset.card_union_of_disjoint dis] at cap
  simpa using cap

theorem all_raw (d : ShortestDag BPHP.Formula) : 40 ≤ (raw d).card := by
  classical
  have supply (k : BPHP.Collision) : ∃ j : Ix d, j ∈ raw d ∧ d.pi.get j=k.clause := by
    obtain ⟨j,_,z,b⟩ := d.active_initial_clause (BPHP.sample k 0)
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩,BPHP.sample_only_axiom k 0 (d.axiom_of_no_children j z) b⟩
  choose idx mem eq using supply
  let f (k : BPHP.Collision) : ↥(raw d) := ⟨idx k,mem k⟩
  have inj : Function.Injective f := by
    intro i j h
    have v : idx i = idx j := congrArg Subtype.val h
    exact BPHP.clause_injective ((eq i).symm.trans ((congrArg d.pi.get v).trans (eq j)))
  have count := Fintype.card_le_of_injective f inj
  simpa [BPHP.collision_count] using count

theorem exterior (d : ShortestDag BPHP.Formula) (r : Ix d) (nr : d.children r ≠ [])
    (A : Finset BPHP.Collision) (witness : ∀ k∈A, ∃ a : BPHP.Variable → Bool,
      LinClauseSat a (d.pi.get r) ∧ ∀ C∈BPHP.Formula, ¬ LinClauseSat a C → C=k.clause) :
    A.card + 1 ≤ (sources d r).card := by
  classical
  have ex (k : A) : ∃ j, j∈sources d r ∧ j≠r ∧ d.pi.get j=k.val.clause := by
    obtain ⟨a,ok,only⟩ := witness k.val k.property
    obtain ⟨j,up,leaf,name⟩ := outside_private d r _ a ok only
    have ne : j≠r := by rintro rfl; exact nr leaf
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,up⟩,
      by simp [edges,up,ne,leaf]⟩,ne,name⟩
  choose idx mem ne eq using ex
  let f (k : A) : ↥((sources d r).erase r) := ⟨idx k,Finset.mem_erase.mpr ⟨ne k,mem k⟩⟩
  have inj : Function.Injective f := by
    intro i j h
    have v : idx i = idx j := congrArg Subtype.val h
    exact Subtype.ext (BPHP.clause_injective ((eq i).symm.trans ((congrArg d.pi.get v).trans (eq j))))
  have less := Fintype.card_le_of_injective f inj
  have bound : A.card ≤ ((sources d r).erase r).card := by simpa only [Fintype.card_coe] using less
  have cr : r ∈ sources d r := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,upper_cut d r⟩,by simp [edges]⟩
  have h := Finset.card_erase_add_one cr
  omega

theorem first_cut_price (d : ShortestDag BPHP.Formula) (r : Ix d) (nr : d.children r ≠ [])
    (shared : 2 ≤ d.incoming r)
    (first : ∀ j : Ix d, Lower d r j → j≠r → d.children j≠[] → d.incoming j=1)
    (A : Finset BPHP.Collision) (witness : ∀ k∈A, ∃ a : BPHP.Variable → Bool,
      LinClauseSat a (d.pi.get r) ∧ ∀ C∈BPHP.Formula, ¬ LinClauseSat a C → C=k.clause) :
    40 + (producer d r).card + A.card+1 ≤ d.pi.length := by
  have c := distinct_counts d r first
  have h := splits_pay_sources d r shared
  have f := exterior d r nr A witness
  have g := all_raw d
  omega
end PEqualNP.Outside.L_pcx_134_aux.Cut
namespace PEqualNP.Outside.L_pcx_134_aux.Cut
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_134.PrivateGeometryBase
open Dag
open scoped Classical
variable {V : Type} [DecidableEq V] {F : Set (LinClause V)} (d : ShortestDag F)
def First (r : Ix d) : Prop := ∀ u : Ix d, Lower d r u → u≠r → d.children u≠[] → d.incoming u=1

theorem prev {i j : Ix d} (h : Lower d i j) :
    i=j ∨ ∃ t, Lower d i t ∧ j∈d.children t := by
  cases h with
  | refl => exact .inl rfl
  | tail h e => exact .inr ⟨_,h,e⟩

theorem belowFirst {r i : Ix d} (first : First d r) (step : i∈d.children r) : First d i := by
  intro u path _ nonraw
  have lt := (d.children_lt r i step).trans_le (reach_mono d path)
  exact first u ((Relation.ReflTransGen.single step).trans path) lt.ne' nonraw

theorem disjoint_branches {r a b : Ix d} (first : First d r)
    (ra : a∈d.children r) (rb : b∈d.children r) (ne : a≠b) :
    ∀ u : Ix d, Lower d a u → Lower d b u → d.children u ≠ [] → False := by
  intro u
  have aux (k : Nat) : ∀ u : Ix d, u.val=k → Lower d a u → Lower d b u → d.children u≠[] → False := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hu p t raw
      have hru : r<u := (d.children_lt r a ra).trans_le (reach_mono d p)
      have I := first u ((Relation.ReflTransGen.single ra).trans p) hru.ne' raw
      rcases prev d p with h|⟨j,pj,ej⟩
      · subst u
        rcases prev d t with h|⟨j,tj,ej⟩
        · exact ne h.symm
        · have h := d.parent_unique I ra ej
          have f := reach_mono d tj
          have g := d.children_lt r b rb
          exact (not_le_of_gt g) (h ▸ f)
      · rcases prev d t with h|⟨v,tv,ev⟩
        · subst u
          have h := d.parent_unique I rb ej
          have f := reach_mono d pj
          have g := d.children_lt r a ra
          exact (not_le_of_gt g) (h ▸ f)
        · have h := d.parent_unique I ej ev
          subst v
          have lt := d.children_lt j u ej
          exact ih j.val (by change j.val < u.val at lt; omega) j rfl pj tv (fun z => by simp [z] at ej)
  exact aux u.val u rfl

theorem producer_child {r j : Ix d} (step : j∈d.children r) : producer d j ⊆ producer d r := by
  intro u hm
  obtain ⟨_,p,c⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Relation.ReflTransGen.single step).trans p,c⟩

theorem producer_branch {r a b : Ix d} (first : First d r)
    (len : (d.children r).length=2) (ra : a∈d.children r) (rb : b∈d.children r) (ne : a≠b) :
    (producer d a).card + (producer d b).card + 1 ≤ (producer d r).card := by
  classical
  let A := producer d a
  let B := producer d b
  have dis : Disjoint A B := Finset.disjoint_left.mpr (by
    intro u ha hb
    obtain ⟨_,pa,ln⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,pb,_⟩ := Finset.mem_filter.mp hb
    exact disjoint_branches d first ra rb ne u pa pb (fun z => by simp [z] at ln))
  have absent : r∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.mp h with l|t
    · exact (not_le_of_gt (d.children_lt r a ra)) (reach_mono d (Finset.mem_filter.mp l).2.1)
    · exact (not_le_of_gt (d.children_lt r b rb)) (reach_mono d (Finset.mem_filter.mp t).2.1)
  have sub : insert r (A ∪ B) ⊆ producer d r := by
    intro u hu
    rcases Finset.mem_insert.mp hu with h|mem
    · subst u; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl,len⟩
    · rcases Finset.mem_union.mp mem with l|t
      · exact producer_child d ra l
      · exact producer_child d rb t
  have h := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem absent,Finset.card_union_of_disjoint dis] at h
  exact h
end PEqualNP.Outside.L_pcx_134_aux.Cut
namespace PEqualNP.Outside.L_pcx_134_aux.Rotated
abbrev Board := Fin 256
abbrev Label := Fin 40
abbrev Slot := Fin 48
def physical : Array Nat := #[
0, 7, 9, 14,
18, 21, 27, 28,
35, 36, 42, 45,
49, 54, 56, 63,
64, 71, 73, 78,
82, 85, 91, 92,
99, 100, 106, 109,
113, 118, 120, 127,
128, 135, 137, 142,
146, 149, 155, 156,
163, 164, 170, 173,
177, 182, 184, 191,
192, 199, 201, 206,
210, 213, 219, 220,
227, 228, 234, 237,
241, 246, 248, 255,
256, 263, 265, 270,
274, 277, 283, 284,
291, 292, 298, 301,
305, 310, 312, 319,
320, 327, 329, 334,
338, 341, 347, 348,
355, 356, 362, 365,
369, 374, 376, 383,
384, 391, 393, 398,
402, 405, 411, 412,
419, 420, 426, 429,
433, 438, 440, 447,
448, 455, 457, 462,
466, 469, 475, 476,
483, 484, 490, 493,
497, 502, 504, 511,
512, 519, 521, 526,
530, 533, 539, 540,
547, 548, 554, 557,
561, 566, 568, 575,
576, 583, 585, 590,
594, 597, 603, 604,
611, 612, 618, 621,
625, 630, 632, 639,
640, 647, 649, 654,
658, 661, 667, 668,
675, 676, 682, 685,
689, 694, 696, 703,
704, 711, 713, 718,
722, 725, 731, 732,
739, 740, 746, 749,
753, 758, 760, 767,
768, 775, 777, 782,
786, 789, 795, 796,
803, 804, 810, 813,
817, 822, 824, 831,
832, 839, 841, 846,
850, 853, 859, 860,
867, 868, 874, 877,
881, 886, 888, 895,
896, 903, 905, 910,
914, 917, 923, 924,
931, 932, 938, 941,
945, 950, 952, 959,
960, 967, 969, 974,
978, 981, 987, 988,
995, 996, 1002, 1005,
1009, 1014, 1016, 1023]
def rawMasks : Array Nat := #[
0x1111111111, 0x1110000000, 0x1110000000, 0x1110000000,
0x1001100000, 0x1000020022, 0x1000000000, 0x1000001100,
0x1001100000, 0x1000001100, 0x1000040044, 0x1000000000,
0x1001100000, 0x1000000000, 0x1000001100, 0x1000080088,
0x101011011, 0x100200000, 0x100000200, 0x100000000,
0x21000000, 0x20220222, 0x20000000, 0x20001000,
0x1000000, 0x201000, 0x40044, 0x200,
0x1000200, 0x200000, 0x1000, 0x80088,
0x101011011, 0x100000000, 0x100400000, 0x100000400,
0x1000400, 0x20022, 0x400000, 0x1000,
0x41000000, 0x40001000, 0x40440444, 0x40000000,
0x1000000, 0x400, 0x401000, 0x80088,
0x101011011, 0x100000800, 0x100000000, 0x100800000,
0x1000000, 0x20022, 0x800, 0x801000,
0x1000800, 0x1000, 0x40044, 0x800000,
0x81000000, 0x80000000, 0x80001000, 0x80880888,
0x10110111, 0x12000000, 0x10002000, 0x10000000,
0x200100000, 0x202022022, 0x200000000, 0x200000100,
0x100000, 0x2000100, 0x40044, 0x2000,
0x102000, 0x2000000, 0x100, 0x80088,
0x2000010011, 0x2002200000, 0x2000002200, 0x2000000000,
0x2220000000, 0x2222222222, 0x2220000000, 0x2220000000,
0x2000000000, 0x2002200000, 0x2000040044, 0x2000002200,
0x2000002200, 0x2002200000, 0x2000000000, 0x2000080088,
0x10011, 0x2000000, 0x402000, 0x400,
0x200000400, 0x202022022, 0x200400000, 0x200000000,
0x40000000, 0x42000000, 0x40440444, 0x40002000,
0x2000, 0x2000400, 0x400000, 0x80088,
0x10011, 0x2000800, 0x2000, 0x800000,
0x200000000, 0x202022022, 0x200000800, 0x200800000,
0x800, 0x2000000, 0x40044, 0x802000,
0x80002000, 0x82000000, 0x80000000, 0x80880888,
0x10110111, 0x10000000, 0x14000000, 0x10004000,
0x104000, 0x20022, 0x4000000, 0x100,
0x400100000, 0x400000100, 0x404044044, 0x400000000,
0x100000, 0x4000, 0x4000100, 0x80088,
0x10011, 0x200000, 0x4000200, 0x4000,
0x20004000, 0x20220222, 0x24000000, 0x20000000,
0x400000000, 0x400200000, 0x404044044, 0x400000200,
0x200, 0x204000, 0x4000000, 0x80088,
0x4000010011, 0x4000000000, 0x4004400000, 0x4000004400,
0x4000004400, 0x4000020022, 0x4004400000, 0x4000000000,
0x4440000000, 0x4440000000, 0x4444444444, 0x4440000000,
0x4000000000, 0x4000004400, 0x4004400000, 0x4000080088,
0x10011, 0x800, 0x4000000, 0x804000,
0x4000, 0x20022, 0x4000800, 0x800000,
0x400000800, 0x400000000, 0x404044044, 0x400800000,
0x80000000, 0x80004000, 0x84000000, 0x80880888,
0x10110111, 0x10008000, 0x10000000, 0x18000000,
0x100000, 0x20022, 0x8000, 0x8000100,
0x108000, 0x100, 0x40044, 0x8000000,
0x800100000, 0x800000000, 0x800000100, 0x808088088,
0x10011, 0x208000, 0x200, 0x8000000,
0x20000000, 0x20220222, 0x20008000, 0x28000000,
0x8000, 0x200000, 0x40044, 0x8000200,
0x800000200, 0x800200000, 0x800000000, 0x808088088,
0x10011, 0x8000, 0x400000, 0x8000400,
0x400, 0x20022, 0x408000, 0x8000000,
0x40008000, 0x40000000, 0x40440444, 0x48000000,
0x800000000, 0x800000400, 0x800400000, 0x808088088,
0x8000010011, 0x8000008800, 0x8000000000, 0x8008800000,
0x8000000000, 0x8000020022, 0x8000008800, 0x8008800000,
0x8000008800, 0x8000000000, 0x8000040044, 0x8008800000,
0x8880000000, 0x8880000000, 0x8880000000, 0x8888888888]
def sampleWords : Array Nat := #[
0x0, 0x530dcdb967213de99781e779b7d9e1934b39b1631bc9dae0f4ac5e06ec987432bc68d4c2b234e2c4d8b4721e78e4d24e, 0x5e0bde8b67327e2b97c2e7b2b7e2c69372273663d287e5e0f9ac580decb97421bce9d4817934d9c4e1b46c39b1e49cc9, 0x5e0ddeb946327ee916c2b279e2d9e18d7239b12dd2c99fe0f4ac580bec987413bc68d443e734b7c4d8b46c2778e49c87,
0x5e0dec74bcd4e79e4d34b76e1dc4c6b46c2736e49c87dae0f9a1580bb932e9c2d3b2791873e2d948e1937239b163d2c9, 0xd39e7934736ed9c4e1b46c39b1e49cc99fdae5e0f2a7580dcd9867323d6897c2e7b24d18b7e21d48d88d7227782dd287, 0x530dec8b7432bc2bd4c2d3b24d3473e21dc4b472e4d29fe0f9a75e06deb967217ee99781e79e7918b76ed948e139b1c9, 0xbce9d4c2e7b27934b7e2d9c4e1b47239b1e4d2c9e5e05e0dde9846137e681643d39e4d18736e1d48d8934b1e78631b4e,
0x5e0decb9bce9cb9e792c3b6ed98cd88d6c39782d9cc9e5e0f4a753067432d4c2e7b26134b7e291c4e1b47227b1e4d287, 0xbc689781e79e612cb76e918ce1936c27b1639c879fe0f90dcdb974323de9d4c2cbb279343be2d9c4c6b4723936e4d2c9, 0xe7b2792cb7e2d98cd89372397863d2c99fdae5e0f4a15e0bde8b74217e2bd481cb9e61343b6e91c4e1b44b1eb1e41b4e, 0x580bec984632bc6816c2cbb2612c3be2918ce172b1d2dae0f9a75e0ddeb974137ee9d443e79e7934b76ed9c4b439e4c9,
0x580bb974e9d4e7867934b726d9c4d8b44b3978e41bc99fe0f2ac5e0dec32bcc2d3b2612c73e2918ce193721eb163d24e, 0x580dcd9874213d68d481d3866134732691c4e1b4b1e4e5e0f9ac5e0becb96732bce997c2e7b2792cb7e2d98c7239d2c9, 0x7ee9d4c2d3b2793473e2d9c4d8b4723978e4d2c9dae0ac0dec8b6721bc2b9781e786612cb726918ce18d6c27b12d9c87, 0xe7b26134b7e291c4e1b47227b1e4d2879fdae5e0f9ac5306ecb94613bce91643d386792c7326d98cc6936c3936639cc9,
0x9fdab5d0f95edeb97432bcd4d3b27934b7d9d8b47239b1d28fcae5e0ac0dec8b6721e9c2e786612ce2c4e18d6c27e4c9, 0xbce9d481e7b26134e1b472277863d2c99fcab5e0f9ac5306ecb946133d6897c2d386792cb7e2d9c4c6936c39b1e41b4e, 0xb974bc2bd4c2e7867934e2d9d8b44b39b1639c879fdae5e0f2ac5e0dec327ee99781d3b2612cb7c4e193721e36e4d2c9, 0xcd987421bce9d4c2d3866134b7e2e1b4782d9cc98fdab5e0f9ac5e0becb967327e681643e7b2792cd9c47239b1e4d287,
0xe7b2792c736ed9c4d8937239b1e4d2879fcab5e0f4a15e0bde8b7421bce9d4c2cb9e6134b7e21d48e1b44b1e36639cc9, 0x3de99781cbb2612cb76e1dc4e17278e4d2c98fcae5e0f9a75e0ddeb97413bc68d4c2e79e793473e2d948b439b12d9c87, 0xecb97e2b97c2cb9e792cb7e2d9c4d88d6c39b1e48fdab5e0f4a753067432bce9d481e7b26134736e1d48e1b47227d2c9, 0x16c2e79e612c73e21dc4e1936c2778e41bc99fdae5e0f90dcdb97432bc68d443cbb27934b76ed948c6b47239b163d24e,
0xec8b7432e9d4d3b24d34b76e918cb472b12dd2c99fdae5e0f9a75e06deb96721bcc2e79e79183be2d9c4e13978e49c87, 0xd481e7b279343b6ed98ce1b472393663d2878fdab5e05e0dde984613bce997c2d39e4d18b7e291c4d8934b1eb1e49cc9, 0xd4c2e79e4d343be2918cc6b46c27b1631bc98fcae5e0f9a1580bb932bc2b9781d3b27918b76ed9c4e193723978e4d24e, 0x7e68d4c2d39e7934b7e2d98ce1b46c399fcab5e0f2a7580dcd986732bce91643e7b24d183b6e91c4d88d7227b1e4d2c9,
0xde8b6732bce9e7b2732691c4c6937227b1e4d2c98fdab5e0f9ac580decb97421d4c27934b7e2d98ce1b46c3978631b4e, 0xdeb94632bc689781b279b726d9c4e18d7239e4d29fdae5e0f4ac580bec9874133de9d4c2e73473e2918cd8b46c27b1c9, 0x8fdae5d0bce997c2b7e291c4b1e49cc99fcab5e0f9ac5e0decb974327e2bd481e7b279347326d98ce1b47239782dd287, 0xbc6816c2e77973e2d9c4e1934b3936e49c878fcae5e0f4ac5e06ec9874327ee9d443b234b726918cd8b4721eb163d2c9,
0x6f7ae5e0f9acecb97432bce9e7b27934b7e2e1b47239b1e49fdac5d05e0dde984613d4c2d39e4d18d9c4d8934b1ed2c9, 0xec8b7432bc689781d3b24d34e2d9b47278e41bc96fdae5d0f9a75e06deb967213de9d4c2e79e7918b7c4e139b163d24e, 0xbce997c2d39e7934e1b46c39b1e4d2876f7ac5d0f2a7580dcd9867327e2bd481e7b24d18b7e2d9c4d88d722736639cc9, 0xec74bc6816c2e79e4d34b7d9c6b46c2778e4d2c99f7ae5d0f9a1580bb9327ee9d443d3b27918e2c4e1937239b12d9c87,
0xdeb94632e9d4b27973e21dc4e18d7239b1639c876fdae5d0f4ac580bec987413bcc2e734b76ed948d8b46c2736e4d2c9, 0x3d68d481e7b2b7e2d9c4c6937227782d9cc99fdac5d0f9ac580decb97421bce997c27934736e1d48e1b46c39b1e4d287, 0xcdb967217ee9d4c2e779b76e1dc4e1934b39b1d29f7ae5d0f4ac5e06ec987432bc2b9781b23473e2d948d8b4721ee4c9, 0x9fdae5e07e68d4c2736ed9c47863d2c96f7ac5d0f9ac5e0decb97432bce91643e7b27934b7e21d48e1b47239b1e41b4e,
0xe7b26134b7e2d98ce1b47227b1e49cc96f7ac5d0f9ac5306ecb94613bce9d4c2d386792c3b6e91c4c6936c39782dd287, 0x9781d3b279343be2918cd8b4723936e49c879f7ae5d0ac0dec8b6721bc68d4c2e786612cb76ed9c4e18d6c27b163d2c9, 0x7e2b97c2d38661343b6ed98ce1b4b1e4d2c99fdac5d0f9ac5e0becb96732bce9d481e7b2792cb7e291c4723978631b4e, 0xb9747ee916c2e7867934b76e918cd8b44b39e4d26fdae5d0f2ac5e0dec32bc68d443d3b2612c3be2d9c4e193721eb1c9,
0xec984632bcd4cbb2612c73e2d9c4e172b1631bc99f7ae5d0f9a75e0ddeb97413e9c2e79e7934b726918cb43978e4d24e, 0xbce9d481e7b2792cb7e291c4d89372396f7ac5d0f4a15e0bde8b74213d6897c2cb9e61347326d98ce1b44b1eb1e4d2c9, 0xd4c2e79e612cb726d9c4e1936c27b12dd2c96fdae5d0f90dcdb974327ee99781cbb2793473e2918cc6b4723978e49c87, 0xd4c2cb9e792c732691c4d88d6c393663d2879fdac5d0f4a7530674327e681643e7b26134b7e2d98ce1b47227b1e49cc9,
0x9fdae5e0ac5eec986721e9d4e79e612ce2d9e1936c27e4d28fcac5b0f90dcdb97432bcc2cbb27934b7c4c6b47239b1c9, 0xecb93d68d481cb9e792cb7e2d88d6c39b1e4d2c99fcae5b0f4a753067432bce997c2e7b26134d9c4e1b4722778631b4e, 0xec9846327ee9d4c2cbb2612cb7d9e17236e49c879fdac5b0f9a75e0ddeb97413bc2b9781e79e7934e2c4b439b163d2c9, 0x7e68d4c2e7b2792cd8937239b1e49cc98fdae5b0f4a15e0bde8b7421bce91643cb9e6134b7e2d9c4e1b44b1e782dd287,
0xcd987421bce9d3866134b7e2d9c4e1b43663d2879fcae5b0f9ac5e0becb96732d4c2e7b2792c736e1d487239b1e49cc9, 0x9781e786793473e21dc4d8b44b39b12dd2c98fcac5b0f2ac5e0dec323de9d4c2d3b2612cb76ed948e193721e78e49c87, 0xbce997c2e7b26134736ed9c4e1b472278fdae5b0f9ac5306ecb946137e2bd481d386792cb7e21d48c6936c39b1e4d2c9, 0x16c2d3b27934b76e1dc4d8b47239b1631bc99fdac5b0ac0dec8b67217ee9d443e786612c73e2d948e18d6c2778e4d24e,
0xcdb96721bcd4e7793be2918ce1934b3978e4d2c99fdac5b0f4ac5e06ec987432e9c2b234b76ed9c4d8b4721eb12d9c87, 0x9fcac5e0bce9d481b7e2d98cb1e4d2878fdae5b0f9ac5e0decb974323d6897c2e7b279343b6e91c4e1b4723936639cc9, 0xbc2bd4c2b279b76e918ce18d723978e41bc98fcac5b0f4ac580bec9874137ee99781e7343be2d9c4d8b46c27b163d24e, 0xde8b6732bce9d4c2e7b23b6ed98cc6937227b1e49fcae5b0f9ac580decb974217e6816437934b7e291c4e1b46c39d2c9,
0xd39e7934b7e291c4e1b46c397863d2c98fdae5b0f2a7580dcd986732bce9d4c2e7b24d187326d98cd88d7227b1e41b4e, 0xec743de99781e79e4d3473e2d9c4c6b46c27b1d29fdac5b0f9a1580bb932bc68d4c2d3b27918b726918ce1937239e4c9, 0x97c2e7b27934732691c4e1b47239782d9cc99fcae5b05e0dde984613bce9d481d39e4d18b7e2d98cd8934b1eb1e4d287, 0x7ee916c2d3b24d34b726d9c4b472b1639c878fcac5b0f9a75e06deb96721bc68d443e79e791873e2918ce13936e4d2c9,
0x6fdae5e0f95eec747ee9d4c2e77973e2d9c4e17278e4d2c99f3ab5b0ac0db932bc2b9781b234b726918cb439b12d9c87, 0x7e68d4c2b7e291c4d8937239b1e4d2876f3ae5b0f9ac5306cd986732bce91643e7b279347326d98ce1b44b1e36639cc9, 0xec8b7432e9d4b279b726d9c4e1936c2778e41bc96fdab5b0f2ac5e0ddeb96721bcc2e73473e2918cc6b47239b163d24e, 0xecb974323d68d481e7b2732691c4d88d6c39b1e49fdae5b0f9ac5e0bde984613bce997c27934b7e2d98ce1b47227d2c9,
0xd39e7934b7e2d98ce1b472277863d2c96f3ae5b0f4a15e0becb974327e2bd481e7b24d183b6e91c4c6936c39b1e41b4e, 0xbc6816c2e79e4d343be2918cd8b47239b1d29f3ab5b0f9a75e0dec9874327ee9d443d3b27918b76ed9c4e18d6c27e4c9, 0xde8b6732bce9e7b279343b6ed98ce1b4782d9cc99fdae5b0f4a75306ecb97421d4c2d39e4d18b7e291c47239b1e4d287, 0x9781d3b24d34b76e918cd8b44b39b1639c876fdab5b0f90dec9874133de9d4c2e79e79183be2d9c4e193721e36e4d2c9,
0xb974bc2bd4c2e79e612c73e21dc4e18d7239e4d26fdab5b0f9a75e06ec327ee99781cbb27934b76ed948d8b46c27b1c9, 0xd4c2cb9e792cb7e2d9c4c6937227b1e4d2c99fdae5b05e0decb967327e681643e7b26134736e1d48e1b46c3978631b4e, 0xbcd4cbb2612cb76e1dc4e1934b3936e49c879f3ab5b0f9a1580bec8b6721e9c2e79e793473e2d948d8b4721eb163d2c9, 0xbce9d481e7b2792c736ed9c4b1e49cc96f3ae5b0f2a7580decb946133d6897c2cb9e6134b7e21d48e1b47239782dd287,
0xecb97e2b97c2d3866134b7e2e1b472393663d2879fdae5b0f9ac580d7432bce9d481e7b2792cd9c4d8934b1eb1e49cc9, 0xec9867217ee916c2e7867934e2d9b472b12dd2c96fdab5b0f4ac580bcdb97432bc68d443d3b2612cb7c4e13978e49c87, 0x9fdab5e0ecb96732e7b26134e1b46c396f3ae5b0f9ac5e0dde8b7421bce9d4c2d386792cb7e2d9c4d88d7227b1e4d2c9, 0x3de99781d3b27934b7d9c6b46c27b1631bc99f3ab5b0f4ac5e06deb97413bc68d4c2e786612ce2c4e193723978e4d24e,
0xe7b26134b7e291c4e1b46c39b1e49cc98fda85d0f9ac5e0dde8b74217e2bd481d386792c7326d98cd88d7227782dd287, 0xd3b2793473e2d9c4c6b46c2736e49c879fdae5d0f4ac5e06deb974137ee9d443e786612cb726918ce1937239b163d2c9, 0xecb9bce9d3866134732691c4e1b47239b1e4d2c99fca85d0f9ac580d7432d4c2e7b2792cb7e2d98cd8934b1e78631b4e, 0xec986721bc689781e7867934b726d9c4b472e4d28fcae5d0f4ac580bcdb974323de9d4c2d3b2612c73e2918ce139b1c9,
0xcbb2612c3be2918ce1934b39b1631bc99fdae5d0f9a1580bec8b6721bc2b9781e79e7934b76ed9c4d8b4721e78e4d24e, 0xde9874327e68d4c2e7b2792cb7e2d98c8fda85d0f2a7580decb94613bce91643cb9e61343b6e91c4e1b47239b1e4d2c9, 0xb974e9d4e79e612cb76e918ce18d7239b12dd2c98fcae5d0f9a75e06ec32bcc2cbb279343be2d9c4d8b46c2778e49c87, 0xd481cb9e792c3b6ed98cc69372273663d2879fca85d05e0decb96732bce997c2e7b26134b7e291c4e1b46c39b1e49cc9,
0xde8b67327e2b97c2e7b27934b7e2d9c4e1b4b1e49fca85d0f4a75306ecb97421bce9d481d39e4d18736e1d487239d2c9, 0x16c2d3b24d3473e21dc4d8b44b3978e41bc98fcae5d0f90dec987413bc68d443e79e7918b76ed948e193721eb163d24e, 0xd39e7934736ed9c4e1b47227b1e4d2878fda85d0f4a15e0becb97432bce9d4c2e7b24d18b7e21d48c6936c3936639cc9, 0xe79e4d34b76e1dc4d8b4723978e4d2c99fdae5d0f9a75e0dec987432bc68d4c2d3b2791873e2d948e18d6c27b12d9c87,
0xec8b7432bc2bd4c2b279e2d9e1936c27b1639c878fcae5d0f2ac5e0ddeb967217ee99781e734b7c4c6b4723936e4d2c9, 0xecb97432bce9d4c2e7b2b7e2d88d6c39782d9cc99fca85d0f9ac5e0bde9846137e6816437934d9c4e1b47227b1e4d287, 0xa9038fca85e08e242e84f95eec74bcd4e779b7d9e172b1d2fd579fdae5d0db717bd1ac0db932e9c2b234e2c4b439e4c9, 0xecb97421bce9d481d89372397863d2c98fda85d0f9ac5306cd9867323d6897c2e7b27934b7e2d9c4e1b44b1eb1e41b4e,
0xd4c2d3b24d34b726d9c4d8b44b39b12dd2c99f7ae5e0f90dec9874137ee99781e79e791873e2918ce193721e78e49c87, 0xbce9d4c2e7b27934732691c4e1b43663d2874f7ac5e0f4a75306ecb974217e681643d39e4d18b7e2d98c7239b1e49cc9, 0xbcd4e79e4d3473e2d9c4d8b47239b1631bc94fdae5e0f9a75e0dec987432e9c2d3b27918b726918ce18d6c2778e4d24e, 0xbce9d481d39e7934b7e291c4e1b472279fdac5e0f4a15e0becb974323d6897c2e7b24d187326d98cc6936c39b1e4d2c9,
0x7e2b97c2e7b23b6ed98cd88d6c39b1e4d2c94f7ac5e0f9ac5e0bde984613bce9d4817934b7e291c4e1b4722778631b4e, 0x74327ee916c2b279b76e918ce1936c27e4d29f7ae5e0926df2ac5e0ddeb96721bc68d443e7343be2d9c4c6b47239b1c9, 0xecb97421b7e2d98cd8937239b1e49cc99fdac5e0f9ac5306cd986732bce9d4c2e7b279343b6e91c4e1b44b1e782dd287, 0x9f7ac5d0f95eec743de99781e7793be2918ce17236e49c874fdae5e0ac0db932bc68d4c2b234b76ed9c4b439b163d2c9,
0x7ee9d4c2d3b27934b76e1dc4c6b46c27b1d24fdae5e0f4ac5e06deb97413bc2b9781e786612c73e2d948e1937239e4c9, 0xe7b26134736ed9c4e1b46c397863d2c99fdac5e0f9ac5e0dde8b7421bce91643d386792cb7e21d48d88d7227b1e41b4e, 0x6721e9d4e786793473e21dc4b472b1639c879f7ae5e06b94f4ac580bcdb97432bcc2d3b2612cb76ed948e13936e4d2c9, 0xd481d3866134b7e2d9c4e1b47239782d9cc94f7ac5e0f9ac580d7432bce997c2e7b2792c736e1d48d8934b1eb1e4d287,
0xde987432bce997c2e7b2792cb1e4d2879fdac5e0f2a7580decb946137e2bd481cb9e6134b7e2d9c4e1b4723936639cc9, 0xbc6816c2cbb2612cb7d9e1934b3978e4d2c94fdae5e0f9a1580bec8b67217ee9d443e79e7934e2c4d8b4721eb12d9c87, 0x9fdae5d0f9accd987421bce9cb9e792cb7e2c6937227b1e44f7ac5e05e0decb96732d4c2e7b26134d9c4e1b46c39d2c9, 0xbc689781e79e612ce2d9e18d723978e41bc99f7ae5e09966f9a75e06ec323de9d4c2cbb27934b7c4d8b46c27b163d24e,
0x97c2cb9e792c732691c4c6937227782d9cc98fdae5e05e0decb96732bce9d481e7b26134b7e2d98ce1b46c39b1e4d287, 0x16c2e79e612cb726d9c4e18d7239b1639c879fdac5e0f9a75e06ec32bc68d443cbb2793473e2918cd8b46c2736e4d2c9, 0xde987432e7b2792cb7e291c47863d2c99fcae5e0f2a7580decb94613bce9d4c2cb9e61347326d98ce1b47239b1e41b4e, 0x3de99781cbb2612c73e2d9c4e1934b39b1d28fcac5e0f9a1580bec8b6721bc68d4c2e79e7934b726918cd8b4721ee4c9,
0xbc2bd4c2e7867934b76e918cb47278e41bc99fdac5e0f4ac580bcdb974327ee99781d3b2612c3be2d9c4e139b163d24e, 0xbce9d4c2d38661343b6ed98ce1b47239b1e48fdae5e0edb8f9ac580d74327e681643e7b2792cb7e291c4d8934b1ed2c9, 0xbcd4d3b279343be2918cc6b46c2778e4d2c98fcac5e0f4ac5e06deb97413e9c2e786612cb76ed9c4e1937239b12d9c87, 0xe7b26134b7e2d98ce1b46c39b1e4d2879fcae5e0f9ac5e0dde8b74213d6897c2d386792c3b6e91c4d88d722736639cc9,
0xecb97421bce997c2736ed9c4d89372399fcae5e0f9ac5306cd9867327e2bd481e7b27934b7e21d48e1b44b1eb1e4d2c9, 0x9fdae590f95eec74bc6816c2e779b76e1dc4e172b1631bc98fcac5e0ac0db9327ee9d443b23473e2d948b43978e4d24e, 0x7432bce9e7b2b7e2d9c4d88d6c393663d2878fdae5e0beebf9ac5e0bde984613d4c27934736e1d48e1b47227b1e49cc9, 0xbc689781b27973e21dc4e1936c27b12dd2c99fdac5e0f2ac5e0ddeb967213de9d4c2e734b76ed948c6b4723978e49c87,
0x7ee9d4c2e79e4d34b7d9d8b4723936e49c878fcac5e0f9a75e0dec987432bc2b9781d3b27918e2c4e18d6c27b163d2c9, 0x7e68d4c2d39e7934e1b47227b1e49cc99fcae5e0f4a15e0becb97432bce91643e7b24d18b7e2d9c4c6936c39782dd287, 0x8fcae590ac5edeb94632e9d4d3b24d34e2d9d8b44b39e4d29fdac5e0f90dec987413bcc2e79e7918b7c4e193721eb1c9, 0x67323d68d481e7b27934b7e2e1b4b1e4d2c98fdae5e0b3e6f4a75306ecb97421bce997c2d39e4d18d9c4723978631b4e,
0x9fdae5e0f9acecb9bce9d4c2e7b2b7e2d9c4e1b4b1e4d2c96f7a35705e0d74327e6816437934736e1d48723978631b4e, 0xec986721bc2bd4c2b27973e21dc4d8b44b39e4d29f7ae570f9a75e06cdb974327ee99781e734b76ed948e193721eb1c9, 0xbce9d481736ed9c4e1b47227b1e49cc99fda3570f2a7580dde8b74213d6897c2e7b27934b7e21d48c6936c39782dd287, 0xec984632bcd4e779b76e1dc4d8b4723936e49c876fdae570f9a1580bdeb97413e9c2b23473e2d948e18d6c27b163d2c9,
0xb9747ee916c2d3b24d34e2d9e1936c27b12dd2c99f7ae570f4ac580bec32bc68d443e79e7918b7c4c6b4723978e49c87, 0x7e2b97c2e7b27934b7e2d88d6c393663d2876f7a3570f9ac580decb96732bce9d481d39e4d18d9c4e1b47227b1e49cc9, 0xdeb974323de99781e79e4d34b7d9e172b1631bc96fdae570f4ac5e06ec8b6721bc68d4c2d3b27918e2c4b43978e4d24e, 0x6f7ae5e0de987432d39e7934d89372399fda3570f9ac5e0decb94613bce9d4c2e7b24d18b7e2d9c4e1b44b1eb1e4d2c9,
0xe7b2792cb7e291c4e1b46c39b1e4d2879fda3570f9ac5306ecb97432bce91643cb9e61347326d98cd88d722736639cc9, 0xd4c2cbb2612c73e2d9c4c6b46c2778e4d2c96fdae570ac0dec987432bc2b9781e79e7934b726918ce1937239b12d9c87, 0x3d68d481cb9e792c732691c4e1b47239b1e46f7a3570f9ac5e0becb97421bce997c2e7b26134b7e2d98cd8934b1ed2c9, 0xdeb94632e9d4e79e612cb726d9c4b47278e41bc99f7ae570f2ac5e0dec987413bcc2cbb2793473e2918ce139b163d24e,
0xec74bc6816c2d3b279343be2918ce1934b39b1d26fdae570f9a75e0db9327ee9d443e786612cb76ed9c4d8b4721ee4c9, 0xbce997c2e7b26134b7e2d98c7863d2c99fda3570f4a15e0bcd9867327e2bd481d386792c3b6e91c4e1b47239b1e41b4e, 0x9781e7867934b76e918ce18d7239b1639c879f7ae570f90ddeb967213de9d4c2d3b2612c3be2d9c4d8b46c2736e4d2c9, 0xbce9d38661343b6ed98cc6937227782d9cc96f7a3570f4a75306de984613d4c2e7b2792cb7e291c4e1b46c39b1e4d287,
0x16c2e786793473e21dc4e18d723978e41bc99fdab5d0f90ddeb96721bc68d443d3b2612cb76ed948d8b46c27b163d24e, 0x7e2b97c2d3866134b7e2d9c4c6937227b1e48fdae5d0f4a75306de984613bce9d481e7b2792c736e1d48e1b46c39d2c9, 0x9781d3b27934b76e1dc4e1934b3978e4d2c98fcab5d0f9a75e0db932bc68d4c2e786612c73e2d948d8b4721eb12d9c87, 0xecb97421e7b26134736ed9c4b1e4d2879fcae5d0f4a15e0bcd986732bce9d4c2d386792cb7e21d48e1b4723936639cc9,
0xbce9d4c2cb9e792cb7e2e1b47239782d9cc98fdae5d0f9ac5e0becb974217e681643e7b26134d9c4d8934b1eb1e4d287, 0x4632bc2bd4c2e79e612ce2d9b472b1639c879fdab5d0629df2ac5e0dec9874137ee99781cbb27934b7c4e13936e4d2c9, 0xbce9d481e7b2792ce1b46c397863d2c99fcae5d0f9ac5306ecb974323d6897c2cb9e6134b7e2d9c4d88d7227b1e41b4e, 0x9fdae5e0f95ecdb96721bcd4cbb2612cb7d9c6b46c27b1d28fcab5d0ac0dec987432e9c2e79e7934e2c4e1937239e4c9,
0xbc6816c2e79e4d3473e2d9c4e17236e49c878fcab5d0f4ac5e06ec8b67217ee9d443d3b27918b726918cb439b163d2c9, 0xd39e7934b7e291c4d8937239b1e49cc99fcae5d0f9ac5e0decb946137e2bd481e7b24d187326d98ce1b44b1e782dd287, 0xbc689781d3b24d34b726d9c4e1936c27e4d29fdab5d09b64f4ac580bec323de9d4c2e79e791873e2918cc6b47239b1c9, 0xbce9e7b27934732691c4d88d6c39b1e4d2c98fdae5d0f9ac580decb96732d4c2d39e4d18b7e2d98ce1b4722778631b4e,
0xecb967327e68d4c2b7e2d98ce1b472279fcae5d0f2a7580dde8b7421bce91643e7b279343b6e91c4c6936c39b1e4d2c9, 0x7ee9d4c2e7793be2918cd8b47239b1631bc98fcab5d0f9a1580bdeb97413bc2b9781b234b76ed9c4e18d6c2778e4d24e, 0x9fcab5e0f9acecb93d68d481e7b23b6ed98ce1b43663d2878fdae5d05e0d7432bce997c27934b7e291c47239b1e49cc9, 0x6721e9d4b279b76e918cd8b44b39b12dd2c99fdab5d06996f9a75e06cdb97432bcc2e7343be2d9c4e193721e78e49c87,
0xd39e7934736ed9c4d89372397863d2c94f4ae5e0f9ac5e0decb94613bce91643e7b24d18b7e21d48e1b44b1eb1e41b4e, 0xdeb974327ee9d4c2e79e4d34b76e1dc4e172b1d29f4ac5e0f4ac5e06ec8b6721bc2b9781d3b2791873e2d948b439e4c9, 0xe7b27934b7e2d9c4d88d6c39782d9cc99fdae5e0f9ac580decb96732bce997c2d39e4d18736e1d48e1b47227b1e4d287, 0xb974e9d4d3b24d3473e21dc4e1936c27b1639c874fdac5e0f4ac580bec32bcc2e79e7918b76ed948c6b4723936e4d2c9,
0xec984632bc6816c2e779b7d9d8b4723978e4d2c99f4ac5e0f9a1580bdeb974137ee9d443b234e2c4e18d6c27b12d9c87, 0xecb96732bce997c2e1b47227b1e4d2874f4ae5e0f2a7580dde8b74217e2bd481e7b27934b7e2d9c4c6936c3936639cc9, 0xec986721bc689781b279e2d9d8b44b3978e41bc94fdac5e0f9a75e06cdb974323de9d4c2e734b7c4e193721eb163d24e, 0x57024f4ac5d0491c194cf9acecb9bce9e7b2b7e2e1b4b1e4feab9fdae5e0e3b6b3e65e0d7432d4c27934d9c47239d2c9,
0xd3866134732691c4c69372273663d2879fdae5e0f4a75306de9846137e681643e7b2792cb7e2d98ce1b46c39b1e49cc9, 0xd4c2e7867934b726d9c4e18d7239b12dd2c94fdac5e0f90ddeb967217ee99781d3b2612c73e2918cd8b46c2778e49c87, 0xecb97421bce9d481e7b26134b7e291c44f4ae5e0f4a15e0bcd9867323d6897c2d386792c7326d98ce1b47239b1e4d2c9, 0xec74bcd4d3b2793473e2d9c4e1934b39b1631bc99f4ac5e0f9a75e0db932e9c2e786612cb726918cd8b4721e78e4d24e,
0xdeb946327ee916c2e79e612cb76e918cb472e4d24fdac5e0f2ac5e0dec987413bc68d443cbb279343be2d9c4e139b1c9, 0xcb9e792c3b6ed98ce1b47239b1e4d2c99fdae5e0f9ac5e0becb97421bce9d481e7b26134b7e291c4d8934b1e78631b4e, 0x9781cbb2612c3be2918cc6b46c2736e49c879f4ac5e0ac0dec987432bc68d4c2e79e7934b76ed9c4e1937239b163d2c9, 0xe7b2792cb7e2d98ce1b46c39b1e49cc94f4ae5e0f9ac5306ecb97432bce9d4c2cb9e61343b6e91c4d88d7227782dd287,
0x16c2cbb2612cb76e1dc4c6b46c27b1631bc99fdae5e0ac0dec9874327ee9d443e79e793473e2d948e193723978e4d24e, 0xbce997c2e7b2792c736ed9c4e1b46c398fdac5e0f9ac5306ecb974327e2bd481cb9e6134b7e21d48d88d7227b1e4d2c9, 0xbc689781e79e612c73e21dc4b472b12dd2c98fcae5e0f2ac5e0dec9874133de9d4c2cbb27934b76ed948e13978e49c87, 0xbce9cb9e792cb7e2d9c4e1b472393663d2879fcac5e0f9ac5e0becb97421d4c2e7b26134736e1d48d8934b1eb1e49cc9,
0xecb974217e68d4c2e7b26134b1e49cc98fdac5e0f4a15e0bcd986732bce91643d386792cb7e2d9c4e1b47239782dd287, 0x7ee9d4c2d3b27934b7d9e1934b3936e49c879fdae5e0dd77f9a75e0db932bc2b9781e786612ce2c4d8b4721eb163d2c9, 0x3d68d481d3866134b7e2c6937227b1e4d2c99fcac5e0f4a75306de984613bce997c2e7b2792cd9c4e1b46c3978631b4e, 0x9fdac5b0ac5eec8b7432e9d4e7867934e2d9e18d7239e4d28fcae5e0f90ddeb96721bcc2d3b2612cb7c4d8b46c27b1c9,
0x7ee916c2b279b726d9c4d8b44b39b1639c878fcae5e0f9a75e06cdb97432bc68d443e73473e2918ce193721e36e4d2c9, 0x8fdae5b0f9acecb97e2b97c2e7b2732691c4e1b4782d9cc99fcac5e05e0d7432bce9d4817934b7e2d98c7239b1e4d287, 0x46323de99781e77973e2d9c4d8b47239b1d29fdae5e0db71f9a1580bdeb97413bc68d4c2b234b726918ce18d6c27e4c9, 0xecb96732b7e291c4e1b472277863d2c98fdac5e0f2a7580dde8b7421bce9d4c2e7b279347326d98cc6936c39b1e41b4e,
0xbce9d4c2e7b279343b6ed98cd88d6c39b1e49fcac5e0f9ac580decb967327e681643d39e4d18b7e291c4e1b47227d2c9, 0xd4c2d3b24d34b76e918ce1936c2778e41bc98fcae5e0f4ac580bec327ee99781e79e79183be2d9c4c6b47239b163d24e, 0xd39e7934b7e2d98cd8937239b1e4d2878fdac5e0f9ac5e0decb946133d6897c2e7b24d183b6e91c4e1b44b1e36639cc9, 0x7432bcd4e79e4d343be2918ce17278e4d2c99fdae5e07cd6f4ac5e06ec8b6721e9c2d3b27918b76ed9c4b439b12d9c87,
0x9f7ab5b0ac5eb974bc689781b279b76e918cb472b1639c872fdae5e0f90dec323de9d4c2e7343be2d9c4e13936e4d2c9, 0xcd987421bce9e7b23b6ed98ce1b47239782d9cc99fdab5e0f4a75306ecb96732d4c27934b7e291c4d8934b1eb1e4d287, 0xdeb97432bc6816c2e7793be2918cc6b46c27b1d29f7ae5e0f9a75e0dec8b67217ee9d443b234b76ed9c4e1937239e4c9, 0xbce997c2b7e2d98ce1b46c397863d2c92f7ab5e0f4a15e0becb946137e2bd481e7b279343b6e91c4d88d7227b1e41b4e,
0xecb93d68d481e7b27934732691c4c6937227b1e49fdab5e0f9ac5e0b7432bce997c2d39e4d18b7e2d98ce1b46c39d2c9, 0xe9d4d3b24d34b726d9c4e18d723978e41bc92fdae5e0f2ac5e0dcdb97432bcc2e79e791873e2918cd8b46c27b163d24e, 0x7e68d4c2d39e7934b7e291c4b1e4d2872f7ab5e0f9ac5306de8b7421bce91643e7b24d187326d98ce1b4723936639cc9, 0xd4c2e79e4d3473e2d9c4e1934b3978e4d2c99f7ae5e0ac0ddeb97413bc2b9781d3b27918b726918cd8b4721eb12d9c87,
0xec743de99781cbb2612cb7d9d8b47239b1631bc99f7ae5e0f4ac5e06b932bc68d4c2e79e7934e2c4e18d6c2778e4d24e, 0x9fdae5b0ecb97421e7b2792ce1b472272f7ab5e0f9ac5e0dcd986732bce9d4c2cb9e6134b7e2d9c4c6936c39b1e4d2c9, 0x7ee916c2e79e612ce2d9d8b44b39b12dd2c92fdae5e0f4ac580bdeb96721bc68d443cbb27934b7c4e193721e78e49c87, 0xecb974327e2b97c2cb9e792cb7e2e1b43663d2879fdab5e0f9ac580dde984613bce9d481e7b26134d9c47239b1e49cc9,
0xe7b26134736ed9c4d8937239b1e49cc92f7ab5e0f2a7580decb974323d6897c2d386792cb7e21d48e1b44b1e782dd287, 0xcdb96721bcd4d3b27934b76e1dc4e17236e49c879f7ae5e0f9a1580bec987432e9c2e786612c73e2d948b439b163d2c9, 0xd4c2d3866134b7e2d9c4d88d6c39b1e4d2c99fdab5e05e0decb974217e681643e7b2792c736e1d48e1b4722778631b4e, 0xbc2bd4c2e786793473e21dc4e1936c27e4d22fdae5e0f9a75e06ec9874137ee99781d3b2612cb76ed948c6b47239b1c9,
0xd481d38661343b6ed98cd88d6c393663d2879fcae5e05e0decb97421bce997c2e7b2792cb7e291c4e1b47227b1e49cc9, 0xe9d4e7867934b76e918ce1936c27b12dd2c98fca85e0f9a75e06ec987413bcc2d3b2612c3be2d9c4c6b4723978e49c87, 0x7e68d4c2e7b26134b7e2d98cd89372398fdae5e0f2a7580decb97432bce91643d386792c3b6e91c4e1b44b1eb1e4d2c9, 0x7ee9d4c2d3b279343be2918ce172b1631bc99fda85e0f9a1580bec987432bc2b9781e786612cb76ed9c4b43978e4d24e,
0xbc689781e79e612cb726d9c4d8b44b39e4d28fca85e0f4ac580bdeb967213de9d4c2cbb2793473e2918ce193721eb1c9, 0x7432bce9cb9e792c732691c4e1b4b1e4d2c99fcae5e0bde8f9ac580dde984613d4c2e7b26134b7e2d98c723978631b4e, 0x16c2cbb2612c73e2d9c4d8b4723936e49c879fda85e0f4ac5e06b9327ee9d443e79e7934b726918ce18d6c27b163d2c9, 0xe7b2792cb7e291c4e1b47227b1e49cc98fdae5e0f9ac5e0dcd9867327e2bd481cb9e61347326d98cc6936c39782dd287,
0xecb96732bce9d481d39e79347863d2c98fdae5e0f9ac5306de8b74213d6897c2e7b24d18b7e2d9c4e1b47239b1e41b4e, 0x8fcae5d0f95eec984632bcd4e79e4d34b7d9e1934b39b1d29fda85e0ac0ddeb97413e9c2d3b27918e2c4d8b4721ee4c9, 0xbce9d4c2e7b27934b7e2c6937227782d9cc99fcae5e0eebbf9ac5e0b74327e681643d39e4d18d9c4e1b46c39b1e4d287, 0xbc2bd4c2d3b24d34e2d9e18d7239b1639c878fca85e0f2ac5e0dcdb974327ee99781e79e7918b7c4d8b46c2736e4d2c9,
0x3de99781e779b76e1dc4c6b46c2778e4d2c99fda85e0f9a75e0dec8b6721bc68d4c2b23473e2d948e1937239b12d9c87, 0xde987432736ed9c4e1b46c39b1e4d2878fdae5e0f4a15e0becb94613bce9d4c2e7b27934b7e21d48d88d722736639cc9, 0x9fdae5d0ac5eb9747ee916c2b27973e21dc4b47278e41bc98fca85e0f90dec32bc68d443e734b76ed948e139b163d24e, 0x74217e2b97c2e7b2b7e2d9c4e1b47239b1e49fcae5e0e3b6f4a75306ecb96732bce9d4817934736e1d48d8934b1ed2c9,
0x9781e79e4d343be2918ce1934b3936e49c876fdac5d0ac0ddeb97413bc68d4c2d3b27918b76ed9c4d8b4721eb163d2c9, 0xecb96732d39e7934b7e2d98cb1e49cc99fdae5d0f9ac5306de8b7421bce9d4c2e7b24d183b6e91c4e1b47239782dd287, 0x7ee916c2d3b24d34b76e918ce18d7239e4d29f4ac5d0f2ac5e0dcdb97432bc68d443e79e79183be2d9c4d8b46c27b1c9, 0x97c2e7b279343b6ed98cc6937227b1e4d2c96f4ae5d0f9ac5e0b7432bce9d481d39e4d18b7e291c4e1b46c3978631b4e,
0xde987432bce9d481b7e291c4e1b46c399fdae5d0f4a15e0becb946133d6897c2e7b279347326d98cd88d7227b1e4d2c9, 0x7432bcd4e77973e2d9c4c6b46c27b1631bc96fdac5d07dd7f9a75e0dec8b6721e9c2b234b726918ce193723978e4d24e, 0xbce9d4c2e7b2732691c4e1b472393663d2876f4ae5d0f4a75306ecb967327e6816437934b7e2d98cd8934b1eb1e49cc9, 0x6fdae5e0ac5eb974bc2bd4c2b279b726d9c4b472b12dd2c99f4ac5d0f90dec327ee99781e73473e2918ce13978e49c87,
0xbc689781e7867934e2d9e1936c2778e41bc99f4ac5d0f9a75e06ec9874133de9d4c2d3b2612cb7c4c6b47239b163d24e, 0x9fdac5e0f9acde8b6732bce9d3866134b7e2d88d6c39b1e46f4ae5d05e0decb97421d4c2e7b2792cd9c4e1b47227d2c9, 0x6721bc6816c2d3b27934b7d9e17278e4d2c96fdac5d07bd1f9a1580bec9874327ee9d443e786612ce2c4b439b12d9c87, 0xbce997c2e7b26134d8937239b1e4d2879fdae5d0f2a7580decb974327e2bd481d386792cb7e2d9c4e1b44b1e36639cc9,
0x3d68d481cb9e792cb7e2d9c4e1b4782d9cc96f4ae5d0f9ac580dde984613bce997c2e7b26134736e1d487239b1e4d287, 0xe9d4e79e612c73e21dc4d8b44b39b1639c879f4ac5d0f4ac580bdeb96721bcc2cbb27934b76ed948e193721e36e4d2c9, 0xe7b2792c736ed9c4e1b472277863d2c99fdae5d0f9ac5e0dcd986732bce91643cb9e6134b7e21d48c6936c39b1e41b4e, 0x7ee9d4c2cbb2612cb76e1dc4d8b47239b1d26fdac5d0dc76f4ac5e06b932bc2b9781e79e793473e2d948e18d6c27e4c9,
0xe7b2792cb7e2d98ce1b47227b1e4d2879fcac590f9ac5e0dcd9867323d6897c2cb9e61343b6e91c4c6936c3936639cc9, 0xec74bcd4cbb2612c3be2918cd8b4723978e4d2c98fcae590f4ac5e06b932e9c2e79e7934b76ed9c4e18d6c27b12d9c87, 0xecb97432bce9d4c2cb9e792c3b6ed98ce1b4b1e48fdac590f9ac580dde9846137e681643e7b26134b7e291c47239d2c9, 0xe79e612cb76e918cd8b44b3978e41bc99fdae590f4ac580bdeb967217ee99781cbb279343be2d9c4e193721eb163d24e,
0xcdb967213de99781d3b2793473e2d9c4e172b1d28fcae590f9a1580bec987432bc68d4c2e786612cb726918cb439e4c9, 0xe7b26134b7e291c4d89372397863d2c99fcac590f2a7580decb97432bce9d4c2d386792c7326d98ce1b44b1eb1e41b4e, 0xe7867934b726d9c4e1936c27b1639c879fdae590f9a75e06ec987413bc68d443d3b2612c73e2918cc6b4723936e4d2c9, 0x97c2d3866134732691c4d88d6c39782d9cc98fdac5905e0decb97421bce9d481e7b2792cb7e2d98ce1b47227b1e4d287,
0xcd9874213d68d481e7b2b7e2e1b47239b1e4d2c98fdac590f4a75306ecb96732bce997c27934d9c4d8934b1e78631b4e, 0xfe038fcac5e0c73837c8ac5eb974e9d4b279e2d9b472e4d2ab569fdae590926d629df90dec32bcc2e734b7c4e139b1c9, 0xde9874327e68d4c2e1b46c39b1e49cc99fcac590f4a15e0becb94613bce91643e7b27934b7e2d9c4d88d7227782dd287, 0xdeb974327ee9d4c2e779b7d9c6b46c2736e49c878fcae590f9a75e0dec8b6721bc2b9781b234e2c4e1937239b163d2c9,
0xd3b24d3473e21dc4e18d7239b12dd2c99fdae590f2ac5e0dcdb974323de9d4c2e79e7918b76ed948d8b46c2778e49c87, 0xecb9bce9e7b27934b7e2d9c4c69372273663d2878fdac590f9ac5e0b7432d4c2d39e4d18736e1d48e1b46c39b1e49cc9, 0x16c2e79e4d34b76e1dc4e1934b39b1631bc98fcae590ac0ddeb974137ee9d443d3b2791873e2d948d8b4721e78e4d24e, 0xecb96732bce997c2d39e7934736ed9c49fcac590f9ac5306de8b74217e2bd481e7b24d18b7e21d48e1b47239b1e4d2c9]
def lookupWords : Array Nat := #[
0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xfffbeeb6caeaa689e697f93f8ff8bfffffff8607de75c6daffffffffffff5d65544d24503ce34cfcbfcafc9fc8fd9fd81c61440c2040fd9fd8fd9fd8, 0xfffbeeb6caeaa689e6964fff8e2fffffffff8607de75c6daffffffffffff5d65544d24503ce34cfff2cafff248fff6581c61440c2040fff658fff658, 0xfffbeeb6caeaa689e6fe593ffe38bfffffff8607de75c6daffffffffffff5d65544d24503ce34c2fffca27ffc867ffd81c61440c204067ffd867ffd8,
0xfffbeeb7fb3faffabfa689e69648e2ffffff8607de75c6daffffffffffff5d6554fd3fd2fd1fd03ce34c2ca248fd9fd81c61440c2040fd9fd8fd9fd8, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffbeeb6caeaa689e69648e28607defffffffdd73ffdb6bfffffffffffff5d65544d24503ce34c2ca2481c614467ffd80fffc207ffc067ffd867ffd8, 0xffffffffffffbeeb6caeaa689e6964ffffff8e28607de75cfffffffffffffff6585d65544d24503ce34c2ca248fff6da1c61440c2040fff6dafff6da,
0xfffbeeb6cfffaeafffa689e69648e2ffffff8607de75c6daffffffffffff5d6554fff4d2fff4503ce34c2ca248fff6581c61440c2040fff658fff658, 0xffffffffffffbeeb6caeaa689e6964ffffff8e28607de75cffffffffffff67ffd85d65544d24503ce34c2ca2486fffda1c61440c20406fffda6fffda, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffbeeb6caeaa689e69648e28607deffffff77f73f6ff6bfffffffffffff5d65544d24503ce34c2ca2481c6144fd9fd8fc3fc2fc1fc0fd9fd8fd9fd8,
0xfffbeefedb3ffebabfa689e69648e2ffffff8607de75c6daffffffffffff5d65544fffd247ffd03ce34c2ca24867ffd81c61440c204067ffd867ffd8, 0xfffbeeb6caeaa689e69648e28607deffffff75cfff6dafffffffffffffff5d65544d24503ce34c2ca2481c6144fff658fff0c2fff040fff658fff658, 0xffffffffffffbeeb6caeaa689e6964ffffff8e28607de75cfffffffffffffd9fd85d65544d24503ce34c2ca248fdbfda1c61440c2040fdbfdafdbfda, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xaffabfa689e697f93f8e28607ff7bfbeeb6c75c6da67f63fbeeb6cbeeb6cfd3fd24503cefcdfcc2ca248fc7fc65d65541440c2fc1fc05d65545d6554, 0xffffffffffffbeeb6caeaa68ffffffffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffefbbfb6caeaa689e6fe593fffffff8e28607de75cffffffffffff5d65544fffd24503ce34c2ca27ffc86da6581c61440c20406da6586da658, 0xffffffbeeb6caeaa689e69648e2fffffffff860fff7de75cffffffffffff5d65544d24503ce34c2ca248fff1c66da658fff1440c20406da6586da658,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689e6964ffffff8ff8bf8607deffffffffffff6585d65544d24503ce34c2ca2481c675c6dafc5fc40c204075c6da75c6da, 0xffffffbeefffb6caeaa689e69648e2ffffff8607de75cfffffffffffffff5d6554fff4d24503ce34c2ca2481c66da6581440c2fff0406da6586da658, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff67ffd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xffffffbeeb6cfebabfa689e69648e2fffffffe183f7de75cffffffffffff5d65544d24503fffce34c2ca2481c66da65817ffc40c20406da6586da658, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffff6585d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff6585d6fd5fd44d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2860ffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffbeeb6caeafffa68fff9e6964ffffff8e28607de75cffffffffffff5d65544d2450fff3cefff34c2ca2486da6581c61440c20406da6586da658, 0xffffffbeeb6caeaa68fe79bf9648e2ffffff8607defdd73fffffffffffff5d65544d24503ce34c2fffca2481c66da6581440c207ffc06da6586da658, 0xffffffffffffaeaa68ffffff9e6964beeb6cffffff8e2860beeb6cbeeb6c6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caffabfa689e6ffffff9648e28607deffffffffffff6585d65544d24503cefcdfcc2ca24875c6da1c61440c204075c6da75c6da,
0xaeafffa689e6964fff8e28607defffbeeb6c75c6da658fffbeeb6cbeeb6cfff4d24503cefff34c2ca248fff1c65d65541440c2fff0405d65545d6554, 0xffffffbeeb6caeaa689e6964fe38bffffffffe183f7de75cffffffffffff5d65544d24503ce34c2ca2481fffc66da65817ffc40c20406da6586da658, 0xffffffffffffbeeb6caeaa68ffffffffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbffbbfb6caeaa689e697f93fffffff8e28607de75cffffffffffff5d6554fd3fd24503ce34c2cafc9fc86da6581c61440c20406da6586da658,
0xffffffbeeb6cfebabffe9a3f9e6964ffffff8e28607de75cffffffffffff5d65544d24503fffce37ffcc2ca2486da6581c61440c20406da6586da658, 0xffffffffffffbeeb6caeafffa689e6ffffff9648e28607deffffffffffff6585d65544d24503cefff34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffbeeb6caeaa689ff9bf9648e2ffffff8607de77f73fffffffffffff5d65544d24503ce34cfcbfca2481c66da6581440c2fc1fc06da6586da658, 0xffffffffffffaeaa68ffffff9e6964beeb6cffffff8e2860beeb6cbeeb6c6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffd9fd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2fff8607deffffffffffff6585d65544d24503ce34c2ca2481c675c6dafff1440c204075c6da75c6da, 0xfffffffefbbfb6caeaa689e69648e2ffffff8607defdd73fffffffffffff5d65544fffd24503ce34c2ca2481c66da6581440c207ffc06da6586da658,
0xffffffbeeb6caffabfa689e69648e2ffffff87f83f7de75cffffffffffff5d65544d2450fcffce34c2ca2481c66da658fc5fc40c20406da6586da658, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2860ffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff67ffd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff6585d6fff5544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xfebabfa689e6fe593f8e2860fdf7bfbeeb6c75c6dafd963fbeeb6cbeeb6c4fffd24503ce37ffcc2ca2481fffc65d65541440c207ffc05d65545d6554, 0xffffffbeefffb6caeaa689e6964fffffffff8e28607de75cffffffffffff5d6554fff4d24503ce34c2cafff2486da6581c61440c20406da6586da658, 0xffffffbeeb6caeaa689e69648ff8bfffffff87f83f7de75cffffffffffff5d65544d24503ce34c2ca248fc7fc66da658fc5fc40c20406da6586da658, 0xffffffffffffbeeb6caeaa68ffffffffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffbeeb6caeafffa689e69648e2ffffff860fff7de75cffffffffffff5d65544d2450fff3ce34c2ca2481c66da658fff1440c20406da6586da658, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff6585d657ffd44d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2860ffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffd9fd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xffffffbeeb6caffabfa7fa3f9e6964ffffff8e28607de75cffffffffffff5d65544d2450fcffcefcdfcc2ca2486da6581c61440c20406da6586da658, 0xffffffffffffaeaa68ffffff9e6964beeb6cffffff8e2860beeb6cbeeb6c6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6cfebabfa689e6ffffff9648e28607deffffffffffff6585d65544d24503ce37ffcc2ca24875c6da1c61440c204075c6da75c6da, 0xffffffbeeb6caeaa689e6fff9648e2ffffff8607de75cfffffffffffffff5d65544d24503ce34cfff2ca2481c66da6581440c2fff0406da6586da658,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbffbbfb6caeaa689e69648e2ffffff8607de77f73fffffffffffff5d6554fd3fd24503ce34c2ca2481c66da6581440c2fc1fc06da6586da658, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffff6585d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964fffffffe38bf8607deffffffffffff6585d65544d24503ce34c2ca2481c675c6da17ffc40c204075c6da75c6da,
0xaffabfa7fa3f9e69648ff8bf8607debeeb6c77f73f6da658beeb6cbeeb6cfd3fd2fd1fd03ce34cfcbfca2481c65d6554fc5fc40c20405d65545d6554, 0xffffffffffffbeeb6cffffffaeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbeeb6cfebabffe9a3f9e6964ffffff8e28607de75cffffffffffff5d65544d24503fffce37ffcc2ca2486da6581c61440c20406da6586da658, 0xffffffbeeb6caeaa689e6fff9648e2ffffff8607de75cfffffffffffffff5d65544d24503ce34cfff2ca2481c66da6581440c2fff0406da6586da658,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689e6964ffffff8e28607ff7bfffffffffffff6585d65544d24503ce34c2ca2481c675c6da1440c2fc1fc075c6da75c6da, 0xffffffbeeb6caeafffa689e69648e2ffffff860fff7de75cffffffffffff5d65544d2450fff3ce34c2ca2481c66da658fff1440c20406da6586da658, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff67ffd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xfffffffefbbfb6caeaa689e69648e2ffffff8607defdd73fffffffffffff5d65544fffd24503ce34c2ca2481c66da6581440c207ffc06da6586da658, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffff6585d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbffbbfb6caeaa689e6ffffff9648e28607deffffffffffff6585d65544d2fd1fd03ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffffffffff8e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffbeefffb6caeaa689e6964fffffffff8e28607de75cffffffffffff5d6554fff4d24503ce34c2cafff2486da6581c61440c20406da6586da658, 0xffffffbeeb6caeaa689e6964fe38bffffffffe183f7de75cffffffffffff5d65544d24503ce34c2ca2481fffc66da65817ffc40c20406da6586da658, 0xffffffaeaa68ffffff9e6964ffffffbeeb6c8e2860ffffffbeeb6cbeeb6c6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689ff9bfffffff9648e28607deffffffffffff6585d65544d24503ce34c2cafc9fc875c6da1c61440c204075c6da75c6da,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbeefffb6cfffaeaa689e6964ffffff8e28607de75cffffffffffff5d6554fff4d2fff4503ce34c2ca2486da6581c61440c20406da6586da658, 0xffffffbeeb6caeaa689e69648e2860fffffffdf7bffdd73fffffffffffff5d65544d24503ce34c2ca2481c61446da6580fffc207ffc06da6586da658,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbeeb6caeaa689e69648e2860ffffffffffffffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffefbbffedb3faeaa689e6964ffffff8e28607de75cffffffffffff5d65544fffd247ffd03ce34c2ca2486da6581c61440c20406da6586da658, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffff6585d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xffffffbeeb6caeaa689e69648e2860ffffff7defff75cfffffffffffffff5d65544d24503ce34c2ca2481c61446da658fff0c2fff0406da6586da658, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff67ffd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffbeeb6caeaa68fe79bffe593fffffff8e28607de75cffffffffffff5d65544d24503ce34c2fffca27ffc86da6581c61440c20406da6586da658, 0xffffffbeeb6caeaa689e6fff964fffffffff8e28607de75cffffffffffff5d65544d24503ce34cfff2cafff2486da6581c61440c20406da6586da658, 0x96f92e8ef8ae86f82e7e97a8767726b6caea6e66a7668629b6caeab6caea5cd58c5cb58a5c95884474063c53845544d23833c24014405544d25544d2, 0xffffffbeeb6caeaa68ffffffffffffffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff67ffd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2fff8607deffffffffffff6585d65544d24503ce34c2ca2481c675c6dafff1440c204075c6da75c6da, 0xffffffffffffbffbbfb6caeaa689e6ffffff9648e28607deffffffffffff6585d65544d2fd1fd03ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2860ffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffffffffbeeb6caeafffa689e6ffffff9648e28607deffffffffffff6585d65544d24503cefff34c2ca24875c6da1c61440c204075c6da75c6da, 0xfffffffffbeeb6caeafe9a3f9e6964ffffff8e2860fdf7bfffffffffffff5d65544d24503ce34c2d960a2481c675c6da1440c205864075c6da75c6da, 0xffffffbeeb6cffffffffffffaeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xaffabfa7fa3f9e69648ff8bf8607debeeb6c77f73f6da658beeb6cbeeb6cfd3fd2fd1fd03ce34cfcbfca2481c65d6554fc5fc40c20405d65545d6554,
0xffffffffffffbeeb6caeaa689e6964ffffff8e28607ff7bfffffffffffff6585d65544d24503ce34c2ca2481c675c6da1440c2fc1fc075c6da75c6da, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffbeefedb3faeaa689e6964fffffffe38bf8607deffffffffffff5d65544d24503d960e34c2ca2481c675c6da1586440c204075c6da75c6da, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff6585d6fff5544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xffffffbeeb6caeaa689e6964ffffffffffffffffff8e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689ff9bfffffff9648e28607deffffffffffff6585d65544d24503ce34c2cafc9fc875c6da1c61440c204075c6da75c6da, 0xaeafffa689e6964fff8e28607defffbeeb6c75c6da658fffbeeb6cbeeb6cfff4d24503cefff34c2ca248fff1c65d65541440c2fff0405d65545d6554, 0xffffffffffffbeeb6caeaa68fe79bfffffff9648e28607deffffffffffff5d65544d96124503ce34c2ca25864875c6da1c61440c204075c6da75c6da,
0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffff6585d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff6585d657ffd44d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffbeeb6cffffffaeaa689e6964ffffffffffff8e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689e6964ffffff8e28607ff7bfffffffffffff6585d65544d24503ce34c2ca2481c675c6da1440c2fc1fc075c6da75c6da,
0xffffffffffffbeeb6caeaa689e6964fffffffe38bf8607deffffffffffff6585d65544d24503ce34c2ca2481c675c6da17ffc40c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e28607defffffffffffffff5d65546584d24503ce34c2ca2481c675c6da1440c261904075c6da75c6da, 0xffffffffffffbffbbfb6caeaa689e6ffffff9648e28607deffffffffffff6585d65544d2fd1fd03ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffbeeb6caeaa68ffffff9e6964ffffff8e2860ffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xaffabfa7fa3f9e69648ff8bf8607debeeb6c77f73f6da658beeb6cbeeb6cfd3fd2fd1fd03ce34cfcbfca2481c65d6554fc5fc40c20405d65545d6554, 0xfffffffffbeeb6cfffaeafffa689e6ffffff9648e28607deffffffffffff5d65544d24506583ce61934c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6cfebabfa689e6ffffff9648e28607deffffffffffff6585d65544d24503ce37ffcc2ca24875c6da1c61440c204075c6da75c6da,
0xffffffffffffbeeb6caeaa689ff9bfffffff9648e28607deffffffffffff6585d65544d24503ce34c2cafc9fc875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa68ffffffffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfebabfa689e6fe593f8e2860fdf7bfbeeb6c75c6dafd963fbeeb6cbeeb6c4fffd24503ce37ffcc2ca2481fffc65d65541440c207ffc05d65545d6554, 0xfffffffffbeeb6caeaa689e6964fffffffff8e2fff8607deffffffffffff5d65544d24503ce34c2ca2486581c675c6da6191440c204075c6da75c6da,
0xaeafffa68fff9e69648e2fff8607debeeb6c75cfff6da658beeb6cbeeb6cfff4d2fff4503ce34cfff2ca2481c65d6554fff1440c20405d65545d6554, 0xffffffbeeb6caeaa68fe79bf9648e2ffffff8607defdd73fffffffffffff5d65544d24503ce34c2fffca2481c66da6581440c207ffc06da6586da658, 0xffffffffffffbeeb6cffffffaeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbeeb6caffabfa7fa3f9e6964ffffff8e28607de75cffffffffffff5d65544d2450fcffcefcdfcc2ca2486da6581c61440c20406da6586da658,
0xfffffffefbbfb6caeaa689e6fe593fffffff8e28607de75cffffffffffff5d65544fffd24503ce34c2ca27ffc86da6581c61440c20406da6586da658, 0xffffffffffffbeeb6caeaa689e6fffffffff9648e28607deffffffffffff6585d65544d24503ce34c2cafff24875c6da1c61440c204075c6da75c6da, 0xffffffbeeb6caeaa689e69648ff8bfffffff87f83f7de75cffffffffffff5d65544d24503ce34c2ca248fc7fc66da658fc5fc40c20406da6586da658, 0xffffffaeaa68ffffff9e6964ffffffbeeb6c8e2860ffffffbeeb6cbeeb6c6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffd9fd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e28607defffffffffffffff6585d65544d24503ce34c2ca2481c675c6da1440c2fff04075c6da75c6da, 0xffffffbeeb6cfebabfa689e69648e2fffffffe183f7de75cffffffffffff5d65544d24503fffce34c2ca2481c66da65817ffc40c20406da6586da658,
0xffffffbffbbfb6caeaa689e69648e2ffffff8607de77f73fffffffffffff5d6554fd3fd24503ce34c2ca2481c66da6581440c2fc1fc06da6586da658, 0xffffffffffffbeeb6caeaa689e6964ffffffffffff8e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff67ffd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeefffb6caeaa689e6ffffff9648e28607deffffffffffff6585d65544d2fff4503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff67ffd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e28607defffffffffffffff6585d65544d24503ce34c2ca2481c675c6da1440c2fff04075c6da75c6da, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff6585d6fd5fd44d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffbeeb6cffffffaeaa689e6964ffffffffffff8e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffffffffbeeb6caeaa689e6fffffffff9648e28607deffffffffffff6585d65544d24503ce34c2cafff24875c6da1c61440c204075c6da75c6da, 0xfffffffffbeeb6caeaa689e6fe593ffffffffe38bf8607deffffffffffff5d65544d24503ce34c2ca2481d960675c6da1586440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa68ffffffffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xaffabfa689e697f93f8e28607ff7bfbeeb6c75c6da67f63fbeeb6cbeeb6cfd3fd24503cefcdfcc2ca248fc7fc65d65541440c2fc1fc05d65545d6554,
0xffffffffffffbeeb6caeaa689e6964ffffff8ff8bf8607deffffffffffff6585d65544d24503ce34c2ca2481c675c6dafc5fc40c204075c6da75c6da, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2860fdf7bfffffffffffff5d65544d96124503ce34c2ca2481c675c6da1440c205864075c6da75c6da, 0xffffffffffffbeefffb6caeaa689e6ffffff9648e28607deffffffffffff6585d65544d2fff4503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xffffffbeeb6caeaa68ffffff9e6964ffffff8e2860ffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caffabfa689e6ffffff9648e28607deffffffffffff6585d65544d24503cefcdfcc2ca24875c6da1c61440c204075c6da75c6da, 0xaeafffa68fff9e69648e2fff8607debeeb6c75cfff6da658beeb6cbeeb6cfff4d2fff4503ce34cfff2ca2481c65d6554fff1440c20405d65545d6554, 0xfffffffffbeefedb3ffebabfa689e6ffffff9648e28607deffffffffffff5d65544d24503d960e35864c2ca24875c6da1c61440c204075c6da75c6da,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbeeb6caeaa689e69648e2860ffffff7ff7bf77f73fffffffffffff5d65544d24503ce34c2ca2481c61446da658fc3fc2fc1fc06da6586da658, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffefbbffedb3faeaa689e6964ffffff8e28607de75cffffffffffff5d65544fffd247ffd03ce34c2ca2486da6581c61440c20406da6586da658,
0xffffffbeeb6caeaa689ff9bf97f93fffffff8e28607de75cffffffffffff5d65544d24503ce34cfcbfcafc9fc86da6581c61440c20406da6586da658, 0xffffffbeeb6caeaa68ffffffffffffffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbeeb6caeaa68fe79bffe593fffffff8e28607de75cffffffffffff5d65544d24503ce34c2fffca27ffc86da6581c61440c20406da6586da658, 0x964bee8e2bee860bee7dea6875c9e6b6caea6da9a7658a29b6caeab6caea5d634c5d62ca5d62484501c63ce1445544d238f0c24110405544d25544d2,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff67ffd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffbeeb6caeaa689e69648e2860ffffffffffffffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbffbbfb7fb3faeaa689e6964ffffff8e28607de75cffffffffffff5d6554fd3fd2fd1fd03ce34c2ca2486da6581c61440c20406da6586da658,
0xffffffbeeb6caeaa689e69648e2860fffffffdf7bffdd73fffffffffffff5d65544d24503ce34c2ca2481c61446da6580fffc207ffc06da6586da658, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffd9fd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffd9fd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2860ffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689e6964fffffffe38bf8607deffffffffffff6585d65544d24503ce34c2ca2481c675c6da17ffc40c204075c6da75c6da, 0xffffffffffffbeefffb6caeaa689e6ffffff9648e28607deffffffffffff6585d65544d2fff4503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xffffffbeeb6caeaa689e6964ffffffffffffffffff8e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689ff9bfffffff9648e28607deffffffffffff5d65546536124503ce34c2ca60964875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6fffffffff9648e28607deffffffffffff6585d65544d24503ce34c2cafff24875c6da1c61440c204075c6da75c6da, 0xfebabfa689e6fe593f8e2860fdf7bfbeeb6c75c6dafd963fbeeb6cbeeb6c4fffd24503ce37ffcc2ca2481fffc65d65541440c207ffc05d65545d6554,
0xffffffffffffbeeb6cfebabfa689e6ffffff9648e28607deffffffffffff6585d65544d24503ce37ffcc2ca24875c6da1c61440c204075c6da75c6da, 0xaeafffa68fff9e69648e2fff8607debeeb6c75cfff6da658beeb6cbeeb6cfff4d2fff4503ce34cfff2ca2481c65d6554fff1440c20405d65545d6554, 0xfffffffffbeeb6caeaa7fa3f9e6964ffffff8e28607ff7bfffffffffffff5d65544d24503ce34c64b60a2481c675c6da1440c260164075c6da75c6da, 0xffffffbeeb6cffffffffffffaeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffffffffbeeb6caeaa689e6964ffffff8e28607defffffffffffffff6585d65544d24503ce34c2ca2481c675c6da1440c2fff04075c6da75c6da, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff6585d657ffd44d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffbeeb7fb3faeaa689e6964ffffff8ff8bf8607deffffffffffff5d65544d245064f60e34c2ca2481c675c6da6056440c204075c6da75c6da,
0xfebabffe9a3f9e6964fe38bf8607debeeb6cfdd73f6da658beeb6cbeeb6c4fffd247ffd03ce34c2fffca2481c65d655417ffc40c20405d65545d6554, 0xffffffbeeb6caeafffa68fff9e6964ffffff8e28607de75cffffffffffff5d65544d2450fff3cefff34c2ca2486da6581c61440c20406da6586da658, 0xffffffbeeb6caeaa689ff9bf9648e2ffffff8607de77f73fffffffffffff5d65544d24503ce34cfcbfca2481c66da6581440c2fc1fc06da6586da658, 0xffffffffffffbeeb6cffffffaeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffbeefffb6caeaa689e69648e2ffffff8607de75cfffffffffffffff5d6554fff4d24503ce34c2ca2481c66da6581440c2fff0406da6586da658, 0xfffffffffffffefbbfb6caeaa689e6ffffff9648e28607deffffffffffff6585d65544d247ffd03ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffffffffff8e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffd9fd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xffffffbffbbfb6caeaa689e697f93fffffff8e28607de75cffffffffffff5d6554fd3fd24503ce34c2cafc9fc86da6581c61440c20406da6586da658, 0xffffffaeaa68ffffff9e6964ffffffbeeb6c8e2860ffffffbeeb6cbeeb6c6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa68fe79bfffffff9648e28607deffffffffffff6585d65544d24503ce34c2ca27ffc875c6da1c61440c204075c6da75c6da, 0xffffffbeeb6caeaa689e69648e2fffffffff860fff7de75cffffffffffff5d65544d24503ce34c2ca248fff1c66da658fff1440c20406da6586da658,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbeeb6caffabfa689e69648e2ffffff87f83f7de75cffffffffffff5d65544d2450fcffce34c2ca2481c66da658fc5fc40c20406da6586da658, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffff6585d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2860fdf7bfffffffffffff6585d65544d24503ce34c2ca2481c675c6da1440c207ffc075c6da75c6da,
0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffff6585d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xfffffffffffffefbbfb6caeaa689e6ffffff9648e28607deffffffffffff6585d65544d247ffd03ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2860ffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689e6964ffffff8ff8bf8607deffffffffffff6585d65544d24503ce34c2ca2481c675c6dafc5fc40c204075c6da75c6da,
0xffffffffffffbeeb6caeaa689e6964ffffff8e2860fdf7bfffffffffffff6585d65544d24503ce34c2ca2481c675c6da1440c207ffc075c6da75c6da, 0xfffffffffbeeb6cfffaeaa689e6964ffffff8e2fff8607deffffffffffff5d65544d24506583ce34c2ca2481c675c6da6191440c204075c6da75c6da, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff6585d6fd5fd44d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffbeeb6caeaa689e6964ffffffffffffffffff8e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xaffabfa689e697f93f8e28607ff7bfbeeb6c75c6da67f63fbeeb6cbeeb6cfd3fd24503cefcdfcc2ca248fc7fc65d65541440c2fc1fc05d65545d6554, 0xffffffffffffbeeb6caeaa689e6fffffffff9648e28607deffffffffffff5d65546584d24503ce34c2ca61924875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa68fe79bfffffff9648e28607deffffffffffff6585d65544d24503ce34c2ca27ffc875c6da1c61440c204075c6da75c6da,
0xffffffffffffbeeb6caffabfa689e6ffffff9648e28607deffffffffffff6585d65544d24503cefcdfcc2ca24875c6da1c61440c204075c6da75c6da, 0xffffffbeeb6cffffffffffffaeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfebabffe9a3f9e6964fe38bf8607debeeb6cfdd73f6da658beeb6cbeeb6c4fffd247ffd03ce34c2fffca2481c65d655417ffc40c20405d65545d6554, 0xfffffffffbeeb6caeaa68fff9e6964ffffff8e28607defffffffffffffff5d65544d24503ce34c6582ca2481c675c6da1440c261904075c6da75c6da,
0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffd9fd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffbeeb6cffffffaeaa689e6964ffffffffffff8e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689e6964ffffff8e2860fdf7bfffffffffffff6585d65544d24503ce34c2ca2481c675c6da1440c207ffc075c6da75c6da, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607deffffffffffff6585d6fff5544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xffffffbeeb6caeaa68ffffff9e6964ffffff8e2860ffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffbeeb7fb3faffabfa689e6ffffff9648e28607deffffffffffff5d65544d245064f60e60d64c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffbeeb6caeafffa689e6ffffff9648e28607deffffffffffff6585d65544d24503cefff34c2ca24875c6da1c61440c204075c6da75c6da, 0xfebabffe9a3f9e6964fe38bf8607debeeb6cfdd73f6da658beeb6cbeeb6c4fffd247ffd03ce34c2fffca2481c65d655417ffc40c20405d65545d6554,
0xffffffffffffbeeb6caeaa68fe79bfffffff9648e28607deffffffffffff6585d65544d24503ce34c2ca27ffc875c6da1c61440c204075c6da75c6da, 0xaeafffa689e6964fff8e28607defffbeeb6c75c6da658fffbeeb6cbeeb6cfff4d24503cefff34c2ca248fff1c65d65541440c2fff0405d65545d6554, 0xfffffffffbeeb6caeaa689e697f93fffffff8ff8bf8607deffffffffffff5d65544d24503ce34c2ca24864760675c6da6056440c204075c6da75c6da, 0xffffffffffffbeeb6caeaa68ffffffffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffffffffbeeb6caeaa689e6964ffffff8e2fff8607deffffffffffff6585d65544d24503ce34c2ca2481c675c6dafff1440c204075c6da75c6da, 0xfffffffffffffefbbfb6caeaa689e6ffffff9648e28607deffffffffffff6585d65544d247ffd03ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffbeeb6caeaa689e6964ffffff8e28607ff7bfffffffffffff5d65546536124503ce34c2ca2481c675c6da1440c260164075c6da75c6da,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbffbbfb7fb3faeaa689e6964ffffff8e28607de75cffffffffffff5d6554fd3fd2fd1fd03ce34c2ca2486da6581c61440c20406da6586da658, 0xffffffbeeb6caeaa689e69648e2860ffffff7defff75cfffffffffffffff5d65544d24503ce34c2ca2481c61446da658fff0c2fff0406da6586da658, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c,
0xffffffbeeb6caeaa689e69648e2860ffffff7ff7bf77f73fffffffffffff5d65544d24503ce34c2ca2481c61446da658fc3fc2fc1fc06da6586da658, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffff6585d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da,
0xffffffbeeb6caeaa689e6fff964fffffffff8e28607de75cffffffffffff5d65544d24503ce34cfff2cafff2486da6581c61440c20406da6586da658, 0xbe592ebe38aebe182ea5f7a89dd726b6caea99b6a7a19629b6caeab6caea35758c2d758a2575881d140614f3845544d20ce3c20504405544d25544d2, 0xffffffbeeb6caeaa68ffffffffffffffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbeeb6caeaa689ff9bf97f93fffffff8e28607de75cffffffffffff5d65544d24503ce34cfcbfcafc9fc86da6581c61440c20406da6586da658,
0xffffffffffffffffffbeeb6caeaa68ffffff9e69648e2860ffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c, 0xffffffbeefffb6cfffaeaa689e6964ffffff8e28607de75cffffffffffff5d6554fff4d2fff4503ce34c2ca2486da6581c61440c20406da6586da658, 0xfffffffffffffffbeeb6caeaa689e6ffffff9648e28607defffffffffffffd9fd85d65544d24503ce34c2ca24875c6da1c61440c204075c6da75c6da, 0xffffffbeeb6caeaa689e69648e2860ffffffffffffffffffffffffffffff6da6585d65544d24503ce34c2ca2487de75c1c61440c20407de75c7de75c]
def exteriorWords : Array Nat := #[
432, 181, 122, 111,
396, 157, 110, 123,
300, 121, 158, 231,
108, 313, 542, 807,
387, 151, 107, 126,
306, 103, 185, 222,
114, 295, 569, 798,
267, 94, 167, 249,
75, 286, 551, 825,
30, 331, 653, 966]
def parity (x : Nat) : Bool := Nat.testBit 0x6996966996696996966969966996966996696996699696696996966996696996 x

def ask (q x : Board) : Bool := parity (q.val &&& x.val)
def allowed (x : Board) (k : Label) : Prop := (rawMasks[x.val]!).testBit k.val = true
instance (x : Board) (k : Label) : Decidable (allowed x k) := by unfold allowed; infer_instance
def sample (q : Board) (i : Slot) : Board := ⟨(sampleWords[q.val]! >>> (8*i.val)) % 256, Nat.mod_lt _ (by decide)⟩
def lookup (q : Board) (b : Bool) (k : Label) : Nat :=
  (lookupWords[q.val]! >>> (6*(k.val+40*b.toNat))) % 64
def correctRow (q : Board) : Prop := q=0 ∨ (∀ i : Slot, ∀ k : Label,
  allowed (sample q i) k → lookup q (ask q (sample q i)) k = i.val)
instance (q : Board) : Decidable (correctRow q) := by unfold correctRow; infer_instance
private theorem group0 : ∀ i : Fin 8, correctRow ⟨0+i.val,(by omega)⟩ := by decide +kernel
private theorem group1 : ∀ i : Fin 8, correctRow ⟨8+i.val,(by omega)⟩ := by decide +kernel
private theorem group2 : ∀ i : Fin 8, correctRow ⟨16+i.val,(by omega)⟩ := by decide +kernel
private theorem group3 : ∀ i : Fin 8, correctRow ⟨24+i.val,(by omega)⟩ := by decide +kernel
private theorem group4 : ∀ i : Fin 8, correctRow ⟨32+i.val,(by omega)⟩ := by decide +kernel
private theorem group5 : ∀ i : Fin 8, correctRow ⟨40+i.val,(by omega)⟩ := by decide +kernel
private theorem group6 : ∀ i : Fin 8, correctRow ⟨48+i.val,(by omega)⟩ := by decide +kernel
private theorem group7 : ∀ i : Fin 8, correctRow ⟨56+i.val,(by omega)⟩ := by decide +kernel
private theorem group8 : ∀ i : Fin 8, correctRow ⟨64+i.val,(by omega)⟩ := by decide +kernel
private theorem group9 : ∀ i : Fin 8, correctRow ⟨72+i.val,(by omega)⟩ := by decide +kernel
private theorem group10 : ∀ i : Fin 8, correctRow ⟨80+i.val,(by omega)⟩ := by decide +kernel
private theorem group11 : ∀ i : Fin 8, correctRow ⟨88+i.val,(by omega)⟩ := by decide +kernel
private theorem group12 : ∀ i : Fin 8, correctRow ⟨96+i.val,(by omega)⟩ := by decide +kernel
private theorem group13 : ∀ i : Fin 8, correctRow ⟨104+i.val,(by omega)⟩ := by decide +kernel
private theorem group14 : ∀ i : Fin 8, correctRow ⟨112+i.val,(by omega)⟩ := by decide +kernel
private theorem group15 : ∀ i : Fin 8, correctRow ⟨120+i.val,(by omega)⟩ := by decide +kernel
private theorem group16 : ∀ i : Fin 8, correctRow ⟨128+i.val,(by omega)⟩ := by decide +kernel
private theorem group17 : ∀ i : Fin 8, correctRow ⟨136+i.val,(by omega)⟩ := by decide +kernel
private theorem group18 : ∀ i : Fin 8, correctRow ⟨144+i.val,(by omega)⟩ := by decide +kernel
private theorem group19 : ∀ i : Fin 8, correctRow ⟨152+i.val,(by omega)⟩ := by decide +kernel
private theorem group20 : ∀ i : Fin 8, correctRow ⟨160+i.val,(by omega)⟩ := by decide +kernel
private theorem group21 : ∀ i : Fin 8, correctRow ⟨168+i.val,(by omega)⟩ := by decide +kernel
private theorem group22 : ∀ i : Fin 8, correctRow ⟨176+i.val,(by omega)⟩ := by decide +kernel
private theorem group23 : ∀ i : Fin 8, correctRow ⟨184+i.val,(by omega)⟩ := by decide +kernel
private theorem group24 : ∀ i : Fin 8, correctRow ⟨192+i.val,(by omega)⟩ := by decide +kernel
private theorem group25 : ∀ i : Fin 8, correctRow ⟨200+i.val,(by omega)⟩ := by decide +kernel
private theorem group26 : ∀ i : Fin 8, correctRow ⟨208+i.val,(by omega)⟩ := by decide +kernel
private theorem group27 : ∀ i : Fin 8, correctRow ⟨216+i.val,(by omega)⟩ := by decide +kernel
private theorem group28 : ∀ i : Fin 8, correctRow ⟨224+i.val,(by omega)⟩ := by decide +kernel
private theorem group29 : ∀ i : Fin 8, correctRow ⟨232+i.val,(by omega)⟩ := by decide +kernel
private theorem group30 : ∀ i : Fin 8, correctRow ⟨240+i.val,(by omega)⟩ := by decide +kernel
private theorem group31 : ∀ i : Fin 8, correctRow ⟨248+i.val,(by omega)⟩ := by decide +kernel
theorem packed (q : Board) : correctRow q := by
  let i : Fin 8 := ⟨q.val%8,Nat.mod_lt _ (by decide)⟩
  have bound : q.val / 8 < 32 := by omega
  interval_cases h : q.val/8
  · have eq : q = ⟨0+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group0 i
  · have eq : q = ⟨8+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group1 i
  · have eq : q = ⟨16+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group2 i
  · have eq : q = ⟨24+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group3 i
  · have eq : q = ⟨32+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group4 i
  · have eq : q = ⟨40+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group5 i
  · have eq : q = ⟨48+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group6 i
  · have eq : q = ⟨56+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group7 i
  · have eq : q = ⟨64+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group8 i
  · have eq : q = ⟨72+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group9 i
  · have eq : q = ⟨80+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group10 i
  · have eq : q = ⟨88+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group11 i
  · have eq : q = ⟨96+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group12 i
  · have eq : q = ⟨104+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group13 i
  · have eq : q = ⟨112+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group14 i
  · have eq : q = ⟨120+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group15 i
  · have eq : q = ⟨128+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group16 i
  · have eq : q = ⟨136+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group17 i
  · have eq : q = ⟨144+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group18 i
  · have eq : q = ⟨152+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group19 i
  · have eq : q = ⟨160+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group20 i
  · have eq : q = ⟨168+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group21 i
  · have eq : q = ⟨176+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group22 i
  · have eq : q = ⟨184+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group23 i
  · have eq : q = ⟨192+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group24 i
  · have eq : q = ⟨200+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group25 i
  · have eq : q = ⟨208+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group26 i
  · have eq : q = ⟨216+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group27 i
  · have eq : q = ⟨224+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group28 i
  · have eq : q = ⟨232+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group29 i
  · have eq : q = ⟨240+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group30 i
  · have eq : q = ⟨248+i.val,(by dsimp [i]; omega)⟩ := Fin.ext (by dsimp [i]; omega)
    exact eq ▸ group31 i
end PEqualNP.Outside.L_pcx_134_aux.Rotated
namespace PEqualNP.Outside.L_pcx_134_aux.Rotated
inductive Tree where
  | leaf : Label → Tree
  | node : Board → Tree → Tree → Tree
def Tree.out : Tree → Board → Label
  | .leaf k,_ => k
  | .node q l r,x => if ask q x then r.out x else l.out x
def Tree.labels : Tree → List Label
  | .leaf k => [k]
  | .node _ l r => l.labels ++ r.labels
theorem Tree.member (t : Tree) (x : Board) : t.out x ∈ t.labels := by
  induction t with
  | leaf => simp [Tree.out,Tree.labels]
  | node q l r il ir => cases h : ask q x <;> simp [Tree.out,Tree.labels,h,il,ir]
theorem no_one : ∀ k : Label, ∃ x : Board, ¬ allowed x k := by decide +kernel
theorem null_ask (x : Board) : ask 0 x=false := by simp [ask,parity]
theorem price48 (t : Tree) (correct : ∀ x, allowed x (t.out x)) : 48 ≤ t.labels.length := by
  classical
  induction t with
  | leaf k =>
    obtain ⟨x,h⟩ := no_one k
    exact (h (correct x)).elim
  | node q l r il ir =>
    by_cases z : q=0
    · subst q
      have h := il (fun x => by simpa [Tree.out,null_ask] using correct x)
      simp only [Tree.labels,List.length_append]
      omega
    · let output := Tree.node q l r
      let f (i : Slot) := (ask q (sample q i),output.out (sample q i))
      have bound := (packed q).resolve_left z
      have read (i : Slot) : lookup q (f i).1 (f i).2=i.val :=
        bound i _ (correct (sample q i))
      have inj : Function.Injective f := by
        intro i j h
        exact Fin.ext ((read i).symm.trans ((congrArg (fun x => lookup q x.1 x.2) h).trans (read j)))
      let words := l.labels.map (fun k => (false,k)) ++ r.labels.map (fun k => (true,k))
      have sub : (Finset.univ.image f) ⊆ words.toFinset := by
        intro y hy
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
        cases b : ask q (sample q i)
        · simp [f,output,Tree.out,b,words,Tree.member]
        · simp [f,output,Tree.out,b,words,Tree.member]
      have c := (Finset.card_le_card sub).trans (List.toFinset_card_le words)
      rw [Finset.card_image_of_injective _ inj] at c
      simpa [words,Tree.labels] using c
end PEqualNP.Outside.L_pcx_134_aux.Rotated
namespace PEqualNP.Outside.L_pcx_134_aux.Rotated
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_134.PrivateGeometryBase
open Dag
variable {V:Type} [DecidableEq V]
abbrev Form (V : Type) := Finset V
def bit (a : V → Bool) (f : Form V) : Bool := decide (Odd (f.filter (fun v => a v=true)).card)
theorem equation (a : V → Bool) (f : Form V) (v : Bool) : LinEqSat a (f,v) ↔ bit a f = v := by
  cases v <;> simp [LinEqSat,bit]

def toggle (a b : V → Bool) : V→Bool := fun i => a i ^^ b i
theorem insert_bit {i : V} {s : Finset V} (hi : i ∉ s) (a : V→Bool) :
    bit a (insert i s) = (a i ^^ bit a s) := by
  unfold bit
  rw [Finset.filter_insert]
  cases h : a i with
  | false => simp [h]
  | true =>
    have hn : i ∉ s.filter (fun v => a v=true) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [if_pos rfl,Finset.card_insert_of_notMem hn]
    simp only [Nat.odd_add_one,decide_not,Bool.true_xor]
theorem toggle_bit (a b : V→Bool) (s : Finset V) :
    bit (toggle a b) s = (bit a s ^^ bit b s) := by
  induction s using Finset.induction_on with
  | empty => simp [bit]
  | @insert i s hi ih =>
    rw [insert_bit hi,insert_bit hi,insert_bit hi,ih]
    simp only [toggle]
    cases a i <;> cases b i <;> cases bit a s <;> cases bit b s <;> rfl
abbrev Cell := Fin 5 × Fin 2
abbrev Key := Fin 40
def leftTab : Array (Fin 5) := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]
def left (k:Key) : Fin 5 := leftTab[k.val]!
def rightTab : Array (Fin 5) := #[1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4]
def right (k:Key) : Fin 5 := rightTab[k.val]!
def holeTab : Array (Fin 4) := #[0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]
def hole (k:Key) : Fin 4 := holeTab[k.val]!
theorem sorted_keys : ∀ k:Key,left k < right k := by decide +kernel
def tag (k:Key) : BPHP.Collision := ⟨left k,right k,hole k,sorted_keys k⟩
theorem name_keys : ∀ i j:Fin 5,∀ h:Fin 4,i<j → ∃ k:Key,left k=i ∧ right k=j ∧ hole k=h := by decide +kernel
theorem tag_surj (c:BPHP.Collision) : ∃ k:Key, tag k=c := by
  obtain ⟨i,j,h,ord⟩ := c
  obtain ⟨k,hi,hj,hh⟩ := name_keys i j h ord
  subst i; subst j; subst h; exact ⟨k,rfl⟩

def fromWord (z : Nat) (v : BPHP.Variable) : Bool := z.testBit (2*v.1.val+v.2.val)
def assign (x : Board) : BPHP.Assignment := fromWord physical[x.val]!
def exterior (k : Label) : BPHP.Assignment := fromWord exteriorWords[k.val]!
def collisionBits (a : BPHP.Assignment) (k : Label) : Prop :=
  (∀ i : Fin 2, a (left k,i)=(hole k).val.testBit i.val) ∧
  (∀ i : Fin 2, a (right k,i)=(hole k).val.testBit i.val)
instance (a : BPHP.Assignment) (k : Label) : Decidable (collisionBits a k) := by
  unfold collisionBits; infer_instance
theorem internalRaw : ∀ x : Board, ∀ k : Label, collisionBits (assign x) k → allowed x k := by decide +kernel
theorem externalRaw : ∀ k j : Label, collisionBits (exterior k) j → j=k := by decide +kernel
theorem rawKey (d : ShortestDag BPHP.Formula) (i : Fin d.pi.length) (h : d.children i=[]) :
    ∃ k : Label, ∀ x, ¬LinClauseSat (assign x) (d.pi.get i) → allowed x k := by
  obtain ⟨c,hc⟩ := BPHP.clause_key (d.axiom_of_no_children i h)
  obtain ⟨k,rfl⟩ := tag_surj c
  refine ⟨k,?_⟩
  intro x bad
  rw [hc] at bad
  exact internalRaw x k ((BPHP.falsifies_pair_iff _ _ _ _).mp bad)
theorem outsideRaw (k : Label) (C : LinClause BPHP.Variable) (h : C∈BPHP.Formula)
    (bad : ¬LinClauseSat (exterior k) C) : C=(tag k).clause := by
  obtain ⟨c,rfl⟩ := BPHP.clause_key h
  obtain ⟨j,rfl⟩ := tag_surj c
  rw [externalRaw k j ((BPHP.falsifies_pair_iff _ _ _ _).mp bad)]
def scale (b : Bool) (a : V→Bool) : V→Bool := fun i => b && a i
theorem scale_bit (b : Bool) (a : V→Bool) (f : Finset V) :
    bit (scale b a) f = (b && bit a f) := by
  cases b <;> simp [scale,bit]
def splitBoard (x : Board) : BPHP.Assignment := (toggle (scale (x.val.testBit 0) (assign 1)) (toggle (scale (x.val.testBit 1) (assign 2)) (toggle (scale (x.val.testBit 2) (assign 4)) (toggle (scale (x.val.testBit 3) (assign 8)) (toggle (scale (x.val.testBit 4) (assign 16)) (toggle (scale (x.val.testBit 5) (assign 32)) (toggle (scale (x.val.testBit 6) (assign 64)) (scale (x.val.testBit 7) (assign 128)))))))))
theorem boardSum : ∀ (x : Board) (v : BPHP.Variable), assign x v=splitBoard x v := by decide +kernel
def mkBoard (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) : Board := ⟨(1*a0.toNat+2*a1.toNat+4*a2.toNat+8*a3.toNat+16*a4.toNat+32*a5.toNat+64*a6.toNat+128*a7.toNat)%256,Nat.mod_lt _ (by decide)⟩
theorem mkBits : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : Bool, (mkBoard a0 a1 a2 a3 a4 a5 a6 a7).val.testBit 0=a0 ∧ (mkBoard a0 a1 a2 a3 a4 a5 a6 a7).val.testBit 1=a1 ∧ (mkBoard a0 a1 a2 a3 a4 a5 a6 a7).val.testBit 2=a2 ∧ (mkBoard a0 a1 a2 a3 a4 a5 a6 a7).val.testBit 3=a3 ∧ (mkBoard a0 a1 a2 a3 a4 a5 a6 a7).val.testBit 4=a4 ∧ (mkBoard a0 a1 a2 a3 a4 a5 a6 a7).val.testBit 5=a5 ∧ (mkBoard a0 a1 a2 a3 a4 a5 a6 a7).val.testBit 6=a6 ∧ (mkBoard a0 a1 a2 a3 a4 a5 a6 a7).val.testBit 7=a7 := by decide +kernel
def dot (q x : Board) : Bool := ((x.val.testBit 0 && q.val.testBit 0) ^^ ((x.val.testBit 1 && q.val.testBit 1) ^^ ((x.val.testBit 2 && q.val.testBit 2) ^^ ((x.val.testBit 3 && q.val.testBit 3) ^^ ((x.val.testBit 4 && q.val.testBit 4) ^^ ((x.val.testBit 5 && q.val.testBit 5) ^^ ((x.val.testBit 6 && q.val.testBit 6) ^^ (x.val.testBit 7 && q.val.testBit 7))))))))
theorem dotCheck : ∀ q x : Board, ask q x = dot q x := by decide +kernel
theorem represent (f : Finset BPHP.Variable) : ∃ q : Board, ∀ x, testParity (assign x) f=ask q x := by
  let q := mkBoard (bit (assign 1) f) (bit (assign 2) f) (bit (assign 4) f) (bit (assign 8) f) (bit (assign 16) f) (bit (assign 32) f) (bit (assign 64) f) (bit (assign 128) f)
  refine ⟨q,?_⟩
  intro x
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := mkBits (bit (assign 1) f) (bit (assign 2) f) (bit (assign 4) f) (bit (assign 8) f) (bit (assign 16) f) (bit (assign 32) f) (bit (assign 64) f) (bit (assign 128) f)
  change bit (assign x) f=ask q x
  rw [show assign x=splitBoard x from funext (boardSum x),dotCheck]
  simp only [splitBoard,toggle_bit,scale_bit,dot,q,h0,h1,h2,h3,h4,h5,h6,h7]
end PEqualNP.Outside.L_pcx_134_aux.Rotated
namespace PEqualNP.Outside.L_pcx_134_aux.Cut
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_134.PrivateGeometryBase
open Dag PEqualNP.Outside.L_pcx_134_aux.Rotated
variable {V : Type} [DecidableEq V] {F : Set (LinClause V)} (d : ShortestDag F)

theorem extract (assign : Board → V → Bool)
    (represent : ∀ f : Finset V, ∃ q : Board, ∀ x, testParity (assign x) f = ask q x)
    (rawKey : ∀ i : Ix d, d.children i=[] → ∃ k : Label, ∀ x,
      ¬LinClauseSat (assign x) (d.pi.get i) → allowed x k) (i : Ix d) (H : First d i) :
    ∃ t : Tree, t.labels.length ≤ (producer d i).card+1 ∧ ∀ x,
      ¬LinClauseSat (assign x) (d.pi.get i) → allowed x (t.out x) := by
  classical
  generalize hn : d.pi.length-i.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have child (j : Ix d) (edge : j∈d.children i) := by
      have h := d.children_lt i j edge
      have less : d.pi.length-j.val < n := by
        change i.val < j.val at h
        have lt := j.isLt
        omega
      exact ih _ less j (belowFirst d H edge) rfl
    cases hr : d.rules i with
    | ax _ =>
      obtain ⟨k,h⟩ := rawKey i (by simp [ShortestDag.children,hr,Rule.parents])
      exact ⟨.leaf k,by simp [Tree.labels],h⟩
    | weak j _ hw =>
      have e : j∈d.children i := by simp [ShortestDag.children,hr,Rule.parents]
      obtain ⟨t,ht,bad⟩ := child j e
      have sub := Finset.card_le_card (producer_child d e)
      exact ⟨t,by omega,fun x h => bad x (fun v => h (hw _ v))⟩
    | res j k hj _ hv =>
      have ej : j∈d.children i := by simp [ShortestDag.children,hr,Rule.parents]
      have ek : k∈d.children i := by simp [ShortestDag.children,hr,Rule.parents]
      have len : (d.children i).length=2 := by simp [ShortestDag.children,hr,Rule.parents]
      obtain ⟨tj,cj,hj'⟩ := child j ej
      obtain ⟨tk,ck,hk'⟩ := child k ek
      obtain ⟨q,hq⟩ := represent (Classical.choose hv)
      refine ⟨.node q tk tj,?_,?_⟩
      · have bound := producer_branch d H len ej ek (d.res_children_ne hj hv)
        simp only [Tree.labels,List.length_append]
        omega
      · intro x bad
        have claim := d.res_false_label hv (assign x) bad
        rw [hq] at claim
        cases b : ask q x with
        | false => simpa [Tree.out,b] using hk' x (by simpa [b] using claim)
        | true => simpa [Tree.out,b] using hj' x (by simpa [b] using claim)
end PEqualNP.Outside.L_pcx_134_aux.Cut
namespace PEqualNP.Outside.L_pcx_134_aux.Rotated
open PEqualNP.ProofComplexity PEqualNP.Outside.L_pcx_134.PrivateGeometryBase
open Dag PEqualNP.Outside.L_pcx_134_aux.Cut

theorem rotated_lower (d : ShortestDag BPHP.Formula) (r : Ix d)
    (derived : d.children r ≠ []) (shared : 2 ≤ d.incoming r) (first : First d r)
    (inside : ∀ x : Board, ¬LinClauseSat (assign x) (d.pi.get r))
    (outside : ∀ k : Label, LinClauseSat (exterior k) (d.pi.get r)) :
    128 ≤ d.pi.length := by
  classical
  obtain ⟨t,number,good⟩ := extract d assign represent (rawKey d) r first
  have paid := price48 t (fun x => good x (inside x))
  have extw (c : BPHP.Collision) : ∃ a : BPHP.Assignment,
      LinClauseSat a (d.pi.get r) ∧ ∀ C ∈ BPHP.Formula, ¬LinClauseSat a C → C=c.clause := by
    obtain ⟨k,rfl⟩ := tag_surj c
    exact ⟨exterior k,outside k,outsideRaw k⟩
  have total := first_cut_price d r derived shared first Finset.univ (fun c _ => extw c)
  simp only [Finset.card_univ,BPHP.collision_count] at total
  omega

def plane (a : BPHP.Assignment) : Prop :=
  (a (0,0) ^^ a (0,1) ^^ a (1,1) ^^ a (2,0)) = false ∧
  (a (0,0) ^^ a (1,0) ^^ a (1,1) ^^ a (2,1)) = false
instance (a : BPHP.Assignment) : Decidable (plane a) := by unfold plane; infer_instance
theorem insidePlane : ∀ x : Board, plane (assign x) := by decide +kernel
theorem outsidePlane : ∀ k : Label, ¬plane (exterior k) := by decide +kernel
theorem rotated_exact (d : ShortestDag BPHP.Formula) (r : Ix d)
    (derived : d.children r ≠ []) (shared : 2 ≤ d.incoming r) (first : First d r)
    (character : ∀ a, ¬LinClauseSat a (d.pi.get r) ↔ plane a) : 128 ≤ d.pi.length := by
  classical
  apply rotated_lower d r derived shared first
  · exact fun x => (character _).mpr (insidePlane x)
  · intro k
    by_contra unsat
    exact outsidePlane k ((character _).mp unsat)
end PEqualNP.Outside.L_pcx_134_aux.Rotated
