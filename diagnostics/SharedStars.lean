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

private theorem res_false_label {i j k : Fin d.pi.length}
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
namespace PEqualNP.Outside.L_pcx_134.PrivateHull
open PEqualNP.ProofComplexity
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
def pts : Array (Array Nat) := #[#[432, 480, 624, 720, 864, 912],
#[181, 229, 565, 709, 805, 901],
#[122, 218, 314, 458, 794, 842],
#[111, 159, 303, 399, 543, 591],
#[396, 456, 588, 708, 840, 900],
#[157, 217, 541, 721, 793, 913],
#[110, 230, 302, 482, 806, 866],
#[123, 183, 315, 435, 567, 627],
#[300, 312, 540, 564, 792, 804],
#[109, 121, 589, 625, 841, 865],
#[158, 182, 398, 434, 902, 914],
#[219, 231, 459, 483, 711, 723],
#[108, 120, 156, 180, 216, 228],
#[301, 313, 397, 433, 457, 481],
#[542, 566, 590, 626, 710, 722],
#[795, 807, 843, 867, 903, 915],
#[387, 450, 579, 705, 834, 897],
#[151, 214, 535, 724, 790, 916],
#[107, 233, 299, 488, 809, 872],
#[126, 189, 318, 444, 573, 636],
#[291, 306, 531, 561, 786, 801],
#[103, 118, 583, 628, 838, 868],
#[155, 185, 395, 440, 905, 920],
#[222, 237, 462, 492, 717, 732],
#[99, 114, 147, 177, 210, 225],
#[295, 310, 391, 436, 454, 484],
#[539, 569, 587, 632, 713, 728],
#[798, 813, 846, 876, 909, 924],
#[267, 270, 519, 525, 774, 777],
#[91, 94, 595, 604, 850, 856],
#[167, 173, 419, 428, 929, 932],
#[246, 249, 498, 504, 753, 756],
#[75, 78, 135, 141, 198, 201],
#[283, 286, 403, 412, 466, 472],
#[551, 557, 611, 620, 737, 740],
#[822, 825, 882, 888, 945, 948],
#[27, 30, 39, 45, 54, 57],
#[331, 334, 355, 364, 370, 376],
#[647, 653, 659, 668, 689, 692],
#[966, 969, 978, 984, 993, 996]]

def board (m:Nat) (x:Cell) := m.testBit (2*x.1.val+x.2.val)
def sample (k:Key) (i:Fin 6) := board ((pts[k.val]!)[i.val]!)
def excludes (k:Key) (p:Fin 5) : Prop := p≠left k ∧ p≠right k
instance (k:Key) (p:Fin 5) : Decidable (excludes k p) := by unfold excludes; infer_instance
def unit (i:Cell) (x:Cell) := decide (x=i)
def colour (h:Fin 4) (x:Cell) := h.val.testBit x.2.val
def axis (b:Fin 2) (x:Cell) := decide (x.2=b)
theorem private_boards : ∀ k:Key,∀ s:Fin 6,∀ j:Key,
    ((∀ b:Fin 2,sample k s (left j,b)=(hole j).val.testBit b.val ∧
                   sample k s (right j,b)=(hole j).val.testBit b.val) ↔ j=k) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem swap_data : ∀ k:Key,∀ p r:Fin 5,∀ b:Fin 2, excludes k p → excludes k r → p≠r →
    ∃ i j:Fin 6,∀ x:Cell,toggle (sample k i) (sample k j) x=toggle (unit (p,b)) (unit (r,b)) x := by decide +kernel
theorem colour_data : ∀ k:Key,∃ i j l:Fin 6,∀ x:Cell,
    toggle (sample k i) (toggle (sample k j) (sample k l)) x=colour (hole k) x := by decide +kernel
theorem intersection : ∀ k j:Key, ∃ p:Fin 5,excludes k p ∧ excludes j p := by decide +kernel
theorem axis_data : ∀ a b c:Fin 4,a≠b→a≠c→b≠c→∀ s:Fin 2,
    ∃ h∈([a,b,c]:List (Fin 4)), ∃ h'∈([a,b,c]:List (Fin 4)),
      ∀x:Cell,toggle (colour h) (colour h') x=axis s x := by decide +kernel

theorem unit_bit (x:Cell) (f:Form Cell) : bit (unit x) f=decide (x∈f) := by
  by_cases hx:x∈f
  · have eq : f.filter (fun t=>unit x t=true)={x} := by ext t; by_cases h:t=x <;> simp_all [unit]
    simp [bit,eq,hx]
  · have eq : f.filter (fun t=>unit x t=true)=∅ := by ext t; by_cases h:t=x <;> simp_all [unit]
    simp [bit,eq,hx]

def uniform (k:Key) (f:Form Cell) (v:Bool) := ∀ j:Fin 6,bit (sample k j) f=v
theorem free_pigeons {k:Key} {f:Form Cell} {v:Bool} (same:uniform k f v)
    {p r:Fin 5} (hp:excludes k p) (hr:excludes k r) (b:Fin 2) : ((p,b)∈f ↔ (r,b)∈f) := by
  by_cases ne:p=r
  · rw [ne]
  · obtain ⟨i,j,h⟩ := swap_data k p r b hp hr ne
    have eq := congrArg (fun a:Cell→Bool => bit a f) (funext h)
    change bit (toggle (sample k i) (sample k j)) f=bit (toggle (unit (p,b)) (unit (r,b))) f at eq
    rw [toggle_bit,toggle_bit,same,same,unit_bit,unit_bit] at eq
    by_cases h1:(p,b)∈f <;> by_cases h2:(r,b)∈f <;> simp_all

theorem all_colour {k:Key} {f:Form Cell} {v:Bool} (same:uniform k f v) : bit (colour (hole k)) f=v := by
  obtain ⟨i,j,l,eq⟩ := colour_data k
  rw [←funext eq,toggle_bit,toggle_bit,same,same,same]
  cases v <;> rfl
def outside (marks:Finset Key) (p:Fin 5) := ∃ k∈marks,excludes k p
theorem shared_coeff {marks:Finset Key} {f:Form Cell} {v:Bool} (all:∀ k∈marks,uniform k f v)
    {p r:Fin 5} (hp:outside marks p) (hr:outside marks r) (b:Fin 2) : ((p,b)∈f ↔ (r,b)∈f) := by
  obtain ⟨i,hi,pi⟩ := hp
  obtain ⟨j,hj,rj⟩ := hr
  obtain ⟨z,zi,zj⟩ := intersection i j
  exact (free_pigeons (all i hi) pi zi b).trans (free_pigeons (all j hj) zj rj b)
theorem even_axes {marks:Finset Key} {f:Form Cell} {v:Bool} (all:∀ k∈marks,uniform k f v)
    {i j k:Key} (hi:i∈marks) (hj:j∈marks) (hk:k∈marks)
    (n1:hole i≠hole j) (n2:hole i≠hole k) (n3:hole j≠hole k) (b:Fin 2) : bit (axis b) f=false := by
  obtain ⟨u,hu,vv,hv,eq⟩ := axis_data _ _ _ n1 n2 n3 b
  have av (t:Fin 4) (h:t∈[hole i,hole j,hole k]) : bit (colour t) f=v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact all_colour (all i hi)
    · exact all_colour (all j hj)
    · exact all_colour (all k hk)
  rw [←funext eq,toggle_bit,av _ hu,av _ hv]; simp

set_option maxHeartbeats 0 in
theorem zero_normal : ∀ f:Form Cell,
    (∀ p r:Fin 5,∀ b:Fin 2,((p,b)∈f ↔ (r,b)∈f)) → (∀ b:Fin 2,bit (axis b) f=false) → f=∅ := by decide +kernel
set_option maxHeartbeats 0 in
theorem star_normal : ∀ f:Form Cell,∀ p:Fin 5,
    (∀ i j:Fin 5,i≠p→j≠p→∀ b:Fin 2,((i,b)∈f ↔ (j,b)∈f)) →
    (∀ b:Fin 2,bit (axis b) f=false) → (∀ b:Fin 2,(p,b)∉f) := by decide +kernel

theorem literal_uniform {marks:Finset Key} {C:LinClause Cell}
    (bad:∀ k∈marks,∀ j:Fin 6,¬LinClauseSat (sample k j) C) {f:Form Cell} {v:Bool} (mem:(f,v)∈C) :
    ∀ k∈marks,uniform k f (!v) := by
  intro k hk j
  have ne : bit (sample k j) f≠v := fun eq => bad k hk j ⟨_,mem,(equation _ _ _).mpr eq⟩
  cases v <;> cases hv:bit (sample k j) f <;> simp_all

theorem no_common_pigeon {marks:Finset Key} {C:LinClause Cell}
    (bad:∀ k∈marks,∀ j:Fin 6,¬LinClauseSat (sample k j) C)
    (none:∀ p:Fin 5,outside marks p)
    {i j k:Key} (hi:i∈marks) (hj:j∈marks) (hk:k∈marks)
    (n1:hole i≠hole j) (n2:hole i≠hole k) (n3:hole j≠hole k) :
    ∀ a:Cell→Bool,¬LinClauseSat a C := by
  intro a sat
  obtain ⟨⟨f,v⟩,mem,hit⟩ := sat
  have all := literal_uniform bad mem
  have zero := zero_normal f (fun p r b => shared_coeff all (none p) (none r) b) (even_axes all hi hj hk n1 n2 n3)
  subst f
  have sampled := all i hi 0
  have got := (equation a ∅ v).mp hit
  simp [bit] at sampled got
  cases v <;> simp_all

theorem single_common_pigeon {marks:Finset Key} {C:LinClause Cell}
    (bad:∀ k∈marks,∀ j:Fin 6,¬LinClauseSat (sample k j) C)
    (p:Fin 5) (outside_p:∀ r:Fin 5,r≠p → outside marks r)
    {i j k:Key} (hi:i∈marks) (hj:j∈marks) (hk:k∈marks)
    (n1:hole i≠hole j) (n2:hole i≠hole k) (n3:hole j≠hole k)
    {f:Form Cell} {v:Bool} (mem:(f,v)∈C) :
    (∀ b:Fin 2,(p,b)∉f) ∧ (∀ r s:Fin 5,r≠p→s≠p→∀ b:Fin 2,((r,b)∈f ↔ (s,b)∈f)) := by
  have all := literal_uniform bad mem
  have other := fun r s hr hs b => shared_coeff all (outside_p r hr) (outside_p s hs) b
  exact ⟨star_normal f p other (even_axes all hi hj hk n1 n2 n3),other⟩
end PEqualNP.Outside.L_pcx_134.PrivateHull

namespace PEqualNP.Outside.L_pcx_134.PrivateHull
open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_134.PrivateGeometryBase
open Dag DComponents Potential
theorem sorted_keys : ∀ k:Key,left k < right k := by decide +kernel
def tag (k:Key) : BPHP.Collision := ⟨left k,right k,hole k,sorted_keys k⟩
theorem name_keys : ∀ i j:Fin 5,∀ h:Fin 4,i<j → ∃ k:Key,left k=i ∧ right k=j ∧ hole k=h := by decide +kernel
theorem tag_surj (c:BPHP.Collision) : ∃ k:Key, tag k=c := by
  obtain ⟨i,j,h,ord⟩ := c
  obtain ⟨k,hi,hj,hh⟩ := name_keys i j h ord
  subst i; subst j; subst h; exact ⟨k,rfl⟩
theorem sample_fault : ∀ k:Key,∀ phase:Fin 6,∀ j:Key,
    (∀ b:Fin 2,sample k phase (left j,b)=(hole j).val.testBit b.val) →
    (∀ b:Fin 2,sample k phase (right j,b)=(hole j).val.testBit b.val) → j=k := by decide +kernel
theorem only_source (k:Key) (phase:Fin 6) {C:LinClause Cell} (mem:C∈BPHP.Formula)
    (bad:¬LinClauseSat (sample k phase) C) : C=(tag k).clause := by
  obtain ⟨c,rfl⟩ := BPHP.clause_key mem
  obtain ⟨j,rfl⟩ := tag_surj c
  obtain ⟨l,r⟩ := (BPHP.falsifies_pair_iff _ _ _ _).mp bad
  rw [sample_fault k phase j l r]
noncomputable def marksAt (d:ShortestDag BPHP.Formula) (i:Fin d.pi.length) : Finset Key := by
  classical
  exact Finset.univ.filter (fun k => tag k ∈ dMarks (keyAt d) (d.dUnroll i))
theorem six_samples_at (d:ShortestDag BPHP.Formula) (i:Fin d.pi.length) :
    ∀ k∈marksAt d i,∀ phase:Fin 6,¬LinClauseSat (sample k phase) (d.pi.get i) := by
  classical
  intro k hk phase
  obtain ⟨j,qs,path,eq⟩ := dMark_route d ((Finset.mem_filter.mp hk).2)
  have leaf := (d.route_of_dUnroll path).2.1
  apply (d.dUnroll_route_active (sample k phase) path ?_).1
  intro C hC fail
  exact (only_source k phase hC fail).trans ((congrArg BPHP.Collision.clause eq).trans (keyAt_clause d leaf))
theorem physical_component_constant (d:ShortestDag BPHP.Formula) (r:Fin d.pi.length)
    (absent:∀ p:Fin 5,outside (marksAt d r) p) {i j k:Key}
    (hi:i∈marksAt d r) (hj:j∈marksAt d r) (hk:k∈marksAt d r)
    (a:hole i≠hole j) (b:hole i≠hole k) (c:hole j≠hole k) :
    ∀ x:Cell→Bool,¬LinClauseSat x (d.pi.get r) :=
  no_common_pigeon (six_samples_at d r) absent hi hj hk a b c
theorem physical_star_normals (d:ShortestDag BPHP.Formula) (r:Fin d.pi.length) (p:Fin 5)
    (ab:∀ t:Fin 5,t≠p → outside (marksAt d r) t) {i j k:Key}
    (hi:i∈marksAt d r) (hj:j∈marksAt d r) (hk:k∈marksAt d r)
    (a:hole i≠hole j) (b:hole i≠hole k) (c:hole j≠hole k)
    {f:Form Cell} {v:Bool} (hm:(f,v)∈d.pi.get r) :
    (∀ s:Fin 2,(p,s)∉f) ∧ (∀ t u:Fin 5,t≠p→u≠p→∀ s:Fin 2,((t,s)∈f ↔ (u,s)∈f)) :=
  single_common_pigeon (six_samples_at d r) p ab hi hj hk a b c hm
end PEqualNP.Outside.L_pcx_134.PrivateHull

namespace PEqualNP.Outside.L_pcx_134.PrivateHull
open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_134.PrivateGeometryBase
open Dag
open scoped BigOperators Classical

section
variable {V : Type} [DecidableEq V] {F : Set (LinClause V)} (d : ShortestDag F)

/-- An unsatisfiable intermediate line immediately supplies the empty clause by weakening. -/
theorem false_index (r : Fin d.pi.length) (bad : ∀ a, ¬LinClauseSat a (d.pi.get r)) :
    r.val ≤ 1 := by
  classical
  by_contra! hlarge
  have before : d.root < r := by change d.root.val < r.val; rw [d.root_val_zero]; omega
  let rules : ∀ i, Rule F d.pi i := fun i =>
    if h : i=d.root then .weak r (h.symm ▸ before) (fun a hsat => (bad a hsat).elim)
    else d.rules i
  have path_order {v : Fin d.pi.length} (path : Reaches rules d.root v) :
      v = d.root ∨ r ≤ v := by
    induction path with
    | refl => exact Or.inl rfl
    | @tail x y _ step ih =>
      apply Or.inr
      rcases ih with eq | le
      · subst x
        have h : y=r := by simpa [Parent,rules,Rule.parents] using step
        exact h.ge
      · exact le.trans ((rules _).lt_of_mem_parents step).le
  let one : Fin d.pi.length := ⟨1,by have := r.isLt; omega⟩
  have route := reachable_of_shortest rules d.root d.rootEmpty d.shortest one
  rcases path_order route with eq | le
  · have hh := congrArg Fin.val eq
    change 1=d.root.val at hh
    rw [d.root_val_zero] at hh
    omega
  · change r.val ≤ 1 at le
    omega

/-- A shared line in a shortest proof is satisfiable on some assignment. -/
theorem shared_line_satisfiable (r : Fin d.pi.length) (shared : 2 ≤ d.incoming r) :
    ∃ a, LinClauseSat a (d.pi.get r) := by
  classical
  by_contra! bad
  have small := false_index d r bad
  have uniq {i : Fin d.pi.length} (h : r∈d.children i) : i=d.root := by
    have lt : i.val < r.val := d.children_lt i r h
    apply Fin.ext
    rw [d.root_val_zero]
    omega
  have hin : d.incoming r = (d.children d.root).count r := by
    unfold ShortestDag.incoming
    apply Finset.sum_eq_single
    · intro i _ ne
      exact List.count_eq_zero_of_not_mem (fun h => ne (uniq h))
    · simp
  rw [hin] at shared
  cases rr : d.rules d.root with
  | ax _ => simp [ShortestDag.children,rr,Rule.parents] at shared
  | weak j hj h =>
    by_cases e : j=r <;> simp [ShortestDag.children,rr,Rule.parents,e] at shared
  | res j k hj hk h =>
    obtain ⟨f,h0,_,_⟩ := h
    have ne : j≠r := by
      rintro rfl
      exact bad (fun _ => false) ⟨_,h0,by simp [LinEqSat]⟩
    by_cases e : k=r <;> simp [ShortestDag.children,rr,Rule.parents,ne,e,List.count_cons] at shared
end

/-- Three distinct owned holes at any shared derived vertex force a common pigeon. -/
theorem physical_shared_three (d:ShortestDag BPHP.Formula) (r:Fin d.pi.length)
    (shared:2≤d.incoming r) {i j k:Key}
    (hi:i∈marksAt d r) (hj:j∈marksAt d r) (hk:k∈marksAt d r)
    (a:hole i≠hole j) (b:hole i≠hole k) (c:hole j≠hole k) :
    ∃ p:Fin 5, ¬outside (marksAt d r) p := by
  classical
  by_contra! absent
  obtain ⟨x,hx⟩ := shared_line_satisfiable d r shared
  exact physical_component_constant d r absent hi hj hk a b c x hx
end PEqualNP.Outside.L_pcx_134.PrivateHull
