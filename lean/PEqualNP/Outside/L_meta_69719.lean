import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69719


namespace Pnp61559.ClosedSets

variable {m : Type} [Fintype m] [DecidableEq m]

abbrev FunctionOnSets (m : Type) := Finset (m) → Bool

def equivalent (f : FunctionOnSets m) (i j : m) : Prop :=
  ∀ A : Finset (m), f (insert i A) = f (insert j A)

private theorem refl (f : FunctionOnSets m) (i : m) : equivalent f i i :=
  fun _ => rfl

private theorem symm {f : FunctionOnSets m} {i j : m} (h : equivalent f i j) :
    equivalent f j i :=
  fun A => (h A).symm

private theorem trans {f : FunctionOnSets m} {i j k : m}
    (ij : equivalent f i j) (jk : equivalent f j k) : equivalent f i k :=
  fun A => (ij A).trans (jk A)

def closed (f : FunctionOnSets m) (A : Finset (m)) : Prop :=
  ∀ i ∈ A, ∀ j, equivalent f i j → j ∈ A

noncomputable def closure (f : FunctionOnSets m) (A : Finset (m)) : Finset (m) :=
  letI : ∀ j : m, Decidable (∃ i ∈ A, equivalent f i j) := fun _ => Classical.propDecidable _
  Finset.univ.filter fun j => ∃ i ∈ A, equivalent f i j

theorem mem_closure {f : FunctionOnSets m} {A : Finset (m)} {j : m} :
    j ∈ closure f A ↔ ∃ i ∈ A, equivalent f i j := by
  simp [closure] <;> rfl

theorem subset_closure (f : FunctionOnSets m) (A : Finset (m)) : A ⊆ closure f A := by
  intro i hi
  exact mem_closure.mpr ⟨i, hi, refl f i⟩

theorem closure_closed (f : FunctionOnSets m) (A : Finset (m)) : closed f (closure f A) := by
  intro i hi j hij
  obtain ⟨a, ha, hai⟩ := mem_closure.mp hi
  exact mem_closure.mpr ⟨a, ha, trans hai hij⟩

private theorem add_equivalent (f : FunctionOnSets m) (A T : Finset (m))
    (related : ∀ j ∈ T, ∃ i ∈ A, equivalent f i j) : f (A ∪ T) = f A := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j rest fresh ih =>
    obtain ⟨i, hi, hij⟩ := related j (Finset.mem_insert_self j rest)
    have ir : i ∈ A ∪ rest := Finset.mem_union_left _ hi
    rw [Finset.union_insert, symm hij (A ∪ rest), Finset.insert_eq_of_mem ir]
    exact ih (fun v hv => related v (Finset.mem_insert_of_mem hv))

theorem closure_value (f : FunctionOnSets m) (A : Finset (m)) :
    f (closure f A) = f A := by
  classical
  have yes := add_equivalent f A (closure f A) (fun _ hj => mem_closure.mp hj)
  rwa [Finset.union_eq_right.mpr (subset_closure f A)] at yes

noncomputable def minimal (f : FunctionOnSets m) : Finset (Finset (m)) :=
  letI : ∀ A : Finset m, Decidable (closed f A ∧ f A = true ∧ ∀ B, closed f B → f B = true → B ⊆ A → B = A) := fun _ => Classical.propDecidable _
  (Finset.univ : Finset (Finset (m))).filter (fun A =>
    closed f A ∧ f A = true ∧ ∀ B, closed f B → f B = true → B ⊆ A → B = A)

theorem mem_minimal {f : FunctionOnSets m} {A : Finset (m)} :
    A ∈ minimal f ↔ closed f A ∧ f A = true ∧ ∀ B, closed f B → f B = true → B ⊆ A → B = A := by
  simp [minimal] <;> rfl

theorem exists_minimal (f : FunctionOnSets m) (A : Finset (m))
    (closedA : closed f A) (trueA : f A = true) : ∃ B ∈ minimal f, B ⊆ A := by
  classical
  let property (n : ℕ) : Prop := ∃ B, closed f B ∧ f B = true ∧ B ⊆ A ∧ B.card = n
  have enough : ∃ n, property n := ⟨A.card, A, closedA, trueA, Finset.Subset.refl A, rfl⟩
  obtain ⟨B, closedB, trueB, subB, cardB⟩ := Nat.find_spec enough
  refine ⟨B, mem_minimal.mpr ⟨closedB, trueB, ?_⟩, subB⟩
  intro C closedC trueC subC
  have minCard := Nat.find_min' enough (show property C.card from
    ⟨C, closedC, trueC, subC.trans subB, rfl⟩)
  exact Finset.eq_of_subset_of_card_le subC (by simpa only [← cardB] using minCard)

theorem accepted_iff (f : FunctionOnSets m)
    (monotone : ∀ A B, A ⊆ B → f A = true → f B = true)
    (D : Finset (m)) :
    f D = true ↔ ∃ B ∈ minimal f, ∀ j ∈ B, ∃ i ∈ D, equivalent f i j := by
  constructor
  · intro h
    obtain ⟨B, hB, sub⟩ := exists_minimal f (closure f D) (closure_closed f D)
      (by simpa only [closure_value f D] using h)
    exact ⟨B, hB, fun _ hj => mem_closure.mp (sub hj)⟩
  · rintro ⟨B, hB, hits⟩
    have sub : B ⊆ closure f D := fun j hj => mem_closure.mpr (hits j hj)
    have yes := monotone B (closure f D) sub (mem_minimal.mp hB).2.1
    simpa only [closure_value f D] using yes

end Pnp61559.ClosedSets


namespace Pnp61559.Orbits

private abbrev Color := Fin 3

private def colors : List Color := [0, 1, 2]

private def permutations : List (Color → Color) :=
  [![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

private def bijectiveWhereDefined (r : Color → Color → Bool) : Bool :=
  colors.all fun x => colors.all fun y => colors.all fun z =>
    (!(r x y && r x z) || (y == z)) && (!(r x z && r y z) || (x == y))

private def fits (r : Color → Color → Bool) (p : Color → Color) : Bool :=
  colors.all fun a => colors.all fun b => !r a b || p a == b

private theorem finiteCheck : ∀ r : Color → Color → Bool,
    bijectiveWhereDefined r = true → permutations.any (fits r) = true := by
  decide +kernel

private theorem permutationInj {p : Color → Color} (hp : p ∈ permutations) : Function.Injective p := by
  simp only [permutations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h <;> subst p <;>
    intro a b eq <;> fin_cases a <;> fin_cases b <;> simp_all

private theorem extendPartial (data : Finset (Color × Color))
    (functional : ∀ a b c, (a, b) ∈ data → (a, c) ∈ data → b = c)
    (injective : ∀ a b c, (a, c) ∈ data → (b, c) ∈ data → a = b) :
    ∃ permutation : Color → Color, Function.Injective permutation ∧
      ∀ x ∈ data, permutation x.1 = x.2 := by
  let r (a b : Color) := decide ((a, b) ∈ data)
  have valid : bijectiveWhereDefined r = true := by
    unfold bijectiveWhereDefined
    apply List.all_eq_true.mpr
    intro a _
    apply List.all_eq_true.mpr
    intro b _
    apply List.all_eq_true.mpr
    intro c _
    by_cases hab : (a, b) ∈ data <;> by_cases hac : (a, c) ∈ data <;>
      by_cases hbc : (b, c) ∈ data <;> simp [r, *]
    · exact ⟨functional a b c hab hac, injective a b c hac hbc⟩
    · exact functional a b c hab hac
    · exact injective a b c hac hbc
  obtain ⟨p, inList, good⟩ := List.any_eq_true.mp (finiteCheck r valid)
  refine ⟨p, permutationInj inList, ?_⟩
  rintro ⟨a, b⟩ h
  have colorsFull (v : Color) : v ∈ colors := by fin_cases v <;> decide
  have pa := (List.all_eq_true.mp good) a (colorsFull a)
  have pb := (List.all_eq_true.mp pa) b (colorsFull b)
  simpa [r, h] using pb

theorem align {n : ℕ} (left right : Fin n → Fin 3)
    (same : ∀ i j, left i = left j ↔ right i = right j) :
    ∃ relabel : Fin 3 → Fin 3, Function.Injective relabel ∧ ∀ i, relabel (left i) = right i := by
  let data : Finset (Color × Color) := Finset.univ.image fun i => (left i, right i)
  have functional : ∀ a b c, (a, b) ∈ data → (a, c) ∈ data → b = c := by
    intro a b c leftMem rightMem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp leftMem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp rightMem
    have hl : left i = left j := (congrArg Prod.fst hi).trans (congrArg Prod.fst hj).symm
    exact (congrArg Prod.snd hi).symm.trans ((same i j).mp hl |>.trans (congrArg Prod.snd hj))
  have injective : ∀ a b c, (a, c) ∈ data → (b, c) ∈ data → a = b := by
    intro a b c leftMem rightMem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp leftMem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp rightMem
    have hr : right i = right j := (congrArg Prod.snd hi).trans (congrArg Prod.snd hj).symm
    exact (congrArg Prod.fst hi).symm.trans ((same i j).mpr hr |>.trans (congrArg Prod.fst hj))
  obtain ⟨perm, inj, used⟩ := extendPartial data functional injective
  exact ⟨perm, inj, fun i => used (left i, right i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩

end Pnp61559.Orbits


namespace Pnp61559.Greedy

variable {V : Type} [Fintype V] [DecidableEq V]

def properOutside (G : SimpleGraph V) (U : Finset V) (color : V → Fin 3) : Prop :=
  ∀ a b, a ∉ U → b ∉ U → G.Adj a b → color a ≠ color b

theorem extend (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (U : Finset V) (old : V → Fin 3) (oldProper : properOutside G U old)
    (bounded : ∀ v ∈ U, G.degree v ≤ 3)
    (slack : ∀ v ∈ U, G.degree v ≤ 2 ∨ ∃ w ∈ U, G.Adj v w ∧ rank w < rank v) :
    ∃ color : V → Fin 3, (∀ a b, G.Adj a b → color a ≠ color b) ∧
      ∀ v, v ∉ U → color v = old v := by
  classical
  induction U using Finset.strongInduction generalizing old with
  | H U ih =>
    by_cases empty : U = ∅
    · subst U
      exact ⟨old, fun a b edge => oldProper a b (by simp) (by simp) edge, fun _ _ => rfl⟩
    have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨v, vU, vmax⟩ := Finset.exists_max_image U rank nonempty
    let next := U.erase v
    let visible := G.neighborFinset v \ U
    have visSub : visible ⊆ G.neighborFinset v := Finset.sdiff_subset
    have visSize : visible.card ≤ 2 := by
      rcases slack v vU with degree | ⟨w, wU, vw, _⟩
      · exact (Finset.card_le_card visSub).trans degree
      · have wDiff : w ∉ visible := by simp [visible, wU]
        have wNeighbor : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr vw
        have strict : visible ⊂ G.neighborFinset v := by
          exact Finset.ssubset_iff_subset_ne.mpr
            ⟨visSub, fun eq => wDiff (eq.symm ▸ wNeighbor)⟩
        have count := Finset.card_lt_card strict
        change visible.card < G.degree v at count
        have bound := bounded v vU
        omega
    let avoid := visible.image old
    have avoidSize : avoid.card ≤ 2 := Finset.card_image_le.trans visSize
    have spare : ∃ c : Fin 3, c ∉ avoid := by
      by_contra! no
      have all : avoid = Finset.univ := Finset.eq_univ_iff_forall.mpr no
      have n : avoid.card = 3 := by simp [all]
      omega
    obtain ⟨paint, paintFree⟩ := spare
    let step := Function.update old v paint
    have avoids (w : V) (wU : w ∉ U) (edge : G.Adj v w) : paint ≠ old w := by
      intro eq
      apply paintFree
      refine Finset.mem_image.mpr ⟨w, ?_, eq.symm⟩
      exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr edge, wU⟩
    have nextProper : properOutside G next step := by
      intro a b aNext bNext edge
      by_cases av : a = v
      · subst a
        have bv : b ≠ v := edge.ne'
        have bU : b ∉ U := fun mem => bNext (Finset.mem_erase.mpr ⟨bv, mem⟩)
        simpa [step, Function.update_of_ne bv] using avoids b bU edge
      by_cases bv : b = v
      · subst b
        have aU : a ∉ U := fun mem => aNext (Finset.mem_erase.mpr ⟨av, mem⟩)
        simpa [step, Function.update_of_ne av] using (avoids a aU edge.symm).symm
      have aU : a ∉ U := fun mem => aNext (Finset.mem_erase.mpr ⟨av, mem⟩)
      have bU : b ∉ U := fun mem => bNext (Finset.mem_erase.mpr ⟨bv, mem⟩)
      simpa [step, Function.update_of_ne av, Function.update_of_ne bv] using oldProper a b aU bU edge
    have nextBounded : ∀ a ∈ next, G.degree a ≤ 3 := by
      intro a ha
      exact bounded a (Finset.mem_erase.mp ha).2
    have nextSlack :
        ∀ a ∈ next, G.degree a ≤ 2 ∨ ∃ b ∈ next, G.Adj a b ∧ rank b < rank a := by
      intro a aNext
      have aU := (Finset.mem_erase.mp aNext).2
      rcases slack a aU with d | ⟨b, bU, ab, ba⟩
      · exact Or.inl d
      · have bv : b ≠ v := by
          intro eq
          exact (Nat.not_lt_of_ge (vmax a aU)) (eq ▸ ba)
        exact Or.inr ⟨b, Finset.mem_erase.mpr ⟨bv, bU⟩, ab, ba⟩
    have properSubset : next ⊂ U := Finset.erase_ssubset vU
    obtain ⟨color, colorProper, keeps⟩ := ih next properSubset step nextProper nextBounded nextSlack
    refine ⟨color, colorProper, fun a aU => ?_⟩
    have aNext : a ∉ next := fun h => aU (Finset.mem_erase.mp h).2
    have av : a ≠ v := fun eq => aU (eq.symm ▸ vU)
    rw [keeps a aNext]
    simp [step, Function.update_of_ne av]

end Pnp61559.Greedy


namespace Pnp61559.ReleasedComponents

inductive Walk {V : Type} (G : SimpleGraph V) : V → V → Type
  | nil (a : V) : Walk G a a
  | cons {a b c : V} : G.Adj a b → Walk G b c → Walk G a c

private def append {V : Type} {G : SimpleGraph V} {a b c : V} :
    Walk G a b → Walk G b c → Walk G a c
  | .nil _, rest => rest
  | .cons edge tail, rest => .cons edge (append tail rest)

private def length {V : Type} {G : SimpleGraph V} {a b : V} : Walk G a b → ℕ
  | .nil _ => 0
  | .cons _ tail => length tail + 1

def reachable {V : Type} (G : SimpleGraph V) (a b : V) : Prop := Nonempty (Walk G a b)

theorem reachableTrans {V : Type} {G : SimpleGraph V} {a b c : V}
    (first : reachable G a b) (second : reachable G b c) : reachable G a c := by
  obtain ⟨p⟩ := first
  obtain ⟨q⟩ := second
  exact ⟨append p q⟩

theorem reachableSymm {V : Type} {G : SimpleGraph V} {a b : V}
    (first : reachable G a b) : reachable G b a := by
  obtain ⟨p⟩ := first
  induction p with
  | nil a => exact ⟨.nil a⟩
  | @cons a b c edge _ ih =>
    obtain ⟨q⟩ := ih
    exact ⟨append q (.cons edge.symm (.nil a))⟩

theorem adjacentReachable {V : Type} {G : SimpleGraph V} {a b : V} (edge : G.Adj a b) :
    reachable G a b := ⟨.cons edge (.nil b)⟩

private theorem reachableStep {V : Type} {G : SimpleGraph V} {a b c : V}
    (first : reachable G a b) (second : G.Adj b c) : reachable G a c := by
  obtain ⟨p⟩ := first
  exact ⟨append p (.cons second (.nil c))⟩

private theorem deletedNeighborsSubset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (removed : Set (Sym2 V))
    [DecidablePred (· ∈ removed)] (v : V) :
    (G.deleteEdges removed).neighborFinset v ⊆ G.neighborFinset v := by
  intro w hw
  exact (G.mem_neighborFinset v w).mpr ((G.deleteEdges_le removed)
    ((G.deleteEdges removed).mem_neighborFinset v w |>.mp hw))

theorem deletedDegreeLess {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (removed : Set (Sym2 V))
    [DecidablePred (· ∈ removed)] {v w : V} (old : G.Adj v w)
    (deleted : s(v, w) ∈ removed) : (G.deleteEdges removed).degree v < G.degree v := by
  have missing : w ∉ (G.deleteEdges removed).neighborFinset v := by
    intro h
    have curr := ((G.deleteEdges removed).mem_neighborFinset v w).mp h
    exact (SimpleGraph.deleteEdges_adj.mp curr).2 deleted
  have before : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr old
  have strict : (G.deleteEdges removed).neighborFinset v ⊂ G.neighborFinset v :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨deletedNeighborsSubset G removed v, fun eq => missing (eq.symm ▸ before)⟩
  exact Finset.card_lt_card strict

theorem slackExists {k h : ℕ} (G : SimpleGraph (Fin k ⊕ Fin h))
    [DecidableRel G.Adj] (removed : Set (Sym2 (Fin k ⊕ Fin h))) [DecidablePred (· ∈ removed)]
    (bounded : ∀ a : Fin h, G.degree (Sum.inr a) ≤ 3) {v u : Fin h} {w : Fin k ⊕ Fin h}
    (together : reachable (G.comap (Sum.inr : Fin h → Fin k ⊕ Fin h)) v u)
    (old : G.Adj (Sum.inr u) w) (gone : s(Sum.inr u, w) ∈ removed) :
    ∃ z : Fin h, reachable ((G.deleteEdges removed).comap (Sum.inr : Fin h → Fin k ⊕ Fin h)) v z ∧
      (G.deleteEdges removed).degree (Sum.inr z) ≤ 2 := by
  classical
  let H := G.deleteEdges removed
  let GA : SimpleGraph (Fin h) := G.comap Sum.inr
  let HA : SimpleGraph (Fin h) := H.comap Sum.inr
  by_contra! no
  have preserved {a b : Fin h} (here : reachable HA v a) (edge : GA.Adj a b) : HA.Adj a b := by
    have bound : G.degree (Sum.inr a) ≤ H.degree (Sum.inr a) := by
      have g := bounded a
      have l := no a here
      change 2 < H.degree (Sum.inr a) at l
      omega
    have same : H.neighborFinset (Sum.inr a) = G.neighborFinset (Sum.inr a) :=
      Finset.eq_of_subset_of_card_le (deletedNeighborsSubset G removed (Sum.inr a)) bound
    have nei : Sum.inr b ∈ G.neighborFinset (Sum.inr a) :=
      (G.mem_neighborFinset (Sum.inr a) (Sum.inr b)).mpr edge
    exact (H.mem_neighborFinset (Sum.inr a) (Sum.inr b)).mp (same.symm ▸ nei)
  have along {a b : Fin h} (walk : Walk GA a b) (here : reachable HA v a) :
      reachable HA v b := by
    induction walk with
    | nil => exact here
    | cons edge _ ih => exact ih (reachableStep here (preserved here edge))
  obtain ⟨walk⟩ := together
  have hu : reachable HA v u := along walk ⟨.nil v⟩
  have hdrop := deletedDegreeLess G removed old gone
  have huBound := bounded u
  have conflict := no u hu
  omega

theorem distanceToRoot {V : Type} (G : SimpleGraph V) (root : V → Prop) :
    ∃ rank : V → ℕ, ∀ a, (∃ r, reachable G a r ∧ root r) →
      root a ∨ ∃ b, G.Adj a b ∧ rank b < rank a := by
  classical
  let proof (a : V) (n : ℕ) : Prop := ∃ r, ∃ p : Walk G a r, root r ∧ length p = n
  let distance (a : V) := if h : ∃ n, proof a n then Nat.find h else 0
  refine ⟨distance, ?_⟩
  intro a touches
  obtain ⟨r, ⟨walk⟩, hr⟩ := touches
  have existsPath : ∃ n, proof a n := ⟨length walk, r, walk, hr, rfl⟩
  obtain ⟨q, p, rootQ, len⟩ := Nat.find_spec existsPath
  cases p with
  | nil => exact Or.inl rootQ
  | @cons first second last edge rest =>
    have nearby : ∃ n, proof second n := ⟨length rest, q, rest, rootQ, rfl⟩
    have bound := Nat.find_min' nearby (show proof second (length rest) from
      ⟨q, rest, rootQ, rfl⟩)
    simp only [length] at len
    refine Or.inr ⟨second, edge, ?_⟩
    simp only [distance, dite_eq_left existsPath, dite_eq_left nearby]
    omega

end Pnp61559.ReleasedComponents

namespace Pnp61559.ReleasedComponents

private abbrev Vertex (k h : ℕ) := Fin k ⊕ Fin h

structure Releases (m : Type) {k h : ℕ} (G : SimpleGraph (Vertex k h)) where
  ends : m → Vertex k h × Vertex k h
  location : m → Fin h
  endpoint (i) : (ends i).1 = Sum.inr (location i) ∨ (ends i).2 = Sum.inr (location i)
  edge (i) : G.Adj (ends i).1 (ends i).2
  bounded : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ a : Fin h, G.degree (Sum.inr a) ≤ 3

variable {m : Type} [Fintype m] [DecidableEq m] {k h : ℕ} {G : SimpleGraph (Vertex k h)}

def deleted (R : Releases m G) (D : Finset (m)) : Set (Sym2 (Vertex k h)) :=
  { pair | ∃ i ∈ D, s((R.ends i).1, (R.ends i).2) = pair }

def after (R : Releases m G) (D : Finset (m)) : SimpleGraph (Vertex k h) :=
  G.deleteEdges (deleted R D)

def touched (R : Releases m G) (D : Finset (m)) (a : Fin h) : Prop :=
  ∃ i ∈ D, reachable (G.comap (Sum.inr : Fin h → Vertex k h)) a (R.location i)

noncomputable def affected (R : Releases m G) (D : Finset (m)) : Finset (Vertex k h) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Sum.elim (fun _ => False) (touched R D))

theorem affected_inr (R : Releases m G) (D : Finset (m)) (a : Fin h) :
    Sum.inr a ∈ affected R D ↔ touched R D a := by
  simp [affected]

theorem not_affected_inl (R : Releases m G) (D : Finset (m)) (a : Fin k) :
    Sum.inl a ∉ affected R D := by
  simp [affected]

theorem exteriorAdj (R : Releases m G) (D : Finset (m)) {a b : Vertex k h}
    (ha : a ∉ affected R D) (hb : b ∉ affected R D) :
    (after R D).Adj a b ↔ G.Adj a b := by
  unfold after
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨And.left, fun edge => ⟨edge, ?_⟩⟩
  intro lost
  obtain ⟨i, hi, key⟩ := lost
  have here : Sum.inr (R.location i) ∈ affected R D :=
    (affected_inr R D _).mpr ⟨i, hi, ⟨.nil _⟩⟩
  have either : Sum.inr (R.location i) = a ∨ Sum.inr (R.location i) = b := by
    rcases Sym2.eq_iff.mp key with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases R.endpoint i with l | l
    · exact Or.inl (l.symm.trans p)
    · exact Or.inr (l.symm.trans q)
    · exact Or.inr (l.symm.trans p)
    · exact Or.inl (l.symm.trans q)
  rcases either with eq | eq
  · exact ha (eq ▸ here)
  · exact hb (eq ▸ here)

theorem extendIffPartial (R : Releases m G) (D : Finset (m)) (core : Fin k → Fin 3) :
    (∃ color : Vertex k h → Fin 3,
        (∀ a b, (after R D).Adj a b → color a ≠ color b) ∧
        ∀ a, color (Sum.inl a) = core a) ↔
    (∃ color : Vertex k h → Fin 3,
       Pnp61559.Greedy.properOutside G (affected R D) color ∧
       ∀ a, color (Sum.inl a) = core a) := by
  classical
  constructor
  · rintro ⟨color, full, pins⟩
    exact ⟨color, fun a b ha hb e => full a b ((exteriorAdj R D ha hb).mpr e), pins⟩
  · rintro ⟨color, outside, pins⟩
    let HA : SimpleGraph (Fin h) := (G.deleteEdges (deleted R D)).comap Sum.inr
    let U := affected R D
    have oldProper : Pnp61559.Greedy.properOutside (G.deleteEdges (deleted R D)) U color := by
      intro a b ha hb e
      exact outside a b ha hb ((exteriorAdj R D ha hb).mp e)
    have bounds (a : Fin h) : (G.deleteEdges (deleted R D)).degree (Sum.inr a) ≤ 3 :=
      (Finset.card_le_card (deletedNeighborsSubset G (deleted R D) (Sum.inr a))).trans (R.bounded a)
    have someRoot {a : Fin h} (active : touched R D a) :
        ∃ b, reachable HA a b ∧ (G.deleteEdges (deleted R D)).degree (Sum.inr b) ≤ 2 := by
      obtain ⟨i, hi, together⟩ := active
      rcases R.endpoint i with left | right
      · have gone : s(Sum.inr (R.location i), (R.ends i).2) ∈ deleted R D :=
          ⟨i, hi, by rw [left]⟩
        exact slackExists G (deleted R D) R.bounded together (by simpa only [left] using R.edge i) gone
      · have gone : s(Sum.inr (R.location i), (R.ends i).1) ∈ deleted R D :=
          ⟨i, hi, Sym2.eq_iff.mpr (Or.inr ⟨rfl, right⟩)⟩
        exact slackExists G (deleted R D) R.bounded together (by simpa only [right] using (R.edge i).symm) gone
    obtain ⟨rank, closer⟩ := distanceToRoot HA (fun b => (G.deleteEdges (deleted R D)).degree (Sum.inr b) ≤ 2)
    let fullRank : Vertex k h → ℕ := Sum.elim (fun _ => 0) rank
    have fullBounds : ∀ x ∈ U, (G.deleteEdges (deleted R D)).degree x ≤ 3 := by
      rintro (a | a) ha
      · exact False.elim (not_affected_inl R D a ha)
      · exact bounds a
    have slack : ∀ x ∈ U,
        (G.deleteEdges (deleted R D)).degree x ≤ 2 ∨
          ∃ y ∈ U, (G.deleteEdges (deleted R D)).Adj x y ∧ fullRank y < fullRank x := by
      rintro (a | a) ha
      · exact False.elim (not_affected_inl R D a ha)
      · have active := (affected_inr R D a).mp ha
        rcases closer a (someRoot active) with low | ⟨b, edge, decrease⟩
        · exact Or.inl low
        · have oldEdge : (G.comap (Sum.inr : Fin h → Vertex k h)).Adj a b :=
            (G.deleteEdges_le (deleted R D)) edge
          obtain ⟨i, hi, same⟩ := active
          have bActive : touched R D b :=
            ⟨i, hi, reachableTrans (adjacentReachable oldEdge.symm) same⟩
          exact Or.inr ⟨Sum.inr b, (affected_inr R D b).mpr bActive, edge, decrease⟩
    obtain ⟨out, proper, keeps⟩ :=
      Pnp61559.Greedy.extend (G.deleteEdges (deleted R D)) fullRank U color oldProper fullBounds slack
    exact ⟨out, proper, fun a => (keeps _ (not_affected_inl R D a)).trans (pins a)⟩

end Pnp61559.ReleasedComponents

namespace Pnp61559.ReleasedComponents

open Pnp61559.ClosedSets

variable {m : Type} [Fintype m] [DecidableEq m] {k h : ℕ} {G : SimpleGraph (Vertex k h)}

private abbrev Color := Fin 3
private abbrev ReleasedColoring (R : Releases m G) (D : Finset (m)) (x : Vertex k h → Color) : Prop :=
  ∀ a b, (after R D).Adj a b → x a ≠ x b

private theorem hasPartial (R : Releases m G) (D : Finset (m)) :
    (∃ x, ReleasedColoring R D x) ↔
      ∃ x, Pnp61559.Greedy.properOutside G (affected R D) x := by
  constructor
  · rintro ⟨x, good⟩
    exact ⟨x, fun a b ha hb edge => good a b ((exteriorAdj R D ha hb).mpr edge)⟩
  · rintro ⟨x, good⟩
    obtain ⟨y, proper, _⟩ := (extendIffPartial R D (fun a => x (Sum.inl a))).mpr
      ⟨x, good, fun _ => rfl⟩
    exact ⟨y, proper⟩

theorem interchange (R : Releases m G) (f : FunctionOnSets m)
    (truth : ∀ D, f D = true ↔ ∃ x, ReleasedColoring R D x) {i j : m}
    (ij : reachable (G.comap (Sum.inr : Fin h → Vertex k h)) (R.location i) (R.location j)) :
    equivalent f i j := by
  classical
  intro A
  have touch {u v : m} (uv : reachable (G.comap (Sum.inr : Fin h → Vertex k h)) (R.location u) (R.location v))
      (a : Fin h) (hu : touched R (insert u A) a) : touched R (insert v A) a := by
    obtain ⟨x, hx, path⟩ := hu
    rcases Finset.mem_insert.mp hx with rfl | base
    · exact ⟨v, Finset.mem_insert_self _ _, reachableTrans path uv⟩
    · exact ⟨x, Finset.mem_insert_of_mem base, path⟩
  have equal : affected R (insert i A) = affected R (insert j A) := by
    ext v
    cases v with
    | inl a => exact iff_of_false (not_affected_inl R _ a) (not_affected_inl R _ a)
    | inr a =>
      rw [affected_inr, affected_inr]
      exact ⟨touch ij a, touch (reachableSymm ij) a⟩
  have meaning : f (insert i A) = true ↔ f (insert j A) = true := by
    rw [truth, truth, hasPartial, hasPartial, equal]
  exact Bool.eq_iff_iff.mpr meaning

private theorem touchesAlong {R : Releases m G} {D : Finset (m)} {a b : Fin h}
    (ab : reachable (G.comap (Sum.inr : Fin h → Vertex k h)) a b) :
    touched R D a ↔ touched R D b := by
  constructor
  · rintro ⟨i, hi, path⟩
    exact ⟨i, hi, reachableTrans (reachableSymm ab) path⟩
  · rintro ⟨i, hi, path⟩
    exact ⟨i, hi, reachableTrans ab path⟩

private theorem touchIntersection (R : Releases m G) (f : FunctionOnSets m)
    (truth : ∀ D, f D = true ↔ ∃ x, ReleasedColoring R D x)
    {D E : Finset (m)} (closedD : closed f D) {a : Fin h}
    (aD : touched R D a) (aE : touched R E a) : touched R (D ∩ E) a := by
  obtain ⟨i, hi, pi⟩ := aD
  obtain ⟨j, hj, pj⟩ := aE
  have ij := reachableTrans (reachableSymm pi) pj
  have jD := closedD i hi j (interchange R f truth ij)
  exact ⟨j, Finset.mem_inter.mpr ⟨jD, hj⟩, pj⟩

theorem intersectColorings (R : Releases m G) (f : FunctionOnSets m)
    (truth : ∀ D, f D = true ↔ ∃ x, ReleasedColoring R D x)
    {D E : Finset (m)} (closedD : closed f D)
    {x y : Vertex k h → Color} (colorD : ReleasedColoring R D x)
    (colorE : ReleasedColoring R E y) (agree : ∀ a, x (Sum.inl a) = y (Sum.inl a)) :
    f (D ∩ E) = true := by
  classical
  let useE : Vertex k h → Bool := Sum.elim (fun _ => false) (fun a => decide (touched R D a))
  let z : Vertex k h → Color := fun a => if useE a then y a else x a
  have safeD (a : Vertex k h) (selected : useE a = false) : a ∉ affected R D := by
    cases a with
    | inl n => exact not_affected_inl R D n
    | inr n =>
      rw [affected_inr]
      simpa [useE] using selected
  have safeE (a : Vertex k h) (selected : useE a = true ∨ ∃ j, a = Sum.inl j)
      (outside : a ∉ affected R (D ∩ E)) : a ∉ affected R E := by
    cases a with
    | inl n => exact not_affected_inl R E n
    | inr n =>
      have nD : touched R D n := by simpa [useE] using selected
      rw [affected_inr] at outside ⊢
      exact fun nE => outside (touchIntersection R f truth closedD nD nE)
  have joint (a b : Vertex k h) (edge : G.Adj a b) (chooseA : useE a = true) :
      useE b = true ∨ ∃ j, b = Sum.inl j := by
    cases a with
    | inl n => simp [useE] at chooseA
    | inr n =>
      cases b with
      | inl j => exact Or.inr ⟨j, rfl⟩
      | inr j =>
        have nD : touched R D n := by simpa [useE] using chooseA
        have nj : (G.comap (Sum.inr : Fin h → Vertex k h)).Adj n j := edge
        have jD := (touchesAlong (adjacentReachable nj)).mp nD
        exact Or.inl (by simpa [useE] using jD)
  have sameE (a : Vertex k h) (selected : useE a = true ∨ ∃ j, a = Sum.inl j) : z a = y a := by
    rcases selected with h | ⟨i, rfl⟩
    · simp [z, h]
    · simpa [z, useE] using agree i
  have restrict : Pnp61559.Greedy.properOutside G (affected R (D ∩ E)) z := by
    intro a b ha hb edge
    have eitherE (useA : useE a = true ∨ ∃ j, a = Sum.inl j)
        (useB : useE b = true ∨ ∃ j, b = Sum.inl j) : z a ≠ z b := by
      rw [sameE a useA, sameE b useB]
      exact colorE a b ((exteriorAdj R E (safeE a useA ha) (safeE b useB hb)).mpr edge)
    by_cases chooseA : useE a = true
    · exact eitherE (Or.inl chooseA) (joint a b edge chooseA)
    by_cases chooseB : useE b = true
    · exact eitherE (joint b a edge.symm chooseB) (Or.inl chooseB)
    have aD := safeD a (Bool.eq_false_of_not_eq_true chooseA)
    have bD := safeD b (Bool.eq_false_of_not_eq_true chooseB)
    have proofD := colorD a b ((exteriorAdj R D aD bD).mpr edge)
    simpa [z, chooseA, chooseB] using proofD
  exact (truth (D ∩ E)).mpr ((hasPartial R (D ∩ E)).mpr ⟨z, restrict⟩)

noncomputable def coreOrbits (G : SimpleGraph (Vertex k h)) : Finset (Fin k → Fin k → Bool) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let good := (Finset.univ : Finset (Fin k → Fin 3)).filter fun x =>
    ∀ a b, G.Adj (Sum.inl a) (Sum.inl b) → x a ≠ x b
  good.image fun x a b => decide (x a = x b)

private theorem memCoreOrbits (G : SimpleGraph (Vertex k h)) (x : Fin k → Color)
    (proper : ∀ a b, G.Adj (Sum.inl a) (Sum.inl b) → x a ≠ x b) :
    (fun a b => decide (x a = x b)) ∈ coreOrbits G := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold coreOrbits
  refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, proper⟩, ?_⟩
  funext a b
  by_cases h : x a = x b <;> simp [h]

theorem orbitLower (R : Releases m G) (f : FunctionOnSets m)
    (truth : ∀ D, f D = true ↔ ∃ x, ReleasedColoring R D x) :
    (minimal f).card ≤ (coreOrbits G).card := by
  classical
  have witness (D : ↥(minimal f)) : ∃ x, ReleasedColoring R D.val x :=
    (truth D.val).mp (mem_minimal.mp D.property).2.1
  choose x good using witness
  let code (D : ↥(minimal f)) (a b : Fin k) := decide (x D (Sum.inl a) = x D (Sum.inl b))
  have valid (D : ↥(minimal f)) : code D ∈ coreOrbits G := by
    apply memCoreOrbits G (fun a => x D (Sum.inl a))
    intro a b ab
    exact good D _ _ ((exteriorAdj R D.val (not_affected_inl R D.val a) (not_affected_inl R D.val b)).mpr ab)
  let realization (D : ↥(minimal f)) : ↥(coreOrbits G) := ⟨code D, valid D⟩
  have inj : Function.Injective realization := by
    intro A B collision
    have same (a b : Fin k) : x A (Sum.inl a) = x A (Sum.inl b) ↔
        x B (Sum.inl a) = x B (Sum.inl b) := by
      have bits := congrFun (congrFun (congrArg Subtype.val collision) a) b
      change decide (x A (Sum.inl a) = x A (Sum.inl b)) =
        decide (x B (Sum.inl a) = x B (Sum.inl b)) at bits
      exact ⟨fun yes => of_decide_eq_true (bits ▸ decide_eq_true yes),
        fun yes => of_decide_eq_true (bits.symm ▸ decide_eq_true yes)⟩
    obtain ⟨perm, unique, keeps⟩ := Pnp61559.Orbits.align
      (fun a => x A (Sum.inl a)) (fun a => x B (Sum.inl a)) same
    let relabeled : Vertex k h → Fin 3 := fun a => perm (x A a)
    have colorA : ReleasedColoring R A.val relabeled :=
      fun a b e eq => good A a b e (unique eq)
    have aInfo := mem_minimal.mp A.property
    have bInfo := mem_minimal.mp B.property
    have jointTrue := intersectColorings R f truth aInfo.1 colorA (good B) keeps
    have jointClosed : closed f (A.val ∩ B.val) := by
      intro i hi j ij
      obtain ⟨ia, ib⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨aInfo.1 i ia j ij, bInfo.1 i ib j ij⟩
    have equalA := aInfo.2.2 _ jointClosed jointTrue Finset.inter_subset_left
    have equalB := bInfo.2.2 _ jointClosed jointTrue Finset.inter_subset_right
    exact Subtype.ext (equalA.symm.trans equalB)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective realization inj

end Pnp61559.ReleasedComponents



namespace Pnp69719.Multipartite

abbrev Label {n r : ℕ} (part : Fin n → Fin r) :=
  { p : Fin n × Fin n // p.1 < p.2 ∧ part p.1 ≠ part p.2 }

abbrev Color := Fin 3

def fiber {n r : ℕ} (part : Fin n → Fin r) (a : Fin r) : Finset (Fin n) :=
  Finset.univ.filter (fun v => part v = a)

noncomputable def bad {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) : Finset (Label part) :=
  (Finset.univ : Finset (Label part)).filter (fun e => w e.val.1 = w e.val.2)

def accepts {n r : ℕ} (part : Fin n → Fin r) (D : Finset (Label part)) : Prop :=
  ∃ w : Fin n → Color, bad part w ⊆ D

def minimal {n r : ℕ} (part : Fin n → Fin r) (D : Finset (Label part)) : Prop :=
  accepts part D ∧ ∀ F ⊆ D, accepts part F → D ⊆ F

theorem bad_mem {n r : ℕ} {part : Fin n → Fin r} {w : Fin n → Color} {e : Label part} :
    e ∈ bad part w ↔ w e.val.1 = w e.val.2 := by
  simp [bad]

private theorem spareParts {r : ℕ} (many : 4 ≤ r) (a b : Fin r) :
    ∃ c d : Fin r, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d := by
  classical
  let spare := (Finset.univ : Finset (Fin r)) \ {a, b}
  have pairBound : ({a, b} : Finset (Fin r)).card ≤ 2 := by
    rcases Finset.card_pair_eq_one_or_two (a := a) (b := b) with h | h <;> omega
  have count : spare.card = r - ({a, b} : Finset (Fin r)).card := by
    simp [spare, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (show 1 < spare.card by omega)
  simp only [spare, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hc hd
  exact ⟨c, d, hc.1, hc.2, hd.1, hd.2, hcd⟩

private theorem spareColors : ∀ a : Color, ∃ b c : Color, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  decide +kernel

private theorem remainingColor : ∀ u v x y : Color,
    x ≠ y → u ≠ x → u ≠ y → v ≠ x → v ≠ y → u = v := by decide +kernel

private theorem preservesDifference {n r : ℕ} {part : Fin n → Fin r}
    {w z : Fin n → Color} (subset : bad part z ⊆ bad part w)
    {i j : Fin n} (parts : part i ≠ part j) (colors : w i ≠ w j) : z i ≠ z j := by
  intro eq
  have distinct : i ≠ j := fun same => parts (congrArg part same)
  rcases lt_or_gt_of_ne distinct with before | after
  · let e : Label part := ⟨(i, j), before, parts⟩
    exact colors (bad_mem.mp (subset (bad_mem.mpr eq : e ∈ bad part z)))
  · let e : Label part := ⟨(j, i), after, parts.symm⟩
    exact colors (bad_mem.mp (subset (bad_mem.mpr eq.symm : e ∈ bad part z))).symm

theorem minimalOfFull {n r : ℕ} (many : 4 ≤ r) {part : Fin n → Fin r} {w : Fin n → Color}
    (full : ∀ a : Fin r, ∀ c : Color, ∃ v, part v = a ∧ w v = c) :
    minimal part (bad part w) := by
  refine ⟨⟨w, Finset.Subset.refl _⟩, ?_⟩
  intro D sub acceptsD
  obtain ⟨z, relief⟩ := acceptsD
  have subset : bad part z ⊆ bad part w := relief.trans sub
  intro e he
  rcases e with ⟨⟨i, j⟩, tag⟩
  have same : w i = w j := bad_mem.mp he
  obtain ⟨a, b, ai, aj, bi, bj, ab⟩ := spareParts many (part i) (part j)
  obtain ⟨c, d, ic, id, cd⟩ := spareColors (w i)
  obtain ⟨x, px, wx⟩ := full a c
  obtain ⟨y, py, wy⟩ := full b d
  have neXY : z x ≠ z y := preservesDifference subset (by simpa [px, py] using ab)
    (by simpa [wx, wy] using cd)
  have neIX : z i ≠ z x := preservesDifference subset (by simpa [px] using ai.symm)
    (by simpa [wx] using ic)
  have neIY : z i ≠ z y := preservesDifference subset (by simpa [py] using bi.symm)
    (by simpa [wy] using id)
  have neJX : z j ≠ z x := preservesDifference subset (by simpa [px] using aj.symm)
    (by simpa [← same, wx] using ic)
  have neJY : z j ≠ z y := preservesDifference subset (by simpa [py] using bj.symm)
    (by simpa [← same, wy] using id)
  exact relief (bad_mem.mpr (remainingColor (z i) (z j) (z x) (z y) neXY neIX neIY neJX neJY))

private theorem endpointsMeetOnce {n r : ℕ} (part : Fin n → Fin r) (e : Label part) (a : Fin r) :
    (({e.val.1, e.val.2} : Finset (Fin n)) ∩ fiber part a).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, fiber, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx hy
  obtain ⟨xside, xpart⟩ := hx
  obtain ⟨yside, ypart⟩ := hy
  rcases xside with rfl | rfl <;> rcases yside with rfl | rfl
  · rfl
  · exact False.elim (e.property.2 (xpart.trans ypart.symm))
  · exact False.elim (e.property.2 (ypart.trans xpart.symm))
  · rfl

theorem minimalContainsTwo {n r : ℕ} (many : 4 ≤ r) (part : Fin n → Fin r)
    (room : ∀ a, 4 ≤ (fiber part a).card) (e f : Label part) :
    ∃ D, minimal part D ∧ e ∈ D ∧ f ∈ D := by
  classical
  let endsE : Finset (Fin n) := {e.val.1, e.val.2}
  let endsF : Finset (Fin n) := {f.val.1, f.val.2}
  let marked := endsE ∪ endsF
  have available (a : Fin r) : 1 < ((fiber part a) \ marked).card := by
    rw [Finset.card_sdiff]
    have rewrite : marked ∩ fiber part a = (endsE ∩ fiber part a) ∪ (endsF ∩ fiber part a) := by
      ext v
      simp only [marked, Finset.mem_inter, Finset.mem_union]
      tauto
    rw [rewrite]
    have count := Finset.card_union_le (endsE ∩ fiber part a) (endsF ∩ fiber part a)
    have one := endpointsMeetOnce part e a
    have two := endpointsMeetOnce part f a
    change (endsE ∩ fiber part a).card ≤ 1 at one
    change (endsF ∩ fiber part a).card ≤ 1 at two
    have plenty := room a
    omega
  have choices (a : Fin r) : ∃ x ∈ (fiber part a) \ marked, ∃ y ∈ (fiber part a) \ marked, x ≠ y :=
    Finset.one_lt_card.mp (available a)
  choose x hx y hy unique using choices
  have partX (a : Fin r) : part (x a) = a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hx a)).1).2
  have partY (a : Fin r) : part (y a) = a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hy a)).1).2
  let color (v : Fin n) : Color := if v = x (part v) then 1 else if v = y (part v) then 2 else 0
  have marksZero (v : Fin n) (hv : v ∈ marked) : color v = 0 := by
    have nX : v ≠ x (part v) := fun same => (Finset.mem_sdiff.mp (hx (part v))).2 (same ▸ hv)
    have nY : v ≠ y (part v) := fun same => (Finset.mem_sdiff.mp (hy (part v))).2 (same ▸ hv)
    simp [color, nX, nY]
  have full (a : Fin r) (c : Color) : ∃ v, part v = a ∧ color v = c := by
    fin_cases c
    · have extra : ((fiber part a) \ ({x a, y a} : Finset (Fin n))).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro sub
        have cap := Finset.card_le_card sub
        rcases Finset.card_pair_eq_one_or_two (a := x a) (b := y a) with h | h <;>
          have plenty := room a <;> omega
      obtain ⟨v, hv⟩ := extra
      obtain ⟨hf, hp⟩ := Finset.mem_sdiff.mp hv
      have vPart := (Finset.mem_filter.mp hf).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact ⟨v, vPart, by simp [color, vPart, hp.1, hp.2]⟩
    · exact ⟨x a, partX a, by simp [color, partX a]⟩
    · exact ⟨y a, partY a, by simp [color, partY a, (unique a).symm]⟩
  have e1 : e.val.1 ∈ marked := Finset.mem_union_left _ (by simp [endsE])
  have e2 : e.val.2 ∈ marked := Finset.mem_union_left _ (by simp [endsE])
  have f1 : f.val.1 ∈ marked := Finset.mem_union_right _ (by simp [endsF])
  have f2 : f.val.2 ∈ marked := Finset.mem_union_right _ (by simp [endsF])
  exact ⟨bad part color, minimalOfFull many full,
    bad_mem.mpr ((marksZero _ e1).trans (marksZero _ e2).symm),
    bad_mem.mpr ((marksZero _ f1).trans (marksZero _ f2).symm)⟩

theorem distinguishesSwitches {n r : ℕ} (many : 4 ≤ r) (part : Fin n → Fin r)
    (room : ∀ a, 4 ≤ (fiber part a).card) (e f : Label part)
    (same : ∀ A, accepts part (insert e A) ↔ accepts part (insert f A)) : e = f := by
  classical
  by_contra different
  obtain ⟨D, hD, eD, fD⟩ := minimalContainsTwo many part room e f
  have fRemains : f ∈ D.erase e := Finset.mem_erase.mpr ⟨Ne.symm different, fD⟩
  have restore : insert e (D.erase e) = D := Finset.insert_erase eD
  have yes : accepts part (D.erase e) := by
    have a := (same (D.erase e)).mp (show accepts part (insert e (D.erase e)) from restore.symm ▸ hD.1)
    simpa only [Finset.insert_eq_of_mem fRemains] using a
  have missing := hD.2 (D.erase e) (Finset.erase_subset e D) yes eD
  exact (Finset.mem_erase.mp missing).1 rfl

end Pnp69719.Multipartite

namespace Pnp69719.Multipartite

open Pnp61559.ClosedSets Pnp61559.ReleasedComponents

private noncomputable def acceptedBool {n r : ℕ} (part : Fin n → Fin r) (D : Finset (Label part)) : Bool :=
  @decide (accepts part D) (Classical.propDecidable _)

private theorem acceptedBool_true {n r : ℕ} (part : Fin n → Fin r) (D : Finset (Label part)) :
    acceptedBool part D = true ↔ accepts part D := by
  simp [acceptedBool]

private theorem everyClosed {n r : ℕ} (many : 4 ≤ r) (part : Fin n → Fin r)
    (room : ∀ a, 4 ≤ (fiber part a).card) (D : Finset (Label part)) :
    Pnp61559.ClosedSets.closed (acceptedBool part) D := by
  intro i hi j same
  have eq : i = j := distinguishesSwitches many part room i j (fun A => by
    rw [← acceptedBool_true part (insert i A), ← acceptedBool_true part (insert j A), same A])
  exact eq ▸ hi

noncomputable def minRepairs {n r : ℕ} (part : Fin n → Fin r) : Finset (Finset (Label part)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (minimal part)

private theorem repairsAsClosed {n r : ℕ} (many : 4 ≤ r) (part : Fin n → Fin r)
    (room : ∀ a, 4 ≤ (fiber part a).card) :
    minRepairs part = Pnp61559.ClosedSets.minimal (acceptedBool part) := by
  classical
  ext D
  rw [Pnp61559.ClosedSets.mem_minimal]
  simp only [minRepairs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨everyClosed many part room D, (acceptedBool_true _ _).mpr h.1, ?_⟩
    intro B _ trueB sub
    exact Finset.Subset.antisymm sub (h.2 B sub ((acceptedBool_true _ _).mp trueB))
  · rintro ⟨_, acceptsD, leanMin⟩
    refine ⟨(acceptedBool_true _ _).mp acceptsD, ?_⟩
    intro B sub acceptsB
    rw [leanMin B (everyClosed many part room B) ((acceptedBool_true _ _).mpr acceptsB) sub]

theorem repairsLower {n r k h : ℕ} (many : 4 ≤ r) (part : Fin n → Fin r)
    (room : ∀ a, 4 ≤ (fiber part a).card) {G : SimpleGraph (Fin k ⊕ Fin h)}
    (R : Releases (Label part) G)
    (truth : ∀ D : Finset (Label part),
      (∃ w : Fin k ⊕ Fin h → Color, ∀ a b, (after R D).Adj a b → w a ≠ w b) ↔ accepts part D) :
    (minRepairs part).card ≤ (coreOrbits G).card := by
  rw [repairsAsClosed many part room]
  apply orbitLower R (acceptedBool part)
  intro D
  exact (acceptedBool_true part D).trans (truth D).symm

end Pnp69719.Multipartite


namespace Pnp69719.Matching

variable {A : Type} [DecidableEq A]

def hasTriple (X Y Z : Finset A) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, x ≠ y ∧ x ≠ z ∧ y ≠ z

private theorem outsidePair {S : Finset A} (a b : A) (large : 3 ≤ S.card) :
    ∃ t ∈ S, t ≠ a ∧ t ≠ b := by
  have fresh : (S \ ({a, b} : Finset A)).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro sub
    have cap := Finset.card_le_card sub
    rcases Finset.card_pair_eq_one_or_two (a := a) (b := b) with h | h <;> omega
  obtain ⟨t, ht⟩ := fresh
  obtain ⟨hit, excluded⟩ := Finset.mem_sdiff.mp ht
  exact ⟨t, hit, by simpa using excluded⟩

private theorem outsideSingle {S : Finset A} (a : A) (large : 2 ≤ S.card) :
    ∃ t ∈ S, t ≠ a := by
  have fresh : (S \ ({a} : Finset A)).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro sub
    have cap := Finset.card_le_card sub
    simp at cap
    omega
  obtain ⟨t, ht⟩ := fresh
  obtain ⟨hit, excluded⟩ := Finset.mem_sdiff.mp ht
  exact ⟨t, hit, by simpa using excluded⟩

private theorem differentPair {X Y : Finset A} (xNonempty : X.Nonempty) (yNonempty : Y.Nonempty)
    (enough : 2 ≤ (X ∪ Y).card) : ∃ x ∈ X, ∃ y ∈ Y, x ≠ y := by
  classical
  obtain ⟨x, hx⟩ := xNonempty
  by_cases h : ∃ y ∈ Y, y ≠ x
  · obtain ⟨y, hy, neq⟩ := h
    exact ⟨x, hx, y, hy, neq.symm⟩
  · obtain ⟨y, hy⟩ := yNonempty
    have yeq : y = x := by by_contra n; exact h ⟨y, hy, n⟩
    obtain ⟨z, hz, zx⟩ := outsideSingle x enough
    rcases Finset.mem_union.mp hz with hX | hY
    · exact ⟨z, hX, y, hy, by simpa only [yeq] using zx⟩
    · exact False.elim (h ⟨z, hY, zx⟩)

private theorem thirdFromLeft {X Y Z : Finset A} {x y fresh : A} (hx : x ∈ X) (hy : y ∈ Y)
    (hFresh : fresh ∈ X) (xy : x ≠ y) (fx : fresh ≠ x) (fy : fresh ≠ y)
    (zNoExtra : Z ⊆ {x, y}) (zNonempty : Z.Nonempty) (enough : 2 ≤ (Y ∪ Z).card) :
    hasTriple X Y Z := by
  classical
  by_cases inZ : x ∈ Z
  · exact ⟨fresh, hFresh, y, hy, x, inZ, fy, fx, xy.symm⟩
  · have single : Z ⊆ {y} := by
      intro v hv
      have pair := zNoExtra hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at pair ⊢
      rcases pair with eq | eq
      · exact False.elim (inZ (eq ▸ hv))
      · exact eq
    obtain ⟨z, hz⟩ := zNonempty
    have yZ : y ∈ Z := (Finset.mem_singleton.mp (single hz)) ▸ hz
    obtain ⟨t, ht, ty⟩ := outsideSingle y enough
    have tY : t ∈ Y := by
      rcases Finset.mem_union.mp ht with a | b
      · exact a
      · exact False.elim (ty (Finset.mem_singleton.mp (single b)))
    by_cases tx : t = x
    · exact ⟨fresh, hFresh, t, tY, y, yZ, fun h => fx (h.trans tx), fy, ty⟩
    · exact ⟨x, hx, t, tY, y, yZ, Ne.symm tx, xy, ty⟩

theorem triple {X Y Z : Finset A}
    (xNonempty : X.Nonempty) (yNonempty : Y.Nonempty) (zNonempty : Z.Nonempty)
    (xy : 2 ≤ (X ∪ Y).card) (xz : 2 ≤ (X ∪ Z).card) (yz : 2 ≤ (Y ∪ Z).card)
    (all : 3 ≤ (X ∪ Y ∪ Z).card) : hasTriple X Y Z := by
  classical
  obtain ⟨x, hx, y, hy, distinct⟩ := differentPair xNonempty yNonempty xy
  by_cases other : ∃ z ∈ Z, z ≠ x ∧ z ≠ y
  · obtain ⟨z, hz, zx, zy⟩ := other
    exact ⟨x, hx, y, hy, z, hz, distinct, zx.symm, zy.symm⟩
  · have restricted : Z ⊆ {x, y} := by
      intro t ht
      by_contra n
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n
      exact other ⟨t, ht, n⟩
    obtain ⟨fresh, hf, fx, fy⟩ := outsidePair x y all
    rcases Finset.mem_union.mp hf with hXY | hZ
    · rcases Finset.mem_union.mp hXY with hX | hY
      · exact thirdFromLeft hx hy hX distinct fx fy restricted zNonempty yz
      · have restr : Z ⊆ {y, x} := by
          intro t ht
          have p := restricted ht
          simpa only [Finset.mem_insert, Finset.mem_singleton, or_comm] using p
        obtain ⟨b, hb, a, ha, c, hc, ba, bc, ac⟩ :=
          thirdFromLeft hy hx hY distinct.symm fy fx restr zNonempty xz
        exact ⟨a, ha, b, hb, c, hc, ba.symm, ac, bc⟩
    · exact False.elim (other ⟨fresh, hZ, fx, fy⟩)

theorem samePartOrColor {V P C : Type} {S : Finset V} (existsV : S.Nonempty)
    (part : V → P) (color : V → C)
    (compat : ∀ x ∈ S, ∀ y ∈ S, part x ≠ part y → color x = color y) :
    (∃ a, ∀ v ∈ S, part v = a) ∨ (∃ c, ∀ v ∈ S, color v = c) := by
  classical
  obtain ⟨x, hx⟩ := existsV
  by_cases row : ∀ y ∈ S, part y = part x
  · exact Or.inl ⟨part x, row⟩
  · push_neg at row
    obtain ⟨y, hy, separate⟩ := row
    have equal := compat y hy x hx separate
    refine Or.inr ⟨color x, fun z hz => ?_⟩
    by_cases zx : part z = part x
    · have zy : part z ≠ part y := fun h => separate (h.symm.trans zx)
      exact (compat z hz y hy zy).trans equal
    · exact compat z hz x hx zx

end Pnp69719.Matching

namespace Pnp69719.Multipartite

structure Match {n r : ℕ} (part : Fin n → Fin r) (word : Fin n → Color) where
  site : Color → Fin n
  distinctParts : Function.Injective (fun c => part (site c))
  originalColor (c) : word (site c) = c

def sharedAt {n r : ℕ} (part : Fin n → Fin r) (word : Fin n → Color) (a : Fin r) : Prop :=
  ∃ u v, part u = a ∧ part v ≠ a ∧ word u = word v

def matchingCriterion {n r : ℕ} (part : Fin n → Fin r) (word : Fin n → Color) : Prop :=
  Nonempty (Match part word) ∧ ∀ a, sharedAt part word a → ∃ t : Match part word, ∀ c, part (t.site c) ≠ a

private theorem allMatchedColors {n r : ℕ} {part : Fin n → Fin r} {w z : Fin n → Color}
    (sub : bad part z ⊆ bad part w) (t : Match part w) :
    Function.Surjective (fun c => z (t.site c)) := by
  apply Finite.surjective_of_injective
  intro a b e
  by_contra distinct
  have partNe : part (t.site a) ≠ part (t.site b) := fun eq => distinct (t.distinctParts eq)
  have colorNe : w (t.site a) ≠ w (t.site b) := by simpa only [t.originalColor] using distinct
  exact preservesDifference sub partNe colorNe e

private theorem unsharedPartHasOneColor {n r : ℕ} {part : Fin n → Fin r} {w : Fin n → Color}
    (t : Match part w) {p : Fin r} (notShared : ¬ sharedAt part w p) {a b : Fin n}
    (ap : part a = p) (bp : part b = p) : w a = w b := by
  have fromPart (i : Fin n) (hi : part i = p) : part (t.site (w i)) = p := by
    by_contra different
    exact notShared ⟨i, t.site (w i), hi, different, (t.originalColor (w i)).symm⟩
  exact t.distinctParts ((fromPart a ap).trans (fromPart b bp).symm)

theorem matchingDeterminesColors {n r : ℕ} {part : Fin n → Fin r} {w z : Fin n → Color}
    (good : matchingCriterion part w) (sub : bad part z ⊆ bad part w) :
    ∀ u v, z u = z v ↔ w u = w v := by
  classical
  obtain ⟨t⟩ := good.1
  have noMix (u v : Fin n) (zu : z u = z v) : w u = w v := by
    let S := Finset.univ.filter fun x => z x = z u
    have uS : u ∈ S := by simp [S]
    have vS : v ∈ S := by simp [S, zu]
    have compat : ∀ a ∈ S, ∀ b ∈ S, part a ≠ part b → w a = w b := by
      intro a ha b hb separation
      by_contra ne
      have za : z a = z u := (Finset.mem_filter.mp ha).2
      have zb : z b = z u := (Finset.mem_filter.mp hb).2
      exact preservesDifference sub separation ne (za.trans zb.symm)
    rcases Pnp69719.Matching.samePartOrColor ⟨u, uS⟩ part w compat with row | color
    · obtain ⟨p, all⟩ := row
      have unshared : ¬ sharedAt part w p := by
        intro h
        obtain ⟨away, outside⟩ := good.2 p h
        obtain ⟨c, zc⟩ := allMatchedColors sub away (z u)
        have inside : away.site c ∈ S := by simp [S, zc]
        exact outside c (all _ inside)
      exact unsharedPartHasOneColor t unshared (all u uS) (all v vS)
    · obtain ⟨c, all⟩ := color
      exact (all u uS).trans (all v vS).symm
  intro u v
  constructor
  · exact noMix u v
  · intro eq
    obtain ⟨a, ha⟩ := allMatchedColors sub t (z u)
    obtain ⟨b, hb⟩ := allMatchedColors sub t (z v)
    have eqA : a = w u := (t.originalColor a).symm.trans (noMix (t.site a) u ha)
    have eqB : b = w v := (t.originalColor b).symm.trans (noMix (t.site b) v hb)
    have eqAB : a = b := (eqA.trans eq).trans eqB.symm
    exact ha.symm.trans ((congrArg (fun j => z (t.site j)) eqAB).trans hb)

theorem minimalOfMatching {n r : ℕ} {part : Fin n → Fin r} {w : Fin n → Color}
    (good : matchingCriterion part w) : minimal part (bad part w) := by
  refine ⟨⟨w, Finset.Subset.refl _⟩, ?_⟩
  intro D sub choices
  obtain ⟨z, zl⟩ := choices
  have eq := matchingDeterminesColors good (zl.trans sub)
  intro e he
  exact zl (bad_mem.mpr ((eq _ _).mpr (bad_mem.mp he)))

end Pnp69719.Multipartite

namespace Pnp69719.Matching

open Pnp69719.Multipartite

variable {V P : Type} [Fintype V] [DecidableEq P]

def support (part : V → P) (w : V → Color) (c : Color) : Finset P :=
  ((Finset.univ : Finset V).filter fun v => w v = c).image part

theorem mem_support {part : V → P} {w : V → Color} {c : Color} {a : P} :
    a ∈ support part w c ↔ ∃ v, part v = a ∧ w v = c := by
  unfold support
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [and_comm]

def HasMatch (part : V → P) (w : V → Color) : Prop :=
  ∃ f : Color → V, Function.Injective (part ∘ f) ∧ ∀ c, w (f c) = c

def UsesTwo (part : V → P) (w : V → Color) : Prop :=
  ∃ f : V → Fin 2, ∀ u v, part u ≠ part v → w u ≠ w v → f u ≠ f v

private def tag (p : Prop) [Decidable p] : Fin 2 := if p then 0 else 1

private theorem tagsAgree (p q : Prop) [Decidable p] [Decidable q]
    (same : tag p = tag q) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [tag]

private theorem otherColors : ∀ a b c d : Color,
    a ≠ b → a ≠ c → b ≠ c → d ≠ c → d = a ∨ d = b := by
  decide +kernel

private theorem byMissing {part : V → P} {w : V → Color} (a b c : Color)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (empty : ¬ (support part w c).Nonempty) :
    UsesTwo part w := by
  refine ⟨fun v => tag (w v = a), ?_⟩
  intro u v _ ne same
  have missing (x : V) : w x ≠ c := fun eq =>
    empty ⟨part x, mem_support.mpr ⟨x, rfl, eq⟩⟩
  have equal := tagsAgree (w u = a) (w v = a) same
  rcases otherColors a b c (w u) ab ac bc (missing u) with ua | ub
  · exact ne (ua.trans (equal.mp ua).symm)
  rcases otherColors a b c (w v) ab ac bc (missing v) with va | vb
  · exact ne ((equal.mpr va).trans va.symm)
  · exact ne (ub.trans vb.symm)

private theorem byTinyPair {part : V → P} {w : V → Color} (a b c : Color)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (small : (support part w a ∪ support part w b).card ≤ 1) : UsesTwo part w := by
  refine ⟨fun v => tag (w v = c), ?_⟩
  intro u v different ne same
  have equal := tagsAgree (w u = c) (w v = c) same
  by_cases uc : w u = c
  · exact ne (uc.trans (equal.mp uc).symm)
  have inPair (v : V) (hc : w v ≠ c) : part v ∈ support part w a ∪ support part w b := by
    rcases otherColors a b c (w v) ab ac bc hc with va | vb
    · exact Finset.mem_union_left _ (mem_support.mpr ⟨v, rfl, va⟩)
    · exact Finset.mem_union_right _ (mem_support.mpr ⟨v, rfl, vb⟩)
  exact different ((Finset.card_le_one_iff.mp small) (inPair u uc) (inPair v (uc ∘ equal.mpr)))

private theorem threeCases (c : Color) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> decide

private theorem threeInjective {f : Color → P}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h12 : f 1 ≠ f 2) : Function.Injective f := by
  intro c d same
  rcases threeCases c with rfl | rfl | rfl <;>
    rcases threeCases d with rfl | rfl | rfl <;> simp_all

private theorem hasMatchOfTriple {part : V → P} {w : V → Color}
    (h : hasTriple (support part w 0) (support part w 1) (support part w 2)) :
    HasMatch part w := by
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := h
  obtain ⟨x, px, wx⟩ := mem_support.mp ha
  obtain ⟨y, py, wy⟩ := mem_support.mp hb
  obtain ⟨z, pz, wz⟩ := mem_support.mp hc
  refine ⟨![x, y, z], threeInjective ?_ ?_ ?_, ?_⟩
  · simpa [Function.comp_def, px, py] using ab
  · simpa [Function.comp_def, px, pz] using ac
  · simpa [Function.comp_def, py, pz] using bc
  · intro i
    rcases threeCases i with rfl | rfl | rfl <;> assumption

private theorem byTinyAll {part : V → P} {w : V → Color}
    (small : (support part w 0 ∪ support part w 1 ∪ support part w 2).card ≤ 2) :
    UsesTwo part w := by
  let U := support part w 0 ∪ support part w 1 ∪ support part w 2
  have belongs (v : V) : part v ∈ U := by
    have base : part v ∈ support part w (w v) := mem_support.mpr ⟨v, rfl, rfl⟩
    rcases threeCases (w v) with h | h | h <;> rw [h] at base
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ base)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ base)
    · exact Finset.mem_union_right _ base
  let f := Fintype.equivFin (↥U)
  have cardU : Fintype.card (↥U) ≤ 2 := by simpa [U] using small
  refine ⟨fun v => Fin.castLE cardU (f ⟨part v, belongs v⟩), ?_⟩
  intro u v different _ eq
  have e := f.injective (Fin.castLE_injective cardU eq)
  exact different (congrArg Subtype.val e)

theorem twoOfNoMatch (part : V → P) (w : V → Color) (none : ¬ HasMatch part w) :
    UsesTwo part w := by
  let X := support part w 0
  let Y := support part w 1
  let Z := support part w 2
  by_cases hx : X.Nonempty
  swap
  · exact byMissing 1 2 0 (by decide) (by decide) (by decide) hx
  by_cases hy : Y.Nonempty
  swap
  · exact byMissing 0 2 1 (by decide) (by decide) (by decide) hy
  by_cases hz : Z.Nonempty
  swap
  · exact byMissing 0 1 2 (by decide) (by decide) (by decide) hz
  by_cases xy : 2 ≤ (X ∪ Y).card
  swap
  · exact byTinyPair 0 1 2 (by decide) (by decide) (by decide)
      (show (X ∪ Y).card ≤ 1 by omega)
  by_cases xz : 2 ≤ (X ∪ Z).card
  swap
  · exact byTinyPair 0 2 1 (by decide) (by decide) (by decide)
      (show (X ∪ Z).card ≤ 1 by omega)
  by_cases yz : 2 ≤ (Y ∪ Z).card
  swap
  · exact byTinyPair 1 2 0 (by decide) (by decide) (by decide)
      (show (Y ∪ Z).card ≤ 1 by omega)
  by_cases all : 3 ≤ (X ∪ Y ∪ Z).card
  · exact False.elim (none (hasMatchOfTriple (triple hx hy hz xy xz yz all)))
  · exact byTinyAll (show (X ∪ Y ∪ Z).card ≤ 2 by omega)

end Pnp69719.Matching

namespace Pnp69719.Multipartite

open Pnp69719.Matching

private def raise (c : Fin 2) : Color := Fin.castLE (by decide) c

private theorem raise_inj : Function.Injective raise := Fin.castLE_injective (by decide)

private theorem raise_ne_two (c : Fin 2) : raise c ≠ 2 := by fin_cases c <;> decide

private theorem compatibleBad {n r : ℕ} {part : Fin n → Fin r} {w z : Fin n → Color}
    (h : ∀ a b, part a ≠ part b → w a ≠ w b → z a ≠ z b) :
    bad part z ⊆ bad part w := by
  intro e he
  apply bad_mem.mpr
  by_contra different
  exact (h _ _ e.property.2 different) (bad_mem.mp he)

private theorem keepsOldConflict {n r : ℕ} {part : Fin n → Fin r} {w z : Fin n → Color}
    (m : minimal part (bad part w)) (compatible : bad part z ⊆ bad part w)
    {u v : Fin n} (dist : part u ≠ part v) (same : w u = w v) : z u = z v := by
  have contain := m.2 (bad part z) compatible ⟨z, Finset.Subset.refl _⟩
  have distinct : u ≠ v := fun eq => dist (congrArg part eq)
  rcases lt_or_gt_of_ne distinct with before | after
  · let e : Label part := ⟨(u, v), before, dist⟩
    exact bad_mem.mp (contain (bad_mem.mpr same : e ∈ bad part w))
  · let e : Label part := ⟨(v, u), after, dist.symm⟩
    exact (bad_mem.mp (contain (bad_mem.mpr same.symm : e ∈ bad part w))).symm

private theorem twoMustConflict {n r : ℕ} (many : 4 ≤ r) {part : Fin n → Fin r}
    (surj : Function.Surjective part) (w : Fin n → Fin 2) :
    ∃ u v, part u ≠ part v ∧ w u = w v := by
  classical
  by_contra none
  choose repr hrepr using surj
  have inj : Function.Injective (fun a => w (repr a)) := by
    intro a b equal
    by_contra different
    exact none ⟨repr a, repr b, by simpa only [hrepr] using different, equal⟩
  have bound : r ≤ 2 := by simpa using Fintype.card_le_of_injective _ inj
  omega

private theorem matchOfMinimal {n r : ℕ} (many : 4 ≤ r) {part : Fin n → Fin r}
    (surj : Function.Surjective part) {w : Fin n → Color}
    (least : minimal part (bad part w)) : Nonempty (Match part w) := by
  by_contra none
  have noMatch : ¬ HasMatch part w := fun ⟨f, hsep, hcol⟩ => none ⟨⟨f, hsep, hcol⟩⟩
  obtain ⟨b, works⟩ := twoOfNoMatch part w noMatch
  obtain ⟨u, v, dist, eq⟩ := twoMustConflict many surj b
  have same : w u = w v := by
    by_contra differing
    exact (works u v dist differing) eq
  let z (x : Fin n) : Color := if x = u then 2 else raise (b x)
  have compatible : bad part z ⊆ bad part w := by
    apply compatibleBad
    intro i j sep diff
    by_cases iu : i = u
    · have ju : j ≠ u := fun h => sep (congrArg part (iu.trans h.symm))
      simpa only [z, if_pos iu, if_neg ju] using Ne.symm (raise_ne_two (b j))
    · by_cases ju : j = u
      · simpa only [z, if_pos ju, if_neg iu] using raise_ne_two (b i)
      · simpa only [z, if_neg iu, if_neg ju] using
          (fun h => (works i j sep diff) (raise_inj h) : raise (b i) ≠ raise (b j))
  have vu : v ≠ u := fun h => dist (congrArg part h.symm)
  have sameZ := keepsOldConflict least compatible dist same
  exact (raise_ne_two (b v)) (by simpa only [z, if_pos rfl, if_neg vu] using sameZ.symm)

private theorem matchAwayOfMinimal {n r : ℕ} {part : Fin n → Fin r} {w : Fin n → Color}
    (least : minimal part (bad part w)) (a : Fin r) (shared : sharedAt part w a) :
    ∃ t : Match part w, ∀ c, part (t.site c) ≠ a := by
  classical
  by_contra none
  let V := {i : Fin n // part i ≠ a}
  let p : V → Fin r := part ∘ Subtype.val
  let c : V → Color := w ∘ Subtype.val
  have noMatch : ¬ HasMatch p c := by
    rintro ⟨f, hsep, hcol⟩
    exact none ⟨⟨fun j => (f j).val, hsep, hcol⟩, fun j => (f j).property⟩
  obtain ⟨b, valid⟩ := twoOfNoMatch p c noMatch
  let z (i : Fin n) : Color := if h : part i = a then 2 else raise (b ⟨i, h⟩)
  have inRow (i : Fin n) (hi : part i = a) : z i = 2 := dif_pos hi
  have outRow (i : Fin n) (hi : part i ≠ a) : z i = raise (b ⟨i, hi⟩) := dif_neg hi
  have compatible : bad part z ⊆ bad part w := by
    apply compatibleBad
    intro i j sep diff
    by_cases hi : part i = a
    · have hj : part j ≠ a := fun eq => sep (hi.trans eq.symm)
      rw [inRow i hi, outRow j hj]
      exact Ne.symm (raise_ne_two _)
    · by_cases hj : part j = a
      · rw [outRow i hi, inRow j hj]
        exact raise_ne_two _
      · rw [outRow i hi, outRow j hj]
        exact fun h => valid ⟨i, hi⟩ ⟨j, hj⟩ sep diff (raise_inj h)
  obtain ⟨u, v, hu, hv, old⟩ := shared
  have dist : part u ≠ part v := fun eq => hv (eq.symm.trans hu)
  have eq := keepsOldConflict least compatible dist old
  rw [inRow u hu, outRow v hv] at eq
  exact raise_ne_two _ eq.symm

theorem matchingIffMinimal {n r : ℕ} (many : 4 ≤ r) {part : Fin n → Fin r}
    (surj : Function.Surjective part) (w : Fin n → Color) :
    matchingCriterion part w ↔ minimal part (bad part w) := by
  exact ⟨minimalOfMatching, fun m => ⟨matchOfMinimal many surj m, matchAwayOfMinimal m⟩⟩

end Pnp69719.Multipartite

namespace Pnp69719.Matching

open Pnp69719.Multipartite

variable {V P : Type} [Fintype V] [DecidableEq P]

def unionSupport (part : V → P) (w : V → Color) (T : Finset Color) : Finset P :=
  T.biUnion (support part w)

theorem unionSupport_mem {part : V → P} {w : V → Color} {T : Finset Color} {p : P} :
    p ∈ unionSupport part w T ↔ ∃ v, part v = p ∧ w v ∈ T := by
  constructor
  · intro hit
    obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨v, pv, wv⟩ := mem_support.mp h
    exact ⟨v, pv, wv.symm ▸ hc⟩
  · rintro ⟨v, pv, hv⟩
    exact Finset.mem_biUnion.mpr ⟨w v, hv, mem_support.mpr ⟨v, pv, rfl⟩⟩

theorem matchIffCounts (part : V → P) (w : V → Color) :
    HasMatch part w ↔ ∀ T : Finset Color, T.card ≤ (unionSupport part w T).card := by
  constructor
  · rintro ⟨f, inj, color⟩ T
    have inside : T.image (part ∘ f) ⊆ unionSupport part w T := by
      intro p hp
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
      exact unionSupport_mem.mpr ⟨f c, rfl, by simpa only [color c] using hc⟩
    rw [← Finset.card_image_of_injective T inj]
    exact Finset.card_le_card inside
  · intro hall
    let X := support part w 0
    let Y := support part w 1
    let Z := support part w 2
    have hx : X.Nonempty := by
      apply Finset.card_pos.mp
      simpa [unionSupport, X] using hall {0}
    have hy : Y.Nonempty := by
      apply Finset.card_pos.mp
      simpa [unionSupport, Y] using hall {1}
    have hz : Z.Nonempty := by
      apply Finset.card_pos.mp
      simpa [unionSupport, Z] using hall {2}
    have pairCard : ∀ a b : Color, a ≠ b → ({a, b} : Finset Color).card = 2 := by
      decide +kernel
    have allCard : ({0, 1, 2} : Finset Color).card = 3 := by decide +kernel
    have twice (a b : Color) (ne : a ≠ b) :
        2 ≤ (support part w a ∪ support part w b).card := by
      simpa [unionSupport, pairCard a b ne] using hall {a, b}
    have all : 3 ≤ (X ∪ Y ∪ Z).card := by
      simpa [unionSupport, allCard, X, Y, Z, Finset.union_assoc] using hall {0, 1, 2}
    exact hasMatchOfTriple (triple hx hy hz (twice 0 1 (by decide))
      (twice 0 2 (by decide)) (twice 1 2 (by decide)) all)

end Pnp69719.Matching

namespace Pnp69719.Multipartite

open Pnp69719.Matching

def used {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) (a : Fin r) : Finset Color :=
  (fiber part a).image w

def touching (T U : Finset Color) : Prop := (T ∩ U).Nonempty

instance (T U : Finset Color) : Decidable (touching T U) :=
  inferInstanceAs (Decidable ((T ∩ U).Nonempty))

theorem unionSupport_eq_filter {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color)
    (T : Finset Color) :
    unionSupport part w T = Finset.univ.filter (fun a => touching T (used part w a)) := by
  classical
  ext a
  rw [unionSupport_mem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, touching, Finset.Nonempty,
    Finset.mem_inter, used, Finset.mem_image]
  constructor
  · rintro ⟨v, pv, wv⟩
    exact ⟨w v, wv, v, by simp [fiber, pv], rfl⟩
  · rintro ⟨c, hc, v, hv, wv⟩
    exact ⟨v, (Finset.mem_filter.mp hv).2, wv.symm ▸ hc⟩

private theorem matchWhole {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) :
    Nonempty (Match part w) ↔ HasMatch part w := by
  exact ⟨fun ⟨t⟩ => ⟨t.site, t.distinctParts, t.originalColor⟩,
    fun ⟨f, hi, hc⟩ => ⟨⟨f, hi, hc⟩⟩⟩

private theorem omittedSupport {n r : ℕ} (part : Fin n → Fin r)
    (w : Fin n → Color) (a : Fin r) (T : Finset Color) :
    unionSupport (V := {x : Fin n // part x ≠ a}) (part ∘ Subtype.val) (w ∘ Subtype.val) T =
      (unionSupport part w T).erase a := by
  ext p
  rw [Finset.mem_erase, unionSupport_mem, unionSupport_mem]
  constructor
  · rintro ⟨v, rfl, hv⟩
    exact ⟨v.property, v.val, rfl, hv⟩
  · rintro ⟨pa, v, pv, wv⟩
    exact ⟨⟨v, fun e => pa (pv.symm.trans e)⟩, pv, wv⟩

private theorem matchWithout {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) (a : Fin r) :
    (∃ t : Match part w, ∀ c, part (t.site c) ≠ a) ↔
      ∀ T : Finset Color, T.card ≤ ((unionSupport part w T).erase a).card := by
  let V := {x : Fin n // part x ≠ a}
  let p : V → Fin r := part ∘ Subtype.val
  let u : V → Color := w ∘ Subtype.val
  have eq : (∃ t : Match part w, ∀ c, part (t.site c) ≠ a) ↔ HasMatch p u := by
    constructor
    · rintro ⟨t, outside⟩
      exact ⟨fun c => ⟨t.site c, outside c⟩, t.distinctParts, t.originalColor⟩
    · rintro ⟨f, inj, colors⟩
      exact ⟨⟨fun c => (f c).val, inj, colors⟩, fun c => (f c).property⟩
  rw [eq, matchIffCounts]
  have eqT (T : Finset Color) : unionSupport p u T = (unionSupport part w T).erase a :=
    omittedSupport part w a T
  simp only [eqT]

noncomputable def totals {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color)
    (T : Finset Color) : ℕ := min 4 (unionSupport part w T).card

private theorem hitsIff {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color)
    (T : Finset Color) (a : Fin r) :
    touching T (used part w a) ↔ a ∈ unionSupport part w T := by
  classical
  rw [unionSupport_eq_filter]
  simp

noncomputable def spotValid (count : Finset Color → ℕ) (U : Finset Color) : Prop :=
  (∃ c ∈ U, 2 ≤ count {c}) → ∀ T : Finset Color,
    T.card + (if (T ∩ U).Nonempty then 1 else 0) ≤ count T

private theorem sharedIffCount {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) (a : Fin r) :
    sharedAt part w a ↔ ∃ c ∈ used part w a, 2 ≤ totals part w {c} := by
  classical
  constructor
  · rintro ⟨u, v, pu, pv, same⟩
    let c := w u
    refine ⟨c, Finset.mem_image.mpr ⟨u, by simp [fiber, pu], rfl⟩, ?_⟩
    have ha : a ∈ unionSupport part w {c} := unionSupport_mem.mpr ⟨u, pu, Finset.mem_singleton_self _⟩
    have hv : part v ∈ unionSupport part w {c} := unionSupport_mem.mpr ⟨v, rfl, by simpa [c] using same.symm⟩
    have room := Finset.one_lt_card.mpr ⟨a, ha, part v, hv, Ne.symm pv⟩
    simp only [totals]
    omega
  · rintro ⟨c, hc, enough⟩
    obtain ⟨u, hu, wc⟩ := Finset.mem_image.mp hc
    have ua : part u = a := (Finset.mem_filter.mp hu).2
    have hit : a ∈ unionSupport part w {c} := unionSupport_mem.mpr ⟨u, ua, by simpa using wc⟩
    have room : 1 < (unionSupport part w {c}).card := by
      simp only [totals] at enough
      omega
    have still : ((unionSupport part w {c}).erase a).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hit]
      omega
    obtain ⟨p, hp⟩ := still
    obtain ⟨pa, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨v, hv, cv⟩ := unionSupport_mem.mp hp
    exact ⟨u, v, ua, fun e => pa (hv.symm.trans e), wc.trans (Finset.mem_singleton.mp cv).symm⟩

theorem matchingIffCapped {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) :
    matchingCriterion part w ↔
      (∀ T : Finset Color, T.card ≤ totals part w T) ∧
      (∀ a, spotValid (totals part w) (used part w a)) := by
  classical
  have sizes (T : Finset Color) : T.card ≤ 3 := by
    simpa using Finset.card_le_univ T
  have full (T : Finset Color) : T.card ≤ (unionSupport part w T).card ↔
      T.card ≤ totals part w T := by
    have ht := sizes T
    simp only [totals]
    omega
  have except (a : Fin r) (T : Finset Color) :
      T.card ≤ ((unionSupport part w T).erase a).card ↔
        T.card + (if (T ∩ used part w a).Nonempty then 1 else 0) ≤ totals part w T := by
    have ht := sizes T
    have touch : (T ∩ used part w a).Nonempty ↔ a ∈ unionSupport part w T := by
      exact hitsIff part w T a
    by_cases hit : (T ∩ used part w a).Nonempty
    · rw [if_pos hit, Finset.card_erase_of_mem (touch.mp hit)]
      have pos := Finset.card_pos.mpr ⟨a, touch.mp hit⟩
      simp only [totals]
      omega
    · rw [if_neg hit, Finset.erase_eq_of_notMem (fun h => hit (touch.mpr h))]
      simp only [totals]
      omega
  simp only [matchingCriterion, matchWhole, matchIffCounts, full, matchWithout, except,
    sharedIffCount, spotValid]

end Pnp69719.Multipartite


namespace Pnp69719.PaletteProduct

abbrev Color := Fin 3

def Different {Q : Type} (x y : Q → Color) : Prop := ∀ i, x i ≠ y i

def Compatible (f g : Color → Color) : Prop := ∀ i j, i ≠ j → f i ≠ g j

private theorem third : ∀ a b : Color, ∃ c : Color, a ≠ c ∧ b ≠ c := by decide +kernel

private theorem remaining : ∀ (a b x y : Color), a ≠ b →
    a ≠ x → b ≠ x → a ≠ y → b ≠ y → x = y := by decide +kernel

private theorem commonNeighbor {Q : Type} (x y : Q → Color) :
    ∃ z, Different x z ∧ Different y z := by
  classical
  choose z hx hy using fun i => third (x i) (y i)
  exact ⟨z, hx, hy⟩

private theorem rowShape {f g h : Color → Color}
    (fg : Compatible f g) (fh : Compatible f h) (gh : Compatible g h) :
    (∀ c, f c = f 0) ∨ Function.Bijective f := by
  classical
  by_cases inj : Function.Injective f
  · exact Or.inr ⟨inj, Finite.surjective_of_injective inj⟩
  left
  by_contra notConstant
  change ¬ (∀ i j : Color, f i = f j → i = j) at inj
  push Not at inj
  obtain ⟨i, j, same, different⟩ := inj
  have existsK : ∃ k, f k ≠ f i := by
    by_contra none
    push Not at none
    exact notConstant (fun c => (none c).trans (none 0).symm)
  obtain ⟨k, kiColor⟩ := existsK
  have ki : k ≠ i := fun eq => kiColor (congrArg f eq)
  have kj : k ≠ j := fun eq => kiColor ((congrArg f eq).trans same.symm)
  have a : f i ≠ g i := by simpa only [← same] using fg j i different.symm
  have b : f k ≠ g i := fg k i ki
  have c : f i ≠ h j := fh i j different
  have d : f k ≠ h j := fh k j kj
  exact (gh i j different) (remaining _ _ _ _ kiColor.symm a b c d)

private theorem agreesOfSurjective {f g : Color → Color} (surj : Function.Surjective f)
    (rel : Compatible f g) (i : Color) : g i = f i := by
  obtain ⟨j, eq⟩ := surj (g i)
  have same : j = i := by
    by_contra neq
    exact (rel j i neq) eq
  simpa only [same] using eq.symm

private theorem consDifferent {n : ℕ} {x y : Fin n → Color} {a b : Color}
    (ab : a ≠ b) (xy : Different x y) : Different (Fin.cons a x) (Fin.cons b y) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using ab
  · simpa only [Fin.cons_succ] using xy j

theorem projectionFin : ∀ (n : ℕ) (F : (Fin n → Color) → Color),
    (∀ x y, Different x y → F x ≠ F y) →
    ∃ i : Fin n, ∃ p : Color ≃ Color, ∀ x, F x = p (x i) := by
  intro n
  induction n with
  | zero =>
    intro F proper
    let x : Fin 0 → Color := Fin.elim0
    exact False.elim ((proper x x (fun i => Fin.elim0 i)) rfl)
  | succ n ih =>
    intro F proper
    classical
    let row (w : Fin n → Color) (c : Color) : Color := F (Fin.cons c w)
    have link {x y : Fin n → Color} (xy : Different x y) : Compatible (row x) (row y) :=
      fun _ _ ab => proper _ _ (consDifferent ab xy)
    have shape (x : Fin n → Color) : (∀ a, row x a = row x 0) ∨ Function.Bijective (row x) := by
      obtain ⟨y, xy, _⟩ := commonNeighbor x x
      obtain ⟨z, xz, yz⟩ := commonNeighbor x y
      exact rowShape (link xy) (link xz) (link yz)
    by_cases hasPerm : ∃ x, Function.Bijective (row x)
    · obtain ⟨x, bij⟩ := hasPerm
      refine ⟨0, Equiv.ofBijective (row x) bij, ?_⟩
      intro w
      obtain ⟨z, xz, wz⟩ := commonNeighbor x (Fin.tail w)
      have agrees : row z = row x := funext (agreesOfSurjective bij.2 (link xz))
      have surj : Function.Surjective (row z) := agrees.symm ▸ bij.2
      have back : Different z (Fin.tail w) := fun j => (wz j).symm
      calc
        F w = row (Fin.tail w) (w 0) := by simp [row, Fin.cons_self_tail]
        _ = row z (w 0) := agreesOfSurjective surj (link back) _
        _ = (Equiv.ofBijective (row x) bij) (w 0) := congrFun agrees _
    · have constant (x : Fin n → Color) : ∀ a, row x a = row x 0 :=
        (shape x).resolve_right (fun hx => hasPerm ⟨x, hx⟩)
      let G (x : Fin n → Color) : Color := row x 0
      have Gproper (x y : Fin n → Color) (xy : Different x y) : G x ≠ G y := by
        have sep := link xy 0 1 (by decide)
        simpa only [G, constant y 1] using sep
      obtain ⟨i, p, proj⟩ := ih G Gproper
      refine ⟨i.succ, p, fun w => ?_⟩
      calc
        F w = row (Fin.tail w) (w 0) := by simp [row, Fin.cons_self_tail]
        _ = G (Fin.tail w) := constant (Fin.tail w) _
        _ = p (w i.succ) := proj (Fin.tail w)

theorem projection {Q : Type} [Fintype Q] (F : (Q → Color) → Color)
    (proper : ∀ x y, Different x y → F x ≠ F y) :
    ∃ i : Q, ∃ p : Color ≃ Color, ∀ x, F x = p (x i) := by
  classical
  let e := Fintype.equivFin Q
  let G (x : Fin (Fintype.card Q) → Color) : Color := F (x ∘ e)
  have Gproper (x y : Fin (Fintype.card Q) → Color) (sep : Different x y) : G x ≠ G y :=
    proper _ _ (fun i => sep (e i))
  obtain ⟨i, p, eq⟩ := projectionFin _ G Gproper
  refine ⟨e.symm i, p, fun x => ?_⟩
  have back : (x ∘ e.symm) ∘ e = x := by ext q; simp
  simpa only [G, back, Function.comp_apply] using eq (x ∘ e.symm)

theorem anchoredProjection {Q : Type} [Fintype Q] (F : (Q → Color) → Color)
    (proper : ∀ x y, Different x y → F x ≠ F y)
    (anchors : ∀ c, F (fun _ => c) = c) :
    ∃ i : Q, ∀ x, F x = x i := by
  obtain ⟨i, p, eq⟩ := projection F proper
  have fixed (c : Color) : p c = c := (eq (fun _ => c)).symm.trans (anchors c)
  exact ⟨i, fun x => (eq x).trans (fixed (x i))⟩

end Pnp69719.PaletteProduct

namespace Pnp69719.ConstraintCore

open Pnp69719.PaletteProduct

structure ConstraintSystem (V I : Type) (a : ℕ) where
  scope : I → Fin a → V
  test : I → (Fin a → Color) → Bool
  feasible : ∀ i, ∃ x, test i x = true

variable {V I : Type} {a : ℕ} (S : ConstraintSystem V I a)

abbrev Row (i : I) := {x : Fin a → Color // S.test i x = true}

def Satisfies (w : V → Color) : Prop := ∀ i, S.test i (w ∘ S.scope i) = true

abbrev Site := Color ⊕ ((V × (Color → Color)) ⊕ ((i : I) × (Row S i → Color)))

def anchor (c : Color) : Site S := Sum.inl c

def palette (v : V) (x : Color → Color) : Site S := Sum.inr (Sum.inl (v, x))

def localSite (i : I) (x : Row S i → Color) : Site S := Sum.inr (Sum.inr ⟨i, x⟩)

def alternate (s : Fin 2) (c : Color) : Color := c + (if s = 0 then 1 else 2)

theorem alternate_ne : ∀ s c, alternate s c ≠ c := by decide +kernel

theorem alternates_ne : ∀ c, alternate 0 c ≠ alternate 1 c := by decide +kernel

theorem fromAlternates : ∀ c d, alternate 0 c ≠ d → alternate 1 c ≠ d → d = c := by decide +kernel

inductive Arc : Site S → Site S → Prop where
  | anchors {c d} (ne : c ≠ d) : Arc (anchor S c) (anchor S d)
  | paletteEdge {v x y} (ne : Different x y) : Arc (palette S v x) (palette S v y)
  | checkEdge {i x y} (ne : Different x y) : Arc (localSite S i x) (localSite S i y)
  | pinPalette {v c d} (ne : c ≠ d) : Arc (anchor S c) (palette S v (fun _ => d))
  | pinCheck {i c d} (ne : c ≠ d) : Arc (anchor S c) (localSite S i (fun _ => d))
  | copyCheck (i : I) (p : Fin a) (s : Fin 2) :
      Arc (palette S (S.scope i p) (alternate s)) (localSite S i (fun row => row.val p))

private theorem noLoop (v : Site S) (h : Arc S v v) : False := by
  cases h with
  | anchors ne => exact ne rfl
  | paletteEdge ne => exact ne 0 rfl
  | checkEdge ne =>
    rename_i i x
    obtain ⟨z, hz⟩ := S.feasible i
    exact ne ⟨z, hz⟩ rfl

def graph : SimpleGraph (Site S) where
  Adj x y := Arc S x y ∨ Arc S y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (noLoop S v) (noLoop S v)⟩

def Proper (F : Site S → Color) : Prop := ∀ x y, (graph S).Adj x y → F x ≠ F y

def Anchored (F : Site S → Color) : Prop := ∀ c, F (anchor S c) = c

def decode (F : Site S → Color) (v : V) : Color := F (palette S v id)

def encode (w : V → Color) (sat : Satisfies S w) : Site S → Color
  | Sum.inl c => c
  | Sum.inr (Sum.inl (v, x)) => x (w v)
  | Sum.inr (Sum.inr ⟨i, x⟩) => x ⟨w ∘ S.scope i, sat i⟩

theorem encodeAnchored (w : V → Color) (sat : Satisfies S w) : Anchored S (encode S w sat) :=
  fun _ => rfl

theorem decodeEncode (w : V → Color) (sat : Satisfies S w) : decode S (encode S w sat) = w := rfl

private theorem encodeArc (w : V → Color) (sat : Satisfies S w)
    {x y : Site S} (e : Arc S x y) : encode S w sat x ≠ encode S w sat y := by
  cases e with
  | anchors ne => exact ne
  | paletteEdge ne => exact ne _
  | checkEdge ne => exact ne _
  | pinPalette ne => exact ne
  | pinCheck ne => exact ne
  | copyCheck i p s => exact alternate_ne s (w (S.scope i p))

theorem encodeProper (w : V → Color) (sat : Satisfies S w) : Proper S (encode S w sat) :=
  fun _ _ edge => edge.elim (encodeArc S w sat) (fun e => (encodeArc S w sat e).symm)

theorem paletteValue {F : Site S → Color} (proper : Proper S F) (anchored : Anchored S F)
    (v : V) (x : Color → Color) : F (palette S v x) = x (decode S F v) := by
  let f (x : Color → Color) := F (palette S v x)
  have valid {x y : Color → Color} (diff : Different x y) : f x ≠ f y :=
    proper _ _ (Or.inl (Arc.paletteEdge diff))
  have pins (c : Color) : f (fun _ => c) = c := by
    by_contra ne
    have permit : Arc S (anchor S (f (fun _ => c))) (palette S v (fun _ => c)) := Arc.pinPalette ne
    exact (proper _ _ (Or.inl permit)) (anchored _)
  obtain ⟨i, hi⟩ := anchoredProjection f (fun _ _ => valid) pins
  have decodeValue : decode S F v = i := hi id
  rw [decodeValue]
  exact hi x

private theorem checkProjection {F : Site S → Color} (proper : Proper S F)
    (anchored : Anchored S F) (i : I) :
    ∃ row : Row S i, ∀ x : Row S i → Color, F (localSite S i x) = x row := by
  let f (x : Row S i → Color) := F (localSite S i x)
  have valid {x y : Row S i → Color} (diff : Different x y) : f x ≠ f y :=
    proper _ _ (Or.inl (Arc.checkEdge diff))
  have pins (c : Color) : f (fun _ => c) = c := by
    by_contra ne
    have permit : Arc S (anchor S (f (fun _ => c))) (localSite S i (fun _ => c)) := Arc.pinCheck ne
    exact (proper _ _ (Or.inl permit)) (anchored _)
  exact anchoredProjection f (fun _ _ => valid) pins

theorem encodeDecode {F : Site S → Color} (proper : Proper S F) (anchored : Anchored S F) :
    ∃ sat : Satisfies S (decode S F), encode S (decode S F) sat = F := by
  classical
  choose row hr using checkProjection S proper anchored
  have rowValue (i : I) : (row i).val = decode S F ∘ S.scope i := by
    funext p
    have forbids (s : Fin 2) : alternate s (decode S F (S.scope i p)) ≠ (row i).val p := by
      have edge := proper _ _ (Or.inl (Arc.copyCheck (S := S) i p s))
      rw [paletteValue S proper anchored, hr i] at edge
      exact edge
    exact fromAlternates _ _ (forbids 0) (forbids 1)
  have sat : Satisfies S (decode S F) := by
    intro i
    rw [← rowValue]
    exact (row i).property
  refine ⟨sat, funext ?_⟩
  rintro (c | (⟨v, x⟩ | ⟨i, x⟩))
  · exact (anchored c).symm
  · exact (paletteValue S proper anchored v x).symm
  · have eq : row i = ⟨decode S F ∘ S.scope i, sat i⟩ := Subtype.ext (rowValue i)
    exact ((hr i x).trans (congrArg x eq)).symm

end Pnp69719.ConstraintCore

namespace Pnp69719.ConstraintCore

open Pnp69719.PaletteProduct

variable {V I J : Type} {a : ℕ} (S : ConstraintSystem V I a)

abbrev End := J × Fin 2

def endpointPort (endpoint : J → Fin 2 → V) (v : End (J := J)) (s : Fin 2) : Site S :=
  palette S (endpoint v.1 v.2) (alternate s)

variable (endpoint : J → Fin 2 → V)

def linked [DecidableEq J] (D : Finset J) :
    Site S ⊕ End (J := J) → Site S ⊕ End (J := J) → Prop
  | Sum.inl x, Sum.inl y => (graph S).Adj x y
  | Sum.inl x, Sum.inr y => ∃ s, x = endpointPort S endpoint y s
  | Sum.inr x, Sum.inl y => ∃ s, y = endpointPort S endpoint x s
  | Sum.inr x, Sum.inr y => x.1 = y.1 ∧ x.2 ≠ y.2 ∧ x.1 ∉ D

def fullGraph [DecidableEq J] (D : Finset J) : SimpleGraph (Site S ⊕ End (J := J)) where
  Adj := linked S endpoint D
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact (graph S).symm.symm x y h
    · exact h
    · exact h
    · obtain ⟨eq, ne, outside⟩ := h
      exact ⟨eq.symm, ne.symm, eq ▸ outside⟩⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact (graph S).loopless.irrefl x h
    · exact h.2.1 rfl⟩

def Enables [DecidableEq J] (D : Finset J) (w : V → Color) : Prop :=
  ∀ j ∉ D, w (endpoint j 0) ≠ w (endpoint j 1)

def FullProper [DecidableEq J] (D : Finset J) (F : Site S ⊕ End (J := J) → Color) : Prop :=
  ∀ x y, (fullGraph S endpoint D).Adj x y → F x ≠ F y

def FullAnchored (F : Site S ⊕ End (J := J) → Color) : Prop :=
  ∀ c, F (Sum.inl (anchor S c)) = c

def fill (w : V → Color) (sat : Satisfies S w) : Site S ⊕ End (J := J) → Color
  | Sum.inl x => encode S w sat x
  | Sum.inr v => w (endpoint v.1 v.2)

private theorem encodePort (w : V → Color) (sat : Satisfies S w) (v : End (J := J)) (s : Fin 2) :
    encode S w sat (endpointPort S endpoint v s) = alternate s (w (endpoint v.1 v.2)) := rfl

theorem fillProper [DecidableEq J] (D : Finset J) (w : V → Color) (sat : Satisfies S w)
    (enables : Enables endpoint D w) : FullProper S endpoint D (fill S endpoint w sat) := by
  rintro (x | x) (y | y) e
  · exact encodeProper S w sat _ _ e
  · obtain ⟨s, rfl⟩ := e
    exact alternate_ne s (w (endpoint y.1 y.2))
  · obtain ⟨s, rfl⟩ := e
    exact (alternate_ne s (w (endpoint x.1 x.2))).symm
  · rcases x with ⟨j, s⟩
    rcases y with ⟨l, t⟩
    obtain ⟨eq, ne, remain⟩ := e
    change j = l at eq
    subst l
    fin_cases s <;> fin_cases t
    · exact False.elim (ne rfl)
    · exact enables j remain
    · exact (enables j remain).symm
    · exact False.elim (ne rfl)

theorem fillAnchored (w : V → Color) (sat : Satisfies S w) : FullAnchored S (fill S endpoint w sat) :=
  fun _ => rfl

theorem fromFull [DecidableEq J] (D : Finset J) {F : Site S ⊕ End (J := J) → Color}
    (proper : FullProper S endpoint D F) (pinned : FullAnchored S F) :
    ∃ w : V → Color, ∃ sat : Satisfies S w, Enables endpoint D w ∧ fill S endpoint w sat = F := by
  let core (v : Site S) := F (Sum.inl v)
  have cProper : Proper S core := fun x y e => proper (Sum.inl x) (Sum.inl y) e
  have cAnchored : Anchored S core := pinned
  let w := decode S core
  obtain ⟨sat, eq⟩ := encodeDecode S cProper cAnchored
  have aux (v : End (J := J)) : F (Sum.inr v) = w (endpoint v.1 v.2) := by
    have diff (s : Fin 2) : alternate s (w (endpoint v.1 v.2)) ≠ F (Sum.inr v) := by
      let node := endpointPort S endpoint v s
      have lp : (fullGraph S endpoint D).Adj (Sum.inl node) (Sum.inr v) := ⟨s, rfl⟩
      have different := proper _ _ lp
      have val : F (Sum.inl node) = alternate s (w (endpoint v.1 v.2)) :=
        paletteValue S cProper cAnchored _ _
      exact val ▸ different
    exact fromAlternates _ _ (diff 0) (diff 1)
  refine ⟨w, sat, ?_, funext ?_⟩
  · intro j keep
    have edge : (fullGraph S endpoint D).Adj (Sum.inr (j, 0)) (Sum.inr (j, 1)) :=
      ⟨rfl, (show (0 : Fin 2) ≠ 1 by decide), keep⟩
    have h := proper _ _ edge
    rw [aux, aux] at h
    exact h
  · rintro (x | x)
    · exact congrFun eq x
    · exact (aux x).symm

noncomputable def coreEquiv :
    {w : V → Color // Satisfies S w} ≃ {F : Site S → Color // Proper S F ∧ Anchored S F} where
  toFun w := ⟨encode S w w.property, encodeProper S w w.property, encodeAnchored S w w.property⟩
  invFun F := ⟨decode S F, (encodeDecode S F.property.1 F.property.2).choose⟩
  left_inv _ := Subtype.ext rfl
  right_inv F := Subtype.ext ((encodeDecode S F.property.1 F.property.2).choose_spec)

noncomputable def releasedEquiv [DecidableEq J] (D : Finset J) :
    {w : V → Color // Satisfies S w ∧ Enables endpoint D w} ≃
      {F : Site S ⊕ End (J := J) → Color // FullProper S endpoint D F ∧ FullAnchored S F} where
  toFun w := ⟨fill S endpoint w w.property.1,
    fillProper S endpoint D w w.property.1 w.property.2, fillAnchored S endpoint w w.property.1⟩
  invFun F :=
    let base := fromFull S endpoint D F.property.1 F.property.2
    ⟨base.choose, base.choose_spec.choose, base.choose_spec.choose_spec.1⟩
  left_inv w := by
    let F := fill S endpoint w w.property.1
    let h := fromFull S endpoint D (fillProper S endpoint D w w.property.1 w.property.2)
      (fillAnchored S endpoint w w.property.1)
    apply Subtype.ext
    funext v
    exact congrFun h.choose_spec.choose_spec.2 (Sum.inl (palette S v id))
  right_inv F := Subtype.ext ((fromFull S endpoint D F.property.1 F.property.2).choose_spec.choose_spec.2)

end Pnp69719.ConstraintCore

namespace Pnp69719.ConstraintCore

open Pnp69719.PaletteProduct

variable {V I J : Type} {a : ℕ} (S : ConstraintSystem V I a) (endpoint : J → Fin 2 → V)

def removed [DecidableEq J] (D : Finset J) : Set (Sym2 (Site S ⊕ End (J := J))) :=
  {e | ∃ j ∈ D, e = s(Sum.inr (j, 0), Sum.inr (j, 1))}

theorem dropsSwitches [DecidableEq J] (D : Finset J) :
    (fullGraph S endpoint ∅).deleteEdges (removed S D) = fullGraph S endpoint D := by
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · simp [fullGraph, linked, removed, Sym2.eq_iff]
  · simp [fullGraph, linked, removed, Sym2.eq_iff]
  · simp [fullGraph, linked, removed, Sym2.eq_iff]
  · rcases x with ⟨j, s⟩
    rcases y with ⟨l, t⟩
    by_cases eq : j = l
    · subst l
      fin_cases s <;> fin_cases t <;> simp [fullGraph, linked, removed, Sym2.eq_iff]
    · simp [fullGraph, linked, eq]

private theorem slots : ∀ i j : Fin 2, i ≠ j ↔ j = i.rev := by decide +kernel

private theorem portsDistinct (v : End (J := J)) :
    endpointPort S endpoint v 0 ≠ endpointPort S endpoint v 1 := by
  intro dup
  have eq : alternate 0 = alternate 1 := by
    simpa [endpointPort, palette] using dup
  exact alternates_ne 0 (congrFun eq 0)

theorem endNeighborCard [DecidableEq J] (v : End (J := J)) :
    Nat.card ((fullGraph S endpoint (∅ : Finset J)).neighborSet (Sum.inr v)) = 3 := by
  let G := fullGraph S endpoint (∅ : Finset J)
  let N := G.neighborSet (Sum.inr v)
  let p : N := ⟨Sum.inl (endpointPort S endpoint v 0), ⟨0, rfl⟩⟩
  let q : N := ⟨Sum.inl (endpointPort S endpoint v 1), ⟨1, rfl⟩⟩
  let t : N := ⟨Sum.inr (v.1, v.2.rev), rfl, (slots v.2 v.2.rev).mpr rfl, Finset.notMem_empty _⟩
  have pq : p ≠ q := fun h => portsDistinct S endpoint v (Sum.inl.inj (congrArg Subtype.val h))
  have pt : p ≠ t := fun h => Sum.inl_ne_inr (congrArg Subtype.val h)
  have qt : q ≠ t := fun h => Sum.inl_ne_inr (congrArg Subtype.val h)
  let C : Fin 3 → N := ![p, q, t]
  have inj : Function.Injective C := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [C]
  have surj : Function.Surjective C := by
    rintro ⟨(x | x), hx⟩
    · obtain ⟨s, rfl⟩ : ∃ s, x = endpointPort S endpoint v s := hx
      fin_cases s
      · exact ⟨0, Subtype.ext rfl⟩
      · exact ⟨1, Subtype.ext rfl⟩
    · obtain ⟨parts, hs, _⟩ : v.1 = x.1 ∧ v.2 ≠ x.2 ∧ v.1 ∉ (∅ : Finset J) := hx
      refine ⟨2, Subtype.ext (congrArg Sum.inr ?_)⟩
      exact Prod.ext parts ((slots v.2 x.2).mp hs).symm
  exact (Nat.card_congr (Equiv.ofBijective C ⟨inj, surj⟩).symm).trans (by simp)

theorem endDegree [DecidableEq J] (v : End (J := J))
    [Fintype ((fullGraph S endpoint (∅ : Finset J)).neighborSet (Sum.inr v))] :
    (fullGraph S endpoint (∅ : Finset J)).degree (Sum.inr v) = 3 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact endNeighborCard S endpoint v

theorem card_sites [Fintype V] [Fintype I] :
    Fintype.card (Site S) ≤ 3 + 27 * Fintype.card V + (3 ^ (3 ^ a)) * Fintype.card I := by
  classical
  have each (i : I) : Fintype.card (Row S i → Color) ≤ 3 ^ (3 ^ a) := by
    have cap : Fintype.card (Row S i) ≤ 3 ^ a := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        (Fintype.card_le_of_injective (fun r : Row S i => r.val) Subtype.val_injective)
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) cap
  have addUp : (∑ i : I, Fintype.card (Row S i → Color)) ≤ (3 ^ (3 ^ a)) * Fintype.card I := by
    calc
      _ ≤ ∑ _i : I, 3 ^ (3 ^ a) := Finset.sum_le_sum (fun i _ => each i)
      _ = _ := by simp [Nat.mul_comm]
  simp only [Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fun, Fintype.card_fin]
  change 3 + (Fintype.card V * 27 + ∑ i : I, 3 ^ Fintype.card (Row S i)) ≤ _
  simp only [Fintype.card_fun, Fintype.card_fin] at addUp
  have prodEq : Fintype.card V * 27 = 27 * Fintype.card V := Nat.mul_comm _ _
  omega

end Pnp69719.ConstraintCore

namespace Pnp69719.ColorCounting

open Pnp69719.PaletteProduct

variable {U : Type} (P : (U → Color) → Prop) (anchor : Color → U)

abbrev Base := {F : U → Color // P F}

abbrev Anchored := {F : U → Color // P F ∧ ∀ c, F (anchor c) = c}

noncomputable def permutation (inj : ∀ F : Base P, Function.Injective (F.val ∘ anchor))
    (F : Base P) : Equiv.Perm Color :=
  Equiv.ofBijective (F.val ∘ anchor) ⟨inj F, Finite.surjective_of_injective (inj F)⟩

variable (permutes : ∀ F : U → Color, ∀ p : Equiv.Perm Color, P F → P (p ∘ F))
  (inj : ∀ F : Base P, Function.Injective (F.val ∘ anchor))

noncomputable def normalized (F : Base P) : Anchored P anchor :=
  ⟨(permutation P anchor inj F).symm ∘ F.val, permutes _ _ F.property,
    fun c => (permutation P anchor inj F).symm_apply_apply c⟩

noncomputable def split : Base P ≃ Equiv.Perm Color × Anchored P anchor where
  toFun F := (permutation P anchor inj F, normalized P anchor permutes inj F)
  invFun F := ⟨F.1 ∘ F.2.val, permutes _ _ F.2.property.1⟩
  left_inv F := by
    apply Subtype.ext
    funext u
    exact (permutation P anchor inj F).apply_symm_apply (F.val u)
  right_inv F := by
    rcases F with ⟨p, f⟩
    let raw : Base P := ⟨p ∘ f.val, permutes _ _ f.property.1⟩
    have eq : permutation P anchor inj raw = p := by
      apply Equiv.ext
      intro c
      change p (f.val (anchor c)) = p c
      exact congrArg p (f.property.2 c)
    apply Prod.ext eq
    apply Subtype.ext
    funext u
    change (permutation P anchor inj raw).symm (p (f.val u)) = f.val u
    simp only [eq, Equiv.symm_apply_apply]

def pattern (F : U → Color) : U → U → Bool := fun x y => decide (F x = F y)

private theorem normalizedPattern (F : Base P) :
    pattern (normalized P anchor permutes inj F).val = pattern F.val := by
  funext x y
  apply decide_eq_decide.mpr
  exact (permutation P anchor inj F).symm.injective.eq_iff

noncomputable def patterns [Fintype U] : Finset (U → U → Bool) :=
  letI : DecidableEq U := Classical.decEq _
  letI : DecidableEq (U → U → Bool) := Classical.decEq _
  letI : ∀ f, Decidable (P f) := fun _ => Classical.propDecidable _
  (Finset.univ.filter P).image pattern

theorem mem_patterns [Fintype U] {pat : U → U → Bool} :
    pat ∈ patterns P ↔ ∃ F, P F ∧ pattern F = pat := by
  letI : DecidableEq U := Classical.decEq _
  letI : DecidableEq (U → U → Bool) := Classical.decEq _
  letI : ∀ f, Decidable (P f) := fun _ => Classical.propDecidable _
  simp only [patterns, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def anchoredPattern [Fintype U] (F : Anchored P anchor) :
    ↥(patterns P) := ⟨pattern F.val, (mem_patterns P).mpr ⟨F.val, F.property.1, rfl⟩⟩

include permutes inj in
theorem patternBijective [Fintype U] :
    Function.Bijective (anchoredPattern P anchor) := by
  constructor
  · intro f g same
    apply Subtype.ext
    funext x
    let c := f.val x
    have hx : f.val x = f.val (anchor c) := (f.property.2 c).symm
    have eq : pattern f.val x (anchor c) = pattern g.val x (anchor c) :=
      congrFun (congrFun (congrArg Subtype.val same) x) (anchor c)
    have yes : pattern g.val x (anchor c) = true := eq.symm.trans (by simp [pattern, hx])
    have val : g.val x = g.val (anchor c) := by simpa only [pattern, decide_eq_true_eq] using yes
    exact (val.trans (g.property.2 c)).symm
  · rintro ⟨pat, hp⟩
    obtain ⟨F, proper, same⟩ := (mem_patterns P).mp hp
    exact ⟨normalized P anchor permutes inj ⟨F, proper⟩,
      Subtype.ext ((normalizedPattern P anchor permutes inj ⟨F, proper⟩).trans same)⟩

end Pnp69719.ColorCounting

namespace Pnp69719.ConstraintCore

open Pnp69719.PaletteProduct

structure Clause (V : Type) (bound : ℕ) where
  Slot : Type
  finite : Fintype Slot
  small : @Fintype.card Slot finite ≤ bound
  reads : Slot → V
  holds : (Slot → Color) → Prop
  someValid : ∃ x, holds x

def Clause.make {V A : Type} [Fintype A] {b : ℕ} (small : Fintype.card A ≤ b) (reads : A → V)
    (holds : (A → Color) → Prop) (someValid : ∃ x, holds x) : Clause V b :=
  ⟨A, inferInstance, small, reads, holds, someValid⟩

private noncomputable def extension {A B Y : Type} (e : A ↪ B) (fallback : Y) (f : A → Y)
    (b : B) : Y := by
  classical
  exact if h : ∃ a, e a = b then f h.choose else fallback

private theorem extension_on {A B Y : Type} (e : A ↪ B) (fallback : Y) (f : A → Y)
    (a : A) : extension e fallback f (e a) = f a := by
  have existsA : ∃ x, e x = e a := ⟨a, rfl⟩
  unfold extension
  rw [dif_pos existsA]
  exact congrArg f (e.injective existsA.choose_spec)

private noncomputable def Clause.place {V : Type} {b : ℕ} (L : Clause V b) : L.Slot ↪ Fin b :=
  letI := L.finite
  (Fintype.equivFin L.Slot).toEmbedding.trans ⟨Fin.castLE L.small, Fin.castLE_injective L.small⟩

private noncomputable def flag (P : Prop) : Bool := @decide P (Classical.propDecidable P)

private theorem flag_true (P : Prop) : flag P = true ↔ P := by simp [flag]

noncomputable def compile {V I : Type} {b : ℕ} (defaultWire : V) (clauses : I → Clause V b) :
    ConstraintSystem V I b where
  scope i := extension (clauses i).place defaultWire (clauses i).reads
  test i x := flag ((clauses i).holds (x ∘ (clauses i).place))
  feasible i := by
    let L := clauses i
    obtain ⟨x, hx⟩ := L.someValid
    refine ⟨extension L.place 0 x, (flag_true _).mpr ?_⟩
    have value : extension L.place 0 x ∘ L.place = x := funext (extension_on _ _ _)
    change L.holds (extension L.place 0 x ∘ L.place)
    rwa [value]

theorem compiled_satisfies {V I : Type} {b : ℕ} (defaultWire : V) (clauses : I → Clause V b)
    (w : V → Color) :
    Satisfies (compile defaultWire clauses) w ↔ ∀ i, (clauses i).holds (w ∘ (clauses i).reads) := by
  unfold Satisfies
  have eq (i : I) : (w ∘ extension (clauses i).place defaultWire (clauses i).reads) ∘
      (clauses i).place = w ∘ (clauses i).reads :=
    funext fun q => congrArg w (extension_on _ _ _ q)
  simp only [compile, flag_true, eq]

end Pnp69719.ConstraintCore

namespace Pnp69719.Scans

open Pnp69719.Multipartite

def earlier {n r : ℕ} (part : Fin n → Fin r) (v : Fin n) : Finset (Fin n) :=
  (fiber part (part v)).filter (· < v)

theorem mem_earlier {n r : ℕ} {part : Fin n → Fin r} {v u : Fin n} :
    u ∈ earlier part v ↔ part u = part v ∧ u < v := by
  simp [earlier, fiber]

def previous {n r : ℕ} (part : Fin n → Fin r) (v : Fin n) : Option (Fin n) :=
  if h : (earlier part v).Nonempty then some ((earlier part v).max' h) else none

theorem previous_none {n r : ℕ} {part : Fin n → Fin r} {v : Fin n}
    (h : previous part v = none) : earlier part v = ∅ := by
  by_cases haveEarlier : (earlier part v).Nonempty
  · simp [previous, haveEarlier] at h
  · exact Finset.not_nonempty_iff_eq_empty.mp haveEarlier

theorem previous_some {n r : ℕ} {part : Fin n → Fin r} {v u : Fin n}
    (h : previous part v = some u) : u < v ∧ earlier part v = insert u (earlier part u) := by
  by_cases haveEarlier : (earlier part v).Nonempty
  · have eq : (earlier part v).max' haveEarlier = u := by simpa [previous, haveEarlier] using h
    have hu : u ∈ earlier part v := eq ▸ Finset.max'_mem _ _
    obtain ⟨partEq, before⟩ := mem_earlier.mp hu
    refine ⟨before, ?_⟩
    ext x
    rw [Finset.mem_insert]
    constructor
    · intro hx
      have le : x ≤ u := eq ▸ Finset.le_max' _ _ hx
      rcases lt_or_eq_of_le le with less | same
      · have xp := (mem_earlier.mp hx).1
        exact Or.inr (mem_earlier.mpr ⟨xp.trans partEq.symm, less⟩)
      · exact Or.inl same
    · rintro (rfl | hx)
      · exact hu
      · have hx := mem_earlier.mp hx
        exact mem_earlier.mpr ⟨hx.1.trans partEq, hx.2.trans before⟩
  · simp [previous, haveEarlier] at h

def usedHere {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) (v : Fin n) : Finset Color :=
  insert (w v) ((earlier part v).image w)

theorem usedHere_step {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) (v : Fin n) :
    usedHere part w v = insert (w v) ((previous part v).elim ∅ (usedHere part w)) := by
  cases h : previous part v with
  | none => simp [usedHere, previous_none h]
  | some u =>
    simp [usedHere, (previous_some h).2]

noncomputable def lastVertex {n r : ℕ} (part : Fin n → Fin r)
    (surj : Function.Surjective part) (p : Fin r) : Fin n :=
  (fiber part p).max' (by
    obtain ⟨v, hv⟩ := surj p
    exact ⟨v, by simp [fiber, hv]⟩)

theorem last_uses {n r : ℕ} (part : Fin n → Fin r) (surj : Function.Surjective part)
    (w : Fin n → Color) (p : Fin r) :
    usedHere part w (lastVertex part surj p) = used part w p := by
  let v := lastVertex part surj p
  have hv : v ∈ fiber part p := Finset.max'_mem _ _
  have pv : part v = p := (Finset.mem_filter.mp hv).2
  have fibers : fiber part p = insert v (earlier part v) := by
    ext u
    rw [Finset.mem_insert]
    constructor
    · intro hu
      have le : u ≤ v := Finset.le_max' _ _ hu
      rcases lt_or_eq_of_le le with less | same
      · exact Or.inr (mem_earlier.mpr ⟨(Finset.mem_filter.mp hu).2.trans pv.symm, less⟩)
      · exact Or.inl same
    · rintro (rfl | hu)
      · exact hv
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_earlier.mp hu).1.trans pv⟩
  change usedHere part w v = used part w p
  unfold usedHere used
  rw [fibers, Finset.image_insert]

def initialSegment {n : ℕ} (i : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v.val < i.val)

theorem prefix_init (n : ℕ) : initialSegment (0 : Fin (n + 1)) = ∅ := by
  ext v
  simp [initialSegment]

theorem prefix_succ {n : ℕ} (i : Fin n) : initialSegment i.succ = insert i (initialSegment i.castSucc) := by
  ext v
  simp only [initialSegment, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc]
  constructor
  · intro h
    by_cases e : v = i
    · exact Or.inl e
    · right
      have ne : v.val ≠ i.val := fun eq => e (Fin.ext eq)
      omega
  · rintro (rfl | h) <;> omega

theorem prefix_cast_fresh {n : ℕ} (i : Fin n) : i ∉ initialSegment i.castSucc := by simp [initialSegment]

theorem prefix_final (n : ℕ) : initialSegment (Fin.last n) = Finset.univ := by
  ext v
  simp only [initialSegment, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.val_last]
  exact v.isLt

def wordMask {n : ℕ} (w : Fin n → Color) (b : Fin (n + 1)) : Finset Color :=
  (initialSegment b).image w

def canonical {n : ℕ} (w : Fin n → Color) : Prop :=
  ∀ v c, c < w v → c ∈ wordMask w v.castSucc

theorem wordMask_step {n : ℕ} (w : Fin n → Color) (v : Fin n) :
    wordMask w v.succ = insert (w v) (wordMask w v.castSucc) := by
  simp only [wordMask, prefix_succ, Finset.image_insert]

def countAt {r : ℕ} (M : Fin r → Finset Color) (T : Finset Color) (b : Fin (r + 1)) : ℕ :=
  min 4 (((initialSegment b).filter (fun i => touching T (M i))).card)

def bump (b : Finset Color) (T : Finset Color) (k : ℕ) : ℕ :=
  min 4 (k + if touching T b then 1 else 0)

theorem countAt_init {r : ℕ} (M : Fin r → Finset Color) (T : Finset Color) :
    countAt M T 0 = 0 := by simp [countAt, prefix_init]

theorem countAt_step {r : ℕ} (M : Fin r → Finset Color) (T : Finset Color) (i : Fin r) :
    countAt M T i.succ = bump (M i) T (countAt M T i.castSucc) := by
  rw [countAt, prefix_succ, Finset.filter_insert]
  by_cases hit : touching T (M i)
  · rw [if_pos hit, Finset.card_insert_of_notMem (fun h => prefix_cast_fresh i (Finset.mem_filter.mp h).1)]
    simp only [bump, if_pos hit, countAt]
    omega
  · simp [hit, bump, countAt]

theorem countAt_final {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) (T : Finset Color) :
    countAt (used part w) T (Fin.last r) = totals part w T := by
  simp only [countAt, prefix_final, totals, unionSupport_eq_filter]

def maskRead (f : Color → Color) : Finset Color := Finset.univ.filter (fun c => f c = 1)

def maskWrite (M : Finset Color) (c : Color) : Color := if c ∈ M then 1 else 0

theorem maskRoundTrip (M : Finset Color) : maskRead (maskWrite M) = M := by
  ext c
  by_cases hc : c ∈ M <;> simp [maskRead, maskWrite, hc]

def countRead (f : Fin 2 → Color) : ℕ := min 4 ((f 0).val + 3 * (f 1).val)

def countWrite (k : ℕ) (d : Fin 2) : Color :=
  if d = 0 then ⟨k % 3, Nat.mod_lt _ (by decide)⟩ else ⟨(k / 3) % 3, Nat.mod_lt _ (by decide)⟩

theorem countRoundTrip (k : ℕ) (cap : k ≤ 4) : countRead (countWrite k) = k := by
  interval_cases k <;> decide +kernel

end Pnp69719.Scans

namespace Pnp69719.Specification

open Pnp69719.Multipartite Pnp69719.Scans Pnp69719.ConstraintCore

abbrev MaskSet := Finset Color
abbrev MaskSlots := Color ⊕ (Color ⊕ Unit)
abbrev TallySlots := Fin 2 ⊕ (Fin 2 ⊕ Color)
abbrev AllTallies := MaskSet × Fin 2

private theorem scope_exists : ∃ a : ℕ, 19 ≤ a := ⟨19, le_rfl⟩

-- Keep the arity symbolic so the cardinality bound for its finite tables need not be evaluated.
noncomputable def scopeBound : ℕ := Classical.choose scope_exists

private theorem scope_fits : 19 ≤ scopeBound := Classical.choose_spec scope_exists

abbrev Wire (n r : ℕ) :=
  Fin n ⊕ ((Fin n × Color) ⊕ ((Fin (n + 1) × Color) ⊕ (Fin (r + 1) × AllTallies)))

abbrev Rule (n r : ℕ) :=
  Fin n ⊕ (Unit ⊕ (Fin n ⊕ (Unit ⊕ ((Fin r × MaskSet) ⊕ (Unit ⊕ Fin r)))))

def wireInput {n r : ℕ} (i : Fin n) : Wire n r := Sum.inl i
def wirePart {n r : ℕ} (i : Fin n) (c : Color) : Wire n r := Sum.inr (Sum.inl (i, c))
def prefixBit {n r : ℕ} (i : Fin (n + 1)) (c : Color) : Wire n r := Sum.inr (Sum.inr (Sum.inl (i, c)))
def tally {n r : ℕ} (i : Fin (r + 1)) (T : MaskSet) (d : Fin 2) : Wire n r :=
  Sum.inr (Sum.inr (Sum.inr (i, T, d)))

private def maskGate (hasPrev : Bool) (checkOrder : Bool) (x : MaskSlots → Color) : Prop :=
  let past := if hasPrev then maskRead (fun c => x (Sum.inr (Sum.inl c))) else ∅
  let current := x (Sum.inr (Sum.inr ()))
  (fun c => x (Sum.inl c)) = maskWrite (insert current past) ∧
    (checkOrder = true → ∀ c, c < current → c ∈ past)

private theorem maskGate_valid (hasPrev checkOrder : Bool) : ∃ x, maskGate hasPrev checkOrder x := by
  let x : MaskSlots → Color := Sum.elim (maskWrite {0}) (fun _ => 0)
  refine ⟨x, ?_⟩
  have empty : maskRead (fun _ => (0 : Color)) = ∅ := by simp [maskRead]
  cases hasPrev <;> simp [maskGate, x, empty]

private def tallyGate (T : MaskSet) (x : TallySlots → Color) : Prop :=
  let p := countRead (fun d => x (Sum.inr (Sum.inl d)))
  let m := maskRead (fun c => x (Sum.inr (Sum.inr c)))
  (fun d => x (Sum.inl d)) = countWrite (bump m T p)

private theorem tallyGate_valid (T : MaskSet) : ∃ x, tallyGate T x := by
  let x : TallySlots → Color := Sum.elim (countWrite 0) (Sum.elim (countWrite 0) (maskWrite ∅))
  refine ⟨x, ?_⟩
  change countWrite 0 = countWrite (bump (maskRead (maskWrite ∅)) T (countRead (countWrite 0)))
  rw [maskRoundTrip, countRoundTrip 0 (by decide)]
  simp [bump, touching]

private theorem maskSlots_small : Fintype.card MaskSlots ≤ scopeBound :=
  (show Fintype.card MaskSlots ≤ 19 by simp [MaskSlots]).trans scope_fits

private theorem tallySlots_small : Fintype.card TallySlots ≤ scopeBound :=
  (show Fintype.card TallySlots ≤ 19 by simp [TallySlots]).trans scope_fits

private theorem tallyCount : Fintype.card AllTallies = 16 := by
  simp [AllTallies, MaskSet, Fintype.card_finset]

private theorem allowedCard (T : MaskSet) : T.card ≤ 3 := by
  simpa using Finset.card_le_univ T

noncomputable def partRule {n r : ℕ} (part : Fin n → Fin r) (i : Fin n) : Clause (Wire n r) scopeBound :=
  let prev := previous part i
  Clause.make maskSlots_small
    (Sum.elim (wirePart i) (Sum.elim (wirePart (prev.getD i)) (fun _ => wireInput i)))
    (maskGate prev.isSome false) (maskGate_valid _ _)

noncomputable def normStart {n r : ℕ} : Clause (Wire n r) scopeBound :=
  Clause.make ((show Fintype.card Color ≤ 19 by simp).trans scope_fits)
    (prefixBit 0) (· = maskWrite ∅) ⟨_, rfl⟩

noncomputable def normRule {n r : ℕ} (i : Fin n) : Clause (Wire n r) scopeBound :=
  Clause.make maskSlots_small
    (Sum.elim (prefixBit i.succ) (Sum.elim (prefixBit i.castSucc) (fun _ => wireInput i)))
    (maskGate true true) (maskGate_valid _ _)

noncomputable def tallyStart {n r : ℕ} : Clause (Wire n r) scopeBound :=
  Clause.make ((show Fintype.card AllTallies ≤ 19 by rw [tallyCount]; decide).trans scope_fits)
    (fun x : AllTallies => tally 0 x.1 x.2) (fun f => ∀ T : MaskSet, f ∘ (T, ·) = countWrite 0)
    ⟨fun p => countWrite 0 p.2, fun _ => rfl⟩

noncomputable def tallyRule {n r : ℕ} (part : Fin n → Fin r)
    (surj : Function.Surjective part) (a : Fin r) (T : MaskSet) : Clause (Wire n r) scopeBound :=
  Clause.make tallySlots_small
    (Sum.elim (tally a.succ T) (Sum.elim (tally a.castSucc T) (wirePart (lastVertex part surj a))))
    (tallyGate T) (tallyGate_valid T)

noncomputable def wholeRule {n r : ℕ} : Clause (Wire n r) scopeBound :=
  Clause.make ((show Fintype.card AllTallies ≤ 19 by rw [tallyCount]; decide).trans scope_fits)
    (fun x : AllTallies => tally (Fin.last r) x.1 x.2)
    (fun f => ∀ T : MaskSet, T.card ≤ countRead (f ∘ (T, ·)))
    ⟨fun p => countWrite 4 p.2, by
      intro T
      change T.card ≤ countRead (countWrite 4)
      rw [countRoundTrip 4 (by decide)]
      exact (allowedCard T).trans (by decide)⟩

noncomputable def aloneRule {n r : ℕ} (part : Fin n → Fin r)
    (surj : Function.Surjective part) (a : Fin r) : Clause (Wire n r) scopeBound :=
  Clause.make ((show Fintype.card (AllTallies ⊕ Color) ≤ 19 by simp [Fintype.card_sum, tallyCount]).trans scope_fits)
    (Sum.elim (fun x : AllTallies => tally (Fin.last r) x.1 x.2) (wirePart (lastVertex part surj a)))
    (fun f => spotValid (fun T => countRead (fun d => f (Sum.inl (T, d)))) (maskRead (f ∘ Sum.inr)))
    ⟨Sum.elim (fun _ => 0) (maskWrite ∅), by
      change spotValid _ (maskRead (maskWrite ∅))
      rw [maskRoundTrip]
      simp [spotValid]⟩

noncomputable def rules {n r : ℕ} (part : Fin n → Fin r)
    (surj : Function.Surjective part) : Rule n r → Clause (Wire n r) scopeBound :=
  Sum.elim (partRule part) (Sum.elim (fun _ => normStart) (Sum.elim normRule
    (Sum.elim (fun _ => tallyStart) (Sum.elim (fun p => tallyRule part surj p.1 p.2)
      (Sum.elim (fun _ => wholeRule) (aloneRule part surj))))))

noncomputable def scheme {n r : ℕ} (part : Fin n → Fin r)
    (surj : Function.Surjective part) : ConstraintSystem (Wire n r) (Rule n r) scopeBound :=
  compile (prefixBit 0 0) (rules part surj)

def output {n r : ℕ} (u : Wire n r → Color) (v : Fin n) : Color := u (wireInput v)

def viewPart {n r : ℕ} (u : Wire n r → Color) (v : Fin n) : Color → Color := u ∘ wirePart v
def viewWord {n r : ℕ} (u : Wire n r → Color) (b : Fin (n + 1)) : Color → Color := u ∘ prefixBit b
def viewCount {n r : ℕ} (u : Wire n r → Color) (b : Fin (r + 1)) (T : MaskSet) : Fin 2 → Color :=
  u ∘ tally b T

structure GoodScans {n r : ℕ} (part : Fin n → Fin r) (surj : Function.Surjective part)
    (u : Wire n r → Color) : Prop where
  localMask (v : Fin n) : viewPart u v = maskWrite (insert (output u v)
    ((previous part v).elim ∅ (maskRead ∘ viewPart u)))
  firstWord : viewWord u 0 = maskWrite ∅
  wordStep (v : Fin n) :
    viewWord u v.succ = maskWrite (insert (output u v) (maskRead (viewWord u v.castSucc))) ∧
      ∀ c, c < output u v → c ∈ maskRead (viewWord u v.castSucc)
  firstTally (T : MaskSet) : viewCount u 0 T = countWrite 0
  tallyStep (a : Fin r) (T : MaskSet) :
    viewCount u a.succ T = countWrite
      (bump (maskRead (viewPart u (lastVertex part surj a))) T (countRead (viewCount u a.castSucc T)))
  whole (T : MaskSet) : T.card ≤ countRead (viewCount u (Fin.last r) T)
  omitted (a : Fin r) : spotValid (fun T => countRead (viewCount u (Fin.last r) T))
    (maskRead (viewPart u (lastVertex part surj a)))

theorem satisfiesScans {n r : ℕ} (part : Fin n → Fin r)
    (surj : Function.Surjective part) (u : Wire n r → Color) :
    Satisfies (scheme part surj) u ↔ GoodScans part surj u := by
  rw [scheme, compiled_satisfies]
  have localEq (v : Fin n) :
      (partRule part v).holds (u ∘ (partRule part v).reads) ↔
        viewPart u v = maskWrite (insert (output u v)
          ((previous part v).elim ∅ (maskRead ∘ viewPart u))) := by
    cases h : previous part v <;>
      simp [partRule, h, Clause.make, maskGate, viewPart, output, Function.comp_def]
  constructor
  · intro h
    refine ⟨fun v => (localEq v).mp (h (.inl v)), h (.inr (.inl ())),
      ?_, h (.inr (.inr (.inr (.inl ())))), ?_, h (.inr (.inr (.inr (.inr (.inr (.inl ())))))), ?_⟩
    · intro v
      have hv := h (.inr (.inr (.inl v)))
      simpa [rules, normRule, Clause.make, maskGate, viewWord, output, Function.comp_def] using hv
    · intro a T
      exact h (.inr (.inr (.inr (.inr (.inl (a, T))))))
    · intro a
      exact h (.inr (.inr (.inr (.inr (.inr (.inr a))))))
  · intro g
    rintro (v | (init | (v | (first | (⟨a, T⟩ | (whole | a))))))
    · exact (localEq v).mpr (g.localMask v)
    · exact g.firstWord
    · simpa [rules, normRule, Clause.make, maskGate, viewWord, output, Function.comp_def] using g.wordStep v
    · exact g.firstTally
    · exact g.tallyStep a T
    · exact g.whole
    · exact g.omitted a

theorem wire_bound (n r : ℕ) (hr : r ≤ n) : Fintype.card (Wire n r) ≤ 23 * (n + 1) := by
  simp only [Wire, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, MaskSet, Fintype.card_finset]
  change n + (n * 3 + ((n + 1) * 3 + (r + 1) * 16)) ≤ _
  omega

theorem rule_bound (n r : ℕ) (hr : r ≤ n) : Fintype.card (Rule n r) ≤ 11 * (n + 1) := by
  simp only [Rule, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, MaskSet, Fintype.card_finset]
  change n + (1 + (n + (1 + (r * 8 + (1 + r))))) ≤ _
  omega

end Pnp69719.Specification

namespace Pnp69719.Specification

open Pnp69719.Multipartite Pnp69719.Scans Pnp69719.ConstraintCore

def assignment {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) : Wire n r → Color
  | Sum.inl i => w i
  | Sum.inr (Sum.inl (i, c)) => maskWrite (usedHere part w i) c
  | Sum.inr (Sum.inr (Sum.inl (b, c))) => maskWrite (wordMask w b) c
  | Sum.inr (Sum.inr (Sum.inr (b, T, d))) => countWrite (countAt (used part w) T b) d

@[simp] theorem output_assignment {n r : ℕ} (part : Fin n → Fin r) (w : Fin n → Color) :
    output (assignment part w) = w := rfl

variable {n r : ℕ} {part : Fin n → Fin r} {surj : Function.Surjective part}
variable {u : Wire n r → Color}

private theorem tally_roundTrip (M : Fin r → MaskSet) (T : MaskSet) (b : Fin (r + 1)) :
    countRead (countWrite (countAt M T b)) = countAt M T b :=
  countRoundTrip _ (Nat.min_le_left _ _)

private theorem prefixBits_correct (g : GoodScans part surj u) (b : Fin (n + 1)) :
    viewWord u b = maskWrite (wordMask (output u) b) := by
  induction b using Fin.induction with
  | zero => simpa [wordMask, prefix_init] using g.firstWord
  | succ i prev =>
    rw [(g.wordStep i).1, prev, maskRoundTrip, wordMask_step]

private theorem partBits_correct (g : GoodScans part surj u) (v : Fin n) :
    viewPart u v = maskWrite (usedHere part (output u) v) := by
  rw [g.localMask v, usedHere_step]
  cases h : previous part v with
  | none => simp
  | some i =>
    have prev := partBits_correct g i
    simpa only [Option.elim_some, Function.comp_apply, prev, maskRoundTrip]
termination_by v.val
decreasing_by exact (previous_some h).1

private theorem tallyBits_correct (g : GoodScans part surj u)
    (T : MaskSet) (b : Fin (r + 1)) :
    viewCount u b T = countWrite (countAt (used part (output u)) T b) := by
  induction b using Fin.induction with
  | zero => simpa only [countAt_init] using g.firstTally T
  | succ a prev =>
    rw [g.tallyStep a T, prev, tally_roundTrip,
      partBits_correct g, maskRoundTrip, last_uses, countAt_step]

private theorem reconstruction (g : GoodScans part surj u) : assignment part (output u) = u := by
  funext p
  rcases p with i | (⟨i, c⟩ | (⟨b, c⟩ | ⟨b, T, d⟩))
  · rfl
  · exact (congrFun (partBits_correct g i) c).symm
  · exact (congrFun (prefixBits_correct g b) c).symm
  · exact (congrFun (tallyBits_correct g T b) d).symm

private theorem tallyMatch (g : GoodScans part surj u) (T : MaskSet) :
    countRead (viewCount u (Fin.last r) T) = totals part (output u) T := by
  rw [tallyBits_correct g, tally_roundTrip, countAt_final]

private theorem decoded (g : GoodScans part surj u) :
    canonical (output u) ∧ matchingCriterion part (output u) := by
  refine ⟨?_, (matchingIffCapped part _).mpr ⟨?_, ?_⟩⟩
  · intro i c h
    have hc := (g.wordStep i).2 c h
    rwa [prefixBits_correct g, maskRoundTrip] at hc
  · intro T
    simpa only [tallyMatch g] using g.whole T
  · intro a
    have ha := g.omitted a
    rwa [partBits_correct g, maskRoundTrip, last_uses, show
      (fun T => countRead (viewCount u (Fin.last r) T)) = totals part (output u) from funext (tallyMatch g)] at ha

private theorem words_build (w : Fin n → Color) (good : canonical w ∧ matchingCriterion part w) :
    GoodScans part surj (assignment part w) := by
  obtain ⟨canonicalW, matchingW⟩ := good
  obtain ⟨wholeW, omittedW⟩ := (matchingIffCapped part w).mp matchingW
  constructor
  · intro v
    change maskWrite (usedHere part w v) = maskWrite
      (insert (w v) ((previous part v).elim ∅ (fun i => maskRead (maskWrite (usedHere part w i)))))
    rw [usedHere_step]
    cases previous part v <;> simp [maskRoundTrip]
  · change maskWrite (wordMask w 0) = maskWrite ∅
    simp [wordMask, prefix_init]
  · intro v
    change maskWrite (wordMask w v.succ) = maskWrite (insert (w v) (maskRead (maskWrite (wordMask w v.castSucc)))) ∧
      ∀ c, c < w v → c ∈ maskRead (maskWrite (wordMask w v.castSucc))
    rw [maskRoundTrip, wordMask_step]
    exact ⟨rfl, canonicalW v⟩
  · intro T
    change countWrite (countAt (used part w) T 0) = countWrite 0
    rw [countAt_init]
  · intro a T
    change countWrite (countAt (used part w) T a.succ) = countWrite
      (bump (maskRead (maskWrite (usedHere part w (lastVertex part surj a)))) T
        (countRead (countWrite (countAt (used part w) T a.castSucc))))
    rw [tally_roundTrip, maskRoundTrip, last_uses, countAt_step]
  · intro T
    change T.card ≤ countRead (countWrite (countAt (used part w) T (Fin.last r)))
    rw [tally_roundTrip, countAt_final]
    exact wholeW T
  · intro a
    change spotValid (fun T => countRead (countWrite (countAt (used part w) T (Fin.last r))))
      (maskRead (maskWrite (usedHere part w (lastVertex part surj a))))
    rw [maskRoundTrip, last_uses]
    have eq : (fun T => countRead (countWrite (countAt (used part w) T (Fin.last r)))) = totals part w := by
      funext T
      rw [tally_roundTrip, countAt_final]
    rw [eq]
    exact omittedW a

def goodWords (part : Fin n → Fin r) (w : Fin n → Color) : Prop :=
  canonical w ∧ minimal part (bad part w)

noncomputable def statesEquiv (many : 4 ≤ r) (part : Fin n → Fin r)
    (surj : Function.Surjective part) :
    {u : Wire n r → Color // Satisfies (scheme part surj) u} ≃ {w : Fin n → Color // goodWords part w} where
  toFun u := by
    refine ⟨output u.val, ?_⟩
    have h := decoded ((satisfiesScans part surj u).mp u.property)
    exact ⟨h.1, (matchingIffMinimal many surj _).mp h.2⟩
  invFun w := ⟨assignment part w.val, (satisfiesScans part surj _).mpr
    (words_build w.val ⟨w.property.1, (matchingIffMinimal many surj _).mpr w.property.2⟩)⟩
  left_inv u := Subtype.ext (reconstruction ((satisfiesScans part surj u).mp u.property))
  right_inv _ := Subtype.ext rfl

end Pnp69719.Specification

namespace Pnp69719.Specification

open Pnp69719.Multipartite Pnp69719.Scans

private def colored {n : ℕ} (w : Fin n → Color) (c : Color) : Finset (Fin n) :=
  Finset.univ.filter (fun v => w v = c)

private theorem colored_nonempty {n : ℕ} {w : Fin n → Color}
    (surj : Function.Surjective w) (c : Color) : (colored w c).Nonempty := by
  obtain ⟨v, hv⟩ := surj c
  exact ⟨v, by simp [colored, hv]⟩

private def firstColor {n : ℕ} (w : Fin n → Color) (surj : Function.Surjective w) (c : Color) :
    Fin n := (colored w c).min' (colored_nonempty surj c)

private theorem firstValue {n : ℕ} (w : Fin n → Color) (surj : Function.Surjective w) (c : Color) :
    w (firstColor w surj c) = c := by
  have h : firstColor w surj c ∈ colored w c := Finset.min'_mem (colored w c) (colored_nonempty surj c)
  exact (Finset.mem_filter.mp h).2

private theorem firstLe {n : ℕ} (w : Fin n → Color) (surj : Function.Surjective w) (v : Fin n) :
    firstColor w surj (w v) ≤ v :=
  Finset.min'_le _ _ (by simp [colored])

theorem canonical_exists {n : ℕ} (w : Fin n → Color) (surj : Function.Surjective w) :
    ∃ z : Fin n → Color, canonical z ∧ ∀ u v, z u = z v ↔ w u = w v := by
  classical
  let first := firstColor w surj
  have injective : Function.Injective first := by
    intro a b eq
    exact (firstValue w surj a).symm.trans ((congrArg w eq).trans (firstValue w surj b))
  let sites := Finset.univ.image first
  have card : sites.card = 3 := by
    simp only [sites, Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fin]
  let siteMap (c : Color) : ↥sites := ⟨first c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
  have siteInj : Function.Injective siteMap := fun _ _ e => injective (congrArg Subtype.val e)
  have siteSurj : Function.Surjective siteMap := by
    rintro ⟨v, hv⟩
    obtain ⟨c, _, eq⟩ := Finset.mem_image.mp hv
    exact ⟨c, Subtype.ext eq⟩
  let rename := (Equiv.ofBijective siteMap ⟨siteInj, siteSurj⟩).trans (sites.orderIsoOfFin card).symm.toEquiv
  have order (a b : Color) : rename a < rename b ↔ first a < first b :=
    (sites.orderIsoOfFin card).symm.lt_iff_lt
  let z := rename ∘ w
  refine ⟨z, ?_, fun _ _ => rename.injective.eq_iff⟩
  intro v c h
  let a := rename.symm c
  have ra : rename a = c := rename.apply_symm_apply c
  have early : first a < first (w v) := (order a (w v)).mp (ra.symm ▸ h)
  have earlier : first a < v := early.trans_le (firstLe w surj v)
  have eq : z (first a) = c := by
    change rename (w (firstColor w surj a)) = c
    rw [firstValue w surj a, ra]
  exact Finset.mem_image.mpr ⟨first a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, earlier⟩, eq⟩

private theorem canonical_equal_at {n : ℕ} {w z : Fin n → Color} (hw : canonical w) (hz : canonical z)
    (same : ∀ a b, w a = w b ↔ z a = z b) (v : Fin n) : w v = z v := by
  rcases lt_trichotomy (w v) (z v) with less | eq | greater
  · obtain ⟨u, hu, eqU⟩ := Finset.mem_image.mp (hz v (w v) less)
    have prev : u.val < v.val := (Finset.mem_filter.mp hu).2
    have recur := canonical_equal_at hw hz same u
    have oldEq : w u = w v := recur.trans eqU
    exact False.elim ((ne_of_lt less) (eqU.symm.trans ((same u v).mp oldEq)))
  · exact eq
  · obtain ⟨u, hu, eqU⟩ := Finset.mem_image.mp (hw v (z v) greater)
    have prev : u.val < v.val := (Finset.mem_filter.mp hu).2
    have recur := canonical_equal_at hw hz same u
    have newEq : z u = z v := recur.symm.trans eqU
    exact False.elim ((ne_of_lt greater) (eqU.symm.trans ((same u v).mpr newEq)))
termination_by v.val
decreasing_by all_goals assumption

theorem canonical_equal {n : ℕ} {w z : Fin n → Color} (hw : canonical w) (hz : canonical z)
    (same : ∀ a b, w a = w b ↔ z a = z b) : w = z :=
  funext (canonical_equal_at hw hz same)

theorem minimal_has_goodWord {n r : ℕ} (many : 4 ≤ r) (part : Fin n → Fin r)
    (onto : Function.Surjective part) {D : Finset (Label part)} (minimalD : minimal part D) :
    ∃ w : Fin n → Color, goodWords part w ∧ bad part w = D := by
  obtain ⟨x, within⟩ := minimalD.1
  have badEq : bad part x = D := Finset.Subset.antisymm within
    (minimalD.2 (bad part x) within ⟨x, Finset.Subset.refl _⟩)
  have least : minimal part (bad part x) := badEq.symm ▸ minimalD
  obtain ⟨triple⟩ := ((matchingIffMinimal many onto x).mpr least).1
  have xSurj : Function.Surjective x := fun c => ⟨triple.site c, triple.originalColor c⟩
  obtain ⟨w, canon, eq⟩ := canonical_exists x xSurj
  have sameBad : bad part w = bad part x := by
    ext e
    exact bad_mem.trans ((eq _ _).trans bad_mem.symm)
  exact ⟨w, ⟨canon, sameBad.symm ▸ least⟩, sameBad.trans badEq⟩

theorem goodWord_injective {n r : ℕ} (many : 4 ≤ r) (part : Fin n → Fin r)
    (onto : Function.Surjective part) {x y : Fin n → Color}
    (hx : goodWords part x) (hy : goodWords part y) (same : bad part x = bad part y) : x = y := by
  have matchX := (matchingIffMinimal many onto x).mpr hx.2
  have rel : bad part y ⊆ bad part x := by rw [same]
  exact canonical_equal hx.1 hy.1 (fun u v => (matchingDeterminesColors matchX rel u v).symm)

end Pnp69719.Specification

namespace Pnp69719.Specification

open Pnp69719.Multipartite Pnp69719.ConstraintCore

variable {n r : ℕ} (part : Fin n → Fin r)

def designated (j : Label part) (side : Fin 2) : Wire n r :=
  wireInput (if side = 0 then j.val.1 else j.val.2)

theorem enables_iff (D : Finset (Label part)) (u : Wire n r → Color) :
    Enables (designated part) D u ↔ bad part (output u) ⊆ D := by
  constructor
  · intro en j hit
    by_contra outside
    exact (en j outside) (by simpa [designated, output] using bad_mem.mp hit)
  · intro sub j outside eq
    exact outside (sub (bad_mem.mpr (by simpa [designated, output] using eq)))

theorem mem_repairs {F : Finset (Label part)} : F ∈ minRepairs part ↔ minimal part F := by
  classical
  simp [minRepairs]

noncomputable def surviving (D : Finset (Label part)) : Finset (Finset (Label part)) :=
  (minRepairs part).filter (fun F => F ⊆ D)

noncomputable def survivingEquiv (many : 4 ≤ r) (surj : Function.Surjective part)
    (D : Finset (Label part)) :
    {w : Fin n → Color // goodWords part w ∧ bad part w ⊆ D} ≃ ↥(surviving part D) := by
  let applyRepair (w : {w : Fin n → Color // goodWords part w ∧ bad part w ⊆ D}) :
      ↥(surviving part D) := ⟨bad part w.val, Finset.mem_filter.mpr
        ⟨(mem_repairs part).mpr w.property.1.2, w.property.2⟩⟩
  refine Equiv.ofBijective applyRepair ⟨?_, ?_⟩
  · intro x y eq
    exact Subtype.ext (goodWord_injective many part surj x.property.1 y.property.1
      (congrArg Subtype.val eq))
  · rintro ⟨D', hD'⟩
    obtain ⟨found, within⟩ := Finset.mem_filter.mp hD'
    obtain ⟨w, good, exactD⟩ := minimal_has_goodWord many part surj ((mem_repairs part).mp found)
    exact ⟨⟨w, good, exactD.symm ▸ within⟩, Subtype.ext exactD⟩

noncomputable def allRepairsEquiv (many : 4 ≤ r) (surj : Function.Surjective part) :
    {w : Fin n → Color // goodWords part w} ≃ ↥(minRepairs part) := by
  have h : surviving part Finset.univ = minRepairs part := by ext F; simp [surviving]
  exact (Equiv.subtypeEquivRight (fun w => by simp)).trans
    ((survivingEquiv part many surj Finset.univ).trans (Equiv.subtypeEquivRight (fun F => by simp [h])))

noncomputable def statesAt (many : 4 ≤ r) (surj : Function.Surjective part)
    (D : Finset (Label part)) :
    {u : Wire n r → Color // Satisfies (scheme part surj) u ∧ Enables (designated part) D u} ≃
      {w : Fin n → Color // goodWords part w ∧ bad part w ⊆ D} where
  toFun u := ⟨output u.val, (statesEquiv many part surj ⟨u.val, u.property.1⟩).property,
    (enables_iff part D u.val).mp u.property.2⟩
  invFun w := ⟨assignment part w.val, ((statesEquiv many part surj).symm ⟨w.val, w.property.1⟩).property,
    (enables_iff part D _).mpr w.property.2⟩
  left_inv u := by
    apply Subtype.ext
    change assignment part (output u.val) = u.val
    exact congrArg (fun v : {u : Wire n r → Color // Satisfies (scheme part surj) u} => v.val)
      ((statesEquiv many part surj).symm_apply_apply ⟨u.val, u.property.1⟩)
  right_inv _ := Subtype.ext rfl

end Pnp69719.Specification

namespace Pnp69719.GraphTransport

open Pnp69719.PaletteProduct

variable {A B : Type}

def proper (G : SimpleGraph A) (F : A → Color) : Prop :=
  ∀ x y, G.Adj x y → F x ≠ F y

theorem permutes (G : SimpleGraph A) (F : A → Color) (p : Equiv.Perm Color) (h : proper G F) :
    proper G (p ∘ F) := fun x y e eq => h x y e (p.injective eq)

theorem injectiveAt (G : SimpleGraph A) (anchor : Color → A)
    (triangle : ∀ a b, a ≠ b → G.Adj (anchor a) (anchor b)) (F : ColorCounting.Base (proper G)) :
    Function.Injective (F.val ∘ anchor) := by
  intro a b same
  by_contra ne
  exact (F.property _ _ (triangle a b ne)) same

theorem cardFilter [Fintype A] (P : A → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.card {x // P x} := by
  calc
    _ = Nat.card (↥(Finset.univ.filter P)) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = _ := Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp))

noncomputable def colorEquiv (e : A ≃ B) {P : (A → Color) → Prop} {Q : (B → Color) → Prop}
    (related : ∀ F, P (F ∘ e) ↔ Q F) : {F // P F} ≃ {F // Q F} where
  toFun F := ⟨F.val ∘ e.symm, (related _).mp (by
    have back : (F.val ∘ e.symm) ∘ e = F.val := funext (fun x => congrArg F.val (e.symm_apply_apply x))
    rw [back]
    exact F.property)⟩
  invFun F := ⟨F.val ∘ e, (related _).mpr F.property⟩
  left_inv F := Subtype.ext (funext (fun x => congrArg F.val (e.symm_apply_apply x)))
  right_inv F := Subtype.ext (funext (fun x => congrArg F.val (e.apply_symm_apply x)))

theorem comapProper (G : SimpleGraph B) (e : A ≃ B) (F : B → Color) :
    proper (G.comap e) (F ∘ e) ↔ proper G F := by
  constructor
  · intro proof x y eXY
    have step : (G.comap e).Adj (e.symm x) (e.symm y) := by
      change G.Adj (e (e.symm x)) (e (e.symm y))
      simpa only [Equiv.apply_symm_apply] using eXY
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using proof _ _ step
  · intro proof x y edge
    exact proof (e x) (e y) edge

theorem core_count [Fintype A] (G : SimpleGraph A) (anchor : Color → A)
    (triangle : ∀ a b, a ≠ b → G.Adj (anchor a) (anchor b)) :
    (ColorCounting.patterns (proper G)).card = Nat.card (ColorCounting.Anchored (proper G) anchor) := by
  let e := Equiv.ofBijective (ColorCounting.anchoredPattern (proper G) anchor)
    (ColorCounting.patternBijective (proper G) anchor (permutes G) (injectiveAt G anchor triangle))
  calc
    _ = Nat.card (↥(ColorCounting.patterns (proper G))) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = _ := Nat.card_congr e.symm

end Pnp69719.GraphTransport

namespace Pnp69719.Specification

open Pnp69719.Multipartite Pnp69719.ConstraintCore Pnp69719.GraphTransport

def undirectedRemoval {X J : Type} (localSite : J × Fin 2 → X) (D : Finset J) : Set (Sym2 X) :=
  {e | ∃ j ∈ D, e = s(localSite (j, 0), localSite (j, 1))}

private theorem releaseComap {A B J : Type} (G : SimpleGraph B) (e : A ≃ B)
    (loc : J × Fin 2 → A) (D : Finset J) :
    (G.comap e).deleteEdges (undirectedRemoval loc D) =
      (G.deleteEdges (undirectedRemoval (e ∘ loc) D)).comap e := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.comap_adj]
  change (G.Adj (e x) (e y) ∧ s(x, y) ∉ undirectedRemoval loc D) ↔
    (G.Adj (e x) (e y) ∧ s(e x, e y) ∉ undirectedRemoval (e ∘ loc) D)
  have same : s(x, y) ∈ undirectedRemoval loc D ↔ s(e x, e y) ∈ undirectedRemoval (e ∘ loc) D := by
    constructor
    · rintro ⟨j, hj, eq⟩
      exact ⟨j, hj, congrArg (Sym2.map e) eq⟩
    · rintro ⟨j, hj, eq⟩
      refine ⟨j, hj, ?_⟩
      have h := congrArg (Sym2.map e.symm) eq
      simpa only [Sym2.map_mk, Function.comp_apply, Equiv.symm_apply_apply] using h
  rw [same]

noncomputable def budget : ℕ := 3 + 27 * 23 + (3 ^ (3 ^ scopeBound)) * 11

private theorem linearBudget (M n W I k : ℕ) (varBound : W ≤ 23 * (n + 1))
    (ruleBound : I ≤ 11 * (n + 1)) (raw : k ≤ 3 + 27 * W + M * I) :
    k ≤ (3 + 27 * 23 + M * 11) * (n + 1) := by
  have a := Nat.mul_le_mul_left 27 varBound
  have b := Nat.mul_le_mul_left M ruleBound
  have c : 3 ≤ 3 * (n + 1) := by omega
  calc
    k ≤ 3 + 27 * W + M * I := raw
    _ ≤ 3 * (n + 1) + 27 * (23 * (n + 1)) + M * (11 * (n + 1)) :=
      Nat.add_le_add (Nat.add_le_add c a) b
    _ = _ := by simp only [Nat.add_mul, Nat.mul_assoc]

theorem buildUpper {n r : ℕ} (many : 4 ≤ r) (part : Fin n → Fin r)
    (surj : Function.Surjective part) :
    ∃ k : ℕ, ∃ G : SimpleGraph (Fin k ⊕ (Label part × Fin 2)),
      k ≤ budget * (n + 1) ∧
      (∀ i j : Label part × Fin 2, G.Adj (Sum.inr i) (Sum.inr j) ↔ i.1 = j.1 ∧ i.2 ≠ j.2) ∧
      (∀ v : Label part × Fin 2, Nat.card (G.neighborSet (Sum.inr v)) = 3) ∧
      (ColorCounting.patterns (proper (G.comap Sum.inl))).card = (minRepairs part).card ∧
      ∀ D : Finset (Label part), Nat.card (ColorCounting.Base
        (proper (G.deleteEdges (undirectedRemoval Sum.inr D)))) = 6 * (surviving part D).card := by
  let S := scheme part surj
  let ep := designated part
  let T := Site S
  let k := Fintype.card T
  let e : Fin k ≃ T := (Fintype.equivFin T).symm
  let j : (Fin k ⊕ (Label part × Fin 2)) ≃ (T ⊕ (Label part × Fin 2)) := Equiv.sumCongr e (Equiv.refl _)
  let G := (fullGraph S ep ∅).comap j
  let L := graph S
  have coreEquality : G.comap Sum.inl = L.comap e := rfl
  have rsize : r ≤ n := by simpa using Fintype.card_le_of_surjective part surj
  refine ⟨k, G, ?_, ?_, ?_, ?_, ?_⟩
  · exact linearBudget (3 ^ (3 ^ scopeBound)) n _ _ k
      (wire_bound n r rsize) (rule_bound n r rsize) (card_sites S)
  · intro a b
    change (a.1 = b.1 ∧ a.2 ≠ b.2 ∧ a.1 ∉ (∅ : Finset (Label part))) ↔ _
    simp
  · intro v
    let iso := SimpleGraph.Iso.comap j (fullGraph S ep ∅)
    have mapsEnd : iso (Sum.inr v) = Sum.inr v := rfl
    calc
      _ = Nat.card _ := Nat.card_congr (SimpleGraph.Iso.mapNeighborSet iso (Sum.inr v))
      _ = 3 := mapsEnd.symm ▸ endNeighborCard S ep v
  · rw [coreEquality]
    let anc (a : Color) : Fin k := e.symm (anchor S a)
    have triangle (a b : Color) (ne : a ≠ b) : (L.comap e).Adj (anc a) (anc b) := by
      change L.Adj (e (e.symm (anchor S a))) (e (e.symm (anchor S b)))
      simp only [Equiv.apply_symm_apply]
      exact Or.inl (Arc.anchors ne)
    have agree (F : T → Color) :
        (proper (L.comap e) (F ∘ e) ∧ ∀ c, (F ∘ e) (anc c) = c) ↔
          Proper S F ∧ Anchored S F := by
      rw [comapProper]
      simp only [anc, Function.comp_apply, Equiv.apply_symm_apply]
      rfl
    let carry := colorEquiv e
      (P := fun F => proper (L.comap e) F ∧ ∀ c, F (anc c) = c)
      (Q := fun F => Proper S F ∧ Anchored S F) agree
    calc
      _ = Nat.card (ColorCounting.Anchored (proper (L.comap e)) anc) := core_count _ _ triangle
      _ = Nat.card _ := Nat.card_congr carry
      _ = Nat.card _ := Nat.card_congr (coreEquiv S).symm
      _ = Nat.card _ := Nat.card_congr (statesEquiv many part surj)
      _ = Nat.card (↥(minRepairs part)) := Nat.card_congr (allRepairsEquiv part many surj)
      _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  · intro D
    let H := fullGraph S ep D
    have exactDelete : G.deleteEdges (undirectedRemoval Sum.inr D) = H.comap j := by
      change ((fullGraph S ep ∅).comap j).deleteEdges (undirectedRemoval Sum.inr D) = _
      rw [releaseComap]
      have eq : undirectedRemoval (j ∘ Sum.inr) D = removed S D := rfl
      rw [eq, dropsSwitches]
    rw [exactDelete]
    let anc (c : Color) : T ⊕ (Label part × Fin 2) := Sum.inl (anchor S c)
    have triangle (a b : Color) (ne : a ≠ b) : H.Adj (anc a) (anc b) :=
      Or.inl (Arc.anchors ne)
    let carry := colorEquiv j (comapProper H j)
    have six : Nat.card (Equiv.Perm Color) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    have mul := ColorCounting.split (proper H) anc (permutes H) (injectiveAt H anc triangle)
    let counts := ((releasedEquiv S ep D).symm.trans (statesAt part many surj D)).trans
      (survivingEquiv part many surj D)
    calc
      _ = Nat.card (ColorCounting.Base (proper H)) := Nat.card_congr carry
      _ = Nat.card (Equiv.Perm Color × ColorCounting.Anchored (proper H) anc) := Nat.card_congr mul
      _ = 6 * Nat.card (ColorCounting.Anchored (proper H) anc) := by rw [Nat.card_prod, six]
      _ = 6 * Nat.card (↥(surviving part D)) := congrArg (6 * ·) (Nat.card_congr counts)
      _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end Pnp69719.Specification


end PEqualNP.Outside.L_meta_69719

open PEqualNP.Outside.L_meta_69719.Pnp69719 PEqualNP.Outside.L_meta_69719.Pnp69719.Multipartite PEqualNP.Outside.L_meta_69719.Pnp69719.Specification PEqualNP.Outside.L_meta_69719.Pnp69719.GraphTransport
open PEqualNP.Outside.L_meta_69719.Pnp61559.ReleasedComponents (Releases after deleted)

set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_meta_69719 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : ℕ, ∀ (r n : ℕ), 4 ≤ r →
  ∀ part : Fin n → Fin r, Function.Surjective part →
    let C := Fin 3
    let V := Fin n
    let J := {p : V × V // p.1 < p.2 ∧ part p.1 ≠ part p.2}
    let bad := fun (w : V → C) => (Finset.univ : Finset J).filter (fun e => w e.val.1 = w e.val.2)
    let accepts := fun (D : Finset J) => ∃ w : V → C, bad w ⊆ D
    let minimal := fun (D : Finset J) => accepts D ∧ ∀ F ⊆ D, accepts F → D ⊆ F
    let mins := (Finset.univ : Finset (Finset J)).filter minimal
    let E := J × Fin 2
    let pat := fun (k : ℕ) (w : Fin k → C) (i j : Fin k) => decide (w i = w j)
    (∃ k : ℕ, ∃ G : SimpleGraph (Fin k ⊕ E),
      let loc := fun v : E => (Sum.inr v : Fin k ⊕ E)
      let remove := fun D : Finset J => G.deleteEdges {a | ∃ j ∈ D, a = s(loc (j,0), loc (j,1))}
      let core := (Finset.univ : Finset (Fin k → C)).filter (fun w =>
        ∀ i j, G.Adj (Sum.inl i) (Sum.inl j) → w i ≠ w j)
      k ≤ K*(n+1) ∧
      (∀ i j : E, G.Adj (loc i) (loc j) ↔ i.1 = j.1 ∧ i.2 ≠ j.2) ∧
      (∀ v : E, G.degree (loc v) = 3) ∧
      (core.image (pat k)).card = mins.card ∧
      ∀ D : Finset J,
        ((Finset.univ : Finset (Fin k ⊕ E → C)).filter (fun w =>
          ∀ i j, (remove D).Adj i j → w i ≠ w j)).card =
            6 * (mins.filter (fun F => F ⊆ D)).card) ∧
    ((∀ a, 4 ≤ ((Finset.univ : Finset V).filter (fun i => part i = a)).card) →
      ∀ (k h : ℕ) (G : SimpleGraph (Fin k ⊕ Fin h)) (edge : J → (Fin k ⊕ Fin h) × (Fin k ⊕ Fin h)),
        let key := fun j => s((edge j).1,(edge j).2)
        Function.Injective key → (∀ j, G.Adj (edge j).1 (edge j).2) →
        (∀ j, ∃ v : Fin h, (edge j).1 = Sum.inr v ∨ (edge j).2 = Sum.inr v) →
        (∀ v : Fin h, G.degree (Sum.inr v) ≤ 3) →
        (∀ D : Finset J,
          let g := G.deleteEdges {f | ∃ e ∈ D, f = key e}
          (∃ z : Fin k ⊕ Fin h → C, ∀ i j, g.Adj i j → z i ≠ z j) ↔ accepts D) →
        let core := (Finset.univ : Finset (Fin k → C)).filter (fun w =>
          ∀ i j, G.Adj (Sum.inl i) (Sum.inl j) → w i ≠ w j)
        mins.card ≤ (core.image (pat k)).card)
 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  refine ⟨budget, ?_⟩
  intro r n many part surj
  have matchBad (w : Fin n → Color) :
      ((Finset.univ : Finset (Label part)).filter (fun j => w j.val.1 = w j.val.2)) =
        bad part w := by
    ext j
    rw [bad_mem]
    simp
  dsimp only
  simp only [matchBad]
  constructor
  · obtain ⟨k, G, size, switches, degrees, core, counts⟩ := buildUpper many part surj
    refine ⟨k, G, size, switches, ?_, ?_, ?_⟩
    · intro v
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      exact degrees v
    · let p (w : Fin k → Color) : Prop := ∀ i j, G.Adj (Sum.inl i) (Sum.inl j) → w i ≠ w j
      let pat (w : Fin k → Color) (i j : Fin k) := decide (w i = w j)
      have same (w : Fin k → Color) : ColorCounting.pattern w = pat w := by
        funext i j
        by_cases h : w i = w j <;> simp [ColorCounting.pattern, pat, h]
      have coreEq : ((Finset.univ.filter p).image pat) = ColorCounting.patterns (proper (G.comap Sum.inl)) := by
        ext result
        rw [Finset.mem_image, ColorCounting.mem_patterns]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, same]
        rfl
      change ((Finset.univ.filter p).image pat).card = (minRepairs part).card
      rw [coreEq]
      exact core
    · intro D
      let remove := G.deleteEdges (undirectedRemoval Sum.inr D)
      rw [cardFilter]
      change Nat.card (ColorCounting.Base (proper remove)) = _
      calc
        _ = 6 * (surviving part D).card := counts D
        _ = _ := congrArg (6 * ·) (congrArg Finset.card (by
          ext F
          simp [surviving, mem_repairs, minimal, accepts]))
  · intro room k h G edge inj existsEdge meets bounded truth
    choose location covers using meets
    let R : Releases (Label part) G := ⟨edge, location, covers, existsEdge, bounded⟩
    have relates (D : Finset (Label part)) :
        (∃ z : Fin k ⊕ Fin h → Color, ∀ i j, (after R D).Adj i j → z i ≠ z j) ↔
          accepts part D := by
      have same : deleted R D = {f | ∃ e ∈ D, f = s((edge e).1, (edge e).2)} := by
        ext f
        constructor <;> rintro ⟨j, hj, eq⟩ <;> exact ⟨j, hj, eq.symm⟩
      unfold after
      rw [same]
      exact truth D
    have room' (a : Fin r) : 4 ≤ (fiber part a).card := by
      have eq : fiber part a = ((Finset.univ : Finset (Fin n)).filter fun i => part i = a) := by
        ext i
        simp [fiber]
      rw [eq]
      exact room a
    exact repairsLower many part room' R relates
