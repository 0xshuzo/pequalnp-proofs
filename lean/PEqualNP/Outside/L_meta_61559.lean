import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61559


namespace Pnp61559.ClosedSets

variable {m : ℕ}

abbrev FunctionOnSets (m : ℕ) := Finset (Fin m) → Bool

def equivalent (f : FunctionOnSets m) (i j : Fin m) : Prop :=
  ∀ A : Finset (Fin m), f (insert i A) = f (insert j A)

private theorem refl (f : FunctionOnSets m) (i : Fin m) : equivalent f i i :=
  fun _ => rfl

private theorem symm {f : FunctionOnSets m} {i j : Fin m} (h : equivalent f i j) :
    equivalent f j i :=
  fun A => (h A).symm

private theorem trans {f : FunctionOnSets m} {i j k : Fin m}
    (ij : equivalent f i j) (jk : equivalent f j k) : equivalent f i k :=
  fun A => (ij A).trans (jk A)

def closed (f : FunctionOnSets m) (A : Finset (Fin m)) : Prop :=
  ∀ i ∈ A, ∀ j, equivalent f i j → j ∈ A

noncomputable def closure (f : FunctionOnSets m) (A : Finset (Fin m)) : Finset (Fin m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun j => ∃ i ∈ A, equivalent f i j

theorem mem_closure {f : FunctionOnSets m} {A : Finset (Fin m)} {j : Fin m} :
    j ∈ closure f A ↔ ∃ i ∈ A, equivalent f i j := by
  simp [closure]

theorem subset_closure (f : FunctionOnSets m) (A : Finset (Fin m)) : A ⊆ closure f A := by
  intro i hi
  exact mem_closure.mpr ⟨i, hi, refl f i⟩

theorem closure_closed (f : FunctionOnSets m) (A : Finset (Fin m)) : closed f (closure f A) := by
  intro i hi j hij
  obtain ⟨a, ha, hai⟩ := mem_closure.mp hi
  exact mem_closure.mpr ⟨a, ha, trans hai hij⟩

private theorem add_equivalent (f : FunctionOnSets m) (A T : Finset (Fin m))
    (related : ∀ j ∈ T, ∃ i ∈ A, equivalent f i j) : f (A ∪ T) = f A := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j rest fresh ih =>
    obtain ⟨i, hi, hij⟩ := related j (Finset.mem_insert_self j rest)
    have ir : i ∈ A ∪ rest := Finset.mem_union_left _ hi
    rw [Finset.union_insert, symm hij (A ∪ rest), Finset.insert_eq_of_mem ir]
    exact ih (fun v hv => related v (Finset.mem_insert_of_mem hv))

theorem closure_value (f : FunctionOnSets m) (A : Finset (Fin m)) :
    f (closure f A) = f A := by
  classical
  have yes := add_equivalent f A (closure f A) (fun _ hj => mem_closure.mp hj)
  rwa [Finset.union_eq_right.mpr (subset_closure f A)] at yes

noncomputable def minimal (f : FunctionOnSets m) : Finset (Finset (Fin m)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Finset (Fin m))).filter (fun A =>
    closed f A ∧ f A = true ∧ ∀ B, closed f B → f B = true → B ⊆ A → B = A)

theorem mem_minimal {f : FunctionOnSets m} {A : Finset (Fin m)} :
    A ∈ minimal f ↔ closed f A ∧ f A = true ∧ ∀ B, closed f B → f B = true → B ⊆ A → B = A := by
  simp [minimal]

theorem exists_minimal (f : FunctionOnSets m) (A : Finset (Fin m))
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
    (D : Finset (Fin m)) :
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

structure Releases (m : ℕ) {k h : ℕ} (G : SimpleGraph (Vertex k h)) where
  ends : Fin m → Vertex k h × Vertex k h
  location : Fin m → Fin h
  endpoint (i) : (ends i).1 = Sum.inr (location i) ∨ (ends i).2 = Sum.inr (location i)
  edge (i) : G.Adj (ends i).1 (ends i).2
  bounded : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ a : Fin h, G.degree (Sum.inr a) ≤ 3

variable {m k h : ℕ} {G : SimpleGraph (Vertex k h)}

def deleted (R : Releases m G) (D : Finset (Fin m)) : Set (Sym2 (Vertex k h)) :=
  { pair | ∃ i ∈ D, s((R.ends i).1, (R.ends i).2) = pair }

def after (R : Releases m G) (D : Finset (Fin m)) : SimpleGraph (Vertex k h) :=
  G.deleteEdges (deleted R D)

def touched (R : Releases m G) (D : Finset (Fin m)) (a : Fin h) : Prop :=
  ∃ i ∈ D, reachable (G.comap (Sum.inr : Fin h → Vertex k h)) a (R.location i)

noncomputable def affected (R : Releases m G) (D : Finset (Fin m)) : Finset (Vertex k h) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (Sum.elim (fun _ => False) (touched R D))

theorem affected_inr (R : Releases m G) (D : Finset (Fin m)) (a : Fin h) :
    Sum.inr a ∈ affected R D ↔ touched R D a := by
  simp [affected]

theorem not_affected_inl (R : Releases m G) (D : Finset (Fin m)) (a : Fin k) :
    Sum.inl a ∉ affected R D := by
  simp [affected]

theorem exteriorAdj (R : Releases m G) (D : Finset (Fin m)) {a b : Vertex k h}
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

theorem extendIffPartial (R : Releases m G) (D : Finset (Fin m)) (core : Fin k → Fin 3) :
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

variable {m k h : ℕ} {G : SimpleGraph (Vertex k h)}

private abbrev Color := Fin 3
private abbrev ReleasedColoring (R : Releases m G) (D : Finset (Fin m)) (x : Vertex k h → Color) : Prop :=
  ∀ a b, (after R D).Adj a b → x a ≠ x b

private theorem hasPartial (R : Releases m G) (D : Finset (Fin m)) :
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
    (truth : ∀ D, f D = true ↔ ∃ x, ReleasedColoring R D x) {i j : Fin m}
    (ij : reachable (G.comap (Sum.inr : Fin h → Vertex k h)) (R.location i) (R.location j)) :
    equivalent f i j := by
  classical
  intro A
  have touch {u v : Fin m} (uv : reachable (G.comap (Sum.inr : Fin h → Vertex k h)) (R.location u) (R.location v))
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

private theorem touchesAlong {R : Releases m G} {D : Finset (Fin m)} {a b : Fin h}
    (ab : reachable (G.comap (Sum.inr : Fin h → Vertex k h)) a b) :
    touched R D a ↔ touched R D b := by
  constructor
  · rintro ⟨i, hi, path⟩
    exact ⟨i, hi, reachableTrans (reachableSymm ab) path⟩
  · rintro ⟨i, hi, path⟩
    exact ⟨i, hi, reachableTrans ab path⟩

private theorem touchIntersection (R : Releases m G) (f : FunctionOnSets m)
    (truth : ∀ D, f D = true ↔ ∃ x, ReleasedColoring R D x)
    {D E : Finset (Fin m)} (closedD : closed f D) {a : Fin h}
    (aD : touched R D a) (aE : touched R E a) : touched R (D ∩ E) a := by
  obtain ⟨i, hi, pi⟩ := aD
  obtain ⟨j, hj, pj⟩ := aE
  have ij := reachableTrans (reachableSymm pi) pj
  have jD := closedD i hi j (interchange R f truth ij)
  exact ⟨j, Finset.mem_inter.mpr ⟨jD, hj⟩, pj⟩

theorem intersectColorings (R : Releases m G) (f : FunctionOnSets m)
    (truth : ∀ D, f D = true ↔ ∃ x, ReleasedColoring R D x)
    {D E : Finset (Fin m)} (closedD : closed f D)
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


namespace Pnp61559.Grouping

open Pnp61559.ClosedSets

variable {m : ℕ} (f : FunctionOnSets m)

def classes : Setoid (Fin m) where
  r := equivalent f
  iseqv := ⟨fun _ => refl f _, fun h => symm h, fun h j => trans h j⟩

abbrev Quot := Quotient (classes f)

private theorem quotientOnto : Function.Surjective (Quotient.mk (classes f)) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ i => exact ⟨i, rfl⟩

noncomputable instance quotientFintype : Fintype (Quot f) := by
  classical
  exact Fintype.ofSurjective _ (quotientOnto f)

noncomputable def classCount : ℕ := Fintype.card (Quot f)

noncomputable def group (i : Fin m) : Fin (classCount f) :=
  (Fintype.equivFin (Quot f)) (Quotient.mk (classes f) i)

theorem groupOnto : Function.Surjective (group f) :=
  (Fintype.equivFin (Quot f)).surjective.comp (quotientOnto f)

theorem sameGroup (i j : Fin m) : group f i = group f j ↔ equivalent f i j := by
  change (Fintype.equivFin (Quot f)) _ = (Fintype.equivFin (Quot f)) _ ↔ _
  rw [(Fintype.equivFin (Quot f)).injective.eq_iff]
  exact ⟨fun eq => Quotient.exact eq, fun h => @Quotient.sound _ (classes f) i j h⟩

theorem classBound : classCount f ≤ m := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective (group f) (groupOnto f)

abbrev Group := Fin (classCount f)

abbrev Fiber (c : Group f) := {i : Fin m // group f i = c}

noncomputable def width (c : Group f) : ℕ := Fintype.card (Fiber f c)

theorem widthPos (c : Group f) : 0 < width f c := by
  obtain ⟨i, hi⟩ := groupOnto f c
  exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩

noncomputable def locate : Fin m ≃ ((c : Group f) × Fin (width f c)) :=
  (Equiv.sigmaFiberEquiv (group f)).symm.trans (Equiv.sigmaCongrRight fun c => Fintype.equivFin (Fiber f c))

theorem locate_group (i : Fin m) : (locate f i).1 = group f i := rfl

theorem widthSum : (∑ c : Group f, width f c) = m := by
  have h := Fintype.card_congr (locate f)
  simpa only [Fintype.card_fin, Fintype.card_sigma] using h.symm

noncomputable def span (c : Group f) : ℕ := width f c * 2

theorem spanPos (c : Group f) : 0 < span f c := by
  have h := widthPos f c
  simp only [span]
  omega

abbrev Aux := (c : Group f) × Fin (span f c)

noncomputable def slot : Fin m × Fin 2 ≃ Aux f :=
  ((locate f).prodCongr (Equiv.refl _)).trans
    ((Equiv.sigmaProdDistrib (fun c => Fin (width f c)) (Fin 2)).trans
      (Equiv.sigmaCongrRight fun _ => finProdFinEquiv))

theorem slot_class (i : Fin m) (s : Fin 2) : (slot f (i, s)).1 = group f i := rfl

theorem slot_position (i : Fin m) (s : Fin 2) :
    (slot f (i, s)).2.val = s.val + 2 * (locate f i).2.val := rfl

noncomputable def pathIndex : Aux f ≃ Fin (m * 2) :=
  finSigmaFinEquiv.trans (finCongr (by simp only [span, ← Finset.sum_mul, widthSum]))

theorem adjacent_index (c : Group f) (i j : Fin (span f c)) (h : i.val + 1 = j.val) :
    (pathIndex f ⟨c, i⟩).val + 1 = (pathIndex f ⟨c, j⟩).val := by
  simp only [pathIndex, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  omega

theorem split_group (i : Fin m) :
    ∃ c : Group f, ∃ a b : Fin (span f c),
      slot f (i, 0) = ⟨c, a⟩ ∧ slot f (i, 1) = ⟨c, b⟩ ∧ a.val + 1 = b.val := by
  let c := (locate f i).1
  let a : Fin (span f c) := finProdFinEquiv ((locate f i).2, 0)
  let b : Fin (span f c) := finProdFinEquiv ((locate f i).2, 1)
  exact ⟨c, a, b, rfl, rfl, by change 0 + 2 * (locate f i).2.val + 1 = 1 + 2 * (locate f i).2.val; omega⟩

end Pnp61559.Grouping


namespace Pnp61559.Threshold

def pattern {n : ℕ} (pivot : Fin (n + 1)) (i : Fin n) : Bool :=
  decide (pivot.val ≤ i.val)

theorem patternInjective (n : ℕ) : Function.Injective (@pattern n) := by
  intro p q same
  apply Fin.ext
  apply Nat.le_antisymm
  · by_contra! greater
    let i : Fin n := ⟨q.val, Nat.lt_of_lt_of_le greater (Nat.le_of_lt_succ p.isLt)⟩
    have truth := congrFun same i
    have absent : ¬ p.val ≤ q.val := Nat.not_le_of_lt greater
    simp [pattern, i, absent] at truth
  · by_contra! greater
    let i : Fin n := ⟨p.val, Nat.lt_of_lt_of_le greater (Nat.le_of_lt_succ q.isLt)⟩
    have truth := congrFun same i
    have absent : ¬ q.val ≤ p.val := Nat.not_le_of_lt greater
    simp [pattern, i, absent] at truth

theorem represents {n : ℕ} (x : Fin n → Bool)
    (ordered : ∀ i j, i.val ≤ j.val → x i = true → x j = true) :
    ∃! p : Fin (n + 1), pattern p = x := by
  classical
  have existsPattern : ∃ p : Fin (n + 1), pattern p = x := by
    let valid (r : ℕ) : Prop := ∃ i : Fin n, i.val = r ∧ x i = true
    by_cases marked : ∃ r, valid r
    · obtain ⟨p, chosen, yes⟩ := Nat.find_spec marked
      let pivot : Fin (n + 1) := ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩
      refine ⟨pivot, ?_⟩
      funext i
      by_cases hi : p.val ≤ i.val
      · simp [pattern, pivot, hi, ordered p i hi yes]
      · have off : x i = false := by
          cases h : x i
          · rfl
          · have min := Nat.find_min' marked (show valid i.val from ⟨i, rfl, h⟩)
            exact False.elim (hi (chosen.trans_le min))
        simp [pattern, pivot, hi, off]
    · refine ⟨Fin.last n, ?_⟩
      funext i
      have off : x i = false := by
        cases h : x i
        · rfl
        · exact False.elim (marked ⟨i.val, i, rfl, h⟩)
      have absent : ¬ n ≤ i.val := Nat.not_le_of_lt i.isLt
      simp [pattern, absent, off]
  obtain ⟨p, hp⟩ := existsPattern
  exact ⟨p, hp, fun q hq => patternInjective n (hq.trans hp.symm)⟩

end Pnp61559.Threshold


namespace Pnp61559.Paths

def alternate (base : Bool) (i : ℕ) : Bool :=
  if i % 2 = 0 then base else !base

private theorem alternateZero (base : Bool) : alternate base 0 = base := rfl

private theorem alternateSucc (base : Bool) (i : ℕ) :
    alternate base (i + 1) = !(alternate base i) := by
  unfold alternate
  have odd : (i + 1) % 2 = 0 ↔ i % 2 ≠ 0 := by omega
  by_cases h : i % 2 = 0
  · have hn : (i + 1) % 2 ≠ 0 := fun h' => (odd.mp h') h
    simp [h, hn]
  · simp [h, odd.mpr h]

private theorem noCut {n : ℕ} (wire : Fin (n + 1) → Bool)
    (rule : ∀ i : Fin n, wire i.succ = !(wire i.castSucc)) :
    ∀ j (hj : j ≤ n), wire ⟨j, Nat.lt_succ_of_le hj⟩ = alternate (wire 0) j := by
  intro j
  induction j with
  | zero =>
    intro hj
    rfl
  | succ j ih =>
    intro hj
    let i : Fin n := ⟨j, by omega⟩
    have next := rule i
    have prev := ih (by omega)
    change wire ⟨j + 1, Nat.lt_succ_of_le hj⟩ = !(wire ⟨j, by omega⟩) at next
    rw [next, prev, alternateSucc]

theorem pathWithCuts {n : ℕ} (cuts : Finset (Fin n)) (a b : Bool) :
    (∃ wire : Fin (n + 1) → Bool,
      wire 0 = a ∧ wire (Fin.last n) = b ∧
      ∀ i : Fin n, i ∉ cuts → wire i.succ = !(wire i.castSucc)) ↔
    cuts.Nonempty ∨ b = alternate a n := by
  classical
  constructor
  · rintro ⟨wire, start, finish, rule⟩
    by_cases h : cuts.Nonempty
    · exact Or.inl h
    · refine Or.inr ?_
      have h0 : cuts = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have along := noCut wire (fun i => rule i (by simp [h0])) n (Nat.le_refl _)
      have lastEq : (⟨n, Nat.lt_succ_of_le (Nat.le_refl n)⟩ : Fin (n + 1)) = Fin.last n := by
        apply Fin.ext
        simp
      rw [lastEq, start] at along
      exact finish.symm.trans along
  · rintro (⟨j, inCuts⟩ | compatible)
    · let wire (i : Fin (n + 1)) := if i.val ≤ j.val then alternate a i.val else alternate b (n - i.val)
      have lastHigh : ¬ n ≤ j.val := Nat.not_le_of_lt j.isLt
      refine ⟨wire, by simp [wire, alternateZero], by simp [wire, lastHigh, alternateZero], ?_⟩
      intro i ni
      have different : i.val ≠ j.val := fun eq => ni (Fin.ext eq ▸ inCuts)
      by_cases low : i.val < j.val
      · have lo0 : i.val ≤ j.val := Nat.le_of_lt low
        have lo1 : i.val + 1 ≤ j.val := by omega
        simp only [wire, Fin.val_succ, Fin.val_castSucc, lo0, lo1, ite_true, alternateSucc]
      · have hi0 : ¬ i.val ≤ j.val := by omega
        have hi1 : ¬ i.val + 1 ≤ j.val := by omega
        have diff : n - i.val = (n - (i.val + 1)) + 1 := by omega
        simp only [wire, Fin.val_succ, Fin.val_castSucc, hi0, hi1, ite_false, diff, alternateSucc,
          Bool.not_not]
    · refine ⟨fun i => alternate a i.val, rfl, compatible.symm, ?_⟩
      intro i _
      exact alternateSucc a i.val

end Pnp61559.Paths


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

namespace Pnp61559.Selection

open Pnp69719.PaletteProduct Pnp69719.ConstraintCore

def bit (b : Bool) : Color := if b then 1 else 0

theorem bit_zero : bit false = 0 := rfl
theorem bit_one : bit true = 1 := rfl

theorem bit_injective : Function.Injective bit := by
  intro x y h
  cases x <;> cases y <;> simp_all [bit]

theorem bit_is_binary (x : Bool) : bit x = 0 ∨ bit x = 1 := by cases x <;> simp [bit]

theorem not_two_to_bit (x : Color) (h : x ≠ 2) : bit (x == 1) = x := by
  fin_cases x <;> first | rfl | exact False.elim (h rfl)

theorem bit_diff {a b : Bool} : bit a ≠ bit b ↔ b = !a := by
  cases a <;> cases b <;> decide

def selector {t : ℕ} (j : Fin t) (i : Fin (t + 1)) : Color :=
  if j.val < i.val then 1 else 0

theorem selector_zero {t : ℕ} (j : Fin t) : selector j 0 = 0 := by simp [selector]
theorem selector_last {t : ℕ} (j : Fin t) : selector j (Fin.last t) = 1 := by simp [selector, j.isLt]

theorem selector_binary {t : ℕ} (j : Fin t) (i : Fin (t + 1)) : selector j i = 0 ∨ selector j i = 1 := by
  unfold selector
  split <;> simp

theorem selector_mono {t : ℕ} (j : Fin t) : Monotone (selector j) := by
  intro a b h
  by_cases bef : j.val < a.val
  · have aft : j.val < b.val := bef.trans_le h
    simp [selector, bef, aft]
  · simp [selector, bef]

theorem selector_chosen {t : ℕ} (j i : Fin t) :
    (selector j i.castSucc = 0 ∧ selector j i.succ = 1) ↔ i = j := by
  simp only [selector, Fin.val_castSucc, Fin.val_succ]
  by_cases before : j.val < i.val <;> by_cases after : j.val < i.val + 1
  · have ne : i ≠ j := fun e => (Nat.ne_of_gt before) (congrArg Fin.val e)
    simp [before, after, ne]
  · omega
  · have eq : i = j := Fin.ext (by omega)
    simp [before, after, eq]
  · have ne : i ≠ j := fun e => after (by rw [e]; omega)
    simp [before, after, ne]

theorem selector_injective (t : ℕ) : Function.Injective (@selector t) := by
  intro j i eq
  have chosen : selector j j.castSucc = 0 ∧ selector j j.succ = 1 := (selector_chosen j j).mpr rfl
  rw [eq] at chosen
  exact (selector_chosen i j).mp chosen

theorem everySelector {t : ℕ} (x : Fin (t + 1) → Color)
    (zero : x 0 = 0) (last : x (Fin.last t) = 1) (order : Monotone x) :
    ∃ j : Fin t, selector j = x := by
  let b (i : Fin (t + 1)) := decide (x i = 1)
  have below (i : Fin (t + 1)) : x i ≤ 1 := by simpa only [last] using order (Fin.le_last i)
  have binary (i : Fin (t + 1)) : x i = 0 ∨ x i = 1 := by
    have h : x i ≠ 2 := fun eq => (show ¬ ((2 : Color) ≤ 1) by decide) (eq ▸ below i)
    simpa only [not_two_to_bit (x i) h] using bit_is_binary (x i == 1)
  have rising (i j : Fin (t + 1)) (le : i.val ≤ j.val) (hi : b i = true) : b j = true := by
    have xi : x i = 1 := of_decide_eq_true hi
    have ge := order (show i ≤ j from le)
    have xj : x j = 1 := le_antisymm (below j) (by simpa only [xi] using ge)
    exact decide_eq_true xj
  obtain ⟨p, hp, _⟩ := Pnp61559.Threshold.represents b rising
  have left := congrFun hp 0
  have right := congrFun hp (Fin.last t)
  have notZero : p ≠ 0 := by simpa [Pnp61559.Threshold.pattern, b, zero] using left
  have positive : 0 < p.val := by
    by_contra h
    exact notZero (Fin.ext (by simpa using Nat.eq_zero_of_not_pos h))
  have bounded : p.val ≤ t := by
    simpa [Pnp61559.Threshold.pattern, b, last] using right
  let j : Fin t := ⟨p.val - 1, by omega⟩
  refine ⟨j, funext fun i => ?_⟩
  have values := congrFun hp i
  have shift : j.val < i.val ↔ p.val ≤ i.val := by
    change p.val - 1 < i.val ↔ p.val ≤ i.val
    omega
  rcases binary i with h | h
  · have no : ¬ p.val ≤ i.val := by simpa [Pnp61559.Threshold.pattern, b, h] using values
    simp [selector, h, (not_congr shift).mpr no]
  · have yes : p.val ≤ i.val := by simpa [Pnp61559.Threshold.pattern, b, h] using values
    simp [selector, h, shift.mpr yes]

variable {c t : ℕ} (required : Fin t → Fin c → Bool)

def hit {c t : ℕ} (required : Fin t → Fin c → Bool) (j : Fin t) (a : Fin c) (i : Fin (t + 1)) : Color :=
  if j.val < i.val ∧ required j a = true then 1 else 0

def update (ask : Bool) (prior before after : Color) : Color :=
  if prior = 1 ∨ (before = 0 ∧ after = 1) ∧ ask = true then 1 else 0

theorem hit_init (j : Fin t) (a : Fin c) : hit required j a 0 = 0 := by simp [hit]

theorem hit_final (j : Fin t) (a : Fin c) : hit required j a (Fin.last t) = bit (required j a) := by
  cases h : required j a <;> simp [hit, bit, h, j.isLt]

theorem hit_step (j : Fin t) (a : Fin c) (i : Fin t) :
    hit required j a i.succ =
      update (required i a) (hit required j a i.castSucc) (selector j i.castSucc) (selector j i.succ) := by
  have previous : hit required j a i.castSucc = 1 ↔ j.val < i.val ∧ required j a = true := by
    by_cases h : j.val < i.val ∧ required j a = true <;> simp [hit, h]
  have formula :
      (j.val < i.val ∧ required j a = true) ∨ (i = j ∧ required i a = true) ↔
        j.val < i.val + 1 ∧ required j a = true := by
    constructor
    · rintro (⟨lt, h⟩ | ⟨rfl, h⟩)
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, h⟩
    · rintro ⟨l, h⟩
      rcases lt_or_eq_of_le (show j.val ≤ i.val by omega) with lt | eq
      · exact Or.inl ⟨lt, h⟩
      · exact Or.inr ⟨Fin.ext eq.symm, Fin.ext eq ▸ h⟩
  simp only [update, selector_chosen, previous, formula]
  rfl

end Pnp61559.Selection

namespace Pnp61559.Selection

open Pnp69719.PaletteProduct Pnp69719.ConstraintCore

abbrev Wire (c t : ℕ) := Fin (t + 1) ⊕ (Fin c × Fin (t + 1))
abbrev Rule (c t : ℕ) := Bool ⊕ (Fin t ⊕ (Fin c ⊕ (Fin c × Fin t)))

def sequence {c t : ℕ} (i : Fin (t + 1)) : Wire c t := Sum.inl i

def mark {c t : ℕ} (a : Fin c) (i : Fin (t + 1)) : Wire c t := Sum.inr (a, i)

def scope {c t : ℕ} : Rule c t → Fin 4 → Wire c t
  | Sum.inl phase => fun _ => sequence (if phase then Fin.last t else 0)
  | Sum.inr (Sum.inl i) => ![sequence i.castSucc, sequence i.succ, sequence 0, sequence 0]
  | Sum.inr (Sum.inr (Sum.inl a)) => fun _ => mark a 0
  | Sum.inr (Sum.inr (Sum.inr (a, i))) =>
    ![mark a i.succ, mark a i.castSucc, sequence i.castSucc, sequence i.succ]

def condition {c t : ℕ} (relevant : Fin t → Fin c → Bool) : Rule c t → (Fin 4 → Color) → Prop
  | Sum.inl phase => fun x => x 0 = bit phase
  | Sum.inr (Sum.inl _) => fun x => x 0 ≤ x 1
  | Sum.inr (Sum.inr (Sum.inl _)) => fun x => x 0 = 0
  | Sum.inr (Sum.inr (Sum.inr (a, i))) => fun x => x 0 = update (relevant i a) (x 1) (x 2) (x 3)

noncomputable def circuit {c t : ℕ} (relevant : Fin t → Fin c → Bool) :
    ConstraintSystem (Wire c t) (Rule c t) 4 where
  scope := scope
  test r x := @decide (condition relevant r x) (Classical.propDecidable _)
  feasible := by
    classical
    rintro (p | (i | (a | ⟨a, i⟩)))
    · exact ⟨fun _ => bit p, decide_eq_true rfl⟩
    · exact ⟨fun _ => 0, decide_eq_true le_rfl⟩
    · exact ⟨fun _ => 0, decide_eq_true rfl⟩
    · refine ⟨fun _ => 0, decide_eq_true ?_⟩
      simp [condition, update]

structure Valid {c t : ℕ} (relevant : Fin t → Fin c → Bool) (u : Wire c t → Color) : Prop where
  starts : u (sequence 0) = 0
  ends : u (sequence (Fin.last t)) = 1
  rises (i : Fin t) : u (sequence i.castSucc) ≤ u (sequence i.succ)
  empty (a : Fin c) : u (mark a 0) = 0
  updates (a : Fin c) (i : Fin t) :
    u (mark a i.succ) = update (relevant i a) (u (mark a i.castSucc))
      (u (sequence i.castSucc)) (u (sequence i.succ))

theorem satisfiesValid {c t : ℕ} (relevant : Fin t → Fin c → Bool) (u : Wire c t → Color) :
    Satisfies (circuit relevant) u ↔ Valid relevant u := by
  have eq (r : Rule c t) : (circuit relevant).test r (u ∘ scope r) = true ↔
      condition relevant r (u ∘ scope r) := by simp [circuit]
  constructor
  · intro h
    exact ⟨(eq _).mp (h (Sum.inl false)), (eq _).mp (h (Sum.inl true)),
      fun i => (eq _).mp (h (Sum.inr (Sum.inl i))),
      fun a => (eq _).mp (h (Sum.inr (Sum.inr (Sum.inl a)))),
      fun a i => (eq _).mp (h (Sum.inr (Sum.inr (Sum.inr (a, i)))))⟩
  · intro h r
    apply (eq r).mpr
    rcases r with p | (i | (a | ⟨a, i⟩))
    · cases p
      · exact h.starts
      · exact h.ends
    · exact h.rises i
    · exact h.empty a
    · exact h.updates a i

def values {c t : ℕ} (relevant : Fin t → Fin c → Bool) (j : Fin t) : Wire c t → Color
  | Sum.inl i => selector j i
  | Sum.inr (a, i) => hit relevant j a i

theorem values_satisfy {c t : ℕ} (relevant : Fin t → Fin c → Bool) (j : Fin t) :
    Satisfies (circuit relevant) (values relevant j) := by
  apply (satisfiesValid relevant _).mpr
  exact ⟨selector_zero j, selector_last j, fun i => selector_mono j (Fin.castSucc_le_succ i),
    hit_init relevant j, hit_step relevant j⟩

theorem from_values {c t : ℕ} (relevant : Fin t → Fin c → Bool)
    (u : Wire c t → Color) (sat : Satisfies (circuit relevant) u) :
    ∃ j, values relevant j = u := by
  have v := (satisfiesValid relevant u).mp sat
  let x := u ∘ (sequence : Fin (t + 1) → Wire c t)
  have mono : Monotone x := Fin.monotone_iff_le_succ.mpr v.rises
  obtain ⟨j, chosen⟩ := everySelector x v.starts v.ends mono
  have scan (a : Fin c) (i : Fin (t + 1)) : hit relevant j a i = u (mark a i) := by
    induction i using Fin.induction with
    | zero => rw [hit_init, v.empty]
    | succ i prev =>
      rw [hit_step, v.updates a i, prev, chosen]
      rfl
  refine ⟨j, funext ?_⟩
  rintro (i | ⟨a, i⟩)
  · exact congrFun chosen i
  · exact scan a i

noncomputable def valueEquiv {c t : ℕ} (relevant : Fin t → Fin c → Bool) :
    Fin t ≃ {u : Wire c t → Color // Satisfies (circuit relevant) u} := by
  refine Equiv.ofBijective (fun j => ⟨values relevant j, values_satisfy relevant j⟩) ⟨?_, ?_⟩
  · intro j i eq
    have h := congrArg Subtype.val eq
    exact selector_injective t (funext (fun q => congrFun h (sequence q)))
  · rintro ⟨u, sat⟩
    obtain ⟨j, eq⟩ := from_values relevant u sat
    exact ⟨j, Subtype.ext eq⟩

theorem values_mark {c t : ℕ} (relevant : Fin t → Fin c → Bool) (j : Fin t) (a : Fin c) :
    values relevant j (mark a (Fin.last t)) = bit (relevant j a) := hit_final relevant j a

theorem wires_count (c t : ℕ) : Fintype.card (Wire c t) = (c + 1) * (t + 1) := by
  simp [Wire, Nat.add_mul, Nat.add_comm]

theorem rules_count (c t : ℕ) : Fintype.card (Rule c t) ≤ 2 * ((c + 1) * (t + 1)) := by
  simp only [Rule, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
  have h : 1 ≤ (c + 1) * (t + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have eq : (c + 1) * (t + 1) = c*t+c+t+1 := by simp [Nat.add_mul, Nat.mul_add, Nat.add_assoc] <;> omega
  omega

end Pnp61559.Selection

namespace Pnp61559.AuxiliaryPaths

open Pnp61559.ClosedSets Pnp61559.Grouping
open Pnp69719.PaletteProduct Pnp69719.ConstraintCore

variable {m : ℕ} (f : FunctionOnSets m) {V I : Type} {a : ℕ} (S : ConstraintSystem V I a)

abbrev Vertex := Site S ⊕ Aux f

def parity (v : Aux f) : Bool := decide (v.2.val % 2 = 1)

def firstAt (v : Aux f) : Prop := v.2.val = 0

def lastAt (v : Aux f) : Prop := v.2.val + 1 = span f v.1

theorem firstSide {v : Aux f} (h : firstAt f v) : parity f v = false := by
  simp [parity, firstAt] at h ⊢
  simp [h]

theorem lastSide {v : Aux f} (h : lastAt f v) : parity f v = true := by
  simp only [parity, decide_eq_true_eq]
  unfold lastAt span at h
  omega

def coreSide : Site S → Bool
  | Sum.inl c => c != 0
  | Sum.inr _ => false

def side : Vertex f S → Bool := Sum.elim (coreSide S) (parity f)

variable (pad : V) (requiredPort : Group f → V)

def black (v : Aux f) : Site S :=
  if parity f v then palette S pad (fun _ => 2) else anchor S 2

def white (c : Group f) : Site S := palette S (requiredPort c) id

def cross (p : Site S) (v : Aux f) : Prop :=
  p = black f S pad v ∨ (firstAt f v ∧ p = anchor S 1) ∨
    (lastAt f v ∧ p = white f S requiredPort v.1)

def adjacent (v w : Aux f) : Prop :=
  v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)

def linked : Vertex f S → Vertex f S → Prop
  | Sum.inl x, Sum.inl y => (graph S).Adj x y
  | Sum.inl x, Sum.inr y => cross f S pad requiredPort x y
  | Sum.inr x, Sum.inl y => cross f S pad requiredPort y x
  | Sum.inr x, Sum.inr y => adjacent f x y

def pathsGraph : SimpleGraph (Vertex f S) where
  Adj := linked f S pad requiredPort
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact (graph S).symm.symm x y h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact (graph S).loopless.irrefl x h
    · rcases h.2 with h | h <;> omega⟩

theorem sideOpposite (p : Vertex f S) (v : Aux f)
    (e : (pathsGraph f S pad requiredPort).Adj p (Sum.inr v)) : side f S p ≠ side f S (Sum.inr v) := by
  rcases p with p | u
  · rcases e with rfl | ⟨first, rfl⟩ | ⟨last, rfl⟩
    · cases hp : parity f v <;> simp [side, black, hp, coreSide, anchor, palette]
    · have h := firstSide f first
      simp [side, coreSide, anchor, h]
    · have h := lastSide f last
      simp [side, coreSide, white, palette, h]
  · have step := e.2
    have two : (u.2.val % 2 = 1) ≠ (v.2.val % 2 = 1) := by
      intro heq
      by_cases yes : u.2.val % 2 = 1 <;> simp_all <;> omega
    change parity f u ≠ parity f v
    intro same
    exact two (propext (decide_eq_decide.mp same))

theorem onlyAdjacent (u v : Aux f) (edge : (pathsGraph f S pad requiredPort).Adj (Sum.inr u) (Sum.inr v)) :
    (pathIndex f u).val + 1 = (pathIndex f v).val ∨
      (pathIndex f v).val + 1 = (pathIndex f u).val := by
  rcases u with ⟨c, i⟩
  rcases v with ⟨d, j⟩
  obtain ⟨dc, h⟩ := edge
  change c = d at dc
  subst d
  rcases h with h | h
  · exact Or.inl (adjacent_index f _ _ _ h)
  · exact Or.inr (adjacent_index f _ _ _ h)

def removed (D : Finset (Fin m)) : Set (Sym2 (Vertex f S)) :=
  {e | ∃ j ∈ D, e = s(Sum.inr (slot f (j, 0)), Sum.inr (slot f (j, 1)))}

def after (D : Finset (Fin m)) : SimpleGraph (Vertex f S) :=
  (pathsGraph f S pad requiredPort).deleteEdges (removed f S D)

theorem afterCore (D : Finset (Fin m)) (x y : Site S) :
    (after f S pad requiredPort D).Adj (Sum.inl x) (Sum.inl y) ↔ (graph S).Adj x y := by
  simp [after, pathsGraph, linked, removed]

theorem afterCross (D : Finset (Fin m)) (x : Site S) (v : Aux f) :
    (after f S pad requiredPort D).Adj (Sum.inl x) (Sum.inr v) ↔ cross f S pad requiredPort x v := by
  simp [after, pathsGraph, linked, removed]

theorem drop_symm (D : Finset (Fin m)) (u v : Aux f) :
    s((Sum.inr u : Vertex f S), Sum.inr v) ∈ removed f S D ↔
      s((Sum.inr v : Vertex f S), Sum.inr u) ∈ removed f S D := by
  rw [Sym2.eq_swap]

theorem release_before (i : Fin m) :
    (pathsGraph f S pad requiredPort).Adj (Sum.inr (slot f (i, 0))) (Sum.inr (slot f (i, 1))) := by
  obtain ⟨c, x, y, hx, hy, adjacent⟩ := split_group f i
  rw [hx, hy]
  exact ⟨rfl, Or.inl adjacent⟩

theorem switches_distinct : Function.Injective
    (fun i : Fin m => s((Sum.inr (slot f (i, 0)) : Vertex f S), Sum.inr (slot f (i, 1)))) := by
  intro i j eq
  rcases Sym2.eq_iff.mp eq with h | h
  · exact congrArg Prod.fst ((slot f).injective (Sum.inr.inj h.1))
  · have bad : (0 : Fin 2) = 1 := congrArg Prod.snd ((slot f).injective (Sum.inr.inj h.1))
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) bad)

theorem neighbors_bound (v : Aux f) :
    Nat.card ((pathsGraph f S pad requiredPort).neighborSet (Sum.inr v)) ≤ 3 := by
  classical
  let N := (pathsGraph f S pad requiredPort).neighborSet (Sum.inr v)
  let lower : Vertex f S := if h : 0 < v.2.val
    then Sum.inr ⟨v.1, ⟨v.2.val - 1, by have vr := v.2.isLt; omega⟩⟩
    else Sum.inl (anchor S 1)
  let upper : Vertex f S := if h : v.2.val + 1 < span f v.1
    then Sum.inr ⟨v.1, ⟨v.2.val + 1, h⟩⟩
    else Sum.inl (white f S requiredPort v.1)
  let third : Vertex f S := Sum.inl (black f S pad v)
  let target : Finset (Vertex f S) := {lower, upper, third}
  have within (x : N) : x.val ∈ target := by
    obtain ⟨(p | u), e⟩ := x
    · rcases e with rfl | ⟨start, rfl⟩ | ⟨finish, rfl⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self third))
      · have notLower : ¬ 0 < v.2.val := by unfold firstAt at start; omega
        have hp : lower = Sum.inl (anchor S 1) := by simp [lower, notLower]
        change Sum.inl (anchor S 1) ∈ target
        rw [← hp]
        exact Finset.mem_insert_self _ _
      · have notUpper : ¬ v.2.val + 1 < span f v.1 := by unfold lastAt at finish; omega
        have hp : upper = Sum.inl (white f S requiredPort v.1) := by simp [upper, notUpper]
        change Sum.inl (white f S requiredPort v.1) ∈ target
        rw [← hp]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rcases v with ⟨c, i⟩
      rcases u with ⟨d, j⟩
      obtain ⟨same, forward | back⟩ := e
      all_goals change c = d at same
      all_goals subst d
      · have h : i.val + 1 < span f c := by
          have hj := j.isLt
          change i.val + 1 = j.val at forward
          omega
        have eq : (⟨i.val + 1, h⟩ : Fin (span f c)) = j := Fin.ext forward
        have which : upper = Sum.inr ⟨c, j⟩ := by simp [upper, h, eq]
        change Sum.inr ⟨c, j⟩ ∈ target
        rw [← which]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have h : 0 < i.val := by
          change j.val + 1 = i.val at back
          omega
        have eq : i.val - 1 = j.val := by
          change j.val + 1 = i.val at back
          omega
        have which : lower = Sum.inr ⟨c, j⟩ := by
          simp only [lower, dif_pos h]
          exact congrArg Sum.inr (congrArg (Sigma.mk c) (Fin.ext eq))
        change Sum.inr ⟨c, j⟩ ∈ target
        rw [← which]
        exact Finset.mem_insert_self _ _
  let embed (x : N) : ↥target := ⟨x.val, within x⟩
  calc
    _ ≤ Nat.card (↥target) := Nat.card_le_card_of_injective embed
      (fun _ _ h => Subtype.ext (congrArg (fun q : ↥target => q.val) h))
    _ = target.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ 3 := Finset.card_le_three

end Pnp61559.AuxiliaryPaths

namespace Pnp61559.AuxiliaryPaths

open Pnp61559.ClosedSets Pnp61559.Grouping
open Pnp69719.PaletteProduct Pnp69719.ConstraintCore

variable {m : ℕ} (f : FunctionOnSets m)

abbrev Step (c : Group f) := Fin (span f c - 1)
abbrev Line (c : Group f) := Fin (span f c - 1 + 1)

noncomputable def localPos (c : Group f) : Line f c ≃ Fin (span f c) :=
  finCongr (Nat.sub_add_cancel (spanPos f c))

noncomputable def node (c : Group f) (i : Line f c) : Aux f := ⟨c, localPos f c i⟩

theorem nodeVal (c : Group f) (i : Line f c) : (node f c i).2.val = i.val := rfl

theorem nodeStart (c : Group f) : firstAt f (node f c 0) := rfl

theorem nodeEnd (c : Group f) : lastAt f (node f c (Fin.last (span f c - 1))) :=
  Nat.sub_add_cancel (spanPos f c)

theorem consecutiveNodes (c : Group f) (a b : Fin (span f c)) (step : a.val + 1 = b.val) :
    ∃ i : Step f c, node f c i.castSucc = ⟨c, a⟩ ∧ node f c i.succ = ⟨c, b⟩ := by
  let i : Step f c := ⟨a.val, by have hb := b.isLt; omega⟩
  exact ⟨i, congrArg (Sigma.mk c) (Fin.ext rfl), congrArg (Sigma.mk c) (Fin.ext step)⟩

theorem nodeFromPos (c : Group f) (i : Fin (span f c)) : node f c ((localPos f c).symm i) = ⟨c, i⟩ :=
  congrArg (Sigma.mk c) ((localPos f c).apply_symm_apply i)

theorem lastIsOdd (c : Group f) : Pnp61559.Paths.alternate false (span f c - 1) = true := by
  have positive := widthPos f c
  have odd : (span f c - 1) % 2 ≠ 0 := by unfold span; omega
  simp [Pnp61559.Paths.alternate, odd]

variable {V I : Type} {a : ℕ} (S : ConstraintSystem V I a)

noncomputable def cuts (D : Finset (Fin m)) (c : Group f) : Finset (Step f c) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter fun i =>
    s((Sum.inr (node f c i.castSucc) : Vertex f S), Sum.inr (node f c i.succ)) ∈ removed f S D

theorem mem_cuts (D : Finset (Fin m)) (c : Group f) (i : Step f c) :
    i ∈ cuts f S D c ↔
      s((Sum.inr (node f c i.castSucc) : Vertex f S), Sum.inr (node f c i.succ)) ∈ removed f S D := by
  simp [cuts]

theorem cuts_iff_class (D : Finset (Fin m)) (c : Group f) :
    (cuts f S D c).Nonempty ↔ ∃ i ∈ D, group f i = c := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj, eq⟩ := (mem_cuts f S D c i).mp hi
    refine ⟨j, hj, ?_⟩
    rcases Sym2.eq_iff.mp eq with h | h
    · exact (slot_class f j 0).symm.trans ((congrArg Sigma.fst (Sum.inr.inj h.1)).symm)
    · exact (slot_class f j 0).symm.trans ((congrArg Sigma.fst (Sum.inr.inj h.2)).symm)
  · rintro ⟨j, hj, cls⟩
    obtain ⟨d, p, q, eqP, eqQ, adjacent⟩ := split_group f j
    have dc : d = c := ((congrArg Sigma.fst eqP).symm.trans (slot_class f j 0)).trans cls
    subst d
    obtain ⟨i, h1, h2⟩ := consecutiveNodes f c p q adjacent
    refine ⟨i, (mem_cuts f S D c i).mpr ⟨j, hj, ?_⟩⟩
    rw [h1, h2, ← eqP, ← eqQ]

theorem path_step (pad : V) (requiredPort : Group f → V)
    (D : Finset (Fin m)) (c : Group f) (i : Step f c) :
    (after f S pad requiredPort D).Adj
      (Sum.inr (node f c i.castSucc)) (Sum.inr (node f c i.succ)) ↔ i ∉ cuts f S D c := by
  rw [after, SimpleGraph.deleteEdges_adj, ← mem_cuts]
  exact and_iff_right (show (pathsGraph f S pad requiredPort).Adj
    (Sum.inr (node f c i.castSucc)) (Sum.inr (node f c i.succ)) from ⟨rfl, Or.inl rfl⟩)

end Pnp61559.AuxiliaryPaths

namespace Pnp61559.AuxiliaryPaths

open Pnp61559.ClosedSets Pnp61559.Grouping
open Pnp69719.PaletteProduct Pnp69719.ConstraintCore
open Pnp61559.Selection (bit bit_injective bit_diff not_two_to_bit)

variable {m : ℕ} (f : FunctionOnSets m) {V I : Type} {a : ℕ} (S : ConstraintSystem V I a)
variable (pad : V) (ports : Group f → V)

def ValidColor (D : Finset (Fin m)) (F : Vertex f S → Color) : Prop :=
  ∀ x y, (after f S pad ports D).Adj x y → F x ≠ F y

private theorem forbiddenColor {core : Site S → Color} (proper : Proper S core)
    (pinned : Anchored S core) (v : Aux f) : core (black f S pad v) = 2 := by
  cases h : parity f v
  · simpa only [black, h, Bool.false_eq_true, if_false] using pinned 2
  · simpa only [black, h, if_true] using paletteValue S proper pinned pad (fun _ => 2)

private theorem leftValue : ∀ k : Color, k ≠ 1 → k ≠ 2 → k = bit false := by decide +kernel

private theorem rightValue : ∀ (r : Bool) (k : Color), k ≠ 2 → k ≠ bit r → k = bit (!r) := by decide +kernel

private theorem bitNotThird (b : Bool) : bit b ≠ 2 := by cases b <;> decide

private theorem comparedPin (b : Bool) : bit (!b) ≠ bit b := by cases b <;> decide

private theorem chooseFromPaths (D : Finset (Fin m)) (core : Site S → Color)
    (good : Proper S core) (pinned : Anchored S core)
    (required : Group f → Bool) (signal : ∀ c, core (white f S ports c) = bit (required c))
    (F : Vertex f S → Color) (proper : ValidColor f S pad ports D F)
    (same : F ∘ Sum.inl = core) :
    ∀ c, required c = true → (cuts f S D c).Nonempty := by
  have inCore (z : Site S) : F (Sum.inl z) = core z := congrFun same z
  have auxNotThird (v : Aux f) : F (Sum.inr v) ≠ 2 := by
    have e := (afterCross f S pad ports D (black f S pad v) v).mpr (Or.inl rfl)
    have h := proper _ _ e
    rw [inCore, forbiddenColor f S pad good pinned] at h
    exact h.symm
  have start (c : Group f) : F (Sum.inr (node f c 0)) = bit false := by
    let v := node f c 0
    have e := (afterCross f S pad ports D (anchor S 1) v).mpr
      (Or.inr (Or.inl ⟨nodeStart f c, rfl⟩))
    have h := proper _ _ e
    rw [inCore, pinned 1] at h
    exact leftValue _ h.symm (auxNotThird v)
  have finish (c : Group f) :
      F (Sum.inr (node f c (Fin.last (span f c - 1)))) = bit (!required c) := by
    let v := node f c (Fin.last (span f c - 1))
    have e := (afterCross f S pad ports D (white f S ports c) v).mpr
      (Or.inr (Or.inr ⟨nodeEnd f c, rfl⟩))
    have h := proper _ _ e
    rw [inCore, signal] at h
    exact rightValue _ _ (auxNotThird v) h.symm
  intro c must
  let wire (i : Line f c) := (F (Sum.inr (node f c i)) == 1)
  have readBack (i : Line f c) : bit (wire i) = F (Sum.inr (node f c i)) :=
    not_two_to_bit _ (auxNotThird _)
  have first : wire 0 = false := bit_injective ((readBack 0).trans (start c))
  have final : wire (Fin.last (span f c - 1)) = !required c :=
    bit_injective ((readBack _).trans (finish c))
  have step (i : Step f c) (kept : i ∉ cuts f S D c) : wire i.succ = !(wire i.castSucc) := by
    apply bit_diff.mp
    rw [readBack, readBack]
    exact proper _ _ ((path_step f S pad ports D c i).mpr kept)
  rcases (Pnp61559.Paths.pathWithCuts (cuts f S D c) false (!required c)).mp
      ⟨wire, first, final, step⟩ with cut | impossible
  · exact cut
  · rw [lastIsOdd f c, must] at impossible
    cases impossible

private theorem fillFromPaths (D : Finset (Fin m)) (core : Site S → Color)
    (good : Proper S core) (pinned : Anchored S core)
    (required : Group f → Bool) (signal : ∀ c, core (white f S ports c) = bit (required c))
    (all : ∀ c, required c = true → (cuts f S D c).Nonempty) :
    ∃ F : Vertex f S → Color, ValidColor f S pad ports D F ∧ F ∘ Sum.inl = core := by
  have per (c : Group f) := Pnp61559.Paths.pathWithCuts (cuts f S D c) false (!required c)
  have options (c : Group f) :
      (cuts f S D c).Nonempty ∨ (!required c) = Pnp61559.Paths.alternate false (span f c - 1) := by
    by_cases yes : required c = true
    · exact Or.inl (all c yes)
    · have off : required c = false := Bool.eq_false_of_not_eq_true yes
      simp [off, lastIsOdd f c]
  choose wire first finish step using fun c => (per c).mpr (options c)
  let aux (v : Aux f) : Color := bit (wire v.1 ((localPos f v.1).symm v.2))
  have atNode (c : Group f) (i : Line f c) : aux (node f c i) = bit (wire c i) := by
    simp [aux, node]
  have auxStart {v : Aux f} (h : firstAt f v) : aux v = bit false := by
    obtain ⟨c, i⟩ := v
    have eq : node f c 0 = ⟨c, i⟩ := congrArg (Sigma.mk c) (Fin.ext h.symm)
    rw [← eq, atNode, first]
  have auxFinish {v : Aux f} (h : lastAt f v) : aux v = bit (!required v.1) := by
    obtain ⟨c, i⟩ := v
    have tail : (span f c - 1) = i.val := by
      change i.val + 1 = span f c at h
      omega
    have eq : node f c (Fin.last (span f c - 1)) = ⟨c, i⟩ := congrArg (Sigma.mk c) (Fin.ext tail)
    rw [← eq, atNode, finish]
    rfl
  have crossGood (p : Site S) (v : Aux f) (h : cross f S pad ports p v) : core p ≠ aux v := by
    rcases h with rfl | ⟨firstHere, rfl⟩ | ⟨lastHere, rfl⟩
    · rw [forbiddenColor f S pad good pinned]
      exact (bitNotThird _).symm
    · rw [pinned 1, auxStart firstHere]
      decide
    · rw [signal, auxFinish lastHere]
      exact (comparedPin _).symm
  have oriented (v w : Aux f) (same : v.1 = w.1) (next : v.2.val + 1 = w.2.val)
      (keep : s((Sum.inr v : Vertex f S), Sum.inr w) ∉ removed f S D) : aux v ≠ aux w := by
    obtain ⟨c, p⟩ := v
    obtain ⟨d, q⟩ := w
    change c = d at same
    subst d
    obtain ⟨i, aEq, bEq⟩ := consecutiveNodes f c p q next
    rw [← aEq, ← bEq] at keep ⊢
    rw [atNode, atNode]
    have kept : i ∉ cuts f S D c := fun h => keep ((mem_cuts f S D c i).mp h)
    exact bit_diff.mpr (step c i kept)
  refine ⟨Sum.elim core aux, ?_, rfl⟩
  rintro (x | x) (y | y) e
  · exact good _ _ ((afterCore f S pad ports D x y).mp e)
  · exact crossGood _ _ ((afterCross f S pad ports D x y).mp e)
  · have flip : (after f S pad ports D).Adj (Sum.inl y) (Sum.inr x) := (after f S pad ports D).symm.symm _ _ e
    exact (crossGood _ _ ((afterCross f S pad ports D y x).mp flip)).symm
  · have exactEdge := SimpleGraph.deleteEdges_adj.mp e
    rcases exactEdge.1.2 with fw | bw
    · exact oriented _ _ exactEdge.1.1 fw exactEdge.2
    · have kept : s((Sum.inr y : Vertex f S), Sum.inr x) ∉ removed f S D :=
        fun h => exactEdge.2 ((drop_symm f S D x y).mpr h)
      exact (oriented _ _ exactEdge.1.1.symm bw kept).symm

theorem extensions_iff (D : Finset (Fin m)) (core : Site S → Color)
    (good : Proper S core) (pinned : Anchored S core)
    (required : Group f → Bool) (signal : ∀ c, core (white f S ports c) = bit (required c)) :
    (∃ F : Vertex f S → Color, ValidColor f S pad ports D F ∧ F ∘ Sum.inl = core) ↔
      ∀ c, required c = true → (cuts f S D c).Nonempty := by
  exact ⟨fun ⟨F, ok, chosen⟩ => chooseFromPaths f S pad ports D core good pinned required signal F ok chosen,
    fillFromPaths f S pad ports D core good pinned required signal⟩

end Pnp61559.AuxiliaryPaths

namespace Pnp69719.ConstraintCore
open Pnp69719.PaletteProduct
variable {V I : Type} {a : ℕ} (S : ConstraintSystem V I a)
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

namespace Pnp61559.Attainment

open Pnp61559.ClosedSets Pnp61559.Grouping Pnp61559.AuxiliaryPaths
open Pnp69719.PaletteProduct Pnp69719.ConstraintCore Pnp69719.GraphTransport

variable {m : ℕ} (f : FunctionOnSets m)

noncomputable def choiceCount : ℕ := (minimal f).card

abbrev Choice := Fin (choiceCount f)

noncomputable def choice : Choice f ≃ ↥(minimal f) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (minimal f))).symm

noncomputable def representative (c : Group f) : Fin m := (groupOnto f c).choose

theorem representative_group (c : Group f) : group f (representative f c) = c :=
  (groupOnto f c).choose_spec

noncomputable def relevant (j : Choice f) (c : Group f) : Bool :=
  decide (representative f c ∈ (choice f j).val)

theorem relevant_iff (j : Choice f) (c : Group f) :
    relevant f j c = true ↔ representative f c ∈ (choice f j).val := by simp [relevant]

private theorem label_relevant (j : Choice f) {i : Fin m} (hi : i ∈ (choice f j).val) :
    relevant f j (group f i) = true := by
  have c : closed f (choice f j).val := (mem_minimal.mp (choice f j).property).1
  apply (relevant_iff f j _).mpr
  exact c i hi _ ((sameGroup f _ _).mp (representative_group f (group f i)).symm)

theorem accepted_choice (mono : ∀ A B, A ⊆ B → f A = true → f B = true) (D : Finset (Fin m)) :
    f D = true ↔ ∃ j : Choice f, ∀ c, relevant f j c = true → ∃ i ∈ D, group f i = c := by
  rw [accepted_iff f mono D]
  constructor
  · rintro ⟨B, hB, good⟩
    let j := (choice f).symm ⟨B, hB⟩
    have eq : (choice f j).val = B := congrArg Subtype.val ((choice f).apply_symm_apply ⟨B, hB⟩)
    refine ⟨j, fun c rc => ?_⟩
    have inB := (relevant_iff f j c).mp rc
    rw [eq] at inB
    obtain ⟨i, hi, related⟩ := good _ inB
    exact ⟨i, hi, ((sameGroup f _ _).mpr related).trans (representative_group f c)⟩
  · rintro ⟨j, witnessed⟩
    refine ⟨(choice f j).val, (choice f j).property, fun i hi => ?_⟩
    obtain ⟨d, hd, same⟩ := witnessed (group f i) (label_relevant f j hi)
    exact ⟨d, hd, (sameGroup f _ _).mp same⟩

noncomputable def diagram := Selection.circuit (relevant f)

noncomputable def pad : Selection.Wire (classCount f) (choiceCount f) := Selection.sequence 0

noncomputable def targetPort (c : Group f) : Selection.Wire (classCount f) (choiceCount f) :=
  Selection.mark c (Fin.last (choiceCount f))

noncomputable def construction := pathsGraph f (diagram f) (pad f) (targetPort f)

private theorem codedSignal (j : Choice f) (c : Group f) :
    encode (diagram f) (Selection.values (relevant f) j) (Selection.values_satisfy (relevant f) j)
      (white f (diagram f) (targetPort f) c) = Selection.bit (relevant f j c) :=
  Selection.values_mark (relevant f) j c

theorem realizes (mono : ∀ A B, A ⊆ B → f A = true → f B = true) (D : Finset (Fin m)) :
    f D = true ↔ ∃ F, ValidColor f (diagram f) (pad f) (targetPort f) D F := by
  let S := diagram f
  let G := after f S (pad f) (targetPort f) D
  let anc (c : Color) : Vertex f S := Sum.inl (anchor S c)
  have triangle (a b : Color) (ne : a ≠ b) : G.Adj (anc a) (anc b) :=
    (afterCore f S (pad f) (targetPort f) D _ _).mpr (Or.inl (Arc.anchors ne))
  rw [accepted_choice f mono D]
  constructor
  · rintro ⟨j, req⟩
    let word := Selection.values (relevant f) j
    have sat : Satisfies S word := Selection.values_satisfy (relevant f) j
    let core := encode S word sat
    have good : Proper S core := encodeProper S word sat
    have pins : Anchored S core := encodeAnchored S word sat
    have signal (c : Group f) : core (white f S (targetPort f) c) = Selection.bit (relevant f j c) :=
      codedSignal f j c
    have ready (c : Group f) (r : relevant f j c = true) : (cuts f S D c).Nonempty :=
      (cuts_iff_class f S D c).mpr (req c r)
    obtain ⟨F, yes, _⟩ := (extensions_iff f S (pad f) (targetPort f) D
      core good pins (relevant f j) signal).mpr ready
    exact ⟨F, yes⟩
  · rintro ⟨F, hF⟩
    let normal := Pnp69719.ColorCounting.normalized (proper G) anc (permutes G)
      (injectiveAt G anc triangle) ⟨F, hF⟩
    let core (x : Site S) := normal.val (Sum.inl x)
    have good : Proper S core := fun a b e =>
      normal.property.1 _ _ ((afterCore f S (pad f) (targetPort f) D a b).mpr e)
    have pins : Anchored S core := normal.property.2
    obtain ⟨sat, eq⟩ := encodeDecode S good pins
    obtain ⟨j, same⟩ := Selection.from_values (relevant f) (decode S core) sat
    have signal (c : Group f) : core (white f S (targetPort f) c) = Selection.bit (relevant f j c) := by
      unfold white
      rw [paletteValue S good pins, ← same]
      exact codedSignal f j c
    have still := (extensions_iff f S (pad f) (targetPort f) D
      core good pins (relevant f j) signal).mp ⟨normal.val, normal.property.1, rfl⟩
    exact ⟨j, fun c r => (cuts_iff_class f S D c).mp (still c r)⟩

noncomputable def anchoredEquiv :
    {u : Selection.Wire (classCount f) (choiceCount f) → Color // Satisfies (diagram f) u} ≃
      {z : Site (diagram f) → Color // Proper (diagram f) z ∧ Anchored (diagram f) z} where
  toFun u := ⟨encode (diagram f) u.val u.property, encodeProper _ _ _, encodeAnchored _ _ _⟩
  invFun z := ⟨decode (diagram f) z.val, (encodeDecode _ z.property.1 z.property.2).choose⟩
  left_inv _ := Subtype.ext rfl
  right_inv z := Subtype.ext ((encodeDecode _ z.property.1 z.property.2).choose_spec)

theorem exact_anchored_count :
    Nat.card {z : Site (diagram f) → Color // Proper (diagram f) z ∧ Anchored (diagram f) z} =
      choiceCount f := by
  calc
    _ = Nat.card _ := Nat.card_congr (anchoredEquiv f).symm
    _ = Nat.card (Choice f) := Nat.card_congr (Selection.valueEquiv (relevant f)).symm
    _ = _ := by simp

def sizeConstant : ℕ := 3 + 27 + 2 * (3 ^ (3 ^ 4))

private theorem numeric_size (A W R k : ℕ) (hA : 1 ≤ A) (hW : W ≤ A) (hR : R ≤ 2 * A)
    (kBound : k ≤ 3 + 27*W + (3 ^ (3 ^ 4))*R) : k ≤ sizeConstant * A := by
  have c : 3 ≤ 3 * A := by omega
  have w := Nat.mul_le_mul_left 27 hW
  have r := Nat.mul_le_mul_left (3 ^ (3 ^ 4)) hR
  calc
    k ≤ 3 + 27*W + (3 ^ (3 ^ 4))*R := kBound
    _ ≤ 3*A + 27*A + (3 ^ (3 ^ 4))*(2*A) := Nat.add_le_add (Nat.add_le_add c w) r
    _ = _ := by simp only [sizeConstant, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (3 ^ (3 ^ 4))]

theorem core_size :
    Fintype.card (Site (diagram f)) ≤ sizeConstant * (m + 1) * (choiceCount f + 1) := by
  rw [Nat.mul_assoc]
  have h : (classCount f + 1) * (choiceCount f + 1) ≤ (m + 1) * (choiceCount f + 1) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (classBound f) 1)
  have positive : 1 ≤ (m + 1) * (choiceCount f + 1) :=
    Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  refine numeric_size ((m + 1) * (choiceCount f + 1)) _ _ _ positive ?_ ?_ (card_sites (diagram f))
  · rw [Selection.wires_count]
    exact h
  · exact (Selection.rules_count _ _).trans (Nat.mul_le_mul_left 2 h)

end Pnp61559.Attainment

namespace Pnp61559.Attainment

open Pnp61559.ClosedSets Pnp61559.Grouping
open Pnp69719 Pnp69719.PaletteProduct Pnp69719.ConstraintCore Pnp69719.GraphTransport

def key {m k h : ℕ} (p : Fin m × Fin 2 → Fin h) (i : Fin m) : Sym2 (Fin k ⊕ Fin h) :=
  s(Sum.inr (p (i, 0)), Sum.inr (p (i, 1)))

def indexedRemoved {m k h : ℕ} (p : Fin m × Fin 2 → Fin h) (D : Finset (Fin m)) :
    Set (Sym2 (Fin k ⊕ Fin h)) := {e | ∃ i ∈ D, key p i = e}

structure Result {m : ℕ} (f : FunctionOnSets m) where
  k : ℕ
  h : ℕ
  graph : SimpleGraph (Fin k ⊕ Fin h)
  p : Fin m × Fin 2 → Fin h
  side : Fin k ⊕ Fin h → Bool
  keysDistinct : Function.Injective (key (k := k) p)
  releaseEdge : ∀ i, graph.Adj (Sum.inr (p (i, 0))) (Sum.inr (p (i, 1)))
  degreeBound : ∀ v, Nat.card (graph.neighborSet (Sum.inr v)) ≤ 3
  correct : ∀ D, f D = true ↔ ∃ F, proper (graph.deleteEdges (indexedRemoved p D)) F
  coreCount : (Pnp69719.ColorCounting.patterns (proper (graph.comap Sum.inl))).card = choiceCount f
  pinsDistinct : Function.Injective p
  coreBound : k ≤ sizeConstant * (m + 1) * (choiceCount f + 1)
  auxBound : h ≤ 3*m
  sideOpposite : ∀ v (u : Fin h), graph.Adj v (Sum.inr u) → side v ≠ side (Sum.inr u)
  pathOrder : ∀ i j : Fin h, graph.Adj (Sum.inr i) (Sum.inr j) → i.val+1 = j.val ∨ j.val+1 = i.val

noncomputable def construct {m : ℕ} (f : FunctionOnSets m)
    (mono : ∀ A B, A ⊆ B → f A = true → f B = true) : Result f := by
  let S := diagram f
  let T := Site S
  let k := Fintype.card T
  let h := m * 2
  let e : Fin k ≃ T := (Fintype.equivFin T).symm
  let q : Fin h ≃ Aux f := (pathIndex f).symm
  let map := Equiv.sumCongr e q
  let H := construction f
  let G := H.comap map
  let p := pathIndex f ∘ slot f
  let side := AuxiliaryPaths.side f S ∘ map
  have end_eq (v : Fin m × Fin 2) : map (Sum.inr (p v)) = Sum.inr (slot f v) := by
    change Sum.inr ((pathIndex f).symm ((pathIndex f) (slot f v))) = _
    rw [Equiv.symm_apply_apply]
  have keys (i : Fin m) :
      Sym2.map map (key (k := k) p i) =
        s((Sum.inr (slot f (i, 0)) : AuxiliaryPaths.Vertex f S), Sum.inr (slot f (i, 1))) := by
    simp only [key, Sym2.map_mk, end_eq] <;> rfl
  refine ⟨k, h, G, p, side, ?_, ?_, ?_, ?_, ?_, (pathIndex f).injective.comp (slot f).injective,
    core_size f, by change m * 2 ≤ 3 * m; omega, ?_, ?_⟩
  · intro i j eq
    have mapped := congrArg (Sym2.map map) eq
    rw [keys, keys] at mapped
    exact AuxiliaryPaths.switches_distinct f S mapped
  · intro i
    change H.Adj (map (Sum.inr (p (i, 0)))) (map (Sum.inr (p (i, 1))))
    rw [end_eq, end_eq]
    exact AuxiliaryPaths.release_before f S (pad f) (targetPort f) i
  · intro v
    let iso := SimpleGraph.Iso.comap map H
    rw [Nat.card_congr (SimpleGraph.Iso.mapNeighborSet iso (Sum.inr v))]
    exact AuxiliaryPaths.neighbors_bound f S (pad f) (targetPort f) (q v)
  · intro D
    let after := AuxiliaryPaths.after f S (pad f) (targetPort f) D
    have sameGraph : G.deleteEdges (indexedRemoved p D) = after.comap map := by
      ext u v
      simp only [G, after, AuxiliaryPaths.after, SimpleGraph.deleteEdges_adj, SimpleGraph.comap_adj]
      change (H.Adj (map u) (map v) ∧ s(u, v) ∉ indexedRemoved p D) ↔
        (H.Adj (map u) (map v) ∧ s(map u, map v) ∉ AuxiliaryPaths.removed f S D)
      have removed_iff : s(u, v) ∈ indexedRemoved p D ↔ s(map u, map v) ∈ AuxiliaryPaths.removed f S D := by
        constructor
        · rintro ⟨i, hi, eq⟩
          have mapped := congrArg (Sym2.map map) eq.symm
          rw [keys, Sym2.map_mk] at mapped
          exact ⟨i, hi, mapped⟩
        · rintro ⟨i, hi, eq⟩
          have undo : Sym2.map map.symm (Sym2.map map (key (k := k) p i)) =
              Sym2.map map.symm s(map u, map v) := congrArg (Sym2.map map.symm) ((keys i).trans eq.symm)
          simp only [key, Sym2.map_mk, Equiv.symm_apply_apply] at undo
          exact ⟨i, hi, undo⟩
      rw [removed_iff]
    rw [sameGraph, realizes f mono D]
    let tr := colorEquiv map (comapProper after map)
    exact ⟨fun ⟨F, prop⟩ => ⟨(tr.symm ⟨F, prop⟩).val, (tr.symm ⟨F, prop⟩).property⟩,
      fun ⟨F, prop⟩ => ⟨(tr ⟨F, prop⟩).val, (tr ⟨F, prop⟩).property⟩⟩
  · have coreEq : G.comap Sum.inl = (ConstraintCore.graph S).comap e := rfl
    rw [coreEq]
    let root (c : Color) := e.symm (anchor S c)
    have triangle (a b : Color) (ne : a ≠ b) : ((ConstraintCore.graph S).comap e).Adj (root a) (root b) := by
      change (ConstraintCore.graph S).Adj (e (e.symm (anchor S a))) (e (e.symm (anchor S b)))
      simp only [Equiv.apply_symm_apply]
      exact Or.inl (Arc.anchors ne)
    have relate (z : T → Color) :
        (proper ((ConstraintCore.graph S).comap e) (z ∘ e) ∧ ∀ c, (z ∘ e) (root c) = c) ↔
          Proper S z ∧ Anchored S z := by
      rw [comapProper]
      simp only [root, Function.comp_apply, Equiv.apply_symm_apply]
      rfl
    let transport := colorEquiv e
      (P := fun z => proper ((ConstraintCore.graph S).comap e) z ∧ ∀ c, z (root c) = c)
      (Q := fun z => Proper S z ∧ Anchored S z) relate
    calc
      _ = Nat.card _ := core_count _ _ triangle
      _ = Nat.card _ := Nat.card_congr transport
      _ = _ := exact_anchored_count f
  · intro v u edge
    exact AuxiliaryPaths.sideOpposite f S (pad f) (targetPort f) (map v) (q u) edge
  · intro i j edge
    have order := AuxiliaryPaths.onlyAdjacent f S (pad f) (targetPort f) (q i) (q j) edge
    simpa only [q, Equiv.apply_symm_apply] using order

end Pnp61559.Attainment

end PEqualNP.Outside.L_meta_61559

namespace PEqualNP.Outside.L_meta_61559

private theorem classicalInsert {m : ℕ} (i : Fin m) (D : Finset (Fin m)) :
    @insert (Fin m) (Finset (Fin m))
      (@Finset.instInsert (Fin m) (fun a b => Classical.propDecidable (a = b))) i D = insert i D := by
  ext j
  simp only [Finset.mem_insert]

end PEqualNP.Outside.L_meta_61559

open PEqualNP.Outside.L_meta_61559 (classicalInsert)
open PEqualNP.Outside.L_meta_61559.Pnp61559.ClosedSets
open PEqualNP.Outside.L_meta_61559.Pnp61559.ReleasedComponents
open PEqualNP.Outside.L_meta_61559.Pnp61559.Attainment
open PEqualNP.Outside.L_meta_61559.Pnp69719
open PEqualNP.Outside.L_meta_61559.Pnp69719.GraphTransport

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_meta_61559 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : ℕ, ∀ (m : ℕ) (f : Finset (Fin m) → Bool),
  (∀ A B, A ⊆ B → f A = true → f B = true) →
  let same := fun i j : Fin m => ∀ D : Finset (Fin m), f (insert i D) = f (insert j D)
  let closed := fun A : Finset (Fin m) => ∀ i ∈ A, ∀ j, same i j → j ∈ A
  let mins := (Finset.univ : Finset (Finset (Fin m))).filter (fun A =>
    closed A ∧ f A = true ∧ ∀ B, closed B → f B = true → B ⊆ A → B = A)
  let cost := fun (k h : ℕ) (G : SimpleGraph (Fin k ⊕ Fin h)) =>
    let colors := (Finset.univ : Finset (Fin k → Fin 3)).filter (fun x =>
      ∀ i j, G.Adj (Sum.inl i) (Sum.inl j) → x i ≠ x j)
    (colors.image (fun x i j => decide (x i = x j))).card
  let fits := fun (k h : ℕ) (G : SimpleGraph (Fin k ⊕ Fin h))
      (e : Fin m → (Fin k ⊕ Fin h) × (Fin k ⊕ Fin h)) =>
    let key := fun i => s((e i).1, (e i).2)
    Function.Injective key ∧ (∀ i, G.Adj (e i).1 (e i).2) ∧
    (∀ i, ∃ v : Fin h, (e i).1 = Sum.inr v ∨ (e i).2 = Sum.inr v) ∧
    (∀ v : Fin h, G.degree (Sum.inr v) ≤ 3) ∧
    ∀ D : Finset (Fin m),
      let g := G.deleteEdges {a | ∃ i ∈ D, key i = a}
      f D = true ↔ ∃ x : Fin k ⊕ Fin h → Fin 3, ∀ i j, g.Adj i j → x i ≠ x j
  (∀ k h G e, fits k h G e → mins.card ≤ cost k h G) ∧
  ∃ k h : ℕ, ∃ (G : SimpleGraph (Fin k ⊕ Fin h)) (p : Fin m × Fin 2 → Fin h)
      (side : Fin k ⊕ Fin h → Bool),
    let e := fun i : Fin m => ((Sum.inr (p (i,0)) : Fin k ⊕ Fin h), (Sum.inr (p (i,1)) : Fin k ⊕ Fin h))
    fits k h G e ∧ cost k h G = mins.card ∧ Function.Injective p ∧
    k ≤ K*(m+1)*(mins.card+1) ∧ h ≤ 3*m ∧
    (∀ v (u : Fin h), G.Adj v (Sum.inr u) → side v ≠ side (Sum.inr u)) ∧
    ∀ i j : Fin h, G.Adj (Sum.inr i) (Sum.inr j) → i.val+1 = j.val ∨ j.val+1 = i.val
 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  refine ⟨sizeConstant, ?_⟩
  intro m f mono
  have sameMin : ((Finset.univ : Finset (Finset (Fin m))).filter (fun A =>
      (∀ i ∈ A, ∀ j, (∀ D : Finset (Fin m), f (insert i D) = f (insert j D)) → j ∈ A) ∧
      f A = true ∧ ∀ B,
        (∀ i ∈ B, ∀ j, (∀ D : Finset (Fin m), f (insert i D) = f (insert j D)) → j ∈ B) →
        f B = true → B ⊆ A → B = A)) = minimal f := by
    ext A
    rw [mem_minimal]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, closed, equivalent, classicalInsert] <;> rfl
  dsimp only
  simp only [sameMin]
  constructor
  · intro k h G e model
    obtain ⟨distinct, edges, touches, degrees, truth⟩ := model
    choose location near using touches
    let R : Releases m G := ⟨e, location, near, edges, degrees⟩
    have fit (D : Finset (Fin m)) :
        f D = true ↔ ∃ w : Fin k ⊕ Fin h → Fin 3, ∀ x y, (after R D).Adj x y → w x ≠ w y := by
      exact truth D
    exact orbitLower R f fit
  · obtain ⟨k, h, G, release, side, keys, edges, degrees, correct, count, injection,
      size, auxSize, bipartite, ordered⟩ := construct f mono
    refine ⟨k, h, G, release, side, ?_, ?_, injection, size, auxSize, bipartite, ordered⟩
    · refine ⟨keys, edges, fun i => ⟨release (i, 0), Or.inl rfl⟩, ?_, correct⟩
      intro v
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
      exact degrees v
    · let p (z : Fin k → Fin 3) : Prop := ∀ i j, G.Adj (Sum.inl i) (Sum.inl j) → z i ≠ z j
      let pat (z : Fin k → Fin 3) (i j : Fin k) := decide (z i = z j)
      have patEq (z : Fin k → Fin 3) : ColorCounting.pattern z = pat z := by
        funext i j
        by_cases h : z i = z j <;> simp [ColorCounting.pattern, pat, h]
      have same : ((Finset.univ.filter p).image pat) = ColorCounting.patterns (proper (G.comap Sum.inl)) := by
        ext result
        rw [Finset.mem_image, ColorCounting.mem_patterns]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, patEq]
        rfl
      change ((Finset.univ.filter p).image pat).card = choiceCount f
      rw [same]
      exact count
