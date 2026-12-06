import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3329_aux

open Finset
open scoped BigOperators Classical

abbrev P (d s : Nat) := Fin (3*d+s)
abbrev V (d s h : Nat) := P d s ⊕ Fin h
abbrev Graph (d s h : Nat) := SimpleGraph (V d s h)
abbrev Col (d s h : Nat) := V d s h → Fin 3

def Proper {d s h} (G : Graph d s h) (c : Col d s h) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

def Correct {d s h} (G : Graph d s h) : Prop :=
  ∀ S : Finset (P d s), S.card ≤ 2*d+s ↔
    ∃ (c : Col d s h) (a : Fin 3), Proper G c ∧ ∀ i ∈ S, c (.inl i) ≠ a

noncomputable def fiber {d s h} (c : Col d s h) (a : Fin 3) : Finset (P d s) :=
  univ.filter fun i => c (.inl i) = a

noncomputable def ports {d s h} (G : Graph d s h) (x : Fin h) : Finset (P d s) :=
  univ.filter fun i => G.Adj (.inr x) (.inl i)

noncomputable def helpers {d s h} (G : Graph d s h) (i : P d s) : Finset (Fin h) :=
  univ.filter fun x => i ∈ ports G x

noncomputable def neighbors {d s h} (G : Graph d s h) (v : V d s h) : Finset (V d s h) :=
  univ.filter (G.Adj v)

def Cap {d s h} (G : Graph d s h) : Prop :=
  ∀ v, (neighbors G v).card + (if ∃ i : P d s, v = .inl i then 1 else 0) ≤ 4

@[simp] theorem mem_ports {d s h} {G : Graph d s h} {x i} :
    i ∈ ports G x ↔ G.Adj (.inr x) (.inl i) := by simp [ports]

@[simp] theorem mem_helpers {d s h} {G : Graph d s h} {i x} :
    x ∈ helpers G i ↔ i ∈ ports G x := by simp [helpers]

theorem fiber_lower {d s h} {G : Graph d s h} (correct : Correct G)
    {c : Col d s h} (hc : Proper G c) (a : Fin 3) : d ≤ (fiber c a).card := by
  have bound := (correct (fiber c a)ᶜ).2 ⟨c,a,hc,by simp [fiber]⟩
  rw [Finset.card_compl] at bound
  simp only [P, Fintype.card_fin] at bound
  have := card_le_univ (fiber c a)
  simp only [P, Fintype.card_fin] at this
  omega

theorem fiber_total {d s h} (c : Col d s h) :
    (∑ a : Fin 3, (fiber c a).card) = 3*d+s := by
  have total := Finset.sum_card_fiberwise_eq_card_filter
    (univ : Finset (P d s)) (univ : Finset (Fin 3)) (fun i => c (.inl i))
  simpa [fiber, P] using total

theorem realize {d s h} {G : Graph d s h} (correct : Correct G)
    (A : Finset (P d s)) (hA : A.card = d) :
    ∃ (c : Col d s h) (a : Fin 3), Proper G c ∧ fiber c a = A := by
  have size : Aᶜ.card ≤ 2*d+s := by simp [Finset.card_compl, P, hA]; omega
  obtain ⟨c,a,hc,avoid⟩ := (correct Aᶜ).1 size
  refine ⟨c,a,hc,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    by_contra hn
    exact avoid i (mem_compl.mpr hn) (by simpa [fiber] using hi)
  · rw [hA]
    exact fiber_lower correct hc a

theorem indepPorts {d s h} {G : Graph d s h} (hd : 2 ≤ d) (correct : Correct G)
    (i j : P d s) : ¬ G.Adj (.inl i) (.inl j) := by
  have small : ({i,j} : Finset (P d s)).card ≤ d :=
    (card_insert_le i {j}).trans (by simp; omega)
  obtain ⟨A,hij,-,hA⟩ := exists_subsuperset_card_eq
    (subset_univ ({i,j} : Finset (P d s))) small (by simp [P]; omega)
  obtain ⟨c,a,hc,ha⟩ := realize correct A hA
  have hi : i ∈ fiber c a := ha ▸ hij (by simp)
  have hj : j ∈ fiber c a := ha ▸ hij (by simp)
  simp only [fiber,mem_filter,mem_univ,true_and] at hi hj
  exact fun e => hc _ _ e (hi.trans hj.symm)

theorem helpers_le {d s h} {G : Graph d s h} (cap : Cap G) (i : P d s) :
    (helpers G i).card ≤ 3 := by
  have le : (helpers G i).card ≤ (neighbors G (.inl i)).card := by
    apply card_le_card_of_injOn (Sum.inr : Fin h → V d s h)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_ports.mp (mem_helpers.mp hx)).symm⟩
    · exact Sum.inr_injective.injOn
  have hi := cap (.inl i)
  simp at hi
  omega

theorem adj_sides {d s h} (G : Graph d s h) (v : V d s h) :
    (neighbors G v).card =
      (univ.filter (fun i : P d s => G.Adj v (.inl i))).card +
      (univ.filter (fun x : Fin h => G.Adj v (.inr x))).card := by
  rw [← card_disjSum]
  congr 1
  ext u
  cases u <;> simp [neighbors]

theorem ports_le {d s h} {G : Graph d s h} (cap : Cap G) (x : Fin h) :
    (ports G x).card ≤ 4 := by
  have hi := cap (.inr x)
  rw [adj_sides] at hi
  change (ports G x).card + _ + _ ≤ 4 at hi
  omega

theorem full_isolated {d s h} {G : Graph d s h} (cap : Cap G)
    {x : Fin h} (hx : (ports G x).card = 4) (y : Fin h) :
    ¬ G.Adj (.inr x) (.inr y) := by
  have hi := cap (.inr x)
  rw [adj_sides] at hi
  change (ports G x).card + (univ.filter (fun z : Fin h => G.Adj (.inr x) (.inr z))).card + _ ≤ 4 at hi
  intro e
  have pos : 0 < (univ.filter (fun z : Fin h => G.Adj (.inr x) (.inr z))).card :=
    card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,e⟩⟩
  omega

theorem proper_update {d s h} {G : Graph d s h} {c : Col d s h}
    (hc : Proper G c) (i : P d s) (a : Fin 3)
    (ha : ∀ v, G.Adj (.inl i) v → c v ≠ a) :
    Proper G (Function.update c (.inl i) a) := by
  intro u v e
  by_cases hu : u = .inl i
  · subst u
    have hv : v ≠ .inl i := e.ne.symm
    simpa [Function.update_of_ne hv] using (ha v e).symm
  by_cases hv : v = .inl i
  · subst v
    simpa [Function.update_of_ne hu] using ha u e.symm
  simpa [Function.update_of_ne hu,Function.update_of_ne hv] using hc u v e

noncomputable def priv {d s h} (G : Graph d s h) (i : P d s) : Finset (Fin h) :=
  univ.filter fun x => ports G x = {i}

def Free {d s h} (G : Graph d s h) (I : Finset (P d s)) : Prop :=
  ∀ x, (ports G x).Nonempty → ¬ ports G x ⊆ I

theorem fiber_upper {d s h} {G : Graph d s h} (correct : Correct G)
    {c : Col d s h} (hc : Proper G c) (a : Fin 3) : (fiber c a).card ≤ d+s := by
  have total := fiber_total c
  rw [Fin.sum_univ_three] at total
  have h0 := fiber_lower correct hc 0
  have h1 := fiber_lower correct hc 1
  have h2 := fiber_lower correct hc 2
  have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> omega

theorem free_bound {d s h} {G : Graph d s h} (hd : 6*(s+1) ≤ d)
    (correct : Correct G) (cap : Cap G) (I : Finset (P d s)) (hI : Free G I) :
    I.card ≤ s := by
  by_contra! large
  obtain ⟨J,JI,sizeJ⟩ := exists_subset_card_eq (show s+1 ≤ I.card by omega)
  have freeJ : Free G J := fun x hx sub => hI x hx (sub.trans JI)
  let X := J.biUnion (helpers G)
  have cardX : X.card ≤ 3*(s+1) := by
    calc
      X.card ≤ ∑ i ∈ J, (helpers G i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ J, 3 := sum_le_sum fun i _ => helpers_le cap i
      _ = 3*(s+1) := by simp [sizeJ, Nat.mul_comm]
  have pick (x : {x // x ∈ X}) : ∃ j, j ∈ ports G x.val ∧ j ∉ J := by
    apply not_subset.mp
    apply freeJ
    obtain ⟨i,hi,hix⟩ := mem_biUnion.mp x.property
    exact ⟨i,mem_helpers.mp hix⟩
  let T := X.attach.image fun x => (pick x).choose
  have outside : T ⊆ Jᶜ := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact mem_compl.mpr (pick x).choose_spec.2
  have cardT : T.card ≤ d := by
    have le : T.card ≤ X.card := (card_image_le).trans_eq card_attach
    omega
  have enough : d ≤ Jᶜ.card := by
    rw [card_compl]
    simp only [P,Fintype.card_fin]
    omega
  obtain ⟨A,TA,AJ,cardA⟩ := exists_subsuperset_card_eq outside cardT enough
  obtain ⟨c,a,hc,fib⟩ := realize correct A cardA
  have avoid (i : P d s) (hi : i ∈ J) : c (.inl i) ≠ a := by
    intro eq
    have mem : i ∈ A := fib ▸ (by simp [fiber,eq])
    exact (mem_compl.mp (AJ mem)) hi
  have blocked (i : P d s) (hi : i ∈ J) (x : Fin h)
      (adj : G.Adj (.inl i) (.inr x)) : c (.inr x) ≠ a := by
    have hx : x ∈ X := mem_biUnion.mpr ⟨i,hi,mem_helpers.mpr (mem_ports.mpr adj.symm)⟩
    let z : {x // x ∈ X} := ⟨x,hx⟩
    have jt : (pick z).choose ∈ T := mem_image.mpr ⟨z,mem_attach _ _,rfl⟩
    have ja : (pick z).choose ∈ fiber c a := fib ▸ TA jt
    have color : c (.inl (pick z).choose) = a := (mem_filter.mp ja).2
    intro eq
    exact hc _ _ (mem_ports.mp (pick z).choose_spec.1) (eq.trans color.symm)
  let next : Col d s h := Sum.elim (fun i => if i ∈ J then a else c (.inl i))
    (fun x => c (.inr x))
  have hn : Proper G next := by
    intro u v e
    cases u with
    | inl i =>
      cases v with
      | inl j => exact ((indepPorts (by omega) correct i j) e).elim
      | inr x =>
        by_cases hi : i ∈ J
        · simpa [next,hi] using (blocked i hi x e).symm
        · simpa [next,hi] using hc _ _ e
    | inr x =>
      cases v with
      | inl i =>
        by_cases hi : i ∈ J
        · simpa [next,hi] using blocked i hi x e.symm
        · simpa [next,hi] using hc _ _ e
      | inr y => exact hc _ _ e
  have eq : fiber next a = J ∪ A := by
    rw [← fib]
    ext i
    by_cases hi : i ∈ J <;> simp [fiber,next,hi]
  have disj : Disjoint J A := disjoint_left.mpr fun i hi ha =>
    (mem_compl.mp (AJ ha)) hi
  have bound := fiber_upper correct hn a
  rw [eq,card_union_of_disjoint disj,cardA,sizeJ] at bound
  omega

theorem no_private_bound {d s h} {G : Graph d s h} (hd : 6*(s+1) ≤ d)
    (correct : Correct G) (cap : Cap G) :
    (univ.filter fun i => priv G i = ∅).card ≤ 4*s := by
  let B := univ.filter fun i => priv G i = ∅
  have emptyFree : Free G ∅ := by
    intro x hx sub
    exact hx.ne_empty (subset_empty.mp sub)
  obtain ⟨I,hI,maxI⟩ := exists_max_image (B.powerset.filter (Free G)) Finset.card
    (show (B.powerset.filter (Free G)).Nonempty from
      ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),emptyFree⟩⟩)
  have IB : I ⊆ B := mem_powerset.mp (mem_filter.mp hI).1
  have freeI : Free G I := (mem_filter.mp hI).2
  have small := free_bound hd correct cap I freeI
  let D := B \ I
  have witness (v : {v // v ∈ D}) : ∃ x : Fin h,
      v.val ∈ ports G x ∧ ports G x ⊆ insert v.val I ∧
      ∃ i ∈ I, i ∈ ports G x := by
    have vb : v.val ∈ B := (mem_sdiff.mp v.property).1
    have vi : v.val ∉ I := (mem_sdiff.mp v.property).2
    have nf : ¬ Free G (insert v.val I) := by
      intro fr
      have mx := maxI (insert v.val I)
        (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset vb IB),fr⟩)
      rw [card_insert_of_notMem vi] at mx
      omega
    unfold Free at nf
    push_neg at nf
    obtain ⟨x,hx,sub⟩ := nf
    have vx : v.val ∈ ports G x := by
      by_contra hn
      apply freeI x hx
      intro i hi
      exact (mem_insert.mp (sub hi)).resolve_left (fun eq => hn (eq ▸ hi))
    have npriv : ports G x ≠ {v.val} := by
      intro eq
      have mem : x ∈ priv G v.val := by simp [priv,eq]
      have em : priv G v.val = ∅ := (mem_filter.mp vb).2
      rw [em] at mem
      exact notMem_empty x mem
    have nsub : ¬ ports G x ⊆ {v.val} := fun hs =>
      npriv (Subset.antisymm hs (singleton_subset_iff.mpr vx))
    obtain ⟨i,hix,hiv⟩ := not_subset.mp nsub
    have iv : i ≠ v.val := by simpa using hiv
    exact ⟨x,vx,sub,i,(mem_insert.mp (sub hix)).resolve_left iv,hix⟩
  choose f hf using witness
  have inj : Function.Injective f := by
    intro v w eq
    apply Subtype.ext
    have mem : v.val ∈ ports G (f w) := eq ▸ (hf v).1
    have alt := mem_insert.mp ((hf w).2.1 mem)
    exact alt.resolve_right (mem_sdiff.mp v.property).2
  let E := D.attach.image f
  have subE : E ⊆ I.biUnion (helpers G) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,hix⟩ := (hf v).2.2
    exact mem_biUnion.mpr ⟨i,hi,mem_helpers.mpr hix⟩
  have ecard : E.card = D.card := by
    rw [card_image_of_injective _ inj,card_attach]
  have count : D.card ≤ 3*I.card := by
    calc
      D.card = E.card := ecard.symm
      _ ≤ (I.biUnion (helpers G)).card := card_le_card subE
      _ ≤ ∑ i ∈ I, (helpers G i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ I, 3 := sum_le_sum fun i _ => helpers_le cap i
      _ = 3*I.card := by simp [Nat.mul_comm]
  have split : D.card + I.card = B.card := card_sdiff_add_card_eq_card IB
  change B.card ≤ 4*s
  omega

noncomputable def star {d s h} (G : Graph d s h) (i : P d s) : Finset (P d s) :=
  insert i ((helpers G i).biUnion fun x => (ports G x).erase i)

noncomputable def close {d s h} (G : Graph d s h) (U : Finset (P d s)) : Finset (P d s) :=
  U.biUnion (star G)

theorem mem_star {d s h} {G : Graph d s h} {i j : P d s} :
    j ∈ star G i ↔ j = i ∨ ∃ x, i ∈ ports G x ∧ j ∈ ports G x := by
  simp only [star,mem_insert,mem_biUnion,mem_helpers,mem_erase]
  constructor
  · rintro (e | ⟨x,hi,_,hj⟩)
    · exact Or.inl e
    · exact Or.inr ⟨x,hi,hj⟩
  · rintro (e | ⟨x,hi,hj⟩)
    · exact Or.inl e
    · by_cases ji : j = i
      · exact Or.inl ji
      · exact Or.inr ⟨x,hi,ji,hj⟩

theorem star_symm {d s h} {G : Graph d s h} {i j : P d s}
    (hj : j ∈ star G i) : i ∈ star G j := by
  rcases mem_star.mp hj with e | ⟨x,hi,hj⟩
  · subst j; exact mem_star.mpr (Or.inl rfl)
  · exact mem_star.mpr (Or.inr ⟨x,hj,hi⟩)

theorem subset_close {d s h} (G : Graph d s h) (U : Finset (P d s)) : U ⊆ close G U := by
  intro i hi
  exact mem_biUnion.mpr ⟨i,hi,mem_star.mpr (Or.inl rfl)⟩

theorem star_bound {d s h} {G : Graph d s h} (cap : Cap G) (i : P d s) :
    (star G i).card ≤ 10 := by
  have each (x : Fin h) (hx : x ∈ helpers G i) : ((ports G x).erase i).card ≤ 3 := by
    rw [card_erase_of_mem (mem_helpers.mp hx)]
    have := ports_le cap x
    omega
  have total := sum_le_sum (s := helpers G i) each
  have bound := helpers_le cap i
  have u := card_biUnion_le (s := helpers G i) (t := fun x => (ports G x).erase i)
  have ins := card_insert_le i ((helpers G i).biUnion fun x => (ports G x).erase i)
  simp only [sum_const_nat] at total
  change (star G i).card ≤ 10
  unfold star
  omega

theorem star_private_bound {d s h} {G : Graph d s h} (cap : Cap G)
    {i : P d s} {p : Fin h} (hp : ports G p = {i}) : (star G i).card ≤ 7 := by
  let H := (helpers G i).erase p
  have pmem : p ∈ helpers G i := mem_helpers.mpr (by rw [hp]; simp)
  have cardH : H.card ≤ 2 := by
    change ((helpers G i).erase p).card ≤ 2
    have := helpers_le cap i
    have := card_erase_add_one pmem
    omega
  have each (x : Fin h) (hx : x ∈ H) : ((ports G x).erase i).card ≤ 3 := by
    rw [card_erase_of_mem (mem_helpers.mp (mem_of_mem_erase hx))]
    have := ports_le cap x
    omega
  have sub : star G i ⊆ insert i (H.biUnion fun x => (ports G x).erase i) := by
    intro j hj
    rcases mem_insert.mp hj with e | hj
    · exact mem_insert.mpr (Or.inl e)
    obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
    have xp : x ≠ p := by
      intro e
      subst x
      simpa [hp] using hj
    exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨xp,hx⟩,hj⟩))
  have total := sum_le_sum (s := H) each
  simp only [sum_const_nat] at total
  have u := card_biUnion_le (s := H) (t := fun x => (ports G x).erase i)
  have ins := card_insert_le i (H.biUnion fun x => (ports G x).erase i)
  have le := card_le_card sub
  omega

noncomputable def blend {A W C : Type*} (F : Finset A) (c : W → C) (q : A → W → C) (v : W) : C :=
  if hx : ∃ i ∈ F, q i v ≠ c v then q hx.choose v else c v

theorem blend_same {A W C : Type*} {F : Finset A} {c : W → C} {q : A → W → C}
    {v : W} (hv : ∀ i ∈ F, q i v = c v) : blend F c q v = c v := by
  have hn : ¬ ∃ i ∈ F, q i v ≠ c v := by simpa using hv
  simp [blend,hn]

theorem blend_change {A W C : Type*} {F : Finset A} {c : W → C} {q : A → W → C}
    (unique : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ v, q i v ≠ c v → q j v = c v)
    {i : A} (hi : i ∈ F) {v : W} (hv : q i v ≠ c v) : blend F c q v = q i v := by
  have hx : ∃ j ∈ F, q j v ≠ c v := ⟨i,hi,hv⟩
  have eq : hx.choose = i := by
    by_contra ne
    exact hv (unique hx.choose hx.choose_spec.1 i hi ne v hx.choose_spec.2)
  simp only [blend,dif_pos hx,eq]

theorem blend_proper {A W C : Type*} {F : Finset A} {c : W → C} {q : A → W → C}
    (G : SimpleGraph W) (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (hq : ∀ i ∈ F, ∀ u v, G.Adj u v → q i u ≠ q i v)
    (unique : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ v, q i v ≠ c v → q j v = c v)
    (apart : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ u v,
      q i u ≠ c u → q j v ≠ c v → ¬ G.Adj u v) :
    ∀ u v, G.Adj u v → blend F c q u ≠ blend F c q v := by
  intro u v e
  by_cases hu : ∃ i ∈ F, q i u ≠ c u
  · obtain ⟨i,hi,hu⟩ := hu
    rw [blend_change unique hi hu]
    by_cases hv : q i v ≠ c v
    · rw [blend_change unique hi hv]
      exact hq i hi u v e
    have same : ∀ j ∈ F, q j v = c v := by
      intro j hj
      by_cases ji : j = i
      · subst j; exact not_ne_iff.mp hv
      by_contra ne
      exact apart i hi j hj (Ne.symm ji) u v hu ne e
    rw [blend_same same,← not_ne_iff.mp hv]
    exact hq i hi u v e
  · have sameu : ∀ i ∈ F, q i u = c u := by simpa using hu
    rw [blend_same sameu]
    by_cases hv : ∃ i ∈ F, q i v ≠ c v
    · obtain ⟨i,hi,hv⟩ := hv
      rw [blend_change unique hi hv,← sameu i hi]
      exact hq i hi u v e
    · have samev : ∀ i ∈ F, q i v = c v := by simpa using hv
      rw [blend_same samev]
      exact hc u v e

def Move {d s h} (G : Graph d s h) (c : Col d s h) (U : Finset (P d s)) : Prop :=
  ∃ i ∈ U, ∃ q : Col d s h, Proper G q ∧ q (.inl i) ≠ c (.inl i) ∧
    (∀ j, j ≠ i → q (.inl j) = c (.inl j)) ∧
    ∀ x, q (.inr x) ≠ c (.inr x) →
      (∃ j ∈ U, j ∈ ports G x) ∧ (ports G x).card = 4

def Sep {d s h} (G : Graph d s h) (U W : Finset (P d s)) : Prop :=
  Disjoint (close G U) W

theorem sep_symm {d s h} {G : Graph d s h} {U W : Finset (P d s)}
    (hw : Sep G U W) : Sep G W U := by
  apply disjoint_left.mpr
  intro i hi hiU
  obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
  exact (disjoint_left.mp hw) (mem_biUnion.mpr ⟨i,hiU,star_symm hij⟩) hj

theorem sep_disjoint {d s h} {G : Graph d s h} {U W : Finset (P d s)}
    (hw : Sep G U W) : Disjoint U W := hw.mono_left (subset_close G U)

theorem sep_touch {d s h} {G : Graph d s h} {U W : Finset (P d s)}
    (hw : Sep G U W) {x : Fin h}
    (hu : ∃ i ∈ U, i ∈ ports G x) : ¬ ∃ j ∈ W, j ∈ ports G x := by
  rintro ⟨j,hj,hjx⟩
  obtain ⟨i,hi,hix⟩ := hu
  exact (disjoint_left.mp hw)
    (mem_biUnion.mpr ⟨i,hi,mem_star.mpr (Or.inr ⟨x,hix,hjx⟩)⟩) hj

theorem merge_loss {d s h A} {G : Graph d s h} (correct : Correct G)
    (c : Col d s h) (hc : Proper G c) (F : Finset A) (i : A → P d s)
    (q : A → Col d s h) (b : Fin 3)
    (inj : Set.InjOn i F) (proper : ∀ e ∈ F, Proper G (q e))
    (changed : ∀ e ∈ F, q e (.inl (i e)) ≠ c (.inl (i e)))
    (only : ∀ e ∈ F, ∀ j, j ≠ i e → q e (.inl j) = c (.inl j))
    (source : ∀ e ∈ F, c (.inl (i e)) = b)
    (unique : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ∀ v, q e v ≠ c v → q f v = c v)
    (apart : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ∀ u v,
      q e u ≠ c u → q f v ≠ c v → ¬ G.Adj u v) :
    d + F.card ≤ (fiber c b).card := by
  let M := F.image i
  have subM : M ⊆ fiber c b := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    simp [fiber,source e he]
  have eq : fiber (blend F c q) b = fiber c b \ M := by
    ext j
    by_cases hj : j ∈ M
    · obtain ⟨e,he,eqj⟩ := mem_image.mp hj
      have ch := blend_change unique he (changed e he)
      rw [eqj] at ch
      have ne : blend F c q (.inl j) ≠ b := by
        rw [ch,←source e he,eqj]
        simpa [eqj] using changed e he
      simp [fiber,ne,hj]
    · have same : ∀ e ∈ F, q e (.inl j) = c (.inl j) := by
        intro e he
        apply only e he
        intro eqj
        exact hj (mem_image.mpr ⟨e,he,eqj.symm⟩)
      simp [fiber,blend_same same,hj]
  have hn : Proper G (blend F c q) := blend_proper G hc proper unique apart
  have lower := fiber_lower correct hn b
  have cardM : M.card = F.card := card_image_iff.mpr inj
  have small := card_le_card subM
  rw [eq,card_sdiff_of_subset subM,cardM] at lower
  rw [cardM] at small
  omega

theorem move_family_bound {d s h} {G : Graph d s h} (hd : 2 ≤ d)
    (correct : Correct G) (cap : Cap G) (c : Col d s h) (hc : Proper G c)
    (F : Finset (Finset (P d s)))
    (sep : ∀ U ∈ F, ∀ W ∈ F, U ≠ W → Sep G U W)
    (moves : ∀ U ∈ F, Move G c U) : F.card ≤ s := by
  let Z := {U : Finset (P d s) // U ∈ F}
  have m (U : Z) := moves U.val U.property
  choose i hi q proper changed only hidden using m
  have separate (U W : Z) (ne : U ≠ W) : Sep G U.val W.val :=
    sep U.val U.property W.val W.property (fun eq => ne (Subtype.ext eq))
  have inj : Function.Injective i := by
    intro U W eq
    by_contra ne
    exact (disjoint_left.mp (sep_disjoint (separate U W ne)))
      (hi U) (eq ▸ hi W)
  have unique (U W : Z) (ne : U ≠ W) (v : V d s h)
      (diff : q U v ≠ c v) : q W v = c v := by
    cases v with
    | inl j =>
      have ji : j = i U := by
        by_contra hn
        exact diff (only U j hn)
      apply only W j
      intro jw
      exact (disjoint_left.mp (sep_disjoint (separate U W ne)))
        (ji ▸ hi U) (jw ▸ hi W)
    | inr x =>
      by_contra nw
      exact sep_touch (separate U W ne) (hidden U x diff).1 (hidden W x nw).1
  have apart (U W : Z) (ne : U ≠ W) (u v : V d s h)
      (du : q U u ≠ c u) (dv : q W v ≠ c v) : ¬ G.Adj u v := by
    cases u with
    | inl j =>
      have ji : j = i U := by by_contra hn; exact du (only U j hn)
      cases v with
      | inl k => exact indepPorts hd correct j k
      | inr x =>
        intro e
        exact sep_touch (separate U W ne)
          ⟨j,ji ▸ hi U,mem_ports.mpr e.symm⟩ (hidden W x dv).1
    | inr x =>
      cases v with
      | inl j =>
        have ji : j = i W := by by_contra hn; exact dv (only W j hn)
        intro e
        exact sep_touch (separate U W ne) (hidden U x du).1
          ⟨j,ji ▸ hi W,mem_ports.mpr e⟩
      | inr y => exact full_isolated cap (hidden U x du).2 y
  let H (b : Fin 3) := (univ : Finset Z).filter fun U => c (.inl (i U)) = b
  have bound (b : Fin 3) : d+(H b).card ≤ (fiber c b).card := by
    apply merge_loss correct c hc (H b) i q b inj.injOn
    · intro U _; exact proper U
    · intro U _; exact changed U
    · intro U _; exact only U
    · intro U hU; exact (mem_filter.mp hU).2
    · intro U _ W _ ne v dv; exact unique U W ne v dv
    · intro U _ W _ ne u v du dv; exact apart U W ne u v du dv
  have count : (∑ b : Fin 3, (H b).card) = F.card := by
    have total := sum_card_fiberwise_eq_card_filter
      (univ : Finset Z) (univ : Finset (Fin 3)) (fun U => c (.inl (i U)))
    simpa [H,Z] using total
  have total := fiber_total c
  have le := sum_le_sum (s := (univ : Finset (Fin 3))) (fun b _ => bound b)
  simp only [sum_add_distrib,sum_const_nat,card_univ,Fintype.card_fin] at le
  rw [count,total] at le
  omega

def Defect {d s h} (G : Graph d s h) (U : Finset (P d s)) : Prop :=
  U.Nonempty ∧ U.card ≤ 2 ∧ (close G U).card ≤ 14 ∧
    ∃ T : Finset (P d s), T.card ≤ 6 ∧ T ⊆ close G U ∧ Disjoint U T ∧
      ∀ (c : Col d s h) (a : Fin 3), Proper G c →
        (∀ j ∈ T, c (.inl j) = a) → (∀ j ∈ U, c (.inl j) ≠ a) → Move G c U

theorem defect_family_bound {d s h} {G : Graph d s h} (hd : 6*(s+1) ≤ d)
    (correct : Correct G) (cap : Cap G) (F : Finset (Finset (P d s)))
    (defects : ∀ U ∈ F, Defect G U)
    (sep : ∀ U ∈ F, ∀ W ∈ F, U ≠ W → Sep G U W) : F.card ≤ s := by
  by_contra! large
  obtain ⟨H,HF,sizeH⟩ := exists_subset_card_eq (show s+1 ≤ F.card by omega)
  let Z := {U : Finset (P d s) // U ∈ H}
  have cert (U : Z) := (defects U.val (HF U.property)).2.2.2
  choose t small sub disj move using cert
  let T := (univ : Finset Z).biUnion t
  let U := H.biUnion id
  have outside : T ⊆ Uᶜ := by
    intro j hj
    obtain ⟨A,_,hjt⟩ := mem_biUnion.mp hj
    apply mem_compl.mpr
    intro hju
    obtain ⟨B,hBH,hjB⟩ := mem_biUnion.mp hju
    by_cases eq : A.val = B
    · exact (disjoint_left.mp (disj A)) (eq ▸ hjB) hjt
    · exact (disjoint_left.mp (sep A.val (HF A.property) B (HF hBH) eq)) (sub A hjt) hjB
  have sizeT : T.card ≤ d := by
    have le : T.card ≤ ∑ A : Z, (t A).card := card_biUnion_le
    have total : (∑ A : Z, (t A).card) ≤ 6*(s+1) := by
      calc
        _ ≤ ∑ _A : Z, 6 := sum_le_sum fun A _ => small A
        _ = 6*(s+1) := by simp [Z,sizeH,Nat.mul_comm]
    exact le.trans (total.trans hd)
  have sizeU : U.card ≤ 2*(s+1) := by
    calc
      U.card ≤ ∑ A ∈ H, A.card := card_biUnion_le
      _ ≤ ∑ _A ∈ H, 2 := sum_le_sum fun A hA => (defects A (HF hA)).2.1
      _ = 2*(s+1) := by simp [sizeH,Nat.mul_comm]
  have enough : d ≤ Uᶜ.card := by
    rw [card_compl]
    simp only [P,Fintype.card_fin]
    omega
  obtain ⟨A,TA,AU,cardA⟩ := exists_subsuperset_card_eq outside sizeT enough
  obtain ⟨c,a,hc,fib⟩ := realize correct A cardA
  have moves : ∀ W ∈ H, Move G c W := by
    intro W hW
    let z : Z := ⟨W,hW⟩
    apply move z c a hc
    · intro j hj
      have jt : j ∈ T := mem_biUnion.mpr ⟨z,mem_univ _,hj⟩
      have mem : j ∈ fiber c a := fib ▸ TA jt
      exact (mem_filter.mp mem).2
    · intro j hj eq
      have ja : j ∈ A := fib ▸ (by simp [fiber,eq])
      exact (mem_compl.mp (AU ja)) (mem_biUnion.mpr ⟨W,hW,hj⟩)
  have bound := move_family_bound (by omega) correct cap c hc H
    (fun W hW B hB ne => sep W (HF hW) B (HF hB) ne) moves
  omega

theorem exceptional_set {d s h} {G : Graph d s h} (hd : 6*(s+1) ≤ d)
    (correct : Correct G) (cap : Cap G) :
    ∃ R : Finset (P d s), R.card ≤ 14*s ∧ ∀ U, Defect G U → ¬ Disjoint U R := by
  let D := (univ : Finset (Finset (P d s))).filter (Defect G)
  let separated (F : Finset (Finset (P d s))) :=
    ∀ U ∈ F, ∀ W ∈ F, U ≠ W → Sep G U W
  obtain ⟨F,hF,maxF⟩ := exists_max_image (D.powerset.filter separated) Finset.card
    (show (D.powerset.filter separated).Nonempty from ⟨∅,by simp [separated]⟩)
  have FD : F ⊆ D := mem_powerset.mp (mem_filter.mp hF).1
  have sep : separated F := (mem_filter.mp hF).2
  have defs (U) (hU : U ∈ F) : Defect G U := (mem_filter.mp (FD hU)).2
  have bound := defect_family_bound hd correct cap F defs sep
  let R := F.biUnion (close G)
  have cardR : R.card ≤ 14*s := by
    calc
      R.card ≤ ∑ U ∈ F, (close G U).card := card_biUnion_le
      _ ≤ ∑ _U ∈ F, 14 := sum_le_sum fun U hU => (defs U hU).2.2.1
      _ = 14*F.card := by simp [Nat.mul_comm]
      _ ≤ 14*s := Nat.mul_le_mul_left 14 bound
  refine ⟨R,cardR,?_⟩
  intro U hU dis
  have new : U ∉ F := by
    intro hUF
    obtain ⟨i,hi⟩ := hU.1
    exact (disjoint_left.mp dis) hi
      (mem_biUnion.mpr ⟨U,hUF,subset_close G U hi⟩)
  have extra (W) (hW : W ∈ F) : Sep G W U := by
    apply disjoint_left.mpr
    intro i hi hiU
    exact (disjoint_left.mp dis) hiU (mem_biUnion.mpr ⟨W,hW,hi⟩)
  have sep' : separated (insert U F) := by
    intro W hW B hB ne
    by_cases wU : W = U
    · subst W
      have bF : B ∈ F := (mem_insert.mp hB).resolve_left (Ne.symm ne)
      exact sep_symm (extra B bF)
    · have wF : W ∈ F := (mem_insert.mp hW).resolve_left wU
      by_cases bU : B = U
      · subst B; exact extra W wF
      · exact sep W wF B ((mem_insert.mp hB).resolve_left bU) ne
  have ins : insert U F ⊆ D := insert_subset (mem_filter.mpr ⟨mem_univ _,hU⟩) FD
  have mx := maxF (insert U F) (mem_filter.mpr ⟨mem_powerset.mpr ins,sep'⟩)
  rw [card_insert_of_notMem new] at mx
  omega

theorem mixed_blockers {d s h} {G : Graph d s h} (cap : Cap G) (U : Finset (P d s)) :
    ∃ T : Finset (P d s), T.card ≤ 3*U.card ∧ T ⊆ close G U ∧ Disjoint U T ∧
      ∀ x : Fin h, (∃ i ∈ U, i ∈ ports G x) → ¬ ports G x ⊆ U →
        ∃ j ∈ T, j ∈ ports G x := by
  let X := (U.biUnion (helpers G)).filter fun x => ¬ ports G x ⊆ U
  have pick (x : {x // x ∈ X}) : ∃ j, j ∈ ports G x.val ∧ j ∉ U :=
    not_subset.mp (mem_filter.mp x.property).2
  let T := X.attach.image fun x => (pick x).choose
  have cardX : X.card ≤ 3*U.card := by
    calc
      X.card ≤ (U.biUnion (helpers G)).card := card_filter_le _ _
      _ ≤ ∑ i ∈ U, (helpers G i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ U, 3 := sum_le_sum fun i _ => helpers_le cap i
      _ = 3*U.card := by simp [Nat.mul_comm]
  refine ⟨T,(card_image_le.trans_eq card_attach).trans cardX,?_,?_,?_⟩
  · intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    obtain ⟨i,hi,hix⟩ := mem_biUnion.mp (mem_filter.mp x.property).1
    exact mem_biUnion.mpr ⟨i,hi,mem_star.mpr
      (Or.inr ⟨x.val,mem_helpers.mp hix,(pick x).choose_spec.1⟩)⟩
  · apply disjoint_right.mpr
    intro j hj hju
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact (pick x).choose_spec.2 hju
  · intro x hx non
    have hxX : x ∈ X := mem_filter.mpr ⟨by
      obtain ⟨i,hi,hix⟩ := hx
      exact mem_biUnion.mpr ⟨i,hi,mem_helpers.mpr hix⟩,non⟩
    let z : {x // x ∈ X} := ⟨x,hxX⟩
    exact ⟨(pick z).choose,mem_image.mpr ⟨z,mem_attach _ _,rfl⟩,(pick z).choose_spec.1⟩

theorem blocked_color {d s h} {G : Graph d s h} {c : Col d s h} (hc : Proper G c)
    {a : Fin 3} {T : Finset (P d s)} (colors : ∀ j ∈ T, c (.inl j) = a)
    {x : Fin h} (hit : ∃ j ∈ T, j ∈ ports G x) : c (.inr x) ≠ a := by
  obtain ⟨j,hj,hjx⟩ := hit
  intro eq
  exact hc _ _ (mem_ports.mp hjx) (eq.trans (colors j hj).symm)

theorem update_move {d s h} {G : Graph d s h} (hd : 2 ≤ d) (correct : Correct G)
    {c : Col d s h} (hc : Proper G c) {U : Finset (P d s)} {i : P d s}
    (hi : i ∈ U) (a : Fin 3) (avoid : c (.inl i) ≠ a)
    (blocked : ∀ x, i ∈ ports G x → c (.inr x) ≠ a) : Move G c U := by
  refine ⟨i,hi,Function.update c (.inl i) a,?_,?_,?_,?_⟩
  · apply proper_update hc
    intro v e
    cases v with
    | inl j => exact ((indepPorts hd correct i j) e).elim
    | inr x => exact blocked x (mem_ports.mpr e.symm)
  · simpa using Ne.symm avoid
  · intro j hj
    simp [hj]
  · intro x hx
    exact (hx (by simp)).elim

theorem no_private_defect {d s h} {G : Graph d s h} (hd : 2 ≤ d)
    (correct : Correct G) (cap : Cap G) (i : P d s) (hp : priv G i = ∅) :
    Defect G {i} := by
  obtain ⟨T,small,sub,dis,hit⟩ := mixed_blockers cap {i}
  refine ⟨singleton_nonempty i,by simp,?_,T,?_,sub,dis,?_⟩
  · simpa only [close,singleton_biUnion] using (star_bound cap i).trans (by decide : 10 ≤ 14)
  · simp only [card_singleton] at small
    omega
  · intro c a hc colors avoid
    apply update_move hd correct hc (mem_singleton_self i) a (avoid i (by simp))
    intro x hix
    apply blocked_color hc colors
    apply hit x ⟨i,by simp,hix⟩
    intro ss
    have eq := Subset.antisymm ss (singleton_subset_iff.mpr hix)
    have mem : x ∈ priv G i := by simp [priv,eq]
    rw [hp] at mem
    exact notMem_empty x mem

theorem second_defect {d s h} {G : Graph d s h} (hd : 2 ≤ d)
    (correct : Correct G) (cap : Cap G) {i : P d s} {p : Fin h}
    (hp : ports G p = {i})
    (non : ¬ ∃ y : Fin h, y ≠ p ∧ i ∈ ports G y ∧ (ports G y).card ≤ 3) :
    Defect G {i} := by
  let H := (helpers G i).erase p
  have pmem : p ∈ helpers G i := mem_helpers.mpr (by rw [hp]; simp)
  have cardH : H.card ≤ 2 := by
    change ((helpers G i).erase p).card ≤ 2
    have := helpers_le cap i
    have := card_erase_add_one pmem
    omega
  have sizes (x : Fin h) (hx : x ∈ H) : (ports G x).card = 4 := by
    have mem := mem_erase.mp hx
    have notsmall : ¬ (ports G x).card ≤ 3 := fun hs =>
      non ⟨x,mem.1,mem_helpers.mp mem.2,hs⟩
    have := ports_le cap x
    omega
  let T := H.biUnion fun x => (ports G x).erase i
  have cardT : T.card ≤ 6 := by
    have each (x : Fin h) (hx : x ∈ H) : ((ports G x).erase i).card ≤ 3 := by
      rw [card_erase_of_mem (mem_helpers.mp (mem_of_mem_erase hx)),sizes x hx]
    have sum := sum_le_sum (s := H) each
    simp only [sum_const_nat] at sum
    have le : T.card ≤ ∑ x ∈ H, ((ports G x).erase i).card := card_biUnion_le
    omega
  have subT : T ⊆ close G {i} := by
    intro j hj
    obtain ⟨x,hx,hjx⟩ := mem_biUnion.mp hj
    exact mem_biUnion.mpr ⟨i,mem_singleton_self _,mem_star.mpr (Or.inr
      ⟨x,mem_helpers.mp (mem_of_mem_erase hx),(mem_erase.mp hjx).2⟩)⟩
  have dis : Disjoint ({i} : Finset (P d s)) T := by
    apply disjoint_left.mpr
    intro j hj hT
    have ji := mem_singleton.mp hj
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hT
    exact (mem_erase.mp hx).1 ji
  refine ⟨singleton_nonempty _,by simp,?_,T,cardT,subT,dis,?_⟩
  · simpa only [close,singleton_biUnion] using
      (star_private_bound cap hp).trans (by decide : 7 ≤ 14)
  · intro c a hc colors avoid
    let b := c (.inl i)
    have ba : b ≠ a := avoid i (by simp)
    have others {j : P d s} {x : Fin h} (hx : x ∈ H)
        (jx : j ∈ ports G x) (ji : j ≠ i) : c (.inl j) = a :=
      colors j (mem_biUnion.mpr ⟨x,hx,mem_erase.mpr ⟨ji,jx⟩⟩)
    have third : ∀ b e : Fin 3, ∃ t : Fin 3, t ≠ b ∧ t ≠ e := by decide
    obtain ⟨t,tb,tp⟩ := third b (c (.inr p))
    let marked (x : Fin h) := x ∈ H ∧ c (.inr x) = t
    let next : Col d s h := Sum.elim (fun j => if j = i then t else c (.inl j))
      (fun x => if marked x then b else c (.inr x))
    have ph {j : P d s} {x : Fin h} (jx : G.Adj (.inl j) (.inr x)) :
        next (.inl j) ≠ next (.inr x) := by
      have owner : j ∈ ports G x := mem_ports.mpr jx.symm
      by_cases mk : marked x
      · by_cases ji : j = i
        · simpa [next,ji,mk] using tb
        · simpa [next,ji,mk,others mk.1 owner ji] using ba.symm
      · by_cases ji : j = i
        · subst j
          have xt : t ≠ c (.inr x) := by
            by_cases xp : x = p
            · simpa [xp] using tp
            · exact fun e => mk ⟨mem_erase.mpr ⟨xp,mem_helpers.mpr owner⟩,e.symm⟩
          simpa [next,mk] using xt
        · simpa [next,ji,mk] using hc _ _ jx
    have hn : Proper G next := by
      intro u v e
      cases u with
      | inl j =>
        cases v with
        | inl k => exact ((indepPorts hd correct j k) e).elim
        | inr x => exact ph e
      | inr x =>
        cases v with
        | inl j => exact (ph e.symm).symm
        | inr y =>
          have nx : ¬ marked x := fun mk => full_isolated cap (sizes x mk.1) y e
          have ny : ¬ marked y := fun mk => full_isolated cap (sizes y mk.1) x e.symm
          simpa [next,nx,ny] using hc _ _ e
    refine ⟨i,mem_singleton_self _,next,hn,?_,?_,?_⟩
    · simpa [next,b] using tb
    · intro j ji; simp [next,ji]
    · intro x diff
      have mk : marked x := by
        by_contra hn
        exact diff (by simp [next,hn])
      exact ⟨⟨i,mem_singleton_self _,mem_helpers.mp (mem_of_mem_erase mk.1)⟩,sizes x mk.1⟩

theorem unique_private {d s h} {G : Graph d s h} {i : P d s} {x z : Fin h}
    (hp : priv G i = {x}) (hz : ports G z = {i}) : z = x := by
  have mem : z ∈ priv G i := by simp [priv,hz]
  rw [hp] at mem
  exact mem_singleton.mp mem

theorem private_of_unique {d s h} {G : Graph d s h} {i : P d s} {x : Fin h}
    (hp : priv G i = {x}) : ports G x = {i} := by
  have mem : x ∈ priv G i := by rw [hp]; simp
  exact (mem_filter.mp mem).2

theorem pair_defect {d s h} {G : Graph d s h} (hd : 2 ≤ d)
    (correct : Correct G) (cap : Cap G) {i j : P d s} (ne : i ≠ j) {p q : Fin h}
    (hp : priv G i = {p}) (hq : priv G j = {q})
    (edge : G.Adj (.inr p) (.inr q)) (non : ¬ ∃ z, ports G z = {i,j}) :
    Defect G {i,j} := by
  obtain ⟨T,small,sub,dis,hit⟩ := mixed_blockers cap {i,j}
  have sizeU : ({i,j} : Finset (P d s)).card ≤ 2 := by
    exact (card_insert_le i {j}).trans (by simp)
  have unique {u v : P d s} {x : Fin h} (huv : u ≠ v)
      (hu : priv G u = {x}) (hn : ¬ ∃ z, ports G z = {u,v})
      {z : Fin h} (uz : u ∈ ports G z) (zx : z ≠ x) : ¬ ports G z ⊆ {u,v} := by
    intro ss
    by_cases vz : v ∈ ports G z
    · exact hn ⟨z,Subset.antisymm ss (insert_subset uz (singleton_subset_iff.mpr vz))⟩
    have eq : ports G z = {u} := by
      apply Subset.antisymm
      · intro k hk
        have mem := mem_insert.mp (ss hk)
        exact mem_singleton.mpr (mem.resolve_right (fun e => vz (mem_singleton.mp e ▸ hk)))
      · exact singleton_subset_iff.mpr uz
    exact zx (unique_private hu eq)
  refine ⟨⟨i,by simp⟩,sizeU,?_,T,by omega,sub,dis,?_⟩
  · have le := card_union_le (star G i) (star G j)
    have ci := star_private_bound cap (private_of_unique hp)
    have cj := star_private_bound cap (private_of_unique hq)
    simp only [close,biUnion_insert,singleton_biUnion]
    omega
  · intro c a hc colors avoid
    have move_i (pa : c (.inr p) ≠ a) : Move G c {i,j} := by
      apply update_move hd correct hc (by simp) a (avoid i (by simp))
      intro x hix
      by_cases xp : x = p
      · simpa [xp] using pa
      · exact blocked_color hc colors (hit x ⟨i,by simp,hix⟩ (unique ne hp non hix xp))
    by_cases pa : c (.inr p) ≠ a
    · exact move_i pa
    have qa : c (.inr q) ≠ a := fun eq => hc _ _ edge ((not_ne_iff.mp pa).trans eq.symm)
    apply update_move hd correct hc (by simp) a (avoid j (by simp))
    intro x hjx
    by_cases xq : x = q
    · simpa [xq] using qa
    · apply blocked_color hc colors
      apply hit x ⟨j,by simp,hjx⟩
      have nr : ¬ ∃ z, ports G z = {j,i} := by simpa [pair_comm] using non
      simpa [pair_comm] using unique (Ne.symm ne) hq nr hjx xq

theorem structure_bound {d s h} {G : Graph d s h} (hd : 6*(s+1) ≤ d)
    (correct : Correct G) (cap : Cap G) :
    ∃ R : Finset (P d s), R.card ≤ 14*s ∧
      (∀ i ∉ R, ∃ x ∈ priv G i, ∃ y : Fin h,
        y ≠ x ∧ i ∈ ports G y ∧ (ports G y).card ≤ 3) ∧
      ∀ i ∉ R, ∀ j ∉ R, i ≠ j → ∀ x y : Fin h,
        priv G i = {x} → priv G j = {y} →
          G.Adj (.inr x) (.inr y) → ∃ z, ports G z = {i,j} := by
  obtain ⟨R,small,hit⟩ := exceptional_set hd correct cap
  refine ⟨R,small,?_,?_⟩
  · intro i hi
    have clean : ¬ Defect G {i} := fun df => hit {i} df (by simp [hi])
    have nonempty : (priv G i).Nonempty := by
      by_contra hn
      have em : priv G i = ∅ := not_nonempty_iff_eq_empty.mp hn
      exact clean (no_private_defect (by omega) correct cap i em)
    obtain ⟨x,hx⟩ := nonempty
    refine ⟨x,hx,?_⟩
    by_contra hn
    exact clean (second_defect (by omega) correct cap (mem_filter.mp hx).2 hn)
  · intro i hi j hj ne x y hx hy edge
    by_contra hn
    exact hit {i,j} (pair_defect (by omega) correct cap ne hx hy edge hn) (by simp [hi,hj])

end PEqualNP.Outside.L_lib_3329_aux

theorem PEqualNP.Outside.L_lib_3329 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d s h : Nat), 6*(s+1) ≤ d →
  let P := Fin (3*d+s)
  let V := P ⊕ Fin h
  ∀ G : SimpleGraph V,
    (∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card +
      (if ∃ i : P, v = Sum.inl i then 1 else 0) ≤ 4) →
    (∀ S : Finset P, S.card ≤ 2*d+s ↔ ∃ (c : V → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → c u ≠ c v) ∧ ∀ i ∈ S, c (Sum.inl i) ≠ a) →
    let supp := fun x : Fin h => Finset.univ.filter (fun i : P => G.Adj (Sum.inr x) (Sum.inl i))
    let priv := fun i : P => Finset.univ.filter (fun x : Fin h => supp x = {i})
    (Finset.univ.filter (fun i : P => priv i = ∅)).card ≤ 4*s ∧
    ∃ R : Finset P, R.card ≤ 14*s ∧
      (∀ i ∉ R, ∃ x ∈ priv i, ∃ y : Fin h, y ≠ x ∧ i ∈ supp y ∧ (supp y).card ≤ 3) ∧
      ∀ i ∉ R, ∀ j ∉ R, i ≠ j → ∀ x y : Fin h, priv i = {x} → priv j = {y} →
        G.Adj (Sum.inr x) (Sum.inr y) → ∃ z : Fin h, supp z = {i,j}) := by
  classical
  intro d s h hd
  dsimp only
  intro G cap correct
  have cp : PEqualNP.Outside.L_lib_3329_aux.Cap G := by
    intro v
    convert cap v using 1 <;> congr!
  constructor
  · convert PEqualNP.Outside.L_lib_3329_aux.no_private_bound hd correct cp using 1 <;>
      congr! <;> simp only [PEqualNP.Outside.L_lib_3329_aux.priv,PEqualNP.Outside.L_lib_3329_aux.ports] <;>
      congr
  · convert PEqualNP.Outside.L_lib_3329_aux.structure_bound hd correct cp using 1 <;>
      congr! <;> simp only [PEqualNP.Outside.L_lib_3329_aux.priv,PEqualNP.Outside.L_lib_3329_aux.ports] <;>
      congr
