import PEqualNP.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

namespace PEqualNP.Outside.L_lib_3093

open Finset

abbrev C := Fin 3
abbrev P := Equiv.Perm C
abbrev X (t : Nat) := Fin t → C
abbrev V {t : Nat} (m : Fin t → Nat) (r : Nat) := Sum ((i : Fin t) × Fin (m i)) (Fin r)

lemma pc : Fintype.card P = 6 := by rw [Fintype.card_perm]; decide

lemma local_bound (a : C → C) :
    (univ.filter (fun p : P => ∀ k, p k ≠ a k)).card ≤ 2 := by
  revert a
  decide +kernel

lemma rigid : ∀ (p q : P) (a b : C), a ≠ b → p a = q a → p b = q b → p = q := by
  decide +kernel

noncomputable def orbit {t} (x : X t) : Finset (X t) := by
  classical
  exact univ.image (fun p : P => p ∘ x)

lemma orbit_mem {t} {x z : X t} : z ∈ orbit x ↔ ∃ p : P, p ∘ x = z := by
  classical
  simp [orbit]

lemma orbit_self {t} (x : X t) : x ∈ orbit x := orbit_mem.mpr ⟨Equiv.refl _, rfl⟩

lemma orbit_eq {t} {x z : X t} (h : z ∈ orbit x) : orbit z = orbit x := by
  obtain ⟨p,rfl⟩ := orbit_mem.mp h
  ext y
  simp only [orbit_mem]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨p.trans q,rfl⟩
  · rintro ⟨q,rfl⟩
    refine ⟨p.symm.trans q,?_⟩
    funext i
    simp

lemma pack {t} (ht : 0 < t) (K : Nat) :
    ∃ S : Finset (X t), S.card ≤ K ∧ min (3^t) (6*K) ≤ (S.biUnion orbit).card := by
  classical
  let O := (univ : Finset (X t)).image orbit
  let z : X t := fun _ => 0
  let D := O.erase (orbit z)
  have hz : orbit z ∈ O := mem_image_of_mem _ (mem_univ _)
  have zeroCard : (orbit z).card = 3 := by
    have eqn : orbit z = univ.image (fun c : C => fun _ : Fin t => c) := by
      ext x
      simp only [orbit_mem, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨p,rfl⟩; exact ⟨p 0,rfl⟩
      · rintro ⟨c,rfl⟩; exact ⟨Equiv.swap 0 c, funext fun _ => Equiv.swap_apply_left _ _⟩
    rw [eqn, card_image_of_injective]
    · simp [C]
    · intro a b h; exact congrFun h ⟨0,ht⟩
  have six : ∀ o ∈ D, (o : Finset (X t)).card = 6 := by
    intro o ho
    obtain ⟨hne,ho⟩ := mem_erase.mp ho
    obtain ⟨x,_,rfl⟩ := mem_image.mp ho
    have h : ∃ a b, x a ≠ x b := by
      by_contra! hn
      apply hne
      exact orbit_eq (orbit_mem.mpr ⟨Equiv.swap 0 (x ⟨0,ht⟩),funext fun i => by
        change Equiv.swap 0 (x ⟨0,ht⟩) 0 = x i
        rw [Equiv.swap_apply_left, hn]⟩)
    obtain ⟨a,b,hab⟩ := h
    unfold orbit
    rw [card_image_of_injective, card_univ, pc]
    intro p q he
    exact rigid p q _ _ hab (congrFun he a) (congrFun he b)
  have disj : (O : Set (Finset (X t))).PairwiseDisjoint id := by
    intro o ho u hu hne
    obtain ⟨x,_,rfl⟩ := mem_image.mp ho
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    exact disjoint_left.mpr fun a ha hb => hne ((orbit_eq ha).symm.trans (orbit_eq hb))
  have total : O.biUnion id = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr ⟨orbit x,mem_image_of_mem _ (mem_univ _),orbit_self x⟩
  let rep (o : Finset (X t)) : X t := if h : o ∈ O then (mem_image.mp h).choose else z
  have rep_ok (o) (ho : o ∈ O) : orbit (rep o) = o := by
    simpa [rep,ho] using (mem_image.mp ho).choose_spec.2
  have liftS (U : Finset (Finset (X t))) (hu : U ⊆ O) (hk : U.card ≤ K)
      (hc : min (3^t) (6*K) ≤ (U.biUnion id).card) :
      ∃ S : Finset (X t), S.card ≤ K ∧ min (3^t) (6*K) ≤ (S.biUnion orbit).card := by
    refine ⟨U.image rep,card_image_le.trans hk, hc.trans (card_le_card ?_)⟩
    intro x hx
    obtain ⟨o,ho,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨rep o,mem_image_of_mem _ ho,by simpa [rep_ok o (hu ho)] using hx⟩
  by_cases hk : K ≤ D.card
  · obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hk
    have sub : U ⊆ O := hu.trans (erase_subset _ _)
    apply liftS U sub hc.le
    have du : (U : Set (Finset (X t))).PairwiseDisjoint id :=
      fun _ ha _ hb h => disj (sub ha) (sub hb) h
    rw [card_biUnion du]
    calc
      min (3^t) (6*K) ≤ 6*K := min_le_right _ _
      _ = ∑ o ∈ U, (id o).card := by
        change 6*K = U.sum card
        rw [sum_congr rfl (fun o ho => six o (hu ho))]
        simp [hc,Nat.mul_comm]
  · refine liftS O Subset.rfl ?_ ?_
    · have : D.card + 1 = O.card := card_erase_add_one hz
      omega
    · simp [total,X,C]

abbrev Proper {W : Type} (G : SimpleGraph W) (c : W → C) :=
  ∀ u v, G.Adj u v → c u ≠ c v

abbrev Acc {W : Type} (G : SimpleGraph W) (A : Finset (W → C)) :=
  ∃ c, Proper G c ∧ ∃ y ∈ A, ∀ v, c v ≠ y v

noncomputable abbrev Win {W : Type} {N} (G : SimpleGraph W) (f : Fin N → Finset (W → C)) :=
  (@Finset.filter _ (fun j => Acc G (f j)) (fun _ => Classical.propDecidable _) univ).card

def graph {W : Type} (c : W → C) : SimpleGraph W where
  Adj u v := c u ≠ c v
  symm := ⟨fun _ _ => Ne.symm⟩
  loopless := ⟨fun _ => not_ne_iff.mpr rfl⟩

lemma recolor {W : Type} {c d : W → C} (hc : Function.Surjective c)
    (hd : Proper (graph c) d) : ∃ p : P, d = p ∘ c := by
  choose s hs using hc
  have inj : Function.Injective (d ∘ s) := by
    intro a b he
    by_contra hn
    exact hd _ _ (by change c (s a) ≠ c (s b); simpa [hs] using hn) he
  let p := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp inj)
  refine ⟨p,funext fun v => ?_⟩
  obtain ⟨a,ha⟩ := p.surjective (d v)
  have eqc : a = c v := by
    by_contra hn
    exact hd (s a) v (by change c (s a) ≠ c v; rwa [hs]) ha
  exact ha.symm.trans (congrArg p eqc)

variable {t r : Nat} {m : Fin t → Nat}
abbrev Param (t r : Nat) := (Fin t → P) × X r
def color (b : (i : Fin t) → Fin (m i) → C) (s : Param t r) : V m r → C
  | .inl ⟨i,u⟩ => s.1 i (b i u)
  | .inr j => s.2 j

lemma single (b : (i : Fin t) → Fin (m i) → C) (hs : ∀ i, Function.Surjective (b i))
    (y : V m r → C) (p : P) :
    (univ.filter (fun s : Param t r => ∀ v, p (color b s v) ≠ y v)).card ≤ 2^t * 2^r := by
  classical
  choose u hu using hs
  let A (i : Fin t) := univ.filter (fun q : P => ∀ k, q k ≠ p.symm (y (.inl ⟨i,u i k⟩)))
  let B (j : Fin r) := (univ : Finset C).erase (p.symm (y (.inr j)))
  have sub : (univ.filter (fun s : Param t r => ∀ v, p (color b s v) ≠ y v)) ⊆
      (Fintype.piFinset A) ×ˢ (Fintype.piFinset B) := by
    intro s h
    have hv := (mem_filter.mp h).2
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,fun k he => ?_⟩,
      Fintype.mem_piFinset.mpr fun j => mem_erase.mpr ⟨fun he => ?_,mem_univ _⟩⟩
    · apply hv (.inl ⟨i,u i k⟩)
      simpa [color,hu] using (congrArg p he)
    · apply hv (.inr j)
      simpa [color] using (congrArg p he)
  apply (card_le_card sub).trans
  rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  apply Nat.mul_le_mul
  · simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod (s := univ) (fun i _ => local_bound (fun k => p.symm (y (.inl ⟨i,u i k⟩)))))
  · simp [B,C,card_erase_of_mem]

lemma upper {K N} (ht : 0 < t) (b : (i : Fin t) → Fin (m i) → C)
    (hs : ∀ i, Function.Surjective (b i)) (f : Fin N → Finset (V m r → C))
    (hk : ∀ j, (f j).card ≤ K) (cond : r = 0 ∨ 6*K < 3^t) :
    ∃ s : Param t r, 3^(t+r) * Win (graph (color b s)) f ≤ 2^r * min (3^t) (6*K) * N := by
  classical
  by_cases sat : 3^t ≤ 6*K
  · have hr : r = 0 := cond.resolve_right (by omega)
    subst r
    refine ⟨⟨fun _ => Equiv.refl _,fun _ => 0⟩,?_⟩
    simp only [min_eq_left sat, pow_zero, one_mul, Nat.add_zero]
    apply Nat.mul_le_mul_left
    unfold Win
    let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
    exact (card_le_card (filter_subset ..)).trans (by simp)
  rw [min_eq_right (by omega : 6*K ≤ 3^t)]
  let G (s : Param t r) := graph (color b s)
  have onto (s : Param t r) : Function.Surjective (color b s) := by
    let i : Fin t := ⟨0,ht⟩
    intro a
    obtain ⟨u,hu⟩ := hs i ((s.1 i).symm a)
    exact ⟨.inl ⟨i,u⟩,by simp [color,hu]⟩
  let ok (y : V m r → C) (p : P) := univ.filter (fun s : Param t r => ∀ v, p (color b s v) ≠ y v)
  have bound (j : Fin N) : (univ.filter (fun s => Acc (G s) (f j))).card ≤ K*(6*(2^t*2^r)) := by
    have sub : (univ.filter (fun s => Acc (G s) (f j))) ⊆
        (f j).biUnion (fun y => univ.biUnion (ok y)) := by
      intro s h
      obtain ⟨d,hd,y,hy,hv⟩ := (mem_filter.mp h).2
      obtain ⟨p,rfl⟩ := recolor (onto s) hd
      exact mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨p,mem_univ _,mem_filter.mpr ⟨mem_univ _,hv⟩⟩⟩
    apply ((card_le_card sub).trans card_biUnion_le).trans
    calc
      _ ≤ ∑ _y ∈ f j, 6*(2^t*2^r) := by
        apply sum_le_sum
        intro y _
        apply card_biUnion_le.trans
        calc
          _ ≤ ∑ _p : P, 2^t*2^r := by
            apply sum_le_sum
            intro p _
            unfold ok
            convert single b hs y p using 1
          _ = _ := by simp [pc]
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (6*(2^t*2^r)) (hk j)
  have sumBound : ∑ s, Win (G s) f ≤ N*(K*(6*(2^t*2^r))) := by
    calc
      _ = ∑ j, (univ.filter (fun s => Acc (G s) (f j))).card := by
        simp only [Win,card_filter]
        rw [sum_comm]
        congr!
      _ ≤ _ := by simpa using sum_le_sum (s := univ) (fun j _ => bound j)
  by_contra! bad
  have h := sum_lt_sum_of_nonempty (s := (univ : Finset (Param t r))) univ_nonempty (fun s _ => bad s)
  have scale := Nat.mul_le_mul_left (3^(t+r)) sumBound
  have cardS : Fintype.card (Param t r) = 6^t * 3^r := by simp [Param,X,C,pc]
  simp only [sum_const,card_univ,cardS,nsmul_eq_mul] at h
  rw [← mul_sum] at h
  have eqn : (6^t*3^r)*(2^r*(6*K)*N) = 3^(t+r)*(N*(K*(6*(2^t*2^r)))) := by
    rw [show (6:Nat) = 3*2 by decide, mul_pow,pow_add]; ring
  exact (not_lt_of_ge scale) (eqn ▸ h)

def test (b : (i : Fin t) → Fin (m i) → C) (a w : X t) (e : X r) : V m r → C
  | .inl ⟨i,u⟩ => if b i u = a i then w i + 1 else w i
  | .inr j => e j

lemma lower (ht : 0 < t) (b : (i : Fin t) → Fin (m i) → C) (K r : Nat) :
    ∃ N, ∃ f : Fin N → Finset (V m r → C), 0 < N ∧ (∀ j, (f j).card ≤ K) ∧
      ∀ (G : SimpleGraph (V m r)) (c : V m r → C), Proper G c →
        (∀ i, ∃ q : P, (fun u => c (.inl ⟨i,u⟩)) = q ∘ b i) →
        2^r * min (3^t) (6*K) * N ≤ 3^(t+r) * Win G f := by
  classical
  obtain ⟨S,hS,hT⟩ := pack ht K
  let T := S.biUnion orbit
  have nc : Fintype.card (X t × X r) = 3^(t+r) := by simp [X,C,pow_add]
  let ix := Fintype.equivFin (X t × X r)
  let batch (s : X t × X r) := S.image (fun w => test b s.1 w s.2)
  let f (j) := batch (ix.symm j)
  refine ⟨_,f,Fintype.card_pos,fun j => card_image_le.trans hS,?_⟩
  intro G c hc hq
  choose q hq using hq
  let anc (z : X t) : X t := fun i => (q i).symm (z i)
  have inj : Function.Injective anc := fun x y h => funext fun i =>
    (q i).symm.injective (congrFun h i)
  let good (z : X t) := univ.filter (fun e : X r => Acc G (batch (anc z,e)))
  have enough (z : X t) (hz : z ∈ T) : 2^r ≤ (good z).card := by
    obtain ⟨w,hw,ho⟩ := mem_biUnion.mp hz
    obtain ⟨p,he⟩ := orbit_mem.mp ho
    let B (j : Fin r) := (univ : Finset C).erase (p.symm (c (.inr j)))
    have sub : Fintype.piFinset B ⊆ good z := by
      intro e hee
      apply mem_filter.mpr
      refine ⟨mem_univ _,p.symm ∘ c,fun u v h => p.symm.injective.ne (hc u v h),
        test b (anc z) w e,mem_image_of_mem _ hw,?_⟩
      intro v
      cases v with
      | inr j => exact Ne.symm (mem_erase.mp ((Fintype.mem_piFinset.mp hee) j)).1
      | inl v =>
        obtain ⟨i,u⟩ := v
        have hi : p (w i) = z i := congrFun he i
        have hcolor : c (.inl ⟨i,u⟩) = q i (b i u) := congrFun (hq i) u
        change p.symm (c (.inl ⟨i,u⟩)) ≠ (if b i u = anc z i then w i + 1 else w i)
        rw [hcolor]
        split
        next h =>
          rw [h]
          simp only [anc,Equiv.apply_symm_apply,← hi,Equiv.symm_apply_apply]
          exact (by decide +kernel : ∀ k : C, k ≠ k+1) _
        next h =>
          intro hh
          apply h
          apply (q i).injective
          simpa [anc,← hi] using (p.symm_apply_eq.mp hh)
    simpa [B,C,card_erase_of_mem] using card_le_card sub
  let enc (s : (z : X t) × X r) := ix (anc s.1,s.2)
  have encinj : Function.Injective enc := by
    rintro ⟨a,e⟩ ⟨b,d⟩ h
    obtain ⟨ha,he⟩ := Prod.mk.inj (ix.injective h)
    obtain rfl : a = b := inj ha
    obtain rfl : e = d := he
    rfl
  have cnt : (T.sigma good).card ≤ Win G f := by
    apply card_le_card_of_injOn enc _ encinj.injOn
    intro s hs
    have hg : Acc G (batch (anc s.1,s.2)) := (mem_filter.mp (mem_sigma.mp hs).2).2
    let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simpa only [f,enc,Equiv.symm_apply_apply] using hg
  have target : 2^r * min (3^t) (6*K) ≤ Win G f := by
    apply le_trans _ cnt
    rw [card_sigma]
    calc
      _ ≤ 2^r * T.card := Nat.mul_le_mul_left _ hT
      _ ≤ _ := by simpa [Nat.mul_comm] using sum_le_sum enough
  conv_lhs => rw [nc,mul_comm]
  exact Nat.mul_le_mul_left _ target

end PEqualNP.Outside.L_lib_3093

open PEqualNP.Outside.L_lib_3093

theorem PEqualNP.Outside.L_lib_3093 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (t : Nat), 0 < t → ∀ (m : Fin t → Nat)
  (H : (i : Fin t) → SimpleGraph (Fin (m i)))
  (base : (i : Fin t) → Fin (m i) → Fin 3),
  let localProper := fun (i : Fin t) (x : Fin (m i) → Fin 3) =>
    ∀ u v, (H i).Adj u v → x u ≠ x v
  (∀ i, Function.Surjective (base i) ∧ localProper i (base i) ∧
    ∀ x, localProper i x → ∃ g : Equiv.Perm (Fin 3), x = g ∘ base i) →
  ∀ r : Nat,
  let V := Sum ((i : Fin t) × Fin (m i)) (Fin r)
  let extendsBase := fun (G : SimpleGraph V) =>
    ∀ i u v, (H i).Adj u v → G.Adj (Sum.inl ⟨i, u⟩) (Sum.inl ⟨i, v⟩)
  let proper := fun (G : SimpleGraph V) (c : V → Fin 3) =>
    ∀ u v, G.Adj u v → c u ≠ c v
  let positive := fun G => extendsBase G ∧ ∃ c, proper G c
  let accepts := fun G (A : Finset (V → Fin 3)) =>
    ∃ c, proper G c ∧ ∃ y ∈ A, ∀ v, c v ≠ y v
  let wins := fun (N : Nat) (f : Fin N → Finset (V → Fin 3)) G =>
    ((Finset.univ : Finset (Fin N)).filter (fun j => accepts G (f j))).card
  ∀ K : Nat,
    let den := 3^(t+r)
    let num := 2^r * min (3^t) (6*K)
    (r = 0 ∨ 6*K < 3^t) →
    (∀ (N : Nat) (f : Fin N → Finset (V → Fin 3)), 0 < N →
      (∀ j, (f j).card ≤ K) → ∃ G, positive G ∧ den * wins N f G ≤ num * N) ∧
    (∃ (N : Nat) (f : Fin N → Finset (V → Fin 3)), 0 < N ∧
      (∀ j, (f j).card ≤ K) ∧ ∀ G, positive G → num * N ≤ den * wins N f G) ∧
    (r = 0 → ((∃ A : Finset (V → Fin 3), A.card ≤ K ∧
      ∀ G, extendsBase G → (accepts G A ↔ ∃ c, proper G c)) ↔ 3^t ≤ 6*K))) := by
  classical
  intro t ht m H b lp hb r W ext pr pos acc wins K den num cond
  have U : ∀ (N : Nat) (f : Fin N → Finset (W → Fin 3)), 0 < N →
      (∀ j, (f j).card ≤ K) → ∃ G, pos G ∧ den * wins N f G ≤ num * N := by
    intro N f _ hk
    obtain ⟨s,hs⟩ := upper ht b (fun i => (hb i).1) f hk cond
    refine ⟨graph (color b s),⟨?_,color b s,fun _ _ h => h⟩,hs⟩
    intro i u v h
    exact (s.1 i).injective.ne ((hb i).2.1 u v h)
  have L : ∃ (N : Nat) (f : Fin N → Finset (W → Fin 3)), 0 < N ∧
      (∀ j, (f j).card ≤ K) ∧ ∀ G, pos G → num * N ≤ den * wins N f G := by
    obtain ⟨N,f,hn,hk,hl⟩ := lower ht b K r
    refine ⟨N,f,hn,hk,?_⟩
    rintro G ⟨he,c,hc⟩
    apply hl G c hc
    intro i
    apply (hb i).2.2
    exact fun u v h => hc _ _ (he i u v h)
  refine ⟨U,L,?_⟩
  intro hr
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hd : den = 3^t := by simp [den,hr]
  have hn : num = min (3^t) (6*K) := by simp [num,hr]
  constructor
  · rintro ⟨A,hk,ha⟩
    obtain ⟨G,⟨he,hc⟩,hu⟩ := U 1 (fun _ => A) Nat.zero_lt_one (fun _ => hk)
    have hA := (ha G he).2 hc
    have full : wins 1 (fun _ => A) G = 1 := by
      dsimp only [wins]
      simp [hA]
    rw [full,hd,hn] at hu
    exact (by simpa only [Nat.mul_one] using hu : 3^t ≤ min (3^t) (6*K)).trans (min_le_right _ _)
  · intro hk
    obtain ⟨N,f,hN,hf,hl⟩ := L
    let j : Fin N := ⟨0,hN⟩
    refine ⟨f j,hf j,fun G he => ⟨fun ⟨c,hc,_⟩ => ⟨c,hc⟩,?_⟩⟩
    intro hc
    have hh := hl G ⟨he,hc⟩
    rw [hd,hn,min_eq_left hk] at hh
    have hle := Nat.le_of_mul_le_mul_left hh (by positivity)
    have allj : (Finset.univ.filter (fun j => acc G (f j))) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset ..)
      simpa only [Finset.card_univ,Fintype.card_fin] using hle
    have hj : j ∈ Finset.univ.filter (fun j => acc G (f j)) := by rw [allj]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hj).2
