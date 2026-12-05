import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1987_aux

open Finset

private abbrev W (k : ℕ) := Fin k → Bool
private abbrev Mask (k : ℕ) := Finset (Fin k × Bool)

private def pins {k : ℕ} (w : W k) (p : Mask k) : Prop :=
  ∀ f ∈ p, w f.1 = f.2

private noncomputable def pay {k : ℕ} (P : Finset (Mask k)) (w : W k) (i : Fin k) :
    Finset (Mask k) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  P.filter (fun p => (i,w i) ∈ p ∧ pins w p)

private noncomputable def worlds {k : ℕ} (p : Mask k) : Finset (W k) :=
  @Finset.filter _ (fun w => pins w p) (fun w => Classical.propDecidable (pins w p))
    (univ : Finset (W k))

private theorem mem_pay {k : ℕ} {P : Finset (Mask k)} {w : W k} {i : Fin k} {p : Mask k} :
    p ∈ pay P w i ↔ p ∈ P ∧ (i,w i) ∈ p ∧ pins w p := by
  classical simp [pay]

private theorem dom_card {k : ℕ} {w : W k} {p : Mask k} (hp : pins w p) :
    (p.image Prod.fst).card = p.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  exact Prod.ext he ((hp x hx).symm.trans ((congrArg w he).trans (hp y hy)))

private theorem pinned {k : ℕ} {p : Mask k} {w : W k} (hw : pins w p) (z : W k) :
    pins z p ↔ ∀ i ∈ p.image Prod.fst, z i = w i := by
  constructor
  · intro hz i hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    exact (hz f hf).trans (hw f hf).symm
  · intro hz f hf
    exact (hz f.1 (mem_image_of_mem _ hf)).trans (hw f hf)

private theorem worlds_card {k : ℕ} {p : Mask k} (hw : ∃ w : W k, pins w p) :
    (worlds p).card = 2^(k-p.card) := by
  classical
  obtain ⟨w,hw⟩ := hw
  let D := p.image Prod.fst
  let e : ↥(worlds p) ≃ (↥(Dᶜ) → Bool) :=
    { toFun := fun z i => z.val i.val
      invFun := fun q =>
        ⟨fun i => if hi : i ∈ D then w i else q ⟨i,mem_compl.mpr hi⟩, by
          apply mem_filter.mpr
          refine ⟨mem_univ _, (pinned hw _).mpr ?_⟩
          intro i hi
          change i ∈ D at hi
          simp [hi]⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext i
        have hz := (pinned hw z.val).mp (mem_filter.mp z.property).2
        by_cases h : i ∈ D
        · simpa [h] using (hz i h).symm
        · simp [h]
      right_inv := by
        intro q
        funext i
        have hi := mem_compl.mp i.property
        simp [hi] }
  have h := Fintype.card_congr e
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, card_compl,
    Fintype.card_fin, D, dom_card hw] using h

private noncomputable def mark {k : ℕ} (w : W k) (i : Fin k) (p : Mask k) : ℕ :=
  @ite ℕ ((i,w i) ∈ p ∧ pins w p) (Classical.propDecidable _) 1 0

private theorem tally_word {k : ℕ} (w : W k) (p : Mask k) :
    (∑ i : Fin k, mark w i p) = @ite ℕ (pins w p) (Classical.propDecidable _) p.card 0 := by
  classical
  by_cases hw : pins w p
  · simp only [mark, hw, and_true, ite_true]
    rw [← card_filter]
    have h : (univ.filter (fun i => (i,w i) ∈ p)) = p.image Prod.fst := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · intro hi
        exact mem_image_of_mem Prod.fst hi
      · intro hi
        obtain ⟨⟨i,v⟩,hv,rfl⟩ := mem_image.mp hi
        simpa [hw (i,v) hv] using hv
    rw [h, dom_card hw]
  · simp [mark, hw]

private theorem tally {k : ℕ} (P : Finset (Mask k)) :
    (∑ w : W k, ∑ i : Fin k, (pay P w i).card) =
      ∑ p ∈ P, (worlds p).card*p.card := by
  classical
  calc
    _ = ∑ w : W k, ∑ i : Fin k, ∑ p ∈ P, mark w i p := by
      simp only [pay, card_filter, mark]
    _ = ∑ w : W k, ∑ p ∈ P, ∑ i : Fin k, mark w i p := by
      exact sum_congr rfl (fun w _ => sum_comm)
    _ = ∑ p ∈ P, ∑ w : W k, ∑ i : Fin k, mark w i p := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      simp_rw [tally_word]
      rw [← sum_filter]
      simp [worlds]

private theorem small_cost (s : ℕ) :
    2*s ≤ 2^s ∧ (2*s = 2^s → s = 1 ∨ s = 2) := by
  have h : ∀ u : ℕ, 2*(u+3) < 2^(u+3) := by
    intro u
    induction u with
    | zero => decide
    | succ u ih =>
      rw [show u+1+3 = (u+3)+1 by omega, pow_succ]
      omega
  rcases s with _ | _ | _ | s
  · decide
  · decide
  · decide
  · have hh := h s
    change 2*(s+3) ≤ 2^(s+3) ∧ (2*(s+3) = 2^(s+3) → _)
    omega

private theorem cap (k s : ℕ) (hk : 0 < k) (hs : s ≤ k) :
    2^(k-s)*s ≤ 2^(k-1) ∧ (2^(k-s)*s = 2^(k-1) → s=1 ∨ s=2) := by
  have e₁ : 2^(k-s)*2^s = (2:ℕ)^k := by rw [← pow_add, Nat.sub_add_cancel hs]
  have e₂ : (2:ℕ)^k = 2^(k-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have h := (small_cost s).1
  have mul := Nat.mul_le_mul_left (2^(k-s)) h
  rw [e₁,e₂] at mul
  simp only [Nat.mul_left_comm _ 2, Nat.mul_comm _ 2] at mul
  constructor
  · omega
  · intro e
    apply (small_cost s).2
    apply mul_left_cancel₀ (by positivity : (2:ℕ)^(k-s) ≠ 0)
    rw [e₁,e₂]
    calc
      2^(k-s)*(2*s) = (2^(k-s)*s)*2 := by ring
      _ = _ := by rw [e]

private theorem pointwise {ι : Type} {S : Finset ι} {f g : ι → ℕ}
    (hle : ∀ i ∈ S, f i ≤ g i) (he : ∑ i ∈ S, f i = ∑ i ∈ S, g i) :
    ∀ i ∈ S, f i = g i := by
  intro i hi
  by_contra h
  have H := sum_lt_sum hle ⟨i,hi,lt_of_le_of_ne (hle i hi) h⟩
  exact (ne_of_lt H) he

private theorem exact_loads {k : ℕ} (hk : 0 < k) (P : Finset (Mask k)) (t : ℕ)
    (compatible : ∀ p ∈ P, ∃ w : W k, pins w p)
    (lower : ∀ w i, t ≤ (pay P w i).card) :
    2*k*t ≤ P.card ∧ (P.card = 2*k*t →
      (∀ p ∈ P, p.card = 1 ∨ p.card = 2) ∧ ∀ w i, (pay P w i).card = t) := by
  classical
  let C := 2^(k-1)
  let score := ∑ w : W k, ∑ i : Fin k, (pay P w i).card
  have hbound (p : Mask k) (hp : p ∈ P) :
      (worlds p).card*p.card ≤ C ∧ ((worlds p).card*p.card = C → p.card=1 ∨ p.card=2) := by
    obtain ⟨w,hw⟩ := compatible p hp
    have hpk : p.card ≤ k := by
      rw [← dom_card hw]
      simpa using (card_le_univ (p.image Prod.fst))
    rw [worlds_card ⟨w,hw⟩]
    exact cap k p.card hk hpk
  have h2 : (2:ℕ)^k = 2*C := by
    unfold C
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1≤k)]
  have hl : (2*k*t)*C ≤ score := calc
    (2*k*t)*C = ∑ w : W k, ∑ _i : Fin k, t := by simp [h2, Nat.mul_assoc]; ring
    _ ≤ score := sum_le_sum (fun w _ => sum_le_sum (fun i _ => lower w i))
  have hu : score ≤ P.card*C := by
    unfold score
    rw [tally]
    calc
      _ ≤ ∑ _p ∈ P, C := sum_le_sum (fun p hp => (hbound p hp).1)
      _ = _ := by simp
  refine ⟨Nat.le_of_mul_le_mul_right (hl.trans hu) (by positivity), ?_⟩
  intro he
  have hh : score = P.card*C := le_antisymm hu (he ▸ hl)
  have hh' : (∑ w : W k, ∑ _i : Fin k, t) = score := by
    rw [hh,he]
    simp [h2, Nat.mul_assoc]
    ring
  refine ⟨?_,?_⟩
  · have hpEq : (∑ p ∈ P, (worlds p).card*p.card) = ∑ _p ∈ P, C := by
      rw [← tally]
      simpa [score, Nat.nsmul_eq_mul] using hh
    intro p hp
    exact (hbound p hp).2 (pointwise (fun p hp => (hbound p hp).1) hpEq p hp)
  · intro w i
    have hi := pointwise (fun w _ => sum_le_sum (fun i _ => lower w i)) hh' w (mem_univ w)
    exact (pointwise (fun i _ => lower w i) hi i (mem_univ i)).symm

private def rootPair {k : ℕ} (i j : Fin k) (v u : Bool) : Mask k := {(i,v),(j,u)}

private theorem pair_swap {k : ℕ} (i j : Fin k) (v u : Bool) :
    rootPair i j v u = rootPair j i u v := by simp [rootPair, pair_comm]

private theorem pair_card {k : ℕ} {i j : Fin k} (hij : i ≠ j) (v u : Bool) :
    (rootPair i j v u).card = 2 := by simp [rootPair, hij]

private theorem pair_pin {k : ℕ} {P : Finset (Mask k)} (w : W k) (i j : Fin k) :
    rootPair i j (w i) (w j) ∈ pay P w i ↔ rootPair i j (w i) (w j) ∈ P := by
  rw [mem_pay]
  simp [pins,rootPair]

private theorem pair_fill {k : ℕ} {p : Mask k} {i j : Fin k} {v u : Bool}
    (hij : i ≠ j) (hcard : p.card ≤ 2) (hi : (i,v) ∈ p) (hj : (j,u) ∈ p) :
    p = rootPair i j v u := by
  symm
  apply eq_of_subset_of_card_le
  · simp [rootPair, insert_subset_iff, hi,hj]
  · simpa [pair_card hij] using hcard

private theorem flip_pair {k t : ℕ} {P : Finset (Mask k)}
    (sz : ∀ p ∈ P, p.card ≤ 2) (constPay : ∀ w i, (pay P w i).card = t)
    {i j : Fin k} (hij : i ≠ j) (w z : W k) (same : ∀ l, l ≠ j → w l = z l) :
    rootPair i j (w i) (w j) ∈ P ↔ rootPair i j (z i) (z j) ∈ P := by
  classical
  have incl (w z : W k) (same : ∀ l, l ≠ j → w l = z l) :
      (pay P w i).erase (rootPair i j (w i) (w j)) ⊆
      (pay P z i).erase (rootPair i j (z i) (z j)) := by
    intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    obtain ⟨hp,hi,hwp⟩ := mem_pay.mp hp
    have avoid : ∀ f ∈ p, f.1 ≠ j := by
      intro f hf hfj
      have he : f = (j,w j) := Prod.ext hfj ((hwp f hf).symm.trans (congrArg w hfj))
      exact hne (pair_fill hij (sz p hp) hi (he ▸ hf))
    apply mem_erase.mpr
    constructor
    · intro he
      exact avoid (j,z j) (he ▸ (by simp [rootPair] : (j,z j) ∈ rootPair i j (z i) (z j))) rfl
    · refine mem_pay.mpr ⟨hp, ?_, ?_⟩
      · rwa [← same i hij]
      · intro f hf
        exact (same f.1 (avoid f hf)).symm.trans (hwp f hf)
  have he := Subset.antisymm (incl w z same) (incl z w (fun l hl => (same l hl).symm))
  have hc := congrArg Finset.card he
  rw [← pair_pin w i j, ← pair_pin z i j]
  by_cases hw : rootPair i j (w i) (w j) ∈ pay P w i <;>
    by_cases hz : rootPair i j (z i) (z j) ∈ pay P z i
  · simp [hw,hz]
  · rw [card_erase_of_mem hw, erase_eq_of_notMem hz, constPay, constPay] at hc
    have hp := card_pos.mpr ⟨_,hw⟩
    rw [constPay] at hp
    omega
  · rw [erase_eq_of_notMem hw, card_erase_of_mem hz, constPay, constPay] at hc
    have hp := card_pos.mpr ⟨_,hz⟩
    rw [constPay] at hp
    omega
  · simp [hw,hz]

private theorem rectangle {k t : ℕ} {P : Finset (Mask k)}
    (sz : ∀ p ∈ P, p.card ≤ 2) (constPay : ∀ w i, (pay P w i).card = t)
    {i j : Fin k} (hij : i ≠ j) (v u v' u' : Bool) :
    rootPair i j v u ∈ P ↔ rootPair i j v' u' ∈ P := by
  have changeSecond (i j : Fin k) (hij : i ≠ j) (v u u' : Bool) :
      rootPair i j v u ∈ P ↔ rootPair i j v u' ∈ P := by
    let w : W k := fun l => if l = i then v else u
    let z : W k := fun l => if l = j then u' else w l
    have hh := flip_pair sz constPay hij w z (fun l hl => by simp [z,hl])
    simpa [w,z,hij,hij.symm] using hh
  calc
    rootPair i j v u ∈ P ↔ rootPair i j v u' ∈ P := changeSecond i j hij v u u'
    _ ↔ rootPair i j v' u' ∈ P := by
      rw [pair_swap i j v u', pair_swap i j v' u']
      exact changeSecond j i hij.symm u' v v'

private theorem shape {k t : ℕ} (P : Finset (Mask k))
    (compatible : ∀ p ∈ P, ∃ w : W k, pins w p)
    (sz : ∀ p ∈ P, p.card = 1 ∨ p.card = 2) (constPay : ∀ w i, (pay P w i).card = t) :
    ∃ (A : Finset (Fin k)) (G : Fin k → Finset (Fin k)),
      (∀ i, i ∉ G i) ∧ (∀ i j, j ∈ G i ↔ i ∈ G j) ∧
      (∀ i, (G i).card + (if i ∈ A then 1 else 0) = t) ∧
      ∀ p : Mask k, p ∈ P ↔
        (∃ i ∈ A, ∃ v : Bool, p = {(i,v)}) ∨
        (∃ i j, j ∈ G i ∧ ∃ v u : Bool, p = {(i,v),(j,u)}) := by
  classical
  let A := univ.filter (fun i : Fin k => ({(i,false)} : Mask k) ∈ P)
  let G := fun i : Fin k => univ.filter (fun j => i ≠ j ∧ rootPair i j false false ∈ P)
  have rect := @rectangle k t P (fun p hp => by have := sz p hp; omega) constPay
  have memG (i j : Fin k) : j ∈ G i ↔ i ≠ j ∧ rootPair i j false false ∈ P := by simp [G]
  have ratio (w : W k) (i : Fin k) :
      (G i).card + (if ({(i,w i)} : Mask k) ∈ P then 1 else 0) = t := by
    let F := fun j => rootPair i j (w i) (w j)
    let E := (G i).image F
    let U := ({({(i,w i)} : Mask k)} : Finset (Mask k)).filter (fun p => p ∈ P)
    have disj : Disjoint E U := by
      rw [disjoint_left]
      intro p hp hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
      have he : F j = ({(i,w i)} : Mask k) := mem_singleton.mp (mem_filter.mp hu).1
      have hh := pair_card ((memG i j).mp hj).1 (w i) (w j)
      change (F j).card = 2 at hh
      simp [he] at hh
    have hE : E.card = (G i).card := by
      apply card_image_of_injOn
      intro u hu v hv he
      have hh : (u,w u) ∈ F v := he ▸ (by simp [F,rootPair] : (u,w u) ∈ F u)
      have H : (u,w u) = (i,w i) ∨ (u,w u) = (v,w v) := by
        simpa only [F,rootPair,mem_insert,mem_singleton] using hh
      rcases H with h | h
      · exact (((memG i u).mp hu).1 (congrArg Prod.fst h).symm).elim
      · exact congrArg Prod.fst h
    have hU : U.card = (if ({(i,w i)} : Mask k) ∈ P then 1 else 0) := by
      change (({({(i,w i)} : Mask k)} : Finset (Mask k)).filter (fun p => p ∈ P)).card = _
      rw [card_filter, sum_singleton]
    have hbank : pay P w i = E ∪ U := by
      ext p
      rw [mem_union]
      constructor
      · intro hp
        obtain ⟨hp,hi,hp'⟩ := mem_pay.mp hp
        rcases sz p hp with h₁ | h₂
        · have he : p = {(i,w i)} := by
            symm
            exact eq_of_subset_of_card_le (by simpa using hi) (by simp [h₁])
          subst p
          exact Or.inr (mem_filter.mpr ⟨mem_singleton_self _,hp⟩)
        · obtain ⟨⟨j,u⟩,hj,hn⟩ := exists_mem_notMem_of_card_lt_card
            (s := {((i,w i) : Fin k × Bool)}) (t := p) (by simp [h₂])
          have hwu := hp' (j,u) hj
          have hij : i ≠ j := by
            intro he
            subst j
            exact hn (by simp [hwu])
          have he : p = F j := pair_fill hij h₂.le hi (by simpa only [hwu] using hj)
          exact Or.inl (mem_image.mpr ⟨j,(memG i j).mpr ⟨hij,
            (rect hij _ _ _ _).mp (he ▸ hp)⟩,he.symm⟩)
      · rintro (hp | hp)
        · obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
          obtain ⟨hij,hj⟩ := (memG i j).mp hj
          exact (pair_pin w i j).mpr ((rect hij _ _ _ _).mpr hj)
        · obtain ⟨he,hp⟩ := mem_filter.mp hp
          have h := mem_singleton.mp he
          subst p
          exact mem_pay.mpr ⟨hp, by simp, by simp [pins]⟩
    rw [← hE, ← hU, ← card_union_of_disjoint disj, ← hbank, constPay]
  have unary (i : Fin k) (v : Bool) : ({(i,v)} : Mask k) ∈ P ↔ i ∈ A := by
    have h := ratio (fun _ => v) i
    have h' := ratio (fun _ => false) i
    simp only [A, mem_filter, mem_univ, true_and]
    by_cases h₁ : ({(i,v)} : Mask k) ∈ P <;>
      by_cases h₂ : ({(i,false)} : Mask k) ∈ P <;> simp_all
  refine ⟨A,G,fun i h => ((memG i i).mp h).1 rfl,?_,?_,?_⟩
  · intro i j
    simp only [memG]
    rw [pair_swap i j false false]
    exact and_congr_left' ne_comm
  · intro i
    have h := ratio (fun _ => false) i
    simpa [A] using h
  · intro p
    constructor
    · intro hp
      rcases sz p hp with h | h
      · obtain ⟨⟨i,v⟩,rfl⟩ := card_eq_one.mp h
        exact Or.inl ⟨i,(unary i v).mp hp,v,rfl⟩
      · obtain ⟨⟨i,v⟩,⟨j,u⟩,hne,rfl⟩ := card_eq_two.mp h
        obtain ⟨w,hw⟩ := compatible _ hp
        have hiv := hw (i,v) (by simp)
        have hju := hw (j,u) (by simp)
        have hij : i ≠ j := fun e =>
          hne (Prod.ext e (hiv.symm.trans ((congrArg w e).trans hju)))
        exact Or.inr ⟨i,j,(memG i j).mpr ⟨hij,(rect hij v u false false).mp hp⟩,v,u,rfl⟩
    · rintro (⟨i,hi,v,rfl⟩ | ⟨i,j,hj,v,u,rfl⟩)
      · exact (unary i v).mpr hi
      · obtain ⟨hij,hh⟩ := (memG i j).mp hj
        exact (rect hij v u false false).mpr hh

end PEqualNP.Outside.L_lib_1987_aux

theorem PEqualNP.Outside.L_lib_1987 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, 0 < k →
  let W := Fin k → Bool
  let Mask := Finset (Fin k × Bool)
  let pins := fun (w : W) (p : Mask) => ∀ f ∈ p, w f.1 = f.2
  ∀ P : Finset Mask, (∀ p ∈ P, ∃ w : W, pins w p) →
    let pay := fun (w : W) (i : Fin k) =>
      (P.filter (fun p => (i,w i) ∈ p ∧ pins w p)).card
    ∀ t : Nat, 0 < t → (∀ w i, t ≤ pay w i) →
      2*k*t ≤ P.card ∧ (P.card = 2*k*t →
        ∃ (A : Finset (Fin k)) (G : Fin k → Finset (Fin k)),
          (∀ i, i ∉ G i) ∧ (∀ i j, j ∈ G i ↔ i ∈ G j) ∧
          (∀ i, (G i).card + (if i ∈ A then 1 else 0) = t) ∧
          ∀ p : Mask, p ∈ P ↔
            (∃ i ∈ A, ∃ v : Bool, p = {(i,v)}) ∨
            (∃ i j, j ∈ G i ∧ ∃ v u : Bool, p = {(i,v),(j,u)})) := by
  open PEqualNP.Outside.L_lib_1987_aux in
  intro k hk W Mask pins P hc f t ht hl
  obtain ⟨h,he⟩ := exact_loads hk P t hc hl
  refine ⟨h, ?_⟩
  intro hh
  obtain ⟨A,G,hni,hsym,hd,hp⟩ := shape P hc (he hh).1 (he hh).2
  refine ⟨A,G,hni,hsym,?_,?_⟩
  · intro i
    by_cases hi : i ∈ A <;> simpa [hi] using hd i
  · have hdec : (fun a b : Fin k × Bool => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin k × Bool)) := Subsingleton.elim _ _
    rw [hdec]
    exact hp
