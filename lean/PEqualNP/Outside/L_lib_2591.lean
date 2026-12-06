import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2591_aux

private noncomputable def high {P : Type} (H : Finset (P → Bool)) (p : P) :=
  letI : ∀ A : Prop, Decidable A := Classical.propDecidable
  H.filter (fun x => x p=true)

private lemma high_mem {P : Type} (H : Finset (P → Bool)) (p : P) (x : P → Bool) :
    x∈high H p ↔ x∈H ∧ x p=true := by
  letI : ∀ A : Prop, Decidable A := Classical.propDecidable
  simp [high]

private structure Profile {P : Type} (H : Finset (P → Bool)) (a : ℕ) : Prop where
  pos : 0<a
  sparse : 3*a<H.card
  count : ∀ p, (high H p).card=a
  distinguish : ∀ p q : P, p≠q → ∃ x∈H,x p≠x q

private lemma family_nonempty {P : Type} {H : Finset (P → Bool)} {a : ℕ}
    (h : Profile H a) : H.Nonempty := Finset.card_pos.mp (by have := h.sparse; omega)

private lemma on {P : Type} {H : Finset (P → Bool)} {a : ℕ} (h : Profile H a) (p : P) :
    ∃ x∈H, x p=true := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(high H p).card by rw [h.count]; exact h.pos)
  exact ⟨x,(high_mem H p x).1 hx⟩

private lemma three_off {P : Type} {H : Finset (P → Bool)} {a : ℕ} (h : Profile H a) (p q r : P) :
    ∃ x∈H, x p=false ∧ x q=false ∧ x r=false := by
  classical
  let T := (high H p ∪ high H q) ∪ high H r
  have ht : T.card≤3*a := by
    have e₁ := Finset.card_union_le (high H p ∪ high H q) (high H r)
    have e₂ := Finset.card_union_le (high H p) (high H q)
    simp only [h.count] at e₁ e₂
    change ((high H p ∪ high H q) ∪ high H r).card≤_
    omega
  obtain ⟨x, hx, hn⟩ : ∃ x∈H, x∉T := by
    by_contra! hn
    exact (not_le_of_gt h.sparse) ((Finset.card_le_card hn).trans ht)
  have off (s : P) (hs : high H s ⊆ T) : x s=false := by
    apply Bool.eq_false_iff.mpr
    intro he
    exact hn (hs ((high_mem H s x).2 ⟨hx,he⟩))
  exact ⟨x,hx,off _ (fun _ ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht)),
    off _ (fun _ ht => Finset.mem_union_left _ (Finset.mem_union_right _ ht)),
    off _ (fun _ ht => Finset.mem_union_right _ ht)⟩

private lemma picked {P : Type} {H : Finset (P → Bool)} {a : ℕ} (h : Profile H a) (p : P) (b : Bool) :
    ∃ x∈H,x p=b := by
  cases b
  · obtain ⟨x,h,he⟩ := three_off h p p p
    exact ⟨x,h,he.1⟩
  · exact on h p

private lemma implications {P : Type} {H : Finset (P → Bool)} {a : ℕ} (h : Profile H a)
    {p q : P} (hl : ∀ x∈H, x p=true → x q=true) : p=q := by
  have hs : high H p ⊆ high H q := fun x hx => by
    obtain ⟨hh,hh'⟩ := (high_mem H p x).1 hx
    exact (high_mem H q x).2 ⟨hh,hl x hh hh'⟩
  have eq := Finset.eq_of_subset_of_card_le hs (by rw [h.count,h.count])
  by_contra hne
  obtain ⟨x,hx,hd⟩ := h.distinguish p q hne
  apply hd
  apply Bool.eq_iff_iff.mpr
  exact ⟨hl x hx,fun e => ((high_mem H p x).1 (eq.symm ▸ (high_mem H q x).2 ⟨hx,e⟩)).2⟩

private noncomputable def inc {A P : Type} (G : Finset A) (R : A → Finset P) (p : P) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  G.filter (fun a => p∈R a)

private lemma inc_mem {A P : Type} (G : Finset A) (R : A → Finset P) (p : P) (a : A) :
    a∈inc G R p ↔ a∈G ∧ p∈R a := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  simp [inc]

private lemma capacity {P A : Type} [Fintype P] (G : Finset A) (R : A → Finset P)
    (hcard : ∀ a∈G, (R a).card≤2) (hdegree : ∀ p, 0<(inc G R p).card)
    (hLow : ∀ a∈G, ∀ p∈R a, ∀ q∈R a,
      (inc G R p).card=1 → (inc G R q).card=1 → p=q)
    (hTwo : ∀ p, (inc G R p).card=2 → ∃ a∈inc G R p, ∀ q∈R a, (inc G R q).card≠1) :
    3*Fintype.card P≤4*G.card := by
  classical
  let L (p : P) := (inc G R p).card
  let scarce (a : A) := ∃ q∈R a,L q=1
  let z (a : A) (p : P) : ℕ := if p∈R a then
    if L p=1 then 3 else if scarce a then 1 else 2
    else 0
  have lower (a : A) (p : P) (hp : p∈R a) : 1≤z a p := by
    unfold z
    rw [ite_eq_left hp]
    split
    · decide
    · split <;> decide
  have col (p : P) : 3≤∑ a∈G,z a p := by
    have canonical : ∑ a ∈ inc G R p,z a p = ∑ a∈G,z a p := by
      have h : inc G R p=G.filter (fun a => p∈R a) := by ext a; simp [inc_mem]
      rw [h,Finset.sum_filter]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases h : p∈R a <;> simp [z,h]
    rw [← canonical]
    by_cases h : L p=1
    · obtain ⟨a,ha⟩ := Finset.card_pos.mp (hdegree p)
      have ho := (inc_mem G R p a).1 ha
      have hh : z a p=3 := by simp [z,ho.2,h]
      exact hh ▸ Finset.single_le_sum (fun a _ => Nat.zero_le (z a p)) ha
    · by_cases he : L p=2
      · obtain ⟨a,ha,hq⟩ := hTwo p he
        have scarce' : ¬ scarce a := fun ⟨q,hq',hL⟩ => hq q hq' hL
        have hh : z a p=2 := by simp [z, (inc_mem G R p a).1 ha |>.2,h,scarce']
        have opp : (inc G R p).card=2 := he
        obtain ⟨b,c,hbc,hand⟩ := Finset.card_eq_two.mp opp
        have memA : a=b ∨ a=c := by rw [hand] at ha; simpa using ha
        have hb : b∈inc G R p := by simp [hand]
        have hc : c∈inc G R p := by simp [hand]
        have lb := lower b p ((inc_mem G R p b).1 hb).2
        have lc := lower c p ((inc_mem G R p c).1 hc).2
        rw [hand,Finset.sum_insert (by simpa using hbc),Finset.sum_singleton]
        rcases memA with rfl | rfl <;> omega
      · have h₃ : 3≤L p := by have hpos := hdegree p; change 0<L p at hpos; omega
        calc
          _ ≤ ∑ _a ∈ inc G R p, (1 : ℕ) := by simpa [L] using h₃
          _ ≤ _ := Finset.sum_le_sum (fun a ha => lower a p ((inc_mem G R p a).1 ha).2)
  have row (a : A) (ha : a∈G) : (∑ p : P,z a p)≤4 := by
    have he : ∑ p ∈ R a, z a p = ∑ p : P, z a p := by
      have hs : R a=(Finset.univ : Finset P).filter (fun p => p∈R a) := by ext p; simp
      rw [hs,Finset.sum_filter]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases h : p∈R a <;> simp [z,h]
    rw [← he]
    by_cases h : scarce a
    · obtain ⟨p,hp,hL⟩ := h
      have hEq : z a p=3 := by simp [z,hp,hL]
      have rest (q : P) (hq : q∈(R a).erase p) : z a q=1 := by
        obtain ⟨ho,hq⟩ := Finset.mem_erase.mp hq
        have hd : L q≠1 := fun e => ho (hLow a ha q hq p hp e hL)
        simp only [z,hq,ite_true,hd,ite_false]
        simp [scarce,show ∃ j∈R a,L j=1 from ⟨p,hp,hL⟩]
      have hh : ∑ q ∈ (R a).erase p,z a q = ((R a).erase p).card := by
        trans ∑ _q ∈ (R a).erase p,(1:ℕ)
        · exact Finset.sum_congr rfl rest
        · simp
      have h₂ : ((R a).erase p).card≤1 := by rw [Finset.card_erase_of_mem hp]; have := hcard a ha; omega
      have he' := Finset.sum_erase_add (s := R a) (f := z a) hp
      rw [hh,hEq] at he'
      omega
    · have hz (p : P) (hp : p∈R a) : z a p=2 := by
        have h' : L p≠1 := fun e => h ⟨p,hp,e⟩
        simp [z,hp,h,h']
      calc
        _ = ∑ _p ∈ R a,(2:ℕ) := Finset.sum_congr rfl hz
        _ ≤ _ := by have he := hcard a ha; simp; omega
  calc
    3*Fintype.card P = ∑ _p : P,(3:ℕ) := by simp [mul_comm]
    _ ≤ ∑ p : P,∑ a∈G,z a p := Finset.sum_le_sum (fun p _ => col p)
    _ = ∑ a∈G,∑ p : P,z a p := Finset.sum_comm
    _ ≤ ∑ _a∈G,(4:ℕ) := Finset.sum_le_sum row
    _ = _ := by simp [mul_comm]

private noncomputable def sel {R : Type} (S : Finset R) (r : R) :=
  @decide (r∈S) (Classical.propDecidable _)

private lemma sel_true {R : Type} (S : Finset R) (r : R) : sel S r=true ↔ r∈S := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact ⟨of_decide_eq_true,decide_eq_true⟩

private def exactly {R : Type} (S F : Finset R) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (S ∩ F).card=1

private lemma unique {R : Type} (S F : Finset R) :
    exactly S F ↔ ∃ v∈F, sel S v=true ∧ ∀ r∈F, sel S r=true → r=v := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  constructor
  · intro h
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
    have hv' : v ∈ S∩F := hv.symm ▸ (Finset.mem_singleton_self _)
    refine ⟨v,(Finset.mem_inter.mp hv').2,(sel_true _ _).2 (Finset.mem_inter.mp hv').1,?_⟩
    intro r hr hs
    exact Finset.mem_singleton.mp (hv ▸ (Finset.mem_inter.mpr ⟨(sel_true _ _).1 hs,hr⟩))
  · rintro ⟨v,hv,hS,hu⟩
    apply Finset.card_eq_one.mpr
    refine ⟨v,?_⟩
    ext r
    simp only [Finset.mem_inter,Finset.mem_singleton]
    exact ⟨fun ⟨ha,hb⟩ => hu r hb ((sel_true _ _).2 ha),fun e => e.symm ▸ ⟨(sel_true _ _).1 hS,hv⟩⟩

private lemma anti_same {R : Type} (S F : Finset R) (h : exactly S F)
    {r t : R} (hr : r∈F) (ht : t∈F) (hu : sel S r=true) (hv : sel S t=true) : r=t := by
  obtain ⟨v,_,_,he⟩ := (unique S F).1 h
  exact (he r hr hu).trans (he t ht hv).symm

private lemma same_at {R : Type} {S T F : Finset R}
    (h : ∀ r∈F, sel S r=sel T r) : exactly S F → exactly T F := by
  intro he
  rw [unique] at he ⊢
  obtain ⟨r,hr,hs,hS⟩ := he
  exact ⟨r,hr,(h r hr).symm.trans hs,fun a ha ht => hS a ha ((h a ha).trans ht)⟩

private lemma opposite {R : Type} [DecidableEq R] (S : Finset R) (a b : R) (h : a≠b)
    (he : exactly S ({a,b} : Finset R)) : sel S b = !(sel S a) := by
  obtain ⟨r,hr,hs,hu⟩ := (unique _ _).1 he
  have hA : a ∈ ({a,b} : Finset R) := Finset.mem_insert_self _ _
  have hB : b ∈ ({a,b} : Finset R) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rcases Finset.mem_insert.mp hr with e | e
  · subst r
    have ht : sel S b=false := Bool.eq_false_iff.mpr (fun e => h ((hu b hB e).symm))
    simp [hs,ht]
  · have e' := Finset.mem_singleton.mp e
    subst r
    have ht : sel S a=false := Bool.eq_false_iff.mpr (fun e => h (hu a hA e))
    simp [hs,ht]

private def explains {R P : Type} (Y : Finset (Finset R)) (f : Finset R → P → Bool)
    (r : R) (p : P × Bool) : Prop :=
  ∀ S∈Y, sel S r=(f S p.1 == p.2)

private noncomputable def tag {R P : Type} (Y : Finset (Finset R)) (f : Finset R → P → Bool)
    (r : R) : Option (P × Bool) := by
  classical
  exact if h : ∃ p, explains Y f r p then some (Classical.choose h) else none

private lemma unique_tag {R P : Type} (Y : Finset (Finset R)) (f : Finset R → P → Bool)
    (H : Finset (P → Bool)) (a : ℕ)
    (h : Profile H a) (hInv : ∀ x∈H, ∃ S∈Y,f S=x)
    (r : R) (p q : P × Bool) (he : explains Y f r p) (he' : explains Y f r q) : p=q := by
  have ham (x : P → Bool) (hx : x∈H) : (x p.1 == p.2)=(x q.1 == q.2) := by
    obtain ⟨S,hS,rfl⟩ := hInv x hx
    exact (he S hS).symm.trans (he' S hS)
  have h₂ : p.2=q.2 := by
    obtain ⟨x,hx,h₁,h₂,_⟩ := three_off h p.1 q.1 q.1
    have hh := ham x hx
    rw [h₁,h₂] at hh
    cases hp : p.2 <;> cases hq : q.2 <;> simp_all
  have h₁ : p.1=q.1 := by
    apply implications h
    intro x hx hp
    have he := ham x hx
    rw [hp,h₂] at he
    cases hq : q.2 <;> cases heq : x q.1 <;> simp_all
  exact Prod.ext h₁ h₂

private lemma tag_spec {R P : Type} {Y : Finset (Finset R)} {f : Finset R → P → Bool}
    (H : Finset (P → Bool)) (a : ℕ) (h : Profile H a) (hInv : ∀ x∈H, ∃ S∈Y,f S=x)
    (r : R) (p : P × Bool) : tag Y f r=some p ↔ explains Y f r p := by
  classical
  unfold tag
  split
  · rename_i hx
    constructor
    · intro he
      exact (Option.some.inj he) ▸ Classical.choose_spec hx
    · intro he
      exact congrArg some (unique_tag Y f H a h hInv r _ _ (Classical.choose_spec hx) he)
  · rename_i h'
    exact ⟨fun he => by contradiction,fun he => (h' ⟨p,he⟩).elim⟩

private noncomputable def alter {R P : Type} (g : R → Option (P × Bool)) (D : Finset P)
    (S : Finset R) (r : R) : Bool := by
  classical
  exact match g r with
    | none => sel S r
    | some z => if z.1∈D then !(sel S r) else sel S r

private noncomputable def flip {R P : Type} [Fintype R] (g : R → Option (P × Bool)) (D : Finset P)
    (S : Finset R) : Finset R := by
  classical
  exact Finset.univ.filter (fun r => alter g D S r=true)

private lemma sel_flip {R P : Type} [Fintype R] (g : R → Option (P × Bool)) (D : Finset P)
    (S : Finset R) (r : R) : sel (flip g D S) r=alter g D S r := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp [flip,sel_true]

private lemma tag_observed {R P : Type} [Fintype R] (Y : Finset (Finset R))
    (f : Finset R → P → Bool) (H : Finset (P → Bool)) (a : ℕ) (h : Profile H a)
    (hInv : ∀ x∈H, ∃ S∈Y,f S=x)
    (obs : P → R) (sign : P → Bool)
    (hword : ∀ S p, f S p=(sel S (obs p) == sign p)) (S : Finset R) (D : Finset P) (p : P) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    f (flip (tag Y f) D S) p = (if p∈D then !(f S p) else f S p) := by
  classical
  have hu : explains Y f (obs p) (p,sign p) := by
    intro x _
    rw [hword]
    cases sign p <;> cases sel x (obs p) <;> rfl
  have he := (tag_spec H a h hInv (obs p) (p,sign p)).2 hu
  rw [hword,sel_flip,hword S p]
  by_cases h' : p∈D
  · simp only [alter,he,Prod.fst,h',ite_true]
    cases sign p <;> cases sel S (obs p) <;> rfl
  · simp [alter,he,h']

private lemma clash_of_two {R P : Type} (Y : Finset (Finset R)) (f : Finset R → P → Bool)
    (H : Finset (P → Bool)) (a : ℕ) (h : Profile H a) (hInv : ∀ x∈H, ∃ S∈Y,f S=x)
    (F : Finset R) (r s : R) (hr : r∈F) (hs : s∈F) (hrs : r≠s)
    (hF : ∀ S∈Y, exactly S F) {p q : P} {b c : Bool}
    (hrp : explains Y f r (p,b)) (hsq : explains Y f s (q,c)) :
    (p=q ∧ b≠c) ∨ (p≠q ∧ b=true ∧ c=true ∧
      ∀ S∈Y, f S p=true → f S q=false) := by
  have forb (x : P → Bool) (hx : x∈H) (hp : x p=b) (hq : x q=c) : False := by
    obtain ⟨S,hS,rfl⟩ := hInv x hx
    have ha : sel S r=true := by rw [hrp S hS]; simp [hp]
    have hb : sel S s=true := by rw [hsq S hS]; simp [hq]
    exact hrs (anti_same S F (hF S hS) hr hs ha hb)
  by_cases he : p=q
  · left
    refine ⟨he,fun h' => ?_⟩
    obtain ⟨x,hx,hp⟩ := picked h p b
    exact forb x hx hp (he ▸ h' ▸ hp)
  · right
    have hb' : b=true := by
      cases hb : b
      · cases hc : c
        · obtain ⟨x,hx,hp,hq,_⟩ := three_off h p q p
          exact (forb x hx (hp.trans hb.symm) (hq.trans hc.symm)).elim
        · have he' : q=p := implications h (fun x hx hq => by
            cases hp : x p
            · exact (forb x hx (hp.trans hb.symm) (hq.trans hc.symm)).elim
            · rfl)
          exact (he he'.symm).elim
      · rfl
    have hc' : c=true := by
      cases hc : c
      · have he' : p=q := implications h (fun x hx hp => by
          cases hq : x q
          · exact (forb x hx (hp.trans hb'.symm) (hq.trans hc.symm)).elim
          · rfl)
        exact (he he').elim
      · rfl
    refine ⟨he,hb',hc',fun S hS hp => Bool.eq_false_iff.mpr (fun hq => ?_)⟩
    have ha : sel S r=true := by rw [hrp S hS]; simp [hp,hb']
    have hb : sel S s=true := by rw [hsq S hS]; simp [hq,hc']
    exact hrs (anti_same S F (hF S hS) hr hs ha hb)

private lemma cmp_ne (a b c : Bool) (h : b≠c) : (a==b)≠(a==c) := by decide +revert

private lemma not_flip_sign (a b : Bool) : (!(a == b)) = (a == (!b)) := by decide +revert

private lemma not_of_ne (a b : Bool) (h : a≠b) : (!a)=b := by decide +revert

private lemma swapped {R : Type} [DecidableEq R] (F S T : Finset R) (r s : R)
    (hr : r∈F) (hs : s∈F) (hS : exactly S F)
    (he : ∀ i∈F, sel T i = sel S (Equiv.swap r s i)) : exactly T F := by
  have hMem (i : R) (hi : i∈F) : Equiv.swap r s i∈F := by
    by_cases hr' : i=r
    · simpa [hr'] using hs
    · by_cases hs' : i=s
      · simpa [hs'] using hr
      · rwa [Equiv.swap_apply_of_ne_of_ne hr' hs']
  obtain ⟨x,hx,hOn,hu⟩ := (unique _ _).1 hS
  refine (unique _ _).2 ⟨Equiv.swap r s x,hMem x hx,?_,?_⟩
  · rw [he _ (hMem x hx),Equiv.swap_apply_self]
    exact hOn
  · intro j hj hOn'
    have he' := hu _ (hMem j hj) ((he j hj).symm.trans hOn')
    exact (Equiv.swap r s).injective (by simpa using he')

private def flip_ok {P : Type} [DecidableEq P] (A D : Finset P) (w : P → Bool) : Prop :=
  Disjoint A D ∨ ∃ p q, p≠q ∧ A={p,q} ∧ p∈D ∧ q∈D ∧ w p≠w q

private lemma local_status {R P : Type} [Fintype R] [DecidableEq R] [DecidableEq P]
    (Y : Finset (Finset R)) (f : Finset R → P → Bool) (H : Finset (P → Bool)) (a : ℕ)
    (h : Profile H a) (hInv : ∀ x∈H, ∃ S∈Y,f S=x)
    (F : Finset R) (hF : ∀ S∈Y, exactly S F) (hCap : F.card≤3) :
    ∃ A : Finset P, A.card≤2 ∧ (A.Nonempty → F.card=3) ∧
      (∀ p∈A, ∀ q∈A, p≠q → ∀ S∈Y, f S p=true → f S q=false) ∧
      ∀ S∈Y, ∀ D, flip_ok A D (f S) → exactly (flip (tag Y f) D S) F := by
  classical
  let g := tag Y f
  have interp (r : R) (p : P × Bool) : g r=some p ↔ explains Y f r p :=
    tag_spec H a h hInv r p
  have unchanged (S : Finset R) (D : Finset P) (r : R) (h : g r=none) :
      sel (flip g D S) r=sel S r := by rw [sel_flip]; simp [alter,h]
  have mark (S : Finset R) (D : Finset P) (r : R) (p : P) (b : Bool) (h : g r=some (p,b)) :
      sel (flip g D S) r=(if p∈D then !sel S r else sel S r) := by
    rw [sel_flip]
    simp [alter,h]
  by_cases any : ∃ r∈F, ∃ z, g r=some z
  · obtain ⟨r,hr,⟨p,b⟩,gr⟩ := any
    have eR := (interp r (p,b)).1 gr
    by_cases many : ∃ s∈F, s≠r ∧ ∃ z, g s=some z
    · obtain ⟨s,hs,hsr,⟨q,c⟩,gs⟩ := many
      have eS := (interp s (q,c)).1 gs
      have pair := clash_of_two Y f H a h hInv F r s hr hs (Ne.symm hsr) hF eR eS
      rcases pair with ⟨e,hbc⟩ | ⟨hpq,hb,hc,hex⟩
      · subst q
        have diff (S : Finset R) (hy : S∈Y) : sel S r≠sel S s := by
          rw [eR S hy,eS S hy]
          exact cmp_ne (f S p) b c hbc
        have noOther (j : R) (hj : j∈F) (hr' : j≠r) (hs' : j≠s) : g j=none := by
          cases he : g j with
          | none => rfl
          | some t =>
            obtain ⟨x,hx,hp⟩ := picked h t.1 t.2
            obtain ⟨S,hY,hrw⟩ := hInv x hx
            have ht : sel S j=true := by rw [(interp j t).1 he S hY,hrw,hp]; simp
            by_cases hx : sel S r=true
            · exact (hr' (anti_same S F (hF S hY) hj hr ht hx)).elim
            · have hx' : sel S s=true := by
                cases ee : sel S s
                · exact (diff S hY ((Bool.eq_false_iff.mpr hx).trans ee.symm)).elim
                · rfl
              exact (hs' (anti_same S F (hF S hY) hj hs ht hx')).elim
        refine ⟨∅,by simp,by simp,by simp,?_⟩
        intro S hS D _
        by_cases hp : p∈D
        · apply swapped F S _ r s hr hs (hF S hS)
          intro j hj
          by_cases h : j=r
          · subst j
            rw [mark S D _ _ _ gr,if_pos hp,Equiv.swap_apply_left]
            exact not_of_ne _ _ (diff S hS)
          · by_cases h' : j=s
            · subst j
              rw [mark S D _ _ _ gs,if_pos hp,Equiv.swap_apply_right]
              exact not_of_ne _ _ (Ne.symm (diff S hS))
            · rw [unchanged S D j (noOther j hj h h'),Equiv.swap_apply_of_ne_of_ne h h']
        · apply same_at (fun j hj => ?_) (hF S hS)
          by_cases he : j=r
          · subst j
            rw [mark S D _ _ _ gr,if_neg hp]
          · by_cases hs' : j=s
            · subst j
              rw [mark S D _ _ _ gs,if_neg hp]
            · exact (unchanged S D j (noOther j hj he hs')).symm
      · have none (x : R) (hx : x∈F) (hr' : x≠r) (hs' : x≠s) : g x=none := by
          cases he : g x with
          | none => rfl
          | some z =>
            have explainZ := (interp x z).1 he
            have hz : z.2=true := by
              by_cases e : p=z.1
              · have neq : q≠z.1 := fun h' => hpq (e.trans h'.symm)
                have he' := clash_of_two Y f H a h hInv F s x hs hx hs'.symm hF eS explainZ
                exact ((he'.resolve_left (fun h' => neq h'.1)).2.2.1)
              · have he' := clash_of_two Y f H a h hInv F r x hr hx hr'.symm hF eR explainZ
                exact ((he'.resolve_left (fun h' => e h'.1)).2.2.1)
            have hEq : F={r,s,x} := by
              symm
              apply Finset.eq_of_subset_of_card_le
              · intro j hj
                simp only [Finset.mem_cons,Finset.mem_insert,Finset.mem_singleton] at hj
                rcases hj with rfl | rfl | rfl <;> assumption
              · simpa [hsr.symm,hr'.symm,hs'.symm] using hCap
            obtain ⟨w,hw,hp',hq',hz'⟩ := three_off h p q z.1
            obtain ⟨S,hS,heW⟩ := hInv w hw
            obtain ⟨j,hj,hjS,_⟩ := (unique _ _).1 (hF S hS)
            rw [hEq] at hj
            simp only [Finset.mem_insert,Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl
            · simp [eR S hS,hb,heW,hp'] at hjS
            · simp [eS S hS,hc,heW,hq'] at hjS
            · simp [explainZ S hS,hz,heW,hz'] at hjS
        have exactCard : F.card=3 := by
          by_contra h
          have hh : F.card≤2 := by omega
          have hEq : F={r,s} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht
              · exact hr
              · rw [Finset.mem_singleton.mp ht]
                exact hs
            · simpa [hsr.symm] using hh
          obtain ⟨w,hw,hp,hq,_⟩ := three_off (by assumption : Profile H a) p q p
          obtain ⟨S,hS,he⟩ := hInv w hw
          obtain ⟨j,hj,hjS,_⟩ := (unique _ _).1 (hF S hS)
          rw [hEq] at hj
          simp only [Finset.mem_insert,Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · simp [eR S hS,hb,he,hp] at hjS
          · simp [eS S hS,hc,he,hq] at hjS
        have forbid (S : Finset R) (hS : S∈Y) :
            f S p=true → f S q=false := hex S hS
        refine ⟨{p,q},Finset.card_le_two,fun _ => exactCard,?_,?_⟩
        · intro p' hp' q' hq' hn S hS hY
          simp only [Finset.mem_insert,Finset.mem_singleton] at hp' hq'
          rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
          · exact (hn rfl).elim
          · exact forbid S hS hY
          · apply Bool.eq_false_iff.mpr
            intro hZ
            exact Bool.false_ne_true ((forbid S hS hZ).symm.trans hY)
          · exact (hn rfl).elim
        · intro S hS D hok
          have stable (x : R) (hx : x∈F) (hr' : x≠r) (hs' : x≠s) :
              sel (flip g D S) x=sel S x := unchanged S D x (none x hx hr' hs')
          rcases hok with dis | ⟨a,d,had,had',haa,hdd,he⟩
          · have pn : p∉D := fun e => Finset.disjoint_left.mp dis (Finset.mem_insert_self _ _) e
            have qn : q∉D := fun e => Finset.disjoint_left.mp dis
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) e
            apply same_at (fun x hx => ?_) (hF S hS)
            by_cases he : x=r
            · subst x
              rw [mark S D _ _ _ gr,if_neg pn]
            · by_cases hh : x=s
              · subst x
                rw [mark S D _ _ _ gs,if_neg qn]
              · exact (stable x hx he hh).symm
          · have sub : ({p,q} : Finset P) ⊆ D := by
              rw [had']
              intro t ht
              rcases Finset.mem_insert.mp ht with e | e
              · exact e.symm ▸ haa
              · exact (Finset.mem_singleton.mp e).symm ▸ hdd
            have dp : p∈D := sub (Finset.mem_insert_self _ _)
            have dq : q∈D := sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have tA : a∈({p,q} : Finset P) := had'.symm ▸ (Finset.mem_insert_self _ _)
            have tD : d∈({p,q} : Finset P) :=
              had'.symm ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hf : f S p≠f S q := by
              simp only [Finset.mem_insert,Finset.mem_singleton] at tA tD
              rcases tA with rfl | rfl <;> rcases tD with rfl | rfl
              · exact (had rfl).elim
              · exact he
              · exact he.symm
              · exact (had rfl).elim
            have diff : sel S r≠sel S s := by simpa [eR S hS,eS S hS,hb,hc] using hf
            apply swapped F S _ r s hr hs (hF S hS)
            intro x hx
            by_cases he : x=r
            · subst x
              rw [mark S D _ _ _ gr,if_pos dp,Equiv.swap_apply_left]
              exact not_of_ne _ _ diff
            · by_cases he' : x=s
              · subst x
                rw [mark S D _ _ _ gs,if_pos dq,Equiv.swap_apply_right]
                exact not_of_ne _ _ diff.symm
              · rw [stable x hx he he',Equiv.swap_apply_of_ne_of_ne he he']
    · have others (s : R) (hs : s∈F) (hne : s≠r) : g s=none := by
        cases he : g s with
        | none => rfl
        | some z => exact (many ⟨s,hs,hne,z,he⟩).elim
      have hcard : F.card=3 := by
        by_contra! h'
        by_cases more : (F.erase r).Nonempty
        · obtain ⟨s,hs⟩ := more
          obtain ⟨hne,hms⟩ := Finset.mem_erase.mp hs
          have hEq : F={r,s} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht
              · exact hr
              · rw [Finset.mem_singleton.mp ht]
                exact hms
            simp [hne.symm]
            omega
          have explainS : explains Y f s (p,!b) := by
            intro S hS
            have hO := opposite S r s hne.symm (hEq ▸ hF S hS)
            rw [hO,eR S hS]
            exact not_flip_sign _ _
          have he := (interp s (p,!b)).2 explainS
          rw [others s hms hne] at he
          contradiction
        · obtain ⟨w,hw,he⟩ := picked h p (!b)
          obtain ⟨S,hS,hW⟩ := hInv w hw
          obtain ⟨j,hj,hjS,_⟩ := (unique _ _).1 (hF S hS)
          have e : j=r := by
            by_contra! h
            exact more ⟨j,Finset.mem_erase.mpr ⟨h,hj⟩⟩
          subst j
          rw [eR S hS,hW,he] at hjS
          cases b <;> contradiction
      refine ⟨{p},by simp,fun _ => hcard,?_,?_⟩
      · intro p' hP q' hQ hn
        exact (hn ((Finset.mem_singleton.mp hP).trans (Finset.mem_singleton.mp hQ).symm)).elim
      · intro S hS D hok
        have pn : p∉D := by
          rcases hok with hd | ⟨a,b,hne,hEq,_,_,_⟩
          · exact fun e => Finset.disjoint_left.mp hd (Finset.mem_singleton_self _) e
          · have h := congrArg Finset.card hEq
            simp [hne] at h
        apply same_at (fun j hj => ?_) (hF S hS)
        by_cases h : j=r
        · subst j
          rw [mark S D _ _ _ gr,if_neg pn]
        · exact (unchanged S D j (others j hj h)).symm
  · refine ⟨∅,by simp,by simp,by simp,?_⟩
    intro S hS D _
    apply same_at (fun r hr => ?_) (hF S hS)
    have he : g r=none := by
      cases h : g r with
      | none => rfl
      | some z => exact (any ⟨r,hr,z,h⟩).elim
    exact (unchanged S D r he).symm

private noncomputable def diff {P : Type} [Fintype P] (x y : P → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (fun p => x p≠y p)

private lemma diff_mem {P : Type} [Fintype P] (x y : P → Bool) (p : P) :
    p∈diff x y ↔ x p≠y p := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  simp [diff]

private lemma card_one_same {A : Type} (J : Finset A) (h : J.card=1)
    (p q : A) (hp : p∈J) (hq : q∈J) : p=q := by
  obtain ⟨r,he⟩ := Finset.card_eq_one.mp h
  exact (Finset.mem_singleton.mp (he ▸ hp)).trans (Finset.mem_singleton.mp (he ▸ hq)).symm

private lemma at_pair {A : Type} [DecidableEq A] (J : Finset A) (h : J.card≤2)
    (p q : A) (hp : p∈J) (hq : q∈J) (he : p≠q) : J={p,q} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · exact e.symm ▸ hp
    · exact (Finset.mem_singleton.mp e).symm ▸ hq
  · simpa [he] using h

private lemma packing {R P A : Type} [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
    [Fintype A] (F : A → Finset R) (hSizes : ∀ v, (F v).card≤3)
    (Y : Finset (Finset R)) (hY : ∀ S, S∈Y ↔ ∀ v, exactly S (F v))
    (word : Finset R → P → Bool) (H : Finset (P → Bool)) (a : ℕ)
    (h : Profile H a) (hInv : ∀ x∈H, ∃ S∈Y, word S=x)
    (hFwd : ∀ S∈Y, word S∈H) (obs : P → R) (sign : P → Bool)
    (hWord : ∀ S p, word S p=(sel S (obs p)==sign p))
    (hSep : ∀ x∈H, ∀ y∈H, x≠y → 4≤(diff x y).card)
    (G : Finset A) (hG : ∀ v, v∈G ↔ (F v).card=3) :
    3*Fintype.card P≤4*G.card := by
  classical
  have status (v : A) := local_status Y word H a h hInv (F v)
    (fun S hS => (hY S).1 hS v) (hSizes v)
  let rel (v : A) : Finset P := Classical.choose (status v)
  have stat (v : A) := Classical.choose_spec (status v)
  let deg (p : P) := (inc G rel p).card
  have memG (v : A) (p : P) (hp : p∈rel v) : v∈G := (hG v).2 ((stat v).2.1 ⟨p,hp⟩)
  have hEdge (v : A) (p q : P) (hp : p∈rel v) (hq : q∈rel v) (hne : p≠q)
      (S : Finset R) (hS : S∈Y) (hT : word S p=true) : word S q=false :=
    (stat v).2.2.1 p hp q hq hne S hS hT
  have choose_on (p : P) : ∃ S∈Y, word S p=true := by
    obtain ⟨w,hw,hp⟩ := on h p
    obtain ⟨S,hS,he⟩ := hInv w hw
    exact ⟨S,hS,by rw [he]; exact hp⟩
  have no_small (S : Finset R) (hS : S∈Y) (D : Finset P) (hD : D.Nonempty) (hc : D.card≤3)
      (hh : ∀ v, flip_ok (rel v) D (word S)) : False := by
    let T := flip (tag Y word) D S
    have good : T∈Y := (hY T).2 (fun v => (stat v).2.2.2 S hS D (hh v))
    have wordFlip (p : P) :
        letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        word T p=(if p∈D then !(word S p) else word S p) :=
      tag_observed Y word H a h hInv obs sign hWord S D p
    have eq : diff (word S) (word T)=D := by
      ext p
      rw [diff_mem,wordFlip]
      by_cases hp : p∈D
      · cases word S p <;> simp [hp]
      · simp [hp]
    have hne : word S≠word T := by
      intro he
      obtain ⟨i,hi⟩ := hD
      have ho : i∈diff (word S) (word T) := eq.symm ▸ hi
      exact ((diff_mem _ _ _).1 ho) (congrFun he i)
    have he := hSep _ (hFwd _ hS) _ (hFwd _ good) hne
    rw [eq] at he
    omega
  have deg_pos (p : P) : 0<deg p := by
    by_contra! h'
    obtain ⟨S,hS,_⟩ := choose_on p
    apply no_small S hS {p} (by simp) (by simp)
    intro v
    left
    apply Finset.disjoint_left.mpr
    intro q hq hp
    have he := Finset.mem_singleton.mp hp
    subst q
    have hv := (inc_mem G rel p v).2 ⟨memG v p hq,hq⟩
    have hd := Finset.card_pos.mpr ⟨v,hv⟩
    change 0<deg p at hd
    omega
  have unique_inc {p : P} (h : deg p=1) {u v : A} (hu : p∈rel u) (hv : p∈rel v) : u=v :=
    card_one_same _ h _ _ ((inc_mem G rel p u).2 ⟨memG u p hu,hu⟩)
      ((inc_mem G rel p v).2 ⟨memG v p hv,hv⟩)
  have no_double (v : A) (_ : v∈G) (p : P) (hp : p∈rel v) (q : P) (hq : q∈rel v)
      (h₁ : deg p=1) (h₂ : deg q=1) : p=q := by
    by_contra hn
    obtain ⟨S,hS,onP⟩ := choose_on p
    have eq := at_pair (rel v) (stat v).1 p q hp hq hn
    have off := hEdge v p q hp hq hn S hS onP
    have ne : word S p≠word S q := by simp [onP,off]
    apply no_small S hS {p,q} (by simp) (Finset.card_le_two.trans (by decide))
    intro u
    by_cases hU : u=v
    · subst u
      right
      exact ⟨p,q,hn,eq,by simp,by simp,ne⟩
    · left
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl
      · exact hU (unique_inc h₁ ht hp)
      · exact hU (unique_inc h₂ ht hq)
  have no_pattern (p : P) (h₂ : deg p=2) :
      ∃ v∈inc G rel p, ∀ q∈rel v, deg q≠1 := by
    by_contra! hn
    obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp h₂
    have hU : u∈inc G rel p := by simp [he]
    have hV : v∈inc G rel p := by simp [he]
    have hpU := (inc_mem G rel p u).1 hU |>.2
    have hpV := (inc_mem G rel p v).1 hV |>.2
    obtain ⟨q,hq,hq₁⟩ := hn u hU
    obtain ⟨r,hr,hr₁⟩ := hn v hV
    have hPQ : p≠q := by intro e; rw [← e,h₂] at hq₁; contradiction
    have hPR : p≠r := by intro e; rw [← e,h₂] at hr₁; contradiction
    have eU := at_pair (rel u) (stat u).1 p q hpU hq hPQ
    have eV := at_pair (rel v) (stat v).1 p r hpV hr hPR
    obtain ⟨S,hS,onP⟩ := choose_on p
    have diffU : word S p≠word S q := by simp [onP,hEdge u p q hpU hq hPQ S hS onP]
    have diffV : word S p≠word S r := by simp [onP,hEdge v p r hpV hr hPR S hS onP]
    apply no_small S hS {p,q,r} (by simp) ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_le_two 1))
    intro w
    by_cases e : w=u
    · subst w
      exact Or.inr ⟨p,q,hPQ,eU,by simp,by simp,diffU⟩
    · by_cases e' : w=v
      · subst w
        exact Or.inr ⟨p,r,hPR,eV,by simp,by simp,diffV⟩
      · left
        apply Finset.disjoint_left.mpr
        intro j hj hj'
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj'
        rcases hj' with e'' | e'' | e''
        · subst j
          have hi := (inc_mem G rel p w).2 ⟨memG w p hj,hj⟩
          rw [he] at hi
          exact (Finset.mem_insert.mp hi).elim e (fun e'' => e' (Finset.mem_singleton.mp e''))
        · subst j
          exact e (unique_inc hq₁ hj hq)
        · subst j
          exact e' (unique_inc hr₁ hj hr)
  exact capacity G rel (fun v _ => (stat v).1) deg_pos no_double no_pattern

end PEqualNP.Outside.L_lib_2591_aux

set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_lib_2591 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q m k : Nat) (E : Fin m → Fin 3 → Fin (n+q)), Function.Injective E →
  let fiber := fun (i : Fin 3) (j : Nat) => Finset.univ.filter (fun r : Fin m => (E r i).val = j)
  let cubic := Finset.univ.filter (fun p : Fin 3 × Fin q => (fiber p.1 (n+p.2.val)).card = 3)
  (∀ i j, (fiber i j).card ≤ if j < n then 1 else 3) →
  ∀ (loc : Fin k ↪ (Fin 3 × Fin n)) (sign : Fin k → Bool),
    let valid := fun (S : Finset (Fin m)) => ∀ (i : Fin 3) (j : Fin q),
      (S ∩ fiber i (n+j.val)).card = 1
    let word := fun (S : Finset (Fin m)) (p : Fin k) =>
      decide (decide ((S ∩ fiber (loc p).1 (loc p).2.val).Nonempty) = sign p)
    let H := (((Finset.univ : Finset (Fin m)).powerset).filter valid).image word
    ∀ a : Nat, 0 < a → 3*a < H.card →
      (∀ p, (H.filter (fun x => x p = true)).card = a) →
      (∀ p z : Fin k, p ≠ z → ∃ x ∈ H, x p ≠ x z) →
      (∀ x ∈ H, ∀ y ∈ H, x ≠ y → 4 ≤ (Finset.univ.filter (fun p => x p ≠ y p)).card) →
      3*k ≤ 4*cubic.card := by
  intro n q m k E _ fiber cubic hb loc sign valid word H a ha hSparse hCount hDist hSep
  classical
  let Y : Finset (Finset (Fin m)) :=
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ((Finset.univ : Finset (Fin m)).powerset).filter valid
  let F (v : Fin 3 × Fin q) := fiber v.1 (n+v.2.val)
  let vis (i : Fin k) := fiber (loc i).1 (loc i).2.val
  have Hspec (x : Fin k → Bool) : x∈H ↔ ∃ S∈Y, word S=x := by
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    change x∈Y.image word ↔ _
    exact Finset.mem_image
  have hInv : ∀ x∈H, ∃ S∈Y, word S=x := fun x => (Hspec x).1
  have hFwd : ∀ S∈Y, word S∈H := fun S h => (Hspec _).2 ⟨S,h,rfl⟩
  have hp : PEqualNP.Outside.L_lib_2591_aux.Profile H a := ⟨ha,hSparse,hCount,hDist⟩
  have Yspec (S : Finset (Fin m)) :
      S∈Y ↔ ∀ v, PEqualNP.Outside.L_lib_2591_aux.exactly S (F v) := by
    have h : S∈Y ↔ valid S := by
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      simp [Y]
    rw [h]
    exact ⟨fun h ⟨i,j⟩ => h i j,fun h i j => h (i,j)⟩
  have bounds (v : Fin 3 × Fin q) : (F v).card≤3 := by
    have e : ¬n+v.2.val<n := by omega
    simpa [F,e] using hb v.1 (n+v.2.val)
  have ub (i : Fin k) : (vis i).card≤1 := by simpa [vis,(loc i).2.isLt] using hb (loc i).1 (loc i).2.val
  have cb (v : Fin 3 × Fin q) : v∈cubic ↔ (F v).card=3 := by
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    simp [cubic,F]
  have row (p : Fin k) : ∃ r, vis p={r} := by
    apply Finset.card_eq_one.mp
    have hp' : 0<(vis p).card := by
      by_contra! hz
      have he : vis p=∅ := Finset.card_eq_zero.mp (by omega)
      let b := @decide (false=sign p) (Classical.propDecidable _)
      obtain ⟨x,hx,hxp⟩ := PEqualNP.Outside.L_lib_2591_aux.picked hp p (!b)
      obtain ⟨S,_,hS⟩ := hInv x hx
      have hF : word S p=b := by
        letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
        change (decide (decide ((S∩vis p).Nonempty)=sign p))=b
        have hh : decide ((S∩vis p).Nonempty)=false := by
          apply decide_eq_false
          simp [he]
        rw [hh]
      rw [hS,hxp] at hF
      have not_self (v : Bool) : (!v) ≠ v := by decide +revert
      exact not_self b hF
    have h' := ub p
    omega
  let obs (p : Fin k) := Classical.choose (row p)
  have observe (S : Finset (Fin m)) (p : Fin k) :
      word S p=(PEqualNP.Outside.L_lib_2591_aux.sel S (obs p) == sign p) := by
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    have e : vis p={obs p} := Classical.choose_spec (row p)
    have he : decide ((S∩vis p).Nonempty)=PEqualNP.Outside.L_lib_2591_aux.sel S (obs p) := by
      unfold PEqualNP.Outside.L_lib_2591_aux.sel
      apply decide_eq_decide.mpr
      rw [e]
      simp only [Finset.Nonempty,Finset.mem_inter,Finset.mem_singleton]
      exact ⟨fun ⟨r,hr,hr'⟩ => hr' ▸ hr,fun h => ⟨obs p,h,rfl⟩⟩
    change decide (decide ((S∩vis p).Nonempty)=sign p) = _
    rw [he]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq]
  simpa only [Fintype.card_fin] using PEqualNP.Outside.L_lib_2591_aux.packing
    F bounds Y Yspec word H a hp hInv hFwd obs sign observe hSep cubic cb
