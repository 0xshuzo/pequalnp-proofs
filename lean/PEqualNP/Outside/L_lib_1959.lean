import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1959_aux

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

def invCut (p : Perm α) (U : Finset α) : Prop :=
  ∀ i, p i ∈ U ↔ i ∈ U

instance (p : Perm α) (U : Finset α) : Decidable (invCut p U) := by
  unfold invCut
  infer_instance

lemma inv_pow {p : Perm α} {U : Finset α} (h : invCut p U) (k : ℕ) (i : α) :
    (p^k) i ∈ U ↔ i ∈ U := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_apply,h,ih]

lemma inv_same {p : Perm α} {U : Finset α} (h : invCut p U) {i j : α}
    (hp : p.SameCycle i j) : i ∈ U ↔ j ∈ U := by
  obtain ⟨n,hn⟩ := hp.exists_nat_pow_eq
  rw [← hn]
  exact (inv_pow h n i).symm

lemma inv_empty (p : Perm α) : invCut p ∅ := fun _ => by simp

lemma inv_support (p : Perm α) : invCut p p.support := by
  intro i
  simp only [mem_support]
  exact not_congr p.injective.eq_iff

lemma inv_restrict {p : Perm α} {U S : Finset α} (hS : p.support=S) :
    invCut p U ↔ invCut p (U∩S) := by
  have hs : invCut p S := hS ▸ inv_support p
  refine ⟨fun h i => by simp [hs i,h i], fun h i => ?_⟩
  by_cases hi : i∈S
  · simpa [hi,(hs i).mpr hi] using h i
  · have he : p i=i := by simpa [← hS,mem_support] using hi
    rw [he]

lemma inv_diff {p : Perm α} {U S : Finset α} (hS : invCut p S)
    (hU : U⊆S) : invCut p (S\U) ↔ invCut p U := by
  constructor
  · intro h i
    by_cases hi : i∈S
    · simpa only [Finset.mem_sdiff,hi,(hS i).mpr hi,true_and,not_iff_not] using h i
    · have h₁ : i∉U := fun e => hi (hU e)
      have h₂ : p i∉U := fun e => hi ((hS i).mp (hU e))
      simp [h₁,h₂]
  · intro h i
    simp [hS i,h i]

lemma one_direction {p : Perm α} {U : Finset α} (h : ∀ i, p i∈U → i∈U) :
    invCut p U := by
  have hp : U.map p.symm.toEmbedding ⊆ U := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact h _ (by simpa using hj)
  have eq : U.map p.symm.toEmbedding=U :=
    Finset.eq_of_subset_of_card_le hp (by simp)
  intro i
  refine ⟨h i,fun hi => ?_⟩
  obtain ⟨j,hj,he⟩ := Finset.mem_map.mp (show i∈U.map p.symm.toEmbedding from eq.symm ▸ hi)
  have he' : p.symm j=i := he
  rw [← he',p.apply_symm_apply]
  exact hj

def supportOf {m : ℕ} (p σ : Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => p i≠σ i)

lemma support_rel {m : ℕ} (p σ : Perm (Fin m)) :
    supportOf p σ = support (p.trans σ.symm) := by
  ext i
  have e : σ.symm (p i)=i ↔ p i=σ i := σ.symm_apply_eq
  simp [supportOf,mem_support,e]

def fits (a : Fin 4) (v : Bool) : Prop := a=3 ∨ a=(if v then 1 else 2)

instance (a : Fin 4) (v : Bool) : Decidable (fits a v) := by
  unfold fits
  infer_instance

def choices {m : ℕ} (σ p : Perm (Fin m)) (w : Fin m→Bool) (U : Finset (Fin m)) :
    Finset (Fin m→Bool) :=
  Finset.univ.filter (fun s : Fin m→Bool => ∀ i,
    fits (if i∈U then 1 else 3) (s i) ∧
    fits (if σ.symm (p i)∈U then 3 else 1) (if w i then !(s i) else s i))

def parity {m : ℕ} (σ p : Perm (Fin m)) (w : Fin m→Bool) (U : Finset (Fin m)) : Bool :=
  decide ((choices σ p w U).card % 2 = 1)

lemma fit_one (v : Bool) : fits 1 v ↔ v=true := by cases v <;> decide

lemma fit_any (v : Bool) : fits 3 v := Or.inl rfl

lemma parity_inv {m : ℕ} (σ p : Perm (Fin m)) (w : Fin m→Bool) (U : Finset (Fin m)) :
    parity σ p w U = decide (invCut (p.trans σ.symm) U) := by
  classical
  let L (i : Fin m) : Finset Bool := Finset.univ.filter (fun v =>
    fits (if i∈U then 1 else 3) v ∧
    fits (if σ.symm (p i)∈U then 3 else 1) (if w i then !v else v))
  have hcard : (choices σ p w U).card =
      ∏ i, (L i).card := by
    have eq : (Finset.univ.filter (fun s : Fin m→Bool => ∀ i,
        fits (if i∈U then 1 else 3) (s i) ∧
        fits (if σ.symm (p i)∈U then 3 else 1) (if w i then !(s i) else s i))) =
        Fintype.piFinset L := by
      ext s
      simp [Fintype.mem_piFinset,L]
    rw [choices,eq,Fintype.card_piFinset]
  have e1 (i : Fin m) (h : i∈U ↔ σ.symm (p i)∈U) : (L i).card=1 := by
    by_cases hm : i∈U
    · have hn := h.mp hm
      have e : L i={true} := by ext v; simp [L,hm,hn,fit_one,fit_any]
      simp [e]
    · have hn : σ.symm (p i)∉U := fun hz => hm (h.mpr hz)
      have e : L i={!(w i)} := by
        ext v
        cases hw : w i <;> cases v <;> simp [L,hm,hn,fit_one,fit_any,hw]
      simp [e]
  by_cases h : invCut (p.trans σ.symm) U
  · have eq : (∏ i, (L i).card)=1 := Finset.prod_eq_one (fun i _ => e1 i (h i).symm)
    rw [parity,hcard,eq]
    simp [h]
  · have hf : ∃ i, σ.symm (p i)∈U ∧ i∉U := by
      by_contra! he
      exact h (one_direction (fun i => he i))
    obtain ⟨i,hi,hj⟩ := hf
    have ei : L i=Finset.univ := by ext v; simp [L,hi,hj,fit_any]
    have ec : (L i).card=2 := by simp [ei]
    have even : 2 ∣ ∏ i, (L i).card := by
      rw [← ec]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [parity,hcard,Nat.mod_eq_zero_of_dvd even]
    simp [h]

lemma relative_realize {m : ℕ} (σ p : Perm (Fin m)) :
    (p.trans σ).trans σ.symm=p := by
  ext i
  simp

def samePart (p q : Perm α) : Prop :=
  ∀ i j, p.SameCycle i j ↔ q.SameCycle i j

lemma inv_from_parts {p q : Perm α} {U : Finset α}
    (h : samePart p q) (hp : invCut p U) : invCut q U := by
  intro i
  have hh : q.SameCycle i (q i) := ⟨1,by simp⟩
  exact (inv_same hp ((h i _).mpr hh)).symm

lemma inv_orbit (p : Perm α) (i : α) :
    invCut p (Finset.univ.filter (fun j => p.SameCycle i j)) := by
  classical
  intro j
  simp

lemma separator {p q : Perm α} {S : Finset α} (hp : p.support=S) (hq : q.support=S)
    (h : ¬samePart p q) :
    ∃ A : Finset α, A⊆S ∧ 2≤A.card ∧ 2≤(S\A).card ∧
      (invCut p A ∧ ¬invCut q A ∨ invCut q A ∧ ¬invCut p A) := by
  classical
  have sep : ∃ U : Finset α, invCut p U ∧ ¬invCut q U ∨ invCut q U ∧ ¬invCut p U := by
    by_contra! H
    apply h
    intro i j
    have eq (U : Finset α) : invCut p U ↔ invCut q U := by
      have hh := H U
      tauto
    constructor
    · intro h
      let U := Finset.univ.filter (fun k => q.SameCycle i k)
      have hU : invCut p U := (eq U).mpr (inv_orbit q i)
      have hi : i∈U := by simp [U,SameCycle.rfl]
      exact (Finset.mem_filter.mp ((inv_same hU h).mp hi)).2
    · intro h
      let U := Finset.univ.filter (fun k => p.SameCycle i k)
      have hU : invCut q U := (eq U).mp (inv_orbit p i)
      have hi : i∈U := by simp [U,SameCycle.rfl]
      exact (Finset.mem_filter.mp ((inv_same hU h).mp hi)).2
  obtain ⟨U,hU⟩ := sep
  let A := U∩S
  have eP : invCut p U ↔ invCut p A := inv_restrict hp
  have eQ : invCut q U ↔ invCut q A := inv_restrict hq
  have hs : A⊆S := Finset.inter_subset_right
  have nz : A.Nonempty := by
    by_contra h
    have he : A=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [eP,eQ,he] at hU
    exact hU.elim (fun h => h.2 (inv_empty _)) (fun h => h.2 (inv_empty _))
  have neq : A≠S := by
    intro e
    rw [eP,eQ,e] at hU
    exact hU.elim (fun h => h.2 (hq ▸ inv_support q)) (fun h => h.2 (hp ▸ inv_support p))
  have opp : (S\A).Nonempty := Finset.sdiff_nonempty.mpr (fun h => neq (Finset.Subset.antisymm hs h))
  have hC : ∀ (r : Perm α) (R : Finset α), r.support=S → R⊆S → R.Nonempty →
      invCut r R → 2≤R.card := by
    intro r R hr hs hn hR
    obtain ⟨a,ha⟩ := hn
    have ne : r a≠a := mem_support.mp (hr.symm ▸ hs ha)
    exact Finset.one_lt_card.mpr ⟨r a,(hR a).mpr ha,a,ha,ne⟩
  rw [eP,eQ] at hU
  obtain ⟨g,hg,hA⟩ : ∃ g : Perm α, g.support=S ∧ invCut g A :=
    hU.elim (fun h => ⟨p,hp,h.1⟩) (fun h => ⟨q,hq,h.1⟩)
  exact ⟨A,hs,hC g A hg hs nz hA,
    hC g (S\A) hg Finset.sdiff_subset opp ((inv_diff (hg ▸ inv_support g) hs).mpr hA),hU⟩

lemma single_cycle (S : Finset α) (hS : 2≤S.card) :
    ∃ p : Perm α, p.support=S ∧ p.IsCycleOn S := by
  obtain ⟨p,hp,hs⟩ := S.exists_cycleOn
  have hn : (S : Set α).Nontrivial := by
    obtain ⟨x,hx,y,hy,he⟩ := Finset.one_lt_card.mp hS
    exact ⟨x,hx,y,hy,he⟩
  exact ⟨p,Finset.Subset.antisymm hs (fun i hi => mem_support.mpr (hp.apply_ne hn hi)),hp⟩

lemma split_cycle {S A : Finset α} (hA : A⊆S) (h₀ : 2≤A.card) (h₁ : 2≤(S\A).card) :
    ∃ p : Perm α, p.support=S ∧ p.IsCycleOn A ∧ p.IsCycleOn (S\A : Finset α) := by
  obtain ⟨p,hp,hcp⟩ := single_cycle A h₀
  obtain ⟨q,hq,hcq⟩ := single_cycle (S\A) h₁
  have hdis : p.Disjoint q := by
    intro i
    by_cases hx : i∈A
    · right
      by_contra he
      have h := mem_support.mpr he
      rw [hq] at h
      exact (Finset.mem_sdiff.mp h).2 hx
    · left
      by_contra he
      exact hx (hp ▸ mem_support.mpr he)
  have hleft (i : α) (hi : i∈A) : (p*q) i=p i := by
    have hf : q i=i := by simpa [← hq,mem_support] using
      (show i∉S\A from fun h => (Finset.mem_sdiff.mp h).2 hi)
    simp [mul_apply,hf]
  have hright (i : α) (hi : i∈S\A) : (p*q) i=q i := by
    have hj := hcq.1.mapsTo hi
    have hf : p (q i)=q i := by
      have h : q i∉A := (Finset.mem_sdiff.mp hj).2
      simpa [← hp,mem_support] using h
    simpa [mul_apply] using hf
  have trans {R : Finset α} {g h : Perm α} (hc : g.IsCycleOn R)
      (he : ∀ i∈R, h i=g i) : h.IsCycleOn R := by
    have H : Set.EqOn h g (R : Set α) := he
    refine ⟨hc.1.congr H.symm,?_⟩
    intro i hi j hj
    obtain ⟨n,hn⟩ := hc.exists_pow_eq' R.finite_toSet hi hj
    have eq (n : ℕ) : (h^n) i=(g^n) i := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,ih,he _ (hc.1.mapsTo.perm_pow _ hi)]
    exact ⟨n,by rw [zpow_natCast,eq,hn]⟩
  refine ⟨p*q,?_,trans hcp hleft,trans hcq hright⟩
  rw [hdis.support_mul,hp,hq,Finset.union_sdiff_of_subset hA]

lemma cycle_cut {p : Perm α} {A U : Finset α} (hp : p.IsCycleOn A) (hU : invCut p U) :
    A⊆U ∨ Disjoint A U := by
  by_cases h : (A∩U).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
    exact Or.inl (fun j hj' => (inv_same hU (hp.2 hi hj')).mp hj)
  · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h))

lemma inv_mono_cycle {p : Perm α} {S U : Finset α} (hp : p.IsCycleOn S) (hU : U⊆S) :
    invCut p U ↔ U=∅ ∨ U=S := by
  constructor
  · intro hi
    rcases cycle_cut hp hi with h | h
    · exact Or.inr (Finset.Subset.antisymm hU h)
    · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => Finset.disjoint_left.mp h (hU hi) hi))
  · rintro (rfl | rfl)
    · exact inv_empty _
    · exact fun i => hp.apply_mem_iff

lemma inv_two_cycles {p : Perm α} {S A U : Finset α} (hA : A⊆S) (hU : U⊆S)
    (hp : p.IsCycleOn A) (hq : p.IsCycleOn (S\A : Finset α)) :
    invCut p U ↔ U=∅ ∨ U=S ∨ U=A ∨ U=S\A := by
  constructor
  · intro h
    have e : S=A∪(S\A) := (Finset.union_sdiff_of_subset hA).symm
    rcases cycle_cut hp h with hl | hl <;> rcases cycle_cut hq h with hr | hr
    · exact Or.inr (Or.inl (Finset.Subset.antisymm hU (e ▸ Finset.union_subset hl hr)))
    · refine Or.inr (Or.inr (Or.inl (Finset.Subset.antisymm ?_ hl)))
      intro i hi
      by_contra he
      exact Finset.disjoint_left.mp hr (Finset.mem_sdiff.mpr ⟨hU hi,he⟩) hi
    · refine Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm ?_ hr)))
      exact fun i hi => Finset.mem_sdiff.mpr ⟨hU hi,fun he => Finset.disjoint_left.mp hl he hi⟩
    · refine Or.inl (Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => ?_))
      by_cases he : i∈A
      · exact Finset.disjoint_left.mp hl he hi
      · exact Finset.disjoint_left.mp hr (Finset.mem_sdiff.mpr ⟨hU hi,he⟩) hi
  · rintro (he | he | he | he)
    · rw [he]; exact inv_empty _
    · intro i
      rw [he]
      have e : S=A∪(S\A) := (Finset.union_sdiff_of_subset hA).symm
      rw [e]
      simp only [Finset.mem_union]
      exact or_congr hp.apply_mem_iff hq.apply_mem_iff
    · rw [he]; exact fun i => hp.apply_mem_iff
    · rw [he]; exact fun i => hq.apply_mem_iff

def splitOk (S A : Finset α) : Prop := A⊆S ∧ 2≤A.card ∧ 2≤(S\A).card

def splitHit (S A U : Finset α) : Prop := U∩S=A ∨ U∩S=S\A

instance (S A U : Finset α) : Decidable (splitHit S A U) := by
  unfold splitHit
  infer_instance

noncomputable def bit (p : Perm α) (U : Finset α) : Bool :=
  @decide (invCut p U) (Classical.propDecidable _)

lemma bit_same {p q : Perm α} {U V : Finset α}
    (e : invCut p U ↔ invCut q V) : bit p U=bit q V :=
  decide_eq_decide.mpr e

lemma bridge (σ p : Perm (Fin m)) (w : Fin m→Bool) (U : Finset (Fin m)) :
    parity σ p w U=bit (p.trans σ.symm) U := by
  rw [parity_inv]
  exact decide_eq_decide.mpr Iff.rfl

lemma hit_distinguishes {p q : Perm α} {S A U : Finset α} (hp : p.support=S)
    (hq : q.support=S) (ha : A⊆S) (hU : splitHit S A U)
    (H : invCut p A ∧ ¬invCut q A ∨ invCut q A ∧ ¬invCut p A) :
    bit p U≠bit q U := by
  have ep : invCut p U ↔ invCut p A := by
    rw [inv_restrict hp]
    rcases hU with h | h
    · rw [h]
    · rw [h]
      exact inv_diff (hp ▸ inv_support p) ha
  have eq : invCut q U ↔ invCut q A := by
    rw [inv_restrict hq]
    rcases hU with h | h
    · rw [h]
    · rw [h]
      exact inv_diff (hq ▸ inv_support q) ha
  intro h
  have e := decide_eq_decide.mp h
  rw [ep,eq] at e
  tauto

lemma witnesses {S A : Finset α} (hs : 4≤S.card) (hA : splitOk S A) :
    ∃ p q : Perm α, p.support=S ∧ q.support=S ∧ ¬samePart p q ∧
      ∀ U : Finset α, bit p U≠bit q U ↔ splitHit S A U := by
  obtain ⟨p,hp,hcp⟩ := single_cycle S (by omega)
  obtain ⟨q,hq,hcq,hcq'⟩ := split_cycle hA.1 hA.2.1 hA.2.2
  have hhA : invCut q A := fun i => hcq.apply_mem_iff
  have ne : A≠S := by
    intro h
    have h₁ := hA.2.2
    simp [h] at h₁
  have ne' : S\A≠S := by
    have e := Finset.card_sdiff_of_subset hA.1
    intro h
    rw [h] at e
    have h₁ := hA.2.1
    omega
  have nz : A≠∅ := by
    have h₁ := hA.2.1
    intro h
    simp [h] at h₁
  have nz' : S\A≠∅ := by
    have h₁ := hA.2.2
    intro h
    simp [h] at h₁
  have hbad : ¬invCut p A := fun h => (inv_mono_cycle hcp hA.1).mp h |>.elim nz ne
  refine ⟨p,q,hp,hq,(fun h => hbad (inv_from_parts (fun i j => (h i j).symm) hhA)),fun U => ?_⟩
  have e : invCut p U ↔ U∩S=∅ ∨ U∩S=S :=
    (inv_restrict hp).trans (inv_mono_cycle hcp Finset.inter_subset_right)
  have e' : invCut q U ↔ U∩S=∅ ∨ U∩S=S ∨ U∩S=A ∨ U∩S=S\A :=
    (inv_restrict hq).trans (inv_two_cycles hA.1 Finset.inter_subset_right hcq hcq')
  constructor
  · intro h
    by_contra! hn
    apply h
    apply bit_same
    unfold splitHit at hn
    rw [e,e']
    tauto
  · intro h
    exact hit_distinguishes hp hq hA.1 h (Or.inr ⟨hhA,hbad⟩)

def separationCount {β : Type*} (reply : β→Finset α→Bool) {q : ℕ}
    (cuts : Fin q → Finset α) (x y : β) : ℕ :=
  (Finset.univ.filter (fun i => reply x (cuts i)≠reply y (cuts i))).card

def hitCount (S A : Finset α) {q : ℕ} (cuts : Fin q→Finset α) : ℕ :=
  (Finset.univ.filter (fun i => splitHit S A (cuts i))).card

lemma fixed_bank {S : Finset α} (hs : 4≤S.card) (q d : ℕ) (cuts : Fin q → Finset α) :
    (∀ p r : Perm α, p.support=S → r.support=S → ¬samePart p r →
      d ≤ separationCount bit cuts p r) ↔
    ∀ A : Finset α, splitOk S A → d ≤ hitCount S A cuts := by
  classical
  unfold separationCount hitCount
  constructor
  · intro H A hA
    obtain ⟨p,r,hp,hr,hne,hh⟩ := witnesses hs hA
    have eq : (Finset.univ.filter (fun i => bit p (cuts i)≠bit r (cuts i))) =
        (Finset.univ.filter (fun i => splitHit S A (cuts i))) := by
      ext i
      simp [hh]
    simpa [eq] using H p r hp hr hne
  · intro H p r hp hr hne
    obtain ⟨A,ha,h₁,h₂,h₃⟩ := separator hp hr hne
    exact (H A ⟨ha,h₁,h₂⟩).trans (Finset.card_le_card (by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit_distinguishes hp hr ha
        (Finset.mem_filter.mp hi).2 h₃⟩))

noncomputable def canonical (S : Finset α) (a : α) (U : Finset α) : Finset α :=
  if a∈U then S\U else U

noncomputable def splitFamily (S : Finset α) (a : α) : Finset (Finset α) :=
  (S.erase a).powerset.filter (fun A => 2≤A.card ∧ 2≤(S\A).card)

lemma in_family {S A : Finset α} {a : α} :
    A∈splitFamily S a ↔ splitOk S A ∧ a∉A := by
  unfold splitFamily splitOk
  simp only [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨h,h₀,h₁⟩
    exact ⟨⟨h.trans (Finset.erase_subset _ _),h₀,h₁⟩,
      fun e => Finset.notMem_erase a S (h e)⟩
  · rintro ⟨⟨h,h₀,h₁⟩,ha⟩
    exact ⟨fun i hi => Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hi),h hi⟩,h₀,h₁⟩

lemma complement_complement {S A : Finset α} (h : A⊆S) : S\(S\A)=A := by
  ext i
  simp only [Finset.mem_sdiff]
  constructor
  · tauto
  · exact fun hi => ⟨h hi,fun hj => hj.2 hi⟩

lemma canonical_in {S A : Finset α} {a : α} (h : splitOk S A) :
    canonical S a A∈splitFamily S a := by
  unfold canonical
  split
  · rename_i ha
    rw [in_family,splitOk,complement_complement h.1]
    exact ⟨⟨Finset.sdiff_subset,h.2.2,h.2.1⟩,fun e => (Finset.mem_sdiff.mp e).2 ha⟩
  · rename_i ha
    exact in_family.mpr ⟨h,ha⟩

lemma representative_hits {S A : Finset α} {a : α} (h : splitOk S A) :
    splitHit S A (canonical S a A) := by
  unfold canonical
  split
  · exact Or.inr (Finset.inter_eq_left.mpr Finset.sdiff_subset)
  · exact Or.inl (Finset.inter_eq_left.mpr h.1)

lemma canonical_of_hit {S A U : Finset α} {a : α} (ha : a∈S)
    (h : A∈splitFamily S a) (hh : splitHit S A U) :
    canonical S a (U∩S)=A := by
  obtain ⟨hA,he⟩ := in_family.mp h
  unfold canonical
  rcases hh with hu | hu
  · simp [hu,he]
  · have e : a∈S\A := Finset.mem_sdiff.mpr ⟨ha,he⟩
    simp [hu,e,complement_complement hA.1]

lemma family_card {S : Finset α} {a : α} (ha : a∈S) (hs : 4≤S.card) :
    (splitFamily S a).card=2^(S.card-1)-S.card-1 := by
  classical
  let R := S.erase a
  let bad : Finset (Finset α) := insert R (insert ∅ (R.powersetCard 1))
  have hr : R.card=S.card-1 := Finset.card_erase_of_mem ha
  have hne : R≠∅ := by
    intro h
    simp [h] at hr
    omega
  have hbad : bad⊆R.powerset := by
    intro U hU
    simp only [bad,Finset.mem_insert,Finset.mem_powersetCard] at hU
    apply Finset.mem_powerset.mpr
    rcases hU with (rfl | rfl | hm)
    · exact Finset.Subset.rfl
    · exact Finset.empty_subset _
    · exact hm.1
  have eq : splitFamily S a=R.powerset\bad := by
    ext U
    rw [Finset.mem_sdiff,Finset.mem_powerset]
    have h₁ : S\R={a} := by
      ext i
      by_cases e : i=a
      · simp [R,e,ha]
      · simp [R,e]
    change (U∈R.powerset.filter (fun A => 2≤A.card ∧ 2≤(S\A).card)) ↔ _
    simp only [Finset.mem_filter,Finset.mem_powerset,bad,Finset.mem_insert,Finset.mem_powersetCard]
    constructor
    · rintro ⟨h,h₀,hⱼ⟩
      refine ⟨h,?_⟩
      rintro (rfl | rfl | he)
      · rw [h₁] at hⱼ
        simp at hⱼ
      · simp at h₀
      · omega
    · rintro ⟨h,hn⟩
      have h₀ : 2≤U.card := by
        have ne₀ : U.card≠0 := fun h' => hn (Or.inr (Or.inl (Finset.card_eq_zero.mp h')))
        have ne₁ : U.card≠1 := fun h' => hn (Or.inr (Or.inr ⟨h,h'⟩))
        omega
      have lt : U.card<R.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨h,fun e => hn (Or.inl e)⟩)
      have sub : U⊆S := h.trans (Finset.erase_subset a S)
      have h₂ := Finset.card_sdiff_of_subset sub
      exact ⟨h,h₀,by omega⟩
  have hn₀ : (∅ : Finset α)∉R.powersetCard 1 := by simp
  have hnR : R∉insert ∅ (R.powersetCard 1) := by
    have hn₁ : R.card≠1 := by omega
    simp [hne,hn₁]
  rw [eq,Finset.card_sdiff_of_subset hbad,Finset.card_powerset,hr]
  unfold bad
  rw [Finset.card_insert_of_notMem hnR,Finset.card_insert_of_notMem hn₀,
    Finset.card_powersetCard,Nat.choose_one_right,hr]
  omega

def hist (ask : List Bool → Finset α) (query : Finset α → Bool) (q : ℕ) : List Bool :=
  (List.range q).foldl (fun h _ => h++[query (ask h)]) []

lemma hist_succ (ask : List Bool → Finset α) (query : Finset α → Bool) (q : ℕ) :
    hist ask query (q+1)=hist ask query q++[query (ask (hist ask query q))] := by
  rw [hist,List.range_succ,List.foldl_append]
  rfl

lemma hist_len (ask : List Bool → Finset α) (query : Finset α → Bool) (q : ℕ) :
    (hist ask query q).length=q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [hist_succ,ih]

lemma hist_equal {ask : List Bool → Finset α} {f g : Finset α → Bool} {q : ℕ}
    (H : ∀ i<q, f (ask (hist ask f i))=g (ask (hist ask f i))) :
    hist ask f q=hist ask g q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h := ih (fun i hi => H i (by omega))
    rw [hist_succ,hist_succ,H q (by omega),h]

lemma hist_equal_reads {ask : List Bool → Finset α} {f g : Finset α → Bool} {q : ℕ}
    (H : hist ask f q=hist ask g q) (i : ℕ) (hi : i<q) :
    f (ask (hist ask f i))=g (ask (hist ask f i)) := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [hist_succ,hist_succ] at H
    have he : hist ask f q=hist ask g q := by
      simpa using congrArg List.dropLast H
    by_cases e : i=q
    · subst i
      simpa [← he] using congrArg List.getLast? H
    · exact ih he (by omega)

lemma adaptive_bank {S : Finset α} (hs : 4≤S.card) (q : ℕ) :
    (∃ ask : List Bool → Finset α, ∀ p r : Perm α, p.support=S → r.support=S →
        hist ask (bit p) q=hist ask (bit r) q → samePart p r) ↔
      2^(S.card-1)-S.card-1≤q := by
  classical
  obtain ⟨a,ha⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let F := splitFamily S a
  have hc := family_card ha hs
  change F.card=_ at hc
  rw [← hc]
  constructor
  · rintro ⟨ask,hask⟩
    obtain ⟨p,hp,hpCycle⟩ := single_cycle S (by omega)
    let trace (i : Fin q) := canonical S a (ask (hist ask (bit p) i.val)∩S)
    have hsub : F⊆Finset.univ.image trace := by
      intro A hA
      have hok := (in_family.mp hA).1
      obtain ⟨r,hr,hrA,hrB⟩ := split_cycle hok.1 hok.2.1 hok.2.2
      have hbad : ∀ U : Finset α, bit p U≠bit r U ↔ splitHit S A U := by
        have e (U : Finset α) : invCut p U ↔ U∩S=∅ ∨ U∩S=S :=
          (inv_restrict hp).trans (inv_mono_cycle hpCycle Finset.inter_subset_right)
        have e' (U : Finset α) : invCut r U ↔ U∩S=∅ ∨ U∩S=S ∨ U∩S=A ∨ U∩S=S\A :=
          (inv_restrict hr).trans (inv_two_cycles hok.1 Finset.inter_subset_right hrA hrB)
        intro U
        change _ ↔ (_ ∨ _)
        unfold bit
        rw [ne_eq,decide_eq_decide,e,e']
        have h₀ : A≠∅ := fun e => by have := hok.2.1; simp [e] at this
        have h₁ : S\A≠∅ := fun e => by have := hok.2.2; simp [e] at this
        have h₂ : A≠S := fun he => by have := hok.2.2; simp [he] at this
        have h₃ : S\A≠S := by
          intro h
          have e := Finset.card_sdiff_of_subset hok.1
          rw [h] at e
          have := hok.2.1
          omega
        constructor
        · intro h
          by_contra hn
          apply h
          tauto
        · intro h hh
          rcases h with h | h
          · rcases hh.mpr (Or.inr (Or.inr (Or.inl h))) with eh | eh
            · exact h₀ (h.symm.trans eh)
            · exact h₂ (h.symm.trans eh)
          · rcases hh.mpr (Or.inr (Or.inr (Or.inr h))) with eh | eh
            · exact h₁ (h.symm.trans eh)
            · exact h₃ (h.symm.trans eh)
      have hn : ¬samePart p r := by
        intro h
        have hA' : splitHit S A A := Or.inl (Finset.inter_eq_left.mpr hok.1)
        exact (hbad A).mpr hA' (bit_same ⟨inv_from_parts h,inv_from_parts (fun i j => (h i j).symm)⟩)
      have eh : ∃ i<q, splitHit S A (ask (hist ask (bit p) i)) := by
        by_contra! he
        apply hn
        apply hask p r hp hr
        exact hist_equal (fun i hi => by simpa only [ne_eq,not_not] using mt (hbad _).mp (he i hi))
      obtain ⟨i,hi,h⟩ := eh
      exact Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,canonical_of_hit ha hA h⟩
    exact (Finset.card_le_card hsub).trans (by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=trace)))
  · intro hq
    let e := Fintype.equivFin (↥F)
    have hc' : Fintype.card (↥F)≤q := by simpa using hq
    let ask (l : List Bool) : Finset α :=
      if h : l.length<Fintype.card (↥F) then (e.symm ⟨l.length,h⟩).val else ∅
    refine ⟨ask,fun p r hp hr h => ?_⟩
    by_contra hn
    obtain ⟨A,hA,h₁,h₂,hsep⟩ := separator hp hr hn
    let C : ↥F := ⟨canonical S a A,canonical_in ⟨hA,h₁,h₂⟩⟩
    let i := (e C).val
    have hi : i<Fintype.card (↥F) := (e C).isLt
    have h := hist_equal_reads h i (hi.trans_le hc')
    have hval : ask (hist ask (bit p) i)=C.val := by
      unfold ask
      rw [hist_len,dif_pos hi]
      change (e.symm (e C)).val=C.val
      rw [e.symm_apply_apply]
    rw [hval] at h
    exact hit_distinguishes hp hr hA (representative_hits ⟨hA,h₁,h₂⟩) hsep h

lemma samePart_nat (p q : Perm α) :
    (∀ i j, (∃ a : ℕ, (p^a) i=j) ↔ (∃ a : ℕ, (q^a) i=j)) ↔ samePart p q := by
  have e (p : Perm α) (i j : α) : (∃ a : ℕ, (p^a) i=j) ↔ p.SameCycle i j :=
    ⟨fun ⟨a,ha⟩ => ⟨a,by simpa using ha⟩,fun h => h.exists_nat_pow_eq⟩
  simp [e,samePart]

lemma fixed_ext {β : Type*} (p : β→Perm α) (on : β→Prop) (same : β→β→Prop)
    (ask : β→Finset α→Bool) (S : Finset α)
    (hp : ∀ x, on x ↔ (p x).support=S) (hr : ∀ f : Perm α, ∃ x, p x=f)
    (hs : ∀ x y, same x y ↔ samePart (p x) (p y))
    (ha : ∀ x U, ask x U=bit (p x) U) (q d : ℕ) (cuts : Fin q → Finset α) :
    (∀ x y, on x → on y → ¬same x y → d ≤ separationCount ask cuts x y) ↔
    (∀ f g : Perm α, f.support=S → g.support=S → ¬samePart f g →
      d ≤ separationCount bit cuts f g) := by
  unfold separationCount
  have eq (x y : β) : (Finset.univ.filter (fun i => ask x (cuts i)≠ask y (cuts i))) =
      (Finset.univ.filter (fun i => bit (p x) (cuts i)≠bit (p y) (cuts i))) := by
    ext i
    simp [ha]
  constructor
  · intro H f g hf hg hne
    obtain ⟨x,rfl⟩ := hr f
    obtain ⟨y,rfl⟩ := hr g
    simpa [eq] using H x y ((hp x).mpr hf) ((hp y).mpr hg) (fun h => hne ((hs x y).mp h))
  · intro H x y hx hy hne
    simpa [eq] using H _ _ ((hp x).mp hx) ((hp y).mp hy) (fun h => hne ((hs x y).mpr h))

lemma adaptive_ext {β : Type*} (p : β→Perm α) (on : β→Prop) (same : β→β→Prop)
    (reply : β→Finset α→Bool) (S : Finset α)
    (hp : ∀ x, on x ↔ (p x).support=S) (hr : ∀ f : Perm α, ∃ x, p x=f)
    (hs : ∀ x y, same x y ↔ samePart (p x) (p y))
    (ha : ∀ x U, reply x U=bit (p x) U) (q : ℕ) :
    (∃ ask, ∀ x y, on x → on y → hist ask (reply x) q=hist ask (reply y) q → same x y) ↔
    (∃ ask, ∀ f g : Perm α, f.support=S → g.support=S →
      hist ask (bit f) q=hist ask (bit g) q → samePart f g) := by
  have e (x : β) : reply x=bit (p x) := funext (ha x)
  constructor
  · rintro ⟨ask,H⟩
    refine ⟨ask,fun f g hf hg hh => ?_⟩
    obtain ⟨x,rfl⟩ := hr f
    obtain ⟨y,rfl⟩ := hr g
    exact (hs x y).mp (H x y ((hp x).mpr hf) ((hp y).mpr hg) (by simpa only [e] using hh))
  · rintro ⟨ask,H⟩
    exact ⟨ask,fun x y hx hy hh => (hs x y).mpr
      (H _ _ ((hp x).mp hx) ((hp y).mp hy) (by simpa only [e] using hh))⟩

end PEqualNP.Outside.L_lib_1959_aux

theorem PEqualNP.Outside.L_lib_1959 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m : Nat,
  let I := Fin m
  let Hidden := (Equiv.Perm I) × (I → Bool)
  let Probe := (I → Fin 4) × (I → Fin 4)
  let fits := fun (a : Fin 4) (v : Bool) => a = 3 ∨ a = (if v then 1 else 2)
  let ans := fun (x : Hidden) (probe : Probe) =>
    (Finset.univ.filter (fun s : I → Bool => ∀ i,
      fits (probe.1 i) (s i) ∧ fits (probe.2 (x.1 i)) (if x.2 i then !(s i) else s i))).card
  let Perm := Equiv.Perm I
  ∀ (σ : Perm) (S : Finset I), 4 ≤ S.card →
    let live := fun (x : Hidden) => Finset.univ.filter (fun i => x.1 i ≠ σ i) = S
    let rel := fun (x : Hidden) => x.1.trans σ.symm
    let same := fun (x y : Hidden) => ∀ i j : I,
      (∃ a : Nat, ((rel x)^a) i = j) ↔ (∃ a : Nat, ((rel y)^a) i = j)
    let probe := fun (U : Finset I) =>
      (((fun i => if i ∈ U then 1 else 3),
        (fun j => if σ.symm j ∈ U then 3 else 1)) : Probe)
    let bit := fun (x : Hidden) (U : Finset I) => decide (ans x (probe U) % 2 = 1)
    (∀ (q d : Nat) (cuts : Fin q → Finset I),
      (∀ x y : Hidden, live x → live y → ¬ same x y →
        d ≤ (Finset.univ.filter (fun h => bit x (cuts h) ≠ bit y (cuts h))).card) ↔
      ∀ A : Finset I, A ⊆ S → 2 ≤ A.card → 2 ≤ (S \ A).card →
        d ≤ (Finset.univ.filter (fun h => cuts h ∩ S = A ∨ cuts h ∩ S = S \ A)).card) ∧
    (∀ q : Nat,
      (∃ ask : List Bool → Finset I,
        let transcript := fun (x : Hidden) =>
          (List.range q).foldl (fun hist _ => hist ++ [bit x (ask hist)]) []
        ∀ x y : Hidden, live x → live y → transcript x = transcript y → same x y) ↔
      2^(S.card-1)-S.card-1 ≤ q) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  intro m σ S hs
  let β := Equiv.Perm (Fin m) × (Fin m → Bool)
  let p (x : β) : Equiv.Perm (Fin m) := x.1.trans σ.symm
  let live (x : β) : Prop := Finset.univ.filter (fun i => x.1 i ≠ σ i) = S
  let same (x y : β) : Prop := ∀ i j : Fin m,
    (∃ a : ℕ, (p x^a) i=j) ↔ (∃ a : ℕ, (p y^a) i=j)
  let fits (a : Fin 4) (v : Bool) := a=3 ∨ a=(if v then 1 else 2)
  let ans (x : β) (U : Finset (Fin m)) : Finset (Fin m→Bool) :=
    Finset.univ.filter (fun s => ∀ i, fits (if i∈U then 1 else 3) (s i) ∧
      fits (if σ.symm (x.1 i)∈U then 3 else 1) (if x.2 i then !(s i) else s i))
  let bit (x : β) (U : Finset (Fin m)) : Bool := decide ((ans x U).card % 2 = 1)
  let diff (A : Finset (Fin m)) := S\A
  let rawHit (A U : Finset (Fin m)) := U∩S=A ∨ U∩S=diff A
  letI : DecidableEq (Fin m) := instDecidableEqFin m
  have hsame (x y : β) : same x y ↔ L_lib_1959_aux.samePart (p x) (p y) :=
    L_lib_1959_aux.samePart_nat _ _
  have hsurj (f : Equiv.Perm (Fin m)) : ∃ x, p x=f :=
    ⟨⟨f.trans σ,fun _ => false⟩,L_lib_1959_aux.relative_realize σ f⟩
  have hlive (x : β) : live x ↔ Equiv.Perm.support (p x)=S := by
    have e := L_lib_1959_aux.support_rel x.1 σ
    have e' : Finset.univ.filter (fun i => x.1 i ≠ σ i)=L_lib_1959_aux.supportOf x.1 σ := by
      ext i
      simp [L_lib_1959_aux.supportOf]
    unfold live p
    rw [e',e]
  have hbit (x : β) (U : Finset (Fin m)) : bit x U=L_lib_1959_aux.bit (p x) U := by
    trans L_lib_1959_aux.parity σ x.1 x.2 U
    · have eq : ans x U=L_lib_1959_aux.choices σ x.1 x.2 U := by
        ext s
        unfold ans L_lib_1959_aux.choices
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        simp only [fits,L_lib_1959_aux.fits]
        apply forall_congr'
        intro i
        by_cases hi : i∈U <;> by_cases hj : σ.symm (x.1 i)∈U <;>
          cases hw : x.2 i <;> cases hh : s i <;>
          simp only [hi,hj,hw,hh,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true,
            Bool.not_true,Bool.not_false]
      apply decide_eq_decide.mpr
      rw [eq]
    · exact L_lib_1959_aux.bridge _ _ _ _
  constructor
  · intro q d cuts
    have eL (x y : β) : (Finset.univ.filter (fun i => bit x (cuts i)≠bit y (cuts i))).card =
        L_lib_1959_aux.separationCount bit cuts x y := by
      unfold L_lib_1959_aux.separationCount
      congr 1
      ext i
      simp
    have H := (L_lib_1959_aux.fixed_ext p live same bit S hlive hsurj hsame hbit q d cuts).trans
      (L_lib_1959_aux.fixed_bank hs q d cuts)
    change (∀ x y, live x → live y → ¬same x y →
      d≤(Finset.univ.filter (fun i => bit x (cuts i)≠bit y (cuts i))).card) ↔
      ∀ A : Finset (Fin m), A⊆S → 2≤A.card → 2≤(diff A).card →
        d≤(Finset.univ.filter (fun i => rawHit A (cuts i))).card
    simp only [eL]
    refine H.trans ?_
    have e' (A : Finset (Fin m)) : diff A = S\A := by
      ext z
      simp only [diff,Finset.mem_sdiff]
    have e (A : Finset (Fin m)) : L_lib_1959_aux.hitCount S A cuts =
        (Finset.univ.filter (fun i => rawHit A (cuts i))).card := by
      unfold L_lib_1959_aux.hitCount
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simp only [L_lib_1959_aux.splitHit,rawHit,e']
      have E₁ : @Min.min (Finset (Fin m))
          (@Finset.instMin (Fin m) (fun a b => Classical.propDecidable (a=b))) (cuts i) S =
          @Min.min (Finset (Fin m)) (@Finset.instMin (Fin m) (instDecidableEqFin m)) (cuts i) S := by
        ext z
        simp only [Finset.mem_inter]
      rw [E₁]
    constructor
    · intro H A hA hA' hA''
      simpa only [e] using H A ⟨hA,hA',by simpa only [e'] using hA''⟩
    · intro H A hA
      simpa only [e] using H A hA.1 hA.2.1 (by simpa only [e'] using hA.2.2)
  · intro q
    exact (L_lib_1959_aux.adaptive_ext p live same bit S hlive hsurj hsame hbit q).trans
      (L_lib_1959_aux.adaptive_bank hs q)
