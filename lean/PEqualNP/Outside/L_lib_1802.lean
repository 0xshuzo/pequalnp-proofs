import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1802_aux

open Finset

abbrev Mask (p : ℕ) := Finset (Fin p)
abbrev Probe (p : ℕ) := Mask p × Mask p
abbrev Table (p : ℕ) := Mask p → ℕ
abbrev Idx (p : ℕ) := Sigma (fun _ : Mask p => Mask p)

variable {p : ℕ}

def pins (a : Probe p) := a.1 ∪ a.2
def ok (a : Probe p) := Disjoint a.1 a.2
def sign (S A : Mask p) : Probe p := (A, S \ A)

theorem pins_canonical (d : DecidableEq (Fin p)) (A B : Mask p) :
    @max (Mask p) (@Finset.instMax (Fin p) d) A B = pins (A,B) := by
  have hd : d = instDecidableEqFin p := Subsingleton.elim _ _
  subst d
  rfl

theorem pins_eta (a : Probe p) : pins (a.1,a.2) = pins a := by
  cases a
  rfl

noncomputable def ans (f : Table p) (a : Probe p) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ.filter (fun X => a.1 ⊆ X ∧ Disjoint a.2 X)).sum f

noncomputable def nz (f : Table p) : Finset (Mask p) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun X => f X ≠ 0)

def amb (r : ℕ) (f g : Table p) :=
  (nz f).card ≤ 2^(r-1) ∧ (nz g).card ≤ 2^(r-1) ∧ f ≠ g ∧
    ∀ a : Probe p, ok a → (pins a).card < r → ans f a = ans g a

noncomputable def hits {N : ℕ} (S : Fin N → Probe p) (f g : Table p) : Finset (Fin N) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun i => ans f (S i) ≠ ans g (S i))

theorem mem_hits {N : ℕ} (S : Fin N → Probe p) (f g : Table p) (i : Fin N) :
    i ∈ hits S f g ↔ ans f (S i) ≠ ans g (S i) := by
  exact (@mem_filter _ _ (fun _ => Classical.propDecidable _) univ i).trans
    ⟨And.right, fun h => ⟨mem_univ _,h⟩⟩

def protects {N : ℕ} (S : Fin N → Probe p) (r d : ℕ) : Prop :=
  ∀ f g : Table p, amb r f g → d ≤ (hits S f g).card

theorem pins_sign {S A : Mask p} (h : A ⊆ S) : pins (sign S A) = S := by
  exact union_sdiff_of_subset h

theorem ok_sign (S A : Mask p) : ok (sign S A) := by
  exact disjoint_sdiff

theorem sign_pins {a : Probe p} (h : ok a) : sign (pins a) a.1 = a := by
  rcases a with ⟨A,B⟩
  change Disjoint A B at h
  change (A, (A ∪ B) \ A) = (A,B)
  congr 1
  ext i
  simp only [mem_sdiff, mem_union]
  have hd : i ∈ A → i ∉ B := fun hA hB => Finset.disjoint_left.mp h hA hB
  tauto

theorem fit_sign {X S A : Mask p} (ha : A ⊆ S) :
    A ⊆ X ∧ Disjoint (S \ A) X ↔ X ∩ S = A := by
  rw [Finset.disjoint_left, Finset.ext_iff]
  constructor
  · rintro ⟨hX,hd⟩ i
    simp only [mem_inter]
    constructor
    · exact fun ⟨hx,hs⟩ => by
        by_contra hn
        exact hd (mem_sdiff.mpr ⟨hs,hn⟩) hx
    · exact fun hi => ⟨hX hi,ha hi⟩
  · intro h
    refine ⟨fun i hi => (mem_inter.mp ((h i).2 hi)).1, ?_⟩
    intro i hi hX
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    exact hn ((h i).1 (mem_inter.mpr ⟨hX,hs⟩))

def bin (S A : Mask p) : Finset (Mask p) := univ.filter (fun X => X ∩ S = A)

def mass (f : Table p) (S A : Mask p) : ℕ := (bin S A).sum f

theorem mem_bin (X S A : Mask p) : X ∈ bin S A ↔ X ∩ S = A := by simp [bin]

theorem ans_sign (f : Table p) {S A : Mask p} (ha : A ⊆ S) :
    ans f (sign S A) = mass f S A := by
  unfold ans mass
  congr 1
  ext X
  rw [mem_bin]
  exact (@mem_filter _ (fun X => A ⊆ X ∧ Disjoint (S \ A) X)
    (fun _ => Classical.propDecidable _) univ X).trans
    (by simp only [mem_univ, true_and]; exact fit_sign ha)

theorem mass_full (f : Table p) (A : Mask p) :
    mass f univ A = f A := by
  have h : bin univ A = {A} := by ext X; simp [mem_bin]
  rw [mass, h, sum_singleton]

theorem erase_inter (X S : Mask p) (i : Fin p) :
    X ∩ S.erase i = (X ∩ S).erase i := by
  ext j
  simp only [mem_inter, mem_erase]
  tauto

theorem mass_split (f : Table p) {S A : Mask p} {i : Fin p} (hi : i ∈ S) (hn : i ∉ A) :
    mass f (S.erase i) A = mass f S A + mass f S (insert i A) := by
  have dis : Disjoint (bin S A) (bin S (insert i A)) := by
    rw [Finset.disjoint_left]
    intro X h₁ h₂
    have he := ((mem_bin X S A).1 h₁).symm.trans ((mem_bin X S (insert i A)).1 h₂)
    exact hn (he ▸ mem_insert_self i A)
  have eq : bin (S.erase i) A = bin S A ∪ bin S (insert i A) := by
    ext X
    simp only [mem_union, mem_bin, erase_inter]
    by_cases hx : i ∈ X
    · have hxs : i ∈ X ∩ S := mem_inter.mpr ⟨hx,hi⟩
      constructor
      · intro h
        right
        rw [← h, insert_erase hxs]
      · rintro (h | h)
        · exact False.elim (hn (h ▸ hxs))
        · rw [h, erase_insert hn]
    · have hxs : i ∉ X ∩ S := fun h => hx (mem_inter.mp h).1
      rw [erase_eq_of_notMem hxs]
      exact ⟨Or.inl, fun h => h.elim id (fun e => False.elim (hxs (e ▸ mem_insert_self i A)))⟩
  unfold mass
  rw [eq, sum_union dis]

theorem refine_mass (f : Table p) {S U A : Mask p} (hs : S ⊆ U) :
    mass f S A =
      ∑ D ∈ (U.powerset.filter (fun B => B ∩ S = A)), mass f U D := by
  unfold mass
  let T := U.powerset.filter (fun B => B ∩ S = A)
  have hinter (X : Mask p) : (X ∩ U) ∩ S = X ∩ S := by
    rw [inter_assoc, inter_eq_right.mpr hs]
  have hm : ∀ X ∈ bin S A, X ∩ U ∈ T := by
    intro X hX
    simp only [T, mem_filter, mem_powerset]
    exact ⟨inter_subset_right, (hinter X).trans ((mem_bin X S A).1 hX)⟩
  rw [← sum_fiberwise_of_maps_to hm f]
  apply sum_congr rfl
  intro D hD
  congr 1
  have hd : D ∩ S = A := (mem_filter.mp hD).2
  ext X
  simp only [mem_filter, mem_bin]
  exact ⟨And.right, fun he => ⟨(hinter X).symm.trans (congrArg (· ∩ S) he |>.trans hd), he⟩⟩

theorem bad_bin_has_nz {f g : Table p} {S A : Mask p}
    (h : mass f S A ≠ mass g S A) :
    ∃ X ∈ nz f ∪ nz g, X ∩ S = A := by
  classical
  by_contra! hn
  apply h
  apply sum_congr rfl
  intro X hX
  by_contra hfg
  have hm : X ∈ nz f ∪ nz g := by
    simp only [nz, mem_union, mem_filter, mem_univ, true_and]
    by_cases hf : f X = 0
    · exact Or.inr (by omega)
    · exact Or.inl hf
  exact hn X hm ((mem_bin X S A).1 hX)

theorem minimal_bad {r : ℕ} (hr : 0 < r) {f g : Table p} (hf : amb r f g) :
    ∃ S : Mask p, S.card = r ∧ ∀ A ⊆ S, mass f S A ≠ mass g S A := by
  classical
  have ne : ∃ A, f A ≠ g A := by
    by_contra! h
    exact hf.2.2.1 (funext h)
  obtain ⟨A,ha⟩ := ne
  have bad : ∃ n, ∃ S : Mask p, S.card = n ∧ ∃ A ⊆ S, mass f S A ≠ mass g S A :=
    ⟨_, univ, rfl, A, subset_univ _, by simpa [mass_full] using ha⟩
  obtain ⟨S,hS,A0,hA,h0⟩ := Nat.find_spec bad
  have hlarge : r ≤ S.card := by
    by_contra! hlt
    apply h0
    rw [← ans_sign f hA, ← ans_sign g hA]
    exact hf.2.2.2 _ (ok_sign S A0) (by rwa [pins_sign hA])
  have small {U T : Mask p} (hle : U.card < S.card) (hT : T ⊆ U) :
      mass f U T = mass g U T := by
    by_contra hh
    have hm := Nat.find_min' bad ⟨U,rfl,T,hT,hh⟩
    omega
  have toggle (i : Fin p) (T : Mask p) (hi : i ∈ S) (hn : i ∉ T)
      (hT : T ⊆ S) : mass f S T ≠ mass g S T ↔
        mass f S (insert i T) ≠ mass g S (insert i T) := by
    have hsub : T ⊆ S.erase i := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => hn (h ▸ hx),hT hx⟩
    have hip := card_erase_lt_of_mem hi
    have eq := small hip hsub
    rw [mass_split f hi hn, mass_split g hi hn] at eq
    omega
  have prop (T : Mask p) (hT : T ⊆ S) :
      mass f S T ≠ mass g S T ↔ mass f S ∅ ≠ mass g S ∅ := by
    induction T using Finset.induction_on with
    | empty => rfl
    | @insert i T hi ih =>
      have hts := (subset_insert i T).trans hT
      exact (toggle i T (hT (mem_insert_self i T)) hi hts).symm.trans (ih hts)
  have each : ∀ T ⊆ S, mass f S T ≠ mass g S T := by
    intro T hT
    exact (prop T hT).2 ((prop A0 hA).1 h0)
  refine ⟨S, le_antisymm ?_ hlarge, each⟩
  have hc : S.powerset.card ≤ (nz f ∪ nz g).card := by
    apply card_le_card_of_surjOn (fun X => X ∩ S)
    intro T hT
    obtain ⟨X,hX,hXT⟩ := bad_bin_has_nz (each T (mem_powerset.mp hT))
    exact ⟨X,hX,hXT⟩
  have hbound := hc.trans ((card_union_le _ _).trans (Nat.add_le_add hf.1 hf.2.1))
  rw [card_powerset] at hbound
  have he : 2^(r-1) + 2^(r-1) = (2:ℕ)^r := by
    calc
      _ = 2^(r-1)*2 := by omega
      _ = _ := by rw [← pow_succ, show r-1+1=r by omega]
  rw [he] at hbound
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hbound

noncomputable def allProbes (p k : ℕ) : Finset (Probe p) := by
  classical exact univ.filter (fun a => ok a ∧ (pins a).card = k)

theorem mem_allProbes {a : Probe p} {k : ℕ} :
    a ∈ allProbes p k ↔ ok a ∧ (pins a).card = k := by
  classical simp [allProbes]

theorem count_probes (p k : ℕ) : (allProbes p k).card = p.choose k * 2^k := by
  classical
  let T : Finset (Idx p) := (powersetCard k (univ : Mask p)).sigma (fun S => S.powerset)
  have cardT : T.card = p.choose k * 2^k := by
    simp only [T, card_sigma, card_powerset]
    have hs : ∀ S ∈ powersetCard k (univ : Mask p), S.card = k :=
      fun _ h => (mem_powersetCard.mp h).2
    rw [sum_congr rfl (fun S h => congrArg (fun e => (2:ℕ)^e) (hs S h))]
    simp
  let enc : Idx p → Probe p := fun z => sign z.1 z.2
  have decomp {z : Idx p} (hz : z ∈ T) :
      z.1.card = k ∧ z.2 ⊆ z.1 := by
    obtain ⟨hS,hA⟩ := mem_sigma.mp hz
    exact ⟨(mem_powersetCard.mp hS).2, mem_powerset.mp hA⟩
  have map : Set.MapsTo enc (↑T) ↑(allProbes p k) := by
    intro z hz
    obtain ⟨hS,hA⟩ := decomp hz
    exact mem_allProbes.mpr ⟨ok_sign _ _, by simpa [enc, pins_sign hA] using hS⟩
  have inj : Set.InjOn enc (↑T) := by
    intro x hx y hy h
    have hS : x.1 = y.1 := by
      simpa [enc, pins_sign (decomp hx).2, pins_sign (decomp hy).2] using congrArg pins h
    have hA : x.2 = y.2 := congrArg Prod.fst h
    cases x; cases y; simp_all
  have surj : Set.SurjOn enc ↑T ↑(allProbes p k) := by
    intro a ha
    obtain ⟨hok,hk⟩ := mem_allProbes.mp ha
    refine ⟨⟨pins a,a.1⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hk⟩, ?_⟩,
      sign_pins hok⟩
    exact mem_powerset.mpr subset_union_left
  exact (le_antisymm (card_le_card_of_surjOn enc surj) (card_le_card_of_injOn enc map inj)).trans cardT

noncomputable def badProbes (k : ℕ) (f g : Table p) : Finset (Probe p) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (allProbes p k).filter (fun a => ans f a ≠ ans g a)

theorem mem_badProbes (k : ℕ) (f g : Table p) (a : Probe p) :
    a ∈ badProbes k f g ↔ a ∈ allProbes p k ∧ ans f a ≠ ans g a := by
  exact @mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

theorem lower_count {r k : ℕ} (hr : 0 < r) (hrk : r ≤ k) {f g : Table p} (h : amb r f g) :
    (p-r).choose (k-r) * 2^r ≤ (badProbes k f g).card := by
  classical
  obtain ⟨S, hS, hbad⟩ := minimal_bad hr h
  let T := (univ \ S).powersetCard (k-r)
  have ht (U : Mask p) (hu : U ∈ T) : (S ∪ U).card = k := by
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hu
    have hd : Disjoint S U := Finset.disjoint_left.mpr fun x hX hY =>
      (mem_sdiff.mp (h₁ hY)).2 hX
    rw [card_union_of_disjoint hd, hS, h₂]
    omega
  let D := T ×ˢ S.powerset
  have hd : D.card = (p-r).choose (k-r) * 2^r := by
    simp [D, T, card_powersetCard, card_powerset, card_sdiff_of_subset (subset_univ S), hS]
  have ex (U A : Mask p) (hA : A ⊆ S) :
      ∃ B ⊆ S ∪ U, B ∩ S = A ∧ ans f (sign (S ∪ U) B) ≠ ans g (sign (S ∪ U) B) := by
    by_contra! hc
    apply hbad A hA
    rw [refine_mass f (U := S ∪ U) subset_union_left,
      refine_mass g (U := S ∪ U) subset_union_left]
    apply sum_congr rfl
    intro B hB
    obtain ⟨hB, hEq⟩ := mem_filter.mp hB
    have hsub := mem_powerset.mp hB
    rw [← ans_sign f hsub, ← ans_sign g hsub]
    exact hc B hsub hEq
  let enc (z : Probe p) : Probe p :=
    if hA : z.2 ⊆ S then sign (S ∪ z.1) (Classical.choose (ex z.1 z.2 hA)) else (∅,∅)
  have spec {z : Probe p} (hz : z ∈ D) :
      enc z ∈ badProbes k f g ∧ pins (enc z) = S ∪ z.1 ∧ (enc z).1 ∩ S = z.2 := by
    obtain ⟨hu,ha⟩ := mem_product.mp hz
    have has := mem_powerset.mp ha
    obtain ⟨hB,hBe,hBn⟩ := Classical.choose_spec (ex z.1 z.2 has)
    simp only [enc, dif_pos has]
    exact ⟨(mem_badProbes _ _ _ _).mpr ⟨mem_allProbes.mpr ⟨ok_sign _ _,
      (congrArg Finset.card (pins_sign hB)).trans (ht z.1 hu)⟩,hBn⟩,
      pins_sign hB, hBe⟩
  rw [← hd]
  apply card_le_card_of_injOn enc (fun _ hx => (spec hx).1)
  intro x hx y hy he
  have hA : x.2 = y.2 := (spec hx).2.2.symm.trans
    ((congrArg (fun z => z.1 ∩ S) he).trans (spec hy).2.2)
  have hU : S ∪ x.1 = S ∪ y.1 := (spec hx).2.1.symm.trans
    ((congrArg pins he).trans (spec hy).2.1)
  refine Prod.ext ?_ hA
  have xu : x.1 ⊆ univ \ S := (mem_powersetCard.mp (mem_product.mp hx).1).1
  have yu : y.1 ⊆ univ \ S := (mem_powersetCard.mp (mem_product.mp hy).1).1
  ext i
  constructor
  · intro hi
    have hj : i ∈ S ∪ y.1 := hU ▸ mem_union_right S hi
    exact (mem_union.mp hj).resolve_left (mem_sdiff.mp (xu hi)).2
  · intro hi
    have hj : i ∈ S ∪ x.1 := hU.symm ▸ mem_union_right S hi
    exact (mem_union.mp hj).resolve_left (mem_sdiff.mp (yu hi)).2

def flip (i : Fin p) (X : Mask p) : Mask p :=
  if i ∈ X then X.erase i else insert i X

theorem flip_at (i : Fin p) (X : Mask p) : i ∈ flip i X ↔ i ∉ X := by
  by_cases hi : i ∈ X <;> simp [flip, hi]

theorem flip_other {i j : Fin p} (hj : j ≠ i) (X : Mask p) : j ∈ flip i X ↔ j ∈ X := by
  by_cases hi : i ∈ X <;> simp [flip, hi, hj]

theorem flip_inv (i : Fin p) : Function.Involutive (flip i) := by
  intro X
  ext j
  by_cases h : j = i
  · subst j
    simp [flip_at]
  · simp [flip_other h]

theorem flip_sdiff {i : Fin p} {S : Mask p} (hi : i ∈ S) (X : Mask p) :
    flip i X \ S = X \ S := by
  ext j
  by_cases h : j = i
  · subst j
    simp [hi]
  · simp [flip_other h]

theorem flip_inter {i : Fin p} {S : Mask p} (hi : i ∈ S) (X : Mask p) :
    flip i X ∩ S = flip i (X ∩ S) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [flip_at, hi]
  · simp [flip_other h]

theorem flip_card {i : Fin p} (X : Mask p) :
    (flip i X).card % 2 = 1 ↔ X.card % 2 = 0 := by
  by_cases h : i ∈ X
  · have he := card_erase_of_mem h
    have hp := card_pos.mpr ⟨i,h⟩
    simp only [flip, ite_eq_left h]
    omega
  · rw [flip, ite_eq_right h, card_insert_of_notMem h]
    omega

theorem card_flip {i : Fin p} {s t : Finset (Mask p)}
    (h : ∀ X, X ∈ s ↔ flip i X ∈ t) : s.card = t.card := by
  apply le_antisymm
  · exact card_le_card_of_injOn (flip i) (fun X hX => (h X).1 hX)
      (flip_inv i).injective.injOn
  · exact card_le_card_of_surjOn (flip i) (fun X hX =>
      ⟨flip i X, (h _).2 (by rw [flip_inv i X]; exact hX), flip_inv i X⟩)

def half (S T : Mask p) (e : ℕ) (X : Mask p) : Prop :=
  X \ S = T ∧ (X ∩ S).card % 2 = e

noncomputable def part (S T : Mask p) (e : ℕ) : Table p := by
  classical
  exact fun X => if half S T e X then 1 else 0

theorem flip_half {i : Fin p} {S T : Mask p} (hi : i ∈ S) (X : Mask p) :
    half S T 0 X ↔ half S T 1 (flip i X) := by
  simp [half, flip_sdiff hi, flip_inter hi, flip_card]

theorem mem_nz_part {S T X : Mask p} {e : ℕ} : X ∈ nz (part S T e) ↔ half S T e X := by
  classical
  by_cases h : half S T e X <;> simp [nz,part,h]

theorem sdiff_inter_unique {S X Y : Mask p} (h₁ : X \ S = Y \ S) (h₂ : X ∩ S = Y ∩ S) :
    X = Y := by
  ext i
  have ha := Finset.ext_iff.mp h₁ i
  have hb := Finset.ext_iff.mp h₂ i
  by_cases hi : i ∈ S
  · simpa [hi] using hb
  · simpa [hi] using ha

theorem part_sparse {r : ℕ} (hr : 0 < r) {S T : Mask p} (hS : S.card = r) :
    (nz (part S T 0)).card ≤ 2^(r-1) ∧ (nz (part S T 1)).card ≤ 2^(r-1) := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  let U0 := nz (part S T 0)
  let U1 := nz (part S T 1)
  have hf : U0.card = U1.card := card_flip (fun X => by
    simp only [U0,U1,mem_nz_part]
    exact flip_half hi X)
  have hd : Disjoint U0 U1 := by
    rw [Finset.disjoint_left]
    intro X h0 h1
    have h0' := (mem_nz_part.mp h0).2
    have h1' := (mem_nz_part.mp h1).2
    omega
  have hcap : (U0 ∪ U1).card ≤ S.powerset.card := by
    apply card_le_card_of_injOn (fun X => X ∩ S)
    · exact fun X _ => mem_powerset.mpr inter_subset_right
    · intro X hx Y hy hxy
      have hm (Z : Mask p) (hz : Z ∈ U0 ∪ U1) : Z \ S = T := by
        rcases mem_union.mp hz with h0 | h1
        · exact (mem_nz_part.mp h0).1
        · exact (mem_nz_part.mp h1).1
      exact sdiff_inter_unique ((hm X hx).trans (hm Y hy).symm) hxy
  rw [card_union_of_disjoint hd, card_powerset, hS, ← hf] at hcap
  have hp : (2:ℕ)^r = 2^(r-1)*2 := by
    conv_lhs => rw [show r=r-1+1 by omega, pow_succ]
  rw [hp] at hcap
  have h₀ : U0.card ≤ 2^(r-1) := by omega
  exact ⟨h₀, hf ▸ h₀⟩

theorem part_ne {S T : Mask p} (hT : T ⊆ univ \ S) : part S T 0 ≠ part S T 1 := by
  have hd : Disjoint T S := Finset.disjoint_left.mpr
    fun _ hi hS => (mem_sdiff.mp (hT hi)).2 hS
  have hD : T \ S = T := by
    ext i
    exact mem_sdiff.trans ⟨And.left, fun hi => ⟨hi,(mem_sdiff.mp (hT hi)).2⟩⟩
  have he : T ∩ S = ∅ := disjoint_iff_inter_eq_empty.mp hd
  intro hf
  have hh := congrFun hf T
  simp [part, half,hD,he] at hh

def queryFit (a : Probe p) (X : Mask p) : Prop := a.1 ⊆ X ∧ Disjoint a.2 X

noncomputable def cell (a : Probe p) (S T : Mask p) (e : ℕ) : Finset (Mask p) := by
  classical exact univ.filter (fun X => queryFit a X ∧ half S T e X)

theorem ans_part (a : Probe p) (S T : Mask p) (e : ℕ) :
    ans (part S T e) a = (cell a S T e).card := by
  classical
  unfold ans part
  change ∑ X ∈ univ.filter (queryFit a), (if half S T e X then (1:ℕ) else 0) =
    (cell a S T e).card
  rw [← sum_filter]
  have he : (univ.filter (queryFit a)).filter (half S T e) = cell a S T e := by
    ext X
    simp [cell,and_assoc]
  rw [he]
  simp

theorem same_pins_flip {i : Fin p} {a : Probe p} (hi : i ∉ pins a) (X : Mask p) :
    queryFit a (flip i X) ↔ queryFit a X := by
  unfold queryFit
  simp only [Finset.disjoint_left]
  have h₁ : ∀ j ∈ a.1, j ≠ i := fun _ hj h => hi (h ▸ mem_union_left a.2 hj)
  have h₂ : ∀ j ∈ a.2, j ≠ i := fun _ hj h => hi (h ▸ mem_union_right a.1 hj)
  constructor
  · rintro ⟨hpos,hneg⟩
    exact ⟨fun _ hj => (flip_other (h₁ _ hj) X).1 (hpos hj),
      fun _ hj hx => hneg hj ((flip_other (h₂ _ hj) X).2 hx)⟩
  · rintro ⟨hpos,hneg⟩
    exact ⟨fun _ hj => (flip_other (h₁ _ hj) X).2 (hpos hj),
      fun _ hj hx => hneg hj ((flip_other (h₂ _ hj) X).1 hx)⟩

theorem missing_equal {i : Fin p} {a : Probe p} {S T : Mask p}
    (hi : i ∈ S) (hn : i ∉ pins a) :
    ans (part S T 0) a = ans (part S T 1) a := by
  rw [ans_part, ans_part]
  apply card_flip (i := i)
  intro X
  simp [cell, same_pins_flip hn X, ← flip_half hi X]

theorem part_amb {r : ℕ} (hr : 0 < r) {S T : Mask p} (hS : S.card = r)
    (hT : T ⊆ univ \ S) : amb r (part S T 0) (part S T 1) := by
  obtain ⟨h₀,h₁⟩ := part_sparse (T := T) hr hS
  refine ⟨h₀,h₁,part_ne hT,?_⟩
  intro a _ hw
  have hns : ¬S ⊆ pins a := fun hsub => by
    have hc := card_le_card hsub
    omega
  obtain ⟨i,hi,hn⟩ := not_subset.mp hns
  exact missing_equal hi hn

theorem hit_part {a : Probe p} (ha : ok a) {S T : Mask p}
    (hh : ans (part S T 0) a ≠ ans (part S T 1) a) :
    S ⊆ pins a ∧ T ∩ (pins a \ S) = a.1 \ S := by
  have hsub : S ⊆ pins a := fun i hi => by
    by_contra hn
    exact hh (missing_equal hi hn)
  refine ⟨hsub,?_⟩
  rw [ans_part, ans_part] at hh
  have ex : ∃ X, queryFit a X ∧ X \ S = T := by
    by_contra! hn
    have hz (e : ℕ) : cell a S T e = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      have hx : queryFit a X ∧ half S T e X := by simpa [cell] using hX
      exact hn X hx.1 hx.2.1
    exact hh (by rw [hz,hz])
  obtain ⟨X,hfit,hT⟩ := ex
  have hXA : X ∩ pins a = a.1 := by
    have hs : a.1 ⊆ pins a := subset_union_left
    apply (fit_sign (X := X) hs).mp
    have hsign := congrArg Prod.snd (sign_pins ha)
    change pins a \ a.1 = a.2 at hsign
    exact ⟨hfit.1,hsign.symm ▸ hfit.2⟩
  rw [← hT, ← hXA]
  ext i
  simp only [mem_inter,mem_sdiff]
  tauto

def witnesses (p r : ℕ) : Finset (Idx p) :=
  (powersetCard r (univ : Mask p)).sigma (fun S => (univ \ S).powerset)

theorem witness_card (p r : ℕ) : (witnesses p r).card = p.choose r * 2^(p-r) := by
  unfold witnesses
  rw [card_sigma]
  have h (S : Mask p) (hs : S ∈ powersetCard r (univ : Mask p)) :
      (univ \ S).powerset.card = 2^(p-r) := by
    rw [card_powerset, card_sdiff_of_subset (subset_univ S), (mem_powersetCard.mp hs).2]
    simp
  rw [sum_congr rfl h]
  simp

def rate (p r w : ℕ) := w.choose r * 2^(p-w)

noncomputable def wHits (r : ℕ) (a : Probe p) : Finset (Idx p) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (witnesses p r).filter (fun z => ans (part z.1 z.2 0) a ≠ ans (part z.1 z.2 1) a)

theorem mem_wHits (r : ℕ) (a : Probe p) (z : Idx p) :
    z ∈ wHits r a ↔ z ∈ witnesses p r ∧
      ans (part z.1 z.2 0) a ≠ ans (part z.1 z.2 1) a := by
  exact @mem_filter _ _ (fun _ => Classical.propDecidable _) _ _

theorem bound_hits {r : ℕ} {a : Probe p} (ha : ok a) :
    (wHits r a).card ≤ rate p r (pins a).card := by
  classical
  let P := pins a
  let U : Finset (Idx p) := (P.powersetCard r).sigma (fun _ => (univ \ P).powerset)
  have hU : U.card = rate p r P.card := by
    simp [U,rate,card_sdiff_of_subset (subset_univ P)]
  let enc : Idx p → Idx p := fun z => ⟨z.1,z.2 \ P⟩
  have info {z : Idx p} (hz : z ∈ wHits r a) :
      z.1 ⊆ P ∧ z.1.card = r ∧ z.2 ⊆ univ \ z.1 ∧ z.2 ∩ (P \ z.1) = a.1 \ z.1 := by
    obtain ⟨hw,hh⟩ := (mem_wHits r a z).mp hz
    obtain ⟨hS,hT⟩ := mem_sigma.mp hw
    obtain ⟨hps,he⟩ := hit_part ha hh
    exact ⟨hps,(mem_powersetCard.mp hS).2,mem_powerset.mp hT,he⟩
  rw [← hU]
  apply card_le_card_of_injOn enc
  · intro z hz
    obtain ⟨hS,hs,ht,_⟩ := info hz
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hS,hs⟩,mem_powerset.mpr ?_⟩
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  · rintro ⟨S,T⟩ hx ⟨S',T'⟩ hy he
    change (⟨S,T \ P⟩ : Idx p) = ⟨S',T' \ P⟩ at he
    have hS := congrArg Sigma.fst he
    change S = S' at hS
    subst S'
    have hrem : T \ P = T' \ P := congrArg (fun z : Idx p => z.2) he
    obtain ⟨_,_,ht,hA⟩ := info hx
    obtain ⟨_,_,ht',hA'⟩ := info hy
    have hm : T = T' := by
      ext i
      by_cases hi : i ∈ P
      · by_cases hs : i ∈ S
        · exact ⟨fun h => False.elim ((mem_sdiff.mp (ht h)).2 hs),
            fun h => False.elim ((mem_sdiff.mp (ht' h)).2 hs)⟩
        · have hK := Finset.ext_iff.mp (hA.trans hA'.symm) i
          simpa [hi,hs] using hK
      · have hK := Finset.ext_iff.mp hrem i
        simpa [hi] using hK
    subst T'
    rfl

theorem rate_cross (p r w : ℕ) (hp : w+1 ≤ p) :
    rate p r (w+1) * (2*(w+1-r)) = rate p r w * (w+1) := by
  calc
    _ = ((w+1).choose r * (w+1-r)) * (2^(p-(w+1)) * 2) := by unfold rate; ring
    _ = (w.choose r * (w+1)) * (2^(p-(w+1)) * 2) := by rw [← Nat.choose_mul_succ_eq]
    _ = _ := by
      rw [← pow_succ, show p-(w+1)+1 = p-w by omega]
      unfold rate
      ring

theorem rate_pos (p r w : ℕ) (hr : r ≤ w) : 0 < rate p r w :=
  Nat.mul_pos (Nat.choose_pos hr) (by positivity)

theorem rate_up_step (p r w : ℕ) (hr : r ≤ w) (hp : w+1 ≤ p) (ht : w+1 < 2*r) :
    rate p r w < rate p r (w+1) := by
  apply Nat.lt_of_mul_lt_mul_right (a := 2*(w+1-r))
  rw [rate_cross p r w hp]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (rate_pos p r w hr)

theorem rate_down_step (p r w : ℕ) (hr : r ≤ w) (hp : w+1 ≤ p) (ht : 2*r < w+1) :
    rate p r (w+1) < rate p r w := by
  apply Nat.lt_of_mul_lt_mul_right (a := 2*(w+1-r))
  rw [rate_cross p r w hp]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (rate_pos p r w hr)

theorem rate_plateau (p r : ℕ) (hr : 0 < r) (hp : 2*r ≤ p) :
    rate p r (2*r) = rate p r (2*r-1) := by
  have hh := rate_cross p r (2*r-1) (by omega)
  rw [show 2*r-1+1 = 2*r by omega, show 2*(2*r-r)=2*r by omega] at hh
  exact Nat.mul_right_cancel (by omega) hh

theorem rate_increase (p r x y : ℕ) (hx : r ≤ x) (hxy : x < y) (hp : y ≤ p) (ht : y < 2*r) :
    rate p r x < rate p r y := by
  induction y with
  | zero => omega
  | succ y ih =>
    have hs := rate_up_step p r y (by omega) hp ht
    by_cases he : x=y
    · subst x
      exact hs
    · exact (ih (by omega) (by omega) (by omega)).trans hs

theorem rate_decrease (p r x y : ℕ) (hx : 2*r ≤ x) (hxy : x < y) (hp : y ≤ p) :
    rate p r y < rate p r x := by
  induction y with
  | zero => omega
  | succ y ih =>
    have hs := rate_down_step p r y (by omega) hp (by omega)
    by_cases he : x=y
    · subst x
      exact hs
    · exact hs.trans (ih (by omega) (by omega))

theorem maximizing (p r b w : ℕ) (hr : 0 < r) (hrb : r ≤ b) (hbp : b ≤ p) (hw : w ≤ b) :
    let k := min b (2*r-1)
    rate p r w ≤ rate p r k ∧
      (rate p r w = rate p r k → w = k ∨ (2*r ≤ b ∧ w = 2*r)) := by
  dsimp only
  let k := min b (2*r-1)
  change rate p r w ≤ rate p r k ∧
    (rate p r w = rate p r k → w = k ∨ (2*r ≤ b ∧ w = 2*r))
  have hkr : r ≤ k := Nat.le_min.mpr ⟨hrb,by omega⟩
  have hkp : k ≤ p := (min_le_left _ _).trans hbp
  have hkt : k < 2*r := by
    have hh : k ≤ 2*r-1 := min_le_right _ _
    omega
  by_cases hEq : w = k
  · subst w
    exact ⟨le_rfl,fun _ => Or.inl rfl⟩
  by_cases hP : w < r
  · have h0 : rate p r w = 0 := by simp [rate,Nat.choose_eq_zero_of_lt hP]
    have hlt : rate p r w < rate p r k := h0 ▸ rate_pos p r k hkr
    exact ⟨hlt.le, fun h => False.elim ((ne_of_lt hlt) h)⟩
  by_cases hL : w < k
  · have hlt := rate_increase p r w k (by omega) hL hkp hkt
    exact ⟨hlt.le, fun h => False.elim ((ne_of_lt hlt) h)⟩
  have hk : k = 2*r-1 := by
    have hh : 2*r-1 ≤ b := by
      by_contra! hb
      have : k = b := min_eq_left hb.le
      omega
    exact min_eq_right hh
  have hw' : 2*r ≤ w := by omega
  have plateau := rate_plateau p r hr (hw'.trans (hw.trans hbp))
  rw [← hk] at plateau
  by_cases he : w = 2*r
  · exact ⟨by rw [he,plateau],fun _ => Or.inr ⟨he ▸ hw,he⟩⟩
  · have hlt := rate_decrease p r (2*r) w le_rfl (by omega) (hw.trans hbp)
    rw [plateau] at hlt
    exact ⟨hlt.le, fun h => False.elim ((ne_of_lt hlt) h)⟩

theorem ratio (p r k : ℕ) (hrk : r ≤ k) (hkp : k ≤ p) :
    rate p r k * (p.choose k * 2^k) =
      (p.choose r * 2^(p-r)) * ((p-r).choose (k-r) * 2^r) := by
  have h₁ : (2:ℕ)^(p-k) * 2^k = 2^p := by rw [← pow_add, Nat.sub_add_cancel hkp]
  have h₂ : (2:ℕ)^(p-r) * 2^r = 2^p := by rw [← pow_add, Nat.sub_add_cancel (hrk.trans hkp)]
  unfold rate
  calc
    _ = (p.choose k * k.choose r) * 2^p := by rw [← h₁]; ring
    _ = (p.choose r * (p-r).choose (k-r)) * 2^p := by rw [Nat.choose_mul hrk]
    _ = _ := by rw [← h₂]; ring

theorem cross_count (r : ℕ) {N : ℕ} (S : Fin N → Probe p) :
    (∑ z ∈ witnesses p r, (hits S (part z.1 z.2 0) (part z.1 z.2 1)).card) =
      ∑ i, (wHits r (S i)).card := by
  simp only [hits, wHits, card_filter]
  rw [sum_comm]

theorem upper_and_sharp (r b : ℕ) (hr : 0 < r) (hrb : r ≤ b) (hbp : b ≤ p)
    {N d : ℕ} (S : Fin N → Probe p) (hs : ∀ i, ok (S i) ∧ (pins (S i)).card ≤ b)
    (hprot : protects S r d) :
    let k := min b (2*r-1)
    let B := p.choose k * 2^k
    let H := (p-r).choose (k-r) * 2^r
    d*B ≤ N*H ∧ (d*B = N*H → ∀ i, (pins (S i)).card = k ∨
      (2*r ≤ b ∧ (pins (S i)).card = 2*r)) := by
  classical
  dsimp only
  let k := min b (2*r-1)
  let B := p.choose k * 2^k
  let H := (p-r).choose (k-r) * 2^r
  let W := p.choose r * 2^(p-r)
  change d*B ≤ N*H ∧ (d*B = N*H → ∀ i, (pins (S i)).card = k ∨
    (2*r ≤ b ∧ (pins (S i)).card = 2*r))
  have hkr : r ≤ k := Nat.le_min.mpr ⟨hrb,by omega⟩
  have hkp : k ≤ p := (min_le_left _ _).trans hbp
  have hW : 0 < W := Nat.mul_pos (Nat.choose_pos (hrb.trans hbp)) (by positivity)
  have hB : 0 < B := Nat.mul_pos (Nat.choose_pos hkp) (by positivity)
  have hR : rate p r k * B = W*H := ratio p r k hkr hkp
  have hQ : d*W ≤ ∑ i, (wHits r (S i)).card := calc
    _ = ∑ _z ∈ witnesses p r, d := by simp [witness_card, W, Nat.mul_comm]
    _ ≤ ∑ z ∈ witnesses p r, (hits S (part z.1 z.2 0) (part z.1 z.2 1)).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hS,hT⟩ := mem_sigma.mp hz
      exact hprot _ _ (part_amb hr (mem_powersetCard.mp hS).2 (mem_powerset.mp hT))
    _ = _ := cross_count r S
  have hMax (i : Fin N) : (wHits r (S i)).card ≤ rate p r k :=
    (bound_hits (hs i).1).trans (maximizing p r b _ hr hrb hbp (hs i).2).1
  have hsum : (∑ i, (wHits r (S i)).card) ≤ N * rate p r k := by
    calc
      _ ≤ ∑ _i : Fin N, rate p r k := sum_le_sum fun i _ => hMax i
      _ = _ := by simp
  have eqM : (N * rate p r k) * B = (N * H) * W := by rw [Nat.mul_assoc,hR]; ring
  have eqL : (d*W)*B = (d*B)*W := by ring
  constructor
  · by_contra! hn
    have hc := Nat.mul_le_mul_right B (hQ.trans hsum)
    rw [eqM,eqL] at hc
    exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_right hn hW)
  · intro hEq i
    apply (maximizing p r b _ hr hrb hbp (hs i).2).2
    by_contra hne
    have hlt : (wHits r (S i)).card < rate p r k :=
      (bound_hits (hs i).1).trans_lt (lt_of_le_of_ne (maximizing p r b _ hr hrb hbp (hs i).2).1 hne)
    have hlt' : (∑ j, (wHits r (S j)).card) < N * rate p r k := calc
      _ < ∑ _j : Fin N, rate p r k := sum_lt_sum (fun j _ => hMax j) ⟨i,mem_univ _,hlt⟩
      _ = _ := by simp
    have hc := Nat.mul_lt_mul_of_pos_right (hQ.trans_lt hlt') hB
    rw [eqM,eqL,hEq] at hc
    exact (lt_irrefl _) hc

noncomputable def repetitions {N : ℕ} (S : Fin N → Probe p) (a : Probe p) : Finset (Fin N) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun i => S i = a)

theorem mem_repetitions {N : ℕ} (S : Fin N → Probe p) (a : Probe p) (i : Fin N) :
    i ∈ repetitions S a ↔ S i = a := by
  exact (@mem_filter _ _ (fun _ => Classical.propDecidable _) univ i).trans
    ⟨And.right, fun h => ⟨mem_univ _,h⟩⟩

theorem construct (r k : ℕ) (hr : 0 < r) (hrk : r ≤ k) (m : ℕ) :
    let B := p.choose k * 2^k
    let H := (p-r).choose (k-r) * 2^r
    ∃ S : Fin (m*B) → Probe p,
      (∀ i, ok (S i) ∧ (pins (S i)).card = k) ∧
      (∀ a, ok a → (pins a).card = k → (repetitions S a).card = m) ∧ protects S r (m*H) := by
  classical
  let B := p.choose k * 2^k
  let H := (p-r).choose (k-r) * 2^r
  let Q := allProbes p k
  let α := {a // a ∈ Q}
  have ca : Fintype.card α = B := by
    change Fintype.card (↥Q) = B
    rw [Fintype.card_coe, count_probes]
  let e : Fin (m*B) ≃ Fin m × α := (Fintype.equivFinOfCardEq (by simp [ca])).symm
  let S : Fin (m*B) → Probe p := fun i => (e i).2.val
  have hS : ∀ i, S i ∈ Q := fun i => (e i).2.property
  have hrep (a : Probe p) (ha : a ∈ Q) : (repetitions S a).card = m := by
    let u : Fin m ↪ Fin (m*B) := ⟨fun j => e.symm (j,⟨a,ha⟩),
      fun _ _ h => congrArg Prod.fst (e.symm.injective h)⟩
    have he : repetitions S a = univ.map u := by
      ext i
      simp only [mem_repetitions, mem_map, mem_univ, true_and]
      constructor
      · intro hi
        refine ⟨(e i).1, ?_⟩
        change e.symm ((e i).1,⟨a,ha⟩) = i
        apply e.symm_apply_eq.mpr
        exact Prod.ext rfl (Subtype.ext hi.symm)
      · rintro ⟨j,rfl⟩
        change (e (e.symm (j,⟨a,ha⟩))).2.val = a
        rw [Equiv.apply_symm_apply]
    rw [he, card_map,card_univ,Fintype.card_fin]
  refine ⟨S,fun i => mem_allProbes.mp (hS i),
    fun a ha hk => hrep a (mem_allProbes.mpr ⟨ha,hk⟩), ?_⟩
  intro f g hg
  have hOn : Set.MapsTo S ↑(hits S f g) ↑(badProbes k f g) := by
    intro i hi
    exact (mem_badProbes _ _ _ _).mpr ⟨hS i,(mem_hits S f g i).mp hi⟩
  rw [card_eq_sum_card_fiberwise hOn]
  have hEq (a : Probe p) (ha : a ∈ badProbes k f g) :
      ((hits S f g).filter (fun i => S i=a)).card = m := by
    obtain ⟨haQ,haN⟩ := (mem_badProbes k f g a).mp ha
    calc
      _ = (repetitions S a).card := by
        congr 1
        ext i
        simp only [mem_filter,mem_hits,mem_repetitions]
        exact ⟨And.right,fun hi => ⟨hi.symm ▸ haN,hi⟩⟩
      _ = m := hrep a haQ
  rw [sum_const_nat hEq]
  exact (Nat.mul_le_mul_left m (lower_count hr hrk hg)).trans_eq (Nat.mul_comm _ _)

theorem main (p r b : ℕ) (hr : 0 < r) (hrb : r ≤ b) (hbp : b ≤ p) :
    let k := min b (2*r-1)
    let B := p.choose k * 2^k
    let H := (p-r).choose (k-r) * 2^r
    (∀ (N d : ℕ) (S : Fin N → Probe p), (∀ i, ok (S i) ∧ (pins (S i)).card ≤ b) →
      protects S r d → d*B ≤ N*H) ∧
    (∀ m : ℕ, ∃ S : Fin (m*B) → Probe p,
      (∀ i, ok (S i) ∧ (pins (S i)).card = k) ∧
      (∀ a, ok a → (pins a).card = k → (repetitions S a).card = m) ∧
      protects S r (m*H)) ∧
    (∀ (N d : ℕ) (S : Fin N → Probe p), (∀ i, ok (S i) ∧ (pins (S i)).card ≤ b) →
      protects S r d → d*B = N*H → ∀ i, (pins (S i)).card = k ∨
      (2*r ≤ b ∧ (pins (S i)).card = 2*r)) := by
  dsimp only
  exact ⟨fun _ _ S hs hp => (upper_and_sharp r b hr hrb hbp S hs hp).1,
    fun m => construct r _ hr (Nat.le_min.mpr ⟨hrb, by omega⟩) m,
    fun _ _ S hs hp => (upper_and_sharp r b hr hrb hbp S hs hp).2⟩

end PEqualNP.Outside.L_lib_1802_aux

theorem PEqualNP.Outside.L_lib_1802 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p r b : Nat), 0 < r → r ≤ b → b ≤ p →
let Mask := Finset (Fin p)
  let Probe := Mask × Mask
  let pins := fun (a : Probe) => (a.1 ∪ a.2).card
  let ok := fun (a : Probe) => Disjoint a.1 a.2
  let ans := fun (f : Mask → Nat) (a : Probe) =>
  (Finset.univ.filter (fun X => a.1 ⊆ X ∧ Disjoint a.2 X)).sum f
  let sparse := fun (f : Mask → Nat) => (Finset.univ.filter (fun X => f X ≠ 0)).card ≤ 2^(r-1)
  let ambiguous := fun (f g : Mask → Nat) => sparse f ∧ sparse g ∧ f ≠ g ∧
  ∀ a : Probe, ok a → pins a < r → ans f a = ans g a
  let protects := fun (N : Nat) (S : Fin N → Probe) (d : Nat) =>
  ∀ f g : Mask → Nat, ambiguous f g →
    d ≤ (Finset.univ.filter (fun i => ans f (S i) ≠ ans g (S i))).card
  let k := min b (2*r-1)
  let B := Nat.choose p k * 2^k
  let H := Nat.choose (p-r) (k-r) * 2^r
  (∀ (N d : Nat) (S : Fin N → Probe), (∀ i, ok (S i) ∧ pins (S i) ≤ b) →
  protects N S d → d*B ≤ N*H) ∧
(∀ m : Nat, ∃ S : Fin (m*B) → Probe,
  (∀ i, ok (S i) ∧ pins (S i) = k) ∧
  (∀ a : Probe, ok a → pins a = k → (Finset.univ.filter (fun i => S i = a)).card = m) ∧
  protects (m*B) S (m*H)) ∧
(∀ (N d : Nat) (S : Fin N → Probe), (∀ i, ok (S i) ∧ pins (S i) ≤ b) →
  protects N S d → d*B = N*H →
  ∀ i, pins (S i) = k ∨ (2*r ≤ b ∧ pins (S i) = 2*r)) := by
  intro p r b hr hrb hbp Mask Probe pins ok ans sparse ambiguous protects k B H
  have hpins (a : Probe) : pins a = (PEqualNP.Outside.L_lib_1802_aux.pins a).card :=
    congrArg Finset.card ((PEqualNP.Outside.L_lib_1802_aux.pins_canonical
      (fun _ _ => Classical.propDecidable _) a.1 a.2).trans
      (PEqualNP.Outside.L_lib_1802_aux.pins_eta a))
  have hans (f : Mask → ℕ) (a : Probe) : ans f a = PEqualNP.Outside.L_lib_1802_aux.ans f a := by rfl
  have hsp (f : Mask → ℕ) : sparse f ↔ (PEqualNP.Outside.L_lib_1802_aux.nz f).card ≤ 2^(r-1) := by rfl
  have hok (a : Probe) : ok a ↔ PEqualNP.Outside.L_lib_1802_aux.ok a := Iff.rfl
  have ham (f g : Mask → ℕ) : ambiguous f g ↔ PEqualNP.Outside.L_lib_1802_aux.amb r f g := by
    constructor
    · rintro ⟨hf,hg,hn,hq⟩
      refine ⟨(hsp f).1 hf,(hsp g).1 hg,hn,?_⟩
      intro a ha hw
      have hw' : pins a < r := by rw [hpins]; exact hw
      simpa only [hans] using hq a ((hok a).2 ha) hw'
    · rintro ⟨hf,hg,hn,hq⟩
      refine ⟨(hsp f).2 hf,(hsp g).2 hg,hn,?_⟩
      intro a ha hw
      rw [hans,hans]
      exact hq a ((hok a).1 ha) (by rw [← hpins]; exact hw)
  have hc (N : ℕ) (S : Fin N → Probe) (f g : Mask → ℕ)
      (D : DecidablePred (fun i => ans f (S i) ≠ ans g (S i))) :
      @Finset.filter (Fin N) _ D Finset.univ = PEqualNP.Outside.L_lib_1802_aux.hits S f g := by
    ext i
    exact (@Finset.mem_filter _ _ D _ _).trans <|
      (by simp only [Finset.mem_univ,true_and,PEqualNP.Outside.L_lib_1802_aux.mem_hits,hans])
  have hprot (N : ℕ) (S : Fin N → Probe) (d : ℕ) :
      protects N S d ↔ PEqualNP.Outside.L_lib_1802_aux.protects S r d := by
    constructor
    · intro h f g hfg
      have hh := h f g ((ham f g).2 hfg)
      change d ≤ (@Finset.filter (Fin N) _ (fun _ => Classical.propDecidable _) Finset.univ).card at hh
      rw [hc N S f g] at hh
      exact hh
    · intro h f g hfg
      change d ≤ (@Finset.filter (Fin N) _ (fun _ => Classical.propDecidable _) Finset.univ).card
      rw [hc N S f g]
      exact h f g ((ham f g).1 hfg)
  obtain ⟨hUp,hMake,hEq⟩ := PEqualNP.Outside.L_lib_1802_aux.main p r b hr hrb hbp
  refine ⟨?_,?_,?_⟩
  · intro N d S hs hp
    exact hUp N d S (fun i => ⟨(hok _).1 (hs i).1,by rw [← hpins]; exact (hs i).2⟩)
      ((hprot N S d).1 hp)
  · intro m
    obtain ⟨S,hS,hCount,hP⟩ := hMake m
    refine ⟨S,fun i => ⟨(hok _).2 (hS i).1,by rw [hpins]; exact (hS i).2⟩,?_,(hprot _ S _).2 hP⟩
    intro a ha hk
    exact hCount a ((hok _).1 ha) (by rw [← hpins]; exact hk)
  · intro N d S hs hp he i
    have hh := hEq N d S (fun i => ⟨(hok _).1 (hs i).1,by rw [← hpins]; exact (hs i).2⟩)
      ((hprot N S d).1 hp) he i
    rw [hpins]
    exact hh
