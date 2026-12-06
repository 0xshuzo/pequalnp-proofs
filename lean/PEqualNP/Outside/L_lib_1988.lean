import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1988_aux

private abbrev I (k : ℕ) := Fin k
private abbrev Ord (k : ℕ) := Equiv.Perm (I k)
private abbrev Mask (k : ℕ) := Finset (I k)
private abbrev Pin (k : ℕ) := I k → Option Bool
private abbrev Out (k : ℕ) := Option (Mask k)
private abbrev Hist (k n : ℕ) := Fin n → Out k

private def downset {k : ℕ} (π : Ord k) (A : Mask k) :=
  ∀ x∈A, ∀ y : I k, π y≤π x → y∈A

private def pins {k : ℕ} (u : Pin k) (A : Mask k) :=
  (∀ x, u x=some true → x∈A) ∧ (∀ x, u x=some false → x∉A)

private def good {k : ℕ} (π : Ord k) (u : Pin k) (A : Mask k) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (∀ x, u x=none ∨ u x=some (decide (x∈A))) ∧ downset π A

private theorem good_iff {k : ℕ} {π : Ord k} {u : Pin k} {A : Mask k} :
    good π u A ↔ pins u A ∧ downset π A := by
  classical
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨⟨?_,?_⟩,hp⟩
    · intro x hx
      have hh := h x
      simpa [hx,eq_comm] using hh
    · intro x hx
      have hh := h x
      simpa [hx,eq_comm] using hh
  · rintro ⟨h,hp⟩
    refine ⟨fun x => ?_,hp⟩
    cases hu : u x with
    | none => exact Or.inl rfl
    | some b =>
      cases b
      · exact Or.inr (by simp [h.2 x hu])
      · exact Or.inr (by simp [h.1 x hu])

private def gives {k : ℕ} (π : Ord k) (u : Pin k) (o : Out k) :=
  o.elim (¬∃ A, good π u A) (fun A => good π u A)

private noncomputable def cost {k : ℕ} (u : Pin k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Mask k).filter (fun x => (u x).isSome)).card

private def causal {k n : ℕ} {O : Type} (f : Fin n → (Fin n → O) → Pin k) :=
  ∀ (i : Fin n) (s t : Fin n → O), (∀ j : Fin n, j < i → s j=t j) → f i s=f i t

private def rich {k n : ℕ} (b : ℕ) :=
  ∃ (f : Fin n → Hist k n → Pin k) (g : Hist k n → Ord k),
    (∀ i t, cost (f i t)≤b) ∧ causal f ∧
    ∀ π t, (∀ i, gives π (f i t) (t i)) → g t=π

private def binary (k n : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (f : Fin n → (Fin n→Bool) → Pin k) (g : (Fin n→Bool) → Ord k),
    causal f ∧ ∀ π t, (∀ i, t i=decide (∃ A, good π (f i t) A)) → g t=π

private noncomputable def bitAnswer {k : ℕ} (π : Ord k) (u : Pin k) : Bool :=
  @decide (∃ A, good π u A) (Classical.propDecidable _)

private theorem feasible {k : ℕ} {π : Ord k} {u : Pin k} :
    (∃ A, good π u A) ↔ ∀ a b, u a=some true → u b=some false → π a<π b := by
  classical
  constructor
  · rintro ⟨A,h⟩ a b ha hb
    obtain ⟨hu,hp⟩ := good_iff.mp h
    exact lt_of_not_ge (fun h => hu.2 b hb (hp a (hu.1 a ha) b h))
  · intro h
    let A : Mask k := Finset.univ.filter (fun x => ∃ a, u a=some true ∧ π x≤π a)
    have hm {x : I k} : x∈A ↔ ∃ a, u a=some true ∧ π x≤π a := by simp [A]
    refine ⟨A,good_iff.mpr ⟨⟨?_,?_⟩,?_⟩⟩
    · exact fun a ha => hm.mpr ⟨a,ha,le_rfl⟩
    · intro b hb he
      obtain ⟨a,ha,hba⟩ := hm.mp he
      exact (h a b ha hb).not_ge hba
    · intro x hx y hy
      obtain ⟨a,ha,hxa⟩ := hm.mp hx
      exact hm.mpr ⟨a,ha,hy.trans hxa⟩

private theorem impossible {k : ℕ} {π : Ord k} {u : Pin k} :
    (¬∃ A, good π u A) ↔ ∃ a b, u a=some true ∧ u b=some false ∧ π b<π a := by
  rw [feasible]
  push_neg
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    refine ⟨a,b,ha,hb,lt_of_le_of_ne he ?_⟩
    intro hh
    have he' := congrArg u (π.injective hh)
    simp [ha,hb] at he'
  · exact fun ⟨a,b,ha,hb,h⟩ => ⟨a,b,ha,hb,h.le⟩

private def query₂ {k : ℕ} (x y : I k) (v : I k) : Option Bool :=
  if v=x then some true else if v=y then some false else none

private theorem pair_cost {k : ℕ} (x y : I k) : cost (query₂ x y)≤2 := by
  classical
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have h : (Finset.univ.filter (fun v => ((query₂ x y) v).isSome) : Mask k)⊆{x,y} := by
    intro v hv
    by_contra h
    have hx : v≠x := fun he => h (by simp [he])
    have hy : v≠y := fun he => h (by simp [he])
    have hV := (Finset.mem_filter.mp hv).2
    simp [query₂,hx,hy] at hV
  calc
    _ ≤ ({x,y} : Mask k).card := Finset.card_le_card h
    _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)

private theorem pair_true {k : ℕ} {x y v : I k} (h : query₂ x y v=some true) : v=x := by
  unfold query₂ at h
  split at h
  · assumption
  · split at h <;> contradiction

private theorem pair_false {k : ℕ} {x y v : I k} (h : query₂ x y v=some false) : v=y := by
  unfold query₂ at h
  split at h
  · contradiction
  · split at h
    · assumption
    · contradiction

private theorem pair_pins {k : ℕ} {x y : I k} (hne : x≠y) {A : Mask k} :
    pins (query₂ x y) A ↔ x∈A ∧ y∉A := by
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1 x (by simp [query₂]),h2 y (by simp [query₂,hne.symm])⟩
  · rintro ⟨hx,hy⟩
    exact ⟨fun v hv => (pair_true hv).symm ▸ hx,fun v hv => (pair_false hv).symm ▸ hy⟩

private theorem pair_feas {k : ℕ} {π : Ord k} {x y : I k} (hne : x≠y) :
    (∃ A, good π (query₂ x y) A) ↔ π x<π y := by
  rw [feasible]
  constructor
  · exact fun hh => hh x y (by simp [query₂]) (by simp [query₂,hne.symm])
  · intro h a b ha hb
    simpa only [pair_true ha,pair_false hb] using h

private theorem pair_none {k : ℕ} {π : Ord k} {x y : I k} (hne : x≠y)
    (h : gives π (query₂ x y) none) : π y<π x := by
  have hh := (pair_feas (π:=π) hne).not.mp h
  exact lt_of_le_of_ne (le_of_not_gt hh) (fun h => hne (π.injective h.symm))

private theorem pair_some {k : ℕ} {π : Ord k} {x y : I k} (hne : x≠y) {A : Mask k}
    (h : gives π (query₂ x y) (some A)) : x∈A ∧ y∉A ∧ downset π A ∧ π x < π y := by
  have hA : good π (query₂ x y) A := h
  obtain ⟨h1,h2⟩ := good_iff.mp hA
  obtain ⟨hx,hy⟩ := (pair_pins hne).mp h1
  exact ⟨hx,hy,h2,(pair_feas hne).mp ⟨A,hA⟩⟩

private theorem no_pins_left {k : ℕ} {u : Pin k} (h : ∀ x, u x≠some true) (π : Ord k) :
    gives π u (some ∅) := by
  change good π u ∅
  exact good_iff.mpr ⟨⟨fun x hx => (h x hx).elim,fun x _ => Finset.notMem_empty x⟩,
    fun x hx => (Finset.notMem_empty x hx).elim⟩

private theorem no_pins_right {k : ℕ} {u : Pin k} (h : ∀ x, u x≠some false) (π : Ord k) :
    gives π u (some Finset.univ) := by
  change good π u Finset.univ
  exact good_iff.mpr ⟨⟨fun x _ => Finset.mem_univ x,fun x hx => (h x hx).elim⟩,
    fun _ _ y _ => Finset.mem_univ y⟩

private theorem generate {k n : ℕ} {O : Type} (fallback : O) (f : Fin n → (Fin n → O) → Pin k)
    (hf : causal f) (r : Fin n→Pin k→O) :
    ∃ t, ∀ j, t j=r j (f j t) := by
  classical
  have hh (m : ℕ) (hm : m≤n) : ∃ t, ∀ j : Fin n, j.val < m → t j=r j (f j t) := by
    induction m with
    | zero => exact ⟨fun _ => fallback,fun j h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨t,ht⟩ := ih (by omega)
      let i : Fin n := ⟨m,by omega⟩
      let T := Function.update t i (r i (f i t))
      refine ⟨T,fun j hj => ?_⟩
      have hf' : f j T=f j t := by
        apply hf j T t
        intro j' hj'
        have hh : j'.val < j.val := hj'
        exact Function.update_of_ne (fun h => by
          have he : j'.val=m := congrArg Fin.val h
          omega) _ _
      rw [hf']
      by_cases hji : j=i
      · subst j
        exact Function.update_self _ _ _
      · have hne : j.val≠m := fun h => hji (Fin.ext h)
        rw [show T j=t j from Function.update_of_ne hji _ _]
        exact ht j (by omega)
  obtain ⟨t,ht⟩ := hh n le_rfl
  exact ⟨t,fun j => ht j j.isLt⟩

private noncomputable def answer {k : ℕ} (π : Ord k) (u : Pin k) : Out k := by
  classical
  exact if h : ∃ A, good π u A then some (Classical.choose h) else none

private theorem answer_gives {k : ℕ} (π : Ord k) (u : Pin k) : gives π u (answer π u) := by
  unfold answer
  split
  · rename_i h
    exact Classical.choose_spec h
  · assumption

section Lower

private def low {k : ℕ} (r : Fin (k-1)) : I k := ⟨r.val,by have := r.isLt; omega⟩
private def high {k : ℕ} (r : Fin (k-1)) : I k := ⟨r.val+1,by have := r.isLt; omega⟩
private abbrev sw {k : ℕ} (r : Fin (k-1)) := Equiv.swap (low r) (high r)
private abbrev alt {k : ℕ} (π : Ord k) (r : Fin (k-1)) := π.trans (sw r)

private theorem low_ne_high {k : ℕ} (r : Fin (k-1)) : low r≠high r := by
  intro h
  have he : r.val=r.val+1 := congrArg Fin.val h
  omega

private theorem alt_ne {k : ℕ} (π : Ord k) (r : Fin (k-1)) : alt π r≠π := by
  intro h
  have hh := congrArg (fun ρ : Ord k => ρ (π.symm (low r))) h
  change sw r (π (π.symm (low r)))=π (π.symm (low r)) at hh
  rw [Equiv.apply_symm_apply,Equiv.swap_apply_left] at hh
  exact low_ne_high r hh.symm

private theorem swap_val {k : ℕ} (r : Fin (k-1)) (a : I k) :
    (sw r a).val = if a.val=r.val then r.val+1 else if a.val=r.val+1 then r.val else a.val := by
  by_cases ha : a.val=r.val
  · have h : a=low r := Fin.ext ha
    rw [h,Equiv.swap_apply_left]
    simp [low,high]
  · by_cases hb : a.val=r.val+1
    · have h : a=high r := Fin.ext hb
      rw [h,Equiv.swap_apply_right]
      have hne : r.val+1≠r.val := by omega
      simp [low,high,hne]
    · have h1 : a≠low r := fun h => ha (congrArg Fin.val h)
      have h2 : a≠high r := fun h => hb (congrArg Fin.val h)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [ha,hb]

private theorem flip {k : ℕ} (r : Fin (k-1)) {a b : I k} (h : a < b) (hs : sw r b < sw r a) :
    a=low r ∧ b=high r := by
  have h' : a.val < b.val := h
  change (sw r b).val < (sw r a).val at hs
  rw [swap_val,swap_val] at hs
  have hh : a.val=r.val ∧ b.val=r.val+1 := by
    split at hs <;> (try split at hs) <;> (try split at hs) <;> (try split at hs) <;> omega
  exact ⟨Fin.ext hh.1,Fin.ext hh.2⟩

private theorem swap_prefix {k : ℕ} (π : Ord k) (r : Fin (k-1)) (A : Mask k) (hp : downset π A)
    (he : π.symm (low r)∈A ↔ π.symm (high r)∈A) : downset (alt π r) A := by
  let f (x : I k) := π.symm (sw r (π x))
  have hm (x : I k) : f x∈A ↔ x∈A := by
    unfold f
    by_cases h1 : π x=low r
    · have hx : x=π.symm (low r) := (π.symm_apply_apply x).symm.trans (congrArg π.symm h1)
      rw [h1,Equiv.swap_apply_left,hx]
      exact he.symm
    · by_cases h2 : π x=high r
      · have hx : x=π.symm (high r) := (π.symm_apply_apply x).symm.trans (congrArg π.symm h2)
        rw [h2,Equiv.swap_apply_right,hx]
        exact he
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,Equiv.symm_apply_apply]
  intro x hx y hy
  apply (hm y).mp
  apply hp (f x) ((hm x).mpr hx) (f y)
  simpa [f,Equiv.trans_apply] using hy

private theorem bad_cut {k : ℕ} (π : Ord k) (r : Fin (k-1)) (u : Pin k) (A : Mask k)
    (hg : good π u A) (hb : ¬good (alt π r) u A) :
    π.symm (low r)∈A ∧ π.symm (high r)∉A := by
  classical
  obtain ⟨hu,hp⟩ := good_iff.mp hg
  have hh : π.symm (high r)∈A → π.symm (low r)∈A := fun h =>
    hp _ h _ (by
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact Nat.le_add_right r.val 1)
  by_contra hn
  have h : π.symm (low r)∈A → π.symm (high r)∈A := by
    intro h₁
    by_contra h₂
    exact hn ⟨h₁,h₂⟩
  exact hb (good_iff.mpr ⟨hu,swap_prefix π r A hp ⟨h,hh⟩⟩)

private theorem cut_unique {k : ℕ} {π : Ord k} {A : Mask k} (h : downset π A)
    {r s : Fin (k-1)}
    (hr : π.symm (low r)∈A ∧ π.symm (high r)∉A)
    (hs : π.symm (low s)∈A ∧ π.symm (high s)∉A) : r=s := by
  rcases lt_trichotomy r s with he|he|he
  · exfalso
    apply hr.2 (h _ hs.1 _ ?_)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact Nat.succ_le_of_lt he
  · exact he
  · exfalso
    apply hs.2 (h _ hr.1 _ ?_)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact Nat.succ_le_of_lt he

private theorem one_bad {k : ℕ} (π : Ord k) (u : Pin k) (o : Out k) (h : gives π u o)
    {r s : Fin (k-1)}
    (hr : ¬gives (alt π r) u o) (hs : ¬gives (alt π s) u o) : r=s := by
  cases o with
  | some A =>
    exact cut_unique (good_iff.mp h).2 (bad_cut π r u A h hr) (bad_cut π s u A h hs)
  | none =>
    obtain ⟨a,b,ha,hb,hab⟩ := impossible.mp h
    have feasibleSwap (i : Fin (k-1)) (hi : ¬gives (alt π i) u none) :
        sw i (π a) < sw i (π b) :=
      feasible.mp (Classical.byContradiction hi) a b ha hb
    have e₁ := (flip r hab (feasibleSwap r hr)).1
    have e₂ := (flip s hab (feasibleSwap s hs)).1
    exact Fin.ext (congrArg (fun i : I k => i.val) (e₁.symm.trans e₂))

private theorem count_queries {k n : ℕ} {f : Fin n→Hist k n→Pin k} {g : Hist k n→Ord k}
    (hg : ∀ π t, (∀ i, gives π (f i t) (t i)) → g t=π)
    (π : Ord k) (t : Hist k n) (ht : ∀ i, gives π (f i t) (t i))
    (T : Finset (Fin n)) (htT : ∀ i, i∉T → ∀ r : Fin (k-1), gives (alt π r) (f i t) (t i)) :
    k-1≤T.card := by
  classical
  have one (r : Fin (k-1)) : ∃ i, i∈T ∧ ¬gives (alt π r) (f i t) (t i) := by
    by_contra! h
    have hor i : gives (alt π r) (f i t) (t i) := by
      by_cases hi : i∈T
      · exact h i hi
      · exact htT i hi r
    exact alt_ne π r ((hg _ t hor).symm.trans (hg π t ht))
  choose ind hm hb using one
  have hinj : Function.Injective (fun r => (⟨ind r,hm r⟩ : T)) := by
    intro r s h
    have he : ind r=ind s := congrArg Subtype.val h
    exact one_bad π _ _ (ht (ind r)) (hb r) (he.symm ▸ hb s)
  simpa using Fintype.card_le_of_injective _ hinj

private theorem first_useless {k : ℕ} (hk : 3≤k) (u : Pin k) :
    ∃ (π : Ord k) (o : Out k), gives π u o ∧ ∀ r : Fin (k-1), gives (alt π r) u o := by
  classical
  by_cases ht : ∃ a, u a=some true
  · by_cases hf : ∃ b, u b=some false
    · obtain ⟨a,ha⟩ := ht
      obtain ⟨b,hb⟩ := hf
      have hne : a≠b := by
        intro h
        simp [h,hb] at ha
      let z : I k := ⟨0,by omega⟩
      let e : I k := ⟨k-1,by omega⟩
      let H := Equiv.swap b z
      let π := H.trans (Equiv.swap (H a) e)
      have hH : H b=z := Equiv.swap_apply_left _ _
      have hHa : H a≠z := fun h => hne (H.injective (h.trans hH.symm))
      have hze : z≠e := fun h => by
        have he : (0 : ℕ)=k-1 := congrArg Fin.val h
        omega
      have hz : π b=z := by
        change Equiv.swap (H a) e (H b)=z
        rw [hH,Equiv.swap_apply_of_ne_of_ne hHa.symm hze]
      have he : π a=e := Equiv.swap_apply_left _ _
      have hl : π b < π a := by rw [hz,he]; exact (show (0 : ℕ) < k-1 by omega)
      refine ⟨π,none,impossible.mpr ⟨a,b,ha,hb,hl⟩,fun r => ?_⟩
      apply impossible.mpr
      refine ⟨a,b,ha,hb,lt_of_le_of_ne ?_ (fun h => hne ((alt π r).injective h.symm))⟩
      apply le_of_not_gt
      intro h
      obtain ⟨h1,h2⟩ := flip r hl h
      rw [hz] at h1
      rw [he] at h2
      have h0 : (0 : ℕ)=r.val := congrArg Fin.val h1
      have h3 : k-1=r.val+1 := congrArg Fin.val h2
      omega
    · have h : ∀ x, u x≠some false := fun x hx => hf ⟨x,hx⟩
      exact ⟨Equiv.refl _,_,no_pins_right h _,fun _ => no_pins_right h _⟩
  · have h : ∀ x, u x≠some true := fun x hx => ht ⟨x,hx⟩
    exact ⟨Equiv.refl _,_,no_pins_left h _,fun _ => no_pins_left h _⟩

private noncomputable def answer₁ {k : ℕ} (u : Pin k) : Out k := by
  classical
  exact if ∃ a, u a=some true then some Finset.univ else some ∅

private theorem answer₁_gives {k : ℕ} (u : Pin k) (h : cost u≤1) (π : Ord k) :
    gives π u (answer₁ u) := by
  classical
  unfold answer₁
  split
  · rename_i hh
    obtain ⟨a,ha⟩ := hh
    apply no_pins_right _ π
    intro b hb
    let S := (Finset.univ : Mask k).filter (fun x => (u x).isSome)
    have hS : S.card=cost u := by
      congr 1
      ext v
      simp [S,cost]
    have hs : S.card≤1 := hS.trans_le h
    have hSa : a∈S := by simp [S,ha]
    have hSb : b∈S := by simp [S,hb]
    have he := Finset.card_le_one_iff.mp hs hSa hSb
    simp [he,hb] at ha
  · rename_i hh
    exact no_pins_left (fun x hx => hh ⟨x,hx⟩) π

private theorem lower {k n b : ℕ} (hk : 2≤k) (h : rich (n:=n) (k:=k) b) :
    2≤b ∧ k-1≤n ∧ (3≤k → k≤n) := by
  classical
  obtain ⟨f,g,hf,hm,hg⟩ := h
  have hb : 2≤b := by
    by_contra hb
    obtain ⟨t,ht⟩ := generate none f hm (fun _ => answer₁)
    have hT (π : Ord k) (i : Fin n) : gives π (f i t) (t i) := by
      rw [ht i]
      exact answer₁_gives _ ((hf i t).trans (by omega)) π
    let π : Ord k := Equiv.refl _
    let r : Fin (k-1) := ⟨0,by omega⟩
    exact alt_ne π r ((hg (alt π r) t (hT _)).symm.trans (hg π t (hT _)))
  let π : Ord k := Equiv.refl _
  obtain ⟨t,ht⟩ := generate none f hm (fun _ => answer π)
  have hT (i : Fin n) : gives π (f i t) (t i) := by rw [ht i]; exact answer_gives _ _
  have hN : k-1≤n := by
    simpa using count_queries hg π t hT Finset.univ (fun i hi => (hi (Finset.mem_univ i)).elim)
  refine ⟨hb,hN,fun hk' => ?_⟩
  let i0 : Fin n := ⟨0,by omega⟩
  let u := f i0 (fun _ => none)
  obtain ⟨ρ,o,hρ,ho⟩ := first_useless hk' u
  let r (i : Fin n) (v : Pin k) := if i=i0 then o else answer ρ v
  obtain ⟨s,hs⟩ := generate none f hm r
  have hu : f i0 s=u := hm _ _ _ (fun j hj => (Nat.not_lt_zero _ hj).elim)
  have hi0 : s i0=o := by simpa [r] using hs i0
  have hS (i : Fin n) : gives ρ (f i s) (s i) := by
    by_cases hi : i=i0
    · subst i
      rw [hu,hi0]
      exact hρ
    · rw [hs i]
      simpa only [r,if_neg hi] using answer_gives ρ (f i s)
  have hcard := count_queries hg ρ s hS (Finset.univ.erase i0) (fun i h r => by
    have hi : i=i0 := by simpa using h
    subst i
    rw [hu,hi0]
    exact ho r)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at hcard
  omega

private theorem binary_bound {k n : ℕ} (h : binary k n) : Nat.factorial k≤2^n := by
  classical
  obtain ⟨f,g,hf,hg⟩ := h
  have gen (π : Ord k) : ∃ t : Fin n→Bool, ∀ i, t i=bitAnswer π (f i t) :=
    generate false f hf (fun _ => bitAnswer π)
  choose t ht using gen
  have hi : Function.Injective t := by
    intro π ρ he
    exact (hg π _ (ht π)).symm.trans ((congrArg g he).trans (hg ρ _ (ht ρ)))
  simpa [Fintype.card_perm,Fintype.card_fun] using Fintype.card_le_of_injective t hi

end Lower

section Upper

private abbrev Cmp (k : ℕ) := I k→I k→Bool

private inductive Tree (k : ℕ) : Type
  | leaf : Cmp k → Tree k
  | ask : Pin k → (Out k → Tree k) → Tree k

private def valid {k : ℕ} : Tree k → ℕ → Prop
  | .leaf _,_ => True
  | .ask u f,d => 0<d ∧ cost u≤2 ∧ ∀ o, valid (f o) (d-1)

private def correct {k : ℕ} (π : Ord k) (want : Cmp k→Prop) : Tree k→Prop
  | .leaf p => want p
  | .ask u f => ∀ o, gives π u o → correct π want (f o)

private def bindT {k : ℕ} (g : Cmp k→Tree k) : Tree k→Tree k
  | .leaf p => g p
  | .ask u f => .ask u (fun o => bindT g (f o))

private theorem valid_mono {k : ℕ} (T : Tree k) {d e : ℕ} (h : d≤e) (hT : valid T d) : valid T e := by
  induction T generalizing d e with
  | leaf p => trivial
  | ask u f ih =>
    obtain ⟨hd,hu,hf⟩ := hT
    exact ⟨hd.trans_le h,hu,fun o => ih o (by omega) (hf o)⟩

private theorem valid_bind {k : ℕ} {g : Cmp k→Tree k} {e : ℕ} (hg : ∀ p, valid (g p) e)
    (T : Tree k) {d : ℕ} (h : valid T d) : valid (bindT g T) (d+e) := by
  induction T generalizing d with
  | leaf p => exact valid_mono _ (by omega) (hg p)
  | ask u f ih =>
    obtain ⟨hd,hu,hf⟩ := h
    refine ⟨by omega,hu,fun o => ?_⟩
    change valid (bindT g (f o)) (d+e-1)
    rw [show d+e-1=(d-1)+e by omega]
    exact ih o (hf o)

private theorem correct_bind {k : ℕ} {π : Ord k} {P Q : Cmp k→Prop} {g : Cmp k→Tree k}
    (hg : ∀ p, P p → correct π Q (g p)) (T : Tree k) (h : correct π P T) :
    correct π Q (bindT g T) := by
  induction T with
  | leaf p => exact hg p h
  | ask u f ih =>
    exact fun o ho => ih o (h o ho)

private def ordered {k : ℕ} (π : Ord k) (S : Mask k) (p : Cmp k) : Prop :=
  ∀ a∈S, ∀ b∈S, p a b=decide (π a<π b)

private def zeroCmp {k : ℕ} : Cmp k := fun _ _ => false

private def oneCmp {k : ℕ} (x y : I k) : Cmp k :=
  fun a b => decide (a=x ∧ b=y)

private theorem one_cmp_ok {k : ℕ} {π : Ord k} {x y : I k} (h : π x<π y) :
    ordered π {x,y} (oneCmp x y) := by
  intro a ha b hb
  have he : x≠y := fun he => (lt_irrefl (π y)) (he ▸ h)
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [oneCmp,h,he,Ne.symm he,h.not_gt]

private def combine {k : ℕ} (A : Mask k) (c d : Cmp k) : Cmp k :=
  fun a b => if a∈A then if b∈A then c a b else true else if b∈A then false else d a b

private theorem combine_ok {k : ℕ} {π : Ord k} {S A : Mask k} (ha : downset π A)
    {c d : Cmp k} (hc : ordered π (S∩A) c) (hd : ordered π (S\A) d) :
    ordered π S (combine A c d) := by
  intro x hx y hy
  by_cases h1 : x∈A <;> by_cases h2 : y∈A
  · simpa only [combine,if_pos h1,if_pos h2] using hc x (Finset.mem_inter.mpr ⟨hx,h1⟩) y (Finset.mem_inter.mpr ⟨hy,h2⟩)
  · have hl : π x<π y := lt_of_not_ge (fun he => h2 (ha x h1 y he))
    simp [combine,h1,h2,hl]
  · have hl : ¬π x<π y := fun he => h1 (ha y h2 x he.le)
    simp [combine,h1,h2,hl]
  · simpa only [combine,if_neg h1,if_neg h2] using hd x (Finset.mem_sdiff.mpr ⟨hx,h1⟩) y (Finset.mem_sdiff.mpr ⟨hy,h2⟩)

private def joinT {k : ℕ} (A : Mask k) (T U : Tree k) : Tree k :=
  bindT (fun c => bindT (fun d => .leaf (combine A c d)) U) T

private theorem join_valid {k : ℕ} (A : Mask k) {T U : Tree k} {r s : ℕ}
    (hT : valid T r) (hU : valid U s) : valid (joinT A T U) (r+s) := by
  apply valid_bind _ T hT
  intro c
  have h : valid (bindT (fun d => Tree.leaf (combine A c d)) U) (s+0) :=
    valid_bind (g:=fun d => Tree.leaf (combine A c d)) (e:=0) (fun _ => trivial) U hU
  simpa only [Nat.add_zero] using h

private theorem join_correct {k : ℕ} (A : Mask k) {S : Mask k} {π : Ord k} (hA : downset π A)
    {T U : Tree k} (hT : correct π (ordered π (S∩A)) T)
    (hU : correct π (ordered π (S\A)) U) : correct π (ordered π S) (joinT A T U) := by
  unfold joinT
  refine correct_bind (P:=ordered π (S∩A)) (Q:=ordered π S) ?_ T hT
  intro c hc
  exact correct_bind (P:=ordered π (S\A)) (Q:=ordered π S)
    (g:=fun d => .leaf (combine A c d)) (fun d hd => combine_ok hA hc hd) U hU

private def budget (d : ℕ) : ℕ := 2*d-3

private theorem split_budget (r s m : ℕ) (hr : 0 < r) (hs : 0 < s) (hm : 3 ≤ m) (h : r+s=m) :
    budget r+budget s ≤ budget m-2 := by
  unfold budget
  omega

private theorem make_tree {k : ℕ} (S : Mask k) :
    ∃ T : Tree k, valid T (budget S.card) ∧ ∀ π, correct π (ordered π S) T := by
  classical
  have gen (m : ℕ) : ∀ S : Mask k, S.card=m →
      ∃ T : Tree k, valid T (budget m) ∧ ∀ π, correct π (ordered π S) T := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hm
      by_cases hS : m≤1
      · refine ⟨.leaf zeroCmp,trivial,fun π => ?_⟩
        intro x hx y hy
        have he := Finset.card_le_one_iff.mp (hm ▸ hS : S.card≤1) hx hy
        simp [zeroCmp,he]
      · obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        by_cases ht : m=2
        · have hsub : ({x,y} : Mask k)⊆S := by
            intro a ha
            simp only [Finset.mem_insert,Finset.mem_singleton] at ha
            rcases ha with rfl|rfl <;> assumption
          have hcard : S.card≤({x,y} : Mask k).card := by simp [hm,ht,hxy]
          have he : ({x,y} : Mask k)=S := Finset.eq_of_subset_of_card_le hsub hcard
          let T : Tree k := .ask (query₂ x y) (fun o => o.elim (.leaf (oneCmp y x)) (fun _ => .leaf (oneCmp x y)))
          refine ⟨T,⟨by simp [budget,ht],pair_cost x y,?_⟩,fun π => ?_⟩
          · intro o
            cases o <;> trivial
          · intro o ho
            cases o with
            | none =>
              have hc := one_cmp_ok (pair_none hxy ho)
              change ordered π S (oneCmp y x)
              rw [←he,Finset.pair_comm]
              exact hc
            | some A =>
              have hc := one_cmp_ok (pair_some hxy ho).2.2.2
              change ordered π S (oneCmp x y)
              exact he ▸ hc
        · have hM : 3 ≤ m := by omega
          have build (A : Mask k) : ∃ T : Tree k, valid T (budget m-2) ∧
              ((S∩A).Nonempty → (S\A).Nonempty → ∀ π, downset π A → correct π (ordered π S) T) := by
            by_cases h : (S∩A).Nonempty ∧ (S\A).Nonempty
            · have hr := Finset.card_pos.mpr h.1
              have hs := Finset.card_pos.mpr h.2
              have he : (S∩A).card+(S\A).card=m := (Finset.card_inter_add_card_sdiff _ _).trans hm
              obtain ⟨T,hT,hTc⟩ := ih (S∩A).card (by omega) (S∩A) rfl
              obtain ⟨U,hU,hUc⟩ := ih (S\A).card (by omega) (S\A) rfl
              exact ⟨joinT A T U,valid_mono _ (split_budget _ _ _ hr hs hM he) (join_valid _ hT hU),
                fun _ _ π hA => join_correct A hA (hTc π) (hUc π)⟩
            · exact ⟨.leaf zeroCmp,trivial,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
          choose T hT hTc using build
          let R : Tree k := .ask (query₂ y x) (fun o => o.elim (.leaf zeroCmp) T)
          let Q : Tree k := .ask (query₂ x y) (fun o => o.elim R T)
          have hB : 2 ≤ budget m := by unfold budget; omega
          have hR : valid R (budget m-1) := by
            refine ⟨by omega,pair_cost y x,?_⟩
            intro o
            cases o with
            | none => trivial
            | some A =>
              change valid (T A) (budget m-1-1)
              rw [show budget m-1-1=budget m-2 by omega]
              exact hT A
          have hQ : valid Q (budget m) := by
            refine ⟨by omega,pair_cost x y,?_⟩
            intro o
            cases o with
            | none => exact hR
            | some A => exact valid_mono _ (by omega) (hT A)
          refine ⟨Q,hQ,fun π => ?_⟩
          intro o ho
          cases o with
          | some A =>
            obtain ⟨h1,h2,h3,h4⟩ := pair_some hxy ho
            exact hTc A ⟨x,Finset.mem_inter.mpr ⟨hx,h1⟩⟩ ⟨y,Finset.mem_sdiff.mpr ⟨hy,h2⟩⟩ π h3
          | none =>
            have hrev := pair_none hxy ho
            intro o' ho'
            cases o' with
            | none => exact False.elim (hrev.not_gt (pair_none hxy.symm ho'))
            | some A =>
              obtain ⟨h1,h2,h3,h4⟩ := pair_some hxy.symm ho'
              exact hTc A ⟨y,Finset.mem_inter.mpr ⟨hy,h1⟩⟩ ⟨x,Finset.mem_sdiff.mpr ⟨hx,h2⟩⟩ π h3
  exact gen S.card S rfl

private def askQ {k : ℕ} : Tree k→Pin k
  | .leaf _ => fun _ => none
  | .ask u _ => u

private def advance {k : ℕ} : Tree k→Out k→Tree k
  | .leaf p,_ => .leaf p
  | .ask _ f,o => f o

private def result {k : ℕ} : Tree k→Cmp k
  | .leaf p => p
  | .ask _ _ => zeroCmp

private theorem advance_val {k d : ℕ} {T : Tree k} (h : valid T d) (o : Out k) : valid (advance T o) (d-1) := by
  cases T with
  | leaf _ => trivial
  | ask _ f => exact h.2.2 o

private theorem advance_correct {k : ℕ} {π : Ord k} {want : Cmp k→Prop} {T : Tree k}
    (h : correct π want T) {o : Out k} (ho : gives π (askQ T) o) : correct π want (advance T o) := by
  cases T with
  | leaf _ => exact h
  | ask _ _ => exact h o ho

private theorem final_result {k : ℕ} {π : Ord k} {want : Cmp k→Prop} {T : Tree k}
    (h : valid T 0) (h' : correct π want T) : want (result T) := by
  cases T with
  | leaf _ => exact h'
  | ask _ _ => exact (Nat.not_lt_zero 0 h.1).elim

private theorem ask_cost {k d : ℕ} {T : Tree k} (h : valid T d) : cost (askQ T)≤2 := by
  cases T with
  | leaf _ => simp [askQ,cost]
  | ask _ _ => exact h.2.1

private def extend {k n : ℕ} (t : Hist k n) (i : ℕ) : Out k := if h : i<n then t ⟨i,h⟩ else none

private theorem extend_in {k n : ℕ} (t : Hist k n) (i : Fin n) : extend t i.val=t i := by
  unfold extend
  rw [dite_eq_left i.isLt]

private def walk {k : ℕ} (T : Tree k) (t : ℕ→Out k) : ℕ→Tree k
  | 0 => T
  | d+1 => advance (walk T t d) (t d)

private theorem walk_eq {k : ℕ} (T : Tree k) {s t : ℕ→Out k} {d : ℕ}
    (h : ∀ i < d,s i=t i) : walk T s d=walk T t d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [walk,ih (fun i hi => h i (by omega)),h d (by omega)]

private theorem walk_val {k n : ℕ} {T : Tree k} (h : valid T n) (t : ℕ→Out k) (d : ℕ) :
    valid (walk T t d) (n-d) := by
  induction d with
  | zero => simpa only [walk,Nat.sub_zero] using h
  | succ d ih =>
    have hh := advance_val ih (t d)
    simpa only [walk,Nat.sub_sub,Nat.add_assoc] using hh

private theorem walk_correct {k n : ℕ} {T : Tree k} {π : Ord k} {want : Cmp k→Prop} (h : correct π want T)
    (t : Hist k n) (ht : ∀ i : Fin n, gives π (askQ (walk T (extend t) i.val)) (t i))
    (d : ℕ) (hd : d≤n) : correct π want (walk T (extend t) d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    let i : Fin n := ⟨d,by omega⟩
    have h₁ : gives π (askQ (walk T (extend t) d)) (extend t d) := by
      have h₂ : extend t d=t i := extend_in t i
      rw [h₂]
      exact ht i
    exact advance_correct (ih (by omega)) h₁

private noncomputable def pred {k : ℕ} (π : Ord k) (x : I k) :=
  (Finset.univ : Mask k).filter (fun a => π a<π x)

private theorem pred_card {k : ℕ} (π : Ord k) (x : I k) : (pred π x).card=(π x).val := by
  classical
  have hI : (pred π x).image π=Finset.Iio (π x) := by
    ext a
    simp only [pred,Finset.mem_Iio,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨b,h,rfl⟩
      exact h
    · intro h
      exact ⟨π.symm a,by simpa only [Equiv.apply_symm_apply] using h,π.apply_symm_apply _⟩
  rw [←Finset.card_image_of_injective _ π.injective,hI,Fin.card_Iio]

private theorem unique_order {k : ℕ} {π ρ : Ord k} {p : Cmp k}
    (hπ : ordered π Finset.univ p) (hρ : ordered ρ Finset.univ p) : π=ρ := by
  classical
  apply Equiv.ext
  intro x
  have he : pred π x=pred ρ x := by
    ext a
    have hh := (hπ a (Finset.mem_univ a) x (Finset.mem_univ x)).symm.trans
      (hρ a (Finset.mem_univ a) x (Finset.mem_univ x))
    have hi := Iff.of_eq (congrArg (fun b : Bool => b=true) hh)
    simpa [pred] using hi
  apply Fin.ext
  rw [←pred_card,←pred_card,he]

private noncomputable def readOrder {k : ℕ} (c : Cmp k) : Ord k := by
  classical
  exact if h : ∃ π, ordered π Finset.univ c then Classical.choose h else Equiv.refl _

private theorem readOrder_eq {k : ℕ} {c : Cmp k} {π : Ord k} (h : ordered π Finset.univ c) :
    readOrder c=π := by
  unfold readOrder
  have he : ∃ π, ordered π Finset.univ c := ⟨π,h⟩
  rw [dite_eq_left he]
  exact unique_order (p:=c) (Classical.choose_spec he) h

private theorem upper {k n : ℕ} (hn : 2*k-3≤n) : rich (k:=k) (n:=n) 2 := by
  classical
  obtain ⟨T,hT,hTc⟩ := make_tree (Finset.univ : Mask k)
  have hN : valid T n := valid_mono _ (by simpa [budget] using hn) hT
  let f (i : Fin n) (t : Hist k n) := askQ (walk T (extend t) i.val)
  let g (t : Hist k n) := readOrder (result (walk T (extend t) n))
  refine ⟨f,g,fun i t => ask_cost (walk_val hN (extend t) i.val),?_,?_⟩
  · intro i s t h
    apply congrArg askQ
    apply walk_eq
    intro j hj
    let a : Fin n := ⟨j,hj.trans i.isLt⟩
    have hs : extend s j=s a := extend_in _ a
    have ht : extend t j=t a := extend_in _ a
    rw [hs,ht]
    exact h a hj
  · intro π t ht
    have hb := walk_val hN (extend t) n
    rw [Nat.sub_self] at hb
    exact readOrder_eq (final_result hb (walk_correct (hTc π) t ht n le_rfl))

end Upper

end PEqualNP.Outside.L_lib_1988_aux

theorem PEqualNP.Outside.L_lib_1988 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k n : Nat, 2 ≤ k →
let I := Fin k
  let Order := Equiv.Perm I
  let Mask := Finset I
  let Pin := I → Option Bool
  let Out := Option Mask
  let good := fun (π : Order) (u : Pin) (A : Mask) =>
  (∀ x, u x = none ∨ u x = some (decide (x ∈ A))) ∧
  ∀ x ∈ A, ∀ y : I, π y ≤ π x → y ∈ A
  let gives := fun (π : Order) (u : Pin) (o : Out) =>
  o.elim (¬ ∃ A, good π u A) (fun A => good π u A)
  let cost := fun u : Pin => ((Finset.univ : Finset I).filter (fun x => (u x).isSome)).card
  let Hist := Fin n → Out
  let rich := fun b : Nat => ∃ (f : Fin n → Hist → Pin) (g : Hist → Order),
  (∀ i t, cost (f i t) ≤ b) ∧
  (∀ (i : Fin n) (s t : Hist), (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) ∧
  ∀ π t, (∀ i, gives π (f i t) (t i)) → g t = π
  let Bits := Fin n → Bool
  let binary := ∃ (f : Fin n → Bits → Pin) (g : Bits → Order),
  (∀ (i : Fin n) (s t : Bits), (∀ j : Fin n, j < i → s j = t j) → f i s = f i t) ∧
  ∀ π t, (∀ i, t i = decide (∃ A, good π (f i t) A)) → g t = π
  (2*k-3 ≤ n → rich 2) ∧
(∀ b, rich b → 2 ≤ b ∧ k-1 ≤ n ∧ (3 ≤ k → k ≤ n)) ∧
(binary → Nat.factorial k ≤ 2^n) := by
  dsimp only
  intro k n hk
  exact ⟨L_lib_1988_aux.upper (k:=k) (n:=n),fun b => L_lib_1988_aux.lower (b:=b) (n:=n) hk,
    L_lib_1988_aux.binary_bound (k:=k) (n:=n)⟩
