import PEqualNP.Defs
import Mathlib.GroupTheory.Perm.Fin

namespace PEqualNP.Outside.L_lib_1983

open Classical
variable {k : Nat}
abbrev Ord (n : Nat) := Equiv.Perm (Fin n)
abbrev Pin (n : Nat) := Fin n → Option Bool

def Good (π : Ord k) (u : Pin k) (A : Finset (Fin k)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (∀ x, u x = none ∨ u x = some (decide (x ∈ A))) ∧
  ∀ x ∈ A, ∀ y, π y ≤ π x → y ∈ A

def Sep (π : Ord k) (u : Pin k) :=
  ∀ x y, u x = some true → u y = some false → π x < π y

def Edge (π : Ord k) (u : Pin k) (x y : Fin k) :=
  u x = some true ∧ u y = some false ∧
  (∀ z, u z = some true → π z ≤ π x) ∧
  (∀ z, u z = some false → π y ≤ π z)

def Hit (π : Ord k) (u : Pin k) :=
  ∃ x y, Edge π u x y ∧ (π x).val + 1 = (π y).val

def SwapAt (π τ : Ord k) (x y : Fin k) :=
  (π x).val + 1 = (π y).val ∧ τ x = π y ∧ τ y = π x ∧
    ∀ z, z ≠ x → z ≠ y → τ z = π z

def Clash (π τ : Ord k) (u : Pin k) :=
  ¬ ∃ o : Option (Finset (Fin k)),
    o.elim (¬ ∃ A, Good π u A) (Good π u) ∧
    o.elim (¬ ∃ A, Good τ u A) (Good τ u)

lemma pin_mem {π : Ord k} {u : Pin k} {A} (h : Good π u A) (x) :
    (u x = some true → x ∈ A) ∧ (u x = some false → x ∉ A) := by
  have := h.1 x
  by_cases hx : x ∈ A <;> simp_all <;> grind

lemma common {π τ : Ord k} {u : Pin k}
    (h : ∀ x y, u x = some true → u y = some false →
      ∀ z, (π z ≤ π x ∨ τ z ≤ τ x) → π z < π y ∧ τ z < τ y)
    (hd : ∀ x z w, (π z ≤ π x ∨ τ z ≤ τ x) → (π w ≤ π z ∨ τ w ≤ τ z) →
      π w ≤ π x ∨ τ w ≤ τ x) :
    ∃ A, Good π u A ∧ Good τ u A := by
  classical
  let A := Finset.univ.filter fun z => ∃ x, u x = some true ∧ (π z ≤ π x ∨ τ z ≤ τ x)
  have hm z : z ∈ A ↔ ∃ x, u x = some true ∧ (π z ≤ π x ∨ τ z ≤ τ x) := by simp [A]
  have hp z : u z = none ∨ u z = some (@decide (z ∈ A) (Classical.propDecidable _)) := by
    cases e : u z with
    | none => simp
    | some b =>
      right
      cases b
      · have hn : z ∉ A := fun hz => by
          obtain ⟨x,hx,hz⟩ := (hm z).1 hz
          exact (lt_irrefl _) (h x z hx e z hz).1
        simp [hn]
      · have hz := (hm z).2 ⟨z,e,Or.inl le_rfl⟩
        simp [hz]
  refine ⟨A, ⟨hp, ?_⟩, ⟨hp, ?_⟩⟩ <;> intro z hz w hw <;>
    obtain ⟨x,hx,hz⟩ := (hm z).1 hz <;> apply (hm w).2 <;>
    exact ⟨x,hx,hd _ _ _ hz (by first | exact Or.inl hw | exact Or.inr hw)⟩

lemma feasible (π : Ord k) (u : Pin k) : (∃ A, Good π u A) ↔ Sep π u := by
  constructor
  · rintro ⟨A,h⟩ x y hx hy
    exact lt_of_not_ge fun hl => (pin_mem h y).2 hy (h.2 x ((pin_mem h x).1 hx) y hl)
  · intro hs
    obtain ⟨A,h,_⟩ := common (π := π) (τ := π) (u := u)
      (fun x y hx hy z h => by simpa using lt_of_le_of_lt (h.elim id id) (hs x y hx hy))
      (fun _ _ _ h g => Or.inl (le_trans (g.elim id id) (h.elim id id)))
    exact ⟨A,h⟩

lemma swap_rel {π τ : Ord k} {a b} (s : SwapAt π τ a b) (z w) :
    π z ≤ π w ∨ τ z ≤ τ w ↔ π z ≤ π w ∨ z = b ∧ w = a := by
  obtain ⟨hs,ha,hb,ho⟩ := s
  have hi x y (h : x ≠ y) : (π x).val ≠ (π y).val :=
    fun e => h (π.injective (Fin.ext e))
  by_cases hza : z = a <;> by_cases hzb : z = b <;>
    by_cases hwa : w = a <;> by_cases hwb : w = b <;>
    simp_all <;> simp only [Fin.le_def] at * <;> grind

lemma together {π τ : Ord k} {u} {a b} (s : SwapAt π τ a b)
    (hp : Sep π u) (ht : Sep τ u) : ∃ A, Good π u A ∧ Good τ u A := by
  have rel := swap_rel s
  have hi x y (h : (π x).val = (π y).val) : x = y := π.injective (Fin.ext h)
  obtain ⟨hs,ha,hb,ho⟩ := s
  have transi x z w (hz : π z ≤ π x ∨ τ z ≤ τ x) (hw : π w ≤ π z ∨ τ w ≤ τ z) :
      π w ≤ π x ∨ τ w ≤ τ x := by
    rw [rel] at hz hw ⊢
    rcases hz with hz | ⟨rfl,rfl⟩ <;> rcases hw with hw | ⟨rfl,rfl⟩ <;>
      simp_all <;> simp only [Fin.le_def] at * <;> grind
  apply common _ transi
  intro x y hx hy z hz
  have p := hp x y hx hy
  have t := ht x y hx hy
  by_contra! bad
  have back : π y ≤ π z ∨ τ y ≤ τ z := by
    by_cases h : π z < π y
    · exact Or.inr (bad h)
    · exact Or.inl (le_of_not_gt h)
  exact (transi x z y hz back).elim (not_le_of_gt p) (not_le_of_gt t)

lemma clash_iff {π τ : Ord k} {u} {a b} (s : SwapAt π τ a b) :
    Clash π τ u ↔ ((∃ A, Good π u A) ↔ ¬ ∃ A, Good τ u A) := by
  classical
  constructor
  · intro hc
    constructor
    · intro hp ht
      obtain ⟨A,p,t⟩ := together s ((feasible ..).1 hp) ((feasible ..).1 ht)
      exact hc ⟨some A,p,t⟩
    · intro ht
      by_contra hp
      exact hc ⟨none,hp,ht⟩
  · rintro h ⟨_|A,p,t⟩
    · exact p (h.mpr t)
    · exact h.mp ⟨A,p⟩ ⟨A,t⟩

lemma bad_iff {π τ : Ord k} {u} {a b} (s : SwapAt π τ a b) :
    ((∃ A, Good π u A) ∧ Clash π τ u) ↔ Edge π u a b := by
  rw [clash_iff s, feasible, feasible]
  have eqv x y (e : (π x).val = (π y).val) := π.injective (Fin.ext e)
  obtain ⟨hs,ha,hb,ho⟩ := s
  constructor
  · rintro ⟨p,h⟩
    have hn := h.mp p
    unfold Sep at hn
    push Not at hn
    obtain ⟨x,y,hx,hy,ht⟩ := hn
    have hxy := (swap_rel (π := π) (τ := τ) ⟨hs,ha,hb,ho⟩ y x).1 (Or.inr ht)
    obtain hbad | ⟨rfl,rfl⟩ := hxy
    · exact False.elim ((not_le_of_gt (p x y hx hy)) hbad)
    · refine ⟨hx,hy,fun z hz => ?_,fun z hz => ?_⟩
      · have := p z y hz hy
        exact show (π z).val ≤ _ by change (π z).val < _ at this; omega
      · have := p x z hx hz
        exact show _ ≤ (π z).val by change (π x).val < _ at this; omega
  · rintro ⟨hx,hy,hl,hr⟩
    have hab : π a < π b := show (π a).val < _ by omega
    have hp : Sep π u := fun x y h g => lt_of_le_of_lt (hl x h) (lt_of_lt_of_le hab (hr y g))
    refine ⟨hp, fun _ ht => ?_, fun _ => hp⟩
    have := ht a b hx hy
    rw [ha,hb] at this
    exact (lt_asymm hab this)

lemma edge_unique {π : Ord k} {u : Pin k} {a b x y} (h : Edge π u a b) (g : Edge π u x y) :
    a = x ∧ b = y :=
  ⟨π.injective (le_antisymm (g.2.2.1 _ h.1) (h.2.2.1 _ g.1)),
   π.injective (le_antisymm (h.2.2.2 _ g.2.1) (g.2.2.2 _ h.2.1))⟩

lemma count_hit (u : Pin k) :
    (Finset.univ.filter fun v : Ord k × Ord k =>
      (∃ x y, SwapAt v.1 v.2 x y) ∧ (∃ A, Good v.1 u A) ∧ Clash v.1 v.2 u).card =
    (Finset.univ.filter fun π => Hit π u).card := by
  classical
  refine Finset.card_bij' (fun v _ => v.1) (fun π h => by
    let hh := (Finset.mem_filter.mp h).2
    exact (π, (Equiv.swap hh.choose hh.choose_spec.choose).trans π)) ?_ ?_ ?_ ?_
  · intro ⟨π,τ⟩ hv
    obtain ⟨⟨x,y,s⟩,h⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,y,(bad_iff s).1 h,s.1⟩
  · intro π hv
    let h : Hit π u := (Finset.mem_filter.mp hv).2
    let x := h.choose
    let y := h.choose_spec.choose
    have g : Edge π u x y ∧ _ := h.choose_spec.choose_spec
    have s : SwapAt π ((Equiv.swap x y).trans π) x y :=
      ⟨g.2,by simp,by simp,fun z h₁ h₂ => by simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,y,s⟩,(bad_iff s).2 g.1⟩
  · intro ⟨π,τ⟩ hv
    obtain ⟨⟨x,y,s⟩,good⟩ := (Finset.mem_filter.mp hv).2
    have e := (bad_iff s).1 good
    have h : Hit π u := ⟨x,y,e,s.1⟩
    obtain ⟨ex,ey⟩ := edge_unique h.choose_spec.choose_spec.1 e
    refine Prod.ext ?_ ?_
    · rfl
    change (Equiv.swap h.choose h.choose_spec.choose).trans π = τ
    rw [ey,ex]
    ext z
    by_cases h₁ : z = x <;> by_cases h₂ : z = y <;>
      simp_all [Equiv.swap_apply_def, SwapAt]
  · intros; rfl

noncomputable def pins (u : Pin k) (b : Bool) := Finset.univ.filter fun x => u x = some b
noncomputable def hits (u : Pin k) := (Finset.univ.filter fun π => Hit π u).card

lemma fiber_count (s t : Finset (Fin k)) (h : t.card = s.card) :
    k.choose s.card * (Finset.univ.filter fun π : Ord k => s.map π.toEmbedding = t).card =
      k.factorial := by
  classical
  let f := fun π : Ord k => s.map π.toEmbedding
  let U := (Finset.univ : Finset (Fin k)).powersetCard s.card
  have hm (π : Ord k) (_ : π ∈ Finset.univ) : f π ∈ U := by simp [U,f]
  have hc (v) (hv : v ∈ U) :
      (Finset.univ.filter fun π => f π = v).card =
        (Finset.univ.filter fun π => f π = t).card := by
    obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq v t ((Finset.mem_powersetCard.mp hv).2.trans h.symm)
    apply Finset.card_equiv (Equiv.equivCongr (Equiv.refl _) e)
    intro π
    simp only [Finset.mem_filter, Finset.mem_univ,true_and]
    rw [← he]
    change f π = v ↔ s.map (π.trans e).toEmbedding = v.map e.toEmbedding
    change f π = v ↔ s.map (π.toEmbedding.trans e.toEmbedding) = v.map e.toEmbedding
    rw [← Finset.map_map,Finset.map_inj]
  have H := Finset.card_eq_sum_card_fiberwise hm
  rw [Finset.sum_congr rfl hc] at H
  simpa [U,f,Fintype.card_perm] using H.symm

lemma full_count (u : Pin k) (full : ∀ x, u x ≠ none)
    (ha : 0 < (pins u true).card) (hb : 0 < (pins u false).card) :
    k * ((pins u true).card + (pins u false).card).choose (pins u true).card * hits u =
      k.factorial * ((pins u true).card + (pins u false).card) := by
  classical
  let S := pins u true
  let T := pins u false
  have hs x : x ∈ S ↔ u x = some true := by simp [S,pins]
  have ht x : x ∈ T ↔ u x = some false := by simp [T,pins]
  have neg x : x ∉ S ↔ u x = some false := by
    rw [hs]; cases e : u x with
    | none => exact False.elim (full x e)
    | some b => cases b <;> simp
  have hT : T = Sᶜ := by ext x; simp [ht,neg]
  have sk : S.card ≤ k := by simpa using S.card_le_univ
  have hk : S.card + T.card = k := by rw [hT,Finset.card_compl]; simp; omega
  change 0 < S.card at ha
  change 0 < T.card at hb
  let r : Fin k := ⟨S.card,by omega⟩
  let l : Fin k := ⟨S.card-1,by omega⟩
  have hr : (Finset.Iio r).card = S.card := Fin.card_Iio _
  have mem (π : Ord k) (x) : π x ∈ S.map π.toEmbedding ↔ x ∈ S := by simp
  have iff_hit (π : Ord k) : Hit π u ↔ S.map π.toEmbedding = Finset.Iio r := by
    constructor
    · rintro ⟨x,y,e,hxy⟩
      have he : S.map π.toEmbedding = Finset.Iio (π y) := by
        ext z
        obtain ⟨z,rfl⟩ := π.surjective z
        rw [mem,Finset.mem_Iio]
        constructor
        · intro hz
          exact lt_of_le_of_lt (e.2.2.1 z ((hs z).1 hz)) (show (π x).val < _ by omega)
        · intro hz
          by_contra hn
          exact hz.not_ge (e.2.2.2 z ((neg z).1 hn))
      have hy := congrArg Finset.card he
      rw [Finset.card_map,Fin.card_Iio] at hy
      rw [he,show π y = r from Fin.ext hy.symm]
    · intro he
      have rel z : u z = some true ↔ (π z).val < S.card := by
        rw [← hs,← mem,he,Finset.mem_Iio]; rfl
      have rel' z : u z = some false ↔ S.card ≤ (π z).val := by
        rw [← neg,hs,rel,not_lt]
      refine ⟨π.symm l,π.symm r,⟨(rel _).2 ?_,(rel' _).2 ?_,?_,?_⟩,?_⟩
      · rw [Equiv.apply_symm_apply]; change S.card-1 < S.card; omega
      · simp [r]
      · intro z hz; have := (rel z).1 hz
        simp only [Equiv.apply_symm_apply,Fin.le_def]; dsimp [l]; omega
      · intro z hz; simpa [r,Fin.le_def] using (rel' z).1 hz
      · simp [l,r]; omega
  have he : hits u = (Finset.univ.filter fun π : Ord k => S.map π.toEmbedding = Finset.Iio r).card :=
    congrArg Finset.card (Finset.filter_congr fun π _ => iff_hit π)
  change k * (S.card + T.card).choose S.card * hits u = k.factorial * (S.card + T.card)
  rw [hk,Nat.mul_assoc,he,fiber_count _ _ hr,Nat.mul_comm]

lemma relabel (u : Pin k) (e : Ord k) :
    hits (u ∘ e) = hits u ∧ ∀ b, (pins (u ∘ e) b).card = (pins u b).card := by
  classical
  constructor
  · unfold hits
    apply Finset.card_equiv (Equiv.equivCongr e (Equiv.refl _))
    intro π
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change Hit π (u ∘ e) ↔ Hit (e.symm.trans π) u
    unfold Hit Edge
    constructor
    · rintro ⟨x,y,⟨hx,hy,hl,hr⟩,adj⟩
      refine ⟨e x,e y,⟨hx,hy,?_,?_⟩,by simpa using adj⟩
      · intro z hz; simpa using hl (e.symm z) (by simpa using hz)
      · intro z hz; simpa using hr (e.symm z) (by simpa using hz)
    · rintro ⟨x,y,⟨hx,hy,hl,hr⟩,adj⟩
      refine ⟨e.symm x,e.symm y,⟨by simpa using hx,by simpa using hy,?_,?_⟩,adj⟩
      · intro z hz; simpa using hl (e z) hz
      · intro z hz; simpa using hr (e z) hz
  · intro b
    apply Finset.card_equiv e
    simp [pins]

lemma hole {n : Nat} (i : Fin (n+1)) (x y : Fin n) :
    (i.succAbove x).val + 1 = (i.succAbove y).val ↔
      x.val + 1 = y.val ∧ i ≠ y.castSucc := by
  rw [ne_eq,Fin.ext_iff]
  simp only [Fin.succAbove]
  split <;> split <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega

lemma insertion {n : Nat} (u : Pin (n+2)) (hu : u 0 = none)
    (π : Ord (n+1)) (i : Fin (n+2)) :
    Hit (Equiv.Perm.decomposeFin'Symm i π) u ↔
      ∃ x y, Edge π (fun j => u j.succ) x y ∧
        (π x).val + 1 = (π y).val ∧ i ≠ (π y).castSucc := by
  let σ := Equiv.Perm.decomposeFin'Symm i π
  have edge x y : Edge σ u x.succ y.succ ↔ Edge π (fun j => u j.succ) x y := by
    simp [Edge,Fin.forall_fin_succ,hu,
      σ,Equiv.Perm.decomposeFin'Symm_succ,(Fin.strictMono_succAbove i).le_iff_le]
  change (∃ x y, Edge σ u x y ∧ _) ↔ _
  constructor
  · rintro ⟨x,y,e,h⟩
    obtain ⟨x,rfl⟩ := Fin.exists_succ_eq.mpr (show x ≠ 0 by intro he; simpa [he,hu] using e.1)
    obtain ⟨y,rfl⟩ := Fin.exists_succ_eq.mpr (show y ≠ 0 by intro he; simpa [he,hu] using e.2.1)
    exact ⟨x,y,(edge x y).1 e,(hole ..).1 h⟩
  · rintro ⟨x,y,e,h⟩
    exact ⟨x.succ,y.succ,(edge x y).2 e,(hole ..).2 h⟩

lemma delete_free {n : Nat} (u : Pin (n+2)) (hu : u 0 = none) :
    hits u = (n+1) * hits (fun j : Fin (n+1) => u j.succ) ∧
      ∀ b, (pins u b).card = (pins (fun j : Fin (n+1) => u j.succ) b).card := by
  classical
  let v : Pin (n+1) := fun j => u j.succ
  let f := fun p : Ord (n+1) × Fin (n+2) => Hit (Equiv.Perm.decomposeFin'Symm p.2 p.1) u
  have cnt (π : Ord (n+1)) :
      (Finset.univ.filter fun i => f (π,i)).card = if Hit π v then n+1 else 0 := by
    by_cases h : Hit π v
    · rw [ite_eq_left h]
      obtain ⟨x,y,e,adj⟩ := h
      have hf (i : Fin (n+2)) : f (π,i) ↔ i ≠ (π y).castSucc := by
        rw [show f (π,i) ↔ _ from insertion u hu π i]
        constructor
        · rintro ⟨w,z,g,_,hh⟩
          rwa [(edge_unique g e).2] at hh
        · exact fun h => ⟨x,y,e,adj,h⟩
      rw [Finset.filter_congr (fun i _ => hf i),Finset.filter_ne']
      simp
    · rw [ite_eq_right h,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
      intro i _ hf
      obtain ⟨x,y,e,adj,_⟩ := (insertion u hu π i).1 hf
      exact h ⟨x,y,e,adj⟩
  constructor
  · have eqn : hits u = (Finset.univ.filter f).card := by
      unfold hits
      apply Finset.card_equiv (Equiv.Perm.decomposeFin'.trans (Equiv.prodComm ..))
      intro π
      obtain ⟨⟨i,σ⟩,rfl⟩ := Equiv.Perm.decomposeFin'.symm.surjective π
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.trans_apply,
        Equiv.apply_symm_apply,Equiv.prodComm_apply,f]
      rfl
    rw [eqn,Finset.card_filter,Fintype.sum_prod_type]
    change _ = (n+1) * hits v
    have per (π : Ord (n+1)) : (∑ i, if f (π,i) then 1 else 0) =
        if Hit π v then n+1 else 0 := (Finset.card_filter _ _).symm.trans (cnt π)
    rw [Finset.sum_congr rfl (fun π _ => per π)]
    rw [hits,Finset.card_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    split <;> simp
  · intro b
    unfold pins
    rw [Finset.card_filter,Finset.card_filter,Fin.sum_univ_succ]
    simp [hu]

lemma count_all (k : Nat) (u : Pin k)
    (ha : 0 < (pins u true).card) (hb : 0 < (pins u false).card) :
    k * ((pins u true).card + (pins u false).card).choose (pins u true).card * hits u =
      k.factorial * ((pins u true).card + (pins u false).card) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases full : ∀ x, u x ≠ none
    · exact full_count u full ha hb
    push Not at full
    obtain ⟨x,hx⟩ := full
    obtain ⟨z,hz⟩ := Finset.card_pos.mp ha
    have hz' : u z = some true := (Finset.mem_filter.mp hz).2
    have ne : x ≠ z := by grind
    have hk : 2 ≤ k := by
      have : x.val ≠ z.val := fun h => ne (Fin.ext h)
      omega
    obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
    let e := Equiv.swap (0 : Fin (n+2)) x
    let w := u ∘ e
    let v : Pin (n+1) := fun j => w j.succ
    have hw : w 0 = none := by simp [w,e,hx]
    obtain ⟨r,pr⟩ := relabel u e
    obtain ⟨d,pd⟩ := delete_free w hw
    have p b : (pins u b).card = (pins v b).card := (pr b).symm.trans (pd b)
    rw [p] at ha hb
    have H := ih (n+1) (by omega) v ha hb
    rw [p,p,← r,d,Nat.factorial_succ]
    change (n+2) * _ * ((n+1)*hits v) = (n+2) * (n+1).factorial * _
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      congrArg (fun t => (n+2)*t) H

end PEqualNP.Outside.L_lib_1983

open PEqualNP.Outside.L_lib_1983

theorem PEqualNP.Outside.L_lib_1983 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat, 2 ≤ k →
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
let near := fun (π τ : Order) => ∃ a b : I,
  (π a).val + 1 = (π b).val ∧ τ a = π b ∧ τ b = π a ∧
  ∀ z, z ≠ a → z ≠ b → τ z = π z
∀ u : Pin,
let a := ((Finset.univ : Finset I).filter (fun x => u x = some true)).card
let b := ((Finset.univ : Finset I).filter (fun x => u x = some false)).card
let clash := fun (π τ : Order) => ¬ ∃ o, gives π u o ∧ gives τ u o
let D := ((Finset.univ : Finset (Order × Order)).filter (fun v =>
  near v.1 v.2 ∧ (∃ A, good v.1 u A) ∧ clash v.1 v.2)).card
(∀ π τ, near π τ → (clash π τ ↔ ((∃ A, good π u A) ↔ ¬ ∃ A, good τ u A))) ∧
((a = 0 ∨ b = 0) → D = 0) ∧
(0 < a → 0 < b → k * Nat.choose (a+b) a * D = Nat.factorial k * (a+b))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro k _ I Order Mask PinTy Out good gives near u a b clash D
  have hD : D = hits u := by convert! count_hit u
  refine ⟨?_,?_,?_⟩
  · rintro π τ ⟨x,y,h⟩
    exact clash_iff (u := u) (show SwapAt π τ x y from h)
  · intro h
    rw [hD,hits,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    rintro π _ ⟨x,y,e,_⟩
    have ha : 0 < a := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.1⟩⟩
    have hb : 0 < b := Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.2.1⟩⟩
    exact h.elim (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)
  · intro ha hb
    have h₁ : a = (pins u true).card := by dsimp only [a,pins]; congr!
    have h₂ : b = (pins u false).card := by dsimp only [b,pins]; congr!
    rw [hD,h₁,h₂]
    exact count_all k u (h₁ ▸ ha) (h₂ ▸ hb)
