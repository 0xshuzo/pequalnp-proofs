import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26095_aux

-- The matching, sign, and coordinate lemmas adapt rows 25813, 25816, and 26074.


private def occurrence (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (c v : ℕ) : Prop :=
  ∃ p, p<len c ∧ lit c p / 2=v

private def score (lit : ℕ → ℕ → ℕ) (A : ℕ → Bool) (c p : ℕ) :=
  A (lit c p / 2) != (lit c p % 2 == 1)

private def good (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p, p<len c ∧ ∃ q, q<len c ∧ score lit A c p≠score lit A c q

private def certified (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ)
    (A : ℕ → Bool) (F : Finset ℕ) (c : ℕ) : Prop :=
  ∃ p, p<len c ∧ lit c p / 2∉F ∧ ∃ q, q<len c ∧ lit c q / 2∉F ∧ score lit A c p≠score lit A c q

private theorem certified_transfer {len : ℕ → ℕ} {lit : ℕ → ℕ → ℕ}
    {A B : ℕ → Bool} {F U : Finset ℕ} (hs : U ⊆ F) (hEq : ∀ v ∉ F, B v=A v) {c : ℕ}
    (h : certified len lit A F c) : certified len lit B U c := by
  obtain ⟨p,hp,hP,q,hq,hQ,hneq⟩ := h
  refine ⟨p,hp,fun h => hP (hs h),q,hq,fun h => hQ (hs h),?_⟩
  simpa only [score,hEq _ hP,hEq _ hQ] using hneq

private theorem append_values (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (M : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ v∈M, occurrence len lit (f v) v)
    (A B : ℕ → Bool) (ha : ∀ v∈M, good len lit A (f v)) :
    ∃ D : ℕ → Bool, (∀ v∉M,D v=B v) ∧ ∀ v∈M, good len lit D (f v) := by
  classical
  have build (r : ℕ) (F : Finset ℕ) (hr : F.card=r) (hFM : F ⊆ M) (C : ℕ → Bool)
      (hC : ∀ v∉M,C v=B v)
      (hF : ∀ v∈M, v∉F → certified len lit C F (f v)) :
      ∃ D : ℕ → Bool, (∀ v∉M,D v=B v) ∧ ∀ v∈M, good len lit D (f v) := by
    induction r using Nat.strong_induction_on generalizing F C with
    | ind r ih =>
      by_cases hq : ∃ v∈F, ∃ q, q<len (f v) ∧ lit (f v) q / 2∉F
      · obtain ⟨v,hv,q,hq,hQ⟩ := hq
        obtain ⟨p,hp,hP⟩ := hf v (hFM hv)
        let h : Bool := Bool.not (score lit C (f v) q != (lit (f v) p % 2 == 1))
        let C' := Function.update C v h
        have agreement (x : ℕ) (hx : x∉F) : C' x=C x := by
          have hne : x≠v := fun he => hx (by rwa [he])
          exact Function.update_of_ne hne h C
        have hnew : certified len lit C' (F.erase v) (f v) := by
          refine ⟨p,hp,by rw [hP]; simp,q,hq,fun hh => hQ (Finset.mem_of_mem_erase hh),?_⟩
          change (C' (lit (f v) p / 2) != (lit (f v) p % 2 == 1)) ≠ score lit C' (f v) q
          rw [hP,show C' v=h from Function.update_self _ _ _]
          have hEq : score lit C' (f v) q=score lit C (f v) q := by
            unfold score; rw [agreement _ hQ]
          rw [hEq]
          have hN : ∀ a b : Bool, (Bool.not (a != b) != b) ≠ a := by decide
          exact hN (score lit C (f v) q) (lit (f v) p % 2 == 1)
        apply ih (F.erase v).card (by rw [←hr]; exact Finset.card_erase_lt_of_mem hv)
          (F.erase v) rfl ((Finset.erase_subset _ _).trans hFM) C'
        · intro x hx
          exact (agreement x (fun he => hx (hFM he))).trans (hC x hx)
        · intro x hx hx'
          by_cases he : x=v
          · subst x; exact hnew
          · have hh : x∉F := fun hm => hx' (Finset.mem_erase.mpr ⟨he,hm⟩)
            exact certified_transfer (Finset.erase_subset _ _) agreement (hF x hx hh)
      · let D (v : ℕ) := if v∈F then A v else C v
        refine ⟨D,fun v hv => by simp [D,show v∉F from fun h => hv (hFM h),hC v hv],?_⟩
        intro v hv
        by_cases h : v∈F
        · obtain ⟨p,hp,q,hq',hn⟩ := ha v hv
          have hm (i : ℕ) (hi : i<len (f v)) : lit (f v) i / 2∈F :=
            Classical.byContradiction (fun hz => hq ⟨v,h,i,hi,hz⟩)
          exact ⟨p,hp,q,hq',by simpa only [score,D,if_pos (hm p hp),if_pos (hm q hq')] using hn⟩
        · have hD (v : ℕ) (hv : v∉F) : D v=C v := if_neg hv
          obtain ⟨p,hp,_,q,hq,_,hne⟩ := certified_transfer (Finset.Subset.refl F) hD (hF v hv h)
          exact ⟨p,hp,q,hq,hne⟩
  exact build M.card M rfl (by rfl) B (fun _ _ => rfl) (fun _ hv hc => (hc hv).elim)

private theorem tight_vars (U : Finset ℕ) (nb : ℕ → Finset ℕ) (hU : U.Nonempty)
    (hn : ∀ u∈U,(nb u).Nonempty) (hu : (U.biUnion nb).card ≤ U.card) :
    ∃ W : Finset ℕ, W ⊆ U ∧ W.Nonempty ∧
      W.card=(W.biUnion nb).card ∧
      ∀ S : Finset ℕ, S ⊆ W → S.card ≤ (S.biUnion nb).card := by
  classical
  let Q := U.powerset.filter (fun T => T.Nonempty ∧ (T.biUnion nb).card≤T.card)
  have hQ : Q.Nonempty := ⟨U,by simp [Q,hU,hu]⟩
  obtain ⟨W,hW,hmin⟩ := Finset.exists_min_image Q Finset.card hQ
  obtain ⟨hWU,hWN,hWnum⟩ := (show W ⊆ U ∧ W.Nonempty ∧ (W.biUnion nb).card≤W.card from by
    simpa [Q] using hW)
  have mono (A B : Finset ℕ) (h : A ⊆ B) : A.biUnion nb ⊆ B.biUnion nb := by
    intro c hc
    obtain ⟨v,hv,he⟩ := Finset.mem_biUnion.1 hc
    exact Finset.mem_biUnion.2 ⟨v,h hv,he⟩
  have strict (S : Finset ℕ) (hS : S ⊆ W) (hNe : S.Nonempty) (hcar : S.card<W.card) :
      S.card < (S.biUnion nb).card := by
    by_contra he
    have hQ' : S ∈ Q := by simp [Q,hS.trans hWU,hNe,show (S.biUnion nb).card≤S.card by omega]
    have := hmin S hQ'
    omega
  have hnb : (W.biUnion nb).Nonempty := by
    obtain ⟨v,hv⟩ := hWN
    obtain ⟨d,hd⟩ := hn v (hWU hv)
    exact ⟨d,Finset.mem_biUnion.2 ⟨v,hv,hd⟩⟩
  have hle : W.card ≤ (W.biUnion nb).card := by
    obtain ⟨v,hv⟩ := hWN
    have hF := Finset.card_erase_add_one hv
    by_cases h : (W.erase v).Nonempty
    · have hf := strict _ (Finset.erase_subset _ _) h (by omega)
      have hh := Finset.card_le_card (mono _ _ (Finset.erase_subset v W))
      omega
    · have hzero : (W.erase v).card=0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 h)
      have hp := Finset.card_pos.2 hnb
      omega
  refine ⟨W,hWU,hWN,by omega,?_⟩
  intro S hS
  by_cases hE : S=W
  · rwa [hE]
  by_cases h : S.Nonempty
  · have hcar : S.card<W.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS,hE⟩)
    exact (strict S hS h hcar).le
  · simp [Finset.not_nonempty_iff_eq_empty.1 h]

private theorem find_matching (W : Finset ℕ) (nb : ℕ → Finset ℕ)
    (hEq : W.card=(W.biUnion nb).card)
    (hHall : ∀ S : Finset ℕ, S ⊆ W → S.card ≤ (S.biUnion nb).card) :
    ∃ f : ℕ → ℕ, (∀ v∈W,f v∈nb v) ∧ ∀ c∈W.biUnion nb, ∃ v∈W,f v=c := by
  classical
  have hh (A : Finset (↥W)) : A.card ≤ (A.biUnion (fun i : ↥W => nb i)).card := by
    have h := hHall (A.image Subtype.val) (by
      intro i hi
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
      exact v.property)
    rw [Finset.card_image_of_injective A Subtype.coe_injective] at h
    have he : (A.image Subtype.val).biUnion nb=A.biUnion (fun v : ↥W => nb v) := by
      ext d
      simp [Finset.mem_biUnion]
    rwa [he] at h
  obtain ⟨g,hg,hng⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun i : ↥W => nb i)).1 hh
  let I := (Finset.univ : Finset (↥W)).image g
  have hs : I ⊆ W.biUnion nb := by
    intro d hd
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 hd
    exact Finset.mem_biUnion.2 ⟨v,v.property,hng v⟩
  have hc : I.card=W.card := by
    simp [I,Finset.card_image_of_injective _ hg]
  have he : I=W.biUnion nb := Finset.eq_of_subset_of_card_le hs (by rw [hc,hEq])
  let f (v : ℕ) := if hv : v∈W then g ⟨v,hv⟩ else 0
  refine ⟨f,fun v hv => by rw [show f v=g ⟨v,hv⟩ from dif_pos hv]; exact hng _,?_⟩
  intro d hd
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp (he ▸ hd : d∈I)
  exact ⟨v,v.property,by simpa [f,v.property] using hv⟩

private def varSet (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (S : Finset ℕ) :=
  S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))

private theorem occurs_vars {len : ℕ → ℕ} {lit : ℕ → ℕ → ℕ} {S : Finset ℕ} {v : ℕ} :
    v∈varSet len lit S ↔ ∃ c∈S, occurrence len lit c v := by
  simp [varSet,occurrence,Finset.mem_biUnion]

private theorem conclusion (len : ℕ → ℕ) (lit : ℕ → ℕ → ℕ) (n m : ℕ) (S : Finset ℕ)
    (hn : ∀ v < n, ∃ c < m, occurrence len lit c v)
    (hbad : ¬ ∃ A, ∀ c < m, good len lit A c)
    (hmin : ∀ c < m, ∃ A, ∀ d < m, d≠c → good len lit A d)
    (hS : S ⊆ Finset.range m) (hSN : S.Nonempty) (hSF : S≠Finset.range m) :
    S.card+n < (varSet len lit S).card+m := by
  classical
  let V := varSet len lit S
  let U := Finset.range n \ V
  let I := Finset.range m \ S
  let nb (v : ℕ) := I.filter fun c => occurrence len lit c v
  by_contra h
  have hInp : I.Nonempty := by
    by_contra hz
    apply hSF
    apply Finset.Subset.antisymm hS
    intro i hi
    by_contra hh
    exact hz ⟨i,Finset.mem_sdiff.mpr ⟨hi,hh⟩⟩
  have hcI : I.card=m-S.card := by simp [I,Finset.card_sdiff_of_subset hS]
  have hcU : U.card=n-((Finset.range n) ∩ V).card := by
    have he : U=Finset.range n \ ((Finset.range n) ∩ V) := by
      ext i
      simp [U]
    rw [he,Finset.card_sdiff_of_subset Finset.inter_subset_left,Finset.card_range]
  have hcard : I.card≤U.card := by
    have hh : ((Finset.range n) ∩ V).card≤V.card := Finset.card_le_card Finset.inter_subset_right
    have hp := Finset.card_pos.mpr hInp
    have hn' : (varSet len lit S).card=V.card := rfl
    omega
  have hU : U.Nonempty := Finset.card_pos.mp ((Finset.card_pos.mpr hInp).trans_le hcard)
  have hnbs (v : ℕ) (hv : v∈U) : (nb v).Nonempty := by
    obtain ⟨hv',hNV⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨c,hc,ho⟩ := hn v (Finset.mem_range.mp hv')
    have hCS : c∉S := fun hC => hNV (occurs_vars.2 ⟨c,hC,ho⟩)
    exact ⟨c,Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hc,hCS⟩,ho⟩⟩
  have hsub : U.biUnion nb ⊆ I := by
    intro c hc
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hc
    exact (Finset.mem_filter.mp hv).1
  obtain ⟨W,hWU,hWN,hW,hHall⟩ := tight_vars U nb hU hnbs ((Finset.card_le_card hsub).trans hcard)
  let J := W.biUnion nb
  have hJI : J ⊆ I := by
    intro c hc
    obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hc
    exact (Finset.mem_filter.mp hv).1
  have hJN : J.Nonempty := Finset.card_pos.mp (hW ▸ Finset.card_pos.mpr hWN)
  obtain ⟨f,hf,hsur⟩ := find_matching W nb hW hHall
  obtain ⟨cs,hcs⟩ := hSN
  obtain ⟨ct,hct⟩ := hJN
  have hs : cs < m := Finset.mem_range.1 (hS hcs)
  have ht : ct < m := Finset.mem_range.1 (Finset.mem_sdiff.1 (hJI hct)).1
  obtain ⟨A,hA⟩ := hmin cs hs
  obtain ⟨B,hB⟩ := hmin ct ht
  have f_in (u : ℕ) (hu : u∈W) : f u∈J := Finset.mem_biUnion.mpr ⟨u,hu,hf u hu⟩
  obtain ⟨D,hD,hDG⟩ := append_values len lit W f (fun v hv => (Finset.mem_filter.mp (hf _ hv)).2) A B
    (fun v hv => by
      have hC := Finset.mem_sdiff.1 (hJI (f_in v hv))
      exact hA _ (Finset.mem_range.1 hC.1) (fun he => hC.2 (he ▸ hcs)))
  apply hbad
  refine ⟨D,fun c hc => ?_⟩
  by_cases hj : c∈J
  · obtain ⟨v,hv,rfl⟩ := hsur c hj
    exact hDG v hv
  · have outside (p : ℕ) (hp : p<len c) : lit c p / 2∉W := by
      intro he
      let v := lit c p / 2
      have ho : occurrence len lit c v := ⟨p,hp,rfl⟩
      have hnV := (Finset.mem_sdiff.mp (hWU he)).2
      have hCS : c∉S := fun hC => hnV (occurs_vars.2 ⟨c,hC,ho⟩)
      have hcN : c∈nb v := Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hc,hCS⟩,ho⟩
      exact hj (Finset.mem_biUnion.2 ⟨v,he,hcN⟩)
    obtain ⟨p,hp,q,hq,hN⟩ := hB c hc (fun he => hj (he ▸ hct))
    exact ⟨p,hp,q,hq,by simpa only [score,hD _ (outside p hp),hD _ (outside q hq)] using hN⟩



open Finset

private def signed (y : ℕ → ℤ) (l : ℕ) :=
  (if l % 2 = 0 then 1 else -1) * y (l / 2)

private def truth (A : ℕ → Bool) (l : ℕ) :=
  A (l / 2) != (l % 2 == 1)

private theorem pos_iff (y : ℕ → ℤ) (l : ℕ) (h : y (l / 2) ≠ 0) :
    0 < signed y l ↔ truth (fun v => decide (0 < y v)) l = true := by
  have hpar : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hpar with he | ho
  · simp [signed,truth,he]
  · simp [signed,truth,ho]
    omega

private theorem sign_sum_weights (s : Finset ℕ) (z : ℕ → ℤ)
    (hunit : ∀ p ∈ s, z p = 0 ∨ z p = 1 ∨ z p = -1)
    (hb : (∃ p ∈ s, z p ≠ 0) → (∃ p ∈ s, z p = 1) ∧ (∃ p ∈ s, z p = -1)) :
    ∃ w : ℕ → ℤ, (∀ p ∈ s, 0 < w p) ∧ ∑ p ∈ s, w p * z p = 0 := by
  classical
  by_cases he : ∃ p ∈ s, z p ≠ 0
  · let P := s.filter fun p => z p = 1
    let N := s.filter fun p => z p = -1
    obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := hb he
    have hP : 0 < (P.card : ℤ) := by exact_mod_cast card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩
    have hN : 0 < (N.card : ℤ) := by exact_mod_cast card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hb'⟩⟩
    let w (p : ℕ) := if z p = 1 then (N.card : ℤ) else if z p = -1 then (P.card : ℤ) else 1
    refine ⟨w,fun p _ => by dsimp [w]; split_ifs <;> omega,?_⟩
    have hsum (b : ℤ) : (∑ p ∈ s, if z p = b then (1 : ℤ) else 0) = ((s.filter (fun p => z p = b)).card : ℤ) := by
      exact_mod_cast (Finset.card_filter (fun p => z p = b) s).symm
    calc
      _ = ∑ p ∈ s, ((N.card : ℤ) * (if z p = 1 then 1 else 0) -
           (P.card : ℤ) * (if z p = -1 then 1 else 0)) := by
        apply sum_congr rfl
        intro p hp
        rcases hunit p hp with h | h | h <;> simp [w,h]
      _ = 0 := by
        rw [sum_sub_distrib,← mul_sum,← mul_sum,hsum,hsum]
        change (N.card : ℤ) * P.card - (P.card : ℤ) * N.card = 0
        ring
  · refine ⟨fun _ => 1,by simp,?_⟩
    apply sum_eq_zero
    intro p hp
    have hz : z p = 0 := by by_contra h; exact he ⟨p,hp,h⟩
    simp [hz]




open Finset

def extLin (D : Finset ℕ) (u : ℕ) : (↥D → ℤ) →ₗ[ℤ] ℤ :=
  if h : u ∈ D then LinearMap.proj ⟨u,h⟩ else 0

lemma extLin_at (D : Finset ℕ) (u : ↥D) (f : ↥D → ℤ) : extLin D u.val f = f u := by
  simp [extLin,u.property]

lemma extLin_off (D : Finset ℕ) (u : ℕ) (hu : u ∉ D) (f : ↥D → ℤ) :
    extLin D u f = 0 := by simp [extLin,hu]


def weightsRow (len : ℕ→ℕ) (lit : ℕ→ℕ→ℕ) (w : ℕ→ℕ→ℤ) (y : ℕ→ℤ) (c : ℕ) :=
  ∑ p∈Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1:ℤ) else -1) * y (lit c p / 2)

def BadOn (len : ℕ→ℕ) (lit : ℕ→ℕ→ℕ) (S : Finset ℕ) :=
  ¬ ∃ A : ℕ→Bool, ∀ c∈S, good len lit A c

def MinOn (len : ℕ→ℕ) (lit : ℕ→ℕ→ℕ) (S : Finset ℕ) :=
  ∀ i∈S, ∃ A : ℕ→Bool, ∀ c∈S, c≠i → good len lit A c

-- A kernel vector assigns its support so that every touched clause is satisfied.
lemma no_partial_kernel (len : ℕ→ℕ) (lit : ℕ→ℕ→ℕ) (S : Finset ℕ)
    (hbad : BadOn len lit S) (hmin : MinOn len lit S)
    (w : ℕ→ℕ→ℤ) (y : ℕ→ℤ)
    (hW : ∀ c∈S, ∀ p<len c, 0<w c p)
    (hy : ∀ c∈S, weightsRow len lit w y c=0) :
    ∀ v∈varSet len lit S, y v=0 := by
  intro v hv
  by_contra hne
  obtain ⟨i,hi,p,hp,he⟩ := occurs_vars.mp hv
  obtain ⟨A,hA⟩ := hmin i hi
  let B (v : ℕ) : Bool := if y v=0 then A v else decide (0<y v)
  apply hbad
  refine ⟨B,fun c hc=>?_⟩
  let z (p : ℕ) := w c p * signed y (lit c p)
  have hz (p : ℕ) (hp : p<len c) : z p=0 ↔ y (lit c p/2)=0 := by
    have hw := (hW c hc p hp).ne'
    by_cases hb : lit c p % 2 = 0 <;> simp [z,signed,hb,hw,mul_eq_zero]
  have hsum : ∑ p∈Finset.range (len c), z p=0 := by
    simpa [z,signed,weightsRow,mul_assoc] using hy c hc
  by_cases hh : ∃ p, p<len c ∧ z p≠0
  · obtain ⟨j,hj,hJ⟩ := hh
    have hpos : ∃ p, p<len c ∧ 0<z p := by
      by_contra! hn
      have hlt := Finset.sum_lt_sum (s:=Finset.range (len c)) (f:=z) (g:=fun _=>(0:ℤ))
        (fun p hp=>hn p (Finset.mem_range.mp hp))
        ⟨j,Finset.mem_range.mpr hj,lt_of_le_of_ne (hn j hj) hJ⟩
      simpa [hsum] using hlt
    have hneg : ∃ p, p<len c ∧ z p<0 := by
      by_contra! hn
      have hlt := Finset.sum_lt_sum (s:=Finset.range (len c)) (f:=fun _=>(0:ℤ)) (g:=z)
        (fun p hp=>hn p (Finset.mem_range.mp hp))
        ⟨j,Finset.mem_range.mpr hj,lt_of_le_of_ne (hn j hj) hJ.symm⟩
      simpa [hsum] using hlt
    obtain ⟨j,hj,hP⟩ := hpos
    obtain ⟨k,hk,hQ⟩ := hneg
    have hj' : y (lit c j / 2)≠0 := fun h=>hP.ne' ((hz j hj).mpr h)
    have hk' : y (lit c k / 2)≠0 := fun h=>hQ.ne ((hz k hk).mpr h)
    have hp' := (pos_iff y (lit c j) hj').mp (pos_of_mul_pos_right hP (hW c hc j hj).le)
    have hq' : truth (fun v=>decide (0<y v)) (lit c k)≠true := fun he =>
      not_lt_of_gt (neg_of_mul_neg_right hQ (hW c hc k hk).le) ((pos_iff _ _ hk').mpr he)
    refine ⟨j,hj,k,hk,?_⟩
    have e₁ : score lit B c j=true := by simpa [score,B,truth,hj'] using hp'
    have e₂ : score lit B c k≠true := by simpa [score,B,truth,hk'] using hq'
    exact fun e=>e₂ (e.symm.trans e₁)
  · have hZ (p : ℕ) (hp : p<len c) : y (lit c p / 2)=0 :=
      (hz p hp).mp (by by_contra H; exact hh ⟨p,hp,H⟩)
    have hn : c≠i := by
      rintro rfl
      exact hne (he ▸ hZ p hp)
    obtain ⟨j,hj,k,hk,hneq⟩ := hA c hc hn
    exact ⟨j,hj,k,hk,by simpa [score,B,hZ j hj,hZ k hk] using hneq⟩

lemma min_rank (len : ℕ→ℕ) (lit : ℕ→ℕ→ℕ) (S : Finset ℕ)
    (hb : BadOn len lit S) (hm : MinOn len lit S) :
    (varSet len lit S).card ≤ S.card := by
  classical
  let V := varSet len lit S
  let sign (l : ℕ) : ℤ := if l % 2=0 then 1 else -1
  let F : (↥V→ℤ) →ₗ[ℤ] (↥S→ℤ) :=
    LinearMap.pi fun c => ∑ p∈Finset.range (len c.val), sign (lit c.val p) • extLin V (lit c.val p/2)
  have formula (x : ↥V→ℤ) (c : ↥S) :
      F x c=weightsRow len lit (fun _ _=>1) (fun u=>extLin V u x) c.val := by
    change ((∑ p∈Finset.range (len c.val), sign (lit c.val p) • extLin V (lit c.val p/2)) x) = _
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,weightsRow,one_mul,sign]
  have zero (x : ↥V→ℤ) (h : F x=0) : x=0 := by
    have H := no_partial_kernel len lit S hb hm (fun _ _=>1) (fun u=>extLin V u x) (by intros; decide)
      (fun c hc=> by rw [← formula x ⟨c,hc⟩,h]; rfl)
    funext v
    simpa only [extLin_at,Pi.zero_apply] using H v.val v.property
  have hI : Function.Injective F := fun x y he =>
    sub_eq_zero.mp (zero (x-y) (by rw [map_sub,he,sub_self]))
  have h := LinearMap.finrank_le_finrank_of_injective hI
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at h
  exact h

lemma good_weights (len : ℕ→ℕ) (lit : ℕ→ℕ→ℕ) (S : Finset ℕ)
    (A : ℕ→Bool) (hA : ∀ c∈S,good len lit A c) :
    ∃ w : ℕ→ℕ→ℤ, ∃ y : ℕ→ℤ, (∀ v,y v≠0) ∧
      (∀ c∈S,∀ p<len c,0<w c p) ∧ ∀ c∈S, weightsRow len lit w y c=0 := by
  classical
  let y (v : ℕ) : ℤ := if A v then 1 else -1
  have eval (l : ℕ) : signed y l=if truth A l then 1 else -1 := by
    have hp : l % 2=0 ∨ l % 2=1 := by omega
    rcases hp with hp|hp <;> cases h : A (l/2) <;> simp [signed,y,truth,hp,h]
  have cert (c : ℕ) : ∃ w : ℕ→ℤ, c∈S →
      (∀ p<len c,0<w p) ∧ ∑ p∈Finset.range (len c), w p*signed y (lit c p)=0 := by
    by_cases hc : c∈S
    · obtain ⟨a,ha,b,hb,hab⟩ := hA c hc
      change truth A (lit c a)≠truth A (lit c b) at hab
      obtain ⟨w,hw,he⟩ := sign_sum_weights (Finset.range (len c)) (fun p=>signed y (lit c p))
        (fun _ _=>by rw [eval]; split_ifs <;> simp) (by
          intro _
          cases ha' : truth A (lit c a) <;> cases hb' : truth A (lit c b)
          · exact (hab (ha'.trans hb'.symm)).elim
          · exact ⟨⟨b,Finset.mem_range.mpr hb,by simp [eval,hb']⟩,
              ⟨a,Finset.mem_range.mpr ha,by simp [eval,ha']⟩⟩
          · exact ⟨⟨a,Finset.mem_range.mpr ha,by simp [eval,ha']⟩,
              ⟨b,Finset.mem_range.mpr hb,by simp [eval,hb']⟩⟩
          · exact (hab (ha'.trans hb'.symm)).elim)
      exact ⟨w,fun _=>⟨fun p hp=>hw p (Finset.mem_range.mpr hp),he⟩⟩
    · exact ⟨fun _=>1,fun h=>(hc h).elim⟩
  choose w hw using cert
  refine ⟨w,y,fun v=>by cases hv : A v <;> simp [y,hv],
    fun c hc=> (hw c hc).1,fun c hc=>?_⟩
  simpa [weightsRow,signed,mul_assoc] using (hw c hc).2

lemma bad_nonempty {len : ℕ→ℕ} {lit : ℕ→ℕ→ℕ} {S : Finset ℕ} (hb : BadOn len lit S) : S.Nonempty := by
  classical
  by_contra h
  have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp h
  exact hb ⟨fun _=>false,by simp [he]⟩

lemma min_from_hall (len : ℕ→ℕ) (lit : ℕ→ℕ→ℕ) (m : ℕ)
    (hbad : BadOn len lit (Finset.range m))
    (hH : ∀ S : Finset ℕ, S ⊆ Finset.range m → S.Nonempty → S≠Finset.range m →
      S.card<(varSet len lit S).card) :
    MinOn len lit (Finset.range m) := by
  classical
  let R := Finset.range m
  let C := R.powerset.filter (BadOn len lit)
  have hC : C.Nonempty := ⟨R,by simp [C,R,hbad]⟩
  obtain ⟨S,hS,hm⟩ := Finset.exists_min_image C Finset.card hC
  obtain ⟨hSR,hSB⟩ := (show S ⊆ R ∧ BadOn len lit S from by simpa [C] using hS)
  have minS : MinOn len lit S := by
    intro i hi
    by_contra h
    have hb : BadOn len lit (S.erase i) := by
      rintro ⟨A,hA⟩
      exact h ⟨A,fun c hc he=>hA c (Finset.mem_erase.mpr ⟨he,hc⟩)⟩
    have hy : S.erase i∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hSR),hb⟩
    exact (Nat.not_le_of_gt (Finset.card_erase_lt_of_mem hi)) (hm _ hy)
  have hEq : S=R := by
    by_contra hn
    exact (Nat.not_le_of_gt (hH S hSR (bad_nonempty hSB) hn)) (min_rank len lit S hSB minS)
  change MinOn len lit R
  exact hEq ▸ minS

end PEqualNP.Outside.L_lib_26095_aux

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_26095 :
    ∀ (Cl : List (List ℕ)) (n : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  let row : (ℕ → ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ := fun w y c =>
    ∑ p ∈ Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) * y (lit c p / 2)
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  n = m →
  0 < n →
  (((¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ∧
    (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d)) ↔
   ((∀ S : Finset ℕ, S ⊆ Finset.range m → S.Nonempty → S ≠ Finset.range m → S.card < (vars S).card) ∧
    (∀ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ), (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → 0 < w c p) →
       (∀ c : ℕ, c < m → row w y c = 0) → ∀ v : ℕ, v < n → y v = 0))) := by
  classical
  intro Cl n m len lit nae vars row hOcc he hn
  open L_lib_26095_aux in
  have hN (v : ℕ) (hv : v<n) : v ∈ varSet len lit (Finset.range m) := by
    obtain ⟨c,hc,p,hp,hv'⟩ := hOcc v hv
    exact occurs_vars.mpr ⟨c,Finset.mem_range.mpr hc,p,hp,hv'⟩
  open L_lib_26095_aux in
  constructor
  · rintro ⟨hb,hm⟩
    refine ⟨fun S hS hNe hL=>?_,fun w y hW hy v hv=>?_⟩
    · have h := conclusion len lit n m S (fun v hv=>hOcc v hv) hb hm hS hNe hL
      change S.card < (varSet len lit S).card
      omega
    · have hB : BadOn len lit (Finset.range m) := fun h=>hb (by simpa [good,score] using h)
      have hM : MinOn len lit (Finset.range m) := by simpa [MinOn,good,score] using hm
      exact no_partial_kernel len lit (Finset.range m) hB hM w y
        (fun c hc=>hW c (Finset.mem_range.mp hc)) (fun c hc=>hy c (Finset.mem_range.mp hc)) v (hN v hv)
  · rintro ⟨hH,hK⟩
    have hB : BadOn len lit (Finset.range m) := by
      rintro ⟨A,hA⟩
      obtain ⟨w,y,hnz,hW,hy⟩ := good_weights len lit (Finset.range m) A hA
      exact hnz 0 (hK w y (fun c hc=>hW c (Finset.mem_range.mpr hc))
        (fun c hc=>hy c (Finset.mem_range.mpr hc)) 0 hn)
    have hM : MinOn len lit (Finset.range m) := min_from_hall len lit m hB hH
    refine ⟨fun ⟨A,hA⟩=>hB ⟨A,fun c hc=>hA c (Finset.mem_range.mp hc)⟩,?_⟩
    intro c hc
    obtain ⟨a,ha⟩ := hM c (Finset.mem_range.mpr hc)
    exact ⟨a,fun d hd hne=>ha d (Finset.mem_range.mpr hd) hne⟩
