import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2176_aux

private def mass (k j : ℕ) := k.choose j*3^(k-j)
private def peak (k : ℕ) := (Finset.range (k+1)).sup (mass k)
private def window (k r a : ℕ) := ∑ j ∈ Finset.range r,mass k (a+j)
private def height (k r : ℕ) := (Finset.range (k+2-r)).sup (window k r)

private theorem mass_pos {k j : ℕ} (h : j≤k) : 0 < mass k j :=
  Nat.mul_pos (Nat.choose_pos h) (by positivity)

private theorem mass_total (k : ℕ) : (∑ j ∈ Finset.range (k+1),mass k j)=4^k := by
  simpa [mass,mul_comm] using (add_pow (1:ℕ) 3 k).symm

private theorem mass_ratio {k j : ℕ} (h : j < k) :
    (3*(j+1))*mass k (j+1)=(k-j)*mass k j := by
  have he : k-j=k-(j+1)+1 := by omega
  unfold mass
  conv_rhs => enter [2,2]; rw [he,pow_succ]
  calc
    _ = (k.choose (j+1)*(j+1))*(3^(k-(j+1))*3) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

private theorem mass_up {k j : ℕ} (h : j < k) (hx : 4*j+3 ≤ k) : mass k j ≤ mass k (j+1) := by
  have hr := mass_ratio h
  have hM : (3*(j+1))*mass k j ≤ (k-j)*mass k j :=
    Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left (hM.trans_eq hr.symm) (by positivity)

private theorem mass_down {k j : ℕ} (h : j < k) (hx : k≤4*j+3) : mass k (j+1) ≤ mass k j := by
  have hr := mass_ratio h
  have hM : (k-j)*mass k j ≤ (3*(j+1))*mass k j :=
    Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left (hr.trans_le hM) (by positivity)

private theorem up_le {k a b : ℕ} (ha : a≤b) (hb : b≤k) (h : b≤(k+1)/4) : mass k a ≤ mass k b := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    rw [he]
  | succ b ih =>
    by_cases he : a=b+1
    · simp [he]
    · exact (ih (by omega) (by omega) (by omega)).trans (mass_up (by omega) (by omega))

private theorem down_le {k a b : ℕ} (ha : a≤b) (hb : b≤k) (h : (k+1)/4≤a) : mass k b ≤ mass k a := by
  induction b with
  | zero =>
    have he : a=0 := by omega
    rw [he]
  | succ b ih =>
    by_cases he : a=b+1
    · simp [he]
    · exact (mass_down (by omega) (by omega)).trans (ih (by omega) (by omega))

private theorem between_mass {k i j t : ℕ} (h1 : i≤j) (h2 : j≤t) (ht : t≤k) :
    min (mass k i) (mass k t) ≤ mass k j := by
  by_cases h : j≤(k+1)/4
  · exact (min_le_left _ _).trans (up_le h1 (h2.trans ht) h)
  · exact (min_le_right _ _).trans (down_le h2 ht (by omega))

private def interval (S : Finset ℕ) :=
  ∀ i∈S, ∀ j∈S, ∀ t, i≤t → t≤j → t∈S

private theorem interval_Ico (a b : ℕ) : interval (Finset.Ico a b) := by
  intro i hi j hj t h1 h2
  simp only [Finset.mem_Ico] at *
  omega

private theorem interval_range (b : ℕ) : interval (Finset.range b) := by
  intro i hi j hj t h1 h2
  exact Finset.mem_range.mpr (h2.trans_lt (Finset.mem_range.mp hj))

private theorem interval_repr {S : Finset ℕ} (h : interval S) (hn : S.Nonempty) :
    S=Finset.Icc (S.min' hn) (S.max' hn) := by
  ext x
  refine ⟨fun hx => Finset.mem_Icc.mpr ⟨S.min'_le _ hx,S.le_max' _ hx⟩,fun hx => ?_⟩
  exact h _ (S.min'_mem hn) _ (S.max'_mem hn) _ (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2

private def translate (a : ℕ) : ℕ↪ℕ := ⟨fun j => a+j,fun _ _ h => Nat.add_left_cancel h⟩

private theorem Ico_map (a r : ℕ) : Finset.Ico a (a+r)=(Finset.range r).map (translate a) := by
  ext t
  rw [Finset.mem_Ico,Finset.mem_map]
  constructor
  · intro h
    exact ⟨t-a,Finset.mem_range.mpr (by omega),by change a+(t-a)=t; omega⟩
  · rintro ⟨i,hi,rfl⟩
    have hh := Finset.mem_range.mp hi
    change a≤a+i ∧ a+i<a+r
    omega

private theorem Icc_map {a b : ℕ} (h : a≤b) :
    Finset.Icc a b=(Finset.range (b-a+1)).map (translate a) := by
  rw [←Ico_map]
  ext j
  simp only [Finset.mem_Icc,Finset.mem_Ico]
  omega

private theorem window_sum (k r a : ℕ) :
    (∑ j∈Finset.Ico a (a+r),mass k j)=window k r a := by
  rw [Ico_map,Finset.sum_map]
  rfl

private theorem window_cards (r a : ℕ) : (Finset.Ico a (a+r)).card=r := by
  simp [Ico_map]

private noncomputable def diameter (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h-S.min' h else 0

private theorem top_window (k r : ℕ) (hp : 0 < r) (hr : r≤k+1) :
    ∃ a ≤ k+1-r, ∀ i∈Finset.Ico a (a+r), ∀ j∈Finset.range (k+1),
      j∉Finset.Ico a (a+r) → mass k j ≤ mass k i := by
  classical
  let D := Finset.range (k+1)
  let candidates := D.powersetCard r
  let score (S : Finset ℕ) := ∑ j∈S,mass k j
  have hC : candidates.Nonempty := ⟨Finset.range r,Finset.mem_powersetCard.mpr
    ⟨Finset.range_mono hr,by simp⟩⟩
  obtain ⟨S,hS,hs⟩ := Finset.exists_max_image candidates score hC
  let best := candidates.filter (fun s => score s=score S)
  obtain ⟨W,hW,hmin⟩ := Finset.exists_min_image best diameter ⟨S,Finset.mem_filter.mpr ⟨hS,rfl⟩⟩
  obtain ⟨hWF,hWscore⟩ := Finset.mem_filter.mp hW
  obtain ⟨hWD,hWr⟩ := Finset.mem_powersetCard.mp hWF
  have hWN : W.Nonempty := Finset.card_pos.mp (by omega : 0 < W.card)
  let lo := W.min' hWN
  let hi := W.max' hWN
  have hLo : lo∈W := W.min'_mem hWN
  have hHi : hi∈W := W.max'_mem hWN
  have hLo' (i : ℕ) (h : i∈W) : lo ≤ i := W.min'_le _ h
  have hHi' (i : ℕ) (h : i∈W) : i≤hi := W.le_max' _ h
  have hLK : hi≤k := Nat.le_of_lt_succ (Finset.mem_range.mp (hWD hHi))
  have reduce {i j : ℕ} (hi : i∈W) (hj : j∈D) (hJ : j∉W) :
      let U := insert j (W.erase i)
      U∈candidates ∧ score U+mass k i=score W+mass k j := by
    let U := insert j (W.erase i)
    have h' : j∉W.erase i := fun h => hJ (Finset.mem_erase.mp h).2
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hl
      · exact hj
      · exact hWD (Finset.mem_erase.mp hl).2
    · change (insert j (W.erase i)).card=r
      rw [Finset.card_insert_of_notMem h',Finset.card_erase_of_mem hi,hWr]
      omega
    · unfold score
      rw [Finset.sum_insert h']
      have h := Finset.sum_erase_add (s:=W) (mass k) hi
      omega
  have ordered (i : ℕ) (hi' : i∈W) (j : ℕ) (hj : j∈D) (hJ : j∉W) : mass k j ≤ mass k i := by
    obtain ⟨hU,hU'⟩ := reduce hi' hj hJ
    have hScore := hs _ hU
    omega
  have no_gap (j : ℕ) (hl : lo≤j) (hh : j≤hi) : j∈W := by
    by_contra hJ
    have hl' : lo < j := lt_of_le_of_ne hl (fun h => hJ (h ▸ hLo))
    have hh' : j < hi := lt_of_le_of_ne hh (fun h => hJ (h.symm ▸ hHi))
    have hJD : j∈D := Finset.mem_range.mpr (by omega)
    have h := between_mass hl hh hLK
    have hWdiam : diameter W=hi-lo := by rw [diameter,dif_pos hWN]
    rcases le_total (mass k lo) (mass k hi) with hx|hx
    · let U := insert j (W.erase lo)
      obtain ⟨hU,hE⟩ := reduce hLo hJD hJ
      change score U+mass k lo=score W+mass k j at hE
      have hY : score U ≤ score S := hs U hU
      have hX : mass k lo ≤ mass k j := (min_eq_left hx) ▸ h
      have hEq : score U=score S := by omega
      have hN : U.Nonempty := ⟨j,Finset.mem_insert_self _ _⟩
      have hB (t : ℕ) (ht : t∈U) : lo+1≤t ∧ t≤hi := by
        rcases Finset.mem_insert.mp ht with rfl|ht
        · omega
        · obtain ⟨hn,ht⟩ := Finset.mem_erase.mp ht
          exact ⟨by have := hLo' _ ht; omega,hHi' _ ht⟩
      have hlow := (hB _ (U.min'_mem hN)).1
      have hhigh := (hB _ (U.max'_mem hN)).2
      have hM := hmin U (Finset.mem_filter.mpr ⟨hU,hEq⟩)
      rw [hWdiam,diameter,dif_pos hN] at hM
      omega
    · let U := insert j (W.erase hi)
      obtain ⟨hU,hE⟩ := reduce hHi hJD hJ
      change score U+mass k hi=score W+mass k j at hE
      have hY : score U ≤ score S := hs U hU
      have hX : mass k hi ≤ mass k j := (min_eq_right hx) ▸ h
      have hEq : score U=score S := by omega
      have hN : U.Nonempty := ⟨j,Finset.mem_insert_self _ _⟩
      have hB (t : ℕ) (ht : t∈U) : lo≤t ∧ t+1≤hi := by
        rcases Finset.mem_insert.mp ht with rfl|ht
        · omega
        · obtain ⟨hn,ht⟩ := Finset.mem_erase.mp ht
          exact ⟨hLo' _ ht,by have := hHi' _ ht; omega⟩
      have hlow := (hB _ (U.min'_mem hN)).1
      have hhigh := (hB _ (U.max'_mem hN)).2
      have hM := hmin U (Finset.mem_filter.mpr ⟨hU,hEq⟩)
      rw [hWdiam,diameter,dif_pos hN] at hM
      omega
  have hiL : lo≤hi := hLo' _ hHi
  have he : W=Finset.Icc lo hi :=
    Finset.ext (fun t => ⟨fun h => Finset.mem_Icc.mpr ⟨hLo' _ h,hHi' _ h⟩,
      fun h => no_gap _ (Finset.mem_Icc.mp h).1 (Finset.mem_Icc.mp h).2⟩)
  have hCard : hi-lo+1=r := by
    rw [he,Icc_map hiL,Finset.card_map,Finset.card_range] at hWr
    exact hWr
  have hW : W=Finset.Ico lo (lo+r) := by
    rw [he,Icc_map hiL,Ico_map,hCard]
  refine ⟨lo,by omega,?_⟩
  rw [←hW]
  exact ordered

private def signs (g : ℕ→Bool) (j : ℕ) : ℤ := if g j then 1 else -1

private theorem signs_bound (g : ℕ→Bool) (j : ℕ) : -1 ≤ signs g j ∧ signs g j≤1 := by
  unfold signs
  split <;> omega

private theorem doubled_sum (f : ℕ→ℤ) (a m : ℕ) :
    2*(∑ j∈Finset.range (m+1),f (a+j))=
      f a+f (a+m)+∑ j∈Finset.range m,(f (a+j)+f (a+j+1)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ (fun j => f (a+j)) (m+1),
      Finset.sum_range_succ (fun j => f (a+j)+f (a+j+1)) m]
    simp only [Nat.succ_eq_add_one,Nat.add_assoc]
    simp only [Nat.add_assoc] at ih
    linarith

private theorem int_le (f : ℕ→ℤ) (h₀ : ∀ j,f j≤1) (D : Finset ℕ)
    {a b : ℕ} (ha : a≤b)
    (hD : ∀ j, a≤j → j < b → f j+f (j+1) ≤ (if j∈D then 2 else 0)) :
    (∑ j∈Finset.Icc a b,f j)≤(D.card:ℤ)+1 := by
  classical
  let m := b-a
  have hm : a+m=b := by dsimp [m]; omega
  rw [Icc_map ha,Finset.sum_map]
  change (∑ j∈Finset.range (m+1),f (a+j))≤_
  let J := (Finset.range m).filter (fun j => a+j∈D)
  have hj : J.card≤D.card := by
    have hSub : J.map (translate a)⊆D := by
      intro t ht
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ht
      exact (Finset.mem_filter.mp hj).2
    have h := Finset.card_le_card hSub
    rwa [Finset.card_map] at h
  have hS : (∑ j∈Finset.range m,(f (a+j)+f (a+j+1)))≤2*(J.card:ℤ) := by
    calc
      _ ≤ ∑ j∈Finset.range m, if a+j∈D then (2:ℤ) else 0 := Finset.sum_le_sum
        (fun j hj => hD _ (Nat.le_add_right _ _) (by have := Finset.mem_range.mp hj; omega))
      _ = _ := by
        simp only [J,Finset.sum_const]
        rw [←Finset.sum_filter]
        simp [nsmul_eq_mul,mul_comm]
  have he := doubled_sum f a m
  have hA := h₀ a
  have hB := h₀ (a+m)
  omega

private theorem level_interval (k q : ℕ) :
    interval ((Finset.range (k+1)).filter (fun j => q < mass k j)) := by
  intro a ha b hb t h1 h2
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_filter.mp hb
  have hk := Nat.le_of_lt_succ (Finset.mem_range.mp hb₁)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),(lt_min ha₂ hb₂).trans_le (between_mass h1 h2 hk)⟩

private theorem layer (k : ℕ) (S : Finset ℕ) (hS : S⊆Finset.range (k+1)) (f : ℕ→ℤ) :
    (∑ j∈S,(mass k j:ℤ)*f j)=∑ q∈Finset.range (peak k),∑ j∈S.filter (fun j => q < mass k j), f j := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have h : mass k j≤peak k := Finset.le_sup (f:=mass k) (hS hj)
  have he : (Finset.range (peak k)).filter (fun q => q < mass k j)=Finset.range (mass k j) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [←Finset.sum_filter,he]
  simp [nsmul_eq_mul]

private theorem score_bound (k r : ℕ) (hr₁ : 0 < r) (hr₂ : r≤k+1)
    (f : ℕ→ℤ) (hf : ∀ j,f j≤1) (D : Finset ℕ) (hN : D.card+1≤r)
    (hD : ∀ j < k,f j+f (j+1) ≤ (if j∈D then 2 else 0)) :
    (∑ j∈Finset.range (k+1),(mass k j:ℤ)*f j) ≤ (height k r:ℤ) := by
  classical
  obtain ⟨a,ha,ho⟩ := top_window k r hr₁ hr₂
  let W := Finset.Ico a (a+r)
  have hW : W⊆Finset.range (k+1) := by
    intro j hj
    have h := (Finset.mem_Ico.mp hj).2
    exact Finset.mem_range.mpr (by omega)
  have hC : W.card=r := window_cards r a
  have hmax : window k r a≤height k r := Finset.le_sup
    (f:=window k r) (Finset.mem_range.mpr (by omega))
  have hScore : (∑ j∈W,(mass k j:ℤ)*(1:ℤ))=(window k r a:ℤ) := by
    simp only [mul_one,←Nat.cast_sum]
    exact congrArg (fun n : ℕ => (n:ℤ)) (window_sum k r a)
  have hWin : (window k r a:ℤ)≤(height k r:ℤ) := by exact_mod_cast hmax
  apply le_trans _ hWin
  rw [layer _ _ (fun _ h => h) _,←hScore,layer _ _ hW _]
  apply Finset.sum_le_sum
  intro q _
  let T := (Finset.range (k+1)).filter (fun j => q < mass k j)
  let U := W.filter (fun j => q < mass k j)
  change (∑ j∈T,f j)≤∑ j∈U,(1:ℤ)
  by_cases hT : T⊆W
  · have hTU : T=U := by
      ext j
      exact ⟨fun h => Finset.mem_filter.mpr ⟨hT h,(Finset.mem_filter.mp h).2⟩,
        fun h => Finset.mem_filter.mpr ⟨hW (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩⟩
    rw [←hTU]
    exact Finset.sum_le_sum (fun _ _ => hf _)
  · have hWT : W⊆T := by
      obtain ⟨z,hz,hz'⟩ := Finset.not_subset.mp hT
      intro j hj
      obtain ⟨hD,hM⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hW hj,hM.trans_le (ho _ hj _ hD hz')⟩
    have hUW : U=W := Finset.filter_eq_self.mpr (fun j hj => (Finset.mem_filter.mp (hWT hj)).2)
    rw [hUW,Finset.sum_const,hC,nsmul_eq_mul,mul_one]
    by_cases hNon : T.Nonempty
    · have hk : T.max' hNon≤k := Nat.le_of_lt_succ (Finset.mem_range.mp
        (Finset.mem_filter.mp (T.max'_mem hNon)).1)
      have hLM := T.min'_le _ (T.max'_mem hNon)
      have hi : interval T := by
        intro i hi j hj t h₁ h₂
        obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp hi
        obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hj
        have hK := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),(lt_min ha' hb').trans_le (between_mass h₁ h₂ hK)⟩
      have he : T=Finset.Icc (T.min' hNon) (T.max' hNon) := interval_repr hi hNon
      rw [he]
      have hh := int_le f hf D hLM (fun j _ hj => hD j (hj.trans_le hk))
      have hNR : (D.card:ℤ)+1≤(r:ℤ) := by exact_mod_cast hN
      exact hh.trans hNR
    · simp [Finset.not_nonempty_iff_eq_empty.mp hNon]

private theorem score_tail (k : ℕ) (S : Finset ℕ) (hS : S⊆Finset.range (k+1)) (hI : interval S)
    (f : ℕ→ℤ) (hf : ∀ j,-1≤f j)
    (hs : ∀ j, j∈S → j+1∈S → f j+f (j+1)=0) :
    -(peak k:ℤ)≤∑ j∈S,(mass k j:ℤ)*f j := by
  classical
  rw [layer _ _ hS _]
  have hh : (∑ _q∈Finset.range (peak k),(-1:ℤ))=-(peak k:ℤ) := by simp [nsmul_eq_mul]
  rw [←hh]
  apply Finset.sum_le_sum
  intro q _
  let T := S.filter (fun j => q < mass k j)
  change -1≤∑ j∈T,f j
  by_cases hN : T.Nonempty
  · have hTI : interval T := by
      intro i hi j hj t hl hr
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hI _ hi₁ _ hj₁ _ hl hr,
        (lt_min hi₂ hj₂).trans_le (between_mass hl hr (Nat.le_of_lt_succ (Finset.mem_range.mp (hS hj₁))))⟩
    let a := T.min' hN
    let b := T.max' hN
    have hEq : T=Finset.Icc a b := interval_repr hTI hN
    have hAB : a≤b := T.min'_le _ (T.max'_mem hN)
    have hzero (j : ℕ) (h₀ : a≤j) (h₁ : j < b) : f j+f (j+1)=0 := by
      have h₁' : j∈T := hEq.symm ▸ Finset.mem_Icc.mpr ⟨h₀,h₁.le⟩
      have h₂' : j+1∈T := hEq.symm ▸ Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      exact hs j (Finset.mem_filter.mp h₁').1 (Finset.mem_filter.mp h₂').1
    have g := int_le (fun j => -f j) (fun j => by have := hf j; omega) ∅ hAB (fun j h₀ h₁ => by
      simp only [Finset.notMem_empty,if_false,←neg_add,hzero j h₀ h₁,neg_zero,le_refl])
    rw [←hEq] at g
    simp only [Finset.card_empty,Nat.cast_zero,zero_add,Finset.sum_neg_distrib] at g
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hN]

private theorem height_witness (k r : ℕ) (hr : r≤k+1) :
    ∃ a, a+r≤k+1 ∧ height k r=window k r a := by
  let S := Finset.range (k+2-r)
  have hN : S.Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S (window k r) hN
  have hb := Finset.mem_range.mp ha
  refine ⟨a,by omega,le_antisymm ?_ (Finset.le_sup (f:=window k r) ha)⟩
  exact Finset.sup_le (fun b hb => hmax b hb)

private theorem height_short {k r : ℕ} (h : r < k+1) : height k r<4^k := by
  obtain ⟨a,ha,hEq⟩ := height_witness k r h.le
  rw [hEq,←window_sum,←mass_total]
  let W := Finset.Ico a (a+r)
  let U := Finset.range (k+1)
  have hd : W⊆U := by intro j hj; exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le ha)
  have hcard : W.card<U.card := by simpa [W,U,window_cards] using h
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp (fun h => (not_le_of_gt hcard) (Finset.card_le_card h))
  change (∑ j∈W,mass k j)<∑ j∈U,mass k j
  have h₀ : W⊆U.erase j := fun i hi => Finset.mem_erase.mpr ⟨fun he => hj' (he ▸ hi),hd hi⟩
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg h₀ (fun i _ _ => Nat.zero_le (mass k i))
  have h₂ := Finset.sum_erase_add (s:=U) (mass k) hj
  have hp := mass_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  omega

private def oddBit (q : ℕ) : Bool := decide (q%2=1)

private theorem odd_add (q m : ℕ) :
    oddBit (q+m)=if oddBit m then !oddBit q else oddBit q := by
  unfold oddBit
  by_cases hq : q%2=1 <;> by_cases hm : m%2=1 <;> simp [hq,hm] <;> omega

private theorem odd_next (q : ℕ) : oddBit (q+1)= !oddBit q := by
  simpa [oddBit] using odd_add q 1

private def clip (a m j : ℕ) := a+min (j-a) m

private theorem clip_left {a m j : ℕ} (h : j≤a) : clip a m j=a := by simp [clip,Nat.sub_eq_zero_of_le h]
private theorem clip_right {a m j : ℕ} (h : a+m≤j) : clip a m j=a+m := by
  have hn : m≤j-a := by omega
  simp [clip,min_eq_right hn]

private theorem clip_mid {a m j : ℕ} (h₁ : a≤j) (h₂ : j≤a+m) : clip a m j=j := by
  have hn : j-a ≤ m := by omega
  unfold clip
  rw [min_eq_left hn]
  omega

private def agrees (a m : ℕ) (j : ℕ) : Bool := decide (oddBit (clip a m j)=oddBit j)

private theorem signs_const (a m j : ℕ) (h : clip a m j=clip a m (j+1)) :
    signs (agrees a m) j+signs (agrees a m) (j+1)=0 := by
  simp only [signs,agrees,decide_eq_true_eq,←h,odd_next]
  cases oddBit (clip a m j) <;> cases oddBit j <;> decide

private theorem sum_three (k a r : ℕ) (h : a+r≤k+1) (f : ℕ→ℤ) :
    (∑ j∈Finset.range (k+1),f j)=
      (∑ j∈Finset.range a,f j)+(∑ j∈Finset.Ico a (a+r),f j)+
      (∑ j∈Finset.Ico (a+r) (k+1),f j) := by
  let v := k+1-(a+r)
  have hv : a+r+v=k+1 := by dsimp [v]; omega
  rw [←hv,Finset.sum_range_add,Finset.sum_range_add,Ico_map,Ico_map,Finset.sum_map,Finset.sum_map]
  rfl

private theorem clip_score {k a r : ℕ} (hr : 0 < r) (h : a+r≤k+1) :
    (window k r a:ℤ)-2*(peak k:ℤ)≤
      ∑ j∈Finset.range (k+1),(mass k j:ℤ)*signs (agrees a (r-1)) j := by
  let f := signs (agrees a (r-1))
  have hlo : -(peak k:ℤ)≤∑ j∈Finset.range a,(mass k j:ℤ)*f j := by
    apply score_tail _ _ (Finset.range_mono (by omega)) (interval_range _) _
      (fun j => (signs_bound _ j).1)
    intro j h₁ h₂
    have h₁' := Finset.mem_range.mp h₁
    have h₂' := Finset.mem_range.mp h₂
    exact signs_const _ _ _ ((clip_left h₁'.le).trans (clip_left h₂'.le).symm)
  have hhi : -(peak k:ℤ)≤∑ j∈Finset.Ico (a+r) (k+1),(mass k j:ℤ)*f j := by
    apply score_tail _ _ (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (interval_Ico _ _) _
      (fun j => (signs_bound _ j).1)
    intro j h₁ h₂
    have h₁' := (Finset.mem_Ico.mp h₁).1
    have h₂' := (Finset.mem_Ico.mp h₂).1
    exact signs_const _ _ _ ((clip_right (by omega)).trans (clip_right (by omega)).symm)
  change _≤∑ j∈Finset.range (k+1),(mass k j:ℤ)*f j
  rw [sum_three k a r h]
  have hmid : (∑ j∈Finset.Ico a (a+r),(mass k j:ℤ)*f j)=(window k r a:ℤ) := by
    rw [←window_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hi := Finset.mem_Ico.mp hj
    have hc : clip a (r-1) j=j := clip_mid hi.1 (by omega)
    simp [f,signs,agrees,hc]
  rw [hmid]
  linarith

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def feed (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def values (gs : List Gate) (x : List Bool) : List Bool := gs.foldl feed x
private def Basis (gs : List Gate) : Prop := FanInTwo (⟨gs,0⟩ : Circuit)
private def Negs (gs : List Gate) : Nat := PEqualNP.NotBracket.notCount ⟨gs,0⟩

private theorem len_values (gs : List Gate) (w : List Bool) :
    (values gs w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [values]
  | cons g gs ih =>
    simpa [values,List.foldl_cons,feed,Nat.add_comm,Nat.add_left_comm] using ih (feed w g)

private theorem append_vals (gs hs : List Gate) (w : List Bool) :
    values (gs++hs) w = values hs (values gs w) := by simp [values,List.foldl_append]

private theorem fresh (gs : List Gate) (w : List Bool) (g : Gate) :
    (values (gs++[g]) w).getD (w.length+gs.length) false =
      g.op.eval (g.inputs.map fun i => (values gs w).getD i false) := by
  rw [append_vals]
  simp only [values,List.foldl_cons,List.foldl_nil,feed]
  have hl : (List.foldl feed w gs).length = w.length+gs.length := len_values gs w
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [hl]

private theorem old (gs hs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length+gs.length) :
    (values (gs++hs) w).getD i false = (values gs w).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc,append_vals]
    change (feed (values (gs++hs) w) g).getD i false = _
    rw [feed,List.getD_append _ _ _ _ (by rw [len_values,List.length_append]; omega)]
    exact ih

private theorem op_basis {g : Gate} (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by simpa using h

private theorem neg_append (gs hs : List Gate) : Negs (gs++hs) = Negs gs + Negs hs := by
  unfold Negs PEqualNP.NotBracket.notCount
  simp

private theorem neg_nil : Negs [] = 0 := rfl

private theorem neg_single (g : Gate) [Decidable (g.op = .not)] : Negs [g] = if g.op = .not then 1 else 0 := by
  unfold Negs PEqualNP.NotBracket.notCount
  by_cases h : g.op = .not <;> simp [h]

private def lw (w z : List Bool) : Prop := ∀ i, w.getD i false ≤ z.getD i false

private theorem op_mono (op : GateOp) (T : List Nat) (w z : List Bool) (h : lw w z)
    (ho : op = .or ∨ op = .and) :
    op.eval (T.map fun i => w.getD i false) ≤ op.eval (T.map fun i => z.getD i false) := by
  rcases ho with rfl | rfl
  · simp only [GateOp.eval,List.any_map]
    rw [Bool.le_iff_imp]
    simp only [List.any_eq_true,Function.comp_apply,id_eq]
    rintro ⟨i,hi,he⟩
    exact ⟨i,hi,(Bool.le_iff_imp.mp (h i)) he⟩
  · simp only [GateOp.eval,List.all_map]
    rw [Bool.le_iff_imp]
    simp only [List.all_eq_true,Function.comp_apply,id_eq]
    exact fun hh i hi => (Bool.le_iff_imp.mp (h i)) (hh i hi)

private theorem append_le (w z : List Bool) (l r : Bool) (hl : w.length = z.length)
    (h : lw w z) (hv : l ≤ r) : lw (w++[l]) (z++[r]) := by
  intro i
  by_cases hi : i < w.length
  · rw [List.getD_append _ _ _ _ hi,List.getD_append _ _ _ _ (hl ▸ hi)]
    exact h _
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),hl]
    cases hi' : i - z.length <;> simpa [hi'] using hv

private def boundary (k : Nat) (P : Nat → Prop) [DecidablePred P] : Finset Nat := (Finset.range k).filter P

private theorem split_count {k : Nat} (p q : Nat → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ i < k, p i → q i) : (boundary k p).card ≤ (boundary k q).card :=
  Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1,h _ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_filter.mp hi).2⟩)

private theorem swings {k : Nat} (w : Nat → List Bool) (g : Gate)
    (hl : ∀ i < k, (w i).length = (w (i+1)).length)
    (hg : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    [DecidablePred (fun i => ¬ lw (w i) (w (i+1)))]
    [DecidablePred (fun i => ¬ lw (feed (w i) g) (feed (w (i+1)) g))]
    [Decidable (g.op = .not)] :
    (boundary k (fun i => ¬ lw (feed (w i) g) (feed (w (i+1)) g))).card + 1 ≤
      ((boundary k (fun i => ¬ lw (w i) (w (i+1)))).card + 1) *
        (if g.op = .not then 2 else 1) := by
  let bad := boundary k (fun i => ¬ lw (w i) (w (i+1)))
  let P (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
  rcases hg with ho | ho | ho
  · rw [ite_eq_right (by rw [ho]; intro h; cases h),mul_one]
    apply Nat.add_le_add_right
    apply split_count
    intro i hi hp hb
    exact hp (append_le _ _ _ _ (hl i hi) hb (op_mono _ _ _ _ hb (Or.inr ho)))
  · rw [ite_eq_right (by rw [ho]; intro h; cases h),mul_one]
    apply Nat.add_le_add_right
    apply split_count
    intro i hi hp hb
    exact hp (append_le _ _ _ _ (hl i hi) hb (op_mono _ _ _ _ hb (Or.inl ho)))
  · rw [ite_eq_left ho]
    let t (i : Nat) := (g.inputs.map fun j => (w i).getD j false).headD false
    have ht (i : Nat) (h : lw (w i) (w (i+1))) : t i ≤ t (i+1) := by
      unfold t
      cases hh : g.inputs with
      | nil => simp
      | cons i is => simpa using h i
    let ups := boundary k (fun i => t i = false ∧ t (i+1) = true)
    let downs := boundary k (fun i => t i = true ∧ t (i+1) = false)
    have hdown : downs.card ≤ bad.card := by
      apply split_count
      intro i hi hv hle
      have hh := ht i hle
      have ht' := (Bool.le_iff_imp.mp hh hv.1)
      rw [hv.2] at ht'
      contradiction
    have htel : (∑ i ∈ Finset.range k,
        (((t (i+1)).toNat : Int) - ((t i).toNat : Int))) =
          ((t k).toNat : Int) - ((t 0).toNat : Int) :=
      Finset.sum_range_sub (fun i => ((t i).toNat : Int)) k
    have hpoint (i : Nat) : ((t (i+1)).toNat : Int) - ((t i).toNat : Int) =
        (if t i = false ∧ t (i+1) = true then (1:Int) else 0) -
        (if t i = true ∧ t (i+1) = false then (1:Int) else 0) := by cases t i <;> cases t (i+1) <;> decide
    simp_rw [hpoint,Finset.sum_sub_distrib,Finset.sum_boole] at htel
    have hu : ups.card ≤ downs.card+1 := by
      change ((ups.card : Int) - (downs.card : Int)) = _ at htel
      have hi (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
      have hh := hi (t k)
      omega
    have hsub : (boundary k (fun i => ¬ lw (feed (w i) g) (feed (w (i+1)) g))) ⊆ bad ∪ ups := by
      intro i hi
      obtain ⟨hk,hbad⟩ := Finset.mem_filter.mp hi
      by_cases hlo : lw (w i) (w (i+1))
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨hk,?_⟩
        have hh : ¬ P (w i) ≤ P (w (i+1)) := fun hv =>
          hbad (append_le _ _ _ _ (hl i (Finset.mem_range.mp hk)) hlo hv)
        change ¬ g.op.eval _ ≤ g.op.eval _ at hh
        rw [ho] at hh
        change ¬ (!t i) ≤ (!t (i+1)) at hh
        cases he : t i <;> cases hf : t (i+1) <;> simp_all
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,hlo⟩)
    have ht₁ := Finset.card_le_card hsub
    have ht₂ := Finset.card_union_le bad ups
    change (boundary k (fun i => ¬ lw (feed (w i) g) (feed (w (i+1)) g))).card+1 ≤ (bad.card+1)*2
    omega

private theorem circuit_bound (gs : List Gate) (k : Nat) (x : Nat → List Bool) (hBasis : Basis gs)
    (hLen : ∀ i < k, (x i).length = (x (i+1)).length)
    (hx : ∀ i < k, lw (x i) (x (i+1))) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (boundary k (fun i => ¬ lw (values gs (x i)) (values gs (x (i+1))))).card + 1 ≤ 2^(Negs gs) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  induction gs using List.reverseRecOn with
  | nil =>
    have h : (boundary k (fun i => ¬ lw (values [] (x i)) (values [] (x (i+1))))).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (Finset.mem_filter.mp hi).2 (hx i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
    simp [h,neg_nil]
  | append_singleton gs g ih =>
    have hb : Basis gs := fun g h => hBasis g (List.mem_append_left _ h)
    have hg := op_basis (hBasis g (by simp)).1
    have he := swings (k:=k) (fun i => values gs (x i)) g
      (fun i h => by rw [len_values,len_values,hLen i h]) hg
    have hE : (if g.op = .not then 2 else 1) = 2^(Negs [g]) := by
      rw [neg_single]; split <;> rfl
    simp only [append_vals,show ∀ w, values [g] w = feed w g from fun _ => rfl]
    rw [neg_append,pow_add,← hE]
    exact he.trans (Nat.mul_le_mul_right _ (ih hb))

private abbrev Address (k : Nat) := Fin k → Bool
private abbrev Pair (k : Nat) := Address k × Address k

private def hit {k : Nat} (p : Pair k) (i : Fin k) : Bool := p.1 i && p.2 i
private def weightOf {k : Nat} (p : Pair k) : Nat :=
  (Finset.univ.filter (fun i => hit p i = true)).card
private def input {k : Nat} (p : Pair k) : List Bool := List.ofFn p.1 ++ List.ofFn p.2

private theorem inp_length {k : Nat} (p : Pair k) : (input p).length = 2*k := by simp [input]; omega

private theorem inValue_left {k : Nat} (p : Pair k) (i : Fin k) :
    (input p).getD i.val false = p.1 i := by
  rw [input,List.getD_append _ _ _ _ (by simpa using i.isLt)]
  simp [List.getD_eq_getElem?_getD,i.isLt]

private theorem inValue_right {k : Nat} (p : Pair k) (i : Fin k) :
    (input p).getD (k+i.val) false = p.2 i := by
  rw [input,List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD,i.isLt]

private theorem input_mono {k : Nat} (p q : Pair k)
    (hL : ∀ i, p.1 i ≤ q.1 i) (hR : ∀ i, p.2 i ≤ q.2 i) : lw (input p) (input q) := by
  intro i
  by_cases h : i < 2*k
  · by_cases he : i < k
    · let j : Fin k := ⟨i,he⟩
      exact (inValue_left p j).symm ▸ (inValue_left q j).symm ▸ hL j
    · let j : Fin k := ⟨i-k,by omega⟩
      have hj : k+j.val=i := by dsimp [j]; omega
      rw [← hj,inValue_right,inValue_right]
      exact hR j
  · rw [List.getD_eq_default (l := input p) false (by rw [inp_length]; omega),
      List.getD_eq_default (l := input q) false (by rw [inp_length]; omega)]

private def chainPair {k : Nat} (σ : Equiv.Perm (Fin k)) (z : Fin k → Fin 3) (j : Nat) : Pair k :=
  (fun i => decide ((σ.symm i).val < j ∨ z i = 1),
   fun i => decide ((σ.symm i).val < j ∨ z i = 2))

private theorem chain_hit {k : Nat} (p : Equiv.Perm (Fin k)) (z : Fin k → Fin 3) (j : Nat) (i : Fin k) :
    hit (chainPair p z j) i = decide ((p.symm i).val < j) := by
  by_cases h : (p.symm i).val < j
  · simp [chainPair,hit,h]
  · have he : ¬ (z i = 1 ∧ z i = 2) := fun h => (by decide : (1 : Fin 3) ≠ 2) (h.1.symm.trans h.2)
    simpa [chainPair,hit,h] using he

private theorem chain_rank {k : Nat} (p : Equiv.Perm (Fin k)) (z : Fin k → Fin 3) (j : Nat) (hj : j ≤ k) :
    weightOf (chainPair p z j) = j := by
  have he : Finset.univ.filter (fun i : Fin k => hit (chainPair p z j) i = true) =
      (Finset.univ : Finset (Fin j)).map ((Fin.castLEEmb hj).trans p.toEmbedding) := by
    ext i
    rw [Finset.mem_filter,Finset.mem_map,chain_hit,decide_eq_true_eq]
    simp only [Finset.mem_univ,true_and]
    constructor
    · intro h
      refine ⟨⟨(p.symm i).val,h⟩,?_⟩
      change p (Fin.castLEEmb hj ⟨(p.symm i).val,h⟩) = i
      exact p.apply_symm_apply i
    · rintro ⟨t,rfl⟩
      simpa using t.isLt
  simp [weightOf,he]

private theorem chain_mono {k : Nat} (p : Equiv.Perm (Fin k)) (z : Fin k → Fin 3) (j : Nat) :
    lw (input (chainPair p z j)) (input (chainPair p z (j+1))) := by
  apply input_mono <;> intro i <;> rw [Bool.le_iff_imp] <;>
    simp only [chainPair,decide_eq_true_eq] <;> omega

private noncomputable def wordData {k : Nat} (p : Pair k) :
    (A : Finset (Fin k)) × ((i : (Aᶜ : Finset (Fin k))) → Fin 3) := by
  classical
  let T := Finset.univ.filter (fun i => hit p i = true)
  exact ⟨T,fun i => if p.1 i.val then 1 else if p.2 i.val then 2 else 0⟩

private noncomputable def fromData {k : Nat} (T : Finset (Fin k)) (h : ↥(Tᶜ) → Fin 3) : Pair k := by
  classical
  exact (fun i => if he : i ∈ T then true else decide (h ⟨i,Finset.mem_compl.mpr he⟩ = 1),
    fun i => if he : i ∈ T then true else decide (h ⟨i,Finset.mem_compl.mpr he⟩ = 2))

private theorem dataRank {k : Nat} (T : Finset (Fin k)) (h : ↥(Tᶜ) → Fin 3) :
    weightOf (fromData T h) = T.card := by
  classical
  unfold weightOf
  congr 1
  ext i
  by_cases hi : i ∈ T
  · simp [fromData,hit,hi]
  · have he : ¬ (h ⟨i,Finset.mem_compl.mpr hi⟩ = 1 ∧ h ⟨i,Finset.mem_compl.mpr hi⟩ = 2) :=
      fun h => (by decide : (1 : Fin 3) ≠ 2) (h.1.symm.trans h.2)
    simpa [fromData,hit,hi] using he

private theorem from_back {k : Nat} (p : Pair k) :
    fromData (wordData p).1 (wordData p).2 = p := by
  classical
  cases p with
  | mk x y =>
    apply Prod.ext <;> funext i <;>
      cases hx : x i <;> cases hy : y i <;>
      simp [fromData,wordData,hit,hx,hy]

private theorem data_back {k : Nat} (T : Finset (Fin k)) (h : ↥(Tᶜ) → Fin 3) :
    wordData (fromData T h) = ⟨T,h⟩ := by
  classical
  have hT : (wordData (fromData T h)).1 = T := by
    ext i
    by_cases hi : i ∈ T
    · simp [wordData,fromData,hit,hi]
    · have he : ¬ (h ⟨i,Finset.mem_compl.mpr hi⟩ = 1 ∧ h ⟨i,Finset.mem_compl.mpr hi⟩ = 2) :=
        fun h => (by decide : (1 : Fin 3) ≠ 2) (h.1.symm.trans h.2)
      simpa [wordData,fromData,hit,hi] using he
  apply Sigma.ext hT
  have th {U : Finset (Fin k)} (he : U=T) (g : ↥(Uᶜ) → Fin 3)
      (hg : ∀ i : ↥(Uᶜ), g i = h ⟨i.val,he ▸ i.property⟩) : HEq g h := by
    subst U
    exact heq_of_eq (funext hg)
  apply th hT
  intro i
  have hi : i.val ∉ T :=
    Finset.mem_compl.mp (show i.val ∈ Tᶜ by simpa only [← hT] using i.property)
  let j : ↥(Tᶜ) := ⟨i.val,Finset.mem_compl.mpr hi⟩
  have he : (wordData (fromData T h)).2 i =
      if h j = 1 then 1 else if h j = 2 then 2 else 0 := by
    simp [wordData,fromData,hi,j]
  rw [he]
  have hh : ∀ z : Fin 3, (if z = 1 then 1 else if z = 2 then 2 else 0 : Fin 3) = z := by decide
  exact hh (h j)

private noncomputable def rankEquiv (k j : Nat) :
    {p : Pair k // weightOf p = j} ≃
      (T : {T : Finset (Fin k) // T.card=j}) × (↥(T.valᶜ) → Fin 3) where
  toFun p := ⟨⟨(wordData p.val).1,p.property⟩,(wordData p.val).2⟩
  invFun z := ⟨fromData z.1.val z.2,(dataRank _ _).trans z.1.property⟩
  left_inv p := Subtype.ext (from_back p.val)
  right_inv z := by
    rcases z with ⟨⟨T,hT⟩,f⟩
    have he := data_back T f
    have hTrans : ∀ (e : (S : Finset (Fin k)) × (↥(Sᶜ) → Fin 3)) (h : e.1.card=j),
        e = ⟨T,f⟩ → (⟨⟨e.1,h⟩,e.2⟩ : (T : {T : Finset (Fin k) // T.card=j}) × (↥(T.valᶜ) → Fin 3)) =
          ⟨⟨T,hT⟩,f⟩ := by
      intro e h he
      subst e
      rfl
    exact hTrans _ _ he

private theorem countRank (k j : Nat) : Nat.card {p : Pair k // weightOf p = j} = mass k j := by
  classical
  unfold mass
  rw [Nat.card_congr (rankEquiv k j),Nat.card_sigma]
  have hk (T : {T : Finset (Fin k) // T.card=j}) : Nat.card (↥(T.valᶜ) → Fin 3) = 3^(k-j) := by
    rw [Nat.card_fun]
    simp [Finset.card_compl,T.property]
  simp only [hk,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ]
  congr 1
  have he :
      (Finset.univ.filter (fun T : Finset (Fin k) => T.card=j)) = Finset.univ.powersetCard j := by
    ext T
    simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype,he,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

private noncomputable def coeCompl {k : Nat} (S : Finset (Fin k)) : ↥(Sᶜ) ≃ ↥((↑S : Set (Fin k))ᶜ) :=
  Equiv.subtypeEquivRight fun i => Finset.mem_compl

private noncomputable def permBetween {k : Nat} (S T : Finset (Fin k)) (h : S.card=T.card) :
    Equiv.Perm (Fin k) := by
  classical
  let e₁ : S ≃ T := Finset.equivOfCardEq h
  let e₂ := (coeCompl S).symm.trans ((Finset.equivOfCardEq
    (by rw [Finset.card_compl,Finset.card_compl,h] : (Sᶜ).card=(Tᶜ).card)).trans (coeCompl T))
  exact ((Equiv.Set.sumCompl (↑S : Set (Fin k))).symm.trans (Equiv.sumCongr e₁ e₂)).trans
    (Equiv.Set.sumCompl (↑T : Set (Fin k)))

private theorem perm_mem {k : Nat} (S T : Finset (Fin k)) (h : S.card=T.card) (i : Fin k) :
    permBetween S T h i ∈ T ↔ i ∈ S := by
  classical
  unfold permBetween
  by_cases hi : i ∈ S
  · rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem (show i ∈ (↑S : Set (Fin k)) from hi)]
    simp only [Equiv.sumCongr_apply,Sum.map_inl,Equiv.Set.sumCompl_apply_inl]
    exact iff_of_true (Finset.equivOfCardEq h ⟨i,hi⟩).property hi
  · rw [Equiv.trans_apply,Equiv.trans_apply,
        Equiv.Set.sumCompl_symm_apply_of_notMem (show i ∉ (↑S : Set (Fin k)) from hi)]
    simp only [Equiv.sumCongr_apply,Sum.map_inr,Equiv.Set.sumCompl_apply_inr]
    have hr := (((coeCompl S).symm.trans ((Finset.equivOfCardEq
      (by rw [Finset.card_compl,Finset.card_compl,h] : (Sᶜ).card=(Tᶜ).card)).trans (coeCompl T))) ⟨i,hi⟩).property
    exact iff_of_false hr hi

private abbrev Param (k : Nat) := Equiv.Perm (Fin k) × (Fin k → Fin 3)

private def takePoint {k : Nat} (j : Nat) (u : Param k) : Pair k := chainPair u.1 u.2 j

private theorem baseValue (a b : Bool) (q : Fin 3) (h : ¬ (a && b) = true) :
    (decide (q=1)=a ∧ decide (q=2)=b) ↔ q = (if a then 1 else if b then 2 else 0 : Fin 3) := by
  revert a b q
  decide +kernel

private noncomputable def sameFiber {k j : Nat} (x y : Pair k) (h : weightOf x = weightOf y) :
    {u : Param k // takePoint j u = x} ≃ {u : Param k // takePoint j u = y} := by
  classical
  let S := (wordData x).1
  let T := (wordData y).1
  let e := permBetween S T h
  let E (i : Fin k) : Equiv.Perm (Fin 3) :=
    if hi : i ∈ S then Equiv.refl _ else
      Equiv.swap ((wordData x).2 ⟨i,Finset.mem_compl.mpr hi⟩)
        ((wordData y).2 ⟨e i,Finset.mem_compl.mpr (fun hh => hi ((perm_mem S T h i).mp hh))⟩)
  let τ : Param k ≃ Param k :=
    ⟨fun u => (u.1.trans e,fun i => E (e.symm i) (u.2 (e.symm i))),
      fun u => (u.1.trans e.symm,fun i => (E i).symm (u.2 (e i))),
      fun u => Prod.ext (by simp [Equiv.trans_assoc]) (by funext i; simp),
      fun u => Prod.ext (by simp [Equiv.trans_assoc]) (by funext i; simp)⟩
  have hswap (i : Fin k) (hi : i ∉ S) :
      E i ((wordData x).2 ⟨i,Finset.mem_compl.mpr hi⟩) =
        (wordData y).2 ⟨e i,Finset.mem_compl.mpr (fun hh => hi ((perm_mem S T h i).mp hh))⟩ := by
    simp [E,hi]
  have he1 (u : Param k) (i : Fin k) :
      ((τ u).1.symm (e i)).val = (u.1.symm i).val := by simp [τ]
  have he2 (u : Param k) (i : Fin k) : (τ u).2 (e i) = E i (u.2 i) := by simp [τ]
  have some_if (i : Fin k) (hi : i ∉ S) (u : Param k) (hp : ¬ (u.1.symm i).val < j) :
      ((takePoint j u).1 i = x.1 i ∧ (takePoint j u).2 i = x.2 i) ↔
        u.2 i = (wordData x).2 ⟨i,Finset.mem_compl.mpr hi⟩ := by
    have hn : ¬ hit x i = true := fun hh => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    change (decide ((u.1.symm i).val < j ∨ u.2 i = 1) = x.1 i ∧
      decide ((u.1.symm i).val < j ∨ u.2 i = 2) = x.2 i) ↔ _
    simpa only [hp,false_or,wordData] using baseValue (x.1 i) (x.2 i) (u.2 i) hn
  have other_if (i : Fin k) (hi : i ∉ S) (u : Param k) (hp : ¬ (u.1.symm i).val < j) :
      ((takePoint j (τ u)).1 (e i) = y.1 (e i) ∧ (takePoint j (τ u)).2 (e i) = y.2 (e i)) ↔
        (τ u).2 (e i) = (wordData y).2 ⟨e i,Finset.mem_compl.mpr (fun hh => hi ((perm_mem S T h i).mp hh))⟩ := by
    have hn : ¬ hit y (e i) = true := fun hh =>
      hi ((perm_mem S T h i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    change (decide (((τ u).1.symm (e i)).val < j ∨ (τ u).2 (e i) = 1) = y.1 (e i) ∧
      decide (((τ u).1.symm (e i)).val < j ∨ (τ u).2 (e i) = 2) = y.2 (e i)) ↔ _
    rw [he1]
    simpa only [hp,false_or,wordData] using baseValue (y.1 (e i)) (y.2 (e i)) ((τ u).2 (e i)) hn
  have pairEq (u : Param k) (v : Pair k) :
      takePoint j u = v ↔ ∀ i, (takePoint j u).1 i = v.1 i ∧ (takePoint j u).2 i = v.2 i := by
    constructor
    · rintro rfl i; simp
    · exact fun hh => Prod.ext (funext fun i => (hh i).1) (funext fun i => (hh i).2)
  have per (u : Param k) (i : Fin k) :
      ((takePoint j u).1 i = x.1 i ∧ (takePoint j u).2 i = x.2 i) ↔
      ((takePoint j (τ u)).1 (e i) = y.1 (e i) ∧ (takePoint j (τ u)).2 (e i) = y.2 (e i)) := by
    by_cases hi : i ∈ S
    · have hx : x.1 i=true ∧ x.2 i=true := by
        exact Bool.and_eq_true_iff.mp (Finset.mem_filter.mp hi).2
      have hy : y.1 (e i)=true ∧ y.2 (e i)=true := by
        exact Bool.and_eq_true_iff.mp (Finset.mem_filter.mp ((perm_mem S T h i).mpr hi)).2
      have hh₁ : (takePoint j u).1 i = true ∧ (takePoint j u).2 i = true ↔ (u.1.symm i).val < j := by
        rw [← Bool.and_eq_true_iff]
        change hit (chainPair u.1 u.2 j) i = true ↔ _
        rw [chain_hit,decide_eq_true_eq]
      have hh₂ : (takePoint j (τ u)).1 (e i) = true ∧ (takePoint j (τ u)).2 (e i) = true ↔
          ((τ u).1.symm (e i)).val < j := by
        have h' := chain_hit (τ u).1 (τ u).2 j (e i)
        rw [← Bool.and_eq_true_iff]
        change hit (chainPair (τ u).1 (τ u).2 j) (e i) = true ↔ _
        rw [h',decide_eq_true_eq]
      rw [hx.1,hx.2,hy.1,hy.2,hh₁,hh₂,he1]
    · by_cases hp : (u.1.symm i).val < j
      · have hl : ¬ ((takePoint j u).1 i = x.1 i ∧ (takePoint j u).2 i = x.2 i) := by
          intro he
          have hv := chain_hit u.1 u.2 j i
          rw [decide_eq_true hp] at hv
          change (takePoint j u).1 i && (takePoint j u).2 i = true at hv
          rw [he.1,he.2] at hv
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
        have hr : ¬ ((takePoint j (τ u)).1 (e i) = y.1 (e i) ∧ (takePoint j (τ u)).2 (e i) = y.2 (e i)) := by
          intro he
          have hv := chain_hit (τ u).1 (τ u).2 j (e i)
          rw [he1,decide_eq_true hp] at hv
          change (takePoint j (τ u)).1 (e i) && (takePoint j (τ u)).2 (e i) = true at hv
          rw [he.1,he.2] at hv
          exact hi ((perm_mem S T h i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
        exact iff_of_false hl hr
      · rw [some_if i hi u hp,other_if i hi u hp,he2,← hswap i hi]
        exact (E i).injective.eq_iff.symm
  exact τ.subtypeEquiv (fun u => by
    rw [pairEq,pairEq]
    exact ⟨fun h i => by
      have hp := (per u (e.symm i)).mp (h _)
      simpa using hp,fun h i => (per u i).mpr (h _)⟩)

private theorem rank_le {k : Nat} (x : Pair k) : weightOf x≤k := card_finset_fin_le _

private noncomputable def splitRank (k : Nat) :
    Pair k ≃ (j : Fin (k+1)) × {p : Pair k // weightOf p = j.val} :=
  ⟨fun p => ⟨⟨weightOf p, Nat.lt_succ_of_le (rank_le p)⟩,⟨p,rfl⟩⟩,
    fun p => p.2.val,fun _ => rfl,fun ⟨j,p⟩ => by
      apply Sigma.ext (Fin.ext p.property)
      have helper (i j' : Fin (k+1)) (e : i=j') (u : {p : Pair k // weightOf p = i.val})
          (v : {p : Pair k // weightOf p = j'.val}) (hv : u.val = v.val) : HEq u v := by
        subst j'
        exact heq_of_eq (Subtype.ext hv)
      exact helper _ _ (Fin.ext p.property) _ _ rfl⟩

private theorem sum_ranks (k : Nat) (loss : Pair k→ℕ) :
    (∑ j : Fin (k+1), ∑ p : {p : Pair k // weightOf p = j.val}, loss p.val)=∑ p : Pair k,loss p := by
  classical
  let H : ((j : Fin (k+1)) × {p : Pair k // weightOf p = j.val}) → Nat := fun p => loss p.2.val
  calc
    _ = ∑ p,H p := (Fintype.sum_sigma H).symm
    _ = _ := Fintype.sum_equiv (splitRank k).symm _ _ (fun _ => rfl)

private theorem average_chain (k : Nat) (loss : Pair k → Nat) :
    ∃ u : Param k,
      (∑ j : Fin (k+1), mass k j.val * loss (takePoint j.val u)) ≤ ∑ p : Pair k, loss p := by
  classical
  let P := Param k
  let L (u : P) := ∑ j : Fin (k+1), mass k j.val * loss (takePoint j.val u)
  have fiber (j : Fin (k+1)) :
      (∑ u : P, mass k j.val * loss (takePoint j.val u)) =
        Fintype.card P * ∑ p : {p : Pair k // weightOf p = j.val}, loss p.val := by
    let γ : P → {p : Pair k // weightOf p = j.val} := fun u =>
      ⟨takePoint j.val u,chain_rank _ _ _ (by have := j.isLt; omega)⟩
    let p₀ := γ (Equiv.refl _,fun _ => 0)
    let N := Fintype.card {u : P // γ u = p₀}
    have hN (p : {p : Pair k // weightOf p = j.val}) :
        (Finset.univ.filter (fun u : P => γ u = p)).card = N := by
      let E (p : {p : Pair k // weightOf p = j.val}) :
          {u : P // γ u = p} ≃ {u : P // takePoint j.val u = p.val} :=
        Equiv.subtypeEquivRight fun u => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
      have hcard := Fintype.card_congr ((E p).trans ((sameFiber p.val p₀.val
        (p.property.trans p₀.property.symm)).trans (E p₀).symm))
      simpa [N,Fintype.card_subtype] using hcard
    have hU : Fintype.card P = Fintype.card {p : Pair k // weightOf p = j.val}*N := by
      have hq := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset P)
        (Finset.univ : Finset {p : Pair k // weightOf p = j.val}) γ
      simpa [hN] using hq.symm
    calc
      (∑ u : P, mass k j.val * loss (takePoint j.val u)) =
          ∑ p : {p : Pair k // weightOf p = j.val}, ∑ u ∈ Finset.univ.filter (fun u : P => γ u = p),
            mass k j.val * loss p.val := (Finset.sum_fiberwise' _ γ (fun p => mass k j.val * loss p.val)).symm
      _ = _ := by
        simp only [Finset.sum_const,Nat.nsmul_eq_mul,hN]
        rw [hU,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [←countRank,Nat.card_eq_fintype_card]
        ring
  have total : (∑ u : P, L u) = Fintype.card P * ∑ p : Pair k, loss p := by
    unfold L
    rw [Finset.sum_comm]
    simp only [fiber,← Finset.mul_sum,sum_ranks]
  by_contra! h
  have g := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset P))
    (Finset.univ_nonempty_iff.mpr ⟨Equiv.refl _,fun _ => 0⟩) (fun u _ => h u)
  rw [total] at g
  simpa using g

private theorem rank_aggregate (k : ℕ) (w : ℕ→ℕ) :
    (∑ p : Pair k,w (weightOf p))=∑ j∈Finset.range (k+1),mass k j*w j := by
  classical
  rw [←sum_ranks k (fun p => w (weightOf p)),←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have he (p : {p : Pair k // weightOf p = j.val}) : w (weightOf p.val)=w j.val := by rw [p.property]
  simp only [he,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ]
  rw [←Nat.card_eq_fintype_card,countRank]

private def Good (n : Nat) (G : List Gate) : Prop := Basis G ∧ ReadsBack n ⟨G,0⟩

private theorem good_nil (n : Nat) : Good n [] := by
  constructor <;> simp [Basis,FanInTwo,ReadsBack]

private theorem good_app {n : Nat} {G H : List Gate} (hG : Good n G)
    (hH : Good (n+G.length) H) : Good n (G++H) := by
  obtain ⟨hb,hr⟩ := hG
  obtain ⟨hb',hr'⟩ := hH
  constructor
  · intro g hg
    exact (List.mem_append.mp hg).elim (hb g) (hb' g)
  · intro j hj i hi
    change j < (G++H).length at hj
    change i ∈ ((G++H).getD j ⟨.or,[]⟩).inputs at hi
    by_cases hj' : j < G.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact hr j hj' i hi
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
      simp only [List.length_append] at hj
      have h := hr' (j-G.length) (show j-G.length < H.length by omega) i hi
      omega

private theorem good_gate {n : Nat} {g : Gate} (hg : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hl : g.inputs.length ≤ 2) (hr : ∀ i ∈ g.inputs, i < n) : Good n [g] := by
  constructor
  · intro g' hg'
    have he : g'=g := List.mem_singleton.mp hg'
    subst g'
    exact ⟨by rcases hg with h|h|h <;> simp [h],hl⟩
  · intro j hj i hi
    change j<1 at hj
    have hj' : j=0 := by omega
    subst j
    simpa using hr i hi

private def Step (n : Nat) (G H : List Gate) (a b : Nat) : Prop :=
  ∃ T : List Gate, H=G++T ∧ Good (n+G.length) T ∧ T.length≤a ∧ Negs T≤b

private theorem step_nil (n : Nat) (G : List Gate) : Step n G G 0 0 :=
  ⟨[],by simp,good_nil _,by simp,le_rfl⟩

private theorem step_le {n a b A B : Nat} {G H : List Gate} (h : Step n G H a b)
    (ha : a≤A) (hb : b≤B) : Step n G H A B := by
  obtain ⟨T,rfl,ht,hl,hn⟩ := h
  exact ⟨T,rfl,ht,hl.trans ha,hn.trans hb⟩

private theorem step_app {n a b a' b' : Nat} {G H J : List Gate}
    (h : Step n G H a b) (h' : Step n H J a' b') : Step n G J (a+a') (b+b') := by
  obtain ⟨T,rfl,ht,hl,hn⟩ := h
  obtain ⟨U,rfl,hu,hl',hn'⟩ := h'
  have he : n+(G++T).length = n+G.length+T.length := by simp [Nat.add_assoc]
  rw [he] at hu
  exact ⟨T++U,by simp [List.append_assoc],good_app ht hu,
    by simpa using Nat.add_le_add hl hl',by rw [neg_append]; exact Nat.add_le_add hn hn'⟩

private theorem step_prefix {n a b : Nat} {G H : List Gate} (h : Step n G H a b) : G <+: H := by
  obtain ⟨T,rfl,_,_,_⟩ := h
  exact ⟨T,rfl⟩

private def Has {X : Type} (I : X → List Bool) (n : Nat) (G : List Gate) (f : X → Bool) : Prop :=
  ∃ i < n+G.length, ∀ x, (values G (I x)).getD i false = f x

private theorem has_prefix {X : Type} {I : X → List Bool} {n : Nat} {G H : List Gate} {f : X → Bool}
    (hI : ∀ x, (I x).length=n) (h : G <+: H) (hf : Has I n G f) : Has I n H f := by
  obtain ⟨T,rfl⟩ := h
  obtain ⟨i,hi,hs⟩ := hf
  refine ⟨i,by simp only [List.length_append]; omega,fun x => ?_⟩
  rw [old _ _ _ _ (by simpa only [hI] using hi),hs]

private theorem has_eq {X : Type} {I : X → List Bool} {n : Nat} {G : List Gate} {f g : X → Bool}
    (hf : Has I n G f) (he : ∀ x, f x=g x) : Has I n G g := (funext he) ▸ hf

private theorem mapHas {X : Type} (I : X → List Bool) (n : Nat) (G : List Gate) (L : List (X → Bool))
    (h : ∀ f ∈ L, Has I n G f) :
    ∃ T : List Nat, T.length=L.length ∧ (∀ i ∈ T, i < n+G.length) ∧
      ∀ x, T.map (fun i => (values G (I x)).getD i false) = L.map (fun f => f x) := by
  induction L with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl⟩
  | cons f L ih =>
    obtain ⟨i,hi,hs⟩ := h f List.mem_cons_self
    obtain ⟨T,ht,hb,hd⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    refine ⟨i::T,by simp [ht],?_,fun x => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact hi
      · exact hb j h
    · simp only [List.map_cons,hs x,hd x]

private theorem addGate {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    (G : List Gate) (op : GateOp) (hop : op = .and ∨ op = .or ∨ op = .not)
    (L : List (X → Bool)) (hl : L.length ≤ 2) (hL : ∀ f ∈ L, Has I n G f) :
    ∃ H, Step n G H 1 (Negs [⟨op,[]⟩]) ∧
      Has I n H (fun x => op.eval (L.map (fun f => f x))) := by
  obtain ⟨T,ht,hw,hs⟩ := mapHas I n G L hL
  let g : Gate := ⟨op,T⟩
  have hg := good_gate (g := g) hop (ht ▸ hl : T.length ≤ 2) hw
  refine ⟨G++[g], ⟨[g],rfl,hg,le_rfl,?_⟩, ⟨n+G.length,by simp,fun x => ?_⟩⟩
  · classical
    rw [neg_single,neg_single]
  · nth_rw 1 [← hI x]
    rw [fresh]
    change op.eval (T.map (fun i => (values G (I x)).getD i false)) = _
    rw [hs]

private theorem addAnd {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    {G : List Gate} {A B : X → Bool} (hA : Has I n G A) (hB : Has I n G B) :
    ∃ H, Step n G H 1 0 ∧ Has I n H (fun x => A x && B x) := by
  simpa [GateOp.eval,Negs,PEqualNP.NotBracket.notCount] using addGate hI G .and (Or.inl rfl) [A,B] (by simp)
    (by intro f hf; simp at hf; rcases hf with rfl|rfl <;> assumption)

private theorem addOr {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    {G : List Gate} {A B : X → Bool} (hA : Has I n G A) (hB : Has I n G B) :
    ∃ H, Step n G H 1 0 ∧ Has I n H (fun x => A x || B x) := by
  simpa [GateOp.eval,Negs,PEqualNP.NotBracket.notCount] using addGate hI G .or (Or.inr (Or.inl rfl)) [A,B] (by simp)
    (by intro f hf; simp at hf; rcases hf with rfl|rfl <;> assumption)

private theorem addNot {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    {G : List Gate} {A : X → Bool} (hA : Has I n G A) :
    ∃ H, Step n G H 1 1 ∧ Has I n H (fun x => !(A x)) := by
  simpa [GateOp.eval,Negs,PEqualNP.NotBracket.notCount] using addGate hI G .not (Or.inr (Or.inr rfl)) [A] (by simp)
    (by intro f hf; have h := List.mem_singleton.mp hf; subst f; exact hA)

private theorem addConstants {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    (G : List Gate) :
    ∃ H, Step n G H 2 0 ∧ Has I n H (fun _ => false) ∧ Has I n H (fun _ => true) := by
  obtain ⟨H,h,h₀⟩ := addGate hI G .or (Or.inr (Or.inl rfl)) [] (by simp) (by simp)
  obtain ⟨J,j,h₁⟩ := addGate hI H .and (Or.inl rfl) [] (by simp) (by simp)
  have e₀ : Step n G H 1 0 := h
  have e₁ : Step n H J 1 0 := j
  exact ⟨J,step_app e₀ e₁,has_prefix hI (step_prefix e₁) h₀,h₁⟩

private theorem addCombo {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    {G : List Gate} {A B D : X → Bool} (hA : Has I n G A) (hB : Has I n G B)
    (hD : Has I n G D) :
    ∃ H, Step n G H 2 0 ∧ Has I n H (fun x => (A x && B x) || D x) := by
  obtain ⟨H,h,hAB⟩ := addAnd hI hA hB
  obtain ⟨J,j,hABD⟩ := addOr hI hAB (has_prefix hI (step_prefix h) hD)
  exact ⟨J,step_app h j,hABD⟩

private theorem addSelect {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    {G : List Gate} {C A B : X → Bool} (hC : Has I n G C) (hNC : Has I n G (fun x => !(C x)))
    (hA : Has I n G A) (hB : Has I n G B) :
    ∃ H, Step n G H 3 0 ∧ Has I n H (fun x => if C x then A x else B x) := by
  obtain ⟨H,h,hCA⟩ := addAnd hI hC hA
  obtain ⟨J,j,hCAB⟩ := addCombo hI (has_prefix hI (step_prefix h) hNC)
    (has_prefix hI (step_prefix h) hB) hCA
  refine ⟨J,step_app h j,has_eq hCAB ?_⟩
  intro x
  cases hc : C x <;> simp [hc]

private theorem addMany {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    (G : List Gate) (p c : Nat) (F : Nat → X → Bool)
    (h : ∀ i < p, ∀ H : List Gate, G <+: H → ∃ J, Step n H J c 0 ∧ Has I n J (F i)) :
    ∃ H, Step n G H (c*p) 0 ∧ ∀ i < p, Has I n H (F i) := by
  induction p with
  | zero => exact ⟨G,by simpa using step_nil n G,by simp⟩
  | succ p ih =>
    obtain ⟨H,hH,hP⟩ := ih (fun i hi => h i (Nat.lt.step hi))
    obtain ⟨J,hJ,hp⟩ := h p (Nat.lt_succ_self p) H (step_prefix hH)
    refine ⟨J,by simpa [Nat.mul_succ] using step_app hH hJ,fun i hi => ?_⟩
    by_cases he : i=p
    · simpa [he] using hp
    · exact has_prefix hI (step_prefix hJ) (hP i (by omega))

private def rankPrefix {k : Nat} (t : Nat) (p : Pair k) : Nat :=
  (Finset.univ.filter (fun i : Fin k => i.val < t ∧ hit p i=true)).card

private theorem rankPrefix_succ {k : Nat} (t : Fin k) (p : Pair k) :
    rankPrefix (t.val+1) p = rankPrefix t.val p + (hit p t).toNat := by
  let S := Finset.univ.filter (fun i : Fin k => i.val < t.val ∧ hit p i=true)
  have hn : t ∉ S := by simp [S]
  have he : Finset.univ.filter (fun i : Fin k => i.val < t.val+1 ∧ hit p i=true) =
      if hit p t then insert t S else S := by
    ext i
    by_cases he : i=t
    · subst i; cases hv : hit p t <;> simp [S,hv]
    · have ht : i ≤ t ↔ i < t := ⟨fun h => lt_of_le_of_ne h he,le_of_lt⟩
      cases hh : hit p t <;> simp [S,he,ht,hh]
  change (Finset.univ.filter _).card = S.card + _
  rw [he]
  cases hv : hit p t <;> simp [hv,Finset.card_insert_of_notMem hn]

private theorem level_step (a i : Nat) (b : Bool) :
    (b && decide (i≤a) || decide (i+1≤a)) = decide (i+1≤a+b.toNat) := by
  cases b
  · simp [Bool.toNat]
  · have he : i+1≤a+1 ↔ i≤a := by omega
    by_cases ha : i≤a
    · simp [Bool.toNat,he,ha]
    · have hb : ¬i+1≤a := by omega
      simp [Bool.toNat,he,ha,hb]

private theorem rank_nets (k : Nat) :
    ∃ G, Step (2*k) [] G (2+k+2*k*k) 0 ∧
      Has input (2*k) G (fun (_ : Pair k) => false) ∧ Has input (2*k) G (fun (_ : Pair k) => true) ∧
      ∀ i : Nat, 0 < i → i ≤ k → Has input (2*k) G (fun p : Pair k => decide (i≤weightOf p)) := by
  have hi : ∀ p : Pair k, (input p).length=2*k := inp_length
  obtain ⟨G,hG,hF,hT⟩ := addConstants hi []
  let Q (i : Nat) (p : Pair k) := if h : i < k then hit p ⟨i,h⟩ else false
  obtain ⟨H,hH,hQ⟩ : ∃ H, Step (2*k) G H (1*k) 0 ∧ ∀ i < k, Has input (2*k) H (Q i) := by
    apply addMany hi G k 1 Q
    intro i h J hJ
    let j : Fin k := ⟨i,h⟩
    have hL : Has input (2*k) [] (fun p : Pair k => p.1 j) :=
      ⟨i,by simp; omega,fun p => inValue_left p j⟩
    have hR : Has input (2*k) [] (fun p : Pair k => p.2 j) :=
      ⟨k+i,by simp; omega,fun p => inValue_right p j⟩
    have hp : [] <+: J := ⟨J,rfl⟩
    obtain ⟨U,hU,hV⟩ := addAnd hi (has_prefix hi hp hL) (has_prefix hi hp hR)
    exact ⟨U,hU,has_eq hV (fun p => by simp [Q,h,hit,j])⟩
  have hlevels (t : Nat) (ht : t≤k) :
      ∃ J, Step (2*k) H J (2*k*t) 0 ∧
        ∀ i : Nat, 0 < i → i ≤ k → Has input (2*k) J (fun p : Pair k => decide (i≤rankPrefix t p)) := by
    induction t with
    | zero =>
      refine ⟨H,by simpa using step_nil (2*k) H,fun i h₁ _ => ?_⟩
      exact has_eq (has_prefix hi (step_prefix hH) hF) (fun p => by
        simp [rankPrefix,Nat.ne_of_gt h₁])
    | succ t ih =>
      obtain ⟨J,hJ,hP⟩ := ih (by omega)
      have ht' : t < k := by omega
      let j : Fin k := ⟨t,ht'⟩
      have hr : Has input (2*k) J (fun p : Pair k => hit p j) :=
        has_eq (has_prefix hi (step_prefix hJ) (hQ t ht')) (fun p => by simp [Q,ht',j])
      let F (i : Nat) (p : Pair k) := decide (i+1≤rankPrefix (t+1) p)
      have hu (i : Nat) (h : i < k) (U : List Gate) (hU : J <+: U) :
          ∃ V, Step (2*k) U V 2 0 ∧ Has input (2*k) V (F i) := by
        have hp : Has input (2*k) J (fun p : Pair k => decide (i≤rankPrefix t p)) := by
          by_cases hz : i=0
          · exact has_eq (has_prefix hi ((step_prefix hH).trans (step_prefix hJ)) hT) (fun p => by simp [hz])
          · exact hP i (by omega) (by omega)
        obtain ⟨V,hV,hV'⟩ := addCombo hi (has_prefix hi hU hr) (has_prefix hi hU hp)
          (has_prefix hi hU (hP (i+1) (by omega) (by omega)))
        refine ⟨V,hV,has_eq hV' (fun p => ?_)⟩
        have hS : rankPrefix (t+1) p = rankPrefix t p + (hit p j).toNat := rankPrefix_succ j p
        simp only [F,hS,level_step]
      obtain ⟨V,hV,hW⟩ := addMany hi J k 2 F hu
      refine ⟨V,?_,fun i h₁ h₂ => ?_⟩
      · simpa [Nat.mul_succ] using step_app hJ hV
      · simpa only [F,show i-1+1=i by omega] using hW (i-1) (by omega)
  obtain ⟨J,hJ,hB⟩ := hlevels k le_rfl
  have hZH := step_app hG hH
  have hZJ : Step (2*k) [] J (2+k+2*k*k) 0 := by
    simpa using step_app hZH hJ
  have hGJ := (step_prefix hH).trans (step_prefix hJ)
  refine ⟨J,hZJ,has_prefix hi hGJ hF,has_prefix hi hGJ hT,fun i hp hq => ?_⟩
  refine has_eq (hB i hp hq) (fun p => ?_)
  have he : rankPrefix k p = weightOf p := by simp [rankPrefix,weightOf,Fin.isLt]
  rw [he]

private theorem folded (m i q : Nat) :
    (decide (i≤q) && !(decide (m≤q)) || decide (m+i≤q)) =
      decide (i ≤ if m≤q then q-m else q) := by
  by_cases h : m≤q
  · simp [h]; omega
  · have hn : ¬ m+i≤q := by omega
    simp [h,hn]

private theorem decodeZero {X : Type} {I : X → List Bool} {n b : Nat} {G : List Gate} {q : X → Nat}
    (hq : ∀ x,q x ≤ 0) (hF : Has I n G (fun _ => false)) (hT : Has I n G (fun _ => true)) :
    ∃ H, Step n G H (10*0) b ∧ Has I n H (fun x => oddBit (q x)) ∧
      Has I n H (fun x => !(oddBit (q x))) := by
  have he (x : X) : q x=0 := Nat.eq_zero_of_le_zero (hq x)
  exact ⟨G,step_le (step_nil n G) (by omega) (Nat.zero_le _),
    has_eq hF (fun x => by simp [he,oddBit]),has_eq hT (fun x => by simp [he,oddBit])⟩

private theorem decodeRank {X : Type} {I : X → List Bool} {n : Nat} (hI : ∀ x, (I x).length=n)
    (b p : Nat) (G : List Gate) (q : X → Nat) (hB : p < 2^b) (hq : ∀ x, q x≤p)
    (hF : Has I n G (fun _ => false)) (hT : Has I n G (fun _ => true))
    (hLev : ∀ i : Nat, 0 < i → i ≤ p → Has I n G (fun x => decide (i≤q x))) :
    ∃ H, Step n G H (10*p) b ∧ Has I n H (fun x => oddBit (q x)) ∧
      Has I n H (fun x => !(oddBit (q x))) := by
  induction b generalizing p G q with
  | zero =>
    have hp : p=0 := by simpa using hB
    subst p
    exact decodeZero hq hF hT
  | succ b ih =>
    by_cases hp : p=0
    · subst p; exact decodeZero hq hF hT
    let m := (p+1)/2
    let r := p-m
    have hm : 0 < m ∧ m ≤ p := by dsimp [m]; omega
    have hhalf : m ≤ r+1 ∧ 2*r≤p := by dsimp [r,m]; omega
    have hr : r < 2^b := by rw [pow_succ] at hB; omega
    let C : X → Bool := fun x => decide (m≤q x)
    let q' : X → Nat := fun x => if m≤q x then q x-m else q x
    have hq' (x : X) : q' x ≤ r := by
      have := hq x
      unfold q'
      dsimp [r] at *
      split <;> omega
    have hC : Has I n G C := hLev m hm.1 hm.2
    obtain ⟨H,hH,hNC⟩ := addNot hI hC
    let F (i : Nat) (x : X) := decide (i+1≤q' x)
    have hf (i : Nat) (hi : i < r) (U : List Gate) (hU : H <+: U) :
        ∃ V, Step n U V 2 0 ∧ Has I n V (F i) := by
      have hGU := (step_prefix hH).trans hU
      obtain ⟨V,hV,hv⟩ := addCombo hI
        (has_prefix hI hGU (hLev (i+1) (by omega) (by dsimp [r] at hi; omega)))
        (has_prefix hI hU hNC)
        (has_prefix hI hGU (hLev (m+(i+1)) (by omega) (by dsimp [r] at hi; omega)))
      exact ⟨V,hV,has_eq hv (fun x => folded m (i+1) (q x))⟩
    obtain ⟨J,hJ,hW⟩ := addMany hI H r 2 F hf
    have hGJ := (step_prefix hH).trans (step_prefix hJ)
    have hLift (i : Nat) (h₁ : 0 < i) (h₂ : i ≤ r) : Has I n J (fun x => decide (i≤q' x)) := by
      simpa only [F,show i-1+1=i by omega] using hW (i-1) (by omega)
    obtain ⟨K,hK,hP,hQ⟩ := ih r J q' hr hq' (has_prefix hI hGJ hF)
      (has_prefix hI hGJ hT) hLift
    let A (x : X) := if oddBit m then !(oddBit (q' x)) else oddBit (q' x)
    let B (x : X) := if oddBit m then oddBit (q' x) else !(oddBit (q' x))
    have hA : Has I n K A := by
      cases e : oddBit m
      · simpa [A,e] using hP
      · simpa [A,e] using hQ
    have hB' : Has I n K B := by
      cases e : oddBit m
      · simpa [B,e] using hQ
      · simpa [B,e] using hP
    have hCJ := has_prefix hI (hGJ.trans (step_prefix hK)) hC
    have hC' := has_prefix hI ((step_prefix hJ).trans (step_prefix hK)) hNC
    obtain ⟨U,hU,hu⟩ := addSelect hI hCJ hC' hA hP
    have hKU := step_prefix hU
    obtain ⟨V,hV,hv⟩ := addSelect hI (has_prefix hI hKU hCJ) (has_prefix hI hKU hC')
      (has_prefix hI hKU hB') (has_prefix hI hKU hQ)
    have key (x : X) : (if C x then A x else oddBit (q' x)) = oddBit (q x) := by
      by_cases h : m≤q x
      · have he : q' x + m=q x := by dsimp [q']; rw [if_pos h]; omega
        simpa only [C,decide_eq_true h,if_true,A,he] using (odd_add (q' x) m).symm
      · simp [C,A,q',h]
    refine ⟨V,?_,has_eq (has_prefix hI (step_prefix hV) hu) key, has_eq hv (fun x => ?_)⟩
    · have total := step_app (step_app (step_app (step_app hH hJ) hK) hU) hV
      apply step_le total
      · have e : 2*r≤p := hhalf.2
        omega
      · omega
    · have h := congrArg Bool.not (key x)
      cases hc : C x <;> cases ho : oddBit m <;> simpa [hc,ho,A,B] using h

private def legal (k b : ℕ) (C : Circuit) (u v : ℕ) :=
  FanInTwo C ∧ ReadsBack (2*k) C ∧ PEqualNP.NotBracket.notCount C≤b ∧
    u < 2*k+C.size ∧ v < 2*k+C.size

private def taps {k : ℕ} (G : List Gate) (u v : ℕ) (p : Pair k) : Bool × Bool :=
  let W := values G (input p)
  (W.getD u false,W.getD v false)

private def wanted (j : ℕ) : Bool × Bool := (oddBit j, !(oddBit j))
private def accepts {k : ℕ} (G : List Gate) (u v : ℕ) (p : Pair k) : Bool :=
  decide (taps G u v p=wanted (weightOf p))
private theorem accepts_iff {k : ℕ} (G : List Gate) (u v : ℕ) (p : Pair k) :
    accepts G u v p=true ↔ taps G u v p=wanted (weightOf p) := Iff.of_eq decide_eq_true_eq
private def lost (b : Bool) : ℕ := if b then 0 else 1
private def correctCnt (k : ℕ) (G : List Gate) (u v : ℕ) : ℕ :=
  ∑ p : Pair k,(accepts G u v p).toNat
private def lossCnt (k : ℕ) (G : List Gate) (u v : ℕ) : ℕ :=
  ∑ p : Pair k,lost (accepts G u v p)

private theorem card_pair (k : ℕ) : Fintype.card (Pair k)=4^k := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,←mul_pow]
  rfl

private theorem correct_loss (k : ℕ) (G : List Gate) (u v : ℕ) :
    correctCnt k G u v+lossCnt k G u v=4^k := by
  unfold correctCnt lossCnt
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ _p : Pair k,(1:ℕ) := Finset.sum_congr rfl (fun p _ => by
      cases accepts G u v p <;> decide)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one,card_pair]
      rfl

private theorem signed_loss (k : ℕ) (g : ℕ→Bool) :
    (∑ j∈Finset.range (k+1),(mass k j:ℤ)*signs g j)+
      2*(((∑ j∈Finset.range (k+1),mass k j*lost (g j)):ℕ):ℤ)=((4^k:ℕ):ℤ) := by
  have h : ((4^k:ℕ):ℤ)=∑ j∈Finset.range (k+1),(mass k j:ℤ) := by
    exact_mod_cast (mass_total k).symm
  rw [h,Nat.cast_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hj : g j <;> simp [Nat.cast_mul,signs,lost,hj] <;> ring

private def radius (k b : ℕ) := min (2^b) (k+1)

private theorem r_pos (k b : ℕ) : 0 < radius k b := lt_min (by positivity) (by omega)
private theorem r_le (k b : ℕ) : radius k b≤k+1 := min_le_right _ _
private theorem r_pow (k b : ℕ) : radius k b≤2^b := min_le_left _ _

private theorem match_neighbours (w z : List Bool) (u v : ℕ) (b : Bool)
    (hu : w.getD u false=b) (hv : w.getD v false= !b)
    (hu' : z.getD u false= !b) (hv' : z.getD v false=b) :
    ¬lw w z := by
  intro h
  have h₁ := h u
  have h₂ := h v
  rw [hu,hu'] at h₁
  rw [hv,hv'] at h₂
  cases b
  · exact (by decide : ¬(true:Bool) ≤ false) h₂
  · exact (by decide : ¬(true:Bool) ≤ false) h₁

private theorem upper_bound (k b : ℕ) (G : List Gate) (u v : ℕ) (hG : Basis G) (hB : Negs G≤b) :
    2*correctCnt k G u v ≤ 4^k+height k (radius k b) := by
  classical
  obtain ⟨a,ha⟩ := average_chain k (fun p => lost (accepts G u v p))
  let x (j : ℕ) := input (takePoint j a)
  let ws (j : ℕ) := values G (x j)
  letI : DecidablePred (fun j => ¬lw (ws j) (ws (j+1))) := fun _ => Classical.propDecidable _
  let D := boundary k (fun j => ¬lw (ws j) (ws (j+1)))
  let g (j : ℕ) := accepts G u v (takePoint j a)
  have he : D.card+1≤2^b := (circuit_bound G k x hG (by simp [x,inp_length])
    (fun i _ => chain_mono a.1 a.2 i)).trans (Nat.pow_le_pow_right (by omega) hB)
  have he' : D.card≤k := by
    have h := Finset.card_le_card (Finset.filter_subset _ (Finset.range k) :
      D⊆Finset.range k)
    rw [Finset.card_range] at h
    exact h
  have hN : D.card+1≤radius k b := le_min he (Nat.add_le_add_right he' 1)
  have hAdj (j : ℕ) (hj : j < k) : signs g j+signs g (j+1) ≤ (if j∈D then 2 else 0) := by
    by_cases hh : j∈D
    · rw [if_pos hh]
      linarith [(signs_bound g j).2,(signs_bound g (j+1)).2]
    · rw [if_neg hh]
      have hn : ¬(g j=true ∧ g (j+1)=true) := by
        rintro ⟨h₁,h₂⟩
        have h₁' : taps G u v (takePoint j a)=wanted j := by
          have h : taps G u v (takePoint j a)=wanted (weightOf (takePoint j a)) :=
            (accepts_iff _ _ _ _).mp h₁
          have hh : weightOf (takePoint j a)=j := chain_rank a.1 a.2 j hj.le
          rwa [hh] at h
        have h₂' : taps G u v (takePoint (j+1) a)=wanted (j+1) := by
          have h : taps G u v (takePoint (j+1) a)=wanted (weightOf (takePoint (j+1) a)) :=
            (accepts_iff _ _ _ _).mp h₂
          have hh : weightOf (takePoint (j+1) a)=j+1 := chain_rank a.1 a.2 _ (by omega)
          rwa [hh] at h
        have h₁u : (ws j).getD u false=oddBit j := congrArg Prod.fst h₁'
        have h₁v : (ws j).getD v false= !(oddBit j) := congrArg Prod.snd h₁'
        have h₂u : (ws (j+1)).getD u false= !(oddBit j) := by
          have h := congrArg Prod.fst h₂'
          change (ws (j+1)).getD u false=oddBit (j+1) at h
          rwa [odd_next] at h
        have h₂v : (ws (j+1)).getD v false=oddBit j := by
          simp only [wanted,odd_next,Bool.not_not] at h₂'
          exact congrArg Prod.snd h₂'
        exact hh (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,match_neighbours _ _ _ _ _ h₁u h₁v h₂u h₂v⟩)
      cases h₁ : g j <;> cases h₂ : g (j+1) <;> simp [signs,h₁,h₂] at hn ⊢
  have hScore := score_bound k (radius k b) (r_pos k b) (r_le k b) (signs g)
    (fun j => (signs_bound _ _).2) D hN hAdj
  have hAvg : (∑ j∈Finset.range (k+1),mass k j*lost (g j))≤lossCnt k G u v := by
    rw [←Fin.sum_univ_eq_sum_range (fun j => mass k j*lost (g j)) (k+1)]
    exact ha
  have m := signed_loss k g
  have hA : (((∑ j∈Finset.range (k+1),mass k j*lost (g j)):ℕ):ℤ)≤(lossCnt k G u v:ℤ) := by exact_mod_cast hAvg
  have hSum : (correctCnt k G u v:ℤ)+(lossCnt k G u v:ℤ)=((4^k:ℕ):ℤ) := by exact_mod_cast correct_loss k G u v
  have hResult : 2*(correctCnt k G u v:ℤ)≤((4^k:ℕ):ℤ)+(height k (radius k b):ℤ) := by linarith
  exact_mod_cast hResult

private theorem render (k b a m : ℕ) (hm : a+m≤k) (hb : m < 2^b) :
    ∃ C u v, legal k b C u v ∧ C.size≤8*(k+1)^2 ∧
      ∀ p : Pair k, taps C.gates u v p=wanted (clip a m (weightOf p)) := by
  have hi : ∀ p : Pair k,(input p).length=2*k := inp_length
  obtain ⟨G,hG,hF,hT,hLev⟩ := rank_nets k
  let q (p : Pair k) := min (weightOf p-a) m
  have hQ (p : Pair k) : q p ≤ m := min_le_right _ _
  have hL (i : ℕ) (hi1 : 0 < i) (hi2 : i ≤ m) :
      Has input (2*k) G (fun p => decide (i≤q p)) := by
    apply has_eq (hLev (a+i) (by omega) (by omega))
    intro p
    have he : a+i≤weightOf p ↔ i≤q p := by
      unfold q
      rw [le_min_iff]
      omega
    simp [he]
  obtain ⟨H,hH,hP,hN⟩ := decodeRank hi b m G q hb hQ hF hT hL
  obtain ⟨J,hJ,hGood,hlen,hn⟩ := step_app hG hH
  simp only [List.nil_append,List.length_nil,Nat.add_zero,Nat.zero_add] at hJ hGood hn
  have hSize : H.length≤8*(k+1)^2 := by
    rw [hJ]
    have hM := Nat.mul_le_mul_left 10 (show m≤k by omega)
    nlinarith
  have hodd (p : Pair k) : oddBit (clip a m (weightOf p)) =
      if oddBit a then !(oddBit (q p)) else oddBit (q p) := by
    simpa only [clip,q,Nat.add_comm a] using odd_add (q p) a
  have hPos : Has input (2*k) H (fun p : Pair k => oddBit (clip a m (weightOf p))) := by
    cases h : oddBit a
    · exact has_eq hP (fun p => by simp [hodd,h])
    · exact has_eq hN (fun p => by simp [hodd,h])
  have hNeg : Has input (2*k) H (fun p : Pair k => !(oddBit (clip a m (weightOf p)))) := by
    cases h : oddBit a
    · exact has_eq hN (fun p => by simp [hodd,h])
    · exact has_eq hP (fun p => by simp [hodd,h])
  obtain ⟨u,hu,hU⟩ := hPos
  obtain ⟨v,hv,hV⟩ := hNeg
  have hg : Good (2*k) H := hJ.symm ▸ hGood
  exact ⟨⟨H,0⟩,u,v,⟨hg.1,hg.2,hJ.symm ▸ hn,hu,hv⟩,hSize,fun p => Prod.ext (hU p) (hV p)⟩

private theorem accept_clip {k : ℕ} {G : List Gate} {u v a m : ℕ}
    (h : ∀ p : Pair k,taps G u v p=wanted (clip a m (weightOf p))) (p : Pair k) :
    accepts G u v p=agrees a m (weightOf p) := by
  unfold accepts agrees
  rw [h]
  have hh (i j : ℕ) : wanted i=wanted j ↔ oddBit i=oddBit j := by
    constructor
    · exact congrArg Prod.fst
    · intro he
      exact Prod.ext he (congrArg Bool.not he)
  simp only [hh]

private theorem approx (k b : ℕ) :
    ∃ C u v, legal k b C u v ∧ C.size≤8*(k+1)^2 ∧
      4^k+height k (radius k b)≤2*correctCnt k C.gates u v+2*peak k := by
  let r := radius k b
  have hpos : 0 < r := r_pos k b
  have hp : r≤2^b := r_pow k b
  obtain ⟨a,ha,hmax⟩ := height_witness k r (r_le k b)
  obtain ⟨C,u,v,hC,hsize,hEval⟩ := render k b a (r-1) (by omega) (by omega)
  have hL : lossCnt k C.gates u v=
      ∑ j∈Finset.range (k+1),mass k j*lost (agrees a (r-1) j) := by
    have h := rank_aggregate k (fun j => lost (agrees a (r-1) j))
    simpa only [lossCnt,accept_clip hEval] using h
  have hS := clip_score hpos ha
  have hT := signed_loss k (agrees a (r-1))
  rw [←hL] at hT
  have hSum : (correctCnt k C.gates u v:ℤ)+(lossCnt k C.gates u v:ℤ)=((4^k:ℕ):ℤ) := by exact_mod_cast correct_loss k C.gates u v
  have hR : ((4^k:ℕ):ℤ)+(height k r:ℤ)≤2*(correctCnt k C.gates u v:ℤ)+2*(peak k:ℤ) := by
    rw [hmax]
    linarith
  exact ⟨C,u,v,hC,hsize,by exact_mod_cast hR⟩

private theorem exact_bound (k b : ℕ) :
    (∃ C u v, legal k b C u v ∧ correctCnt k C.gates u v=4^k) ↔ k+1≤2^b := by
  constructor
  · rintro ⟨C,u,v,hC,h⟩
    by_contra hb
    have hR : radius k b < k+1 := (r_pow k b).trans_lt (lt_of_not_ge hb)
    have hh := upper_bound k b C.gates u v hC.1 hC.2.2.1
    rw [h] at hh
    have hD := height_short hR
    omega
  · intro hb
    obtain ⟨C,u,v,hC,hS,hEval⟩ := render k b 0 k (by omega) (by omega)
    have hh (p : Pair k) : accepts C.gates u v p=true := by
      have h := clip_mid (a:=0) (m:=k) (j:=weightOf p) (Nat.zero_le _) (by simpa using rank_le p)
      unfold accepts
      rw [hEval,h]
      simp
    refine ⟨C,u,v,hC,?_⟩
    simp only [correctCnt,hh]
    change (∑ _p : Pair k,(1:ℕ))=4^k
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one,card_pair]
    rfl

private noncomputable def statementGood (k : ℕ) (C : Circuit) (u v : ℕ) : ℕ :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.sum (fun x : Address k => (Finset.univ.filter (fun y : Address k =>
    let z := decide (((Finset.univ.filter (fun i : Fin k => x i=true ∧ y i=true)).card % 2)=1)
    let ws := C.wires (List.ofFn x++List.ofFn y)
    ws.getD u false=z ∧ ws.getD v false= !z)).card)

private noncomputable def sourceBit {k : ℕ} (x y : Address k) : Bool :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  decide (((Finset.univ.filter (fun i : Fin k => x i=true ∧ y i=true)).card % 2)=1)

private theorem source_eq {k : ℕ} (x y : Address k) :
    sourceBit x y=oddBit (weightOf (x,y)) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have hr : ((Finset.univ : Finset (Fin k)).filter (fun i => x i=true ∧ y i=true)).card=weightOf (x,y) := by
    unfold weightOf
    congr 1
    ext i
    simp [hit]
  unfold sourceBit oddBit
  by_cases h : weightOf (x,y)%2=1 <;> simp [hr,h]

private theorem good_bridge (k : ℕ) (C : Circuit) (u v : ℕ) :
    statementGood k C u v=correctCnt k C.gates u v := by
  classical
  unfold correctCnt
  rw [Fintype.sum_prod_type]
  unfold statementGood
  apply Finset.sum_congr (by ext; simp)
  intro x _
  rw [Finset.card_filter]
  apply Finset.sum_congr (by ext; simp)
  intro y _
  dsimp only
  change @ite ℕ ((C.wires (List.ofFn x++List.ofFn y)).getD u false=sourceBit x y ∧
      (C.wires (List.ofFn x++List.ofFn y)).getD v false= !(sourceBit x y)) (Classical.propDecidable _) 1 0 =
      (accepts C.gates u v (x,y)).toNat
  rw [source_eq]
  have he : ((C.wires (List.ofFn x++List.ofFn y)).getD u false=oddBit (weightOf (x,y)) ∧
      (C.wires (List.ofFn x++List.ofFn y)).getD v false= !(oddBit (weightOf (x,y)))) ↔
      taps C.gates u v (x,y)=wanted (weightOf (x,y)) := by
    exact ⟨fun h => Prod.ext h.1 h.2,
      fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  by_cases h : taps C.gates u v (x,y)=wanted (weightOf (x,y))
  · rw [if_pos (he.mpr h),(accepts_iff _ _ _ _).mpr h]
    rfl
  · have hB : accepts C.gates u v (x,y)=false := by
      cases hh : accepts C.gates u v (x,y)
      · rfl
      · exact (h ((accepts_iff _ _ _ _).mp hh)).elim
    rw [if_neg (fun hh => h (he.mp hh)),hB]
    rfl

end PEqualNP.Outside.L_lib_2176_aux

theorem PEqualNP.Outside.L_lib_2176 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b : Nat,
  let V := Fin k → Bool
  let D := 4^k
  let R := min (2^b) (k+1)
  let mass := fun j : Nat => (k.choose j)*3^(k-j)
  let peak := (Finset.range (k+1)).sup mass
  let window := fun a : Nat => (Finset.range R).sum (fun j => mass (a+j))
  let H := (Finset.range (k+2-R)).sup window
  let legal := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k) C ∧
    PEqualNP.NotBracket.notCount C ≤ b ∧ u < 2*k+C.size ∧ v < 2*k+C.size
  let good := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (u v : Nat) =>
    Finset.univ.sum (fun x : V => (Finset.univ.filter (fun y : V =>
      let z := decide (((Finset.univ.filter (fun i : Fin k => x i = true ∧ y i = true)).card % 2) = 1)
      let ws := C.wires (List.ofFn x ++ List.ofFn y)
      ws.getD u false = z ∧ ws.getD v false = !z)).card)
  (∀ C u v, legal C u v → 2*good C u v ≤ D+H) ∧
  (∃ C u v, legal C u v ∧ C.size ≤ 8*(k+1)^2 ∧ D+H ≤ 2*good C u v+2*peak) ∧
  ((∃ C u v, legal C u v ∧ good C u v = D) ↔ k+1 ≤ 2^b) := by
  dsimp only
  intro k b
  let R := L_lib_2176_aux.radius k b
  let H := L_lib_2176_aux.height k R
  let g := L_lib_2176_aux.statementGood k
  let L := L_lib_2176_aux.legal k b
  change (∀ C u v,L C u v → 2*g C u v≤4^k+H) ∧
    (∃ C u v,L C u v ∧ C.size≤8*(k+1)^2 ∧ 4^k+H≤2*g C u v+2*L_lib_2176_aux.peak k) ∧
    ((∃ C u v,L C u v ∧ g C u v=4^k) ↔ k+1≤2^b)
  have hg C u v : g C u v=L_lib_2176_aux.correctCnt k C.gates u v := L_lib_2176_aux.good_bridge k C u v
  simp only [hg]
  exact ⟨fun C u v h => L_lib_2176_aux.upper_bound k b C.gates u v h.1 h.2.2.1,
    L_lib_2176_aux.approx k b,L_lib_2176_aux.exact_bound k b⟩
