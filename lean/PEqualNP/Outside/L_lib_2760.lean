import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2760_aux

theorem sum_over_embedding {α β R : Type} [Fintype α] [Fintype β] [AddCommMonoid R]
    (f : α ↪ β) (g : β → R) (hg : ∀ x ∉ Set.range f, g x=0) :
    (∑ x : β, g x) = ∑ i : α, g (f i) := by
  classical
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply hg
  intro he
  obtain ⟨i,rfl⟩ := he
  exact hx (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem same_univ {α : Type} (a b : Fintype α) : @Finset.univ α a=@Finset.univ α b :=
  Finset.ext (fun x => ⟨fun _ => @Finset.mem_univ α b x,fun _ => @Finset.mem_univ α a x⟩)

theorem int_decoder {α : Type} [Fintype α] (r : Nat) (A : Fin r → α → ℤ) :
    ∃ D E : Fin r → α → ℤ, ∀ i x,
      (∑ j, D j x * ∑ y, E j y * A i y) = A i x := by
  classical
  let L := Submodule.span ℤ (Set.range A)
  let sn := L.smithNormalForm (Pi.basisFun ℤ α)
  let n := sn.1
  let B := sn.2.bM
  let S := sn.2.f
  have hn : n≤r := by
    have hF : Module.finrank ℤ L = n := by
      rw [Module.finrank_eq_card_basis sn.2.bN,Fintype.card_fin]
    have hC : Module.finrank ℤ L ≤ Fintype.card (Fin r) := finrank_range_le_card (R:=ℤ) A
    rwa [hF,Fintype.card_fin] at hC
  let D (j : Fin r) (x : α) := if h : j.val<n then B (S ⟨j.val,h⟩) x else 0
  let E (j : Fin r) (y : α) := if h : j.val<n then B.repr (Pi.single y 1) (S ⟨j.val,h⟩) else 0
  have hCoords (m : α → ℤ) (k : α) :
      (∑ y : α, B.repr (Pi.single y 1) k * m y)=B.repr m k := by
    have hM : (∑ y : α, m y • Pi.single y (1 : ℤ)) = m := by
      ext x
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    have hh := congrArg (B.coord k) hM
    simpa only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply,mul_comm] using hh
  refine ⟨D,E,fun i x => ?_⟩
  rw [sum_over_embedding (Fin.castLEEmb hn) _ (fun j hj => ?_)]
  · have hRep := congrArg (fun f : α → ℤ => f x) (B.sum_repr (A i))
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hRep
    have hZ (j : α) (hj : j∉Set.range S) : B.repr (A i) j=0 :=
      sn.2.repr_eq_zero_of_notMem_range ⟨A i,Submodule.subset_span ⟨i,rfl⟩⟩ hj
    rw [sum_over_embedding S _ (fun j hj => by
      change B.repr (A i) j * B j x=0
      rw [hZ j hj,zero_mul])] at hRep
    calc
      _ = ∑ j : Fin n, B (S j) x * B.repr (A i) (S j) := by
        apply Finset.sum_congr rfl
        intro j _
        have hj : ((Fin.castLEEmb hn) j).val < n := j.isLt
        have he : (⟨((Fin.castLEEmb hn) j).val,hj⟩ : Fin n)=j := Fin.ext rfl
        simp only [D,E,dite_eq_left hj,he,hCoords]
      _ = _ := by simpa only [mul_comm] using hRep
  · have hN : ¬ j.val < n := fun hh => hj ⟨⟨j.val,hh⟩,Fin.ext rfl⟩
    simp [D,hN]

theorem mod_decoder {α : Type} [Fintype α] (M r : Nat) (A : Fin r → α → Nat) :
    ∃ D E : Fin r → α → ZMod M, ∀ i x,
      (∑ j, D j x * ∑ y, E j y * (A i y : ZMod M)) = (A i x : ZMod M) := by
  obtain ⟨D,E,h⟩ := int_decoder r (fun i x => (A i x : ℤ))
  refine ⟨fun b x => (D b x : ZMod M),fun b x => (E b x : ZMod M),fun i x => ?_⟩
  have hh := congrArg (Int.castRingHom (ZMod M)) (h i x)
  simp only [map_sum,map_mul] at hh
  change (∑ j, (D j x : ZMod M) * ∑ y, (E j y : ZMod M)*((A i y : ℤ) : ZMod M)) =
    ((A i x : ℤ) : ZMod M) at hh
  simpa only [Int.cast_natCast] using hh

abbrev Bits (k : Nat) := Finset (Fin k)
abbrev Node (t : Nat) := Fin (t+1)
abbrev States {t : Nat} (slots : Node t → Nat) := (i : Node t) → Fin (slots i)

def patch {k : Nat} (K X Y : Bits k) : Bits k := (X∩K) ∪ (Y\K)

theorem patch_in {k : Nat} {K X Y : Bits k} {j : Fin k} (hj : j∈K) :
    j∈patch K X Y ↔ j∈X := by simp [patch,hj]

theorem patch_out {k : Nat} {K X Y : Bits k} {j : Fin k} (hj : j∉K) :
    j∈patch K X Y ↔ j∈Y := by simp [patch,hj]

theorem patch_self {k : Nat} (K X : Bits k) : patch K X X=X := by
  ext j
  by_cases h : j∈K
  · exact patch_in h
  · exact patch_out h

theorem patch_trunc {k : Nat} (K X Y : Bits k) : patch K (X∩K) Y=patch K X Y := by
  simp [patch,Finset.inter_assoc]

theorem projection {k M r : Nat} (K : Bits k) (F : Bits k → ZMod M) (A C : Fin r → Bits k → Nat)
    (h : ∀ X Y, F (patch K X Y)=∑ b, (A b X : ZMod M)*(C b Y : ZMod M)) :
    ∃ D E : Fin r → Bits k → ZMod M,
      (∀ b X Y, (∀ j∈K, j∈X ↔ j∈Y) → D b X=D b Y) ∧
      ∀ X, F X=∑ b, D b X * ∑ Y, E b Y * F (patch K Y X) := by
  classical
  obtain ⟨D,E,hD⟩ := mod_decoder M r A
  let Dm : Matrix (Bits k) (Fin r) (ZMod M) := fun X b => D b X
  let Em : Matrix (Fin r) (Bits k) (ZMod M) := E
  let Am : Matrix (Bits k) (Fin r) (ZMod M) := fun X b => A b X
  let Cm : Matrix (Fin r) (Bits k) (ZMod M) := fun b Y => C b Y
  let Fm : Matrix (Bits k) (Bits k) (ZMod M) := fun X Y => F (patch K X Y)
  have h₁ : Dm*(Em*Am)=Am := by
    ext X b
    exact hD b X
  have h₂ : Am*Cm=Fm := by
    ext X Y
    exact (h X Y).symm
  have hP : Dm*(Em*Fm)=Fm := by
    rw [← h₂,← Matrix.mul_assoc Em,← Matrix.mul_assoc Dm,h₁]
  refine ⟨fun b X => D b (X∩K),E,?_,fun X => ?_⟩
  · intro b X Y hXY
    apply congrArg (D b)
    apply Finset.ext
    intro j
    rw [Finset.mem_inter,Finset.mem_inter]
    exact ⟨fun ⟨hX,hK⟩ => ⟨(hXY j hK).mp hX,hK⟩,fun ⟨hY,hK⟩ => ⟨(hXY j hK).mpr hY,hK⟩⟩
  · have hh := congrArg (fun A : Matrix (Bits k) (Bits k) (ZMod M) => A (X∩K) X) hP
    change (∑ b, D b (X∩K)*∑ Y, E b Y*F (patch K Y X))=F (patch K (X∩K) X) at hh
    rw [patch_trunc,patch_self] at hh
    exact hh.symm

structure Tree (t : Nat) where
  par : Node t → Node t
  root : par 0=0
  shrinks : ∀ i, i≠0 → par i < i

def Anc {t : Nat} (T : Tree t) (a v : Node t) := ∃ n : Nat, (T.par^[n]) v=a

theorem anc_self {t : Nat} (T : Tree t) (v : Node t) : Anc T v v := ⟨0,rfl⟩

theorem anc_next {t : Nat} {T : Tree t} {a v : Node t} (h : Anc T a (T.par v)) :
    Anc T a v := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,by rw [Function.iterate_succ_apply,hn]⟩

theorem anc_tail {t : Nat} {T : Tree t} {a v : Node t} (h : Anc T a v) (hv : v≠a) :
    Anc T a (T.par v) := by
  obtain ⟨n,hn⟩ := h
  cases n with
  | zero => exact (hv hn).elim
  | succ n =>
    refine ⟨n,?_⟩
    rwa [Function.iterate_succ_apply] at hn

theorem anc_le {t : Nat} {T : Tree t} {a v : Node t} (h : Anc T a v) : a.val≤v.val := by
  have hPar (u : Node t) : (T.par u).val≤u.val := by
    by_cases hu : u=0
    · subst u; rw [T.root]
    · exact (T.shrinks u hu).le
  have hIter (n : Nat) (u : Node t) : ((T.par^[n]) u).val≤u.val := by
    induction n generalizing u with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact (ih _).trans (hPar u)
  obtain ⟨n,rfl⟩ := h
  exact hIter n v

noncomputable def below {k t : Nat} (T : Tree t) (home : Fin k → Node t) (i : Node t) : Bits k :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun j => Anc T i (home j))

theorem mem_below {k t : Nat} (T : Tree t) (home : Fin k → Node t) (i : Node t) (j : Fin k) :
    j∈below T home i ↔ Anc T i (home j) := by simp [below]

def owner {t : Nat} (T : Tree t) (K : Nat) (v : Node t) : Node t :=
  if h : v.val ≤ K then v else owner T K (T.par v)
termination_by v.val
decreasing_by
  apply T.shrinks
  intro he
  subst v
  exact h (Nat.zero_le _)

theorem owner_here {t : Nat} (T : Tree t) {K : Nat} {v : Node t} (h : v.val≤K) :
    owner T K v=v := by
  rw [owner]
  split
  · rfl
  · rename_i h'
    exact (h' h).elim

theorem owner_par {t : Nat} (T : Tree t) {K : Nat} {v : Node t} (h : K<v.val) :
    owner T K v=owner T K (T.par v) := by
  rw [owner]
  split
  · rename_i h'
    exact ((not_le_of_gt h) h').elim
  · rfl

theorem owner_bound {t : Nat} (T : Tree t) (K : Nat) (v : Node t) : (owner T K v).val≤K := by
  have hh (d : Nat) (u : Node t) (he : u.val=d) : (owner T K u).val≤K := by
    induction d using Nat.strong_induction_on generalizing u with
    | ind d ih =>
      by_cases h : u.val≤K
      · rwa [owner_here T h]
      · have hn : u≠0 := by intro he; subst u; exact h (Nat.zero_le _)
        have hlt : (T.par u).val<d := he ▸ T.shrinks _ hn
        rw [owner_par T (Nat.lt_of_not_ge h)]
        exact ih _ hlt _ rfl
  exact hh v.val v rfl

theorem owner_zero {t : Nat} (T : Tree t) (v : Node t) : owner T 0 v=0 :=
  Fin.ext (Nat.eq_zero_of_le_zero (owner_bound T 0 v))

theorem owner_change {t : Nat} (T : Tree t) {K : Nat} (i : Node t) (hi : i.val=K+1) (u : Node t) :
    (Anc T i u → owner T K u=T.par i ∧ owner T (K+1) u=i) ∧
    (¬Anc T i u → owner T (K+1) u=owner T K u) := by
  have hh (d : Nat) (u : Node t) (hd : u.val=d) :
      (Anc T i u → owner T K u=T.par i ∧ owner T (K+1) u=i) ∧
      (¬Anc T i u → owner T (K+1) u=owner T K u) := by
    induction d using Nat.strong_induction_on generalizing u with
    | ind d ih =>
      by_cases h : u.val≤K
      · refine ⟨fun hx => False.elim ?_,fun _ => ?_⟩
        · have := anc_le hx; omega
        · rw [owner_here T h,owner_here T (h.trans (Nat.le_succ _))]
      · by_cases hEq : u.val=K+1
        · have he : u=i := Fin.ext (hEq.trans hi.symm)
          subst u
          have hNe : i≠0 := by
            intro he
            have hv : i.val=0 := congrArg Fin.val he
            omega
          have hL : (T.par i).val≤K := by have hf : (T.par i).val < i.val := T.shrinks i hNe; omega
          refine ⟨fun _ => ?_,fun hn => (hn (anc_self T i)).elim⟩
          rw [owner_par T (show K < i.val by omega),owner_here T hL,owner_here T (show i.val≤K+1 by omega)]
          exact ⟨rfl,rfl⟩
        · have hNe : u≠0 := by intro he; subst u; exact h (Nat.zero_le _)
          have hUi : u≠i := fun he => hEq ((congrArg Fin.val he).trans hi)
          have hL : (T.par u).val<d := hd ▸ T.shrinks u hNe
          have hH := ih _ hL _ rfl
          rw [owner_par T (by omega : K<u.val),owner_par T (by omega : K+1<u.val)]
          exact ⟨fun ha => hH.1 (anc_tail ha hUi),fun ha => hH.2 (fun hc => ha (anc_next hc))⟩
  exact hh u.val u rfl

def zslot {t : Nat} {slots : Node t → Nat} (hs : ∀ i, 0<slots i) : States slots :=
  fun i => ⟨0,hs i⟩

noncomputable def active {t : Nat} {slots : Node t → Nat} (hs : ∀ i, 0<slots i) (K : Nat) :
    Finset (States slots) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun s => ∀ i : Node t, K < i.val → s i=zslot hs i)

theorem active_mem {t : Nat} {slots : Node t → Nat} (hs : ∀ i, 0<slots i) (K : Nat) (s : States slots) :
    s∈active hs K ↔ ∀ i : Node t, K < i.val → s i=zslot hs i := by simp [active]

def processed (t K : Nat) : Finset (Node t) := Finset.univ.filter fun i => i.val≤K

theorem processed_mem {t K : Nat} (i : Node t) : i∈processed t K ↔ i.val≤K := by simp [processed]

theorem processed_insert {t K : Nat} (i : Node t) (hi : i.val=K+1) :
    processed t (K+1)=insert i (processed t K) := by
  ext j
  simp only [processed_mem,Finset.mem_insert,Fin.ext_iff,hi]
  omega

theorem active_add {t K : Nat} {slots : Node t → Nat} (hs : ∀ i, 0<slots i)
    (i : Node t) (hi : i.val=K+1) (R : Type) [AddCommMonoid R] (f : States slots → R) :
    (∑ s ∈ active hs (K+1), f s) = ∑ b : Fin (slots i), ∑ s ∈ active hs K, f (Function.update s i b) := by
  classical
  let up (z : Fin (slots i) × ↥(active hs K)) : active hs (K+1) :=
    ⟨Function.update z.2.val i z.1,(active_mem hs _ _).mpr (fun j hj => by
      have hne : j≠i := by intro h; rw [h,hi] at hj; omega
      rw [Function.update_of_ne hne]
      exact (active_mem hs _ _).mp z.2.property j (by omega))⟩
  let down (s : active hs (K+1)) : Fin (slots i) × ↥(active hs K) :=
    (s.val i,⟨Function.update s.val i (zslot hs i),(active_mem hs _ _).mpr (fun j hj => by
      by_cases h : j=i
      · subst j; exact Function.update_self _ _ _
      · have hN : j.val≠i.val := fun he => h (Fin.ext he)
        rw [Function.update_of_ne h]
        exact (active_mem hs _ _).mp s.property j (by omega))⟩)
  have hl : Function.LeftInverse down up := by
    rintro ⟨b,s⟩
    apply Prod.ext
    · exact Function.update_self _ _ _
    · apply Subtype.ext
      funext j
      change Function.update (Function.update s.val i b) i (zslot hs i) j=s.val j
      by_cases he : j=i
      · subst j
        rw [Function.update_self]
        exact ((active_mem hs _ _).mp s.property i (by omega)).symm
      · rw [Function.update_of_ne he,Function.update_of_ne he]
  have hr : Function.RightInverse down up := by
    intro s
    apply Subtype.ext
    funext j
    change Function.update (Function.update s.val i (zslot hs i)) i (s.val i) j=s.val j
    by_cases he : j=i
    · subst j; exact Function.update_self _ _ _
    · rw [Function.update_of_ne he,Function.update_of_ne he]
  let e : Fin (slots i) × ↥(active hs K) ≃ ↥(active hs (K+1)) := ⟨up,down,hl,hr⟩
  have hh := Fintype.sum_equiv e
    (fun z => f (Function.update (z.2.val) i z.1)) (fun z => f z.val) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at hh
  exact (Finset.sum_coe_sort (active hs (K+1)) f).symm.trans
    (hh.symm.trans (Finset.sum_congr rfl (fun b _ =>
      Finset.sum_coe_sort (active hs K) (fun s => f (Function.update s i b)))))

def Incident {t : Nat} (T : Tree t) (i e : Node t) := e≠0 ∧ (i=e ∨ T.par e=i)

def LocalAt {k t : Nat} {R : Type} {slots : Node t → Nat} (T : Tree t) (home : Fin k → Node t)
    (K : Nat) (U : Node t → Bits k → States slots → R) :=
  ∀ i, i.val≤K → ∀ X Y s v,
    (∀ j, owner T K (home j)=i → (j∈X ↔ j∈Y)) →
    (∀ e, e.val≤K → Incident T i e → s e=v e) → U i X s=U i Y v

noncomputable def eval_prefix {k t : Nat} {R : Type} [CommSemiring R]
    {slots : Node t → Nat} (hs : ∀ i, 0<slots i) (K : Nat)
    (U : Node t → Bits k → States slots → R) (X : Bits k) :=
  ∑ s ∈ active hs K, ∏ i ∈ processed t K, U i X s

def IsProjector {k : Nat} {R : Type} [CommSemiring R] {r : Nat}
    (K : Bits k) (F : Bits k → R) (D E : Fin r → Bits k → R) :=
  (∀ b X Y, (∀ j∈K, j∈X ↔ j∈Y) → D b X=D b Y) ∧
  ∀ X, F X=∑ b, D b X * ∑ Y, E b Y * F (patch K Y X)

theorem extend_prefix {k t K : Nat} {R : Type} [CommSemiring R]
    {slots : Node t → Nat} (hs : ∀ i, 0<slots i)
    (T : Tree t) (home : Fin k → Node t) (F : Bits k → R)
    (U : Node t → Bits k → States slots → R)
    (hLocal : LocalAt T home K U) (hRun : ∀ X, eval_prefix hs K U X=F X)
    (i : Node t) (hi : i.val=K+1) (D E : Fin (slots i) → Bits k → R)
    (hProj : IsProjector (below T home i) F D E) :
    ∃ V : Node t → Bits k → States slots → R,
      LocalAt T home (K+1) V ∧ ∀ X, eval_prefix hs (K+1) V X=F X := by
  classical
  let q := T.par i
  let L := below T home i
  have hi₀ : i≠0 := by
    intro he
    have hv : i.val=0 := congrArg Fin.val he
    omega
  have hqi : q≠i := (T.shrinks i hi₀).ne
  have hq : q.val≤K := by have h : q.val < i.val := T.shrinks i hi₀; omega
  have hiK : i∉processed t K := fun h => by have := (processed_mem _).mp h; omega
  have hqK : q∈processed t K := (processed_mem _).mpr hq
  let V (j : Node t) (X : Bits k) (s : States slots) : R :=
    if j=i then D (s i) X
    else if j=q then ∑ Y, E (s i) Y * U j (patch L Y X) s
    else U j X s
  have hIn (j : Fin k) (hj : j∈L) :
      owner T K (home j)=q ∧ owner T (K+1) (home j)=i :=
    (owner_change T i hi (home j)).1 ((mem_below _ _ _ _).mp hj)
  have hOut (j : Fin k) (hj : j∉L) :
      owner T (K+1) (home j)=owner T K (home j) :=
    (owner_change T i hi (home j)).2 (fun h => hj ((mem_below _ _ _ _).mpr h))
  refine ⟨V,?_,?_⟩
  · intro a hA X Y s v hXY hSV
    by_cases h : a=i
    · subst a
      have hS := hSV i (by omega) ⟨hi₀,Or.inl rfl⟩
      simp only [V,ite_eq_left rfl,hS]
      exact hProj.1 _ _ _ (fun j hj => hXY j (hIn j hj).2)
    · by_cases ha : a=q
      · subst a
        have hS := hSV i (by omega) ⟨hi₀,Or.inr rfl⟩
        simp only [V,ite_eq_right hqi,ite_eq_left rfl,hS,ite_true]
        apply Finset.sum_congr rfl
        intro Z _
        congr 1
        apply hLocal q hq
        · intro j hj
          by_cases hJ : j∈L
          · exact (patch_in hJ).trans (patch_in hJ).symm
          · exact (patch_out hJ).trans ((hXY j ((hOut j hJ).trans hj)).trans (patch_out hJ).symm)
        · exact fun e he hh => hSV e (by omega) hh
      · have hne : a.val≠i.val := fun he => h (Fin.ext he)
        have hA₀ : a.val≤K := by omega
        simp only [V,ite_eq_right h,ite_eq_right ha]
        apply hLocal a hA₀
        · intro j hj
          have hn : j∉L := fun he => ha (hj.symm.trans (hIn j he).1)
          exact hXY j ((hOut j hn).trans hj)
        · exact fun e he hh => hSV e (by omega) hh
  · intro X
    let P := (processed t K).erase q
    have hi' (a : Node t) (ha : a∈processed t K) : a≠i := fun h => hiK (h ▸ ha)
    have update_ok (a : Node t) (ha : a∈processed t K) (Y : Bits k) (s : States slots) (b : Fin (slots i)) :
        U a Y (Function.update s i b)=U a Y s := by
      apply hLocal a ((processed_mem _).mp ha)
      · exact fun _ _ => Iff.rfl
      · intro e he _
        have hh : e≠i := hi' e ((processed_mem _).mpr he)
        rw [Function.update_of_ne hh]
    have patch_ok (a : Node t) (ha : a∈P) (Y : Bits k) (s : States slots) :
        U a (patch L Y X) s=U a X s := by
      apply hLocal a ((processed_mem _).mp (Finset.mem_of_mem_erase ha))
      · intro j hj
        exact patch_out (fun h => (Finset.mem_erase.mp ha).1 (hj.symm.trans (hIn j h).1))
      · exact fun _ _ _ => rfl
    have hProd (b : Fin (slots i)) (s : States slots) :
        (∏ a ∈ processed t (K+1), V a X (Function.update s i b)) =
        ∑ Y, D b X * E b Y * ∏ a ∈ processed t K, U a (patch L Y X) s := by
      let W := ∏ a ∈ P, U a X s
      have hOld (Y : Bits k) : (∏ a ∈ processed t K, U a (patch L Y X) s)=U q (patch L Y X) s*W := by
        rw [← Finset.mul_prod_erase _ _ hqK]
        apply congrArg (U q (patch L Y X) s * ·)
        exact Finset.prod_congr rfl (fun a ha => patch_ok a ha _ _)
      have hVi : V i X (Function.update s i b)=D b X := by simp [V]
      have hVq : V q X (Function.update s i b)=∑ Y, E b Y * U q (patch L Y X) s := by
        simp only [V,ite_eq_right hqi,ite_eq_left rfl,Function.update_self,ite_true]
        exact Finset.sum_congr rfl (fun Y _ => congrArg (E b Y * ·) (update_ok _ hqK _ _ _))
      have hVP (a : Node t) (ha : a∈P) : V a X (Function.update s i b)=U a X s := by
        have hP := Finset.mem_erase.mp ha
        simp only [V,ite_eq_right (hi' a hP.2),ite_eq_right hP.1]
        exact update_ok a hP.2 X s b
      rw [processed_insert i hi,Finset.prod_insert hiK,hVi,← Finset.mul_prod_erase _ _ hqK,hVq]
      have hE : (∏ a ∈ P, V a X (Function.update s i b))=W := Finset.prod_congr rfl hVP
      rw [hE,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun Y _ => by rw [hOld]; ring)
    unfold eval_prefix
    rw [active_add hs i hi]
    calc
      _ = ∑ b : Fin (slots i), ∑ s ∈ active hs K, ∑ Y, D b X * E b Y * ∏ a ∈ processed t K, U a (patch L Y X) s :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun s _ => hProd b s))
      _ = ∑ b : Fin (slots i), D b X * ∑ Y, E b Y * eval_prefix hs K U (patch L Y X) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
        simp only [eval_prefix,Finset.mul_sum,mul_assoc]
      _ = _ := by simp only [hRun]; exact (hProj.2 X).symm

theorem assemble {k t : Nat} {R : Type} [CommSemiring R] {slots : Node t → Nat}
    (hs : ∀ i, 0<slots i) (hs₀ : slots 0=1) (T : Tree t) (home : Fin k → Node t) (F : Bits k → R)
    (hP : ∀ i≠0, ∃ D E : Fin (slots i) → Bits k → R, IsProjector (below T home i) F D E) :
    ∃ U : Node t → Bits k → States slots → R,
      (∀ i X Y s v, (∀ j, home j=i → (j∈X ↔ j∈Y)) →
        (∀ e, Incident T i e → s e=v e) → U i X s=U i Y v) ∧
      ∀ X, F X=∑ s : States slots, ∏ i : Node t, U i X s := by
  have build (K : Nat) (hK : K≤t) :
      ∃ U : Node t → Bits k → States slots → R,
        LocalAt T home K U ∧ ∀ X, eval_prefix hs K U X=F X := by
    induction K with
    | zero =>
      refine ⟨fun _ X _ => F X,?_,?_⟩
      · intro i hi X Y s v hXY _
        have hi' : i=0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
        have h : X=Y := Finset.ext (fun j => hXY j ((owner_zero T _).trans hi'.symm))
        rw [h]
      · have hP₀ : processed t 0={0} := by
          ext i
          simp only [processed_mem,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero,Nat.le_zero]
        have hA : active hs 0={zslot hs} := by
          ext s
          rw [active_mem,Finset.mem_singleton]
          constructor
          · intro hh
            funext i
            by_cases hi : i=0
            · subst i
              apply Fin.ext
              have he := (s 0).isLt
              change (s 0).val=0
              omega
            · exact hh i (by
                by_contra! he
                exact hi (Fin.ext (Nat.eq_zero_of_le_zero he)))
          · rintro rfl
            exact fun _ _ => rfl
        intro X
        rw [eval_prefix,hP₀,hA,Finset.sum_singleton,Finset.prod_singleton]
    | succ K ih =>
      let i : Node t := ⟨K+1,by omega⟩
      have hi : i≠0 := by intro he; have hv : K+1=0 := congrArg Fin.val he; omega
      obtain ⟨U,hU,hEval⟩ := ih (by omega)
      obtain ⟨D,E,hProj⟩ := hP i hi
      exact extend_prefix hs T home F U hU hEval i rfl D E hProj
  obtain ⟨U,hU,hF⟩ := build t le_rfl
  have hTop (i : Node t) : i.val≤t := by have := i.isLt; omega
  have hA : active hs t=Finset.univ := by
    ext s
    simp only [active_mem,Finset.mem_univ,iff_true]
    exact fun i h => False.elim ((not_lt_of_ge (hTop i)) h)
  have hP₀ : processed t t=Finset.univ := by
    ext i
    simp only [processed_mem,Finset.mem_univ,iff_true,hTop i]
  refine ⟨U,?_,fun X => ?_⟩
  · intro i X Y s v hXY hSV
    apply hU i (hTop i) X Y s v
    · intro j h
      rw [owner_here T (hTop _)] at h
      exact hXY j h
    · exact fun e _ he => hSV e he
  · have he := hF X
    rw [eval_prefix,hA,hP₀] at he
    exact he.symm

noncomputable def keep {t : Nat} {slots : Node t → Nat} (hs : ∀ i, 0<slots i)
    (P : Node t → Prop) (s : States slots) : States slots :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  fun e => if P e then s e else zslot hs e

theorem keep_yes {t : Nat} {slots : Node t → Nat} (hs : ∀ i, 0<slots i)
    (P : Node t → Prop) (s : States slots) (e : Node t) (h : P e) :
    keep hs P s e=s e := by simp [keep,h]

theorem keep_no {t : Nat} {slots : Node t → Nat} (hs : ∀ i, 0<slots i)
    (P : Node t → Prop) (s : States slots) (e : Node t) (h : ¬P e) :
    keep hs P s e=zslot hs e := by simp [keep,h]

noncomputable def clipped {t : Nat} {slots : Node t → Nat} (hs : ∀ i, 0<slots i)
    (P : Node t → Prop) : Finset (States slots) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  Finset.univ.filter (fun s => ∀ e, ¬P e → s e=zslot hs e)

theorem clipped_mem {t : Nat} {slots : Node t → Nat} (hs : ∀ i, 0<slots i)
    (P : Node t → Prop) (s : States slots) :
    s∈clipped hs P ↔ ∀ e, ¬P e → s e=zslot hs e := by simp [clipped]

noncomputable def merge {t : Nat} {slots : Node t → Nat} (I : Finset (Node t)) (i : Node t)
    (b : Fin (slots i)) (s v : States slots) : States slots :=
  Function.update (fun e => if e∈I then s e else v e) i b

theorem merge_eq {t : Nat} {slots : Node t → Nat} (I : Finset (Node t)) (i : Node t)
    (b : Fin (slots i)) (s v : States slots) :
    (merge I i b s v i=b) ∧
    (∀ e∈I, e≠i → merge I i b s v e=s e) ∧
    (∀ e∉I, e≠i → merge I i b s v e=v e) := by
  exact ⟨by simp [merge],fun e he hn => by simp [merge,Function.update_of_ne hn,he],
    fun e he hn => by simp [merge,Function.update_of_ne hn,he]⟩

theorem states_cut {t : Nat} {slots : Node t → Nat} (hs : ∀ i, 0<slots i)
    (I : Finset (Node t)) (i : Node t) (hi : i∈I)
    (R : Type) [AddCommMonoid R] (H : States slots → R) :
    (∑ s : States slots, H s) =
      ∑ b : Fin (slots i), ∑ s ∈ clipped hs (fun e => e∈I ∧ e≠i),
        ∑ v ∈ clipped hs (fun e => e∉I), H (merge I i b s v) := by
  classical
  let L := clipped hs (fun e => e∈I ∧ e≠i)
  let P := clipped hs (fun e => e∉I)
  let f (s : States slots) : Fin (slots i) × ↥L × ↥P :=
    (s i,⟨keep hs (fun e => e∈I ∧ e≠i) s,(clipped_mem hs _ _).mpr
      (fun e he => keep_no _ _ _ _ he)⟩,
      ⟨keep hs (fun e => e∉I) s,(clipped_mem hs _ _).mpr
        (fun e he => keep_no _ _ _ _ he)⟩)
  let g (z : Fin (slots i) × ↥L × ↥P) := merge I i z.1 z.2.1.val z.2.2.val
  have hF : Function.LeftInverse g f := by
    intro s
    funext e
    have h := merge_eq I i (f s).1 (f s).2.1.val (f s).2.2.val
    by_cases he : e=i
    · subst e; exact h.1
    · by_cases hI : e∈I
      · exact (h.2.1 e hI he).trans (keep_yes hs (fun e => e∈I ∧ e≠i) s e ⟨hI,he⟩)
      · exact (h.2.2 e hI he).trans (keep_yes hs (fun e => e∉I) s e hI)
  have hG : Function.RightInverse g f := by
    rintro ⟨b,s,v⟩
    have h := merge_eq I i b s.val v.val
    apply Prod.ext h.1
    apply Prod.ext <;> apply Subtype.ext <;> funext e
    · change keep hs (fun e => e∈I ∧ e≠i) (merge I i b s.val v.val) e=s.val e
      by_cases he : e∈I ∧ e≠i
      · rw [keep_yes _ _ _ _ he,h.2.1 e he.1 he.2]
      · exact (keep_no _ _ _ _ he).trans (((clipped_mem _ _ _).mp s.property e he).symm)
    · change keep hs (fun e => e∉I) (merge I i b s.val v.val) e=v.val e
      by_cases he : e∉I
      · rw [keep_yes _ _ _ _ he,h.2.2 e he (fun h' => he (h'.symm ▸ hi))]
      · exact (keep_no _ _ _ _ he).trans (((clipped_mem _ _ _).mp v.property e he).symm)
  let E : (Fin (slots i) × ↥L × ↥P) ≃ States slots := ⟨g,f,hG,hF⟩
  have hh := Fintype.sum_equiv E (fun z => H (g z)) H (fun _ => rfl)
  simp only [Fintype.sum_prod_type] at hh
  refine hh.symm.trans (Finset.sum_congr rfl (fun b _ => ?_))
  refine (Finset.sum_congr rfl (fun s _ => Finset.sum_coe_sort P (fun v => H (merge I i b s.val v)))).trans ?_
  exact Finset.sum_coe_sort L (fun s => ∑ v ∈ P, H (merge I i b s v))

def IsLocal {k t : Nat} {R : Type} {slots : Node t → Nat} (T : Tree t) (home : Fin k → Node t)
    (U : Node t → Bits k → States slots → R) :=
  ∀ i X Y s v, (∀ j, home j=i → (j∈X ↔ j∈Y)) →
    (∀ e, Incident T i e → s e=v e) → U i X s=U i Y v

theorem cut_factor {k t : Nat} {R : Type} [CommSemiring R] {slots : Node t → Nat}
    (hs : ∀ i, 0<slots i) (T : Tree t) (home : Fin k → Node t) (F : Bits k → R)
    (U : Node t → Bits k → States slots → R) (hL : IsLocal T home U)
    (hF : ∀ X, F X=∑ s : States slots, ∏ i : Node t, U i X s) (i : Node t) :
    ∃ A C : Fin (slots i) → Bits k → R,
      ∀ X Y, F (patch (below T home i) X Y)=∑ b, A b X*C b Y := by
  classical
  let I := (Finset.univ : Finset (Node t)).filter (Anc T i)
  have hI (e : Node t) : e∈I ↔ Anc T i e := by simp [I]
  have hi : i∈I := (hI i).mpr (anc_self T i)
  let L := clipped hs (fun e => e∈I ∧ e≠i)
  let Q := clipped hs (fun e => e∉I)
  let z := zslot hs
  let A' (b : Fin (slots i)) (X : Bits k) (s : States slots) :=
    ∏ a ∈ I, U a X (merge I i b s z)
  let B' (b : Fin (slots i)) (Y : Bits k) (v : States slots) :=
    ∏ a ∈ Iᶜ, U a Y (merge I i b z v)
  refine ⟨fun b X => ∑ s ∈ L, A' b X s,fun b Y => ∑ v ∈ Q, B' b Y v,fun X Y => ?_⟩
  let W := patch (below T home i) X Y
  have hProd (b : Fin (slots i)) (s v : States slots) :
      (∏ a : Node t, U a W (merge I i b s v))=A' b X s*B' b Y v := by
    have hAll : I∪Iᶜ=(Finset.univ : Finset (Node t)) := Finset.union_compl I
    have hd : Disjoint I Iᶜ := Finset.disjoint_left.mpr (fun e he he' => (Finset.mem_compl.mp he') he)
    rw [← hAll,Finset.prod_union hd]
    apply congrArg₂ (·*·)
    · apply Finset.prod_congr rfl
      intro a ha
      apply hL a
      · intro j hj
        apply patch_in
        exact (mem_below _ _ _ _).mpr (hj.symm ▸ (hI a).mp ha)
      · intro e he
        by_cases hE : e=i
        · subst e
          rw [(merge_eq _ _ _ _ _).1,(merge_eq _ _ _ _ _).1]
        · have h' : e∈I := (hI e).mpr (he.2.elim (fun he => he ▸ (hI a).mp ha)
              (fun he => anc_next (he.symm ▸ (hI a).mp ha)))
          rw [(merge_eq _ _ _ _ _).2.1 _ h' hE,(merge_eq _ _ _ _ _).2.1 _ h' hE]
    · apply Finset.prod_congr rfl
      intro a ha
      have haN : a∉I := Finset.mem_compl.mp ha
      apply hL a
      · intro j hj
        apply patch_out
        intro h
        exact haN ((hI a).mpr (hj ▸ (mem_below _ _ _ _).mp h))
      · intro e he
        by_cases hE : e=i
        · subst e
          rw [(merge_eq _ _ _ _ _).1,(merge_eq _ _ _ _ _).1]
        · have h' : e∉I := fun he' => haN ((hI a).mpr (he.2.elim
              (fun hh => hh.symm ▸ (hI e).mp he')
              (fun hh => hh ▸ anc_tail ((hI e).mp he') hE)))
          rw [(merge_eq _ _ _ _ _).2.2 _ h' hE,(merge_eq _ _ _ _ _).2.2 _ h' hE]
  change F W = _
  rw [hF W,states_cut hs I i hi]
  change (∑ b : Fin (slots i), ∑ s ∈ L, ∑ v ∈ Q, ∏ a : Node t, U a W (merge I i b s v)) =
    ∑ b : Fin (slots i), (∑ s ∈ L, A' b X s)*(∑ v ∈ Q, B' b Y v)
  simp only [hProd]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum _ _ _).symm)

theorem cast_eq_mod (M a b : Nat) : ((a : ZMod M)=(b : ZMod M)) ↔ a % M=b % M :=
  ZMod.natCast_eq_natCast_iff a b M

theorem residue_cast {M : Nat} [NeZero M] (x : ZMod M) : (x.val : ZMod M)=x := by
  simpa using (ZMod.natCast_val (R:=ZMod M) x)

theorem table_factor {k t M : Nat} (hM : 2≤M) (T : Tree t) (home : Fin k → Node t)
    (F : Bits k → Nat) (slots : Node t → Nat) (hr : slots 0=1) (hs : ∀ i,0<slots i) :
    (∀ i≠0, ∃ A C : Fin (slots i) → Bits k → Nat,
      ∀ X Y, F (patch (below T home i) X Y) % M=(∑ b, A b X*C b Y) % M) ↔
      ∃ U : Node t → Bits k → States slots → Nat, (∀ i X s, U i X s<M) ∧
        IsLocal T home U ∧ ∀ X, F X % M=(∑ s : States slots, ∏ i : Node t, U i X s) % M := by
  letI : NeZero M := ⟨by omega⟩
  let f (X : Bits k) := (F X : ZMod M)
  constructor
  · intro h
    have hP (i : Node t) (hi : i≠0) :
        ∃ D E : Fin (slots i) → Bits k → ZMod M, IsProjector (below T home i) f D E := by
      obtain ⟨A,C,hA⟩ := h i hi
      apply projection (below T home i) f A C
      intro X Y
      simpa only [Nat.cast_sum,Nat.cast_mul] using (cast_eq_mod M _ _).mpr (hA X Y)
    obtain ⟨U,hLocal,hF⟩ := assemble hs hr T home f hP
    let V (i : Node t) (X : Bits k) (s : States slots) := (U i X s).val
    refine ⟨V,fun _ _ _ => ZMod.val_lt _,?_,fun X => ?_⟩
    · intro i X Y s v hB hS
      exact congrArg ZMod.val (hLocal i X Y s v hB hS)
    · apply (cast_eq_mod M _ _).mp
      simpa only [V,Nat.cast_sum,Nat.cast_prod,residue_cast] using hF X
  · rintro ⟨U,_,hLocal,hRun⟩ i hi
    let V (i : Node t) (X : Bits k) (s : States slots) := (U i X s : ZMod M)
    have hL : IsLocal T home V := fun i X Y s v hB hS => congrArg Nat.cast (hLocal i X Y s v hB hS)
    have hF (X : Bits k) : f X=∑ s : States slots, ∏ i : Node t, V i X s := by
      simpa only [Nat.cast_sum,Nat.cast_prod] using (cast_eq_mod M _ _).mpr (hRun X)
    obtain ⟨A,C,hAC⟩ := cut_factor hs T home f V hL hF i
    refine ⟨fun b X => (A b X).val,fun b Y => (C b Y).val,fun X Y => ?_⟩
    apply (cast_eq_mod M _ _).mp
    simpa only [Nat.cast_sum,Nat.cast_mul,residue_cast] using hAC X Y

end PEqualNP.Outside.L_lib_2760_aux

theorem PEqualNP.Outside.L_lib_2760 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (k t M : Nat), 2 ≤ M →
    let J := Fin (t+1)
    let B := Finset (Fin k)
    ∀ (par : J → J) (home : Fin k → J) (F : B → Nat),
      par 0 = 0 → (∀ i, i ≠ 0 → par i < i) →
      let below := fun i : J => (Finset.univ : B).filter (fun j =>
        ∃ m : Nat, (par^[m]) (home j) = i)
      let entry := fun (i : J) (X Y : B) => F ((X ∩ below i) ∪ (Y \ below i))
      ∀ slots : J → Nat, slots 0 = 1 → (∀ i, 0 < slots i) →
        let S := (i : J) → Fin (slots i)
        (∀ i, i ≠ 0 → ∃ A C : Fin (slots i) → B → Nat,
          ∀ X Y, entry i X Y % M = (∑ b, A b X * C b Y) % M) ↔
        ∃ T : J → B → S → Nat,
          (∀ i X s, T i X s < M) ∧
          (∀ i X Y s v, (∀ j, home j = i → (j ∈ X ↔ j ∈ Y)) →
            (∀ e, e ≠ 0 → (i = e ∨ par e = i) → s e = v e) →
            T i X s = T i Y v) ∧
          ∀ X, F X % M = (∑ s : S, ∏ i : J, T i X s) % M := by
  intro k t M hM
  dsimp only
  intro par home F h₀ hd
  try dsimp only
  intro slots h₁ hs
  try dsimp only
  let T : PEqualNP.Outside.L_lib_2760_aux.Tree t := ⟨par,h₀,hd⟩
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let K (i : Fin (t+1)) := (Finset.univ : Finset (Fin k)).filter (fun j =>
    ∃ m : Nat, (par^[m]) (home j)=i)
  have hK (i : Fin (t+1)) : K i=PEqualNP.Outside.L_lib_2760_aux.below T home i := by
    ext j
    simp only [K,Finset.mem_filter,Finset.mem_univ,true_and,PEqualNP.Outside.L_lib_2760_aux.mem_below]
    rfl
  have hEntry (i : Fin (t+1)) (X Y : Finset (Fin k)) :
      (X∩K i) ∪ (Y\K i) = PEqualNP.Outside.L_lib_2760_aux.patch (PEqualNP.Outside.L_lib_2760_aux.below T home i) X Y := by
    ext j
    simp only [PEqualNP.Outside.L_lib_2760_aux.patch,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,hK]
  have hSum (U : (i : Fin (t+1)) → Finset (Fin k) → ((j : Fin (t+1)) → Fin (slots j)) → Nat)
      (X : Finset (Fin k)) :
      (∑ s : ((j : Fin (t+1)) → Fin (slots j)), ∏ i : Fin (t+1), U i X s) =
        @Finset.sum ((j : Fin (t+1)) → Fin (slots j)) Nat _ (@Finset.univ _ (@Pi.instFintype _ _
          (instDecidableEqFin _) (Fin.fintype _) (fun j => Fin.fintype (slots j)))) (fun s => ∏ i, U i X s) := by
    have hU : (Finset.univ : Finset ((j : Fin (t+1)) → Fin (slots j))) =
        @Finset.univ _ (@Pi.instFintype _ _ (instDecidableEqFin _) (Fin.fintype _)
          (fun j => Fin.fintype (slots j))) := by
      exact PEqualNP.Outside.L_lib_2760_aux.same_univ _ _
    exact congrArg (fun S => ∑ s ∈ S, ∏ i, U i X s) hU
  have h := PEqualNP.Outside.L_lib_2760_aux.table_factor hM T home F slots h₁ hs
  constructor
  · intro hf
    obtain ⟨U,hB,hL,hR⟩ := h.mp (fun i hi => by
      obtain ⟨A,C,hAC⟩ := hf i hi
      exact ⟨A,C,fun X Y => (congrArg (fun Z => F Z % M) (hEntry i X Y)).symm.trans (hAC X Y)⟩)
    refine ⟨U,hB,fun i X Y s v hX hS => hL i X Y s v hX (fun e he => hS e he.1 he.2),fun X => ?_⟩
    exact (hR X).trans (congrArg (· % M) (hSum U X).symm)
  · rintro ⟨U,hB,hL,hR⟩
    intro i hi
    obtain ⟨A,C,hAC⟩ := h.mpr ⟨U,hB,fun i X Y s v hX hS =>
      hL i X Y s v hX (fun e h₀ h' => hS e ⟨h₀,h'⟩),
        fun X => (hR X).trans (congrArg (· % M) (hSum U X))⟩ i hi
    exact ⟨A,C,fun X Y => (congrArg (fun Z => F Z % M) (hEntry i X Y)).trans (hAC X Y)⟩
