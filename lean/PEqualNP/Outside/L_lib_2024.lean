import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2024_aux

open Finset

abbrev Port (m q : ℕ) := Bool × Bool × Fin m × Fin q
abbrev Node (m q n : ℕ) := Port m q ⊕ Fin n
abbrev Ed (m q n : ℕ) := Finset (Node m q n × Node m q n)
abbrev Color := Fin 3

abbrev atPort {m q n : ℕ} (b t : Bool) (i : Fin m) (k : Fin q) : Node m q n := .inl (b,t,i,k)

def Simple {A : Type} (G : Finset (A × A)) :=
  ∀ e ∈ G, e.1 ≠ e.2 ∧ (e.2,e.1) ∉ G

def Proper {A : Type} (G : Finset (A × A)) (c : A → Color) :=
  ∀ e ∈ G, c e.1 ≠ c e.2

def Distinct {m q n : ℕ} (π : Bool → Equiv.Perm (Fin m)) (D : Bool → Fin m → Finset (Fin q))
    (c : Node m q n → Color) :=
  ∀ b i k, k ∉ D b i → c (atPort b false i k) ≠ c (atPort b true (π b i) k)

def Exact {m q n : ℕ} (G : Ed m q n) (e : Bool → ℕ) :=
  ∀ (π : Bool → Equiv.Perm (Fin m)) (D : Bool → Fin m → Finset (Fin q)),
    (∀ b i, (D b i).card ≤ e b) → ((∃ c, Proper G c ∧ Distinct π D c) ↔ π false = π true)

def degree {A : Type} [DecidableEq A] (G : Finset (A × A)) (v : A) :=
  (G.filter (fun e => e.1 = v ∨ e.2 = v)).card

def Touch {A : Type} (G : Finset (A × A)) (v : A) :=
  ∃ e ∈ G, e.1 = v ∨ e.2 = v

def bump (x : Color) := x+1
theorem bump_ne : ∀ x : Color, bump x ≠ x := by decide +kernel

section Lower

variable {m q n : ℕ} {G : Ed m q n} {e : Bool → ℕ}

noncomputable def active (G : Ed m q n) (b s : Bool) (i : Fin m) : Finset (Fin q) :=
  letI : DecidablePred (fun k => Touch G (atPort b s i k)) := Classical.decPred _
  univ.filter (fun k => Touch G (atPort b s i k))

theorem active_iff {b s : Bool} {i : Fin m} {k : Fin q} :
    k ∈ active G b s i ↔ Touch G (atPort b s i k) := by
  classical
  simp [active]

noncomputable def leftWith (G : Ed m q n) (π : Bool → Equiv.Perm (Fin m)) (c : Node m q n → Color)
    (b : Bool) (i : Fin m) (k : Fin q) : Color :=
  letI : Decidable (Touch G (atPort b false i k)) := Classical.propDecidable _
  if Touch G (atPort b false i k) then c (atPort b false i k) else bump (c (atPort b true (π b i) k))

noncomputable def patched (G : Ed m q n) (π : Bool → Equiv.Perm (Fin m)) (c : Node m q n → Color) :
    Node m q n → Color :=
  fun v => match v with
    | .inr j => c (.inr j)
    | .inl (b,false,i,k) => leftWith G π c b i k
    | .inl (b,true,i,k) =>
      letI : Decidable (Touch G (atPort b true i k)) := Classical.propDecidable _
      if Touch G (atPort b true i k) then c (atPort b true i k) else bump (leftWith G π c b ((π b).symm i) k)

theorem patched_touch (π : Bool → Equiv.Perm (Fin m)) (c : Node m q n → Color) {v : Node m q n}
    (hv : Touch G v) : patched G π c v = c v := by
  rcases v with ⟨b,t,i,k⟩ | j
  · cases t <;> simp [patched,leftWith,hv]
  · rfl

theorem patch (π : Bool → Equiv.Perm (Fin m)) (D : Bool → Fin m → Finset (Fin q))
    {c : Node m q n → Color} (hc : Proper G c)
    (h : ∀ b i k, k ∉ D b i → Touch G (atPort b false i k) → Touch G (atPort b true (π b i) k) →
      c (atPort b false i k) ≠ c (atPort b true (π b i) k)) :
    ∃ c', Proper G c' ∧ Distinct π D c' := by
  refine ⟨patched G π c,fun p hp => ?_,fun b i k hk => ?_⟩
  · rw [patched_touch π c ⟨p,hp,Or.inl rfl⟩,patched_touch π c ⟨p,hp,Or.inr rfl⟩]
    exact hc p hp
  · by_cases hr : Touch G (atPort b true (π b i) k)
    · by_cases hl : Touch G (atPort b false i k)
      · simpa [patched,leftWith,hr,hl] using h b i k hk hl hr
      · simp [patched,leftWith,hr,hl,bump_ne]
    · simp [patched,hr,Ne.symm (bump_ne (leftWith G π c b i k))]

theorem base (hG : Exact G e) : ∃ c : Node m q n → Color, Proper G c ∧
    ∀ b i k, c (atPort b false i k) ≠ c (atPort b true i k) := by
  have hh := (hG (fun _ => Equiv.refl _) (fun _ _ => ∅) (by simp)).mpr rfl
  obtain ⟨c,hc,hd⟩ := hh
  exact ⟨c,hc,fun b i k => hd b i k (by simp)⟩

def changed (b : Bool) (i j : Fin m) (a : Bool) : Equiv.Perm (Fin m) :=
  if a = b then Equiv.swap i j else Equiv.refl _

theorem changed_ne (b : Bool) {i j : Fin m} (h : i ≠ j) : changed b i j false ≠ changed b i j true := by
  intro he
  have hh := congrArg (fun f : Equiv.Perm (Fin m) => f i) he
  cases b
  · exact h (by simpa [changed] using hh.symm)
  · exact h (by simpa [changed] using hh)

theorem changed_fixed (b a : Bool) (i j t : Fin m) (h : ¬ (a = b ∧ (t = i ∨ t = j))) :
    changed b i j a t = t := by
  by_cases ha : a = b
  · have hl : t ≠ i := fun he => h ⟨ha,Or.inl he⟩
    have hr : t ≠ j := fun he => h ⟨ha,Or.inr he⟩
    simp [changed,ha,hl,hr,Equiv.swap_apply_of_ne_of_ne]
  · simp [changed,ha]

theorem no_small_pair (hG : Exact G e) (b s : Bool) {i j : Fin m} (hne : i ≠ j)
    (hi : (active G b s i).card ≤ e b) (hj : (active G b s j).card ≤ e b) : False := by
  obtain ⟨c,hc,hd⟩ := base hG
  let π := changed b i j
  let D (a : Bool) (r : Fin m) : Finset (Fin q) :=
    if a = b ∧ (r = i ∨ r = j) then active G b s (if s then π a r else r) else ∅
  have cardD (a : Bool) (r : Fin m) : (D a r).card ≤ e a := by
    by_cases h : a = b ∧ (r = i ∨ r = j)
    · obtain ⟨rfl,hr | hr⟩ := h
      · subst r
        cases s <;> simp [D,π,changed,hi,hj]
      · subst r
        cases s <;> simp [D,π,changed,hi,hj]
    · simp [D,h]
  have hc' : ∃ c', Proper G c' ∧ Distinct π D c' := by
    apply patch π D hc
    intro a r k hk hL hR
    by_cases he : a = b ∧ (r = i ∨ r = j)
    · have ha : k ∈ active G b s (if s then π a r else r) := by
        rcases he with ⟨rfl,_⟩
        cases s
        · exact active_iff.mpr hL
        · exact active_iff.mpr hR
      exact (hk (by simpa [D,he] using ha)).elim
    · simpa [π,changed_fixed b a i j r he] using hd a r k
  exact changed_ne b hne ((hG π D cardD).mp hc')

theorem erasure_bank (hG : Exact G e) (hm : 2 ≤ m) (b : Bool) :
    m*(e b+1) ≤ ∑ i : Fin m, ((active G b false i).card + (active G b true i).card) := by
  have side (s : Bool) : (m-1)*(e b+1) ≤ ∑ i : Fin m, (active G b s i).card := by
    let small := univ.filter (fun i : Fin m => (active G b s i).card ≤ e b)
    let large := univ \ small
    have hs : small.card ≤ 1 := card_le_one.mpr (fun i hi j hj => Classical.byContradiction
      (fun he => no_small_pair hG b s he (mem_filter.mp hi).2 (mem_filter.mp hj).2))
    have hL : m-1 ≤ large.card := by
      have hh := card_sdiff_of_subset (subset_univ small)
      rw [card_univ,Fintype.card_fin] at hh
      change large.card = _ at hh
      omega
    calc
      _ ≤ large.card*(e b+1) := Nat.mul_le_mul_right _ hL
      _ = ∑ i ∈ large, (e b+1) := by simp
      _ ≤ ∑ i ∈ large, (active G b s i).card := sum_le_sum (fun i hi => by
        have hh := (mem_sdiff.mp hi).2
        simpa [small,Nat.succ_le_iff] using hh)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hs : m*(e b+1) ≤ (2*(m-1))*(e b+1) := Nat.mul_le_mul_right _ (by omega)
  rw [Finset.sum_add_distrib]
  calc
    _ ≤ _ := hs
    _ = (m-1)*(e b+1)+(m-1)*(e b+1) := by ring
    _ ≤ _ := Nat.add_le_add (side false) (side true)

noncomputable def usedAt (G : Ed m q n) (b : Bool) (i : Fin m) := active G b false i ∪ active G b true i

def cylinder (c : Node m q n → Color) (b : Bool) (i : Fin m) (T : Finset (Fin q)) :
    Finset (Fin q → Color) :=
  Fintype.piFinset (fun k => if k ∈ T then {c (atPort b false i k)} else univ)

theorem cyl_mem {c : Node m q n → Color} {b : Bool} {i : Fin m} {T : Finset (Fin q)}
    {H : Fin q → Color} :
    H ∈ cylinder c b i T ↔ ∀ k ∈ T, H k = c (atPort b false i k) := by
  simp only [cylinder,Fintype.mem_piFinset]
  refine ⟨fun h k hk => by simpa [hk] using h k,fun h k => ?_⟩
  by_cases hk : k ∈ T <;> simp [hk,h]

theorem cyl_card (c : Node m q n → Color) (b : Bool) (i : Fin m) (T : Finset (Fin q)) :
    (cylinder c b i T).card = 3^(q-T.card) := by
  rw [cylinder,Fintype.card_piFinset]
  have h (k : Fin q) : (if k ∈ T then ({c (atPort b false i k)} : Finset Color) else univ).card =
      if k ∈ T then 1 else 3 := by by_cases h : k ∈ T <;> simp [h]
  simp_rw [h]
  rw [Finset.prod_ite]
  simp [Finset.filter_notMem_eq_sdiff,Finset.card_sdiff_of_subset]

theorem cyl_sep (hG : Exact G e) (b : Bool) {c : Node m q n → Color}
    (hc : Proper G c) (hd : ∀ b i k, c (atPort b false i k) ≠ c (atPort b true i k))
    {i j : Fin m} (hne : i ≠ j) :
    Disjoint (cylinder c b i (usedAt G b i)) (cylinder c b j (usedAt G b j)) := by
  apply disjoint_left.mpr
  intro W hi hj
  let π := changed b i j
  have hp : ∃ c', Proper G c' ∧ Distinct π (fun _ _ => ∅) c' := by
    apply patch π _ hc
    intro a r k hk hl hr
    by_cases he : a=b ∧ (r=i ∨ r=j)
    · rcases he with ⟨hA,he | he⟩
      · subst a; subst r
        have e₁ := cyl_mem.mp hi k (mem_union_left _ (active_iff.mpr hl))
        have hr' : Touch G (atPort b true j k) := by simpa [π,changed] using hr
        have e₂ := cyl_mem.mp hj k (mem_union_right _ (active_iff.mpr hr'))
        have hv := hd b j k
        simpa [π,changed,e₁.symm.trans e₂] using hv
      · subst a; subst r
        have e₂ := cyl_mem.mp hj k (mem_union_left _ (active_iff.mpr hl))
        have hr' : Touch G (atPort b true i k) := by simpa [π,changed] using hr
        have e₁ := cyl_mem.mp hi k (mem_union_right _ (active_iff.mpr hr'))
        have hv := hd b i k
        simpa [π,changed,e₂.symm.trans e₁] using hv
    · simpa [π,changed_fixed b a i j r he] using hd a r k
  exact changed_ne b hne ((hG π _ (by simp)).mp hp)

theorem pow_ge_succ (d : ℕ) : d+1 ≤ (3 : ℕ)^d := by
  induction d with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem count_log (a : Fin m → ℕ) (hm : 0 < m)
    (ha : ∀ i, a i ≤ q) (hc : (∑ i : Fin m, 3^(q-a i)) ≤ 3^q) :
    m*Nat.log 3 m ≤ ∑ i : Fin m, a i := by
  let d := Nat.log 3 m
  have hd : (3 : ℕ)^d ≤ m := Nat.pow_log_le_self 3 hm.ne'
  have hm' : m ≤ 3^q := by
    have he : ∑ i : Fin m, (1 : ℕ) ≤ ∑ i : Fin m, 3^(q-a i) :=
      sum_le_sum (fun i _ => Nat.succ_le_iff.mpr (by positivity))
    simpa using he.trans hc
  have hq : d ≤ q := (pow_le_pow_iff_right₀ (show (1 : ℕ) < 3 by decide)).mp (hd.trans hm')
  let B := 3^(q-d)
  have hB : 0 < B := by dsimp [B]; positivity
  have point (i : Fin m) : B*(d+1) ≤ 3^(q-a i)+B*a i := by
    by_cases hi : a i ≤ d
    · have hp : 3^(q-a i) = B*3^(d-a i) := by
        unfold B
        rw [← pow_add]
        congr 1
        omega
      rw [hp,← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by have := pow_ge_succ (d-a i); omega)
    · exact (Nat.mul_le_mul_left B (by omega : d+1 ≤ a i)).trans (Nat.le_add_left _ _)
  have all := Finset.sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => point i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at all
  have hb : (3 : ℕ)^q = B*3^d := by dsimp [B]; rw [← pow_add]; congr 1; omega
  have hsum : (∑ i : Fin m, 3^(q-a i)) ≤ B*m := hc.trans (hb.trans_le (Nat.mul_le_mul_left B hd))
  have he : B*(m*(d+1)) ≤ B*(m+∑ i : Fin m,a i) := by
    calc
      _ = m*(B*(d+1)) := by ring
      _ ≤ B*m+B*∑ i : Fin m,a i := all.trans (Nat.add_le_add_right hsum _)
      _ = _ := by rw [Nat.mul_add]
  have hu := (Nat.mul_le_mul_left_iff hB).mp he
  rw [Nat.mul_add,mul_one] at hu
  change m*d ≤ ∑ i : Fin m,a i
  omega

theorem log_bank (hG : Exact G e) (hm : 0 < m) (b : Bool) :
    m*Nat.log 3 m ≤ ∑ i : Fin m, ((active G b false i).card + (active G b true i).card) := by
  classical
  obtain ⟨c,hc,hd⟩ := base hG
  let f (i : Fin m) := cylinder c b i (usedAt G b i)
  have hD : (Set.univ : Set (Fin m)).PairwiseDisjoint f :=
    fun i _ j _ hh => cyl_sep hG b hc hd hh
  have h := Finset.card_le_card (subset_univ (univ.biUnion f))
  rw [Finset.card_biUnion (by simpa using hD),Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  simp [f,cyl_card] at h
  refine (count_log (fun i => (usedAt G b i).card) hm
    (fun i => (card_le_card (subset_univ (usedAt G b i))).trans_eq (by simp)) h).trans ?_
  exact sum_le_sum (fun i _ => card_union_le _ _)

theorem touches_budget (G : Ed m q n) :
    (∑ b : Bool, ∑ i : Fin m, ((active G b false i).card+(active G b true i).card)) ≤ 2*G.card := by
  classical
  let P := univ.filter (fun t : Port m q => Touch G (.inl t))
  have hP : P.card = ∑ b : Bool, ∑ i : Fin m, ((active G b false i).card+(active G b true i).card) := by
    change (univ.filter (fun t : Port m q => Touch G (.inl t))).card = _
    have hc := Finset.natCast_card_filter (R := ℕ) (fun t : Port m q => Touch G (.inl t)) univ
    simp only [Nat.cast_id] at hc
    rw [hc]
    simp only [Fintype.sum_prod_type,Prod.fst,Prod.snd]
    apply sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    have hh (s : Bool) :
        (∑ k : Fin q, if Touch G (atPort b s i k) then (1 : ℕ) else 0) = (active G b s i).card := by
      simp only [Finset.sum_boole,Nat.cast_id,active]
    simp only [hh,Fintype.sum_bool]
    exact Nat.add_comm _ _
  rw [← hP]
  have hsub : P.image Sum.inl ⊆ G.image Prod.fst ∪ G.image Prod.snd := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,h⟩ := (mem_filter.mp hp).2
    rcases h with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨a,ha,h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a,ha,h⟩)
  have hh := card_le_card hsub
  rw [card_image_of_injective _ Sum.inl_injective] at hh
  have h₀ : (G.image Prod.fst).card ≤ G.card := card_image_le
  have h₁ : (G.image Prod.snd).card ≤ G.card := card_image_le
  exact hh.trans ((card_union_le _ _).trans ((add_le_add h₀ h₁).trans_eq (two_mul _).symm))

theorem lower (hG : Exact G e) (hm : 2 ≤ m) :
    m*(max (Nat.log 3 m) (e false+1)+max (Nat.log 3 m) (e true+1)) ≤ 2*G.card := by
  have H (b : Bool) : m*max (Nat.log 3 m) (e b+1) ≤
      ∑ i : Fin m, ((active G b false i).card+(active G b true i).card) := by
    obtain h | h := le_total (Nat.log 3 m) (e b+1)
    · rw [max_eq_right h]
      exact erasure_bank hG hm b
    · rw [max_eq_left h]
      exact log_bank hG (by omega) b
  rw [Nat.mul_add]
  have ht := touches_budget G
  rw [Fintype.sum_bool] at ht
  exact (Nat.add_le_add (H false) (H true)).trans (by simpa only [add_comm] using ht)

end Lower

section Codes

variable {m q : ℕ}

def distance (x y : Fin q → Bool) := (univ.filter (fun k => x k ≠ y k)).card

def ball (z : ℕ) (x : Fin q → Bool) : Finset (Fin q → Bool) :=
  univ.filter (fun y => distance x y ≤ z)

def density (x y : Fin q → Bool) : ℕ := ∏ k, if x k = y k then 2 else 1

theorem density_exact (x y : Fin q → Bool) : density x y = 2^(q-distance x y) := by
  have h : univ.filter (fun k => x k = y k) = (univ : Finset (Fin q)) \ univ.filter (fun k => x k ≠ y k) := by
    ext k
    simp
  rw [density,Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,mul_one,h,
    Finset.card_sdiff_of_subset (subset_univ _),Finset.card_univ,Fintype.card_fin]
  rfl

theorem density_total (x : Fin q → Bool) : ∑ y : Fin q → Bool, density x y = 3^q := by
  simp only [density]
  rw [← Fintype.prod_sum (fun (k : Fin q) (a : Bool) => if x k = a then (2 : ℕ) else 1)]
  have h (k : Fin q) : (∑ b : Bool, if x k = b then (2 : ℕ) else 1) = 3 := by
    cases hx : x k <;> simp [Fintype.sum_bool,hx]
  simp only [h,Finset.prod_const,card_univ,Fintype.card_fin]

theorem ball_bound (z : ℕ) (x : Fin q → Bool) : (ball z x).card*2^(q-z) ≤ 3^q := by
  calc
    _ = ∑ _ ∈ ball z x, 2^(q-z) := by simp
    _ ≤ ∑ y ∈ ball z x, density x y := sum_le_sum (fun y hy => by
      rw [density_exact]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (mem_filter.mp hy).2 _))
    _ ≤ ∑ y : Fin q → Bool, density x y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := density_total x

theorem code_budget (m z : ℕ) (hm : 0 < m) :
    let L := z+Nat.clog 2 m+1
    let q := 4*L
    m*3^q < 2^q*2^(q-z) := by
  let L := z+Nat.clog 2 m+1
  let q := 4*L
  have hL : 0 < L := by dsimp [L]; omega
  have hq : z ≤ q := by dsimp [q,L]; omega
  change m*3^q < 2^q*2^(q-z)
  have hg : (3 : ℕ)^q < 2^(7*L) := by
    dsimp [q]
    rw [pow_mul,pow_mul]
    exact pow_lt_pow_left₀ (by decide : (3:ℕ)^4 < 2^7) (by positivity) hL.ne'
  calc
    _ < m*2^(7*L) := Nat.mul_lt_mul_of_pos_left hg hm
    _ ≤ 2^(Nat.clog 2 m)*2^(7*L) := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = 2^(Nat.clog 2 m+7*L) := by rw [pow_add]
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      dsimp [q,L] at *
      omega

theorem choose_code (m z : ℕ) (hm : 0 < m) :
    let q := 4*(z+Nat.clog 2 m+1)
    ∃ x : Fin m → Fin q → Bool, ∀ i j, i ≠ j → z < distance (x i) (x j) := by
  let q := 4*(z+Nat.clog 2 m+1)
  have hmath : m*3^q < 2^q*2^(q-z) := code_budget m z hm
  let good (k : ℕ) :=
    ∃ x : Fin k → Fin q → Bool, ∀ i j, i ≠ j → z < distance (x i) (x j)
  have extend (k : ℕ) (hk : k ≤ m) : good k := by
    induction k with
    | zero => exact ⟨Fin.elim0,fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      let B := univ.biUnion (fun i : Fin k => ball z (x i))
      have hb : B.card*2^(q-z) ≤ k*3^q := by
        calc
          _ ≤ (∑ i : Fin k, (ball z (x i)).card)*2^(q-z) :=
            Nat.mul_le_mul_right _ card_biUnion_le
          _ = ∑ i : Fin k, (ball z (x i)).card*2^(q-z) := by rw [sum_mul]
          _ ≤ ∑ _ : Fin k, 3^q := sum_le_sum (fun i _ => ball_bound z (x i))
          _ = _ := by simp
      have hh : B.card < (univ : Finset (Fin q → Bool)).card := by
        rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
        have h' := (hb.trans (Nat.mul_le_mul_right _ (show k ≤ m by omega))).trans_lt hmath
        exact (Nat.mul_lt_mul_right (by positivity)).mp h'
      obtain ⟨y,hy⟩ : ∃ y : Fin q → Bool, y ∉ B := by
        by_contra! h'
        exact hh.not_ge (card_le_card (fun y _ => h' y))
      have far (i : Fin k) : z < distance (x i) y := by
        by_contra! h'
        exact hy (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h'⟩⟩)
      have symm (v w : Fin q → Bool) : distance v w = distance w v := by
        unfold distance
        congr 1
        ext i
        simp [ne_comm]
      refine ⟨Fin.snoc x y,?_⟩
      intro i
      refine Fin.lastCases ?_ (fun a => ?_) i
      · intro j
        refine Fin.lastCases ?_ (fun a => ?_) j
        · intro hij
          exact (hij rfl).elim
        · intro _
          simpa [Fin.snoc_last,Fin.snoc_castSucc,symm] using far a
      · intro j
        refine Fin.lastCases ?_ (fun b => ?_) j
        · intro _
          simpa [Fin.snoc_last,Fin.snoc_castSucc] using far a
        · intro hij
          simpa [Fin.snoc_castSucc] using hx a b (fun h' => hij (congrArg Fin.castSucc h'))
  exact extend m le_rfl

end Codes

section Construction

variable {m q l : ℕ}
abbrev Cell (m q : ℕ) := Fin m × Fin q
abbrev Task (m q : ℕ) := (Bool × Cell m q) ⊕ Cell m q
abbrev Hidden (m q l : ℕ) := Color ⊕ ((Fin l × Fin 3) ⊕ (Cell m q × Fin 3))
abbrev Vertex (m q l : ℕ) := Port m q ⊕ Hidden m q l
abbrev Link (m q l : ℕ) := Vertex m q l × Vertex m q l

noncomputable instance vertexEq (m q l : ℕ) : DecidableEq (Vertex m q l) := Classical.decEq _
noncomputable instance linkEq (m q l : ℕ) : DecidableEq (Link m q l) := Classical.decEq _

abbrev port {l m q : ℕ} (b s : Bool) (i : Fin m) (k : Fin q) : Vertex m q l := .inl (b,s,i,k)
abbrev seed {m q l : ℕ} (c : Color) : Vertex m q l := .inr (.inl c)
abbrev wire {m q l : ℕ} (j : Fin l) (k : Fin 3) : Vertex m q l := .inr (.inr (.inl (j,k)))
abbrev rack {m q l : ℕ} (t : Cell m q) (k : Fin 3) : Vertex m q l := .inr (.inr (.inr (t,k)))

def bitColor (b : Bool) : Color := if b then 1 else 0
def slot2 (b : Bool) : Fin 3 := if b then 1 else 0
def leg {m q l : ℕ} (j : Fin l) (b : Bool) : Vertex m q l := wire j (slot2 b)
def oneOf (c : Color) (b : Bool) : Color := c+(if b then 2 else 1)

theorem oneOf_diff : ∀ c : Color, oneOf c false ≠ oneOf c true := by decide +kernel
theorem oneOf_ne : ∀ c : Color, ∀ b : Bool, oneOf c b ≠ c := by decide +kernel
theorem bit_not_two : ∀ b, bitColor b ≠ 2 := by decide +kernel
theorem bits_diff : ∀ a b : Bool, bitColor (!b) ≠ bitColor a ↔ a=b := by decide +kernel
theorem bit_of_non_two : ∀ x : Color, x ≠ 2 → ∃ b, x=bitColor b := by decide +kernel
theorem palette_three : ∀ a b u v : Color, a ≠ b → a ≠ u → b ≠ u → a ≠ v → b ≠ v → u=v := by
  decide +kernel
theorem palette_full : ∀ a b c x : Color, a ≠ b → a ≠ c → b ≠ c → x ≠ c → x = a ∨ x = b := by
  decide +kernel

def hue (x : Fin m → Fin q → Bool) : Task m q → Color
  | .inl (_,i,k) => bitColor (x i k)
  | .inr _ => 2

def target {l : ℕ} : Task m q → Vertex m q l
  | .inl (b,i,k) => port b false i k
  | .inr t => rack t 2

theorem target_inj : Function.Injective (target (m := m) (q := q) (l := l)) := by
  rintro (⟨b,i,k⟩ | t) (⟨b',i',k'⟩ | t') h <;> simp [target] at h ⊢ <;> tauto

def earlier (C : Fin l → Color) (i : Fin l) := univ.filter (fun j => j < i ∧ C j = C i)

noncomputable def parentKey (C : Fin l → Color) (i : Fin l) : Color ⊕ Fin l :=
  if h : (earlier C i).Nonempty then .inr ((earlier C i).max' h) else .inl (C i)

theorem parent_left (C : Fin l → Color) {i : Fin l} {a : Color}
    (h : parentKey C i = .inl a) : C i = a ∧ ∀ j < i, C j ≠ C i := by
  unfold parentKey at h
  split at h
  · cases h
  · rename_i hN
    exact ⟨Sum.inl.inj h,fun j hj hh => hN ⟨j,mem_filter.mpr ⟨mem_univ _,hj,hh⟩⟩⟩

theorem parent_right (C : Fin l → Color) {i j : Fin l}
    (h : parentKey C i = .inr j) :
    j < i ∧ C j = C i ∧ ∀ k < i, C k = C i → k ≤ j := by
  unfold parentKey at h
  split at h
  · rename_i hN
    have he := Sum.inr.inj h
    rw [← he]
    have ht := (mem_filter.mp (Finset.max'_mem _ hN)).2
    exact ⟨ht.1,ht.2,fun k hk hC => Finset.le_max' _ _ (mem_filter.mpr ⟨mem_univ _,hk,hC⟩)⟩
  · cases h

theorem parent_inj (C : Fin l → Color) : Function.Injective (parentKey C) := by
  intro i j he
  by_contra hn
  have forbid (i j : Fin l) (hij : i < j) (he : parentKey C i = parentKey C j) : False := by
    cases ht : parentKey C i with
    | inl a =>
      obtain ⟨h1,_⟩ := parent_left C ht
      obtain ⟨h2,hh⟩ := parent_left C (he.symm.trans ht)
      exact hh i hij (h1.trans h2.symm)
    | inr a =>
      obtain ⟨h1,hC,_⟩ := parent_right C ht
      obtain ⟨_,hC',hh⟩ := parent_right C (he.symm.trans ht)
      exact (not_le_of_gt h1) (hh i hij (hC.symm.trans hC'))
  rcases lt_or_gt_of_ne hn with h | h
  · exact forbid i j h he
  · exact forbid j i h he.symm

noncomputable def prev {m q l : ℕ} (C : Fin l → Color) (i : Fin l) : Vertex m q l :=
  (parentKey C i).elim seed (fun j => wire j 2)

theorem prev_inj (C : Fin l → Color) :
    Function.Injective (prev (m := m) (q := q) C) := by
  intro i j h
  apply parent_inj C
  rcases hi : parentKey C i with c | a <;> rcases hj : parentKey C j with d | b <;>
    simp [prev,hi,hj] at h ⊢ <;> tauto

def rankVertex : Vertex m q l → ℕ
  | .inl _ => 5
  | .inr (.inl c) => 2+c.val
  | .inr (.inr (.inl (_,k))) => if k=2 then 5 else k.val
  | .inr (.inr (.inr (_,k))) => if k=2 then 6 else k.val

theorem rank_leg (j : Fin l) (b : Bool) :
    rankVertex (leg (m := m) (q := q) j b) = b.toNat := by cases b <;> rfl

theorem rank_prev (C : Fin l → Color) (j : Fin l) : 2 ≤ rankVertex (prev (m := m) (q := q) C j) := by
  rcases hi : parentKey C j with c | k <;> simp [prev,hi,rankVertex]

theorem rank_target (t : Task m q) : 2 ≤ rankVertex (target (l := l) t) := by
  rcases t with t | t <;> simp [target,rankVertex]

theorem rank_wire (j : Fin l) : rankVertex (wire (m := m) (q := q) j 2) = 5 := rfl

noncomputable def SeedEdges : Finset (Link m q l) :=
  let a : Color → Vertex m q l := seed
  {(a 0,a 1),(a 0,a 2),(a 1,a 2)}

noncomputable def Cores : Finset (Link m q l) :=
  (univ : Finset (Fin l)).image (fun j => (leg (m := m) (q := q) j false,leg j true))

noncomputable def Fan (f : Fin l → Vertex m q l) : Finset (Link m q l) :=
  (univ : Finset (Fin l × Bool)).image (fun a => (leg a.1 a.2,f a.1))

noncomputable def Pins (C : Fin l → Color) (targ : Fin l → Vertex m q l) : Finset (Link m q l) :=
  Cores ∪ Fan (prev C) ∪ Fan (fun j => wire j 2) ∪ Fan targ

noncomputable def RightBox (t : Cell m q) : Finset (Link m q l) :=
  let a : Fin 3 → Vertex m q l := rack t
  let b (bank : Bool) : Vertex m q l := port bank true t.1 t.2
  {(a 0,a 1),(a 0,b false),(a 0,b true),(a 1,b false),(a 1,b true),(b false,a 2)}

noncomputable def RightEdges : Finset (Link m q l) := (univ : Finset (Cell m q)).biUnion RightBox

noncomputable def network (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) : Finset (Link m q l) :=
  SeedEdges ∪ Pins (hue x ∘ t) (target ∘ t) ∪ RightEdges

theorem all_ranks (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) :
    ∀ e ∈ network x t, rankVertex e.1 < rankVertex e.2 := by
  have fan (f : Fin l → Vertex m q l) (hf : ∀ j, 2 ≤ rankVertex (f j)) :
      ∀ e ∈ Fan f, rankVertex e.1 < rankVertex e.2 := by
    intro e he
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp he
    change rankVertex (leg j b) < rankVertex (f j)
    rw [rank_leg]
    exact (Bool.toNat_le b).trans_lt (lt_of_lt_of_le (by decide) (hf j))
  have sRank : ∀ e ∈ (SeedEdges : Finset (Link m q l)), rankVertex e.1 < rankVertex e.2 := by
    intro e he
    simp only [SeedEdges,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [rankVertex]
  have cRank : ∀ e ∈ (Cores : Finset (Link m q l)), rankVertex e.1 < rankVertex e.2 := by
    intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    rw [rank_leg,rank_leg]
    decide
  have rRank : ∀ e ∈ (RightEdges : Finset (Link m q l)), rankVertex e.1 < rankVertex e.2 := by
    intro e he
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp he
    simp only [RightBox,mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rankVertex]
  intro e he
  simp only [network,Pins,mem_union] at he
  rcases he with ((he | (((he | he) | he) | he)) | he)
  · exact sRank e he
  · exact cRank e he
  · exact fan _ (rank_prev _) e he
  · exact fan _ (fun j => by rw [rank_wire]; decide) e he
  · exact fan _ (fun j => rank_target (t j)) e he
  · exact rRank e he

theorem network_simple (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) : Simple (network x t) := by
  intro e he
  have h := all_ranks x t e he
  exact ⟨fun hp => (lt_irrefl _ (hp ▸ h)),fun hf => lt_asymm h (all_ranks x t _ hf)⟩

theorem network_edges (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) :
    (network x t).card ≤ 3+7*l+6*(m*q) := by
  have se : (SeedEdges : Finset (Link m q l)).card ≤ 3 := by simp [SeedEdges]
  have co : (Cores : Finset (Link m q l)).card ≤ l := card_image_le.trans (by simp)
  have fa (g : Fin l → Vertex m q l) : (Fan g).card ≤ 2*l := card_image_le.trans (by simp [mul_comm])
  have ri : (RightEdges : Finset (Link m q l)).card ≤ 6*(m*q) := by
    unfold RightEdges
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : Cell m q, 6 := sum_le_sum (fun a _ => by simp [RightBox])
      _ = _ := by simp [Fintype.card_prod,mul_comm]
  have h₀ := card_union_le (Cores : Finset (Link m q l)) (Fan (prev (hue x ∘ t)))
  have h₁ := card_union_le (Cores ∪ Fan (prev (hue x ∘ t))) (Fan (fun j => wire j 2 : Fin l → Vertex m q l))
  have h₂ := card_union_le (Cores ∪ Fan (prev (hue x ∘ t)) ∪ Fan (fun j => wire j 2)) (Fan (target ∘ t))
  have h₃ := card_union_le (SeedEdges : Finset (Link m q l)) (Pins (hue x ∘ t) (target ∘ t))
  have h₄ := card_union_le ((SeedEdges : Finset (Link m q l)) ∪ Pins (hue x ∘ t) (target ∘ t)) RightEdges
  have hd₀ := fa (prev (hue x ∘ t))
  have hd₁ := fa (fun j => wire j 2)
  have hd₂ := fa (target ∘ t)
  unfold network
  unfold Pins at h₃ h₄ ⊢
  omega

theorem seed_in (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) :
    SeedEdges ⊆ network x t := fun _ h => mem_union_left _ (mem_union_left _ h)

theorem pin_in (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) :
    Pins (hue x ∘ t) (target ∘ t) ⊆ network x t := fun _ h => mem_union_left _ (mem_union_right _ h)

theorem right_in (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) (j : Cell m q) :
    RightBox j ⊆ network x t := fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)

theorem pins_forced (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q)
    (c : Vertex m q l → Color) (hc : Proper (network x t) c) :
    ∀ j : Task m q, c (target j) = c (seed (hue x j)) := by
  let C : Fin l → Color := hue x ∘ t
  have eqs (j : Fin l) : c (wire j 2) = c (prev C j) ∧ c (target (t j)) = c (prev C j) := by
    have hcore : c (leg j false) ≠ c (leg j true) :=
      hc _ (pin_in x t (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))))
    have hP (b : Bool) : c (leg j b) ≠ c (prev C j) :=
      hc _ (pin_in x t (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(j,b),mem_univ _,rfl⟩)))))
    have hW (b : Bool) : c (leg j b) ≠ c (wire j 2) :=
      hc _ (pin_in x t (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(j,b),mem_univ _,rfl⟩))))
    have hT (b : Bool) : c (leg j b) ≠ c (target (t j)) :=
      hc _ (pin_in x t (mem_union_right _ (mem_image.mpr ⟨(j,b),mem_univ _,rfl⟩)))
    exact ⟨palette_three _ _ _ _ hcore (hW false) (hW true) (hP false) (hP true),
      palette_three _ _ _ _ hcore (hT false) (hT true) (hP false) (hP true)⟩
  have eq_cycle (j : Fin l) : c (wire j 2) = c (seed (C j)) ∧ c (target (t j)) = c (seed (C j)) := by
    have hp (n : ℕ) : ∀ j : Fin l, j.val = n →
        c (wire j 2) = c (seed (C j)) ∧ c (target (t j)) = c (seed (C j)) := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro j hJ
        have hprev : c (prev C j) = c (seed (C j)) := by
          rcases hj : parentKey C j with v | i
          · simpa [prev,hj] using congrArg (fun a => c (seed a)) (parent_left C hj).1.symm
          · have h := parent_right C hj
            have hi : i.val < n := hJ ▸ h.1
            simpa [prev,hj,h.2.1] using (ih i.val hi i rfl).1
        exact ⟨(eqs j).1.trans hprev,(eqs j).2.trans hprev⟩
    exact hp j.val j rfl
  intro j
  have h := (eq_cycle (t.symm j)).2
  simpa [C] using h

theorem right_forced (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q)
    (c : Vertex m q l → Color) (hc : Proper (network x t) c) (j : Cell m q) :
    c (port false true j.1 j.2) = c (port true true j.1 j.2) ∧
    (c (port false true j.1 j.2) = c (seed 0) ∨ c (port false true j.1 j.2) = c (seed 1)) := by
  have hd : c (rack j 0) ≠ c (rack j 1) := hc (rack j 0,rack j 1) (right_in x t j (by simp [RightBox]))
  have hL0 : c (rack j 0) ≠ c (port false true j.1 j.2) := hc (rack j 0,port false true j.1 j.2) (right_in x t j (by simp [RightBox]))
  have hL1 : c (rack j 1) ≠ c (port false true j.1 j.2) := hc (rack j 1,port false true j.1 j.2) (right_in x t j (by simp [RightBox]))
  have hR0 : c (rack j 0) ≠ c (port true true j.1 j.2) := hc (rack j 0,port true true j.1 j.2) (right_in x t j (by simp [RightBox]))
  have hR1 : c (rack j 1) ≠ c (port true true j.1 j.2) := hc (rack j 1,port true true j.1 j.2) (right_in x t j (by simp [RightBox]))
  have hp : c (port false true j.1 j.2) ≠ c (rack j 2) := hc (port false true j.1 j.2,rack j 2) (right_in x t j (by simp [RightBox]))
  have hh : c (rack j 2) = c (seed 2) := pins_forced x t c hc (.inr j)
  rw [hh] at hp
  exact ⟨palette_three _ _ _ _ hd hL0 hL1 hR0 hR1,
    palette_full _ _ _ _ (hc (seed 0,seed 1) (seed_in x t (by simp [SeedEdges])))
      (hc (seed 0,seed 2) (seed_in x t (by simp [SeedEdges])))
      (hc (seed 1,seed 2) (seed_in x t (by simp [SeedEdges]))) hp⟩

def paint (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) (r : Fin m → Fin q → Bool) :
    Vertex m q l → Color
  | .inl (_,s,i,k) => if s then bitColor (!(r i k)) else bitColor (x i k)
  | .inr (.inl c) => c
  | .inr (.inr (.inl (j,k))) =>
    if k=0 then oneOf (hue x (t j)) false else if k=1 then oneOf (hue x (t j)) true else hue x (t j)
  | .inr (.inr (.inr ((i,k),j))) =>
    if j=0 then oneOf (bitColor (!(r i k))) false else if j=1 then oneOf (bitColor (!(r i k))) true else 2

theorem paint_leg (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) (r : Fin m → Fin q → Bool)
    (j : Fin l) (b : Bool) : paint x t r (leg j b) = oneOf (hue x (t j)) b := by cases b <;> rfl

theorem paint_proper (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) (r : Fin m → Fin q → Bool) :
    Proper (network x t) (paint x t r) := by
  let C := hue x ∘ t
  have fan (f : Fin l → Vertex m q l) (hf : ∀ j, paint x t r (f j) = C j) :
      Proper (Fan f) (paint x t r) := by
    intro e he
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp he
    rw [paint_leg,hf]
    exact oneOf_ne _ _
  have atPrev (j : Fin l) : paint x t r (prev C j) = C j := by
    rcases hj : parentKey C j with a | i
    · simpa [prev,hj,paint] using (parent_left C hj).1.symm
    · simpa [prev,hj,paint,C] using (parent_right C hj).2.1
  have atTarget (j : Fin l) : paint x t r (target (t j)) = C j := by
    change paint x t r (target (t j)) = hue x (t j)
    cases t j <;> rfl
  intro e he
  simp only [network,Pins,mem_union] at he
  rcases he with ((he | (((he | he) | he) | he)) | he)
  · simp only [SeedEdges,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [paint]
  · obtain ⟨j,_,rfl⟩ := mem_image.mp he
    rw [paint_leg,paint_leg]
    exact oneOf_diff _
  · exact fan _ atPrev e he
  · exact fan _ (fun _ => rfl) e he
  · exact fan _ atTarget e he
  · obtain ⟨⟨i,k⟩,_,h⟩ := mem_biUnion.mp he
    simp only [RightBox,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact oneOf_diff _
    · exact oneOf_ne _ _
    · exact oneOf_ne _ _
    · exact oneOf_ne _ _
    · exact oneOf_ne _ _
    · exact bit_not_two _

theorem network_exact (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) (e : Bool → ℕ)
    (far : ∀ i j, i ≠ j → e false+e true < distance (x i) (x j))
    (π : Bool → Equiv.Perm (Fin m)) (D : Bool → Fin m → Finset (Fin q))
    (hD : ∀ b i, (D b i).card ≤ e b) :
    (∃ c : Vertex m q l → Color, Proper (network x t) c ∧
       ∀ b i k, k ∉ D b i → c (port b false i k) ≠ c (port b true (π b i) k)) ↔ π false=π true := by
  constructor
  · rintro ⟨c,hc,hd⟩
    by_contra hn
    have hex : ∃ i, π false i ≠ π true i := by
      by_contra! h
      exact hn (Equiv.ext h)
    obtain ⟨i,hi⟩ := hex
    let j := π false i
    let w := (π true).symm j
    have he : π true w = j := (π true).apply_symm_apply j
    have hn' : i ≠ w := fun h => hi (by change j = π true i; rw [h,he])
    let mask := D false i ∪ D true w
    have hx := far i w hn'
    have hk : ∃ k : Fin q, x i k ≠ x w k ∧ k ∉ mask := by
      by_contra! h
      have hsub : (univ.filter (fun k => x i k ≠ x w k)) ⊆ mask :=
        fun k hk => h k (mem_filter.mp hk).2
      have hC := card_le_card hsub
      change distance (x i) (x w) ≤ mask.card at hC
      have hm := (card_union_le (D false i) (D true w)).trans (add_le_add (hD false i) (hD true w))
      exact hx.not_ge (hC.trans hm)
    obtain ⟨k,hneq,hk⟩ := hk
    have hk0 : k ∉ D false i := fun h => hk (mem_union_left _ h)
    have hk1 : k ∉ D true w := fun h => hk (mem_union_right _ h)
    have ans := right_forced x t c hc (j,k)
    have q0 := hd false i k hk0
    have q1 := hd true w k hk1
    have a0 : c (port false false i k) = c (seed (bitColor (x i k))) := pins_forced x t c hc (.inl (false,i,k))
    have a1 : c (port true false w k) = c (seed (bitColor (x w k))) := pins_forced x t c hc (.inl (true,w,k))
    change c (port false false i k) ≠ c (port false true j k) at q0
    rw [he] at q1
    change c (port false true j k) = c (port true true j k) ∧ _ at ans
    rw [a0] at q0
    rw [a1,← ans.1] at q1
    have ha : c (port false true j k) = c (seed 0) ∨ c (port false true j k) = c (seed 1) := ans.2
    cases hi' : x i k <;> cases hw' : x w k
    · exact hneq (hi'.trans hw'.symm)
    · simp [hi',hw',bitColor] at q0 q1
      exact ha.elim (fun h => q0 h.symm) (fun h => q1 h.symm)
    · simp [hi',hw',bitColor] at q0 q1
      exact ha.elim (fun h => q1 h.symm) (fun h => q0 h.symm)
    · exact hneq (hi'.trans hw'.symm)
  · intro he
    let r (j : Fin m) := x ((π false).symm j)
    refine ⟨paint x t r,paint_proper x t r,fun b i k _ => ?_⟩
    have hp : π b = π false := by cases b <;> simp [he]
    change bitColor (x i k) ≠ bitColor (!(r (π b i) k))
    rw [hp]
    exact Ne.symm ((bits_diff _ _).mpr (by simp [r]))

theorem degree_subset {A : Type} [DecidableEq A] (G H : Finset (A × A)) (v : A)
    (hh : ∀ e ∈ G, e.1=v ∨ e.2=v → e ∈ H) : degree G v ≤ H.card :=
  card_le_card (fun a ha => hh a (mem_filter.mp ha).1 (mem_filter.mp ha).2)

theorem degree_zero {A : Type} [DecidableEq A] (G : Finset (A × A)) (v : A)
    (h : ∀ e ∈ G, ¬ (e.1=v ∨ e.2=v)) : degree G v = 0 :=
  le_antisymm (degree_subset G ∅ v (fun e he hp => (h e he hp).elim)) (Nat.zero_le _)

theorem degree_union {A : Type} [DecidableEq A] (G H : Finset (A × A)) (v : A) :
    degree (G ∪ H) v ≤ degree G v + degree H v := by
  unfold degree
  rw [Finset.filter_union]
  exact card_union_le _ _

theorem link_union (G H : Finset (Link m q l)) (v : Vertex m q l) :
    degree (G ∪ H) v ≤ degree G v + degree H v := by
  have he : linkEq m q l = (instDecidableEqProd : DecidableEq (Link m q l)) := Subsingleton.elim _ _
  have hset : (G ∪ H) = (letI : DecidableEq (Link m q l) := instDecidableEqProd; G ∪ H) := by
    change (letI : DecidableEq (Link m q l) := linkEq m q l; G ∪ H) = _
    rw [he]
  rw [hset]
  exact degree_union G H v

def IsLeg (v : Vertex m q l) : Prop := ∃ j b, v = leg j b

theorem leg_key {j k : Fin l} {a b : Bool}
    (h : leg (m := m) (q := q) j a = leg k b) : j=k ∧ a=b := by
  cases a <;> cases b <;> simp [leg,slot2] at h ⊢ <;> tauto

theorem core_only (v : Vertex m q l) (h : ¬ IsLeg v) : degree Cores v = 0 := by
  apply degree_zero
  intro e he hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  rcases hp with hp | hp
  · exact h ⟨j,false,hp.symm⟩
  · exact h ⟨j,true,hp.symm⟩

theorem core_leg (j : Fin l) (a : Bool) : degree Cores (leg (m := m) (q := q) j a) ≤ 1 := by
  apply (degree_subset Cores ({(leg j false,leg j true)} : Finset (Link m q l)) _ ?_).trans (by simp)
  intro e he hp
  obtain ⟨k,_,rfl⟩ := mem_image.mp he
  have hk := hp.elim (fun h => (leg_key h).1) (fun h => (leg_key h).1)
  subst k
  exact mem_singleton_self _

theorem fan_leg (f : Fin l → Vertex m q l) (hf : ∀ j, 2 ≤ rankVertex (f j)) (j : Fin l) (b : Bool) :
    degree (Fan f) (leg j b) ≤ 1 := by
  apply (degree_subset _ ({(leg j b,f j)} : Finset (Link m q l)) _ ?_).trans (by simp)
  intro e he hp
  obtain ⟨⟨k,a⟩,_,rfl⟩ := mem_image.mp he
  rcases hp with hp | hp
  · obtain ⟨rfl,rfl⟩ := leg_key hp
    exact mem_singleton_self _
  · have ht := hf k
    change f k = leg j b at hp
    rw [hp,rank_leg] at ht
    have := Bool.toNat_le b
    omega

theorem fan_zero (f : Fin l → Vertex m q l) (v : Vertex m q l)
    (hv : ¬ IsLeg v) (hn : ∀ j, f j ≠ v) : degree (Fan f) v = 0 := by
  apply degree_zero
  intro e he hp
  obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp he
  exact hp.elim (fun h => hv ⟨j,b,h.symm⟩) (hn j)

theorem fan_two (f : Fin l → Vertex m q l) (hF : Function.Injective f)
    (v : Vertex m q l) (hv : ¬ IsLeg v) : degree (Fan f) v ≤ 2 := by
  by_cases he : ∃ j, f j = v
  · obtain ⟨j,hj⟩ := he
    apply (degree_subset _ ({(leg j false,v),(leg j true,v)} : Finset (Link m q l)) v ?_).trans
      (card_insert_le _ _ |>.trans (by simp))
    intro e he hp
    obtain ⟨⟨k,b⟩,_,rfl⟩ := mem_image.mp he
    have h : f k = v := hp.resolve_left (fun h' => hv ⟨k,b,h'.symm⟩)
    have hh : k = j := hF (h.trans hj.symm)
    subst k
    cases b <;> simp [hj]
  · rw [fan_zero _ _ hv (fun j h => he ⟨j,h⟩)]
    decide

def rackOwner : Vertex m q l → Option (Cell m q)
  | .inl (_,true,i,k) => some (i,k)
  | .inr (.inr (.inr (t,_))) => some t
  | _ => none

theorem box_owners (t : Cell m q) :
    ∀ e ∈ (RightBox t : Finset (Link m q l)), rackOwner e.1=some t ∧ rackOwner e.2=some t := by
  intro e he
  simp only [RightBox,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem right_zero (v : Vertex m q l) (hv : rackOwner v = none) : degree RightEdges v = 0 := by
  apply degree_zero
  intro e he hp
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp he
  obtain ⟨h1,h2⟩ := box_owners t e ht
  rcases hp with hp | hp
  · rw [hp,hv] at h1
    cases h1
  · rw [hp,hv] at h2
    cases h2

theorem right_restrict (v : Vertex m q l) (t : Cell m q) (hv : rackOwner v = some t) :
    degree RightEdges v ≤ degree (RightBox t) v := by
  apply card_le_card
  intro e he
  obtain ⟨hE,hd⟩ := mem_filter.mp he
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hE
  obtain ⟨h1,h2⟩ := box_owners j e hj
  have hJ : j=t := by
    rcases hd with hd | hd
    · rw [hd,hv] at h1
      exact (Option.some.inj h1).symm
    · rw [hd,hv] at h2
      exact (Option.some.inj h2).symm
  exact mem_filter.mpr ⟨hJ ▸ hj,hd⟩

theorem rack_degrees (t : Cell m q) (k : Fin 3) :
    degree RightEdges (rack (l := l) t k) ≤ if k=2 then 1 else 3 := by
  refine (right_restrict _ t rfl).trans ?_
  rcases t with ⟨i,j⟩
  fin_cases k <;> simp [degree,RightBox,Finset.filter_insert,Finset.filter_singleton]

theorem right_port_bound (t : Cell m q) (b : Bool) :
    degree RightEdges (port (l := l) b true t.1 t.2) ≤ 3 := by
  refine (right_restrict _ t rfl).trans ?_
  rcases t with ⟨i,j⟩
  cases b <;> simp [degree,RightBox,Finset.filter_insert,Finset.filter_singleton]

def Seeded (v : Vertex m q l) : Prop := ∃ b, seed b = v

theorem seed_zero (v : Vertex m q l) (hv : ¬ Seeded v) : degree SeedEdges v = 0 := by
  apply degree_zero
  intro e he hp
  have hh : Seeded e.1 ∧ Seeded e.2 := by
    simp only [SeedEdges,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  exact hp.elim (fun h => hv (h ▸ hh.1)) (fun h => hv (h ▸ hh.2))

theorem seed_bound (a : Color) : degree SeedEdges (seed (m := m) (q := q) (l := l) a) ≤ 2 := by
  fin_cases a <;> simp [degree,SeedEdges,Finset.filter_insert,Finset.filter_singleton]

theorem prev_possible (C : Fin l → Color) (j : Fin l) :
    (∃ a, prev (m := m) (q := q) C j = seed a) ∨
      ∃ k, prev (m := m) (q := q) C j = wire k 2 := by
  rcases hj : parentKey C j with a | k
  · exact Or.inl ⟨a,by simp [prev,hj]⟩
  · exact Or.inr ⟨k,by simp [prev,hj]⟩

theorem target_possible (t : Task m q) :
    (∃ b i j, target (l := l) t = port b false i j) ∨
      ∃ c, target (l := l) t = rack c 2 := by
  rcases t with ⟨b,i,j⟩ | c
  · exact Or.inl ⟨b,i,j,rfl⟩
  · exact Or.inr ⟨c,rfl⟩

theorem degree_margin (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) (v : Vertex m q l) :
    degree (network x t) v ≤ degree SeedEdges v + degree Cores v + degree (Fan (prev (hue x ∘ t))) v +
      degree (Fan (fun j => wire j 2)) v + degree (Fan (target ∘ t)) v + degree RightEdges v := by
  let P := prev (m := m) (q := q) (hue x ∘ t)
  let W (j : Fin l) : Vertex m q l := wire j 2
  let T : Fin l → Vertex m q l := target ∘ t
  let Q := Cores ∪ Fan P ∪ Fan W ∪ Fan T
  change degree ((SeedEdges ∪ Q) ∪ RightEdges) v ≤
    degree SeedEdges v+degree Cores v+degree (Fan P) v+degree (Fan W) v+degree (Fan T) v+degree RightEdges v
  exact (link_union _ _ v).trans (Nat.add_le_add_right
    ((link_union SeedEdges Q v).trans (by
      have hQ : degree Q v ≤ degree Cores v+degree (Fan P) v+degree (Fan W) v+degree (Fan T) v := by
        dsimp only [Q]
        exact (link_union (Cores ∪ Fan P ∪ Fan W) (Fan T) v).trans
          (Nat.add_le_add_right ((link_union (Cores ∪ Fan P) (Fan W) v).trans
            (Nat.add_le_add_right (link_union Cores (Fan P) v) _)) _)
      simpa only [add_assoc] using Nat.add_le_add_left hQ (degree SeedEdges v))) _)

theorem degrees (x : Fin m → Fin q → Bool) (t : Fin l ≃ Task m q) :
    (∀ v, degree (network x t) v ≤ 4) ∧ (∀ p, degree (network x t) (Sum.inl p) ≤ 3) := by
  let C := hue x ∘ t
  let W (j : Fin l) : Vertex m q l := wire j 2
  let P := prev (m := m) (q := q) C
  let T : Fin l → Vertex m q l := target ∘ t
  have insW : Function.Injective W := fun _ _ h => by simpa [W] using h
  have insT : Function.Injective T := target_inj.comp t.injective
  have insP : Function.Injective P := prev_inj C
  have margin (v : Vertex m q l) : degree (network x t) v ≤ degree SeedEdges v + degree Cores v +
        degree (Fan P) v + degree (Fan W) v + degree (Fan T) v + degree RightEdges v := degree_margin x t v
  have noTouch (v : Vertex m q l) (h : ¬ IsLeg v) (h' : ¬ Seeded v) :
      degree (network x t) v ≤ degree (Fan P) v + degree (Fan W) v + degree (Fan T) v + degree RightEdges v := by
    have hh := margin v
    rw [core_only v h,seed_zero v h',zero_add,zero_add] at hh
    exact hh
  have pcase (b s : Bool) (i : Fin m) (k : Fin q) : degree (network x t) (port b s i k) ≤ 3 := by
    let v : Vertex m q l := port b s i k
    have h : ¬ IsLeg v := by rintro ⟨j,b,h⟩; simp [v,leg] at h
    have h' : ¬ Seeded v := by rintro ⟨a,h⟩; simp [v] at h
    have dw := fan_zero W v h (fun j h => by simp [W,v] at h)
    have dp := fan_zero P v h (fun j hj => by
      rcases prev_possible C j with ⟨a,ha⟩ | ⟨z,hz⟩
      · change prev C j = v at hj; rw [ha] at hj; simp [v] at hj
      · change prev C j = v at hj; rw [hz] at hj; simp [v] at hj)
    have hb := noTouch v h h'
    rw [dw,dp,zero_add,zero_add] at hb
    cases s with
    | false =>
      rw [right_zero v rfl,add_zero] at hb
      exact hb.trans ((fan_two T insT v h).trans (by decide))
    | true =>
      have dt := fan_zero T v h (fun j hj => by
        rcases target_possible (t j) with ⟨b,i,k,h⟩ | ⟨a,h⟩
        · change target (t j) = v at hj
          rw [h] at hj; simp [v] at hj
        · change target (t j) = v at hj
          rw [h] at hj; simp [v] at hj)
      rw [dt,zero_add] at hb
      exact hb.trans (right_port_bound (i,k) b)
  have legcase (j : Fin l) (b : Bool) : degree (network x t) (leg j b) ≤ 4 := by
    let v : Vertex m q l := leg j b
    have hv : ¬ Seeded v := by rintro ⟨a,h⟩; simp [v,leg] at h
    have dp := fan_leg P (rank_prev C) j b
    have dw := fan_leg W (fun j => by change 2 ≤ rankVertex (wire j 2 : Vertex m q l); rw [rank_wire]; decide) j b
    have dt := fan_leg T (fun i => rank_target (t i)) j b
    have hc := core_leg (m := m) (q := q) j b
    have h := margin v
    rw [seed_zero v hv,right_zero v rfl,zero_add,add_zero] at h
    change degree Cores v ≤ 1 at hc
    change degree (Fan P) v ≤ 1 at dp
    change degree (Fan T) v ≤ 1 at dt
    change degree (Fan W) v ≤ 1 at dw
    change degree (network x t) v ≤ 4
    omega
  have signalcase (j : Fin l) : degree (network x t) (wire j 2) ≤ 4 := by
    let v : Vertex m q l := wire j 2
    have h : ¬ IsLeg v := by
      rintro ⟨j,b,h⟩
      cases b <;> simp [v,leg,slot2] at h
    have h' : ¬ Seeded v := by rintro ⟨a,h⟩; simp [v] at h
    have dt := fan_zero T v h (fun j hj => by
      rcases target_possible (t j) with ⟨b,i,k,h⟩ | ⟨a,h⟩
      · change target (t j) = v at hj
        rw [h] at hj; simp [v] at hj
      · change target (t j) = v at hj
        rw [h] at hj; simp [v] at hj)
    have hh := noTouch v h h'
    rw [dt,right_zero v rfl,add_zero,add_zero] at hh
    exact hh.trans (add_le_add (fan_two P insP v h) (fan_two W insW v h))
  have seedcase (a : Color) : degree (network x t) (seed a) ≤ 4 := by
    let v : Vertex m q l := seed a
    have h : ¬ IsLeg v := by rintro ⟨j,b,h⟩; simp [v,leg] at h
    have dw := fan_zero W v h (fun j hj => by simp [W,v] at hj)
    have dt := fan_zero T v h (fun j hj => by
      rcases target_possible (t j) with ⟨b,i,k,h⟩ | ⟨a,h⟩
      · change target (t j) = v at hj
        rw [h] at hj; simp [v] at hj
      · change target (t j) = v at hj
        rw [h] at hj; simp [v] at hj)
    have hh := margin v
    rw [core_only v h,dw,dt,right_zero v rfl,add_zero,add_zero,add_zero,add_zero] at hh
    exact hh.trans (add_le_add (seed_bound a) (fan_two P insP v h))
  have rackcase (a : Cell m q) (k : Fin 3) : degree (network x t) (rack a k) ≤ 4 := by
    let v : Vertex m q l := rack a k
    have h : ¬ IsLeg v := by rintro ⟨j,b,h⟩; simp [v,leg] at h
    have h' : ¬ Seeded v := by rintro ⟨a,h⟩; simp [v] at h
    have dw := fan_zero W v h (fun j h => by simp [W,v] at h)
    have dp := fan_zero P v h (fun j hj => by
      rcases prev_possible C j with ⟨a,ha⟩ | ⟨z,hz⟩
      · change prev C j = v at hj; rw [ha] at hj; simp [v] at hj
      · change prev C j = v at hj; rw [hz] at hj; simp [v] at hj)
    have hh := noTouch v h h'
    rw [dw,dp,zero_add,zero_add] at hh
    have h2 := rack_degrees (l := l) a k
    by_cases hk : k=2
    · rw [if_pos hk] at h2
      exact hh.trans ((add_le_add (fan_two T insT v h) h2).trans (by decide))
    · have dt := fan_zero T v h (fun j hj => by
        rcases target_possible (t j) with ⟨b,i,k,h⟩ | ⟨b,h⟩
        · change target (t j) = v at hj
          rw [h] at hj; simp [v] at hj
        · change target (t j) = v at hj
          rw [h] at hj
          exact hk (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hj)))).symm)
      rw [dt,zero_add] at hh
      rw [if_neg hk] at h2
      exact hh.trans (h2.trans (by decide))
  refine ⟨?_,fun ⟨b,s,i,k⟩ => pcase b s i k⟩
  rintro (⟨b,s,i,k⟩ | (a | (⟨j,k⟩ | ⟨a,k⟩)))
  · exact (pcase b s i k).trans (by decide)
  · exact seedcase a
  · fin_cases k
    · exact legcase j false
    · exact legcase j true
    · exact signalcase j
  · exact rackcase a k

end Construction

section Relabel

variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem simple_relabel (G : Finset (A × A)) (f : A ≃ B) (h : Simple G) :
    Simple (G.map (f.prodCongr f).toEmbedding) := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_map.mp he
  obtain ⟨h1,h2⟩ := h p hp
  refine ⟨fun h => h1 (f.injective h),?_⟩
  intro he
  obtain ⟨z,hz,hz'⟩ := mem_map.mp he
  have hh : z = (p.2,p.1) := (f.prodCongr f).injective hz'
  exact h2 (hh ▸ hz)

theorem degree_relabel (G : Finset (A × A)) (f : A ≃ B) (v : A) :
    degree (G.map (f.prodCongr f).toEmbedding) (f v) = degree G v := by
  let g := (f.prodCongr f).toEmbedding
  have h : ((G.map g).filter (fun p => p.1 = f v ∨ p.2 = f v)) =
      (G.filter (fun p => p.1 = v ∨ p.2 = v)).map g := by
    ext p
    simp only [mem_filter,mem_map]
    constructor
    · rintro ⟨⟨e,he,rfl⟩,hv⟩
      exact ⟨e,⟨he,hv.imp (fun h => f.injective h) (fun h => f.injective h)⟩,rfl⟩
    · rintro ⟨e,⟨he,hv⟩,rfl⟩
      exact ⟨⟨e,he,rfl⟩,hv.imp (congrArg f) (congrArg f)⟩
  unfold degree
  rw [h,card_map]

end Relabel

theorem upper (m : ℕ) (e : Bool → ℕ) (hm : 2 ≤ m) :
    ∃ q n : ℕ, 0 < q ∧ q ≤ 32*(max (e false) (e true) + Nat.clog 2 m + 1) ∧
    ∃ G : Ed m q n, Simple G ∧ Exact G e ∧
      n + 4*m*q ≤ 20*m*q+1 ∧ G.card ≤ 35*m*q ∧
      (∀ x, degree G x ≤ 4) ∧ (∀ p : Port m q, degree G (Sum.inl p) ≤ 3) := by
  let z := e false+e true
  let q := 4*(z+Nat.clog 2 m+1)
  have hq : 0 < q := by dsimp [q]; omega
  have hq' : q ≤ 32*(max (e false) (e true)+Nat.clog 2 m+1) := by
    have h1 := le_max_left (e false) (e true)
    have h2 := le_max_right (e false) (e true)
    dsimp [q,z]
    omega
  obtain ⟨x,hx⟩ := choose_code m z (by omega)
  let l := 3*(m*q)
  have hL : Fintype.card (Task m q) = l := by
    simp [Task,Cell,Fintype.card_prod,Fintype.card_sum,l]
    ring
  let t := (Fintype.equivFinOfCardEq hL).symm
  let H := network x t
  let n := Fintype.card (Hidden m q l)
  let f : Vertex m q l ≃ Node m q n := Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)
  let G := H.map (f.prodCongr f).toEmbedding
  have hport (b s : Bool) (i : Fin m) (j : Fin q) :
      f (port b s i j) = atPort b s i j := rfl
  have he (c : Node m q n → Color) : Proper G c ↔ Proper H (c ∘ f) := by
    constructor
    · intro h a ha
      exact h _ (mem_map.mpr ⟨a,ha,rfl⟩)
    · intro h a ha
      obtain ⟨p,hp,rfl⟩ := mem_map.mp ha
      exact h p hp
  have hex : Exact G e := by
    intro π D hD
    have hh := network_exact x t e hx π D hD
    constructor
    · rintro ⟨c,hc,hd⟩
      exact hh.mp ⟨c ∘ f,(he c).mp hc,fun b i k hk => hd b i k hk⟩
    · intro h
      obtain ⟨c,hc,hd⟩ := hh.mpr h
      let c' := c ∘ f.symm
      have hcomp : c' ∘ f = c := by funext v; simp [c']
      refine ⟨c',(he c').mpr (hcomp.symm ▸ hc),fun b i k hk => ?_⟩
      have h' := hd b i k hk
      rw [← hcomp] at h'
      simp only [Function.comp_apply,hport] at h'
      exact h'
  have hn : n = 3+12*(m*q) := by
    simp [n,Hidden,Cell,l,Fintype.card_prod,Fintype.card_sum]
    ring
  have mq : 1 ≤ m*q := Nat.mul_pos (by omega) hq
  have hEdges : G.card ≤ 35*m*q := by
    have hh := network_edges x t
    change H.card ≤ 3+7*l+6*(m*q) at hh
    change (H.map (f.prodCongr f).toEmbedding).card ≤ _
    rw [card_map]
    dsimp [l] at hh
    nlinarith
  have hdg := degrees x t
  refine ⟨q,n,hq,hq',G,simple_relabel H f (network_simple x t),hex,?_,hEdges,?_,?_⟩
  · rw [hn]
    nlinarith
  · intro v
    obtain ⟨u,rfl⟩ := f.surjective v
    rw [degree_relabel]
    exact hdg.1 u
  · intro p
    have hh : f (Sum.inl p) = Sum.inl p := rfl
    rw [← hh,degree_relabel]
    exact hdg.2 p

end PEqualNP.Outside.L_lib_2024_aux

theorem PEqualNP.Outside.L_lib_2024 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m : Nat) (e : Bool → Nat), 2 ≤ m →
  let I := Fin m
  let P := fun q : Nat => Bool × Bool × I × Fin q
  let V := fun q n : Nat => P q ⊕ Fin n
  let Edges := fun q n : Nat => Finset (V q n × V q n)
  let simple := fun (q n : Nat) (E : Edges q n) =>
    ∀ p ∈ E, p.1 ≠ p.2 ∧ (p.2,p.1) ∉ E
  let deg := fun (q n : Nat) (E : Edges q n) (x : V q n) =>
    (E.filter (fun p => p.1 = x ∨ p.2 = x)).card
  let exact := fun (q n : Nat) (E : Edges q n) =>
    ∀ (π : Bool → Equiv.Perm I) (D : Bool → I → Finset (Fin q)),
      (∀ b i, (D b i).card ≤ e b) →
      ((∃ c : V q n → Fin 3,
        (∀ p ∈ E, c p.1 ≠ c p.2) ∧
        ∀ b i k, k ∉ D b i →
          c (Sum.inl (b,false,i,k)) ≠ c (Sum.inl (b,true,π b i,k))) ↔
        π false = π true)
  let lb := fun b => max (Nat.log 3 m) (e b + 1)
  (∀ (q n : Nat) (E : Edges q n), simple q n E → exact q n E →
    m*(lb false+lb true) ≤ 2*E.card) ∧
  ∃ q n : Nat, 0 < q ∧ q ≤ 32*(max (e false) (e true) + Nat.clog 2 m + 1) ∧
    ∃ E : Edges q n, simple q n E ∧ exact q n E ∧
      n + 4*m*q ≤ 20*m*q+1 ∧ E.card ≤ 35*m*q ∧
      (∀ x, deg q n E x ≤ 4) ∧ (∀ p : P q, deg q n E (Sum.inl p) ≤ 3) := by
  intro m e hm I P V Edges simple deg ex lb
  refine ⟨fun _ _ _ _ h => PEqualNP.Outside.L_lib_2024_aux.lower h hm,?_⟩
  obtain ⟨q,n,hq,hQ,G,hG,he,hN,hE,hx,hp⟩ := PEqualNP.Outside.L_lib_2024_aux.upper m e hm
  have hD (a : V q n) : deg q n G a = PEqualNP.Outside.L_lib_2024_aux.degree G a := by
    let p (e : V q n × V q n) := e.1=a ∨ e.2=a
    change (letI : DecidablePred p := Classical.decPred _; (G.filter p).card) = _
    rw [show Classical.decPred p = (inferInstance : DecidablePred p) from Subsingleton.elim _ _]
    rfl
  exact ⟨q,n,hq,hQ,G,hG,he,hN,hE,fun a => (hD a).trans_le (hx a),fun p => (hD _).trans_le (hp p)⟩
