import Mathlib

namespace MatchingExchange
open Finset
variable {E F : Type} [DecidableEq E] [DecidableEq F]

noncomputable def neighbors (A : Finset E) (R : E → F → Prop) (S : Finset F) : Finset E := by
  classical
  exact A.filter fun a => ∃ b ∈ S, R a b

theorem neighbor_iff {A : Finset E} {R : E → F → Prop} {S : Finset F} {a : E} :
    a ∈ neighbors A R S ↔ a ∈ A ∧ ∃ b ∈ S, R a b := by
  classical
  exact mem_filter

theorem neighborhood {A : Finset E} {B C : Finset F} {R : E → F → Prop}
    (h : B ⊆ C) : neighbors A R B ⊆ neighbors A R C := by
  intro a ha
  obtain ⟨hm,b,hb,hr⟩ := neighbor_iff.mp ha
  exact neighbor_iff.mpr ⟨hm,b,h hb,hr⟩

-- A minimal deficient set has the same neighborhood after erasing any one member.
theorem hallAtom (A : Finset E) (B : Finset F) (R : E → F → Prop) (more : A.card < B.card) :
    ∃ S ⊆ B, (neighbors A R S).card + 1 = S.card ∧
      ∀ b ∈ S, neighbors A R (S.erase b) = neighbors A R S := by
  classical
  let pool := B.powerset.filter fun S => (neighbors A R S).card < S.card
  have all : B ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (fun _ hx => hx),
    lt_of_le_of_lt (card_le_card (show neighbors A R B ⊆ A from fun a ha => (neighbor_iff.mp ha).1)) more⟩
  obtain ⟨S,hs,least⟩ := exists_min_image pool Finset.card ⟨B,all⟩
  obtain ⟨sub,small⟩ := mem_filter.mp hs
  have hb := mem_powerset.mp sub
  have saturated (b : F) (mem : b ∈ S) :
      (S.erase b).card ≤ (neighbors A R (S.erase b)).card := by
    by_contra! smaller
    have incl : S.erase b ⊆ B := (erase_subset _ _).trans hb
    have hmin := least (S.erase b) (mem_filter.mpr ⟨mem_powerset.mpr incl,smaller⟩)
    have hcard := card_erase_add_one mem
    omega
  have nonempty : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨b,mem⟩ := nonempty
  have unique (z : F) (hz : z ∈ S) : neighbors A R (S.erase z) = neighbors A R S := by
    have incl := neighborhood (A:=A) (R:=R) (erase_subset z S)
    have c := saturated z hz
    have p := card_erase_add_one hz
    exact eq_of_subset_of_card_le incl (by omega)
  have c := saturated b mem
  rw [unique b mem] at c
  have p := card_erase_add_one mem
  exact ⟨S,hb,by omega,unique⟩

theorem saturatedExchange (A : Finset E) (B : Finset F) (R : E → F → Prop)
    (more : A.card < B.card)
    (limited : ∀ a ∈ A, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      R a x → R a y → R a z → x = y ∨ x = z ∨ y = z) :
    ∃ S ⊆ B, ∃ T ⊆ A, T.card + 1 = S.card ∧
      (∀ a ∈ A \ T, ∀ b ∈ S, ¬ R a b) ∧
      (∀ a ∈ T, ∀ b ∈ B \ S, ¬ R a b) := by
  obtain ⟨S,hS,hcard,eq⟩ := hallAtom A B R more
  refine ⟨S,hS,neighbors A R S,fun a ha => (neighbor_iff.mp ha).1,hcard,?_,?_⟩
  · intro a ha b hb hr
    exact (mem_sdiff.mp ha).2 (neighbor_iff.mpr ⟨(mem_sdiff.mp ha).1,b,hb,hr⟩)
  · intro a ha b hb hr
    obtain ⟨hA,x,hx,hax⟩ := neighbor_iff.mp ha
    have hmore : a ∈ neighbors A R (S.erase x) := by rw [eq x hx]; exact ha
    obtain ⟨_,y,hy,hay⟩ := neighbor_iff.mp hmore
    obtain ⟨hne,hy'⟩ := mem_erase.mp hy
    obtain ⟨hb',hout⟩ := mem_sdiff.mp hb
    rcases limited a hA x (hS hx) y (hS hy') b hb' hax hay hr with ex|ex|ex
    · exact hne ex.symm
    · exact hout (ex ▸ hx)
    · exact hout (ex ▸ hy')

end MatchingExchange

namespace MatchingExchange.Edges
open Finset
variable {n : Nat}
abbrev E (n : Nat) := Fin n × Fin n

def ends (e : E n) : Finset (Fin n) := {e.1,e.2}
def hit (e f : E n) : Prop := ∃ v ∈ ends e, v ∈ ends f
def matching (M : Finset (E n)) : Prop := ∀ e ∈ M, ∀ f ∈ M, hit e f → e=f
theorem hitSym {e f : E n} (h : hit e f) : hit f e := by
  obtain ⟨v,he,hf⟩ := h
  exact ⟨v,hf,he⟩
theorem hitSelf (e : E n) : hit e e := by
  exact ⟨e.1,by simp [ends],by simp [ends]⟩

theorem twoNeighbors {M : Finset (E n)} (h : matching M) (a : E n)
    {x y z : E n} (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M)
    (rx : hit a x) (ry : hit a y) (rz : hit a z) : x=y ∨ x=z ∨ y=z := by
  obtain ⟨u,hu,xu⟩ := rx
  obtain ⟨v,hv,yv⟩ := ry
  obtain ⟨w,hw,zw⟩ := rz
  have pair : u=v ∨ u=w ∨ v=w := by
    simp only [ends,mem_insert,mem_singleton] at hu hv hw
    grind
  rcases pair with rfl|rfl|rfl
  · exact Or.inl (h x hx y hy ⟨_,xu,yv⟩)
  · exact Or.inr (Or.inl (h x hx z hz ⟨_,xu,zw⟩))
  · exact Or.inr (Or.inr (h y hy z hz ⟨_,yv,zw⟩))

theorem unionValid {A B : Finset (E n)} (ha : matching A) (hb : matching B)
    (clean : ∀ e ∈ A, ∀ f ∈ B, ¬hit e f) : Disjoint A B ∧ matching (A ∪ B) := by
  refine ⟨disjoint_left.mpr (fun {e} he hf => clean e he e hf (hitSelf _)),?_⟩
  intro e he f hf h
  rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
  · exact ha _ he _ hf h
  · exact (clean _ he _ hf h).elim
  · exact (clean _ hf _ he (hitSym h)).elim
  · exact hb _ he _ hf h

lemma subsetValid {A B : Finset (E n)} (ha : matching A) (sub : B⊆A) : matching B :=
  fun e he f hf => ha e (sub he) f (sub hf)

theorem move {A B G : Finset (E n)} (am : matching A) (bm : matching B)
    (ag : A⊆G) (bg : B⊆G) (more : A.card < B.card) (w : E n → ℤ) :
    ∃ X Y : Finset (E n), X⊆G ∧ Y⊆G ∧ matching X ∧ matching Y ∧
      X.card=A.card+1 ∧ Y.card+1=B.card ∧ X.sum w+Y.sum w=A.sum w+B.sum w := by
  obtain ⟨S,hs,T,ht,count,left,right⟩ := saturatedExchange A B hit more
    (fun a _ x hx y hy z hz => twoNeighbors bm a hx hy hz)
  have au : A \ T ⊆ A := sdiff_subset
  have bu : B \ S ⊆ B := sdiff_subset
  obtain ⟨sepA,okA⟩ := unionValid (subsetValid am au) (subsetValid bm hs) left
  obtain ⟨sepB,okB⟩ := unionValid (subsetValid bm bu) (subsetValid am ht)
    (fun e he f hf rr => right f hf e he (hitSym rr))
  refine ⟨(A \ T)∪S,(B \ S)∪T,union_subset (au.trans ag) (hs.trans bg),
    union_subset (bu.trans bg) (ht.trans ag),okA,okB,?_,?_,?_⟩
  · rw [card_union_of_disjoint sepA,card_sdiff_of_subset ht]
    have := card_le_card ht
    omega
  · rw [card_union_of_disjoint sepB,card_sdiff_of_subset hs]
    have := card_le_card hs
    omega
  · rw [sum_union sepA,sum_union sepB]
    have a : (A \ T).sum w + T.sum w=A.sum w := sum_sdiff ht
    have b : (B \ S).sum w + S.sum w=B.sum w := sum_sdiff hs
    calc
      _ = ((A \ T).sum w+T.sum w)+((B \ S).sum w+S.sum w) := by abel
      _ = _ := congrArg₂ (· + ·) a b

def best (G : Finset (E n)) (w : E n → ℤ) (s : Nat) (v : ℤ) :=
  (∃ M ⊆ G, matching M ∧ M.card=s ∧ M.sum w=v) ∧
  ∀ M ⊆ G, matching M → M.card=s → M.sum w ≤ v

theorem concave {G : Finset (E n)} {w : E n → ℤ} {s : Nat} {u v t : ℤ}
    (hu : best G w s u) (hv : best G w (s+1) v) (ht : best G w (s+2) t) :
    u+t ≤ 2*v := by
  obtain ⟨A,ag,am,ac,aw⟩ := hu.1
  obtain ⟨B,bg,bm,bc,bw⟩ := ht.1
  obtain ⟨X,Y,xg,yg,xm,ym,xc,yc,eq⟩ := move am bm ag bg (by omega) w
  have hx := hv.2 X xg xm (by omega)
  have hy := hv.2 Y yg ym (by omega)
  omega

theorem adjacent {G : Finset (E n)} {w : E n → ℤ} {s : Nat} {u v : ℤ}
    (hu : best G w s u) (hv : best G w (s+1) v)
    {A B : Finset (E n)} (ag : A ⊆ G) (am : matching A) (ac : A.card=s) (aw : A.sum w=u)
    (bg : B ⊆ G) (bm : matching B) (bc : B.card=s+1) (bw : B.sum w=v) :
    ∃ X Y : Finset (E n), X⊆G ∧ Y⊆G ∧ matching X ∧ matching Y ∧
      X.card=s+1 ∧ Y.card=s ∧ X.sum w=v ∧ Y.sum w=u := by
  obtain ⟨X,Y,xg,yg,xm,ym,xc,yc,eq⟩ := move am bm ag bg (by omega) w
  have hx := hv.2 X xg xm (by omega)
  have hy := hu.2 Y yg ym (by omega)
  exact ⟨X,Y,xg,yg,xm,ym,by omega,by omega,by omega,by omega⟩

end MatchingExchange.Edges

namespace MatchingExchange.Prices
open Finset
open MatchingExchange.Edges

def slope (v : Nat → ℤ) (i : Nat) : ℤ := v (i+1) - v i

theorem descending {v : Nat → ℤ} {N : Nat}
    (cv : ∀ i, i+2 ≤ N → v i+v (i+2) ≤ 2*v (i+1))
    {i j : Nat} (le : i ≤ j) (hj : j+1 ≤ N) : slope v j ≤ slope v i := by
  induction j with
  | zero =>
    have : i=0 := by omega
    simp [this]
  | succ j ih =>
    by_cases eq : i=j+1
    · simp [eq]
    · have later := cv j (by omega)
      have earlier := ih (by omega) (by omega)
      unfold slope at *
      change v (j+2)-v (j+1) ≤ v (i+1)-v i
      omega

theorem supporting {v : Nat → ℤ} {N s : Nat} (hs : s ≤ N)
    (cv : ∀ i, i+2 ≤ N → v i+v (i+2) ≤ 2*v (i+1)) :
    ∃ price : ℤ, ∀ t ≤ N, v t-price*(t:ℤ) ≤ v s-price*(s:ℤ) := by
  by_cases first : s=0
  · subst s
    refine ⟨slope v 0,?_⟩
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro bound
      have prev := ih (by omega)
      have grd := descending cv (Nat.zero_le t) bound
      change v (t+1) - v t ≤ slope v 0 at grd
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,sub_zero,mul_add,mul_one] at prev ⊢
      linarith
  · let d := slope v (s-1)
    refine ⟨d,?_⟩
    have rise (i : Nat) (below : i < s) :
        v i-d*(i:ℤ) ≤ v (i+1)-d*((i+1:Nat):ℤ) := by
      have h : d ≤ slope v i := descending cv (show i ≤ s-1 by omega) (by omega)
      unfold slope at h
      simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      linarith
    have fall (i : Nat) (above : s ≤ i) (hi : i+1 ≤ N) :
        v (i+1)-d*((i+1:Nat):ℤ) ≤ v i-d*(i:ℤ) := by
      have h : slope v i ≤ d := descending cv (show s-1 ≤ i by omega) hi
      unfold slope at h
      simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      linarith
    intro t ht
    rcases le_total t s with left|right
    · have walk (j : Nat) (hj : t+j ≤ s) : v t-d*(t:ℤ) ≤ v (t+j)-d*((t+j:Nat):ℤ) := by
        induction j with
        | zero => simp
        | succ j ih => exact (ih (by omega)).trans (rise (t+j) (by omega))
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le left
      exact walk j (by omega)
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le right
      induction j with
      | zero => simp
      | succ j ih => exact (fall (s+j) (by omega) ht).trans (ih (by omega) (by omega))

def penalize {n : Nat} (w : E n → ℤ) (price : ℤ) (e : E n) := w e-price

theorem scalar {n N s : Nat} (G : Finset (E n)) (w : E n → ℤ) (v : Nat → ℤ)
    (hs : s ≤ N) (present : ∀ i ≤ N, best G w i (v i))
    (upper : ∀ M ⊆ G, matching M → M.card ≤ N) :
    ∃ price : ℤ, ∀ M⊆G, matching M →
      M.sum (penalize w price) ≤ v s-price*(s:ℤ) := by
  obtain ⟨price,support⟩ := supporting hs (v:=v) (fun i hi =>
    concave (present i (by omega)) (present (i+1) (by omega)) (present (i+2) hi))
  refine ⟨price,?_⟩
  intro M sub matchM
  have hi := upper M sub matchM
  have hw := (present M.card hi).2 M sub matchM rfl
  have hc := support M.card hi
  change (∑ e ∈ M, (w e-price)) ≤ _
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith [mul_comm (M.card:ℤ) price]

end MatchingExchange.Prices

namespace MatchingExchange.Prices
open Finset MatchingExchange.Edges

theorem boundedSupport {v : Nat→ℤ} {s N : Nat} (hs : s ≤ N) {m : ℤ} (m0 : 0 ≤ m)
    (spread : ∀ i ≤ N, ∀ j ≤ N, v i-v j ≤ m)
    (cv : ∀ i, i+2 ≤ N → v i+v (i+2)≤2*v (i+1)) :
    ∃ p ∈ Icc (-m) m, ∀ t ≤ N, v t-p*(t:ℤ)≤v s-p*(s:ℤ) := by
  obtain ⟨p,sup⟩ := supporting hs cv
  by_cases hi : m < p
  · have zero : s=0 := by
      by_contra h
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      have cmp := sup i (by omega)
      have ran := spread (i+1) hs i (by omega)
      push_cast at cmp
      nlinarith
    subst s
    refine ⟨m,mem_Icc.mpr ⟨by omega,le_refl _⟩,?_⟩
    intro t ht
    by_cases z : t=0
    · rw [z]
    · have amt : (1:ℤ)≤t := by exact_mod_cast (show 1 ≤ t by omega)
      have paid := mul_le_mul_of_nonneg_left amt m0
      have ran := spread t ht 0 (Nat.zero_le _)
      simp only [Nat.cast_zero,mul_zero,sub_zero]
      linarith
  by_cases lo : p < -m
  · have last : s=N := by
      by_contra h
      have next : s+1 ≤ N := by omega
      have cmp := sup (s+1) next
      have ran := spread s hs (s+1) next
      push_cast at cmp
      nlinarith
    subst N
    refine ⟨-m,mem_Icc.mpr ⟨le_refl _,by omega⟩,?_⟩
    intro t ht
    by_cases z : t=s
    · rw [z]
    · have amt : (t:ℤ)+1≤(s:ℤ) := by exact_mod_cast (show t+1 ≤ s by omega)
      have paid := mul_le_mul_of_nonneg_left amt m0
      have ran := spread t ht s (le_refl _)
      nlinarith
  exact ⟨p,mem_Icc.mpr ⟨by omega,by omega⟩,sup⟩

end MatchingExchange.Prices

namespace MatchingExchange.Spectrum
open Finset MatchingExchange.Edges MatchingExchange.Prices

structure PrimalValue {n : Nat} (G : Finset (E n)) (w : E n → ℤ) (v : ℤ) : Prop where
  attained : ∃ A⊆G, matching A ∧ A.sum w=v
  upper : ∀ A⊆G, matching A → A.sum w ≤ v

theorem hasSize {n : Nat} (G : Finset (E n)) {N : Nat}
    (cap : PrimalValue G (fun _ => (1:ℤ)) (N:ℤ)) (s : Nat) :
    s ≤ N ↔ ∃ A⊆G, matching A ∧ A.card=s := by
  constructor
  · intro h
    obtain ⟨A,ha,hm,eq⟩ := cap.attained
    have nA : A.card=N := by exact_mod_cast (by simpa using eq : (A.card:ℤ)=(N:ℤ))
    obtain ⟨B,bA,bc⟩ := exists_subset_card_eq (show s ≤ A.card by omega)
    exact ⟨B,bA.trans ha,subsetValid hm bA,bc⟩
  · rintro ⟨A,ha,hm,rfl⟩
    have hh : (A.card:ℤ)≤(N:ℤ) := by simpa using cap.upper A ha hm
    exact_mod_cast hh

theorem selectValue {n : Nat} (G : Finset (E n)) (w : E n→ℤ) {N : Nat}
    (cap : PrimalValue G (fun _ => (1:ℤ)) (N:ℤ)) :
    ∃ v : Nat→ℤ, ∀ s ≤ N, best G w s (v s) := by
  classical
  have make (s : Nat) (hs : s ≤ N) : ∃ v, best G w s v := by
    let valid := G.powerset.filter fun M => matching M ∧ M.card=s
    obtain ⟨A,ha,hm,hc⟩ := (hasSize G cap s).mp hs
    have hA : A∈valid := mem_filter.mpr ⟨mem_powerset.mpr ha,hm,hc⟩
    obtain ⟨B,mem,highest⟩ := exists_max_image valid (fun M => M.sum w) ⟨A,hA⟩
    obtain ⟨sub,hB,c⟩ := mem_filter.mp mem
    refine ⟨B.sum w,⟨B,mem_powerset.mp sub,hB,c,rfl⟩,?_⟩
    intro M mg mm ms
    exact highest M (mem_filter.mpr ⟨mem_powerset.mpr mg,mm,ms⟩)
  refine ⟨fun s => if hs : s ≤ N then Classical.choose (make s hs) else 0,?_⟩
  intro s hs
  simpa only [dif_pos hs] using Classical.choose_spec (make s hs)

theorem recoverThreshold {n N : Nat} (G : Finset (E n)) (w : E n→ℤ)
    (cap : PrimalValue G (fun _ => (1:ℤ)) (N:ℤ)) (s : Nat) (hs : s ≤ N)
    (m : ℤ) (m0 : 0 ≤ m)
    (osc : ∀ A⊆G, matching A → ∀ B⊆G, matching B → A.sum w-B.sum w ≤ m)
    (opt : ℤ→ℤ)
    (spec : ∀ p∈Icc (-m) m, PrimalValue G (penalize w p) (opt p))
    (t : ℤ) : (∃ A⊆G, matching A ∧ A.card=s ∧ t ≤ A.sum w) ↔
      ∀ p∈Icc (-m) m, t ≤ opt p+p*(s:ℤ) := by
  obtain ⟨v,hv⟩ := selectValue G w cap
  have spread : ∀ i ≤ N, ∀ j ≤ N, v i-v j ≤ m := by
    intro i hi j hj
    obtain ⟨A,ha,hm,_,aw⟩ := (hv i hi).1
    obtain ⟨B,hb,bm,_,bw⟩ := (hv j hj).1
    rw [←aw,←bw]
    exact osc A ha hm B hb bm
  obtain ⟨p,hp,support⟩ := boundedSupport (s:=s) hs m0 spread (fun i hi =>
    concave (hv i (by omega)) (hv (i+1) (by omega)) (hv (i+2) hi))
  have sum_eq (M : Finset (E n)) (d : ℤ) :
      M.sum (penalize w d)=M.sum w-d*(M.card:ℤ) := by
    change (∑ e ∈ M, (w e-d)) = _
    simp [Finset.sum_sub_distrib,nsmul_eq_mul,mul_comm]
  constructor
  · rintro ⟨A,ha,hm,hc,hw⟩ d hd
    have up := (spec d hd).upper A ha hm
    rw [sum_eq,hc] at up
    omega
  · intro all
    obtain ⟨X,xg,xm,xw⟩ := (spec p hp).attained
    have xN := (hasSize G cap X.card).mpr ⟨X,xg,xm,rfl⟩
    have bestX := (hv X.card xN).2 X xg xm rfl
    have le := support X.card xN
    have bound := all p hp
    rw [sum_eq] at xw
    obtain ⟨A,ha,hm,hc,hw⟩ := (hv s hs).1
    exact ⟨A,ha,hm,hc,by omega⟩

end MatchingExchange.Spectrum
