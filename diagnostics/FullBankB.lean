import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768
namespace Probe60323.P
abbrev V := Fin 4 → ZMod 2

def detects (x : V) : Prop :=
  x 0 + x 3 + x 0 * x 3 - x 1 * x 2 ≠ 0

instance (x : V) : Decidable (detects x) := inferInstanceAs (Decidable (_ ≠ _))

abbrev IJ := Fin 1 × Fin 2

def named (v : V) (i j : IJ) : ZMod 2 :=
  ![![v 0, v 1], ![v 2, v 3]] i.2 j.2

noncomputable def oneMinor (v : V) (J : Finset IJ) : ZMod 2 :=
  Matrix.det (Matrix.of (named v) |>.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))

theorem all_minors : ∀ v : V,
    (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter
       (fun J => J.image Prod.fst = Finset.univ)), oneMinor v J) ≠ 0 ↔ detects v := by decide

def pack (H : Matrix IJ IJ (ZMod 2)) : V :=
  ![H (0,0) (0,0), H (0,0) (0,1), H (0,1) (0,0), H (0,1) (0,1)]

theorem named_pack (H : Matrix IJ IJ (ZMod 2)) : Matrix.of (named (pack H)) = H := by
  ext ⟨i,j⟩ ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

theorem minor_iff (H : Matrix IJ IJ (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter (fun J => J.image Prod.fst = U)),
        Matrix.det (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0)
      ↔ detects (pack H) := by
  have h := all_minors (pack H)
  simp only [oneMinor, named_pack] at h
  constructor
  · rintro ⟨U, hU, hsum⟩
    have he : U = Finset.univ := by
      obtain ⟨a, ha⟩ := hU
      apply Finset.eq_univ_of_forall
      intro x
      rwa [Subsingleton.elim x a]
    exact h.mp (he ▸ hsum)
  · intro hp
    exact ⟨Finset.univ, Finset.univ_nonempty, h.mpr hp⟩



noncomputable def detector {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) : K →ₗ[ZMod 2] V :=
  LinearMap.pi ![(f 0).comp (LinearMap.mulRight _ (u 0)),
    (f 0).comp (LinearMap.mulRight _ (u 1)), (f 1).comp (LinearMap.mulRight _ (u 0)),
    (f 1).comp (LinearMap.mulRight _ (u 1))]

theorem detector_apply {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (x : K) :
    detector u f x = ![f 0 (x*u 0), f 0 (x*u 1), f 1 (x*u 0), f 1 (x*u 1)] := by
  ext i
  fin_cases i <;> rfl

def admissible {K : Type} [Field K] [Algebra (ZMod 2) K] (Z : Finset K) : Prop :=
  (0 : K) ∉ Z ∧ ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Z, detects (detector u f z⁻¹)



variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
noncomputable def score (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2) (x : K) : ZMod 2 :=
  let a := f 0 (x*u 0)
  let b := f 0 (x*u 1)
  let c := f 1 (x*u 0)
  let d := f 1 (x*u 1)
  a+d+a*d+b*c

theorem visible_score (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2) (x : K) :
    detects (detector u f x) ↔ score u f x ≠ 0 := by
  rw [detector_apply]
  change (_+_+_*_ - _*_:ZMod 2) ≠ 0 ↔ _
  simp [score,sub_eq_add_neg,CharTwo.neg_eq]

theorem score_zero (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2) : score u f 0=0 := by
  simp [score]

theorem profile [DecidableEq K] {s : Finset K} (maximal : (0:K) ∉ s ∧ admissible s ∧
      ∀ z, z≠0 → z∉s → ¬admissible (insert z s)) :
    ∃ (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2),
      ∀ z, z ∈ s ↔ score u f z⁻¹ ≠ 0 := by
  obtain ⟨h0,⟨_,u,f,yes⟩,maxi⟩ := maximal
  refine ⟨u,f,fun z => ⟨fun hz => (visible_score _ _ _).mp (yes z hz),?_⟩⟩
  intro seen
  have nz : z ≠ 0 := by
    rintro rfl
    simpa [score_zero] using seen
  by_contra miss
  apply maxi z nz miss
  refine ⟨by simpa [nz.symm] using h0, u,f,?_⟩
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl|h
  · exact (visible_score _ _ _).mpr seen
  · exact yes _ h
end Probe60323.P
theorem Probe60323.profiles :
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 → ∀ basis bit, bit ≠ 0 → ∀ s, maximal basis bit s →
    ∃ (u : Fin 2 → K) (f : Fin 2 → K →ₗ[F] F), ∀ z,
      z ∈ s ↔ Probe60323.P.score u f z⁻¹ ≠ 0
:= by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd basis bit hbit s maximalS
  change (0:K) ∉ s ∧ serves basis bit s ∧ _ at maximalS
  have char (Z : Finset K) (h0 : (0:K) ∉ Z) : serves basis bit Z ↔ Probe60323.P.admissible Z := by
    change _ ↔ (_ ∧ _)
    rw [show serves basis bit Z ↔ _ from PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Z h0]
    constructor
    · rintro ⟨u,f,hh⟩
      refine ⟨h0,(fun j => u (0,j)),(fun i => f (0,i)),?_⟩
      intro z hz
      rw [Probe60323.P.detector_apply]
      exact (Probe60323.P.minor_iff _).mp (hh z hz)
    · rintro ⟨_,u,f,hh⟩
      refine ⟨(fun j => u j.2),(fun i=>f i.2),?_⟩
      intro z hz
      apply (Probe60323.P.minor_iff _).mpr
      simpa only [Probe60323.P.detector_apply, Probe60323.P.pack] using hh z hz
  apply Probe60323.P.profile
  refine ⟨maximalS.1,(char _ maximalS.1).mp maximalS.2.1,?_⟩
  intro z hz miss had
  exact maximalS.2.2 z hz miss ((char _ had.1).mpr had)

namespace Probe60323.Q
variable {A : Type*} [AddCommGroup A]
abbrev F := ZMod 2
def diff (f : A → F) (v x : A) := f (x+v) - f x
def deg : Nat → (A → F) → Prop
  | 0, f => ∀ x y, f x=f y
  | n+1, f => ∀ v, deg n (diff f v)

theorem const (n : Nat) (c : F) : deg n (fun _ : A => c) := by
  induction n generalizing c with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro v
    change deg n (fun _ : A => c-c)
    simpa only [sub_self] using ih 0

theorem shift {f : A → F} (n : Nat) (h : deg n f) (u : A) : deg n (fun x => f (x+u)) := by
  induction n generalizing f with
  | zero => intro x y; exact h _ _
  | succ n ih =>
    intro v
    change deg n (fun x => f (x+v+u)-f (x+u))
    simpa only [diff, add_right_comm _ v u] using ih (f:=diff f v) (h v)

theorem plus {f g : A → F} (n : Nat) (h : deg n f) (j : deg n g) :
    deg n (fun x => f x+g x) := by
  induction n generalizing f g with
  | zero => intro x y; exact congrArg₂ (·+·) (h x y) (j x y)
  | succ n ih =>
    intro v
    convert ih (h v) (j v) using 1
    funext x
    dsimp only [diff]
    ring

theorem timesConst {f : A → F} (n : Nat) (c : F) (h : deg n f) : deg n (fun x => c*f x) := by
  induction n generalizing f with
  | zero => intro x y; exact congrArg (c*·) (h x y)
  | succ n ih =>
    intro v
    convert ih (h v) using 1
    funext x
    dsimp only [diff]
    ring

theorem promote {f : A → F} (n : Nat) (h : deg n f) : deg (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro v
    have ee : diff f v = fun _ => 0 := by funext x; simp [diff,h (x+v) x]
    rw [ee]
    exact const 0 0
  | succ n ih => exact fun v => ih (h v)

theorem mul {f g : A → F} (m n : Nat) (h : deg m f) (j : deg n g) :
    deg (m+n) (fun x => f x*g x) := by
  match m, n with
  | 0, n =>
    have hh (x : A) : f x = f 0 := h x 0
    simpa only [Nat.zero_add,hh] using timesConst n (f 0) j
  | m+1, 0 =>
    have jj (x : A) : g x = g 0 := j x 0
    simpa only [Nat.add_zero,jj,mul_comm (g 0)] using timesConst (m+1) (g 0) h
  | m+1, n+1 =>
    intro v
    have h₁ := mul m (n+1) (h v) (shift (n+1) j v)
    have h₂ := mul (m+1) n h (j v)
    have sum := plus (m+1+n) (by simpa only [Nat.add_succ,Nat.succ_add] using h₁) h₂
    convert sum using 1
    funext x
    dsimp only [diff]
    ring
termination_by m+n

theorem linear [Module F A] (l : A →ₗ[F] F) : deg 1 l := by
  intro v x y
  simp [diff,map_add]

theorem detector [Module F A] (a b c d : A →ₗ[F] F) :
    deg 2 (fun x => a x+d x+a x*d x+b x*c x) :=
  plus 2 (plus 2 (promote 1 (plus 1 (linear a) (linear d))) (mul 1 1 (linear a) (linear d)))
    (mul 1 1 (linear b) (linear c))

theorem diff_count [Fintype A] (f : A → F) (v : A) :
    (Finset.univ.filter (fun x => diff f v x ≠ 0)).card ≤ 2*(Finset.univ.filter (fun x => f x ≠ 0)).card := by
  classical
  let S := Finset.univ.filter (fun x => f x ≠ 0)
  have h : Finset.univ.filter (fun x => diff f v x ≠ 0) ⊆ S ∪ S.image (fun y => y-v) := by
    intro x hx
    by_cases hh : f x ≠ 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    · have ff : f (x+v) ≠ 0 := by
        intro hv
        exact (Finset.mem_filter.mp hx).2 (by simp [diff,hv,not_not.mp hh])
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x+v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ff⟩, by simp⟩)
  have h₁ := Finset.card_le_card h
  have h₂ := Finset.card_union_le S (S.image (fun y => y-v))
  have h₃ : (S.image (fun y => y-v)).card ≤ S.card := Finset.card_image_le
  change _ ≤ 2*S.card
  omega

theorem distance [Fintype A] {f : A → F} (d : Nat) (h : deg d f) (nz : ∃ x, f x ≠ 0) :
    Fintype.card A ≤ 2^d*(Finset.univ.filter (fun x => f x≠0)).card := by
  induction d generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := nz
    have on (y : A) : f y ≠ 0 := by rwa [h y x]
    simp [on]
  | succ d ih =>
    by_cases constant : ∀ x y, f x=f y
    · obtain ⟨x,hx⟩ := nz
      have on (y : A) : f y ≠ 0 := by rwa [constant y x]
      rw [Finset.filter_true_of_mem (fun x _ => on x), Finset.card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · push_neg at constant
      obtain ⟨x,y,hxy⟩ := constant
      have dn : diff f (y-x) x ≠ 0 := by
        simpa [diff,add_sub_cancel_left,sub_ne_zero] using Ne.symm hxy
      have b := ih (h (y-x)) ⟨x,dn⟩
      have c := Nat.mul_le_mul_left (2^d) (diff_count f (y-x))
      rw [pow_succ]
      simpa only [Nat.mul_assoc] using b.trans c

end Probe60323.Q

namespace Probe60323
open Finset
section
variable {α : Type*} [DecidableEq α]
def MaximalIn (Ω : Finset α) (P : Finset α → Prop) (s : Finset α) : Prop :=
  s ⊆ Ω ∧ P s ∧ ∀ x ∈ Ω, x ∉ s → ¬P (insert x s)

theorem extend {Ω : Finset α} {P : Finset α → Prop} (hered : ∀ {a b}, a ⊆ b → P b → P a)
    {s : Finset α} (hs : s ⊆ Ω) (ok : P s) : ∃ y, MaximalIn Ω P y ∧ s ⊆ y := by
  classical
  let A := Ω.powerset.filter fun y => s ⊆ y ∧ P y
  have h : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,Finset.Subset.rfl,ok⟩
  obtain ⟨y,hy,largest⟩ := A.exists_max_image Finset.card ⟨s,h⟩
  obtain ⟨hΩ,sub,Py⟩ := Finset.mem_filter.mp hy
  refine ⟨y,⟨Finset.mem_powerset.mp hΩ,Py,?_⟩,sub⟩
  intro x hx nx good
  have member : insert x y ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx (Finset.mem_powerset.mp hΩ)),
      sub.trans (Finset.subset_insert _ _),good⟩
  have bad := largest _ member
  rw [Finset.card_insert_of_notMem nx] at bad
  omega

theorem erosion {Ω u : Finset α} {e : Nat} {P : Finset α → Prop}
    (hered : ∀ {a b}, a ⊆ b → P b → P a) :
    (∀ s, MaximalIn Ω P s → ∀ E : Finset α, E.card ≤ e → ∀ T ⊆ Ω,
      (P (((u ∩ s) \ E) ∪ T) ↔ T ⊆ s)) ↔
    (∀ s y, MaximalIn Ω P s → MaximalIn Ω P y → y ≠ s →
       e < ((u ∩ s) \ y).card) := by
  classical
  constructor
  · intro robust s y hs hy ne
    by_contra! small
    have kle : (u ∩ s) \ ((u ∩ s) \ y) ⊆ y := by
      intro x hx
      obtain ⟨h,miss⟩ := Finset.mem_sdiff.mp hx
      by_contra ny
      exact miss (Finset.mem_sdiff.mpr ⟨h,ny⟩)
    have united : P (((u ∩ s) \ ((u ∩ s) \ y)) ∪ y) :=
      hered (Finset.union_subset kle Finset.Subset.rfl) hy.2.1
    have ys := (robust s hs _ small y hy.1).mp united
    apply ne
    apply Finset.Subset.antisymm ys
    intro x hx
    by_contra nx
    exact hy.2.2 x (hs.1 hx) nx (hered (Finset.insert_subset hx ys) hs.2.1)
  · intro sep s hs E he T hT
    constructor
    · intro serves
      have coreΩ : (u ∩ s) \ E ⊆ Ω := fun x hx => hs.1 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
      obtain ⟨y,hy,hsub⟩ := extend hered (Finset.union_subset coreΩ hT) serves
      have eq : y = s := by
        by_contra ne
        have contained : (u ∩ s) \ y ⊆ E := by
          intro x hx
          obtain ⟨good,nx⟩ := Finset.mem_sdiff.mp hx
          by_contra miss
          exact nx (hsub (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨good,miss⟩)))
        have big := sep s y hs hy ne
        have sm := Finset.card_le_card contained
        omega
      subst y
      exact fun x hx => hsub (Finset.mem_union_right _ hx)
    · intro sub
      exact hered (Finset.union_subset (fun x hx => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2) sub) hs.2.1
end
end Probe60323

namespace Probe60323
open Finset
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]

theorem score_deg (u : Fin 2 → K) (f : Fin 2 → K →ₗ[ZMod 2] ZMod 2) :
    Q.deg 2 (P.score u f) := Q.detector
      ((f 0).comp (LinearMap.mulRight _ (u 0))) ((f 0).comp (LinearMap.mulRight _ (u 1)))
      ((f 1).comp (LinearMap.mulRight _ (u 0))) ((f 1).comp (LinearMap.mulRight _ (u 1)))

theorem directed [Fintype K] [DecidableEq K] (k : Nat) (hk : 4 ≤ k) (hc : Fintype.card K = 2^k)
    (s y : Finset K) (A B : K → ZMod 2) (da : Q.deg 2 A) (db : Q.deg 2 B)
    (aspec : ∀ z, z ∈ s ↔ A z⁻¹ ≠ 0) (bspec : ∀ z, z ∈ y ↔ B z⁻¹ ≠ 0)
    (differs : ¬s ⊆ y) : 2^(k-4) ≤ (s \ y).card := by
  classical
  let D := fun x => A x * (1+B x)
  have dg : Q.deg 4 D := Q.mul 2 2 da (Q.plus 2 (Q.const 2 1) db)
  have char (x : K) : D x ≠ 0 ↔ x⁻¹ ∈ s \ y := by
    rw [Finset.mem_sdiff,aspec,bspec,inv_inv]
    change (_*(_+_) ≠ 0) ↔ _
    exact (by decide : ∀ a b : ZMod 2, a*(1+b) ≠ 0 ↔ a ≠ 0 ∧ ¬b ≠ 0) _ _
  obtain ⟨x,hx,hy⟩ := Finset.not_subset.mp differs
  have nz : ∃ w, D w ≠ 0 := ⟨x⁻¹, (char _).mpr (by simpa using Finset.mem_sdiff.mpr ⟨hx,hy⟩)⟩
  have eq : Finset.univ.filter (fun x => D x ≠ 0) = (s \ y).image Inv.inv := by
    ext z
    simp [char, Finset.mem_image, inv_eq_iff_eq_inv, eq_comm]
  have bd := Q.distance 4 dg nz
  rw [hc,eq,Finset.card_image_of_injective _ inv_injective,show k = (k-4)+4 by omega,pow_add] at bd
  norm_num at bd
  omega

theorem omitted_bound {α : Type*} [DecidableEq α] {Ω u s y : Finset α} (hs : s ⊆ Ω) :
    (s \ y).card ≤ ((u ∩ s) \ y).card + (Ω \ u).card := by
  classical
  have sub : s \ y ⊆ ((u ∩ s) \ y) ∪ (Ω \ u) := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hx
    by_cases c : x ∈ u
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨c,a⟩,b⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hs a,c⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
end Probe60323

theorem Probe60323.constructive :
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 → ∀ t : ℕ, 2*t+5 ≤ k →
    let delta : ℕ := 2^(k-4)
    let e := delta-1-t
    let robust := fun (U : Finset K) =>
      (0 : K) ∉ U ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ S : Finset K, maximal basis bit S →
          ∀ E : Finset K, E.card ≤ e → ∀ T : Finset K, (0 : K) ∉ T →
            (serves basis bit (((U ∩ S) \ E) ∪ T) ↔ T ⊆ S)
    ∀ U : Finset K, (0:K) ∉ U → Nat.card {x : K // x≠0 ∧ x∉U} ≤ t → robust U
:= by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd t room delta e robust U hU omit
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  let Ω := (Finset.univ : Finset K).erase 0
  have Ωiff (Z : Finset K) : Z ⊆ Ω ↔ (0:K) ∉ Z := by
    simp only [Finset.subset_iff,Ω,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro h hz
      exact h hz rfl
    · intro h z hz e
      exact h (e ▸ hz)
  have lost : (Ω \ U).card ≤ t := by
    have eq : Ω \ U = Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ∉ U) := by ext; simp [Ω]
    rw [eq]
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using omit
  refine ⟨hU,?_⟩
  intro basis bit hbit
  let P := serves basis bit
  have down {a b : Finset K} (h : a ⊆ b) (good : P b) : P a := by
    obtain ⟨p,T,ok,hh⟩ := good
    exact ⟨p,T,ok,fun z hz => hh z (h hz)⟩
  have maxiff (Z : Finset K) : Probe60323.MaximalIn Ω P Z ↔ maximal basis bit Z := by
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    rw [Ωiff]
    simp [Ω,P]
  have sep : ∀ S Y, Probe60323.MaximalIn Ω P S → Probe60323.MaximalIn Ω P Y → Y ≠ S →
      e < ((U ∩ S) \ Y).card := by
    intro S Y hs hy ny
    have notsub : ¬S ⊆ Y := by
      intro sy
      apply ny
      apply Finset.Subset.antisymm _ sy
      intro x hx
      by_contra miss
      exact hs.2.2 x (hy.1 hx) miss (down (Finset.insert_subset hx sy) hy.2.1)
    obtain ⟨u,f,hu⟩ := Probe60323.profiles K odd basis bit hbit S ((maxiff S).mp hs)
    obtain ⟨v,g,hv⟩ := Probe60323.profiles K odd basis bit hbit Y ((maxiff Y).mp hy)
    have q : Fintype.card K = 2^k := by rw [Module.card_fintype basis,ZMod.card,Fintype.card_fin]
    have bound := Probe60323.directed k (by omega) q S Y _ _ (Probe60323.score_deg u f) (Probe60323.score_deg v g) hu hv notsub
    have small := Probe60323.omitted_bound (u:=U) (y:=Y) hs.1
    have tt : t < 2^(k-4) := by
      have hp := Nat.lt_two_pow_self (n:=k-4)
      omega
    dsimp [e,delta]
    omega
  intro S hs E he T hT
  exact (Probe60323.erosion (Ω:=Ω) (u:=U) (e:=e) down).mpr sep S ((maxiff _).mpr hs) E he T ((Ωiff _).mpr hT)
