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



def form4 (a : V) : V →ₗ[ZMod 2] ZMod 2 where
  toFun := dot4 a
  map_add' x y := by simp [dot4, mul_add]; ring
  map_smul' c x := by simp [dot4]; ring

theorem separate_omission : ∀ z : V, detects z →
    ∃ a ∈ (Finset.univ : Finset V), ∃ b ∈ (Finset.univ : Finset V),
      ∀ x : V, detects x → x ≠ z → dot4 a x ≠ 0 ∨ dot4 b x ≠ 0 := by decide

theorem forms_on_sample (S : Finset V) (hs : S ⊆ visible) (hn : ¬ visible ⊆ S) :
    ∃ (a b : V →ₗ[ZMod 2] ZMod 2), ∀ x ∈ S, a x ≠ 0 ∨ b x ≠ 0 := by
  obtain ⟨z, hz, hnz⟩ := Finset.not_subset.mp hn
  obtain ⟨a, _, b, _, hab⟩ := separate_omission z (Finset.mem_filter.mp hz).2
  exact ⟨form4 a, form4 b, fun x hx => hab x (Finset.mem_filter.mp (hs hx)).2
    (fun e => hnz (e ▸ hx))⟩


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

theorem profile {s : Finset K} (maximal : (0:K) ∉ s ∧ admissible s ∧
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
