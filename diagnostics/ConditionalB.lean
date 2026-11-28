import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace Probe60323
open Finset

def budget (t : Nat) : Nat :=
  if h : t = 0 then 0 else t + budget (t/2)
termination_by t
decreasing_by omega

private def wt {α C : Type*} (w : C → α → Bool) (s : Finset α) (c : C) : Nat :=
  (s.filter (fun x => w c x = true)).card

private theorem split_card {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Bool) :
    (s.filter (fun x => f x = true)).card + (s.filter (fun x => f x = false)).card = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    cases h : f a <;> simp [Finset.filter_insert,h,ha,Finset.mem_filter] <;> omega

private theorem weight_identity {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → Bool) :
    (s.filter (fun x => g x = true)).card +
    (s.filter (fun x => xor (f x) (g x) = true)).card =
    (s.filter (fun x => f x = true)).card +
    2*((s.filter (fun x => f x = false)).filter (fun x => g x = true)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    cases hf : f a <;> cases hg : g a <;>
      simp [Finset.filter_insert,hf,hg,ha,Finset.mem_filter] at ih ⊢ <;> omega

theorem code_bound {α C : Type*} [DecidableEq α] [Nonempty C] (w : C → α → Bool)
    (add : ∀ a b, ∃ c, ∀ x, w c x = xor (w a x) (w b x)) (t : Nat) (s : Finset α)
    (detect : ∀ x ∈ s, ∃ c, w c x = true) (small : ∀ c, (s.filter (fun x => w c x = true)).card ≤ t) :
    s.card ≤ budget t := by
  classical
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases ht : t=0
    · subst t
      have hs : s = ∅ := by
        by_contra hs
        obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        obtain ⟨c,hc⟩ := detect x hx
        have nn : (s.filter (fun x => w c x = true)).Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,hc⟩⟩
        have := Finset.card_pos.mpr nn
        have := small c
        omega
      simp [hs]
    · let S := s.powerset.filter fun A => ∃ c, A = s.filter (fun x => w c x = true)
      have hm (c : C) : s.filter (fun x => w c x = true) ∈ S := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), c,rfl⟩
      obtain ⟨A,hA,large⟩ := S.exists_max_image Finset.card ⟨_,hm (Classical.arbitrary C)⟩
      obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hA).2
      subst A
      let rest := s.filter (fun x => w a x = false)
      have resBound (b : C) : (rest.filter (fun x => w b x=true)).card ≤ t/2 := by
        obtain ⟨c,hc⟩ := add a b
        have id := weight_identity s (w a) (w b)
        have cmpb := large _ (hm b)
        have cmpc := large _ (hm c)
        have heq : (fun x => xor (w a x) (w b x)) = w c := funext (fun x => (hc x).symm)
        simp only [← heq] at cmpc
        have cap := small a
        dsimp [rest]
        omega
      have sub := ih (t/2) (by omega) rest (fun x hx => detect x (Finset.mem_filter.mp hx).1) resBound
      have hsum := split_card s (w a)
      have cap := small a
      change (s.filter (fun x => w a x = false)).card ≤ budget (t/2) at sub
      rw [budget]; simp only [ht, ↓reduceDIte, ↓reduceIte]
      omega
theorem score (t : Nat) : budget t + t.bitIndices.length = 2*t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases z : t=0
    · subst t
      simp [budget,Nat.bitIndices_zero]
    · have prev := ih (t/2) (by omega)
      have unfoldBudget : budget t = t+budget (t/2) := by rw [budget]; simp only [z, ↓reduceDIte, ↓reduceIte]
      rw [unfoldBudget]
      by_cases odd : t%2=0
      · have e : 2*(t/2)=t := by omega
        have bits := Nat.bitIndices_two_mul (t/2)
        rw [e] at bits
        rw [bits,List.length_map]
        omega
      · have e : 2*(t/2)+1=t := by omega
        have bits := Nat.bitIndices_two_mul_add_one (t/2)
        rw [e] at bits
        simp only [bits,List.length_cons,List.length_map]
        omega

theorem dims (L : List Nat) :
    (L.map (fun i => i+1)).sum ≤ (L.map (fun i => 2^i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons]
    have hi := Nat.lt_two_pow_self (n:=i)
    omega

theorem blockCard (L : List Nat) : (L.map (fun i => 2^(i+1)-1)).sum + L.length =
    2*(L.map (fun i => 2^i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,pow_succ] at ih ⊢
    have := Nat.two_pow_pos i
    omega

end Probe60323

namespace Probe60323.Blocks
abbrev F := ZMod 2

def Code {A : Type*} [AddCommGroup A] [Module F A] (s : Finset A) (q t : Nat) : Prop :=
  (0:A) ∉ s ∧ s.card = q ∧ ∀ f : A →ₗ[F] F, (s.filter (fun x => f x ≠ 0)).card ≤ t

theorem transfer {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module F A] [Module F B]
    [DecidableEq B] {s : Finset A} {q t} (h : Code s q t) (φ : A →ₗ[F] B) (hi : Function.Injective φ) :
    Code (s.image φ) q t := by
  classical
  refine ⟨?_,(Finset.card_image_of_injective _ hi).trans h.2.1,?_⟩
  · rintro bad
    obtain ⟨x,hx,hz⟩ := Finset.mem_image.mp bad
    exact h.1 ((hi (hz.trans φ.map_zero.symm)) ▸ hx)
  · intro f
    have eq : (s.image φ).filter (fun x => f x ≠ 0) =
        (s.filter (fun x => (f.comp φ) x ≠ 0)).image φ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image,LinearMap.comp_apply]
      constructor
      · rintro ⟨⟨a,ha,rfl⟩,hf⟩
        exact ⟨a,⟨ha,hf⟩,rfl⟩
      · rintro ⟨a,⟨ha,hf⟩,rfl⟩
        exact ⟨⟨a,ha,rfl⟩,hf⟩
    rw [eq,Finset.card_image_of_injective _ hi]
    exact h.2.2 _

theorem merge {A : Type*} [AddCommGroup A] [Module F A] [DecidableEq A] {s t : Finset A}
    {n m a b : Nat} (hs : Code s n a) (ht : Code t m b) (dis : Disjoint s t) :
    Code (s ∪ t) (n+m) (a+b) := by
  refine ⟨by simpa using And.intro hs.1 ht.1,?_,?_⟩
  · rw [Finset.card_union_of_disjoint dis,hs.2.1,ht.2.1]
  · intro f
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hs.2.2 f) (ht.2.2 f))

private theorem uniform {E : Type} [AddCommGroup E] [Module F E] [Fintype E]
    (q : E →ₗ[F] F) (hq : Function.Surjective q) (S : Finset F) :
    (Finset.univ.filter (fun x => q x ∈ S)).card * Fintype.card F = Fintype.card E * S.card := by
  classical
  let c := (Finset.univ.filter (fun x => q x = 0)).card
  have he (y : F) : (Finset.univ.filter (fun x => q x = y)).card = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range q (hq y) (hq 0)
  have hc (T : Finset F) : (Finset.univ.filter (fun x => q x ∈ T)).card = T.card * c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter]
    simp [he]
  have ht := hc Finset.univ
  simp at ht
  rw [hc, ht,show Fintype.card F = 2 by decide]
  ring

abbrev Space (d : Nat) := Fin d → F

theorem simplex (j : Nat) : Code ((Finset.univ : Finset (Space (j+1))).erase 0)
    (2^(j+1)-1) (2^j) := by
  classical
  have dim : Fintype.card (Space (j+1)) = 2^(j+1) := by simp [Space,F,ZMod.card]
  refine ⟨Finset.notMem_erase _ _,?_,?_⟩
  · simp [Finset.card_erase_of_mem,dim]
  · intro f
    by_cases zero : f=0
    · simp [zero]
    · have hx : ∃ x, f x ≠ 0 := by
        by_contra! z
        exact zero (LinearMap.ext z)
      obtain ⟨x,hx⟩ := hx
      have bin : ∀ c : F, c=0 ∨ c=1 := by decide
      have onto : Function.Surjective f := by
        intro c
        rcases bin c with rfl|rfl
        · exact ⟨0,f.map_zero⟩
        · exact ⟨x,(bin (f x)).resolve_left hx⟩
      have eq : ((Finset.univ : Finset (Space (j+1))).erase 0).filter (fun v => f v ≠ 0) =
          Finset.univ.filter (fun v => f v ∈ ({1}:Finset F)) := by
        ext v
        simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,true_and,Finset.mem_singleton]
        constructor
        · exact fun h => (bin _).resolve_left h.2
        · intro h
          refine ⟨?_,?_⟩
          · rintro rfl
            simpa using h
          · rw [h]; decide
      have z := uniform f onto ({1}:Finset F)
      rw [dim,show Fintype.card F=2 by decide,Finset.card_singleton,mul_one,pow_succ] at z
      rw [eq]
      omega

theorem family (L : List Nat) {A : Type} [AddCommGroup A] [Module F A]
    [FiniteDimensional F A] [DecidableEq A] (room : (L.map (fun j => j+1)).sum ≤ Module.finrank F A) :
    ∃ s : Finset A, Code s (L.map (fun j => 2^(j+1)-1)).sum (L.map (fun j => 2^j)).sum := by
  classical
  induction L generalizing A with
  | nil => exact ⟨∅,by simp [Code]⟩
  | cons j L ih =>
    let d := Module.finrank F A - (j+1)
    have enough : (L.map (fun j => j+1)).sum ≤ d := by
      simp only [List.map_cons,List.sum_cons] at room
      dsimp [d]; omega
    have dj : j+1 ≤ Module.finrank F A := by
      simp only [List.map_cons,List.sum_cons] at room
      omega
    obtain ⟨v,hv⟩ := ih (A:=Space d) (by simpa [Space] using enough)
    let e : (Space (j+1) × Space d) ≃ₗ[F] A := LinearEquiv.ofFinrankEq _ _ (by simp [Space,dj,d])
    let i := LinearMap.inl F (Space (j+1)) (Space d)
    let u := LinearMap.inr F (Space (j+1)) (Space d)
    have ia : Function.Injective i := by intro x y h; exact congrArg Prod.fst h
    have ib : Function.Injective u := by intro x y h; exact congrArg Prod.snd h
    let S := (Finset.univ : Finset (Space (j+1))).erase 0
    have hS := transfer (s:=S) (simplex j) i ia
    have hT := transfer hv u ib
    have apart : Disjoint (S.image i) (v.image u) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,h⟩ := Finset.mem_image.mp hy
      have zz : (0:Space (j+1))=a := congrArg Prod.fst h
      exact (Finset.mem_erase.mp ha).1 zz.symm
    exact ⟨_, transfer (merge hS hT apart) e.toLinearMap e.injective⟩
end Probe60323.Blocks
namespace Probe60323
open Finset

theorem omission_upper {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (s : Finset K) (t : Nat) (noZero : (0:K) ∉ s)
    (h : ∀ f : K →ₗ[ZMod 2] ZMod 2, (s.filter (fun x => f x ≠ 0)).card ≤ t) :
    s.card ≤ 2*t-t.bitIndices.length := by
  classical
  let b := Module.finBasis (ZMod 2) K
  let w := fun (f : K →ₗ[ZMod 2] ZMod 2) (x : K) => decide (f x ≠ 0)
  have add (f g : K →ₗ[ZMod 2] ZMod 2) : ∃ h, ∀ x, w h x = xor (w f x) (w g x) := by
    refine ⟨f+g,fun x => ?_⟩
    exact (by decide : ∀ a d : ZMod 2, decide (a+d ≠ 0) = xor (decide (a ≠ 0)) (decide (d ≠ 0))) _ _
  have detects (x : K) (hx : x ∈ s) : ∃ f, w f x=true := by
    by_contra! hh
    have hz : b.repr x = 0 := by
      ext j
      have eq := hh (b.coord j)
      simpa [w,Module.Basis.coord_apply] using eq
    exact noZero ((b.repr.injective (hz.trans b.repr.map_zero.symm)) ▸ hx)
  have bd := code_bound w add t s detects (fun f => by simpa [w] using h f)
  have sc := score t
  omega

theorem omission_optimal {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    [DecidableEq K] (t : Nat) (room : t ≤ Module.finrank (ZMod 2) K) :
    ∃ s : Finset K, Blocks.Code s (2*t-t.bitIndices.length) t := by
  have sum := Nat.sum_map_two_pow_bitIndices t
  have h := dims t.bitIndices
  rw [sum] at h
  obtain ⟨s,hs⟩ := Blocks.family (A:=K) t.bitIndices (h.trans room)
  have cnt := blockCard t.bitIndices
  rw [sum] at cnt hs
  have id : (t.bitIndices.map (fun j => 2^(j+1)-1)).sum = 2*t-t.bitIndices.length := by omega
  exact ⟨s,id ▸ hs⟩

theorem missing_min {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    [DecidableEq K] (t : Nat) (room : t ≤ Module.finrank (ZMod 2) K) (P : Finset K → Prop)
    (nonzero : ∀ U, P U → (0 : K) ∉ U)
    (criterion : ∀ U : Finset K, (0 : K) ∉ U →
      (P U ↔ ∀ f : K →ₗ[ZMod 2] ZMod 2, Nat.card {x : K // f x=1 ∧ x⁻¹ ∉ U} ≤ t)) :
    IsLeast {m : Nat | ∃ U : Finset K, P U ∧ U.card = m}
      (2^Module.finrank (ZMod 2) K - 1 - (2*t-t.bitIndices.length)) := by
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite K
  let Ω := (Finset.univ : Finset K).erase 0
  let omitted (U : Finset K) := Ω \ U.image Inv.inv
  have spec (U : Finset K) (x : K) : x ∈ omitted U ↔ x ≠ 0 ∧ x⁻¹ ∉ U := by
    simp [omitted,Ω,Finset.mem_image,inv_eq_iff_eq_inv,eq_comm]
  have dim : Fintype.card K = 2^Module.finrank (ZMod 2) K := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 2), ZMod.card]
  have sz (U : Finset K) (hU : (0:K) ∉ U) : (omitted U).card + U.card = 2^Module.finrank (ZMod 2) K-1 := by
    have sb : U.image Inv.inv ⊆ Ω := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨inv_ne_zero (fun eq => hU (eq ▸ hu)),Finset.mem_univ _⟩
    have card := Finset.card_sdiff_add_card_eq_card sb
    simpa [omitted,Ω,Finset.card_image_of_injective _ inv_injective,dim,Finset.card_erase_of_mem] using card
  have weights (U : Finset K) (f : K →ₗ[ZMod 2] ZMod 2) :
      ((omitted U).filter (fun x => f x≠0)).card = Nat.card {x : K // f x=1 ∧ x⁻¹ ∉ U} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter,spec,Finset.mem_univ,true_and]
    have bin : ∀ a : ZMod 2, a≠0 ↔ a=1 := by decide
    rw [bin]
    constructor
    · rintro ⟨⟨_,h⟩,q⟩; exact ⟨q,h⟩
    · rintro ⟨q,h⟩
      refine ⟨⟨?_,h⟩,q⟩
      rintro rfl
      simpa using q
  constructor
  · obtain ⟨s,h0,hcard,hsmall⟩ := omission_optimal (K:=K) t room
    let U := omitted s
    have hu : (0:K) ∉ U := fun hz => ((spec s 0).mp hz).1 rfl
    have inv : omitted U = s := by
      ext x
      simp only [spec,U,inv_ne_zero,inv_inv,not_and]
      by_cases h : x=0 <;> simp [h,h0]
    refine ⟨U,(criterion U hu).mpr (fun f => ?_),?_⟩
    · rw [←weights,inv]
      exact hsmall f
    · have h := sz U hu
      rw [inv,hcard] at h
      omega
  · intro m hm
    obtain ⟨U,hU,rfl⟩ := hm
    have h0 := nonzero U hU
    have bb := (criterion U h0).mp hU
    have bound := omission_upper (omitted U) t (fun hz => ((spec U 0).mp hz).1 rfl)
      (fun f => (weights U f).trans_le (bb f))
    have card := sz U h0
    omega
end Probe60323

theorem Probe60323.conditional (hyperplanes : (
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
    ∀ U : Finset K, (0 : K) ∉ U →
      (robust U ↔ ∀ f : K →ₗ[F] F,
        Nat.card {w : K // f w = 1 ∧ w⁻¹ ∉ U} ≤ t)
)) : (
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
    IsLeast {m : ℕ | ∃ U : Finset K, robust U ∧ U.card = m}
      (2^k - 1 - (2*t - t.bitIndices.length))
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd t room delta e robust
  exact Probe60323.missing_min t (by dsimp [k] at room ⊢; omega) robust
    (fun U hu => hu.1) (hyperplanes K odd t room)
