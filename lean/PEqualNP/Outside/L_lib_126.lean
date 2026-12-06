import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_126_aux

open PEqualNP.Search PEqualNP.ProofComplexity

theorem litQEq_holds {V : Type} [Fintype V] [DecidableEq V] (a : V → Bool) (l : V × Bool)
    (h : a l.1 = l.2) : QEq.Holds a (litQEq l) := by
  simp only [QEq.Holds, litQEq, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ l.1 (fun u => if a u = true then (1 : ℤ) else 0)]
  simp [h]

section General

variable {V : Type} [Fintype V] [DecidableEq V]

def agreeEq (S : V → Prop) [DecidablePred S] (t : V → Bool) : QEq V :=
  (fun v => if S v then (if t v then 1 else -1) else 0,
   ∑ v, if S v then (if t v then 1 else 0) else 0)

theorem agreeEq_holds (S : V → Prop) [DecidablePred S] (t x : V → Bool) :
    QEq.Holds x (agreeEq S t) ↔ ∀ v, S v → x v = t v := by
  unfold QEq.Holds agreeEq
  rw [Finset.sum_eq_sum_iff_of_le]
  · refine ⟨fun h v hv => ?_, fun h v _ => ?_⟩
    · have := h v (Finset.mem_univ v)
      simp only [hv, if_true] at this
      cases hx : x v <;> cases ht : t v <;> simp [hx, ht] at this ⊢
    · by_cases hv : S v
      · have := h v hv
        cases hx : x v <;> cases ht : t v <;> simp_all
      · simp [hv]
  · intro v _
    by_cases hv : S v <;> cases hx : x v <;> cases ht : t v <;> simp [hv, hx, ht]

theorem nat_size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem agreeEq_size (S : V → Prop) [DecidablePred S] (t : V → Bool) :
    (agreeEq S t).size ≤ 3 + 2 * Fintype.card V := by
  unfold QEq.size agreeEq
  have h1 : (∑ v : V, Nat.size (if S v then (if t v then (1 : ℤ) else -1) else 0).natAbs)
      ≤ Fintype.card V := by
    calc _ ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by
            by_cases hv : S v <;> cases ht : t v <;> simp [hv]
      _ = Fintype.card V := by simp
  have h2 : Nat.size (∑ v : V, if S v then (if t v then (1 : ℤ) else 0) else 0).natAbs
      ≤ Fintype.card V := by
    calc _ ≤ (∑ v : V, if S v then (if t v then (1 : ℤ) else 0) else 0).natAbs :=
            nat_size_le_self _
      _ ≤ ∑ v : V, (if S v then (if t v then (1 : ℤ) else 0) else 0).natAbs :=
            Int.natAbs_sum_le _ _
      _ ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by
            by_cases hv : S v <;> cases ht : t v <;> simp [hv]
      _ = Fintype.card V := by simp
  dsimp only
  omega

theorem litQEq_size (l : V × Bool) : (litQEq l).size ≤ 3 := by
  unfold QEq.size litQEq
  have h1 : (∑ v : V, Nat.size (if v = l.1 then (1 : ℤ) else 0).natAbs) = 1 := by
    have : ∀ v : V, Nat.size (if v = l.1 then (1 : ℤ) else 0).natAbs = if v = l.1 then 1 else 0 := by
      intro v; by_cases hv : v = l.1 <;> simp [hv]
    simp [this]
  have h2 : Nat.size (if l.2 = true then (1 : ℤ) else 0).natAbs ≤ 1 := by
    cases l.2 <;> simp
  simp only at h1 h2 ⊢
  omega

def clashEq (l : V × Bool) : QEq V :=
  ((1 : ℤ) • (litQEq l).1 + (-1 : ℤ) • (litQEq (l.1, !l.2)).1,
    1 * (litQEq l).2 + (-1) * (litQEq (l.1, !l.2)).2)

theorem clashEq_not_holds (x : V → Bool) (l : V × Bool) : ¬ QEq.Holds x (clashEq l) := by
  unfold QEq.Holds clashEq litQEq
  cases l.2 <;> simp

theorem clashEq_size (l : V × Bool) : (clashEq l).size ≤ 3 := by
  unfold QEq.size clashEq litQEq
  cases l.2 <;> simp

theorem cut_aux (F : Set (PEqualNP.ProofComplexity.Clause V)) (e : QEq V) (R : QLine V) :
    ∀ (lits : List (V × Bool)),
      (∀ lit ∈ lits, ∀ x : V → Bool, QEq.Holds x e → x lit.1 = !lit.2) →
      ∀ π : List (QLine V), IsResLinQDerivation F π → (e :: R) ∈ π →
        (lits.map litQEq ++ R) ∈ π →
        ∃ ρ : List (QLine V), IsResLinQDerivation F (ρ ++ π) ∧ R ∈ ρ ++ π ∧
          ρ.length = 3 * lits.length ∧
          ∀ L ∈ ρ, L.length ≤ lits.length + 1 + 2 * R.length ∧
            ∀ e' ∈ L, e' ∈ R ∨ e'.size ≤ 3 := by
  intro lits
  induction lits with
  | nil =>
    intro _ π hπ _ hR
    exact ⟨[], by simpa using hπ, by simpa using hR, by simp, by simp⟩
  | cons lit rest ih =>
    intro hf π hπ he hD

    have h1 : IsResLinQDerivation F ((litQEq (lit.1, !lit.2) :: R) :: π) := by
      refine IsResLinQDerivation.weaken hπ he ?_
      rintro x ⟨e', he', hx⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨_, List.mem_cons_self, litQEq_holds x (lit.1, !lit.2)
          (hf lit List.mem_cons_self x hx)⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', hx⟩

    have h2 : IsResLinQDerivation F
        ((clashEq lit :: ((rest.map litQEq ++ R) ++ R)) ::
          (litQEq (lit.1, !lit.2) :: R) :: π) :=
      IsResLinQDerivation.res (e := litQEq lit) (e' := litQEq (lit.1, !lit.2)) 1 (-1) h1
        (List.mem_cons_of_mem _ (by simpa using hD)) List.mem_cons_self

    have h3 : IsResLinQDerivation F
        ((rest.map litQEq ++ R) :: (clashEq lit :: ((rest.map litQEq ++ R) ++ R)) ::
          (litQEq (lit.1, !lit.2) :: R) :: π) := by
      refine IsResLinQDerivation.weaken h2 List.mem_cons_self ?_
      rintro x ⟨e', he', hx⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · exact absurd hx (clashEq_not_holds x lit)
      · rcases List.mem_append.mp he' with he' | he'
        · exact ⟨e', he', hx⟩
        · exact ⟨e', List.mem_append_right _ he', hx⟩
    obtain ⟨ρ, hρ, hRρ, hlen, hb⟩ := ih (fun l hl => hf l (List.mem_cons_of_mem _ hl)) _ h3
      (by simp [he]) List.mem_cons_self
    refine ⟨ρ ++ [rest.map litQEq ++ R, clashEq lit :: ((rest.map litQEq ++ R) ++ R),
      litQEq (lit.1, !lit.2) :: R], by simpa using hρ, by simpa using hRρ, by simp [hlen]; omega,
      ?_⟩
    intro L hL
    rcases List.mem_append.mp hL with hL | hL
    · obtain ⟨hl, hs⟩ := hb L hL
      exact ⟨by simp only [List.length_cons]; omega, hs⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl
      · refine ⟨by simp; omega, fun e' he' => ?_⟩
        rcases List.mem_append.mp he' with he' | he'
        · obtain ⟨l', _, rfl⟩ := List.mem_map.mp he'
          exact Or.inr (litQEq_size l')
        · exact Or.inl he'
      · refine ⟨by simp; omega, fun e' he' => ?_⟩
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inr (clashEq_size lit)
        · rcases List.mem_append.mp he' with he' | he'
          · rcases List.mem_append.mp he' with he' | he'
            · obtain ⟨l', _, rfl⟩ := List.mem_map.mp he'
              exact Or.inr (litQEq_size l')
            · exact Or.inl he'
          · exact Or.inl he'
      · refine ⟨by simp; omega, fun e' he' => ?_⟩
        rcases List.mem_cons.mp he' with rfl | he'
        · exact Or.inr (litQEq_size _)
        · exact Or.inl he'

theorem cut (F : Set (PEqualNP.ProofComplexity.Clause V)) (e : QEq V) (R : QLine V)
    (C : PEqualNP.ProofComplexity.Clause V) (hC : C ∈ F)
    (hf : ∀ lit ∈ C, ∀ x : V → Bool, QEq.Holds x e → x lit.1 = !lit.2)
    (π : List (QLine V)) (hπ : IsResLinQDerivation F π) (he : (e :: R) ∈ π) :
    ∃ ρ : List (QLine V), IsResLinQDerivation F (ρ ++ π) ∧ R ∈ ρ ++ π ∧
      ρ.length = 3 * C.card + 2 ∧
      ∀ L ∈ ρ, L.length ≤ C.card + 1 + 2 * R.length ∧
        ∀ e' ∈ L, e' ∈ R ∨ e'.size ≤ 3 := by
  have h1 : IsResLinQDerivation F (C.toList.map litQEq :: π) :=
    IsResLinQDerivation.ax C hπ hC (fun e' => by
      simp only [List.mem_map, Finset.mem_toList]
      exact ⟨fun ⟨l, hl, h⟩ => ⟨l, hl, h.symm⟩, fun ⟨l, hl, h⟩ => ⟨l, hl, h.symm⟩⟩)
  have h2 : IsResLinQDerivation F ((C.toList.map litQEq ++ R) :: C.toList.map litQEq :: π) := by
    refine IsResLinQDerivation.weaken h1 List.mem_cons_self ?_
    rintro x ⟨e', he', hx⟩
    exact ⟨e', List.mem_append_left _ he', hx⟩
  obtain ⟨ρ, hρ, hRρ, hlen, hb⟩ := cut_aux F e R C.toList
    (fun l hl => hf l (Finset.mem_toList.mp hl)) _ h2 (by simp [he]) List.mem_cons_self
  rw [Finset.length_toList] at hlen hb
  refine ⟨ρ ++ [C.toList.map litQEq ++ R, C.toList.map litQEq], by simpa using hρ,
    by simpa using hRρ, by simp [hlen], ?_⟩
  intro L hL
  rcases List.mem_append.mp hL with hL | hL
  · exact hb L hL
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · refine ⟨by simp; omega, fun e' he' => ?_⟩
      rcases List.mem_append.mp he' with he' | he'
      · obtain ⟨l', _, rfl⟩ := List.mem_map.mp he'
        exact Or.inr (litQEq_size l')
      · exact Or.inl he'
    · refine ⟨by simp; omega, fun e' he' => ?_⟩
      obtain ⟨l', _, rfl⟩ := List.mem_map.mp he'
      exact Or.inr (litQEq_size l')

theorem cut_all (F : Set (PEqualNP.ProofComplexity.Clause V)) (k : ℕ) :
    ∀ (E : QLine V),
      (∀ e ∈ E, ∃ C ∈ F, C.card ≤ k ∧
        ∀ lit ∈ C, ∀ x : V → Bool, QEq.Holds x e → x lit.1 = !lit.2) →
      ∀ π : List (QLine V), IsResLinQDerivation F π → E ∈ π →
        ∃ ρ : List (QLine V), IsResLinQDerivation F (ρ ++ π) ∧ [] ∈ ρ ++ π ∧
          ρ.length ≤ E.length * (3 * k + 2) ∧
          ∀ L ∈ ρ, L.length ≤ k + 1 + 2 * E.length ∧
            ∀ e' ∈ L, e' ∈ E ∨ e'.size ≤ 3 := by
  intro E
  induction E with
  | nil =>
    intro _ π hπ hE
    exact ⟨[], by simpa using hπ, by simpa using hE, by simp, by simp⟩
  | cons e R ih =>
    intro hE π hπ he
    obtain ⟨C, hC, hk, hf⟩ := hE e List.mem_cons_self
    obtain ⟨ρ₁, hρ₁, hR, hlen₁, hb₁⟩ := cut F e R C hC hf π hπ he
    obtain ⟨ρ₂, hρ₂, hnil, hlen₂, hb₂⟩ :=
      ih (fun e' he' => hE e' (List.mem_cons_of_mem _ he')) _ hρ₁ hR
    refine ⟨ρ₂ ++ ρ₁, by simpa using hρ₂, by simpa using hnil, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, hlen₁]
      have : 3 * C.card + 2 ≤ 3 * k + 2 := by omega
      nlinarith
    · intro L hL
      rcases List.mem_append.mp hL with hL | hL
      · obtain ⟨hl, hs⟩ := hb₂ L hL
        refine ⟨by simp only [List.length_cons]; omega, fun e' he' => ?_⟩
        rcases hs e' he' with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
      · obtain ⟨hl, hs⟩ := hb₁ L hL
        refine ⟨by simp only [List.length_cons]; omega, fun e' he' => ?_⟩
        rcases hs e' he' with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

theorem resLinQSize_le (π : List (QLine V)) (W S : ℕ)
    (h : ∀ L ∈ π, L.length ≤ W ∧ ∀ e ∈ L, e.size ≤ S) :
    resLinQSize π ≤ π.length * (1 + W * S) := by
  unfold resLinQSize
  have := List.sum_le_card_nsmul (π.map fun L => 1 + (L.map QEq.size).sum) (1 + W * S) (by
    intro n hn
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hn
    obtain ⟨hl, hs⟩ := h L hL
    have h' := List.sum_le_card_nsmul (L.map QEq.size) S (by
      intro n hn
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
      exact hs e he)
    simp only [List.length_map, smul_eq_mul] at h'
    have : L.length * S ≤ W * S := Nat.mul_le_mul_right S hl
    omega)
  simpa using this

theorem short_refutation (F : Set (PEqualNP.ProofComplexity.Clause V)) (k S : ℕ)
    (hS : 3 ≤ S) (E : QLine V)
    (hcover : ∀ x : V → Bool, QLine.Holds x E)
    (hE : ∀ e ∈ E, ∃ C ∈ F, C.card ≤ k ∧
      ∀ lit ∈ C, ∀ x : V → Bool, QEq.Holds x e → x lit.1 = !lit.2)
    (hsize : ∀ e ∈ E, e.size ≤ S) :
    ∃ π : List (QLine V), IsResLinQRefutation F π ∧
      resLinQSize π ≤ (2 + E.length * (3 * k + 2)) * (1 + (k + 1 + 2 * E.length) * S) := by
  obtain ⟨e₀, he₀, -⟩ := hcover (fun _ => false)
  obtain ⟨C₀, hC₀, hk₀, -⟩ := hE e₀ he₀
  have h1 : IsResLinQDerivation F [C₀.toList.map litQEq] :=
    IsResLinQDerivation.ax C₀ IsResLinQDerivation.nil hC₀ (fun e' => by
      simp only [List.mem_map, Finset.mem_toList]
      exact ⟨fun ⟨l, hl, h⟩ => ⟨l, hl, h.symm⟩, fun ⟨l, hl, h⟩ => ⟨l, hl, h.symm⟩⟩)
  have h2 : IsResLinQDerivation F [E, C₀.toList.map litQEq] :=
    IsResLinQDerivation.weaken h1 List.mem_cons_self (fun x _ => hcover x)
  obtain ⟨ρ, hρ, hnil, hlen, hb⟩ := cut_all F k E hE _ h2 List.mem_cons_self
  refine ⟨ρ ++ [E, C₀.toList.map litQEq], ⟨hρ, hnil⟩, ?_⟩
  refine (resLinQSize_le _ (k + 1 + 2 * E.length) S ?_).trans ?_
  · intro L hL
    rcases List.mem_append.mp hL with hL | hL
    · obtain ⟨hl, hs⟩ := hb L hL
      refine ⟨hl, fun e' he' => ?_⟩
      rcases hs e' he' with h | h
      · exact hsize e' h
      · exact h.trans hS
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · exact ⟨by omega, hsize⟩
      · refine ⟨by simp; omega, fun e' he' => ?_⟩
        obtain ⟨l', _, rfl⟩ := List.mem_map.mp he'
        exact (litQEq_size l').trans hS
  · refine Nat.mul_le_mul_right _ ?_
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end General

end PEqualNP.Outside.L_lib_126_aux

open PEqualNP.Search PEqualNP.Outside.L_lib_126_aux PEqualNP.ProofComplexity

theorem PEqualNP.Outside.L_lib_126 : (∃ c : ℕ, ∀ (n k : ℕ) (F : Finset (PEqualNP.ProofComplexity.Clause (Fin n))), (∀ C ∈ F, C.card ≤ k) → ¬ PEqualNP.ProofComplexity.Satisfiable (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) → ∃ π : List (PEqualNP.Search.QLine (Fin n)), PEqualNP.Search.IsResLinQRefutation (↑F : Set (PEqualNP.ProofComplexity.Clause (Fin n))) π ∧ PEqualNP.Search.resLinQSize π ≤ c * (n + F.card + k + 1) ^ c) := by
  refine ⟨50, fun n k F hk hunsat => ?_⟩

  let G : Finset (Clause (Fin n)) := F.filter (fun C => ∀ l ∈ C, (l.1, !l.2) ∉ C)

  let fe : Clause (Fin n) → QEq (Fin n) := fun C =>
    agreeEq (fun v => ∃ l ∈ C, l.1 = v) (fun v => decide ((v, false) ∈ C))
  let E : QLine (Fin n) := G.toList.map fe
  have hfe : ∀ C ∈ G, ∀ x : Fin n → Bool, QEq.Holds x (fe C) ↔ ¬ ClauseSat x C := by
    intro C hC x
    have hnt := (Finset.mem_filter.mp hC).2
    simp only [fe, agreeEq_holds, ClauseSat, not_exists, not_and]
    constructor
    · intro h l hl hx
      have h1 := h l.1 ⟨l, hl, rfl⟩
      rcases l with ⟨v, b⟩
      cases b
      · simp_all
      · have : (v, false) ∉ C := hnt (v, true) hl
        simp_all
    · rintro h v ⟨l, hl, rfl⟩
      have h1 := h l hl
      rcases l with ⟨v, b⟩
      cases b
      · simp only at h1 ⊢
        simp [hl]
        cases hx : x v <;> simp_all
      · have : (v, false) ∉ C := hnt (v, true) hl
        simp only at h1 ⊢
        simp [this]
        cases hx : x v <;> simp_all
  have hcover : ∀ x : Fin n → Bool, QLine.Holds x E := by
    intro x
    have : ¬ Satisfies x (↑F : Set (Clause (Fin n))) := fun h => hunsat ⟨x, h⟩
    unfold Satisfies at this
    push_neg at this
    obtain ⟨C, hCF, hC⟩ := this
    have hCG : C ∈ G := by
      refine Finset.mem_filter.mpr ⟨hCF, fun l hl hl' => hC ⟨_, hl', ?_⟩⟩
      by_contra hne
      exact hC ⟨l, hl, by cases h : x l.1 <;> cases h' : l.2 <;> simp_all⟩
    exact ⟨fe C, List.mem_map.mpr ⟨C, Finset.mem_toList.mpr hCG, rfl⟩, (hfe C hCG x).mpr hC⟩
  have hE : ∀ e ∈ E, ∃ C ∈ (↑F : Set (Clause (Fin n))), C.card ≤ k ∧
      ∀ lit ∈ C, ∀ x : Fin n → Bool, QEq.Holds x e → x lit.1 = !lit.2 := by
    intro e he
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp he
    have hCG := Finset.mem_toList.mp hC
    refine ⟨C, (Finset.mem_filter.mp hCG).1, hk C (Finset.mem_filter.mp hCG).1, ?_⟩
    intro lit hlit x hx
    have := (hfe C hCG x).mp hx
    simp only [ClauseSat, not_exists, not_and] at this
    have h := this lit hlit
    cases h' : x lit.1 <;> cases h'' : lit.2 <;> simp_all
  have hsize : ∀ e ∈ E, e.size ≤ 3 + 2 * n := by
    intro e he
    obtain ⟨C, -, rfl⟩ := List.mem_map.mp he
    have := agreeEq_size (V := Fin n) (fun v => ∃ l ∈ C, l.1 = v)
      (fun v => decide ((v, false) ∈ C))
    rw [Fintype.card_fin] at this
    exact this
  obtain ⟨π, hπ, hs⟩ := short_refutation (↑F : Set (Clause (Fin n))) k (3 + 2 * n) (by omega)
    E hcover hE hsize
  refine ⟨π, hπ, hs.trans ?_⟩
  have hlen : E.length ≤ F.card := by
    simp only [E, List.length_map, Finset.length_toList]
    exact Finset.card_filter_le _ _
  generalize E.length = M at hlen ⊢
  set N := n + F.card + k + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hM : M ≤ N := by omega
  have hkN : k ≤ N := by omega
  have hnN : n ≤ N := by omega
  have h1 : 2 + M * (3 * k + 2) ≤ 5 * N ^ 2 := by
    have : M * (3 * k + 2) ≤ N * (3 * N + 2 * N) := Nat.mul_le_mul hM (by omega)
    nlinarith
  have h2 : 1 + (k + 1 + 2 * M) * (3 + 2 * n) ≤ 10 * N ^ 2 := by
    have : (k + 1 + 2 * M) * (3 + 2 * n) ≤ (3 * N) * (3 * N) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have h3 : N ^ 4 ≤ N ^ 50 := Nat.pow_le_pow_right hN1 (by norm_num)
  calc (2 + M * (3 * k + 2)) * (1 + (k + 1 + 2 * M) * (3 + 2 * n))
      ≤ (5 * N ^ 2) * (10 * N ^ 2) := Nat.mul_le_mul h1 h2
    _ = 50 * N ^ 4 := by ring
    _ ≤ 50 * N ^ 50 := by omega
