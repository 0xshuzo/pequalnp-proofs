import PEqualNP.Defs

namespace CliqueSwitch
namespace Plan

open PEqualNP.CircuitLowerBounds

abbrev BF (V : Type) := (V → Bool) → Bool

def Cert1 {V : Type} (w : ℕ) (f : BF V) : Prop :=
  ∀ x, f x = true → ∃ S : Finset V, S.card ≤ w ∧ ∀ y : V → Bool, (∀ i ∈ S, y i = x i) → f y = true

def Cert0 {V : Type} (w : ℕ) (f : BF V) : Prop :=
  ∀ x, f x = false → ∃ S : Finset V, S.card ≤ w ∧ ∀ y : V → Bool, (∀ i ∈ S, y i = x i) → f y = false

def Low {V : Type} (w : ℕ) (f : BF V) : Prop := Cert1 w f ∧ Cert0 w f

def cnt {V : Type} [Fintype V] (x : V → Bool) : ZMod 2 := ∑ v, if x v = true then 1 else 0

def par {V : Type} [Fintype V] (x : V → Bool) : Bool := decide (cnt x = 1)

def IsPar {V : Type} [Fintype V] (f : BF V) : Prop := ∃ b : Bool, ∀ x, f x = xor b (par x)

abbrev Restr (V : Type) := V → Option Bool

abbrev Stars {V : Type} (ρ : Restr V) := {v : V // ρ v = none}

def fill {V : Type} (ρ : Restr V) (y : Stars ρ → Bool) : V → Bool :=
  fun v => if h : ρ v = none then y ⟨v, h⟩ else (ρ v).getD false

def restr {V : Type} (ρ : Restr V) (f : BF V) : BF (Stars ρ) := fun y => f (fill ρ y)


end Plan


namespace Core

variable {n : ℕ}

abbrev Lit (n : ℕ) := Fin n × Bool

abbrev Term (n : ℕ) := List (Lit n)

abbrev DNF (n : ℕ) := List (Term n)

abbrev Restr (n : ℕ) := Fin n → Option Bool

def stars (ρ : Restr n) : ℕ := (Finset.univ.filter fun v => ρ v = none).card

def R (n l : ℕ) : Finset (Restr n) := Finset.univ.filter fun ρ => stars ρ = l

def Term.eval (T : Term n) (x : Fin n → Bool) : Bool := T.all fun p => x p.1 == p.2

def DNF.eval (F : DNF n) (x : Fin n → Bool) : Bool := F.any fun T => T.eval x

def Compat (ρ : Restr n) (x : Fin n → Bool) : Prop := ∀ v b, ρ v = some b → x v = b

def Term.Dead (T : Term n) (ρ : Restr n) : Prop :=
  ∃ p ∈ T, ρ p.1 = some (!p.2) ∨ (p.1, !p.2) ∈ T

instance (T : Term n) (ρ : Restr n) : Decidable (T.Dead ρ) := by
  unfold Term.Dead; infer_instance

def Term.free (T : Term n) (ρ : Restr n) : List (Fin n) :=
  ((T.map Prod.fst).dedup).filter fun v => ρ v = none

def firstLive (F : DNF n) (ρ : Restr n) : Option (Term n) :=
  F.find? fun T => decide (¬ T.Dead ρ)

def ext (ρ : Restr n) (V : List (Fin n)) (f : Fin n → Bool) : Restr n :=
  fun v => if v ∈ V then some (f v) else ρ v

def cdtAux : ℕ → DNF n → Restr n → ℕ
  | 0, _, _ => 0
  | k + 1, F, ρ =>
    match firstLive F ρ with
    | none => 0
    | some T =>
      if T.free ρ = [] then 0
      else (T.free ρ).length +
        Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π)

def cdt (F : DNF n) (ρ : Restr n) : ℕ := cdtAux n F ρ

def bad (F : DNF n) (l t : ℕ) : Finset (Restr n) := (R n l).filter fun ρ => t ≤ cdt F ρ

theorem cdtAux_zero (F : DNF n) (ρ : Restr n) : cdtAux 0 F ρ = 0 := rfl

theorem cdtAux_succ_none {k : ℕ} {F : DNF n} {ρ : Restr n} (h : firstLive F ρ = none) :
    cdtAux (k + 1) F ρ = 0 := by
  simp only [cdtAux, h]

theorem cdtAux_succ_some {k : ℕ} {F : DNF n} {ρ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) :
    cdtAux (k + 1) F ρ = if T.free ρ = [] then 0
      else (T.free ρ).length +
        Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π) := by
  simp only [cdtAux, h]

theorem firstLive_mem {F : DNF n} {ρ : Restr n} {T : Term n} (h : firstLive F ρ = some T) :
    T ∈ F := List.mem_of_find?_eq_some h

theorem firstLive_not_dead {F : DNF n} {ρ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) : ¬ T.Dead ρ := by
  have := List.find?_some h
  simpa using this

theorem mem_free {T : Term n} {ρ : Restr n} {v : Fin n} :
    v ∈ T.free ρ ↔ (∃ b, (v, b) ∈ T) ∧ ρ v = none := by
  simp [Term.free, List.mem_filter]

theorem free_nodup (T : Term n) (ρ : Restr n) : (T.free ρ).Nodup :=
  (List.nodup_dedup _).filter _

theorem free_star {T : Term n} {ρ : Restr n} {v : Fin n} (h : v ∈ T.free ρ) : ρ v = none :=
  (mem_free.1 h).2

theorem ext_of_mem {ρ : Restr n} {V : List (Fin n)} {f : Fin n → Bool} {v : Fin n}
    (h : v ∈ V) : ext ρ V f v = some (f v) := by simp [ext, h]

theorem ext_of_not_mem {ρ : Restr n} {V : List (Fin n)} {f : Fin n → Bool} {v : Fin n}
    (h : v ∉ V) : ext ρ V f v = ρ v := by simp [ext, h]

theorem ext_nil (ρ : Restr n) (f : Fin n → Bool) : ext ρ [] f = ρ := by
  funext v; simp [ext]

theorem ext_congr {ρ : Restr n} {V : List (Fin n)} {f g : Fin n → Bool}
    (h : ∀ v ∈ V, f v = g v) : ext ρ V f = ext ρ V g := by
  funext v
  by_cases hv : v ∈ V
  · simp [ext, hv, h v hv]
  · simp [ext, hv]

theorem stars_ext {ρ : Restr n} {V : List (Fin n)} (f : Fin n → Bool) (hV : V.Nodup)
    (hs : ∀ v ∈ V, ρ v = none) : stars (ext ρ V f) + V.length = stars ρ := by
  classical
  unfold stars
  have h1 : (Finset.univ.filter fun v => ext ρ V f v = none)
      = (Finset.univ.filter fun v => ρ v = none) \ V.toFinset := by
    ext v
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, List.mem_toFinset]
    by_cases hv : v ∈ V
    · simp [ext, hv]
    · simp [ext, hv]
  have h2 : V.toFinset ⊆ Finset.univ.filter fun v => ρ v = none := by
    intro v hv
    simp only [List.mem_toFinset] at hv
    simp [hs v hv]
  rw [h1, Finset.card_sdiff_of_subset h2, List.toFinset_card_of_nodup hV]
  have := Finset.card_le_card h2
  rw [List.toFinset_card_of_nodup hV] at this
  omega

theorem stars_ext_fixed {ρ : Restr n} {V : List (Fin n)} (f : Fin n → Bool)
    (hs : ∀ v ∈ V, ρ v ≠ none) : stars (ext ρ V f) = stars ρ := by
  unfold stars
  congr 1
  ext v
  rw [Finset.mem_filter, Finset.mem_filter]
  by_cases hv : v ∈ V
  · simp [ext, hv, hs v hv]
  · simp [ext, hv]

theorem stars_le (ρ : Restr n) : stars ρ ≤ n := by
  unfold stars
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem dead_mono {T : Term n} {ρ θ : Restr n} (h : ∀ v b, ρ v = some b → θ v = some b)
    (hd : T.Dead ρ) : T.Dead θ := by
  obtain ⟨p, hp, h1 | h2⟩ := hd
  · exact ⟨p, hp, Or.inl (h _ _ h1)⟩
  · exact ⟨p, hp, Or.inr h2⟩

theorem firstLive_of_mono {F : DNF n} {ρ θ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) (hm : ∀ T' : Term n, T'.Dead ρ → T'.Dead θ)
    (hT : ¬ T.Dead θ) : firstLive F θ = some T := by
  unfold firstLive at h ⊢
  induction F with
  | nil => simp at h
  | cons A F ih =>
    rw [List.find?_cons] at h ⊢
    by_cases hA : A.Dead ρ
    · have hA' : A.Dead θ := hm A hA
      simp only [hA, not_true_eq_false, decide_false] at h
      simp only [hA', not_true_eq_false, decide_false]
      exact ih h
    · simp only [hA, not_false_eq_true, decide_true, Option.some.injEq] at h
      subst h
      simp [hT]

end Core

namespace Core

variable {n : ℕ}

def Term.sat (T : Term n) : Fin n → Bool := fun v =>
  match T.find? (fun p => decide (p.1 = v)) with
  | some p => p.2
  | none => false

theorem sat_of_mem {T : Term n} {ρ : Restr n} (hT : ¬ T.Dead ρ) {v : Fin n} {b : Bool}
    (h : (v, b) ∈ T) : T.sat v = b := by
  unfold Term.sat
  cases hf : T.find? (fun p => decide (p.1 = v)) with
  | none =>
    have := List.find?_eq_none.1 hf (v, b) h
    simp at this
  | some p =>
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at hp
    show p.2 = b
    by_contra hne
    apply hT
    refine ⟨(v, b), h, Or.inr ?_⟩
    have : p = (v, !b) := by
      refine Prod.ext hp ?_
      show p.2 = !b
      cases hb : p.2 <;> cases b <;> simp_all
    rw [← this]; exact hm

def pos (T : Term n) (v : Fin n) : ℕ := T.findIdx (fun p => decide (p.1 = v))

theorem pos_lt {T : Term n} {v : Fin n} (h : ∃ b, (v, b) ∈ T) : pos T v < T.length := by
  obtain ⟨b, hb⟩ := h
  exact List.findIdx_lt_length_of_exists ⟨(v, b), hb, by simp⟩

theorem getElem?_pos {T : Term n} {v : Fin n} (h : ∃ b, (v, b) ∈ T) :
    (T[pos T v]?).map Prod.fst = some v := by
  have hlt := pos_lt h
  have := List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at this
  rw [List.getElem?_eq_getElem hlt]
  exact congrArg some this

def codeBlock (T : Term n) (π : Fin n → Bool) : List (Fin n) → List (ℕ × Bool × Bool)
  | [] => []
  | [v] => [(pos T v, π v, true)]
  | v :: v' :: V => (pos T v, π v, false) :: codeBlock T π (v' :: V)

theorem codeBlock_length (T : Term n) (π : Fin n → Bool) :
    ∀ V : List (Fin n), (codeBlock T π V).length = V.length
  | [] => rfl
  | [_] => rfl
  | _ :: v' :: V => by
    simp only [codeBlock, List.length_cons, codeBlock_length T π (v' :: V)]

theorem codeBlock_fst_lt (T : Term n) (π : Fin n → Bool) :
    ∀ V : List (Fin n), (∀ v ∈ V, ∃ b, (v, b) ∈ T) → ∀ e ∈ codeBlock T π V, e.1 < T.length
  | [], _, e, he => by simp [codeBlock] at he
  | [v], hV, e, he => by
    simp only [codeBlock, List.mem_singleton] at he
    subst he
    exact pos_lt (hV v (by simp))
  | v :: v' :: V, hV, e, he => by
    simp only [codeBlock, List.mem_cons] at he
    rcases he with rfl | he
    · exact pos_lt (hV v (by simp))
    · exact codeBlock_fst_lt T π (v' :: V) (fun u hu => hV u (by simp [List.mem_cons] at hu ⊢; tauto)) e
        (by simpa [List.mem_cons] using he)

theorem codeBlock_inj (T : Term n) (π π₂ : Fin n → Bool) :
    ∀ (V V₂ : List (Fin n)) (c c₂ : List (ℕ × Bool × Bool)), V ≠ [] → V₂ ≠ [] →
      codeBlock T π V ++ c = codeBlock T π₂ V₂ ++ c₂ →
      V.map (fun v => (pos T v, π v)) = V₂.map (fun v => (pos T v, π₂ v)) ∧ c = c₂
  | [], _, _, _, h, _, _ => absurd rfl h
  | _ :: _, [], _, _, _, h, _ => absurd rfl h
  | [v], [v₂], c, c₂, _, _, h => by
    simp only [codeBlock, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq,
      and_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp [h1, h2, h3]
  | [v], v₂ :: v₂' :: W, c, c₂, _, _, h => by
    simp [codeBlock] at h
  | v :: v' :: V, [v₂], c, c₂, _, _, h => by
    simp [codeBlock] at h
  | v :: v' :: V, v₂ :: v₂' :: W, c, c₂, _, _, h => by
    simp only [codeBlock, List.cons_append, List.cons.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have ih := codeBlock_inj T π π₂ (v' :: V) (v₂' :: W) c c₂ (by simp) (by simp) h3
    refine ⟨?_, ih.2⟩
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨h1, h2⟩, by simpa using ih.1⟩

theorem eq_of_map_pos {T : Term n} {π π₂ : Fin n → Bool} :
    ∀ {V V₂ : List (Fin n)}, (∀ v ∈ V, ∃ b, (v, b) ∈ T) → (∀ v ∈ V₂, ∃ b, (v, b) ∈ T) →
      V.map (fun v => (pos T v, π v)) = V₂.map (fun v => (pos T v, π₂ v)) →
      V = V₂ ∧ ∀ v ∈ V, π v = π₂ v
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | v :: V, v₂ :: V₂, hV, hV₂, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hv : v = v₂ := by
      have a := getElem?_pos (hV v (by simp))
      have b := getElem?_pos (hV₂ v₂ (by simp))
      rw [h1] at a
      rw [a] at b
      exact Option.some.inj b
    subst hv
    have ih := eq_of_map_pos (fun u hu => hV u (by simp [hu])) (fun u hu => hV₂ u (by simp [hu])) h3
    refine ⟨by rw [ih.1], ?_⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h2
    · exact ih.2 u hu

open Classical in

noncomputable def pick (k m : ℕ) (F : DNF n) (ρ : Restr n) (V : List (Fin n)) : Fin n → Bool :=
  if h : ∃ π : Fin n → Bool, m ≤ cdtAux k F (ext ρ V π) then h.choose else fun _ => false

theorem pick_spec {k m : ℕ} {F : DNF n} {ρ : Restr n} {V : List (Fin n)}
    (h : m ≤ Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ V π)) :
    m ≤ cdtAux k F (ext ρ V (pick k m F ρ V)) := by
  obtain ⟨π, -, hπ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun π : Fin n → Bool => cdtAux k F (ext ρ V π))
  have hex : ∃ π : Fin n → Bool, m ≤ cdtAux k F (ext ρ V π) := ⟨π, hπ ▸ h⟩
  unfold pick
  rw [dif_pos hex]
  exact hex.choose_spec

noncomputable def enc : ℕ → ℕ → DNF n → Restr n → Restr n × List (ℕ × Bool × Bool)
  | 0, _, _, ρ => (ρ, [])
  | k + 1, s, F, ρ =>
    match firstLive F ρ with
    | none => (ρ, [])
    | some T =>
      if s ≤ (T.free ρ).length then
        (ext ρ ((T.free ρ).take s) T.sat, codeBlock T (fun _ => false) ((T.free ρ).take s))
      else
        (ext (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).1
          (T.free ρ) T.sat,
         codeBlock T (pick k (s - (T.free ρ).length) F ρ (T.free ρ)) (T.free ρ) ++
          (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).2)

theorem enc_zero (s : ℕ) (F : DNF n) (ρ : Restr n) : enc 0 s F ρ = (ρ, []) := rfl

theorem enc_succ_none {k s : ℕ} {F : DNF n} {ρ : Restr n} (h : firstLive F ρ = none) :
    enc (k + 1) s F ρ = (ρ, []) := by
  simp only [enc, h]

theorem enc_succ_some {k s : ℕ} {F : DNF n} {ρ : Restr n} {T : Term n}
    (h : firstLive F ρ = some T) :
    enc (k + 1) s F ρ =
      if s ≤ (T.free ρ).length then
        (ext ρ ((T.free ρ).take s) T.sat, codeBlock T (fun _ => false) ((T.free ρ).take s))
      else
        (ext (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).1
          (T.free ρ) T.sat,
         codeBlock T (pick k (s - (T.free ρ).length) F ρ (T.free ρ)) (T.free ρ) ++
          (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).2) := by
  simp only [enc, h]

theorem bad_unfold {k s : ℕ} {F : DNF n} {ρ : Restr n} (hs : 1 ≤ s)
    (hb : s ≤ cdtAux (k + 1) F ρ) :
    ∃ T, firstLive F ρ = some T ∧ T.free ρ ≠ [] ∧
      s ≤ (T.free ρ).length +
        Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π) := by
  cases hf : firstLive F ρ with
  | none => rw [cdtAux_succ_none hf] at hb; omega
  | some T =>
    rw [cdtAux_succ_some hf] at hb
    by_cases hV : T.free ρ = []
    · rw [if_pos hV] at hb; omega
    · rw [if_neg hV] at hb; exact ⟨T, rfl, hV, hb⟩

theorem free_sub {T : Term n} {ρ : Restr n} : ∀ v ∈ T.free ρ, ∃ b, (v, b) ∈ T :=
  fun _ hv => (mem_free.1 hv).1

theorem enc_extends : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n) (v : Fin n) (b : Bool),
    ρ v = some b → (enc k s F ρ).1 v = some b
  | 0, _, _, _, _, _, h => h
  | k + 1, s, F, ρ, v, b, h => by
    cases hf : firstLive F ρ with
    | none => rw [enc_succ_none hf]; exact h
    | some T =>
      rw [enc_succ_some hf]
      have hv : v ∉ T.free ρ := fun hv => by rw [free_star hv] at h; cases h
      split_ifs with hle
      · show ext ρ ((T.free ρ).take s) T.sat v = some b
        rw [ext_of_not_mem (fun hv' => hv (List.mem_of_mem_take hv'))]; exact h
      · show ext _ (T.free ρ) T.sat v = some b
        rw [ext_of_not_mem hv]
        exact enc_extends k _ F _ v b (by rw [ext_of_not_mem hv]; exact h)

theorem enc_s_zero (k : ℕ) (F : DNF n) (ρ : Restr n) : enc k 0 F ρ = (ρ, []) := by
  cases k with
  | zero => rfl
  | succ k =>
    cases hf : firstLive F ρ with
    | none => exact enc_succ_none hf
    | some T => rw [enc_succ_some hf]; simp [ext_nil, codeBlock]

theorem enc_stars : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n), s ≤ cdtAux k F ρ →
    stars (enc k s F ρ).1 + s = stars ρ := by
  intro k
  induction k with
  | zero =>
    intro s F ρ hb
    rw [cdtAux_zero] at hb
    have : s = 0 := by omega
    subst this; rfl
  | succ k ih =>
    intro s F ρ hb
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [enc_s_zero]; rfl
    · obtain ⟨T, hf, hV, hb'⟩ := bad_unfold hs hb
      rw [enc_succ_some hf]
      split_ifs with hle
      · have := stars_ext (ρ := ρ) T.sat ((free_nodup T ρ).sublist (List.take_sublist s _))
          (fun v hv => free_star (List.mem_of_mem_take hv))
        rw [List.length_take, Nat.min_eq_left hle] at this
        exact this
      · have hp := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ)
          (V := T.free ρ) (by omega)
        have h1 := ih _ F _ hp
        have h2 := stars_ext (ρ := ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ))
          (free_nodup T ρ) (fun v hv => free_star hv)
        have h3 := stars_ext_fixed (ρ := (enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))).1)
          (V := T.free ρ) T.sat (fun v hv => by
            rw [enc_extends k _ F _ v _ (ext_of_mem hv)]; simp)
        show stars (ext _ (T.free ρ) T.sat) + s = stars ρ
        rw [h3]; omega

theorem enc_code_length : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n), s ≤ cdtAux k F ρ →
    (enc k s F ρ).2.length = s := by
  intro k
  induction k with
  | zero =>
    intro s F ρ hb
    rw [cdtAux_zero] at hb
    have : s = 0 := by omega
    subst this; rfl
  | succ k ih =>
    intro s F ρ hb
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [enc_s_zero]; rfl
    · obtain ⟨T, hf, hV, hb'⟩ := bad_unfold hs hb
      rw [enc_succ_some hf]
      split_ifs with hle
      · show (codeBlock T _ ((T.free ρ).take s)).length = s
        rw [codeBlock_length, List.length_take, Nat.min_eq_left hle]
      · have hp := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ)
          (V := T.free ρ) (by omega)
        have h1 := ih _ F _ hp
        show (codeBlock T _ (T.free ρ) ++ _).length = s
        rw [List.length_append, codeBlock_length, h1]; omega

theorem enc_code_lt {w : ℕ} : ∀ (k s : ℕ) (F : DNF n) (ρ : Restr n),
    (∀ T ∈ F, T.length ≤ w) → ∀ e ∈ (enc k s F ρ).2, e.1 < w
  | 0, _, _, _, _, e, he => by simp [enc_zero] at he
  | k + 1, s, F, ρ, hw, e, he => by
    cases hf : firstLive F ρ with
    | none => rw [enc_succ_none hf] at he; simp at he
    | some T =>
      rw [enc_succ_some hf] at he
      have hT := hw T (firstLive_mem hf)
      split_ifs at he with hle
      · exact lt_of_lt_of_le (codeBlock_fst_lt T _ _
          (fun v hv => free_sub v (List.mem_of_mem_take hv)) e he) hT
      · rcases List.mem_append.1 he with he | he
        · exact lt_of_lt_of_le (codeBlock_fst_lt T _ _ free_sub e he) hT
        · exact enc_code_lt k _ F _ hw e he

theorem enc_firstLive {k s : ℕ} {F : DNF n} {ρ : Restr n} {T : Term n}
    (hf : firstLive F ρ = some T) : firstLive F (enc (k + 1) s F ρ).1 = some T := by
  have hnd := firstLive_not_dead hf
  refine firstLive_of_mono hf (fun T' => dead_mono (enc_extends (k + 1) s F ρ)) ?_
  rintro ⟨p, hp, h1 | h2⟩
  · cases hρ : ρ p.1 with
    | some c =>
      rw [enc_extends (k + 1) s F ρ p.1 c hρ] at h1
      exact hnd ⟨p, hp, Or.inl (by rw [hρ]; exact h1)⟩
    | none =>
      have hmem : p.1 ∈ T.free ρ := mem_free.2 ⟨⟨p.2, hp⟩, hρ⟩
      have hsat : T.sat p.1 = p.2 := sat_of_mem hnd (v := p.1) (b := p.2) hp
      rw [enc_succ_some hf] at h1
      split_ifs at h1 with hle
      · change ext ρ ((T.free ρ).take s) T.sat p.1 = some (!p.2) at h1
        by_cases hv : p.1 ∈ (T.free ρ).take s
        · rw [ext_of_mem hv, hsat] at h1
          cases hb : p.2 <;> simp [hb] at h1
        · rw [ext_of_not_mem hv, hρ] at h1; cases h1
      · change ext _ (T.free ρ) T.sat p.1 = some (!p.2) at h1
        rw [ext_of_mem hmem, hsat] at h1
        cases hb : p.2 <;> simp [hb] at h1
  · exact hnd ⟨p, hp, Or.inr h2⟩

theorem enc_inj : ∀ (k s : ℕ) (F : DNF n) (ρ ρ₂ : Restr n), 1 ≤ s → s ≤ cdtAux k F ρ →
    s ≤ cdtAux k F ρ₂ → enc k s F ρ = enc k s F ρ₂ → ρ = ρ₂ := by
  intro k
  induction k with
  | zero =>
    intro s F ρ ρ₂ hs hb _ _
    rw [cdtAux_zero] at hb; omega
  | succ k ih =>
    intro s F ρ ρ₂ hs hb hb₂ he
    obtain ⟨T, hf, hV, hb'⟩ := bad_unfold hs hb
    obtain ⟨T₂, hf₂, hV₂, hb₂'⟩ := bad_unfold hs hb₂
    have hTT : T = T₂ := by
      have a := enc_firstLive (k := k) (s := s) hf
      have b := enc_firstLive (k := k) (s := s) hf₂
      rw [he] at a
      rw [a] at b
      exact Option.some.inj b
    subst hTT
    rw [enc_succ_some hf, enc_succ_some hf₂] at he
    by_cases hle : s ≤ (T.free ρ).length <;> by_cases hle₂ : s ≤ (T.free ρ₂).length
    · rw [if_pos hle, if_pos hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have hne : (T.free ρ).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle] at this
        simp at this; omega
      have hne₂ : (T.free ρ₂).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle₂] at this
        simp at this; omega
      have h1 := codeBlock_inj T _ _ _ _ [] [] hne hne₂ (by simpa using hec)
      have h2 := eq_of_map_pos (fun v hv => free_sub v (List.mem_of_mem_take hv))
        (fun v hv => free_sub v (List.mem_of_mem_take hv)) h1.1
      funext v
      by_cases hv : v ∈ (T.free ρ).take s
      · have hv₂ : v ∈ (T.free ρ₂).take s := h2.1 ▸ hv
        rw [free_star (List.mem_of_mem_take hv), free_star (List.mem_of_mem_take hv₂)]
      · have hv₂ : v ∉ (T.free ρ₂).take s := fun h => hv (h2.1 ▸ h)
        have := congrFun heθ v
        rwa [ext_of_not_mem hv, ext_of_not_mem hv₂] at this
    · rw [if_pos hle, if_neg hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have hne : (T.free ρ).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle] at this
        simp at this; omega
      have h1 := codeBlock_inj T _ _ _ _ [] _ hne hV₂ (by simpa using hec)
      have := congrArg List.length h1.1
      rw [List.length_map, List.length_map, List.length_take, Nat.min_eq_left hle] at this
      omega
    · rw [if_neg hle, if_pos hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have hne₂ : (T.free ρ₂).take s ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, Nat.min_eq_left hle₂] at this
        simp at this; omega
      have h1 := codeBlock_inj T _ _ _ _ _ [] hV hne₂ (by simpa using hec)
      have := congrArg List.length h1.1
      rw [List.length_map, List.length_map, List.length_take, Nat.min_eq_left hle₂] at this
      omega
    · rw [if_neg hle, if_neg hle₂] at he
      obtain ⟨heθ, hec⟩ := Prod.mk.inj he
      have h1 := codeBlock_inj T _ _ _ _ _ _ hV hV₂ hec
      have h2 := eq_of_map_pos free_sub free_sub h1.1
      have hVV : T.free ρ₂ = T.free ρ := h2.1.symm
      rw [hVV] at heθ h1 hle₂ hb₂'
      have hπ : ext ρ₂ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ₂ (T.free ρ))
          = ext ρ₂ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)) := by
        apply ext_congr
        intro v hv
        have := h2.2 v hv
        rw [hVV] at this
        exact this.symm
      have hp := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ)
        (V := T.free ρ) (by omega)
      have hp₂ := pick_spec (k := k) (m := s - (T.free ρ).length) (F := F) (ρ := ρ₂)
        (V := T.free ρ) (by omega)
      rw [hπ] at hp₂ heθ
      rw [hπ] at h1
      have hr : enc k (s - (T.free ρ).length) F
            (ext ρ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ)))
          = enc k (s - (T.free ρ).length) F
            (ext ρ₂ (T.free ρ) (pick k (s - (T.free ρ).length) F ρ (T.free ρ))) := by
        refine Prod.ext ?_ h1.2
        funext v
        by_cases hv : v ∈ T.free ρ
        · rw [enc_extends k _ F _ v _ (ext_of_mem hv), enc_extends k _ F _ v _ (ext_of_mem hv)]
        · have := congrFun heθ v
          rwa [ext_of_not_mem hv, ext_of_not_mem hv] at this
      have hee := ih _ F _ _ (by omega) hp hp₂ hr
      funext v
      by_cases hv : v ∈ T.free ρ
      · have hv₂ : v ∈ T.free ρ₂ := by rw [hVV]; exact hv
        rw [free_star hv, free_star hv₂]
      · have := congrFun hee v
        rwa [ext_of_not_mem hv, ext_of_not_mem hv] at this

end Core

namespace Core

variable {n : ℕ}

theorem card_R (n l : ℕ) : (R n l).card = n.choose l * 2 ^ (n - l) := by
  classical
  let g : Finset (Fin n) → Fin n → Finset (Option Bool) :=
    fun S v => if v ∈ S then {none} else {some true, some false}
  have hmem : ∀ (S : Finset (Fin n)) (ρ : Restr n),
      ρ ∈ Fintype.piFinset (g S) ↔ ∀ v, ρ v = none ↔ v ∈ S := by
    intro S ρ
    rw [Fintype.mem_piFinset]
    refine forall_congr' fun v => ?_
    by_cases hv : v ∈ S
    · simp [g, hv]
    · cases h : ρ v with
      | none => simp [g, hv]
      | some b => cases b <;> simp [g, hv]
  have hR : R n l = (Finset.powersetCard l (Finset.univ : Finset (Fin n))).biUnion
      fun S => Fintype.piFinset (g S) := by
    ext ρ
    rw [Finset.mem_biUnion]
    constructor
    · intro h
      have hl : stars ρ = l := by simpa [R] using h
      refine ⟨Finset.univ.filter fun v => ρ v = none, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]; exact ⟨Finset.subset_univ _, hl⟩
      · rw [hmem]; intro v; rw [Finset.mem_filter]; simp
    · rintro ⟨S, hS, hρ⟩
      rw [Finset.mem_powersetCard] at hS
      rw [hmem] at hρ
      have : (Finset.univ.filter fun v => ρ v = none) = S := by
        ext v; rw [Finset.mem_filter]; simp [hρ v]
      have hl : stars ρ = l := by unfold stars; rw [this]; exact hS.2
      simpa [R] using hl
  have hdisj : ((Finset.powersetCard l (Finset.univ : Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
      fun S => Fintype.piFinset (g S) := by
    intro S _ S' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ρ h1 h2
    rw [hmem] at h1 h2
    exact hne (by ext v; rw [← h1 v, ← h2 v])
  have hcard : ∀ S ∈ Finset.powersetCard l (Finset.univ : Finset (Fin n)),
      (Fintype.piFinset (g S)).card = 2 ^ (n - l) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Fintype.card_piFinset]
    have h1 : ∀ v : Fin n, (g S v).card = if v ∈ S then 1 else 2 := by
      intro v; by_cases hv : v ∈ S <;> simp [g, hv]
    simp only [h1]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have : (Finset.univ.filter fun v => v ∉ S) = Sᶜ := by
      ext v; simp
    rw [this, Finset.card_compl, hS.2, Fintype.card_fin]
  rw [hR, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem mem_R {ρ : Restr n} {l : ℕ} : ρ ∈ R n l ↔ stars ρ = l := by
  simp [R]

def codes (w t : ℕ) : Finset (List (ℕ × Bool × Bool)) :=
  (Finset.univ : Finset (List.Vector (Fin w × Bool × Bool) t)).image
    fun v => v.toList.map fun e => (e.1.val, e.2)

theorem card_codes (w t : ℕ) : (codes w t).card ≤ (4 * w) ^ t := by
  unfold codes
  refine le_trans Finset.card_image_le ?_
  rw [Finset.card_univ, card_vector]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  apply le_of_eq; ring

theorem pmap_back {w : ℕ} : ∀ (c : List (ℕ × Bool × Bool)) (h : ∀ e ∈ c, e.1 < w),
    (c.pmap (fun e he => ((⟨e.1, he⟩ : Fin w), e.2)) h).map (fun e => (e.1.val, e.2)) = c
  | [], _ => rfl
  | a :: c, h => by
    simp only [List.pmap, List.map_cons, List.cons.injEq, true_and]
    exact pmap_back c (fun e he => h e (List.mem_cons_of_mem _ he))

theorem mem_codes {w t : ℕ} {c : List (ℕ × Bool × Bool)} (hl : c.length = t)
    (h : ∀ e ∈ c, e.1 < w) : c ∈ codes w t := by
  unfold codes
  rw [Finset.mem_image]
  refine ⟨⟨c.pmap (fun e he => ((⟨e.1, he⟩ : Fin w), e.2)) h, by simp [hl]⟩,
    Finset.mem_univ _, ?_⟩
  exact pmap_back c h

theorem card_bad_aux (F : DNF n) (w : ℕ) (hw : ∀ T ∈ F, T.length ≤ w) (k l t : ℕ)
    (ht : 1 ≤ t) :
    ((R n l).filter fun ρ => t ≤ cdtAux k F ρ).card ≤ (R n (l - t)).card * (4 * w) ^ t := by
  have h1 : ((R n l).filter fun ρ => t ≤ cdtAux k F ρ).card ≤
      ((R n (l - t)) ×ˢ (codes w t)).card := by
    refine Finset.card_le_card_of_injOn (fun ρ => enc k t F ρ) ?_ ?_
    · intro ρ hρ
      rw [Finset.mem_coe, Finset.mem_filter] at hρ
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨?_, mem_codes (enc_code_length k t F ρ hρ.2) (enc_code_lt k t F ρ hw)⟩
      rw [mem_R]
      have := enc_stars k t F ρ hρ.2
      rw [mem_R.1 hρ.1] at this
      show stars (enc k t F ρ).1 = l - t
      omega
    · intro ρ hρ ρ₂ hρ₂ he
      rw [Finset.mem_coe, Finset.mem_filter] at hρ hρ₂
      exact enc_inj k t F ρ ρ₂ ht hρ.2 hρ₂.2 he
  rw [Finset.card_product] at h1
  exact le_trans h1 (Nat.mul_le_mul_left _ (card_codes w t))

theorem card_bad (F : DNF n) (w : ℕ) (hw : ∀ T ∈ F, T.length ≤ w) (l t : ℕ) (ht : 1 ≤ t) :
    (bad F l t).card ≤ (R n (l - t)).card * (4 * w) ^ t :=
  card_bad_aux F w hw n l t ht

theorem le_of_mem_bad {F : DNF n} {l t : ℕ} {ρ : Restr n} (h : ρ ∈ bad F l t) : t ≤ l := by
  unfold bad at h
  rw [Finset.mem_filter] at h
  have := enc_stars n t F ρ h.2
  rw [mem_R.1 h.1] at this
  omega

open scoped BigOperators

/-- Weighted fixed-star encoding, summed over all star counts. A star has mass u;
each of the two fixed outcomes has mass v. -/
theorem productSwitch (F : DNF n) (w t : ℕ) (hw : ∀ T ∈ F,T.length≤w) (ht : 1≤t)
    (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    (∑ l ∈ Finset.range (n+1), ((bad F l t).card:ℝ)*u^l*v^(n-l))*v^t ≤
      (4*(w:ℝ)*u)^t*(u+2*v)^n := by
  classical
  let A := fun j : ℕ => ((bad F j t).card:ℝ)*u^j*v^(n-j)
  let B := fun j : ℕ => ((R n j).card:ℝ)*u^j*v^(n-j)
  have zero (j : ℕ) (hj : j<t) : A j=0 := by
    have hh : bad F j t=∅ := Finset.not_nonempty_iff_eq_empty.mp
        (fun ⟨ρ,hρ⟩ => (Nat.not_le.mpr hj) (le_of_mem_bad hρ))
    simp [A,hh]
  have mass : (∑ j ∈ Finset.range (n+1), B j)=(u+2*v)^n := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [B]; rw [card_R]; push_cast; rw [mul_pow]; ring
  change (∑ j ∈ Finset.range (n+1), A j)*v^t≤_
  by_cases tall : n<t
  · rw [Finset.sum_eq_zero (fun j hj => zero j (by have := Finset.mem_range.mp hj; omega)),zero_mul]
    positivity
  have split : (∑ j ∈ Finset.range (n+1), A j)=∑ j ∈ Finset.range (n+1-t), A (t+j) := by
    conv_lhs => rw [show n+1=t+(n+1-t) by omega,Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun j hj => zero j (Finset.mem_range.mp hj)),zero_add]
  have at' (j : ℕ) (hj : j<n+1-t) : A (t+j)*v^t ≤ (4*(w:ℝ)*u)^t * B j := by
    have b := card_bad F w hw (t+j) t ht
    rw [show t+j-t=j by omega] at b
    have realb : ((bad F (t+j) t).card:ℝ) ≤ (R n j).card*(4*(w:ℝ))^t := by exact_mod_cast b
    dsimp [A,B]
    calc ((bad F (t+j) t).card:ℝ)*u^(t+j)*v^(n-(t+j))*v^t
          ≤ ((R n j).card*(4*(w:ℝ))^t)*u^(t+j)*v^(n-(t+j))*v^t := by gcongr
         _ = _ := by
           rw [pow_add u,show n-j=n-(t+j)+t by omega,pow_add v,mul_pow]; ring
  rw [split,Finset.sum_mul,←mass,Finset.mul_sum]
  calc (∑ j ∈ Finset.range (n+1-t), A (t+j)*v^t) ≤
      ∑ j ∈ Finset.range (n+1-t), (4*(w:ℝ)*u)^t * B j :=
        Finset.sum_le_sum (fun j hj => at' j (Finset.mem_range.mp hj))
    _ ≤ ∑ j ∈ Finset.range (n+1), (4*(w:ℝ)*u)^t * B j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
        (fun j _ _ => by dsimp [B]; positivity)

theorem eval_false_of_dead {T : Term n} {ρ : Restr n} {x : Fin n → Bool} (hx : Compat ρ x)
    (hd : T.Dead ρ) : T.eval x = false := by
  unfold Term.eval
  rw [Bool.eq_false_iff]
  intro hall
  rw [List.all_eq_true] at hall
  obtain ⟨p, hp, h1 | h2⟩ := hd
  · have := hall p hp
    rw [hx _ _ h1] at this
    cases hb : p.2 <;> simp [hb] at this
  · have a := hall p hp
    have b := hall _ h2
    simp only [beq_iff_eq] at a b
    rw [a] at b
    cases hb : p.2 <;> simp [hb] at b

theorem eval_false_of_firstLive_none {F : DNF n} {ρ : Restr n} {x : Fin n → Bool}
    (hx : Compat ρ x) (h : firstLive F ρ = none) : F.eval x = false := by
  unfold DNF.eval
  rw [Bool.eq_false_iff]
  intro hany
  rw [List.any_eq_true] at hany
  obtain ⟨T, hT, hTx⟩ := hany
  have := List.find?_eq_none.1 h T hT
  simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    not_not] at this
  rw [eval_false_of_dead hx this] at hTx
  cases hTx

theorem eval_true_of_live_closed {T : Term n} {ρ : Restr n} {x : Fin n → Bool}
    (hx : Compat ρ x) (hd : ¬ T.Dead ρ) (hfree : T.free ρ = []) : T.eval x = true := by
  unfold Term.eval
  rw [List.all_eq_true]
  intro p hp
  simp only [beq_iff_eq]
  cases hρ : ρ p.1 with
  | none =>
    have : p.1 ∈ T.free ρ := mem_free.2 ⟨⟨p.2, hp⟩, hρ⟩
    rw [hfree] at this; cases this
  | some c =>
    rw [hx _ _ hρ]
    by_contra hne
    apply hd
    refine ⟨p, hp, Or.inl ?_⟩
    rw [hρ]
    cases hb : p.2 <;> cases c <;> simp_all

theorem cert_of_cdtAux : ∀ (k : ℕ) (F : DNF n) (ρ : Restr n) (t : ℕ), stars ρ ≤ k →
    cdtAux k F ρ ≤ t → ∀ x, Compat ρ x → ∃ S : Finset (Fin n), S.card ≤ t ∧
      (∀ v ∈ S, ρ v = none) ∧
      ∀ y, Compat ρ y → (∀ v ∈ S, y v = x v) → F.eval y = F.eval x := by
  intro k
  induction k with
  | zero =>
    intro F ρ t hk _ x hx
    refine ⟨∅, by simp, by simp, fun y hy _ => ?_⟩
    have hall : ∀ v, ρ v ≠ none := by
      intro v hv
      have : 0 < stars ρ := by
        unfold stars
        exact Finset.card_pos.2 ⟨v, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hv⟩⟩
      omega
    have : y = x := by
      funext v
      cases hρ : ρ v with
      | none => exact absurd hρ (hall v)
      | some b => rw [hy _ _ hρ, hx _ _ hρ]
    rw [this]
  | succ k ih =>
    intro F ρ t hk ht x hx
    cases hf : firstLive F ρ with
    | none =>
      refine ⟨∅, by simp, by simp, fun y hy _ => ?_⟩
      rw [eval_false_of_firstLive_none hy hf, eval_false_of_firstLive_none hx hf]
    | some T =>
      have hTF := firstLive_mem hf
      have hnd := firstLive_not_dead hf
      by_cases hV : T.free ρ = []
      · refine ⟨∅, by simp, by simp, fun y hy _ => ?_⟩
        have e1 : F.eval y = true := by
          unfold DNF.eval; rw [List.any_eq_true]
          exact ⟨T, hTF, eval_true_of_live_closed hy hnd hV⟩
        have e2 : F.eval x = true := by
          unfold DNF.eval; rw [List.any_eq_true]
          exact ⟨T, hTF, eval_true_of_live_closed hx hnd hV⟩
        rw [e1, e2]
      · rw [cdtAux_succ_some hf, if_neg hV] at ht
        have hsup : cdtAux k F (ext ρ (T.free ρ) x) ≤
            Finset.univ.sup fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π) :=
          Finset.le_sup (f := fun π : Fin n → Bool => cdtAux k F (ext ρ (T.free ρ) π))
            (Finset.mem_univ x)
        have hst := stars_ext (ρ := ρ) x (free_nodup T ρ) (fun v hv => free_star hv)
        have hpos : 0 < (T.free ρ).length := List.length_pos_iff.2 hV
        have hcx : Compat (ext ρ (T.free ρ) x) x := by
          intro v b hvb
          by_cases hv : v ∈ T.free ρ
          · rw [ext_of_mem hv] at hvb; exact Option.some.inj hvb
          · rw [ext_of_not_mem hv] at hvb; exact hx v b hvb
        obtain ⟨S, hS, hstar, hcert⟩ := ih F (ext ρ (T.free ρ) x) (t - (T.free ρ).length)
          (by omega) (by omega) x hcx
        classical
        refine ⟨(T.free ρ).toFinset ∪ S, ?_, ?_, ?_⟩
        · calc ((T.free ρ).toFinset ∪ S).card ≤ (T.free ρ).toFinset.card + S.card :=
              Finset.card_union_le _ _
            _ ≤ (T.free ρ).length + (t - (T.free ρ).length) :=
              Nat.add_le_add (List.toFinset_card_le _) hS
            _ ≤ t := by omega
        · intro v hv
          rcases Finset.mem_union.1 hv with hv | hv
          · exact free_star (List.mem_toFinset.1 hv)
          · have := hstar v hv
            by_cases hv' : v ∈ T.free ρ
            · rw [ext_of_mem hv'] at this; cases this
            · rwa [ext_of_not_mem hv'] at this
        · intro y hy hyx
          apply hcert y
          · intro v b hvb
            by_cases hv : v ∈ T.free ρ
            · rw [ext_of_mem hv] at hvb
              rw [hyx v (Finset.mem_union_left _ (List.mem_toFinset.2 hv))]
              exact Option.some.inj hvb
            · rw [ext_of_not_mem hv] at hvb; exact hy v b hvb
          · intro v hv; exact hyx v (Finset.mem_union_right _ hv)

theorem cert_of_cdt (F : DNF n) (ρ : Restr n) (t : ℕ) (h : cdt F ρ ≤ t) :
    ∀ x, Compat ρ x → ∃ S : Finset (Fin n), S.card ≤ t ∧ (∀ v ∈ S, ρ v = none) ∧
      ∀ y, Compat ρ y → (∀ v ∈ S, y v = x v) → F.eval y = F.eval x :=
  cert_of_cdtAux n F ρ t (stars_le ρ) h

end Core

namespace Core

open Plan

section
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def termOf (x : V → Bool) (S : Finset V) : Term (Fintype.card V) :=
  S.toList.map fun v => (Fintype.equivFin V v, x v)

theorem termOf_length (x : V → Bool) (S : Finset V) : (termOf x S).length = S.card := by
  simp [termOf]

theorem termOf_eval (x : V → Bool) (S : Finset V) (z : Fin (Fintype.card V) → Bool) :
    (termOf x S).eval z = true ↔ ∀ v ∈ S, z (Fintype.equivFin V v) = x v := by
  unfold termOf Term.eval
  rw [List.all_eq_true]
  constructor
  · intro h v hv
    have := h (Fintype.equivFin V v, x v) (List.mem_map.2 ⟨v, Finset.mem_toList.2 hv, rfl⟩)
    simpa using this
  · intro h p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    simpa using h v (Finset.mem_toList.1 hv)

theorem exists_dnf {w : ℕ} {f : BF V} (hf : Cert1 w f) :
    ∃ F : DNF (Fintype.card V), (∀ T ∈ F, T.length ≤ w) ∧
      ∀ z : Fin (Fintype.card V) → Bool, F.eval z = f (fun v => z (Fintype.equivFin V v)) := by
  classical
  choose! S hS using hf
  refine ⟨(Finset.univ.filter fun x : V → Bool => f x = true).toList.map fun x => termOf x (S x),
    ?_, ?_⟩
  · intro T hT
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hT
    rw [Finset.mem_toList, Finset.mem_filter] at hx
    rw [termOf_length]; exact (hS x hx.2).1
  · intro z
    rw [Bool.eq_iff_iff]
    unfold DNF.eval
    rw [List.any_eq_true]
    constructor
    · rintro ⟨T, hT, hTz⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hT
      rw [Finset.mem_toList, Finset.mem_filter] at hx
      rw [termOf_eval] at hTz
      exact (hS x hx.2).2 _ hTz
    · intro h
      refine ⟨termOf (fun v => z (Fintype.equivFin V v)) (S fun v => z (Fintype.equivFin V v)),
        List.mem_map.2 ⟨_, ?_, rfl⟩, ?_⟩
      · rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩
      · rw [termOf_eval]; intro v _; rfl

noncomputable def tr (ρ : Plan.Restr V) : Restr (Fintype.card V) :=
  fun i => ρ ((Fintype.equivFin V).symm i)

theorem tr_injective : Function.Injective (tr (V := V)) := by
  intro ρ ρ₂ h
  funext v
  have := congrFun h (Fintype.equivFin V v)
  simpa [tr] using this

theorem stars_tr (ρ : Plan.Restr V) [inst : Fintype (Stars ρ)] :
    @Fintype.card (Stars ρ) inst = stars (tr ρ) := by
  unfold stars
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ((Fintype.equivFin V).subtypeEquiv ?_)
  intro v
  simp [tr]

theorem low_of_cdt {f : BF V} {F : DNF (Fintype.card V)}
    (hF : ∀ z : Fin (Fintype.card V) → Bool, F.eval z = f (fun v => z (Fintype.equivFin V v)))
    (ρ : Plan.Restr V) (t : ℕ) (h : cdt F (tr ρ) ≤ t) : Low t (restr ρ f) := by
  classical
  have key : ∀ y : Stars ρ → Bool, ∃ S : Finset (Stars ρ), S.card ≤ t ∧
      ∀ y' : Stars ρ → Bool, (∀ s ∈ S, y' s = y s) → restr ρ f y' = restr ρ f y := by
    intro y
    have hc : ∀ y' : Stars ρ → Bool,
        Compat (tr ρ) (fun i => fill ρ y' ((Fintype.equivFin V).symm i)) := by
      intro y' i b hib
      have hne : ¬ ρ ((Fintype.equivFin V).symm i) = none := by
        intro h0; rw [tr] at hib; rw [h0] at hib; cases hib
      simp only [fill, dif_neg hne]
      rw [tr] at hib; rw [hib]; rfl
    have hval : ∀ y' : Stars ρ → Bool,
        restr ρ f y' = F.eval (fun i => fill ρ y' ((Fintype.equivFin V).symm i)) := by
      intro y'
      rw [hF]; unfold restr; congr 1; funext v; simp
    obtain ⟨S, hS, hstar, hcert⟩ := cert_of_cdt F (tr ρ) t h _ (hc y)
    refine ⟨Finset.univ.filter fun s : Stars ρ => Fintype.equivFin V s.1 ∈ S, ?_, ?_⟩
    · refine le_trans (Finset.card_le_card_of_injOn (fun s : Stars ρ => Fintype.equivFin V s.1)
        ?_ ?_) hS
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_filter] at hs
        exact hs.2
      · intro s _ s₂ _ hss
        exact Subtype.ext ((Fintype.equivFin V).injective hss)
    · intro y' hy'
      rw [hval, hval]
      apply hcert _ (hc y')
      intro i hi
      have hi0 : ρ ((Fintype.equivFin V).symm i) = none := hstar i hi
      simp only [fill, dif_pos hi0]
      apply hy'
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using hi⟩
  constructor
  · intro y hy
    obtain ⟨S, hS, hc⟩ := key y
    exact ⟨S, hS, fun y' hy' => by rw [hc y' hy', hy]⟩
  · intro y hy
    obtain ⟨S, hS, hc⟩ := key y
    exact ⟨S, hS, fun y' hy' => by rw [hc y' hy', hy]⟩

end

open scoped Classical in
/-- Independent-star weighted switching for functions on any finite index type. -/
theorem semanticProduct (V : Type) [Fintype V] [DecidableEq V] (w t : ℕ) (f : Plan.BF V)
    (hw : Plan.Cert1 w f) (ht : 1≤t) (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
    (∑ l ∈ Finset.range (Fintype.card V+1),
      (((Finset.univ.filter fun ρ : Plan.Restr V => Fintype.card (Plan.Stars ρ)=l ∧
        ¬Plan.Low t (Plan.restr ρ f)).card):ℝ)*u^l*v^(Fintype.card V-l))*v^t ≤
      (4*(w:ℝ)*u)^t*(u+2*v)^(Fintype.card V) := by
  classical
  obtain ⟨F, width, hF⟩ := exists_dnf hw
  have hA (l : ℕ) : (Finset.univ.filter fun ρ : Plan.Restr V =>
      Fintype.card (Stars ρ) = l ∧ ¬ Low t (restr ρ f)).card ≤ (bad F l t).card := by
    refine Finset.card_le_card_of_injOn tr ?_ (tr_injective.injOn)
    intro ρ hρ
    rw [Finset.mem_coe, Finset.mem_filter] at hρ
    rw [Finset.mem_coe]
    unfold bad
    rw [Finset.mem_filter, mem_R]
    refine ⟨by rw [← hρ.2.1]; exact (stars_tr ρ).symm, ?_⟩
    by_contra hlt
    exact hρ.2.2 (low_of_cdt hF ρ t (by omega))
  apply le_trans _ (productSwitch F w t width ht u v hu hv)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hv t)
  apply Finset.sum_le_sum
  intro l _
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hv _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hu _)
  exact_mod_cast hA l

end Core
end CliqueSwitch


namespace CliquePlant

def agrees (x y : Fin k → Fin m) : Finset (Fin k) := Finset.univ.filter fun i => x i=y i

/-- For a fixed planted transversal, count competitors with prescribed coincidence colors. -/
theorem agreeingCount (x : Fin k → Fin m) (S : Finset (Fin k)) :
    (Finset.univ.filter (fun y : Fin k → Fin m => agrees x y=S)).card ≤ m^(k-S.card) := by
  classical
  let drop := fun y : Fin k → Fin m => (fun i : ↥(Finset.univ\S) => y i)
  have inj : Set.InjOn drop ((Finset.univ.filter (fun y : Fin k → Fin m => agrees x y=S)) : Set _) := by
    intro y hy z hz eq
    have a := (Finset.mem_filter.mp hy).2
    have b := (Finset.mem_filter.mp hz).2
    funext i
    by_cases h : i∈S
    · have yy : x i=y i := (Finset.mem_filter.mp (show i∈agrees x y by rw [a]; exact h)).2
      have zz : x i=z i := (Finset.mem_filter.mp (show i∈agrees x z by rw [b]; exact h)).2
      exact yy.symm.trans zz
    · exact congrFun eq ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩
  have cnt : (Finset.univ\S).card=k-S.card := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  calc _ ≤ (Finset.univ : Finset (↥(Finset.univ\S) → Fin m)).card :=
          Finset.card_le_card_of_injOn drop (fun _ _ => Finset.mem_univ _) inj
       _ = _ := by simp [cnt]

/-- Exponent of m for the expected competitor count with t common vertices. -/
theorem gap (k t K e : ℤ) (allEdges : 2*K=k*(k-1)) (commonEdges : 2*e=t*(t-1)) :
    (k-1)*(k-t)-2*(K-e)= -t*(k-t) := by linarith [show k*(k-1)-t*(t-1)=(k-1)*(k-t)+t*(k-t) by ring]

theorem decay (k t : ℤ) (ht : 1≤t) (hk : t<k) : k-1≤t*(k-t) := by
  nlinarith [mul_nonneg (show 0≤t-1 by omega) (show 0≤k-t-1 by omega)]

end CliquePlant


namespace CliqueDraw

abbrev Board := List (Option Bool)

/-- Per-coordinate masses of star, zero, and one. -/
structure Law where
  star : ℝ
  zero : ℝ
  one : ℝ

def draw (a : Law) : ℕ → (Board → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => a.star*draw a n (fun xs => f (none::xs)) +
             a.zero*draw a n (fun xs => f (some false::xs)) + a.one*draw a n (fun xs => f (some true::xs))

theorem linear3 (a : Law) (n : ℕ) (x y z : ℝ) (f g h : Board → ℝ) :
    draw a n (fun v => x*f v + y*g v + z*h v)=x*draw a n f+y*draw a n g+z*draw a n h := by
  induction n generalizing f g h with
  | zero => rfl
  | succ n ih =>
    simp only [draw]
    rw [ih (fun xs => f (none::xs)) (fun xs => g (none::xs)) (fun xs => h (none::xs)),
        ih (fun xs => f (some false::xs)) (fun xs => g (some false::xs)) (fun xs => h (some false::xs)),
        ih (fun xs => f (some true::xs)) (fun xs => g (some true::xs)) (fun xs => h (some true::xs))]
    ring

def merge : Board → Board → Board := List.zipWith fun x y => x.orElse (fun _ => y)

def comp (a b : Law) : Law := ⟨a.star*b.star,a.zero+a.star*b.zero,a.one+a.star*b.one⟩

/-- Restrict coordinates twice with independent laws. This identity holds for an
arbitrary real-valued statistic of the full restriction. -/
theorem compose (a b : Law) (bn : b.star+b.zero+b.one=1) (n : ℕ) (f : Board → ℝ) :
    draw a n (fun r => draw b n (fun s => f (merge r s)))=draw (comp a b) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [draw,merge,List.zipWith_cons_cons,Option.orElse]
    have h (c : Option Bool) :
      draw a n (fun r => draw b n (fun s => f (c::merge r s))) =
        draw (comp a b) n (fun xs => f (c::xs)) := ih (fun xs => f (c::xs))
    change a.star * draw a n (fun r => b.star*draw b n (fun s => f (none::merge r s)) + b.zero*draw b n (fun s => f (some false::merge r s)) + b.one*draw b n (fun s => f (some true::merge r s))) +
      a.zero * draw a n (fun r => b.star*draw b n (fun s => f (some false::merge r s)) + b.zero*draw b n (fun s => f (some false::merge r s)) + b.one*draw b n (fun s => f (some false::merge r s))) +
      a.one * draw a n (fun r => b.star*draw b n (fun s => f (some true::merge r s)) + b.zero*draw b n (fun s => f (some true::merge r s)) + b.one*draw b n (fun s => f (some true::merge r s))) = _
    simp_rw [linear3,h]
    simp only [show (comp a b).star=a.star*b.star from rfl,
      show (comp a b).zero=a.zero+a.star*b.zero from rfl,
      show (comp a b).one=a.one+a.star*b.one from rfl]
    linear_combination (a.zero*(draw (comp a b) n (fun xs => f (some false::xs)))+
                        a.one*(draw (comp a b) n (fun xs => f (some true::xs))))*bn

noncomputable def fair (u : ℝ) : Law := ⟨u,(1-u)/2,(1-u)/2⟩

theorem fair_join (u v : ℝ) : comp (fair u) (fair v)=fair (u*v) := by
  cases (show True by trivial)
  unfold comp fair; congr 1 <;> ring

/-- Biased restriction as a zero screen followed by one independent fair restriction. -/
theorem screen (q p z : ℝ) (hz : z=q+2*(1-q)*p) (hn : z≠0) :
    comp ⟨z,1-z,0⟩ (fair (q/z))=⟨q,(1-q)*(1-p),(1-q)*p⟩ := by
  unfold comp fair; congr 1 <;> field_simp <;> nlinarith [hz]

end CliqueDraw


namespace CliqueWires
open PEqualNP.CircuitLowerBounds

/-- Index N represents all out-of-range reads at an N-wire gate; its value and depth are zero. -/
noncomputable def reads (N : ℕ) (g : Gate) : List ℕ := ((Finset.range (N+1)).filter fun j =>
    (g.inputs.map (fun i => min i N)).contains j).toList

theorem mem_reads {N : ℕ} {g : Gate} {j : ℕ} : j∈reads N g ↔ ∃ i∈g.inputs,min i N=j := by
  simp only [reads,Finset.mem_toList,Finset.mem_filter,Finset.mem_range,List.contains_iff_mem,List.mem_map]
  constructor
  · exact And.right
  · rintro ⟨i,hi,rfl⟩; exact ⟨Nat.lt_succ_of_le (min_le_right _ _),i,hi,rfl⟩

theorem size_reads (N : ℕ) (g : Gate) : (reads N g).length≤N+1 := by
  unfold reads
  simpa only [Finset.length_toList,Finset.card_range] using
    (Finset.card_filter_le (Finset.range (N+1)) (fun j => (g.inputs.map (fun i => min i N)).contains j))

theorem value_min {α : Type} (w : List α) (i : ℕ) (b : α) :
    w.getD (min i w.length) b=w.getD i b := by
  by_cases h : i<w.length
  · rw [min_eq_left h.le]
  · rw [min_eq_right (Nat.le_of_not_gt h)]
    simp [List.getD_eq_getElem?_getD,h]

theorem node_value (w : List Bool) (g : Gate) (ops : g.op=.and ∨ g.op=.or) :
    g.op.eval ((reads w.length g).map fun i => w.getD i false) =
      g.op.eval (g.inputs.map fun i => w.getD i false) := by
  apply Bool.eq_iff_iff.mpr
  rcases ops with h|h
  · simp only [h,GateOp.eval,List.all_map,Function.id_comp,List.all_eq_true]
    constructor
    · intro old i hi; simpa only [value_min] using old _ (mem_reads.mpr ⟨i,hi,rfl⟩)
    · intro old j hj; obtain ⟨i,hi,rfl⟩ := mem_reads.mp hj; simpa only [value_min] using old i hi
  · simp only [h,GateOp.eval,List.any_map,Function.id_comp,List.any_eq_true]
    constructor
    · rintro ⟨j,hj,t⟩; obtain ⟨i,hi,rfl⟩ := mem_reads.mp hj; exact ⟨i,hi,by simpa only [value_min] using t⟩
    · rintro ⟨i,hi,t⟩; exact ⟨_,mem_reads.mpr ⟨i,hi,rfl⟩,by simpa only [value_min] using t⟩

theorem fold_limit (xs : List ℕ) (n : ℕ) : xs.foldr max 0≤n ↔ ∀ i∈xs,i≤n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,max_le_iff]

theorem node_depth (w : List ℕ) (g : Gate) :
    ((reads w.length g).map (fun i => w.getD i 0)).foldr max 0 =
      (g.inputs.map (fun i => w.getD i 0)).foldr max 0 := by
  have eq (q : ℕ) : ((reads w.length g).map (fun i => w.getD i 0)).foldr max 0≤q ↔
        (g.inputs.map (fun i => w.getD i 0)).foldr max 0≤q := by
    simp only [fold_limit,List.forall_mem_map]
    constructor
    · intro hh i hi; simpa only [value_min] using hh _ (mem_reads.mpr ⟨i,hi,rfl⟩)
    · intro hh j hj; obtain ⟨i,hi,rfl⟩ := mem_reads.mp hj; simpa only [value_min] using hh i hi
  exact Nat.le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

noncomputable def norm : ℕ → List Gate → List Gate
  | _,[] => []
  | N,g::gs => {g with inputs:=reads N g} :: norm (N+1) gs

theorem preserves (gs : List Gate) (w : List Bool) (ops : ∀ g∈gs, g.op=.and ∨ g.op=.or) :
    (norm w.length gs).foldl (fun l g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) w =
      gs.foldl (fun l g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [norm,List.foldl_cons,node_value w g (ops _ (List.mem_cons_self ..))]
    simpa using ih (w++[g.op.eval (g.inputs.map fun j => w.getD j false)])
      (fun _ h => ops _ (List.mem_cons_of_mem _ h))

theorem preservesDepth (gs : List Gate) (w : List ℕ) :
    (norm w.length gs).foldl (fun l g => l++[(g.inputs.map fun j => l.getD j 0).foldr max 0+1]) w =
      gs.foldl (fun l g => l++[(g.inputs.map fun j => l.getD j 0).foldr max 0+1]) w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [norm,List.foldl_cons,node_depth]
    simpa using ih (w++[(g.inputs.map fun j => w.getD j 0).foldr max 0+1])

end CliqueWires
