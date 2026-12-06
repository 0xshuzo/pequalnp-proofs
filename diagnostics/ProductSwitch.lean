import PEqualNP.Defs

namespace CliqueSwitch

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

end Core
end CliqueSwitch
