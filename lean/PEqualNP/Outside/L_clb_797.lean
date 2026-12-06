import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_797

abbrev Col (k : ℕ) : Type :=
  {f : (Fin k → Fin 3) → Fin 3 // ∀ x y : Fin k → Fin 3, (∀ i : Fin k, x i ≠ y i) → f x ≠ f y}

abbrev Per : Type := {π : Fin 3 → Fin 3 // π 0 ≠ π 1 ∧ π 0 ≠ π 2 ∧ π 1 ≠ π 2}

def ext {m : ℕ} (t : Fin 3) (a : Fin m → Fin 3) : Fin (m + 1) → Fin 3 := Fin.cons t a

theorem ext_zero {m : ℕ} (t : Fin 3) (a : Fin m → Fin 3) : ext t a 0 = t := by
  simp [ext]

theorem ext_succ {m : ℕ} (t : Fin 3) (a : Fin m → Fin 3) (i : Fin m) : ext t a i.succ = a i := by
  simp [ext]

theorem ext_tail {m : ℕ} (x : Fin (m + 1) → Fin 3) : ext (x 0) (Fin.tail x) = x := by
  simp [ext]

theorem tail_ext {m : ℕ} (t : Fin 3) (a : Fin m → Fin 3) : Fin.tail (ext t a) = a := by
  simp [ext]

theorem fin3 (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (t : Fin 3) : P t := by
  rcases t with ⟨v, hv⟩
  have h : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

theorem third : ∀ x y : Fin 3, ∃ z : Fin 3, z ≠ x ∧ z ≠ y := by decide

theorem plus : ∀ x : Fin 3, x ≠ x + 1 ∧ x ≠ x + 2 ∧ x + 1 ≠ x + 2 := by decide

theorem rows1 : ∀ a0 a1 a2 b0 b1 b2 : Fin 3,
    (a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2) →
    (a0 ≠ b1 ∧ a0 ≠ b2 ∧ a1 ≠ b0 ∧ a1 ≠ b2 ∧ a2 ≠ b0 ∧ a2 ≠ b1) →
    b0 = a0 ∧ b1 = a1 ∧ b2 = a2 := by decide +kernel

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 800000 in
theorem rows2 : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 : Fin 3,
    (a0 ≠ b1 ∧ a0 ≠ b2 ∧ a1 ≠ b0 ∧ a1 ≠ b2 ∧ a2 ≠ b0 ∧ a2 ≠ b1) →
    (a0 ≠ c1 ∧ a0 ≠ c2 ∧ a1 ≠ c0 ∧ a1 ≠ c2 ∧ a2 ≠ c0 ∧ a2 ≠ c1) →
    (b0 ≠ c1 ∧ b0 ≠ c2 ∧ b1 ≠ c0 ∧ b1 ≠ c2 ∧ b2 ≠ c0 ∧ b2 ≠ c1) →
    (a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2) ∨ (a0 = a1 ∧ a1 = a2) := by decide +kernel

theorem inj_of (π : Fin 3 → Fin 3) (h : π 0 ≠ π 1 ∧ π 0 ≠ π 2 ∧ π 1 ≠ π 2) :
    ∀ t s : Fin 3, t ≠ s → π t ≠ π s := by
  intro t
  refine fin3 (fun t => ∀ s : Fin 3, t ≠ s → π t ≠ π s) ?_ ?_ ?_ t
  · intro s
    refine fin3 (fun s => (0 : Fin 3) ≠ s → π 0 ≠ π s) ?_ ?_ ?_ s
    · intro h0; exact absurd rfl h0
    · intro _; exact h.1
    · intro _; exact h.2.1
  · intro s
    refine fin3 (fun s => (1 : Fin 3) ≠ s → π 1 ≠ π s) ?_ ?_ ?_ s
    · intro _; exact fun e => h.1 e.symm
    · intro h0; exact absurd rfl h0
    · intro _; exact h.2.2
  · intro s
    refine fin3 (fun s => (2 : Fin 3) ≠ s → π 2 ≠ π s) ?_ ?_ ?_ s
    · intro _; exact fun e => h.2.1 e.symm
    · intro _; exact fun e => h.2.2 e.symm
    · intro h0; exact absurd rfl h0

theorem cross {m : ℕ} (f : (Fin (m + 1) → Fin 3) → Fin 3)
    (hf : ∀ x y : Fin (m + 1) → Fin 3, (∀ i : Fin (m + 1), x i ≠ y i) → f x ≠ f y)
    (a b : Fin m → Fin 3) (hab : ∀ i : Fin m, a i ≠ b i) (t s : Fin 3) (hts : t ≠ s) :
    f (ext t a) ≠ f (ext s b) := by
  apply hf
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [ext_zero, ext_zero]
    exact hts
  · rw [ext_succ, ext_succ]
    exact hab j

theorem cross6 {m : ℕ} (f : (Fin (m + 1) → Fin 3) → Fin 3)
    (hf : ∀ x y : Fin (m + 1) → Fin 3, (∀ i : Fin (m + 1), x i ≠ y i) → f x ≠ f y)
    (a b : Fin m → Fin 3) (hab : ∀ i : Fin m, a i ≠ b i) :
    f (ext 0 a) ≠ f (ext 1 b) ∧ f (ext 0 a) ≠ f (ext 2 b) ∧ f (ext 1 a) ≠ f (ext 0 b) ∧
    f (ext 1 a) ≠ f (ext 2 b) ∧ f (ext 2 a) ≠ f (ext 0 b) ∧ f (ext 2 a) ≠ f (ext 1 b) :=
  ⟨cross f hf a b hab 0 1 (by decide), cross f hf a b hab 0 2 (by decide),
   cross f hf a b hab 1 0 (by decide), cross f hf a b hab 1 2 (by decide),
   cross f hf a b hab 2 0 (by decide), cross f hf a b hab 2 1 (by decide)⟩

theorem shape {m : ℕ} (f : (Fin (m + 1) → Fin 3) → Fin 3)
    (hf : ∀ x y : Fin (m + 1) → Fin 3, (∀ i : Fin (m + 1), x i ≠ y i) → f x ≠ f y) :
    (∃ π : Fin 3 → Fin 3, (π 0 ≠ π 1 ∧ π 0 ≠ π 2 ∧ π 1 ≠ π 2) ∧ ∀ x, f x = π (x 0)) ∨
    (∃ h : (Fin m → Fin 3) → Fin 3,
      (∀ a b : Fin m → Fin 3, (∀ i : Fin m, a i ≠ b i) → h a ≠ h b) ∧ ∀ x, f x = h (Fin.tail x)) := by
  by_cases hex : ∃ a : Fin m → Fin 3,
      f (ext 0 a) ≠ f (ext 1 a) ∧ f (ext 0 a) ≠ f (ext 2 a) ∧ f (ext 1 a) ≠ f (ext 2 a)
  · left
    obtain ⟨a, ha⟩ := hex
    refine ⟨fun t => f (ext t a), ha, ?_⟩
    have key : ∀ c : Fin m → Fin 3, ∀ t : Fin 3, f (ext t c) = f (ext t a) := by
      intro c
      choose th hth using third
      have hab : ∀ i : Fin m, a i ≠ th (a i) (c i) := fun i => fun e => (hth (a i) (c i)).1 e.symm
      have hbc : ∀ i : Fin m, th (a i) (c i) ≠ c i := fun i => (hth (a i) (c i)).2
      have h1 := rows1 _ _ _ _ _ _ ha (cross6 f hf a (fun i => th (a i) (c i)) hab)
      have hb : f (ext 0 (fun i => th (a i) (c i))) ≠ f (ext 1 (fun i => th (a i) (c i))) ∧
          f (ext 0 (fun i => th (a i) (c i))) ≠ f (ext 2 (fun i => th (a i) (c i))) ∧
          f (ext 1 (fun i => th (a i) (c i))) ≠ f (ext 2 (fun i => th (a i) (c i))) := by
        rw [h1.1, h1.2.1, h1.2.2]
        exact ha
      have h2 := rows1 _ _ _ _ _ _ hb (cross6 f hf (fun i => th (a i) (c i)) c hbc)
      intro t
      refine fin3 (fun t => f (ext t c) = f (ext t a)) ?_ ?_ ?_ t
      · exact h2.1.trans h1.1
      · exact h2.2.1.trans h1.2.1
      · exact h2.2.2.trans h1.2.2
    intro x
    have h := key (Fin.tail x) (x 0)
    rw [ext_tail] at h
    exact h
  · right
    have const : ∀ a : Fin m → Fin 3, f (ext 0 a) = f (ext 1 a) ∧ f (ext 1 a) = f (ext 2 a) := by
      intro a
      have h := rows2 (f (ext 0 a)) (f (ext 1 a)) (f (ext 2 a)) _ _ _ _ _ _
        (cross6 f hf a (fun i => a i + 1) (fun i => (plus (a i)).1))
        (cross6 f hf a (fun i => a i + 2) (fun i => (plus (a i)).2.1))
        (cross6 f hf (fun i => a i + 1) (fun i => a i + 2) (fun i => (plus (a i)).2.2))
      rcases h with h | h
      · exact absurd ⟨a, h⟩ hex
      · exact h
    refine ⟨fun a => f (ext 0 a), ?_, ?_⟩
    · intro a b hab
      have h := cross f hf a b hab 0 1 (by decide)
      rw [← (const b).1] at h
      exact h
    · intro x
      have hc := const (Fin.tail x)
      have h : ∀ t : Fin 3, f (ext t (Fin.tail x)) = f (ext 0 (Fin.tail x)) := by
        intro t
        refine fin3 (fun t => f (ext t (Fin.tail x)) = f (ext 0 (Fin.tail x))) ?_ ?_ ?_ t
        · rfl
        · exact hc.1.symm
        · exact (hc.1.trans hc.2).symm
      have h' := h (x 0)
      rw [ext_tail] at h'
      exact h'

def emb (m : ℕ) : Col m ⊕ Per → Col (m + 1)
  | Sum.inl h => ⟨fun x => h.1 (Fin.tail x),
      fun x y hxy => h.2 (Fin.tail x) (Fin.tail y) (fun i => hxy i.succ)⟩
  | Sum.inr π => ⟨fun x => π.1 (x 0), fun x y hxy => inj_of π.1 π.2 (x 0) (y 0) (hxy 0)⟩

theorem emb_inl (m : ℕ) (h : Col m) (x : Fin (m + 1) → Fin 3) :
    (emb m (Sum.inl h)).1 x = h.1 (Fin.tail x) := rfl

theorem emb_inr (m : ℕ) (π : Per) (x : Fin (m + 1) → Fin 3) :
    (emb m (Sum.inr π)).1 x = π.1 (x 0) := rfl

theorem emb_inj (m : ℕ) : Function.Injective (emb m) := by
  intro u v huv
  have hfun : ∀ x, (emb m u).1 x = (emb m v).1 x := fun x => by rw [huv]
  rcases u with h | π <;> rcases v with h' | π'
  · congr 1
    apply Subtype.ext
    funext a
    have e := hfun (ext 0 a)
    rw [emb_inl, emb_inl, tail_ext] at e
    exact e
  · exfalso
    have h0 := hfun (ext 0 (fun _ => 0))
    have h1 := hfun (ext 1 (fun _ => 0))
    rw [emb_inl, emb_inr, tail_ext, ext_zero] at h0 h1
    exact π'.2.1 (h0.symm.trans h1)
  · exfalso
    have h0 := hfun (ext 0 (fun _ => 0))
    have h1 := hfun (ext 1 (fun _ => 0))
    rw [emb_inr, emb_inl, tail_ext, ext_zero] at h0 h1
    exact π.2.1 (h0.trans h1.symm)
  · congr 1
    apply Subtype.ext
    funext t
    have e := hfun (ext t (fun _ => 0))
    rw [emb_inr, emb_inr, ext_zero] at e
    exact e

theorem emb_surj (m : ℕ) : Function.Surjective (emb m) := by
  rintro ⟨f, hf⟩
  rcases shape f hf with ⟨π, hπ, hfx⟩ | ⟨h, hh, hfx⟩
  · refine ⟨Sum.inr ⟨π, hπ⟩, ?_⟩
    apply Subtype.ext
    funext x
    rw [emb_inr]
    exact (hfx x).symm
  · refine ⟨Sum.inl ⟨h, hh⟩, ?_⟩
    apply Subtype.ext
    funext x
    rw [emb_inl]
    exact (hfx x).symm

theorem per_card : Nat.card Per = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem step (m : ℕ) : Nat.card (Col (m + 1)) = Nat.card (Col m) + 6 := by
  have h := Nat.card_congr (Equiv.ofBijective (emb m) ⟨emb_inj m, emb_surj m⟩)
  rw [← h, Nat.card_sum, per_card]

theorem zero_card : Nat.card (Col 0) = 0 := by
  have : IsEmpty (Col 0) :=
    ⟨fun f => f.2 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) rfl⟩
  exact Nat.card_of_isEmpty

end PEqualNP.Outside.L_clb_797

theorem PEqualNP.Outside.L_clb_797 : (
  ∀ k : ℕ,
    Nat.card {f : (Fin k → Fin 3) → Fin 3 //
      ∀ x y : Fin k → Fin 3, (∀ i : Fin k, x i ≠ y i) → f x ≠ f y} = 6 * k
  ) := by
  intro k
  induction k with
  | zero =>
    have h := PEqualNP.Outside.L_clb_797.zero_card
    rw [Nat.mul_zero]
    exact h
  | succ m ih =>
    have h := PEqualNP.Outside.L_clb_797.step m
    have ih' : Nat.card (PEqualNP.Outside.L_clb_797.Col m) = 6 * m := ih
    show Nat.card (PEqualNP.Outside.L_clb_797.Col (m + 1)) = 6 * (m + 1)
    omega
