import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171425

def IsG (n : ℕ) (G : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, G i j = G j i ∧ (i = j → G i j = false)

def nbs (n : ℕ) (G : Fin n → Fin n → Bool) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => G v u = true)

def cl (n : ℕ) (G : Fin n → Fin n → Bool) : Set ℕ :=
  {c : ℕ | ∃ K : Finset (Fin n), K.card = c ∧ ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j = true}

def sub (n : ℕ) (G : Fin n → Fin n → Bool) (v : Fin n) :
    Fin (nbs n G v).card → Fin (nbs n G v).card → Bool :=
  fun i j => G ((nbs n G v).orderEmbOfFin rfl i) ((nbs n G v).orderEmbOfFin rfl j)

theorem mem_nbs (n : ℕ) (G : Fin n → Fin n → Bool) (v u : Fin n) :
    u ∈ nbs n G v ↔ G v u = true := by
  simp [nbs]

theorem emb_mem (n : ℕ) (G : Fin n → Fin n → Bool) (v : Fin n) (i : Fin (nbs n G v).card) :
    G v ((nbs n G v).orderEmbOfFin rfl i) = true :=
  (mem_nbs n G v _).1 (Finset.orderEmbOfFin_mem _ _ i)

theorem cl_le (n : ℕ) (G : Fin n → Fin n → Bool) : ∀ c ∈ cl n G, c ≤ n := by
  rintro c ⟨K, rfl, -⟩
  have h := Finset.card_le_univ K
  rw [Fintype.card_fin] at h
  exact h

theorem cl_bdd (n : ℕ) (G : Fin n → Fin n → Bool) : BddAbove (cl n G) :=
  ⟨n, fun c hc => cl_le n G c hc⟩

theorem cl_zero (n : ℕ) (G : Fin n → Fin n → Bool) : 0 ∈ cl n G :=
  ⟨∅, Finset.card_empty, fun i hi => absurd hi (Finset.notMem_empty i)⟩

theorem cl_sup_mem (n : ℕ) (G : Fin n → Fin n → Bool) : sSup (cl n G) ∈ cl n G :=
  Nat.sSup_mem ⟨0, cl_zero n G⟩ (cl_bdd n G)

theorem sub_isG (n : ℕ) (G : Fin n → Fin n → Bool) (v : Fin n) (hG : IsG n G) :
    IsG (nbs n G v).card (sub n G v) := by
  intro i j
  constructor
  · show G ((nbs n G v).orderEmbOfFin rfl i) ((nbs n G v).orderEmbOfFin rfl j) =
      G ((nbs n G v).orderEmbOfFin rfl j) ((nbs n G v).orderEmbOfFin rfl i)
    exact (hG _ _).1
  · intro h
    show G ((nbs n G v).orderEmbOfFin rfl i) ((nbs n G v).orderEmbOfFin rfl j) = false
    exact (hG _ _).2 (congrArg ((nbs n G v).orderEmbOfFin rfl) h)

theorem up (n : ℕ) (G : Fin n → Fin n → Bool) (hG : IsG n G) (v : Fin n) :
    sSup (cl (nbs n G v).card (sub n G v)) + 1 ≤ sSup (cl n G) := by
  obtain ⟨K, hK, hcl⟩ := cl_sup_mem (nbs n G v).card (sub n G v)
  apply le_csSup (cl_bdd n G)
  refine ⟨insert v (K.map ((nbs n G v).orderEmbOfFin rfl).toEmbedding), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_map, hK]
    intro hv
    rw [Finset.mem_map] at hv
    obtain ⟨i, _, hi⟩ := hv
    have h3 := emb_mem n G v i
    rw [show (nbs n G v).orderEmbOfFin rfl i = v from hi, (hG v v).2 rfl] at h3
    exact Bool.false_ne_true h3
  · intro a ha b hb hab
    rw [Finset.mem_insert, Finset.mem_map] at ha hb
    rcases ha with ha | ⟨i, hi, ha⟩ <;> rcases hb with hb | ⟨j, hj, hb⟩
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha, ← hb]
      exact emb_mem n G v j
    · rw [hb, ← ha, (hG _ _).1]
      exact emb_mem n G v i
    · rw [← ha, ← hb]
      exact hcl i hi j hj (fun h => hab (by rw [← ha, ← hb, h]))

theorem down (n : ℕ) (G : Fin (n + 1) → Fin (n + 1) → Bool) :
    sSup (cl (n + 1) G) ≤ 1 + Finset.univ.sup (fun v : Fin (n + 1) => sSup (cl (nbs (n + 1) G v).card (sub (n + 1) G v))) := by
  obtain ⟨K, hK, hcl⟩ := cl_sup_mem (n + 1) G
  rcases K.eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · rw [← hK, h0, Finset.card_empty]
    exact Nat.zero_le _
  · have hsub : K.erase v ⊆ nbs (n + 1) G v := by
      intro u hu
      rw [Finset.mem_erase] at hu
      exact (mem_nbs _ _ _ _).2 (hcl v hv u hu.2 (Ne.symm hu.1))
    have hmem : (K.erase v).card ∈ cl (nbs (n + 1) G v).card (sub (n + 1) G v) := by
      refine ⟨Finset.univ.filter (fun i => ((nbs (n + 1) G v).orderEmbOfFin rfl) i ∈ K.erase v), ?_, ?_⟩
      · rw [← Finset.card_map ((nbs (n + 1) G v).orderEmbOfFin rfl).toEmbedding]
        congr 1
        ext u
        rw [Finset.mem_map]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.1 hi).2
        · intro hu
          have hr : u ∈ Set.range ((nbs (n + 1) G v).orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_coe.2 (hsub hu)
          obtain ⟨i, rfl⟩ := hr
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩, rfl⟩
      · intro i hi j hj hij
        have h1 := (Finset.mem_erase.1 (Finset.mem_filter.1 hi).2).2
        have h2 := (Finset.mem_erase.1 (Finset.mem_filter.1 hj).2).2
        exact hcl _ h1 _ h2 (fun h => hij (((nbs (n + 1) G v).orderEmbOfFin rfl).injective h))
    have h1 := le_csSup (cl_bdd _ _) hmem
    have h2 : sSup (cl (nbs (n + 1) G v).card (sub (n + 1) G v)) ≤ Finset.univ.sup (fun v : Fin (n + 1) => sSup (cl (nbs (n + 1) G v).card (sub (n + 1) G v))) :=
      Finset.le_sup (f := (fun v : Fin (n + 1) => sSup (cl (nbs (n + 1) G v).card (sub (n + 1) G v)))) (Finset.mem_univ v)
    have h3 : (K.erase v).card + 1 = K.card := Finset.card_erase_add_one hv
    rw [← hK]
    omega

theorem step (n : ℕ) (G : Fin (n + 1) → Fin (n + 1) → Bool) (hG : IsG (n + 1) G) :
    sSup (cl (n + 1) G) = 1 + Finset.univ.sup (fun v : Fin (n + 1) => sSup (cl (nbs (n + 1) G v).card (sub (n + 1) G v))) := by
  apply le_antisymm (down n G)
  have hup := fun v => up (n + 1) G hG v
  have h0 := hup 0
  have hs : Finset.univ.sup (fun v : Fin (n + 1) => sSup (cl (nbs (n + 1) G v).card (sub (n + 1) G v))) ≤ sSup (cl (n + 1) G) - 1 :=
    Finset.sup_le (fun v _ => by
      have h := hup v
      show sSup (cl (nbs (n + 1) G v).card (sub (n + 1) G v)) ≤ sSup (cl (n + 1) G) - 1
      omega)
  omega

theorem core (μ : (n : ℕ) → (Fin n → Fin n → Bool) → ℕ)
    (h0 : ∀ G : Fin 0 → Fin 0 → Bool, μ 0 G = 0)
    (hs : ∀ (n : ℕ) (G : Fin (n + 1) → Fin (n + 1) → Bool), IsG (n + 1) G →
      μ (n + 1) G = 1 + Finset.univ.sup (fun v : Fin (n + 1) =>
        μ (nbs (n + 1) G v).card (sub (n + 1) G v))) :
    ∀ (n : ℕ) (G : Fin n → Fin n → Bool), IsG n G → μ n G = sSup (cl n G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hG
    cases n with
    | zero =>
      rw [h0 G]
      have h := csSup_le ⟨0, cl_zero 0 G⟩ (fun c hc => cl_le 0 G c hc)
      omega
    | succ n =>
      rw [hs n G hG, step n G hG]
      congr 1
      apply Finset.sup_congr rfl
      intro v _
      have hlt : (nbs (n + 1) G v).card < n + 1 := by
        have hss : nbs (n + 1) G v ⊆ Finset.univ.erase v := by
          intro u hu
          rw [Finset.mem_erase]
          refine ⟨fun h => ?_, Finset.mem_univ _⟩
          have h3 := (mem_nbs _ _ _ _).1 hu
          rw [h, (hG v v).2 rfl] at h3
          exact Bool.false_ne_true h3
        have hc := Finset.card_le_card hss
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
        omega
      exact ih (nbs (n + 1) G v).card hlt (sub (n + 1) G v) (sub_isG (n + 1) G v hG)

end PEqualNP.Outside.L_meta_171425

open PEqualNP.Outside.L_meta_171425 in
theorem PEqualNP.Outside.L_meta_171425 : ∀ (μ : (n : ℕ) → (Fin n → Fin n → Bool) → ℕ),
  let graph : (n : ℕ) → (Fin n → Fin n → Bool) → Prop := fun n G =>
    ∀ i j : Fin n, G i j = G j i ∧ (i = j → G i j = false)
  let nb : (n : ℕ) → (Fin n → Fin n → Bool) → Fin n → Finset (Fin n) := fun n G v =>
    Finset.univ.filter (fun u => G v u = true)
  let cliqueNum : (n : ℕ) → (Fin n → Fin n → Bool) → ℕ := fun n G =>
    sSup {c : ℕ | ∃ K : Finset (Fin n), K.card = c ∧ ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j = true}
  (∀ G : Fin 0 → Fin 0 → Bool, μ 0 G = 0) →
  (∀ (n : ℕ) (G : Fin (n + 1) → Fin (n + 1) → Bool), graph (n + 1) G →
    μ (n + 1) G = 1 + Finset.univ.sup (fun v : Fin (n + 1) =>
      μ (nb (n + 1) G v).card (fun i j =>
        G ((nb (n + 1) G v).orderEmbOfFin rfl i) ((nb (n + 1) G v).orderEmbOfFin rfl j)))) →
  ∀ (n : ℕ) (G : Fin n → Fin n → Bool), graph n G → μ n G = cliqueNum n G := by
  intro μ
  exact core μ
