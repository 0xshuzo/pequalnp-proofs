import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1712_aux

open Finset

noncomputable section

private def bag {α : Type} [Fintype α] (P : α → Prop) : Finset α :=
  @Finset.filter α P (fun x => Classical.propDecidable (P x)) univ

private theorem mem_bag {α : Type} [Fintype α] {P : α → Prop} {x : α} :
    x ∈ bag P ↔ P x := by simp [bag]

private abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
private abbrev Cover (n : ℕ) := Finset (Fin n)

private def Hit {n : ℕ} (G : Edges n) (C : Cover n) :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def Simple {n : ℕ} (G : Edges n) :=
  ∀ e ∈ G, e.1 < e.2

private def Budget {n : ℕ} (G : Edges n) (d : ℕ) :=
  ∃ D S : Cover n, D.card ≤ d ∧ ∀ e ∈ G,
    e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)

private def Mask {n p : ℕ} (s : Fin p → Fin n) (C : Cover n) : Cover p :=
  bag fun i => s i ∉ C

private def Best {n : ℕ} (G : Edges n) (w : Fin n → ℕ) (C : Cover n) :=
  Hit G C ∧ ∀ T, Hit G T → C.sum w ≤ T.sum w

private def Ground {n p : ℕ} (G : Edges n) (s : Fin p → Fin n) (w : Fin n → ℕ)
    (copies : Cover p → ℕ) :=
  ∀ X, (bag fun C : Cover n => Hit G C ∧ Mask s C = X ∧
    ∀ T, Hit G T → C.sum w ≤ T.sum w).card = copies X

private def Res {p t : ℕ} (A : Finset (Fin p × Fin t)) (F : Edges t)
    (U : Cover p) (T : Cover p × Cover t) :=
  T.1 ⊆ U ∧ Hit F T.2 ∧ ∀ e ∈ A, e.1 ∈ U → e.1 ∈ T.1 ∨ e.2 ∈ T.2

private def Join {n p t : ℕ} (G : Edges n) (s : Fin p → Fin n)
    (A : Finset (Fin p × Fin t)) (F : Edges t) (T : Cover n × Cover t) :=
  Hit G T.1 ∧ Hit F T.2 ∧ ∀ e ∈ A, s e.1 ∈ T.1 ∨ e.2 ∈ T.2

private def Pool {n p : ℕ} (a : Fin p → ℕ) (copies : Cover p → ℕ)
    (G : Edges n) (s : Fin p → Fin n) (w : Fin n → ℕ) :=
  (∀ i, w (s i) = a i) ∧ ∃ K : ℕ,
  (∀ l, (∃ C, Hit G C ∧ C.sum w ≤ l) ↔ K ≤ l) ∧
  ∀ (t : ℕ) (A : Finset (Fin p × Fin t)) (F : Edges t), Simple F →
    ∃ b : ℕ,
      (∀ l, (∃ U ∈ bag (fun U => 0 < copies U), ∃ T, Res A F U T ∧ T.1.sum a+T.2.card ≤ l) ↔ b ≤ l) ∧
      (∀ l, (∃ T, Join G s A F T ∧ T.1.sum w+T.2.card ≤ K+l) ↔ b ≤ l) ∧
      (bag (fun T => Join G s A F T ∧ T.1.sum w+T.2.card = K+b)).card =
        (bag fun U => 0 < copies U).sum (fun U => copies U *
          (bag fun T => Res A F U T ∧ T.1.sum a+T.2.card = b).card)

private theorem min_price {α : Type} [Fintype α] (P : α → Prop) (w : α → ℕ)
    (h : ∃ x, P x) : ∃ k, (∀ x, P x → k ≤ w x) ∧ ∃ x, P x ∧ w x = k := by
  classical
  obtain ⟨x, hx⟩ := h
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (bag P) w ⟨x, mem_bag.mpr hx⟩
  exact ⟨w u, fun v hv => hmin v (mem_bag.mpr hv), u, mem_bag.mp hu, rfl⟩

private def base (n p : ℕ) : Fin n ↪ Fin (n+2*p) where
  toFun j := ⟨j.val, by have := j.isLt; omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (fun v : Fin (n+2*p) => v.val) h)

private def middle (n p : ℕ) : Fin p ↪ Fin (n+2*p) where
  toFun j := ⟨n+j.val, by have := j.isLt; omega⟩
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private def terminal (n p : ℕ) : Fin p ↪ Fin (n+2*p) where
  toFun j := ⟨n+p+j.val, by have := j.isLt; omega⟩
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem base_val {n p : ℕ} (j : Fin n) : (base n p j).val = j.val := rfl
private theorem middle_val {n p : ℕ} (j : Fin p) : (middle n p j).val = n+j.val := rfl
private theorem terminal_val {n p : ℕ} (j : Fin p) : (terminal n p j).val = n+p+j.val := rfl

private theorem base_middle {n p : ℕ} (i : Fin n) (j : Fin p) :
    base n p i ≠ middle n p j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [base_val, middle_val] at h'
  have := i.isLt
  omega

private theorem base_terminal {n p : ℕ} (i : Fin n) (j : Fin p) :
    base n p i ≠ terminal n p j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [base_val, terminal_val] at h'
  have := i.isLt
  omega

private theorem middle_terminal {n p : ℕ} (i j : Fin p) :
    middle n p i ≠ terminal n p j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [middle_val, terminal_val] at h'
  have := i.isLt
  omega

private theorem split_vertex {n p : ℕ} (v : Fin (n+2*p)) :
    (∃ x, v = base n p x) ∨ (∃ i, v = middle n p i) ∨ ∃ i, v = terminal n p i := by
  by_cases h : v.val < n
  · exact Or.inl ⟨⟨v.val,h⟩, Fin.ext rfl⟩
  · by_cases h' : v.val < n+p
    · right
      left
      refine ⟨⟨v.val-n, by omega⟩, Fin.ext ?_⟩
      simp only [middle_val]
      omega
    · right
      right
      have := v.isLt
      refine ⟨⟨v.val-(n+p), by omega⟩, Fin.ext ?_⟩
      simp only [terminal_val]
      omega

private def pull {α β : Type} [Fintype α] (f : α → β) (S : Finset β) : Finset α :=
  bag fun i => f i ∈ S

private theorem mem_pull {α β : Type} [Fintype α] (f : α → β) (S : Finset β) (i : α) :
      i ∈ pull f S ↔ f i ∈ S := mem_bag

  private def pack {n p : ℕ} (C : Cover n) (M T : Cover p) : Cover (n+2*p) :=
  C.map (base n p) ∪ M.map (middle n p) ∪ T.map (terminal n p)

private theorem mem_base_pack {n p : ℕ} {C : Cover n} {M T : Cover p} (x : Fin n) :
    base n p x ∈ pack C M T ↔ x ∈ C := by
  simp [pack, Finset.mem_map, base_middle, base_terminal, eq_comm]

private theorem mem_middle_pack {n p : ℕ} {C : Cover n} {M T : Cover p} (i : Fin p) :
    middle n p i ∈ pack C M T ↔ i ∈ M := by
  simp [pack, Finset.mem_map, base_middle, middle_terminal, eq_comm]

private theorem mem_terminal_pack {n p : ℕ} {C : Cover n} {M T : Cover p} (i : Fin p) :
    terminal n p i ∈ pack C M T ↔ i ∈ T := by
  simp [pack, Finset.mem_map, base_terminal, middle_terminal]

private theorem pull_base_pack {n p : ℕ} (C : Cover n) (M T : Cover p) :
    pull (base n p) (pack C M T) = C := by ext x; rw [mem_pull, mem_base_pack]

private theorem pull_middle_pack {n p : ℕ} (C : Cover n) (M T : Cover p) :
    pull (middle n p) (pack C M T) = M := by ext x; rw [mem_pull, mem_middle_pack]

private theorem pull_terminal_pack {n p : ℕ} (C : Cover n) (M T : Cover p) :
    pull (terminal n p) (pack C M T) = T := by ext x; rw [mem_pull, mem_terminal_pack]

private theorem pack_pull {n p : ℕ} (S : Cover (n+2*p)) :
    pack (pull (base n p) S) (pull (middle n p) S) (pull (terminal n p) S) = S := by
  ext v
  rcases split_vertex v with ⟨x,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [mem_base_pack, mem_pull]
  · rw [mem_middle_pack, mem_pull]
  · rw [mem_terminal_pack, mem_pull]

private def Graft {n p : ℕ} (G : Edges n) (s : Fin p → Fin n) : Edges (n+2*p) :=
  G.image (fun e => (base n p e.1, base n p e.2)) ∪
    univ.image (fun i => (base n p (s i), middle n p i)) ∪
    univ.image (fun i => (middle n p i, terminal n p i))

private theorem graft_simple {n p : ℕ} {G : Edges n} (h : Simple G) (s : Fin p → Fin n) :
    Simple (Graft G s) := by
  intro e he
  simp only [Graft, mem_union, mem_image, mem_univ, true_and] at he
  rcases he with (⟨z,hz,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · exact h z hz
  · change (s i).val < n+i.val
    have := (s i).isLt
    omega
  · change n+i.val < n+p+i.val
    have := i.isLt
    omega

private theorem hit_graft {n p : ℕ} {G : Edges n} {s : Fin p → Fin n} (D : Cover (n+2*p)) :
    Hit (Graft G s) D ↔
      Hit G (pull (base n p) D) ∧
      Mask s (pull (base n p) D) ⊆ pull (middle n p) D ∧
      ∀ i, i ∈ pull (middle n p) D ∨ i ∈ pull (terminal n p) D := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simpa only [mem_pull] using h _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ he)))
    · intro i hi
      have h' : base n p (s i) ∈ D ∨ middle n p i ∈ D :=
        h _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
      exact (mem_pull _ _ _).mpr <| h'.resolve_left (by simpa only [Mask, mem_bag, mem_pull] using hi)
    · intro i
      simpa only [mem_pull] using h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  · rintro ⟨hG,hM,hT⟩ e he
    simp only [Graft, mem_union, mem_image, mem_univ, true_and] at he
    rcases he with (⟨e,he,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
    · simpa only [mem_pull] using hG e he
    · by_cases h : base n p (s i) ∈ D
      · exact Or.inl h
      · exact Or.inr ((mem_pull (middle n p) D i).mp
          (hM (by simpa only [Mask, mem_bag, mem_pull] using h)))
    · simpa only [mem_pull] using hT i

private theorem budget_graft {n p : ℕ} (G : Edges n) (s : Fin p → Fin n) (d : ℕ) :
    Budget (Graft G s) d ↔ Budget G d := by
  constructor
  · rintro ⟨D,S,hD,hS⟩
    refine ⟨pull (base n p) D, pull (base n p) S, ?_, ?_⟩
    · have hsub : (pull (base n p) D).map (base n p) ⊆ D := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
        exact (mem_pull _ _ _).mp hy
      simpa only [card_map] using (card_le_card hsub).trans hD
    · intro e he h₁ h₂
      have hm : (base n p e.1, base n p e.2) ∈ Graft G s :=
        mem_union_left _ (mem_union_left _ (mem_image_of_mem _ he))
      simpa only [mem_pull] using hS _ hm (by simpa only [mem_pull] using h₁)
        (by simpa only [mem_pull] using h₂)
  · rintro ⟨D,S,hD,hS⟩
    let U := Mask s S
    refine ⟨D.map (base n p), pack S U (univ \ U), by simpa only [card_map], ?_⟩
    intro e he h₁ h₂
    simp only [Graft, mem_union, mem_image, mem_univ, true_and] at he
    rcases he with (⟨e,he,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩
    · simpa only [mem_base_pack] using hS e he (by simpa using h₁) (by simpa using h₂)
    · simp [mem_base_pack, mem_middle_pack, U, Mask, mem_bag]
    · simp [mem_middle_pack, mem_terminal_pack]

private def scale {p : ℕ} (a : Fin p → ℕ) := (∑ i, a i) + 1
private def fee {p : ℕ} (a : Fin p → ℕ) := ∑ i, (a i + 1)

private def weight {n p : ℕ} (a : Fin p → ℕ) (s : Fin p → Fin n) (w : Fin n → ℕ)
    (x : Fin (n+2*p)) : ℕ :=
  if h : x.val < n then scale a * w ⟨x.val,h⟩ + (bag fun i => s i = ⟨x.val,h⟩).card
  else if h' : x.val < n+p then a ⟨x.val-n, by omega⟩ + 1
  else a ⟨x.val-(n+p), by have := x.isLt; omega⟩

private theorem weight_base {n p : ℕ} (a : Fin p → ℕ) (s : Fin p → Fin n) (w : Fin n → ℕ)
    (x : Fin n) : weight a s w (base n p x) = scale a * w x + (bag fun i => s i = x).card := by
  rw [weight, dite_eq_left (show (base n p x).val < n from x.isLt)]
  rfl

private theorem weight_middle {n p : ℕ} (a : Fin p → ℕ) (s : Fin p → Fin n) (w : Fin n → ℕ)
    (i : Fin p) : weight a s w (middle n p i) = a i + 1 := by
  have hn : ¬ n+i.val < n := by omega
  have hp : n+i.val < n+p := by have := i.isLt; omega
  simp [weight, middle_val, hn, hp]

private theorem weight_terminal {n p : ℕ} (a : Fin p → ℕ) (s : Fin p → Fin n) (w : Fin n → ℕ)
    (i : Fin p) : weight a s w (terminal n p i) = a i := by
  have hn : ¬ n+p+i.val < n := by omega
  have hp : ¬ n+p+i.val < n+p := by omega
  simp [weight, terminal_val, hn, hp]

private def localCost {p : ℕ} (a : Fin p → ℕ) (U M T : Cover p) (i : Fin p) :=
  (if i ∈ U then 0 else 1) + (if i ∈ M then a i + 1 else 0) + (if i ∈ T then a i else 0)

private theorem sum_cond {p : ℕ} (S : Cover p) (a : Fin p → ℕ) :
    (∑ i : Fin p, if i ∈ S then a i else 0) = S.sum a := by
  rw [← sum_filter]
  simp

private theorem pack_price {n p : ℕ} (a : Fin p → ℕ) (s : Fin p → Fin n) (w : Fin n → ℕ)
    (C : Cover n) (M T : Cover p) :
    (pack C M T).sum (weight a s w) = scale a * C.sum w + ∑ i, localCost a (Mask s C) M T i := by
  have disjoint₁ : Disjoint (C.map (base n p)) (M.map (middle n p)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨c,_,rfl⟩ := mem_map.mp hx
    obtain ⟨i,_,hi⟩ := mem_map.mp hy
    exact base_middle c i hi.symm
  have disjoint₂ : Disjoint (C.map (base n p) ∪ M.map (middle n p)) (T.map (terminal n p)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨j,_,hj⟩ := mem_map.mp hx
      exact base_terminal j i hj
    · obtain ⟨j,_,hj⟩ := mem_map.mp hx
      exact middle_terminal j i hj
  have hfee : (∑ x ∈ C, (bag fun i => s i = x).card) =
      ∑ i, (if i ∈ Mask s C then 0 else 1) := by
    classical
    calc
      _ = ∑ x ∈ C, ∑ i : Fin p, if s i = x then 1 else 0 := by
        refine sum_congr rfl fun x _ => ?_
        -- The explicit filter decision procedures need not be definitionally equal.
        have h : (univ.filter fun i : Fin p => s i = x) = bag (fun i : Fin p => s i = x) := by
          ext i
          simp [mem_bag]
        rw [Finset.sum_boole, h]
        rfl
      _ = ∑ i : Fin p, ∑ x ∈ C, if s i = x then 1 else 0 := sum_comm
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_ite_eq]
        simp [Mask, mem_bag]
  rw [pack, sum_union disjoint₂, sum_union disjoint₁]
  simp only [sum_map, weight_base, weight_middle, weight_terminal, localCost]
  rw [sum_add_distrib, ← mul_sum, hfee]
  simp only [sum_add_distrib, sum_cond]
  ac_rfl

private def takePorts {p : ℕ} (U L : Cover p) : Cover p := (univ \ U) ∪ L

private theorem canonical_price {p : ℕ} (a : Fin p → ℕ) {U L : Cover p} (hL : L ⊆ U) :
    (∑ i, localCost a U U (takePorts U L) i) = fee a + L.sum a := by
  classical
  have heq (i : Fin p) :
      localCost a U U (takePorts U L) i = (a i + 1) + (if i ∈ L then a i else 0) := by
    by_cases hu : i ∈ U
    · simp [localCost, takePorts, hu]
    · have hl : i ∉ L := fun h => hu (hL h)
      simp [localCost, takePorts, hu, hl]
      omega
  simp_rw [heq]
  rw [sum_add_distrib, sum_cond]
  rfl

private theorem local_price {p : ℕ} (a : Fin p → ℕ) (U M T : Cover p)
    (hM : U ⊆ M) (hMT : ∀ i, i ∈ M ∨ i ∈ T) :
    (fee a + (T ∩ U).sum a ≤ ∑ i, localCost a U M T i) ∧
    ((fee a + (T ∩ U).sum a = ∑ i, localCost a U M T i) →
      M = U ∧ T = takePorts U (T ∩ U)) := by
  classical
  let L := T ∩ U
  have hL : L ⊆ U := inter_subset_right
  have hle (i : Fin p) : localCost a U U (takePorts U L) i ≤ localCost a U M T i := by
    by_cases hu : i ∈ U
    · have hm := hM hu
      simp [localCost, takePorts, L, hu, hm]
    · by_cases hm : i ∈ M
      · by_cases ht : i ∈ T <;> simp [localCost, takePorts, L, hu, hm, ht]
      · have ht := (hMT i).resolve_left hm
        simp [localCost, takePorts, L, hu, hm, ht]
  rw [← canonical_price a hL]
  refine ⟨sum_le_sum (fun i _ => hle i), ?_⟩
  intro heq
  have eqEach (i : Fin p) : localCost a U U (takePorts U L) i = localCost a U M T i := by
    by_contra! hh
    have hlt := lt_of_le_of_ne (hle i) hh
    exact (ne_of_lt (sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ _, hlt⟩)) heq
  have nh (i : Fin p) (hu : i ∉ U) : i ∉ M := by
    intro hm
    specialize eqEach i
    by_cases ht : i ∈ T <;> simp [localCost, takePorts, L, hu, hm, ht] at eqEach
  constructor
  · ext i
    exact ⟨fun hm => Classical.byContradiction (fun hu => nh i hu hm), fun hu => hM hu⟩
  · ext i
    by_cases hu : i ∈ U
    · simp [takePorts, hu]
    · simp [takePorts, hu, (hMT i).resolve_left (nh i hu)]

private def Build {n p : ℕ} (s : Fin p → Fin n) (C : Cover n) (L : Cover p) :
    Cover (n+2*p) :=
  pack C (Mask s C) (takePorts (Mask s C) L)

private def bought {n p : ℕ} (s : Fin p → Fin n) (D : Cover (n+2*p)) : Cover p :=
  pull (terminal n p) D ∩ Mask s (pull (base n p) D)

private theorem build_core {n p : ℕ} (s : Fin p → Fin n) (C : Cover n) (L : Cover p) :
    pull (base n p) (Build s C L) = C := pull_base_pack ..

private theorem build_bought {n p : ℕ} (s : Fin p → Fin n) (C : Cover n) {L : Cover p}
    (hL : L ⊆ Mask s C) : bought s (Build s C L) = L := by
  unfold bought Build
  rw [pull_base_pack, pull_terminal_pack]
  ext i
  simp only [mem_inter, takePorts, mem_union, mem_sdiff, mem_univ, true_and]
  exact ⟨fun ⟨hn, hu⟩ => hn.resolve_left (fun aa => aa hu), fun h => ⟨Or.inr h, hL h⟩⟩

private theorem build_hit {n p : ℕ} {G : Edges n} (s : Fin p → Fin n)
    {C : Cover n} (hC : Hit G C) (L : Cover p) : Hit (Graft G s) (Build s C L) := by
  rw [hit_graft]
  simp only [Build, pull_base_pack, pull_middle_pack, pull_terminal_pack, subset_refl, true_and]
  exact ⟨hC, fun i => by by_cases h : i ∈ Mask s C <;> simp [takePorts,h]⟩

private theorem build_price {n p : ℕ} (a : Fin p → ℕ) (s : Fin p → Fin n)
    (w : Fin n → ℕ) (C : Cover n) {L : Cover p} (hL : L ⊆ Mask s C) :
    (Build s C L).sum (weight a s w) = scale a * C.sum w + fee a + L.sum a := by
  rw [Build, pack_price, canonical_price a hL]
  ac_rfl

private theorem bound_price {n p : ℕ} (a : Fin p → ℕ) {G : Edges n} (s : Fin p → Fin n)
    (w : Fin n → ℕ) {D : Cover (n+2*p)} (hD : Hit (Graft G s) D) :
    let C := pull (base n p) D
    let L := bought s D
    scale a * C.sum w + fee a + L.sum a ≤ D.sum (weight a s w) ∧
    (scale a * C.sum w + fee a + L.sum a = D.sum (weight a s w) → D = Build s C L) := by
  dsimp only
  let C := pull (base n p) D
  let M := pull (middle n p) D
  let T := pull (terminal n p) D
  have hd := hit_graft D |>.mp hD
  have hc := local_price a (Mask s C) M T hd.2.1 hd.2.2
  have hp : D.sum (weight a s w) = scale a * C.sum w + ∑ i, localCost a (Mask s C) M T i := by
    simpa only [C, M, T, pack_pull] using pack_price a s w C M T
  change scale a * C.sum w + fee a + (T ∩ Mask s C).sum a ≤ D.sum (weight a s w) ∧
    (scale a * C.sum w + fee a + (T ∩ Mask s C).sum a = D.sum (weight a s w) → _)
  constructor
  · omega
  · intro he
    obtain ⟨hm, ht⟩ := hc.2 (by omega)
    calc
      D = pack C M T := (pack_pull D).symm
      _ = Build s C (bought s D) := by
        change pack C M T = pack C (Mask s C) (takePorts (Mask s C) (T ∩ Mask s C))
        exact congrArg₂ (pack C) hm ht

private theorem extract_res {n p t : ℕ} {G : Edges n} (s : Fin p → Fin n)
    {A : Finset (Fin p × Fin t)} {F : Edges t} {D : Cover (n+2*p)} {I : Cover t}
    (h : Join (Graft G s) (terminal n p) A F (D,I)) :
    Res A F (Mask s (pull (base n p) D)) (bought s D, I) := by
  refine ⟨inter_subset_right, h.2.1, ?_⟩
  intro e he hu
  rcases h.2.2 e he with hp | hI
  · exact Or.inl (mem_inter.mpr ⟨(mem_pull (terminal n p) D _).mpr hp,hu⟩)
  · exact Or.inr hI

private theorem build_join {n p t : ℕ} {G : Edges n} (s : Fin p → Fin n)
    {A : Finset (Fin p × Fin t)} {F : Edges t} {C : Cover n} {L : Cover p} {I : Cover t}
    (hC : Hit G C) (h : Res A F (Mask s C) (L,I)) :
    Join (Graft G s) (terminal n p) A F (Build s C L,I) := by
  refine ⟨build_hit s hC L, h.2.1, ?_⟩
  intro e he
  rw [Build, mem_terminal_pack]
  by_cases hu : e.1 ∈ Mask s C
  · exact (h.2.2 e he hu).imp (fun hL => mem_union_right _ hL) id
  · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hu⟩))

private def At {n p : ℕ} (G : Edges n) (s : Fin p → Fin n) (w : Fin n → ℕ)
    (k : ℕ) (U : Cover p) : Finset (Cover n) :=
  bag (fun C => Hit G C ∧ C.sum w = k ∧ Mask s C = U)

private theorem at_ground {n p : ℕ} {G : Edges n} (s : Fin p → Fin n) (w : Fin n → ℕ)
    {k : ℕ} (hk : ∀ C, Hit G C → k ≤ C.sum w) (hex : ∃ C, Hit G C ∧ C.sum w = k)
    (U : Cover p) : At G s w k U = bag (fun C => Hit G C ∧ Mask s C = U ∧
      ∀ T, Hit G T → C.sum w ≤ T.sum w) := by
  obtain ⟨C₀,hC₀,h₀⟩ := hex
  ext C
  simp only [At, mem_bag]
  constructor
  · exact fun ⟨hc, hw, hm⟩ => ⟨hc, hm, fun T ht => hw.le.trans (hk T ht)⟩
  · exact fun ⟨hc, hm, ho⟩ => ⟨hc, le_antisymm ((ho C₀ hC₀).trans h₀.le) (hk C hc), hm⟩

private theorem pool_graft {n p : ℕ} (a : Fin p → ℕ) (copies : Cover p → ℕ)
    (hmasks : (bag fun U => 0 < copies U).Nonempty)
    (G : Edges n) (s : Fin p → Fin n) (w : Fin n → ℕ) (hg : Ground G s w copies) :
    Pool a copies (Graft G s) (terminal n p) (weight a s w) := by
  classical
  obtain ⟨k, hk, hex⟩ := min_price (Hit G) (fun C => C.sum w) ⟨univ, fun _ _ => Or.inl (mem_univ _)⟩
  have hcnt (U : Cover p) : (At G s w k U).card = copies U := by
    rw [at_ground s w hk hex]
    exact hg U
  let masks := bag fun U => 0 < copies U
  have mem_masks (U : Cover p) : U ∈ masks ↔ ∃ C, Hit G C ∧ C.sum w = k ∧ Mask s C = U := by
    change (_ ∈ bag _) ↔ _
    rw [mem_bag, ← hcnt, card_pos]
    simp [Finset.Nonempty, At, mem_bag]
  let K := scale a * k + fee a
  have hKlb (D : Cover (n+2*p)) (h : Hit (Graft G s) D) : K ≤ D.sum (weight a s w) := by
    have h₁ := (bound_price a s w h).1
    have h₂ := Nat.mul_le_mul_left (scale a) (hk _ ((hit_graft D).mp h).1)
    dsimp [K]
    omega
  have hKex : ∃ D, Hit (Graft G s) D ∧ D.sum (weight a s w) = K := by
    obtain ⟨C, hC, hw⟩ := hex
    refine ⟨Build s C ∅, build_hit s hC _, ?_⟩
    rw [build_price a s w C (empty_subset _), hw, sum_empty, add_zero]
  refine ⟨weight_terminal a s w, K, ?_, ?_⟩
  · intro l
    constructor
    · rintro ⟨D,hD,hle⟩
      exact (hKlb D hD).trans hle
    · intro hl
      obtain ⟨D,hD,hw⟩ := hKex
      exact ⟨D,hD,hw.le.trans hl⟩
  · intro t A F _
    let rprice (T : Cover p × Cover t) := T.1.sum a + T.2.card
    obtain ⟨U₀, hU₀⟩ := hmasks
    have hfeas : ∃ T : Cover p × Cover t, Res A F U₀ T :=
      ⟨(U₀,univ), subset_rfl, (fun _ _ => Or.inl (mem_univ _)), fun _ _ hu => Or.inl hu⟩
    obtain ⟨T₀,hT₀⟩ := hfeas
    obtain ⟨b, hb, hbx⟩ := min_price
      (fun q : Cover p × (Cover p × Cover t) => q.1 ∈ masks ∧ Res A F q.1 q.2)
      (fun q => rprice q.2) ⟨(U₀,T₀),hU₀,hT₀⟩
    have rmin {U : Cover p} {T : Cover p × Cover t} (hu : U ∈ masks) (ht : Res A F U T) :
        b ≤ rprice T := hb (U,T) ⟨hu,ht⟩
    have rcap (I : Cover t) (hI : Hit F I) : b ≤ (∑ i, a i) + I.card := by
      have h := rmin (T := (U₀,I)) hU₀
        ⟨subset_rfl, hI, fun _ _ hu => Or.inl hu⟩
      have hh : U₀.sum a ≤ ∑ i, a i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      exact h.trans (Nat.add_le_add_right hh _)
    let jp (T : Cover (n+2*p) × Cover t) := T.1.sum (weight a s w) + T.2.card
    let J := Join (Graft G s) (terminal n p) A F
    let old (D : Cover (n+2*p)) := pull (base n p) D
    have strict (D : Cover (n+2*p)) (I : Cover t) (h : J (D,I))
        (hn : (old D).sum w ≠ k) : K+b < jp (D,I) := by
      have hh : k ≤ (old D).sum w := hk _ ((hit_graft D).mp h.1).1
      have hm := Nat.mul_le_mul_left (scale a) (show k+1 ≤ (old D).sum w by omega)
      have hcost : scale a * (old D).sum w + fee a + (bought s D).sum a ≤ D.sum (weight a s w) :=
        (bound_price a s w h.1).1
      have hbnd : b ≤ (∑ i, a i) + I.card := rcap I h.2.1
      rw [Nat.mul_add, Nat.mul_one] at hm
      have hs : scale a = (∑ i, a i) + 1 := rfl
      change scale a*k+fee a+b < D.sum (weight a s w)+I.card
      omega
    have extract (D : Cover (n+2*p)) (I : Cover t) (h : J (D,I))
        (he : (old D).sum w = k) :
        Res A F (Mask s (old D)) (bought s D,I) ∧
          b ≤ rprice (bought s D,I) ∧ K + rprice (bought s D,I) ≤ jp (D,I) := by
      have hG := ((hit_graft D).mp h.1).1
      have hM := (mem_masks _).mpr ⟨old D,hG,he,rfl⟩
      have hr := extract_res s h
      have hprice : scale a * (old D).sum w + fee a + (bought s D).sum a ≤ D.sum (weight a s w) :=
        (bound_price a s w h.1).1
      rw [he] at hprice
      refine ⟨hr,rmin hM hr,?_⟩
      change scale a*k+fee a+((bought s D).sum a+I.card) ≤ D.sum (weight a s w)+I.card
      omega
    have jmin (D : Cover (n+2*p)) (I : Cover t) (h : J (D,I)) : K+b ≤ jp (D,I) := by
      by_cases he : (old D).sum w = k
      · obtain ⟨_, hr, hle⟩ := extract D I h he
        exact (Nat.add_le_add_left hr K).trans hle
      · exact (strict D I h he).le
    obtain ⟨⟨U, L, I⟩, ⟨hU,hR⟩, hwR⟩ := hbx
    obtain ⟨C,hC,hCW,hCU⟩ := (mem_masks _).mp hU
    have hR' : Res A F (Mask s C) (L,I) := hCU ▸ hR
    have jb : J (Build s C L, I) := build_join s hC hR'
    have jbe : jp (Build s C L,I) = K+b := by
      change (Build s C L).sum (weight a s w) + I.card = _
      rw [build_price a s w C hR'.1, hCW]
      exact (Nat.add_assoc _ _ _).trans (congrArg (fun x => K+x) hwR)
    refine ⟨b, ?_, ?_, ?_⟩
    · intro l
      constructor
      · rintro ⟨u,hu,T,ht,hl⟩
        exact (rmin hu ht).trans hl
      · intro hl
        exact ⟨U,hU,(L,I),hR,hwR.le.trans hl⟩
    · intro l
      constructor
      · rintro ⟨⟨D,I'⟩,h,hl⟩
        exact Nat.le_of_add_le_add_left ((jmin D I' h).trans hl)
      · intro hl
        exact ⟨(Build s C L,I),jb,jbe.le.trans (Nat.add_le_add_left hl K)⟩
    · let source := bag fun T => J T ∧ jp T = K+b
      let target := bag fun Q : Cover n × (Cover p × Cover t) =>
        (Hit G Q.1 ∧ Q.1.sum w = k) ∧ Res A F (Mask s Q.1) Q.2 ∧ rprice Q.2 = b
      let decode : Cover (n+2*p) × Cover t → Cover n × (Cover p × Cover t) :=
        fun T => (old T.1,bought s T.1,T.2)
      let encode : Cover n × (Cover p × Cover t) → Cover (n+2*p) × Cover t :=
        fun Q => (Build s Q.1 Q.2.1,Q.2.2)
      have s_to_t (D : Cover (n+2*p)) (I' : Cover t) (h : J (D,I')) (hp : jp (D,I') = K+b) :
          decode (D,I') ∈ target ∧ encode (decode (D,I')) = (D,I') := by
        have hEq : (old D).sum w = k := Classical.byContradiction fun hne =>
          (ne_of_gt (strict D I' h hne)) hp
        have hG := ((hit_graft D).mp h.1).1
        obtain ⟨hr,hle,hj⟩ := extract D I' h hEq
        have heq : rprice (bought s D,I') = b := by omega
        refine ⟨mem_bag.mpr ⟨⟨hG,hEq⟩,hr,heq⟩, ?_⟩
        have hEqD := (bound_price a s w h.1).2
        have hD := hEqD (by
          change scale a*(old D).sum w+fee a+(bought s D).sum a = D.sum (weight a s w)
          rw [hEq]
          change D.sum (weight a s w)+I'.card = scale a*k+fee a+b at hp
          change (bought s D).sum a+I'.card = b at heq
          omega)
        exact Prod.ext hD.symm rfl
      have t_to_s (Q : Cover n × (Cover p × Cover t)) (hQ : Q ∈ target) :
          encode Q ∈ source ∧ decode (encode Q) = Q := by
        rcases Q with ⟨C', L', I'⟩
        obtain ⟨⟨hG,hW⟩,hr,hp⟩ := mem_bag.mp hQ
        refine ⟨mem_bag.mpr ⟨build_join s hG hr, ?_⟩, ?_⟩
        · change (Build s C' L').sum (weight a s w) + I'.card = K+b
          rw [build_price a s w C' hr.1, hW]
          exact (Nat.add_assoc _ _ _).trans (congrArg (fun x => K+x) hp)
        · change (pull (base n p) (Build s C' L'), bought s (Build s C' L'), I') = (C', L', I')
          rw [build_core, build_bought s C' hr.1]
      have bij : source.card = target.card := by
        refine card_bij' (fun q _ => decode q) (fun q _ => encode q) ?_ ?_ ?_ ?_
        · rintro ⟨D,I'⟩ h
          obtain ⟨hj,hp⟩ := mem_bag.mp h
          exact (s_to_t D I' hj hp).1
        · exact fun Q hQ => (t_to_s Q hQ).1
        · rintro ⟨D,I'⟩ h
          obtain ⟨hj,hp⟩ := mem_bag.mp h
          exact (s_to_t D I' hj hp).2
        · exact fun Q hQ => (t_to_s Q hQ).2
      have hfib (Q : Cover n × (Cover p × Cover t)) (hq : Q ∈ target) : Mask s Q.1 ∈ masks :=
        (mem_masks _).mpr ⟨Q.1,(mem_bag.mp hq).1.1,(mem_bag.mp hq).1.2,rfl⟩
      change source.card = masks.sum (fun U => copies U * (bag fun T => Res A F U T ∧ rprice T = b).card)
      rw [bij, card_eq_sum_card_fiberwise hfib]
      refine sum_congr rfl fun u _ => ?_
      have heq : (target.filter (fun Q => Mask s Q.1 = u)) =
          (At G s w k u) ×ˢ (bag fun T => Res A F u T ∧ rprice T = b) := by
        ext Q
        simp only [mem_filter, mem_product, target, At, mem_bag]
        constructor
        · rintro ⟨⟨⟨hG,hW⟩,hr,hp⟩,hm⟩
          exact ⟨⟨hG,hW,hm⟩,hm ▸ hr,hp⟩
        · rintro ⟨⟨hG,hW,hm⟩,hr,hp⟩
          exact ⟨⟨⟨hG,hW⟩,hm.symm ▸ hr,hp⟩,hm⟩
      rw [heq, card_product, hcnt]

private theorem pool_ground {n p : ℕ} (a : Fin p → ℕ) (copies : Cover p → ℕ)
    (ha : ∀ i, 0 < a i) {G : Edges n} {s : Fin p → Fin n} {w : Fin n → ℕ}
    (hp : Pool a copies G s w) : Ground G s w copies := by
  classical
  obtain ⟨_,K,hK,hprobe⟩ := hp
  have hmin (C : Cover n) (hC : Hit G C) : K ≤ C.sum w := (hK _).mp ⟨C,hC,le_rfl⟩
  have hminex : ∃ C, Hit G C ∧ C.sum w = K := by
    obtain ⟨C,hC,hc⟩ := (hK K).mpr le_rfl
    exact ⟨C,hC,le_antisymm hc (hmin C hC)⟩
  let masks := bag (fun U => 0 < copies U)
  let under (X : Cover p) := bag (fun C : Cover n => Hit G C ∧ C.sum w = K ∧ Mask s C ⊆ X)
  have cum (X : Cover p) : (under X).card = X.powerset.sum copies := by
    let A : Finset (Fin p × Fin 1) := bag (fun e => e.1 ∉ X)
    let F : Edges 1 := ∅
    let rprice (T : Cover p × Cover 1) := T.1.sum a + T.2.card
    have rzero (U : Cover p) (T : Cover p × Cover 1) :
        Res A F U T ∧ rprice T = 0 ↔ U ⊆ X ∧ T = (∅,∅) := by
      constructor
      · rintro ⟨h,hz⟩
        have hz' : T.1.sum a + T.2.card = 0 := hz
        have h₁ : T.1 = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr ?_
          intro i hi
          have hb : a i ≤ T.1.sum a := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi
          have hh := ha i
          omega
        have h₂ : T.2 = ∅ := card_eq_zero.mp (by omega)
        refine ⟨?_, Prod.ext h₁ h₂⟩
        intro i hi
        by_contra hn
        have he : (i, (0 : Fin 1)) ∈ A := mem_bag.mpr hn
        have hh : i ∈ T.1 ∨ (0 : Fin 1) ∈ T.2 := h.2.2 _ he hi
        simp [h₁,h₂] at hh
      · rintro ⟨h,rfl⟩
        refine ⟨⟨empty_subset _, by simp [Hit,F], ?_⟩, by simp [rprice]⟩
        intro e he hu
        exact ((mem_bag.mp he) (h hu)).elim
    have jzero (T : Cover n × Cover 1) :
        Join G s A F T ∧ T.1.sum w+T.2.card = K ↔
          T.1 ∈ under X ∧ T.2 = ∅ := by
      constructor
      · rintro ⟨h,hz⟩
        have hh := hmin _ h.1
        have h₁ : T.1.sum w = K := by omega
        have h₂ : T.2 = ∅ := card_eq_zero.mp (by omega)
        refine ⟨mem_bag.mpr ⟨h.1,h₁,?_⟩,h₂⟩
        intro i hi
        by_contra hn
        have he : (i, (0 : Fin 1)) ∈ A := mem_bag.mpr hn
        have hh : s i ∈ T.1 ∨ (0 : Fin 1) ∈ T.2 := h.2.2 _ he
        exact (mem_bag.mp hi) (hh.resolve_right (by simp [h₂]))
      · rintro ⟨h,h₂⟩
        obtain ⟨hC,h₁,hU⟩ := mem_bag.mp h
        refine ⟨⟨hC, by simp [Hit,F], ?_⟩, by simp [h₁,h₂]⟩
        intro e he
        left
        by_contra hn
        exact (mem_bag.mp he) (hU (mem_bag.mpr hn))
    obtain ⟨b,hb,hj,hcnt⟩ := hprobe 1 A F (by simp [Simple,F])
    by_cases hb₀ : b = 0
    · have heq : (bag (fun T => Join G s A F T ∧ T.1.sum w+T.2.card = K)).card =
          (under X).card := by
        refine card_bij' (fun T _ => T.1) (fun C _ => (C,∅)) ?_ ?_ ?_ ?_
        · intro T hT
          have hh := (mem_bag (x := T)).mp hT
          exact ((jzero T).mp hh).1
        · exact fun C hC => mem_bag.mpr ((jzero (C,∅)).mpr ⟨hC,rfl⟩)
        · intro T hT
          have hh := (mem_bag (x := T)).mp hT
          exact Prod.ext rfl ((jzero T).mp hh).2.symm
        · intro C _
          rfl
      have rcard (U : Cover p) :
          (bag fun T => Res A F U T ∧ rprice T = 0).card = if U ⊆ X then 1 else 0 := by
        by_cases hu : U ⊆ X
        · have hS : (bag fun T => Res A F U T ∧ rprice T = 0) = {(∅, ∅)} := by
            ext T
            simp only [mem_bag, rzero, hu, true_and, mem_singleton]
          simp [hS,hu]
        · have hS : (bag fun T => Res A F U T ∧ rprice T = 0) = ∅ := by
            ext T
            simp only [mem_bag, rzero, hu, false_and, notMem_empty]
          simp [hS,hu]
      rw [hb₀,add_zero,heq] at hcnt
      change _ = masks.sum (fun U => copies U * (bag fun T => Res A F U T ∧ rprice T = 0).card) at hcnt
      simp_rw [rcard] at hcnt
      rw [hcnt]
      have hid (U : Cover p) : copies U * (if U ⊆ X then 1 else 0) =
          if U ⊆ X then copies U else 0 := by split <;> simp
      simp_rw [hid]
      rw [← sum_filter]
      refine sum_subset ?_ ?_
      · intro U hu
        exact mem_powerset.mpr (mem_filter.mp hu).2
      · intro U hu hno
        by_contra hn
        exact hno (mem_filter.mpr ⟨mem_bag.mpr (Nat.pos_of_ne_zero hn),mem_powerset.mp hu⟩)
    · have hunder : under X = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro C hC
        have hz := (jzero (C,∅)).mpr ⟨hC,rfl⟩
        have hb' := (hj 0).mp ⟨(C,∅),hz.1,by simpa only [add_zero] using hz.2.le⟩
        omega
      rw [hunder,card_empty]
      symm
      apply sum_eq_zero
      intro U hu
      by_contra hn
      have hU : U ∈ masks := mem_bag.mpr (Nat.pos_of_ne_zero hn)
      have hC := (rzero U (∅,∅)).mpr ⟨mem_powerset.mp hu,rfl⟩
      have hb' := (hb 0).mp ⟨U,hU,(∅,∅),hC.1,hC.2.le⟩
      omega
  have sum_counts (X : Cover p) :
      X.powerset.sum (fun U => (At G s w K U).card) = X.powerset.sum copies := by
    rw [← cum]
    let opt := bag (fun C : Cover n => Hit G C ∧ C.sum w = K)
    have hleft (U : Cover p) : At G s w K U = opt.filter (fun C => Mask s C = U) := by
      ext C
      simp only [At, opt, mem_filter, mem_bag, and_assoc]
    have hright : (opt.filter (fun C => Mask s C ∈ X.powerset)) = under X := by
      ext C
      simp only [opt, under, mem_filter, mem_bag, mem_powerset, and_assoc]
    simp_rw [hleft]
    rw [sum_card_fiberwise_eq_card_filter opt X.powerset (Mask s), hright]
  have point (X : Cover p) : (At G s w K X).card = copies X := by
    induction X using Finset.strongInductionOn with
    | _ X ih =>
      have he : ((X.powerset).erase X).sum (fun U => (At G s w K U).card) =
          ((X.powerset).erase X).sum copies := by
        refine sum_congr rfl fun U hu => ih U ?_
        obtain ⟨hn,hU⟩ := mem_erase.mp hu
        exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hU,hn⟩
      have hx : X ∈ X.powerset := mem_powerset.mpr subset_rfl
      have h₁ := sum_erase_add X.powerset (fun U => (At G s w K U).card) hx
      have h₂ := sum_erase_add X.powerset copies hx
      rw [he] at h₁
      exact Nat.add_left_cancel (h₁.trans ((sum_counts X).trans h₂.symm))
  intro U
  rw [← at_ground s w hmin hminex]
  exact point U

end

end PEqualNP.Outside.L_lib_1712_aux

theorem PEqualNP.Outside.L_lib_1712 :
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
    ∀ edge ∈ G, edge.1 ∈ C ∨ edge.2 ∈ C
  let simple := fun {n : Nat} (G : Finset (Fin n × Fin n)) => ∀ edge ∈ G, edge.1 < edge.2
  let budget := fun {n : Nat} (G : Finset (Fin n × Fin n)) (d : Nat) =>
    ∃ D S : Finset (Fin n), D.card ≤ d ∧ ∀ edge ∈ G,
      edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)
  ∀ (p : Nat) (a : Fin p → Nat) (copies : Finset (Fin p) → Nat), (∀ i, 0 < a i) →
  let masks := (Finset.univ : Finset (Finset (Fin p))).filter (fun U => 0 < copies U)
  masks.Nonempty →
  let ground := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
      (w : Fin n → Nat) =>
    ∀ X : Finset (Fin p), (Finset.univ.filter (fun C : Finset (Fin n) =>
      hit G C ∧ (Finset.univ.filter (fun i => s i ∉ C)) = X ∧
      ∀ T, hit G T → C.sum w ≤ T.sum w)).card = copies X
  let pooled := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
      (w : Fin n → Nat) =>
    (∀ i, w (s i) = a i) ∧ ∃ K : Nat,
    (∀ l, (∃ C, hit G C ∧ C.sum w ≤ l) ↔ K ≤ l) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)), simple F →
      let residual := fun (U : Finset (Fin p)) (T : Finset (Fin p) × Finset (Fin t)) =>
        T.1 ⊆ U ∧ hit F T.2 ∧ ∀ edge ∈ A, edge.1 ∈ U → edge.1 ∈ T.1 ∨ edge.2 ∈ T.2
      let joined := fun (T : Finset (Fin n) × Finset (Fin t)) =>
        hit G T.1 ∧ hit F T.2 ∧ ∀ edge ∈ A, s edge.1 ∈ T.1 ∨ edge.2 ∈ T.2
      ∃ b : Nat,
        (∀ l, (∃ U ∈ masks, ∃ T, residual U T ∧ T.1.sum a+T.2.card ≤ l) ↔ b ≤ l) ∧
        (∀ l, (∃ T, joined T ∧ T.1.sum w+T.2.card ≤ K+l) ↔ b ≤ l) ∧
        (Finset.univ.filter (fun T => joined T ∧ T.1.sum w+T.2.card = K+b)).card =
          masks.sum (fun U => copies U *
            (Finset.univ.filter (fun T => residual U T ∧ T.1.sum a+T.2.card = b)).card)
  ∀ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
  simple G → Function.Injective s →
  (ground G s w → ∃ (H : Finset (Fin (n+2*p) × Fin (n+2*p)))
    (z : Fin p → Fin (n+2*p)) (v : Fin (n+2*p) → Nat),
    simple H ∧ Function.Injective z ∧ pooled H z v ∧ ∀ d, budget H d ↔ budget G d) ∧
  (pooled G s w → ground G s w) := by
  intro hit simple budget p a copies ha masks hm ground pooled n G s w hs _
  constructor
  · intro hg
    exact ⟨L_lib_1712_aux.Graft G s, L_lib_1712_aux.terminal n p, L_lib_1712_aux.weight a s w,
      L_lib_1712_aux.graft_simple hs s, (L_lib_1712_aux.terminal n p).injective,
      L_lib_1712_aux.pool_graft a copies hm G s w hg, L_lib_1712_aux.budget_graft G s⟩
  · exact L_lib_1712_aux.pool_ground a copies ha
