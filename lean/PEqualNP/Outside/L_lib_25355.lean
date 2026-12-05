import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25355

def net (E : List (ℕ × ℕ)) (x : ℕ → ZMod 3) (v : ℕ) : ZMod 3 :=
  (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).2 = v then x j else 0) -
    (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).1 = v then x j else 0)

def Ach (nb : ℕ) (E : List (ℕ × ℕ)) (f : ℕ → ZMod 3) : Prop :=
  ∃ x : ℕ → ZMod 3, ∀ v, v < nb → net E x v = f v

theorem net_add (E : List (ℕ × ℕ)) (x y : ℕ → ZMod 3) (v : ℕ) :
    net E (fun j => x j + y j) v = net E x v + net E y v := by
  unfold net
  have h1 : (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).2 = v then x j + y j else 0) =
      (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).2 = v then x j else 0) +
      (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).2 = v then y j else 0) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  have h2 : (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).1 = v then x j + y j else 0) =
      (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).1 = v then x j else 0) +
      (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).1 = v then y j else 0) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [h1, h2]; ring

theorem net_smul (E : List (ℕ × ℕ)) (a : ZMod 3) (x : ℕ → ZMod 3) (v : ℕ) :
    net E (fun j => a * x j) v = a * net E x v := by
  unfold net
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> split_ifs <;> simp

theorem ach_zero (nb : ℕ) (E : List (ℕ × ℕ)) : Ach nb E (fun _ => 0) :=
  ⟨fun _ => 0, fun v _ => by simp [net]⟩

theorem ach_add {nb : ℕ} {E : List (ℕ × ℕ)} {f g : ℕ → ZMod 3} (hf : Ach nb E f) (hg : Ach nb E g) :
    Ach nb E (fun v => f v + g v) := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  exact ⟨fun j => x j + y j, fun v hv => by rw [net_add, hx v hv, hy v hv]⟩

theorem ach_smul {nb : ℕ} {E : List (ℕ × ℕ)} (a : ZMod 3) {f : ℕ → ZMod 3} (hf : Ach nb E f) :
    Ach nb E (fun v => a * f v) := by
  obtain ⟨x, hx⟩ := hf
  exact ⟨fun j => a * x j, fun v hv => by rw [net_smul, hx v hv]⟩

def dl (a : ℕ) (v : ℕ) : ZMod 3 := if v = a then 1 else 0

theorem ach_edge (nb : ℕ) (E : List (ℕ × ℕ)) (j : ℕ) (hj : j < E.length) :
    Ach nb E (fun v => dl (E.getD j (0, 0)).2 v - dl (E.getD j (0, 0)).1 v) := by
  refine ⟨fun i => if i = j then 1 else 0, fun v _ => ?_⟩
  unfold net dl
  have hs : ∀ (p : ℕ → ℕ), (∑ i ∈ Finset.range E.length,
      if p i = v then (if i = j then (1 : ZMod 3) else 0) else 0) = if p j = v then 1 else 0 := by
    intro p
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hjn; exact absurd (Finset.mem_range.mpr hj) hjn
  rw [hs (fun i => (E.getD i (0, 0)).2), hs (fun i => (E.getD i (0, 0)).1)]
  simp only [eq_comm]

theorem ach_path (nb : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ)
    (h : Relation.ReflTransGen (fun a b : ℕ => ∃ j : ℕ, j < E.length ∧
      (((E.getD j (0, 0)).1 = a ∧ (E.getD j (0, 0)).2 = b) ∨
       ((E.getD j (0, 0)).1 = b ∧ (E.getD j (0, 0)).2 = a))) u v) :
    Ach nb E (fun w => dl v w - dl u w) := by
  induction h with
  | refl => exact ⟨fun _ => 0, fun w _ => by simp [net]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨j, hj, hjb⟩ := hbc
    have he := ach_edge nb E j hj
    have step : Ach nb E (fun w => dl c w - dl b w) := by
      rcases hjb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at he; exact he
      · rw [h1, h2] at he
        have := ach_smul (-1) he
        refine (show (fun w => (-1 : ZMod 3) * (dl b w - dl c w)) = (fun w => dl c w - dl b w) from ?_) ▸ this
        funext w; ring
    have := ach_add ih step
    refine (show (fun w => (dl b w - dl u w) + (dl c w - dl b w)) = (fun w => dl c w - dl u w) from ?_) ▸ this
    funext w; ring

theorem ach_sum (nb : ℕ) (E : List (ℕ × ℕ)) (g : ℕ → ℕ → ZMod 3) (hg : ∀ w ∈ Finset.range nb, Ach nb E (g w)) :
    ∀ s : Finset ℕ, s ⊆ Finset.range nb → Ach nb E (fun v => ∑ w ∈ s, g w v) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using ach_zero nb E
  | insert a s ha ih =>
    intro hs
    have h1 := hg a (hs (Finset.mem_insert_self a s))
    have h2 := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
    have := ach_add h1 h2
    refine (show (fun v => g a v + ∑ w ∈ s, g w v) = (fun v => ∑ w ∈ insert a s, g w v) from ?_) ▸ this
    funext v; rw [Finset.sum_insert ha]

end PEqualNP.Outside.L_lib_25355

theorem PEqualNP.Outside.L_lib_25355 : (
  ∀ (nb : ℕ) (E : List (ℕ × ℕ)) (c : ℕ → ZMod 3),
    (∀ j : ℕ, j < E.length → (E.getD j (0, 0)).1 < nb ∧ (E.getD j (0, 0)).2 < nb) →
    (∀ u v : ℕ, u < nb → v < nb → Relation.ReflTransGen (fun a b : ℕ => ∃ j : ℕ, j < E.length ∧ (((E.getD j (0, 0)).1 = a ∧ (E.getD j (0, 0)).2 = b) ∨ ((E.getD j (0, 0)).1 = b ∧ (E.getD j (0, 0)).2 = a))) u v) →
    ∑ v ∈ Finset.range nb, c v = 0 →
    ∃ x : ℕ → ZMod 3, ∀ v : ℕ, v < nb → (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).2 = v then x j else 0) - (∑ j ∈ Finset.range E.length, if (E.getD j (0, 0)).1 = v then x j else 0) = c v
  ) := by
  intro nb E c hE hconn hsum
  rcases Nat.eq_zero_or_pos nb with h0 | hpos
  · exact ⟨fun _ => 0, fun v hv => absurd hv (by omega)⟩
  have hAch := PEqualNP.Outside.L_lib_25355.ach_sum nb E
    (fun w v => c w * (PEqualNP.Outside.L_lib_25355.dl w v - PEqualNP.Outside.L_lib_25355.dl 0 v))
    (fun w hw => PEqualNP.Outside.L_lib_25355.ach_smul (c w)
      (PEqualNP.Outside.L_lib_25355.ach_path nb E 0 w (hconn 0 w hpos (Finset.mem_range.mp hw))))
    (Finset.range nb) (Finset.Subset.refl _)
  obtain ⟨x, hx⟩ := hAch
  refine ⟨x, fun v hv => ?_⟩
  have := hx v hv
  unfold PEqualNP.Outside.L_lib_25355.net at this
  rw [this]
  simp only [mul_sub, Finset.sum_sub_distrib, PEqualNP.Outside.L_lib_25355.dl]
  rw [← Finset.sum_mul] at *
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hv)]
  rw [hsum]; simp
