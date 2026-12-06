import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28372_aux

inductive In (N : List (List ℕ)) (p q : ℕ → ℕ) : ℕ → Prop
  | base (i : ℕ) : In N p q (p i)
  | step (w y : ℕ) : (∀ j, q j ≠ w) → y ∈ N.getD w [] → In N p q y → In N p q w

theorem In_off {N : List (List ℕ)} {p q : ℕ → ℕ} (hd : ∀ i j, p i ≠ q j) :
    ∀ w, In N p q w → ∀ j, q j ≠ w := by
  intro w h
  induction h with
  | base i => intro j hj; exact hd i j hj.symm
  | step w y hoff _ _ _ => exact hoff

theorem main : ∀ (N : List (List ℕ)) (s t : ℕ),
    (∀ w : ℕ, w < N.length → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length)) →
    s < N.length → t < N.length →
    ((∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
       (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
       (∀ i j : ℕ, p i ≠ q j)) ↔
     (∃ A : ℕ → Prop, A s ∧ ¬ A t ∧
        ∀ w : ℕ, w < N.length → ∃ y : ℕ, y ∈ N.getD w [] ∧ (A y ↔ A w))) := by
  intro N s t hN hs ht
  constructor
  · rintro ⟨p, q, hp0, hq0, hstep, hd⟩
    refine ⟨In N p q, hp0 ▸ In.base 0, fun h => In_off hd t h 0 hq0, ?_⟩
    intro w hw
    by_cases hA : In N p q w
    · cases hA with
      | base i => exact ⟨p (i + 1), (hstep i).1, iff_of_true (In.base (i + 1)) (In.base i)⟩
      | step _ y hoff hy hIn => exact ⟨y, hy, iff_of_true hIn (In.step w y hoff hy hIn)⟩
    · by_cases hq : ∃ j, q j = w
      · obtain ⟨j, rfl⟩ := hq
        exact ⟨q (j + 1), (hstep j).2, iff_of_false (fun h => In_off hd _ h (j + 1) rfl) hA⟩
      · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hN w hw).1
        exact ⟨y, hy, iff_of_false (fun h => hA (In.step w y (fun j hj => hq ⟨j, hj⟩) hy h)) hA⟩
  · rintro ⟨A, hAs, hAt, hA⟩
    classical
    let f : ℕ → ℕ := fun w => if h : w < N.length then Classical.choose (hA w h) else w
    have hf : ∀ w, w < N.length → f w ∈ N.getD w [] ∧ (A (f w) ↔ A w) := by
      intro w hw
      simp only [f, dif_pos hw]
      exact Classical.choose_spec (hA w hw)
    have hlen : ∀ w, w < N.length → f w < N.length := fun w hw => (hN w hw).2 _ (hf w hw).1
    have inv : ∀ v, v < N.length → ∀ i, f^[i] v < N.length ∧ (A (f^[i] v) ↔ A v) := by
      intro v hv i
      induction i with
      | zero => exact ⟨hv, Iff.rfl⟩
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨hlen _ ih.1, (hf _ ih.1).2.trans ih.2⟩
    refine ⟨fun i => f^[i] s, fun i => f^[i] t, rfl, rfl, fun i => ?_, fun i j h => ?_⟩
    · show f^[i + 1] s ∈ N.getD (f^[i] s) [] ∧ f^[i + 1] t ∈ N.getD (f^[i] t) []
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨(hf _ (inv s hs i).1).1, (hf _ (inv t ht i).1).1⟩
    · have h' : f^[i] s = f^[j] t := h
      have h1 := (inv s hs i).2
      have h2 := (inv t ht j).2
      rw [h'] at h1
      exact hAt (h2.mp (h1.mpr hAs))

end PEqualNP.Outside.L_lib_28372_aux

theorem PEqualNP.Outside.L_lib_28372 : (
  ∀ (N : List (List ℕ)) (s t : ℕ),
    (∀ w : ℕ, w < N.length → (N.getD w [] ≠ [] ∧ ∀ y : ℕ, y ∈ N.getD w [] → y < N.length)) →
    s < N.length → t < N.length →
    ((∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
       (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
       (∀ i j : ℕ, p i ≠ q j)) ↔
     (∃ A : ℕ → Prop, A s ∧ ¬ A t ∧
        ∀ w : ℕ, w < N.length → ∃ y : ℕ, y ∈ N.getD w [] ∧ (A y ↔ A w)))
  ) := by
  exact PEqualNP.Outside.L_lib_28372_aux.main
