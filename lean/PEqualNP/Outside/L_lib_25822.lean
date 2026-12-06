import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25822_aux

lemma flip_val : ∀ x y : Bool, ((!x) != y) = !(x != y) := by decide

lemma not_inj (a b : Bool) (h : a ≠ b) : (!a) ≠ (!b) := by
  intro e
  apply h
  have E := congrArg Bool.not e
  simpa using E

end PEqualNP.Outside.L_lib_25822_aux

theorem PEqualNP.Outside.L_lib_25822 :
    ∀ (Cl : List (List ℕ)),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  bad Cl → minl Cl →
  ∀ c : ℕ, c < Cl.length → ∃ A : ℕ → Bool, (∀ d : ℕ, d < Cl.length → d ≠ c → naeL Cl A d) ∧
    (∀ p : ℕ, p < (Cl.getD c []).length → (A ((Cl.getD c []).getD p 0 / 2) != ((Cl.getD c []).getD p 0 % 2 == 1)) = false) := by
  intro Cl naeL bad minl hb hm c hc
  obtain ⟨A,ha⟩ := hm c hc
  have badHere : ¬naeL Cl A c := by
    intro h
    apply hb
    refine ⟨A,fun d hd => ?_⟩
    by_cases e : d=c
    · rwa [e]
    · exact ha d hd e
  let val (p : ℕ) :=
    A ((Cl.getD c []).getD p 0 / 2) != ((Cl.getD c []).getD p 0 % 2 == 1)
  by_cases hf : ∀ p < (Cl.getD c []).length, val p = false
  · exact ⟨A,ha,hf⟩
  · have hu : ∃ p < (Cl.getD c []).length, val p ≠ false := by
      by_contra h
      exact hf (fun p hp => not_not.mp (fun hp' => h ⟨p,hp,hp'⟩))
    obtain ⟨p,hp,hp'⟩ := hu
    have hall (q : ℕ) (hq : q < (Cl.getD c []).length) : val q = true := by
      have e : val p = val q := by
        by_contra he
        exact badHere ⟨p,hp,q,hq,he⟩
      cases v : val p
      · exact (hp' v).elim
      · exact e.symm.trans v
    refine ⟨fun i => !(A i),?_,?_⟩
    · intro d hd hd'
      obtain ⟨p,hp,q,hq,h⟩ := ha d hd hd'
      refine ⟨p,hp,q,hq,?_⟩
      simpa only [L_lib_25822_aux.flip_val] using L_lib_25822_aux.not_inj _ _ h
    · intro q hq
      rw [L_lib_25822_aux.flip_val]
      change (!(val q)) = false
      rw [hall q hq]
      rfl
