import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24605 : (
  ∀ (n r m k : ℕ) (A B : List PEqualNP.UniformTemplate.Rule),
    (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.prev i ∈ A → i ≤ A.length) →
    (PEqualNP.UniformTemplate.iter n r m (A ++ B) k ((A ++ B).map fun _ => 0)).take A.length =
      PEqualNP.UniformTemplate.iter n r m A k (A.map fun _ => 0)
  ) := by
  intro n r m k A B hA
  open PEqualNP.UniformTemplate in
  have hev : ∀ prv cur rl, rl ∈ A →
      evalRule n r m prv cur rl = evalRule n r m (prv.take A.length) cur rl := by
    intro prv cur rl hrl
    cases rl with
    | prev i =>
      have hi := hA i hrl
      have hpos : 0 < A.length := List.length_pos_of_mem hrl
      simp only [evalRule, getRel]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
      by_cases h : i - 1 < A.length
      · simp [h]
      · exfalso; omega
    | _ => rfl
  open PEqualNP.UniformTemplate in
  have hfold : ∀ (s s' : List ℕ) (L : List Rule) (c : List ℕ),
      (∀ rl ∈ L, ∀ c', evalRule n r m s c' rl = evalRule n r m s' c' rl) →
      L.foldl (fun cur rl => cur ++ [evalRule n r m s cur rl]) c =
      L.foldl (fun cur rl => cur ++ [evalRule n r m s' cur rl]) c := by
    intro s s' L
    induction L with
    | nil => intros; rfl
    | cons a L ih =>
      intro c h
      simp only [List.foldl_cons]
      rw [h a (by simp) c]
      exact ih _ (fun rl hrl c' => h rl (by simp [hrl]) c')
  have hlen : ∀ (g : List ℕ → PEqualNP.UniformTemplate.Rule → ℕ) (L : List PEqualNP.UniformTemplate.Rule) (c : List ℕ),
      (L.foldl (fun cur rl => cur ++ [g cur rl]) c).length = c.length + L.length := by
    intro g L
    induction L with
    | nil => intro c; simp
    | cons a L ih => intro c; simp only [List.foldl_cons, ih]; simp; omega
  have hpre : ∀ (g : List ℕ → PEqualNP.UniformTemplate.Rule → ℕ) (L : List PEqualNP.UniformTemplate.Rule) (c : List ℕ),
      ∃ d, L.foldl (fun cur rl => cur ++ [g cur rl]) c = c ++ d := by
    intro g L
    induction L with
    | nil => intro c; exact ⟨[], by simp⟩
    | cons a L ih =>
      intro c
      obtain ⟨d, hd⟩ := ih (c ++ [g c a])
      exact ⟨[g c a] ++ d, by simp only [List.foldl_cons]; rw [hd]; simp⟩
  have hround : ∀ s : List ℕ,
      (PEqualNP.UniformTemplate.round n r m (A ++ B) s).take A.length =
        PEqualNP.UniformTemplate.round n r m A (s.take A.length) := by
    intro s
    unfold PEqualNP.UniformTemplate.round
    rw [List.foldl_append]
    have h1 := hfold s (s.take A.length) A []
      (fun rl hrl c' => hev s c' rl hrl)
    rw [h1]
    obtain ⟨d, hd⟩ := hpre (fun cur rl => PEqualNP.UniformTemplate.evalRule n r m s cur rl) B
      (A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m (s.take A.length) cur rl]) [])
    rw [hd]
    have hl := hlen (fun cur rl => PEqualNP.UniformTemplate.evalRule n r m (s.take A.length) cur rl) A []
    simp only [List.length_nil, zero_add] at hl
    exact List.take_left' hl
  have hiter : ∀ (k : ℕ) (s t : List ℕ), s.take A.length = t →
      (PEqualNP.UniformTemplate.iter n r m (A ++ B) k s).take A.length =
        PEqualNP.UniformTemplate.iter n r m A k t := by
    intro k
    induction k with
    | zero => intro s t h; simpa [PEqualNP.UniformTemplate.iter] using h
    | succ k ih =>
      intro s t h
      simp only [PEqualNP.UniformTemplate.iter]
      exact ih _ _ (by rw [hround, h])
  apply hiter
  simp [List.map_append]
