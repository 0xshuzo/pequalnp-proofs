import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26090_aux

private def len (Cl : List (List ℕ)) (c : ℕ) := (Cl.getD c []).length
private def code (Cl : List (List ℕ)) (c p : ℕ) := (Cl.getD c []).getD p 0
private def truth (A : ℕ → Bool) (l : ℕ) := A (l / 2) != (l % 2 == 1)

private def satisfied (Cl : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < len Cl c ∧ ∃ q : ℕ, q < len Cl c ∧
    truth A (code Cl c p) ≠ truth A (code Cl c q)

private def coord (n u : ℕ) : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
  if h : u < n then LinearMap.proj ⟨u,h⟩ else 0

private def signed (n l : ℕ) : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
  if l % 2 = 1 then -coord n (l / 2) else coord n (l / 2)

private def balance (Cl : List (List ℕ)) (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin Cl.length → ℚ) :=
  LinearMap.pi fun c => (Finset.range (len Cl c.val)).sum (fun p => signed n (code Cl c.val p))

private def fill (n : ℕ) (x : Fin n → ℚ) (A : ℕ → Bool) (u : ℕ) : Bool :=
  if coord n u x = 0 then A u else decide (0 < coord n u x)

private def touched (n : ℕ) (x : Fin n → ℚ) (Cl : List (List ℕ)) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < len Cl c ∧ signed n (code Cl c p) x ≠ 0

private theorem signed_eq_zero (n l : ℕ) (x : Fin n → ℚ) :
    signed n l x = 0 ↔ coord n (l / 2) x = 0 := by
  by_cases h : l % 2 = 1 <;> simp [signed,h]

private theorem truth_pos (n l : ℕ) (x : Fin n → ℚ) (A : ℕ → Bool)
    (hp : 0 < signed n l x) : truth (fill n x A) l = true := by
  by_cases hs : l % 2 = 1
  · have hn : coord n (l / 2) x < 0 := by simpa [signed,hs] using hp
    simp [truth,fill,hs,ne_of_lt hn,not_lt_of_ge hn.le]
  · have hn : 0 < coord n (l / 2) x := by simpa [signed,hs] using hp
    simp [truth,fill,hs,ne_of_gt hn,hn]

private theorem truth_neg (n l : ℕ) (x : Fin n → ℚ) (A : ℕ → Bool)
    (hp : signed n l x < 0) : truth (fill n x A) l = false := by
  by_cases hs : l % 2 = 1
  · have hn : 0 < coord n (l / 2) x := by simpa [signed,hs] using hp
    simp [truth,fill,hs,ne_of_gt hn,hn]
  · have hn : coord n (l / 2) x < 0 := by simpa [signed,hs] using hp
    simp [truth,fill,hs,ne_of_lt hn,not_lt_of_ge hn.le]

private theorem sat_touched (Cl : List (List ℕ)) (n : ℕ) (x : Fin n → ℚ) (A : ℕ → Bool)
    (hz : balance Cl n x = 0) (c : ℕ) (hc : c < Cl.length) (ht : touched n x Cl c) :
    satisfied Cl (fill n x A) c := by
  obtain ⟨i,hi,hn⟩ := ht
  let q (p : ℕ) := signed n (code Cl c p) x
  have hs : (Finset.range (len Cl c)).sum q = 0 := by
    have h := congrFun hz (⟨c,hc⟩ : Fin Cl.length)
    simpa only [balance,LinearMap.pi_apply,LinearMap.sum_apply,Pi.zero_apply,q] using h
  have hp : ∃ p, p < len Cl c ∧ 0 < q p := by
    by_contra! h
    have nonpos (p : ℕ) (hp : p ∈ Finset.range (len Cl c)) : q p ≤ 0 :=
      h p (Finset.mem_range.mp hp)
    exact hn ((Finset.sum_eq_zero_iff_of_nonpos nonpos).mp hs i (Finset.mem_range.mpr hi))
  have hm : ∃ p, p < len Cl c ∧ q p < 0 := by
    by_contra! h
    have nonneg (p : ℕ) (hp : p ∈ Finset.range (len Cl c)) : 0 ≤ q p :=
      h p (Finset.mem_range.mp hp)
    exact hn ((Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hs i (Finset.mem_range.mpr hi))
  obtain ⟨p,hp,hpos⟩ := hp
  obtain ⟨r,hr,hneg⟩ := hm
  exact ⟨p,hp,r,hr,by rw [truth_pos _ _ _ _ hpos,truth_neg _ _ _ _ hneg]; decide⟩

private theorem sat_untouched (Cl : List (List ℕ)) (n : ℕ) (x : Fin n → ℚ) (A : ℕ → Bool)
    (c : ℕ) (ht : ¬ touched n x Cl c) (hA : satisfied Cl A c) : satisfied Cl (fill n x A) c := by
  have same (p : ℕ) (hp : p < len Cl c) : truth (fill n x A) (code Cl c p) = truth A (code Cl c p) := by
    have h : signed n (code Cl c p) x = 0 := by
      by_contra hn
      exact ht ⟨p,hp,hn⟩
    simp [truth,fill,(signed_eq_zero _ _ _).mp h]
  obtain ⟨p,hp,q,hq,hn⟩ := hA
  exact ⟨p,hp,q,hq,by rwa [same p hp,same q hq]⟩

end PEqualNP.Outside.L_lib_26090_aux

theorem PEqualNP.Outside.L_lib_26090 :
    ∀ (Cl : List (List ℕ)) (n : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
    ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
      (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < m ∧ ∃ p : ℕ, p < len c ∧ lit c p / 2 = v) →
  (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) →
  (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) →
  n ≤ m := by
  open PEqualNP.Outside.L_lib_26090_aux in
  intro Cl n m len lit nae hOcc hBad hMin
  classical
  by_contra h
  have hnon : ¬ Function.Injective (balance Cl n) := by
    intro hinj
    apply h
    simpa only [m,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Function.Injective,not_forall,not_imp] at hnon
  obtain ⟨x,y,hxy,hne⟩ := hnon
  let X := x-y
  have hX : X ≠ 0 := sub_ne_zero.mpr hne
  have hz : balance Cl n X = 0 := by simp [X,hxy]
  have hcoord : ∃ u : Fin n, X u ≠ 0 := by
    by_contra! h
    exact hX (funext h)
  obtain ⟨u,hu⟩ := hcoord
  obtain ⟨c,hc,p,hp,he⟩ := hOcc u.val u.isLt
  have touch : touched n X Cl c := by
    refine ⟨p,hp,?_⟩
    rw [ne_eq,signed_eq_zero]
    change coord n (lit c p / 2) X ≠ 0
    rw [he]
    simpa [coord,u.isLt] using hu
  obtain ⟨A,hA⟩ := hMin c hc
  refine hBad ⟨fill n X A,fun d hd => ?_⟩
  by_cases ht : touched n X Cl d
  · exact sat_touched Cl n X A hz d hd ht
  · exact sat_untouched Cl n X A d ht (hA d hd (fun he => ht (he.symm ▸ touch)))
