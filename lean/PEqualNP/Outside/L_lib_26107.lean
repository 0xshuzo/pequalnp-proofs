import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26107_aux

def vars (F : List (List ℕ)) (S : Finset ℕ) : Finset ℕ :=
  S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))

def lev (F : List (List ℕ)) (k : ℕ) : Prop :=
  ∀ X : Finset ℕ, X ⊆ Finset.range F.length → X.card ≤ (vars F X).card + k

def go (e r : ℕ) : ℕ := if r < e then r else r+1

theorem go_inj (e : ℕ) : Function.Injective (go e) := by
  intro a b h
  unfold go at h
  split at h <;> split at h <;> omega

theorem go_ne (e r : ℕ) : go e r ≠ e := by unfold go; split <;> omega

theorem erase_valid {α : Type} {L : List α} {e r : ℕ} (he : e < L.length)
    (hr : r < (L.eraseIdx e).length) : go e r < L.length := by
  have el := List.length_eraseIdx_of_lt he
  unfold go
  split <;> omega

theorem erase_getD {α : Type} {L : List α} (d : α) {e r : ℕ} (he : e < L.length)
    (hr : r < (L.eraseIdx e).length) : (L.eraseIdx e).getD r d = L.getD (go e r) d := by
  rw [List.getD_eq_getElem _ _ hr,List.getD_eq_getElem _ _ (erase_valid he hr),List.getElem_eraseIdx]
  unfold go
  split <;> simp_all

theorem vars_member {F : List (List ℕ)} {S : Finset ℕ} {v : ℕ} :
    v ∈ vars F S ↔ ∃ c ∈ S, ∃ l ∈ F.getD c [], l/2 = v := by
  unfold vars
  simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨c,hc,p,hp,he⟩
    exact ⟨c,hc,(F.getD c []).getD p 0,by
      rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _,he⟩
  · rintro ⟨c,hc,l,hl,he⟩
    obtain ⟨p,hp,g⟩ := List.mem_iff_getElem.mp hl
    exact ⟨c,hc,p,hp,by rw [List.getD_eq_getElem _ _ hp,g,he]⟩

def clean (u : ℕ) (c : List ℕ) := c.filter (fun l => l/2 ≠ u)
def flip (a b l : ℕ) := if a = b then 2*(l/2)+(1-l%2) else l

theorem flip_preserves (a b l : ℕ) : flip a b l/2 = l/2 := by unfold flip; split <;> omega

theorem resolve_member (x a b : ℕ) (A B : List ℕ) (v : ℕ) :
    (∃ l ∈ clean x A ++ (clean x B).map (flip a b), l/2 = v) ↔
      v ≠ x ∧ ((∃ l ∈ A,l/2=v) ∨ (∃ l ∈ B,l/2=v)) := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    rcases List.mem_append.mp hl with h|h
    · have z := List.mem_filter.mp h
      exact ⟨by simpa using z.2,Or.inl ⟨l,z.1,rfl⟩⟩
    · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
      have z := List.mem_filter.mp hm
      rw [flip_preserves]
      exact ⟨by simpa using z.2,Or.inr ⟨m,z.1,rfl⟩⟩
  · rintro ⟨hx,h|h⟩
    · obtain ⟨l,hl,he⟩ := h
      exact ⟨l,List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hl,by simp [he,hx]⟩)),he⟩
    · obtain ⟨l,hl,he⟩ := h
      have ml : l ∈ clean x B := List.mem_filter.mpr ⟨hl,by simp [he,hx]⟩
      exact ⟨flip a b l,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨l,ml,rfl⟩)),by
        rwa [flip_preserves]⟩

set_option maxHeartbeats 850000 in
theorem main (Cl : List (List ℕ)) (x i j a b k : ℕ) (hij : i < j) (hj : j < Cl.length) (ha : a < 2)
    (occ : (Cl.getD i []).count (2*x+a) = 1)
    (absent : ∀ c < Cl.length, c ≠ i → c ≠ j → ∀ l ∈ Cl.getD c [], l/2 ≠ x)
    (old : lev Cl k) :
    lev (((Cl.eraseIdx j).eraseIdx i)++[clean x (Cl.getD i []) ++ (clean x (Cl.getD j [])).map (flip a b)]) k := by
  classical
  let L := (Cl.eraseIdx j).eraseIdx i
  let q := L.length
  let U := clean x (Cl.getD i []) ++ (clean x (Cl.getD j [])).map (flip a b)
  let R := L ++ [U]
  have he : i < (Cl.eraseIdx j).length := by
    rw [List.length_eraseIdx_of_lt hj]
    omega
  let g (r : ℕ) := go j (go i r)
  have gInj : Function.Injective g := (go_inj j).comp (go_inj i)
  have gInfo (r : ℕ) (hr : r < q) : g r < Cl.length ∧ g r ≠ i ∧ g r ≠ j ∧ R.getD r [] = Cl.getD (g r) [] := by
    have mid := erase_valid he hr
    refine ⟨erase_valid hj mid,?_,go_ne j _,?_⟩
    · unfold g go
      split <;> split <;> omega
    · show R.getD r [] = _
      unfold R L g
      rw [List.getD_append _ _ _ _ hr,erase_getD [] he hr,erase_getD [] hj mid]
  have endGet : R.getD q [] = U := by
    show (L++[U]).getD q [] = U
    rw [List.getD_append_right _ _ _ _ (show L.length ≤ q by rfl)]
    simp [q]
  intro X hX
  change X.card ≤ (vars R X).card+k
  let Y := (X.erase q).image g
  have rLt (r : ℕ) (hr : r ∈ X.erase q) : r < q := by
    have le := Finset.mem_range.mp (hX (Finset.mem_of_mem_erase hr))
    have en := Finset.ne_of_mem_erase hr
    have size : R.length = q+1 := by simp [R,q]
    change r < R.length at le
    omega
  have oY (c : ℕ) (hc : c ∈ Y) : c < Cl.length ∧ c ≠ i ∧ c ≠ j := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨(gInfo r (rLt r hr)).1,(gInfo r (rLt r hr)).2.1,(gInfo r (rLt r hr)).2.2.1⟩
  have incl (v : ℕ) (h : v ∈ vars Cl Y) : v ∈ vars R X := by
    obtain ⟨c,hc,l,hl,z⟩ := vars_member.mp h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
    exact vars_member.mpr ⟨r,Finset.mem_of_mem_erase hr,l,by rwa [(gInfo r (rLt r hr)).2.2.2],z⟩
  have yCard : Y.card = (X.erase q).card := Finset.card_image_of_injective _ gInj
  by_cases hx : q ∈ X
  · let Z := insert i (insert j Y)
    have zi : i ∉ insert j Y := by
      simp only [Finset.mem_insert,not_or]
      exact ⟨Nat.ne_of_lt hij,fun h => (oY i h).2.1 rfl⟩
    have zj : j ∉ Y := fun h => (oY j h).2.2 rfl
    have zc : Z.card = X.card+1 := by
      unfold Z
      rw [Finset.card_insert_of_notMem zi,Finset.card_insert_of_notMem zj,yCard,Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨q,hx⟩
      omega
    have zin : Z ⊆ Finset.range Cl.length := by
      intro e h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact Finset.mem_range.mpr (hij.trans hj)
      rcases Finset.mem_insert.mp h with rfl|h
      · exact Finset.mem_range.mpr hj
      · exact Finset.mem_range.mpr (oY _ h).1
    have vz : vars Cl Z ⊆ insert x (vars R X) := by
      intro v hv
      by_cases eq : v=x
      · simp [eq]
      · apply Finset.mem_insert_of_mem
        obtain ⟨c,hc,l,hl,z⟩ := vars_member.mp hv
        rcases Finset.mem_insert.mp hc with rfl|hc
        · apply vars_member.mpr
          obtain ⟨m,hm,he⟩ := (resolve_member x a b _ _ v).mpr ⟨eq,Or.inl ⟨l,hl,z⟩⟩
          exact ⟨q,hx,m,by rwa [endGet],he⟩
        rcases Finset.mem_insert.mp hc with rfl|hc
        · apply vars_member.mpr
          obtain ⟨m,hm,he⟩ := (resolve_member x a b _ _ v).mpr ⟨eq,Or.inr ⟨l,hl,z⟩⟩
          exact ⟨q,hx,m,by rwa [endGet],he⟩
        · exact incl v (vars_member.mpr ⟨c,hc,l,hl,z⟩)
    have pp := old Z zin
    have sz := (Finset.card_le_card vz).trans (Finset.card_insert_le _ _)
    omega
  · have yin : Y ⊆ Finset.range Cl.length := fun c hc => Finset.mem_range.mpr (oY c hc).1
    have oo := old Y yin
    have cc := Finset.card_le_card incl
    rw [yCard,Finset.erase_eq_of_notMem hx] at oo
    omega

end PEqualNP.Outside.L_lib_26107_aux

theorem PEqualNP.Outside.L_lib_26107 :
    ∀ (Cl : List (List ℕ)) (x i j a b k : ℕ),
  let varsL : List (List ℕ) → Finset ℕ → Finset ℕ := fun F S =>
    S.biUnion (fun c => (Finset.range ((F.getD c []).length)).image (fun p => (F.getD c []).getD p 0 / 2))
  let lev : List (List ℕ) → ℕ → Prop := fun F k =>
    ∀ X : Finset ℕ, X ⊆ Finset.range F.length → X.card ≤ (varsL F X).card + k
  let Ai : List ℕ := (Cl.getD i []).filter (fun l => l / 2 ≠ x)
  let Bj : List ℕ := (Cl.getD j []).filter (fun l => l / 2 ≠ x)
  let R : List (List ℕ) := ((Cl.eraseIdx j).eraseIdx i) ++
    [Ai ++ Bj.map (fun l => if a = b then 2 * (l / 2) + (1 - l % 2) else l)]
  i < j → j < Cl.length → a < 2 → b < 2 →
  (Cl.getD i []).count (2 * x + a) = 1 → (Cl.getD i []).count (2 * x + (1 - a)) = 0 →
  (Cl.getD j []).count (2 * x + b) = 1 → (Cl.getD j []).count (2 * x + (1 - b)) = 0 →
  Ai ≠ [] → Bj ≠ [] →
  (∀ c : ℕ, c < Cl.length → c ≠ i → c ≠ j → ∀ l : ℕ, l ∈ Cl.getD c [] → l / 2 ≠ x) →
  lev Cl k → lev R k := by
  intro Cl x i j a b k
  dsimp only
  intro hi hj ha _ hocc _ _ _ _ _ hAbs hOld
  exact L_lib_26107_aux.main Cl x i j a b k hi hj ha hocc hAbs hOld
