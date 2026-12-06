import PEqualNP.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace PEqualNP.Outside.L_lib_27727

abbrev R := Fin 26
abbrev P := Fin 3
abbrev E := Fin 57

def base : List (List ℕ) :=
  [[0,2,4],[6,8,10],[12,14,16],[18,4,20],[22,8,4],[24,26,28],[24,20,8],
   [22,28,16],[0,6,28],[0,26,8],[4,30,6],[2,28,30],[4,32,26],[0,12,22],
   [2,14,18],[4,16,24],[10,30,12],[6,20,34],[10,32,24],[34,36,18],[26,38,36],
   [30,32,20],[26,12,2],[34,14,4],[36,28,4],[38,12,8]]

def lit (r : R) (p : P) := (base.getD r.val []).getD p.val 0
def varAt (r : R) (p : P) := lit r p / 2

def rank (r : R) (p : P) : ℕ :=
  (([[0,0,0],[0,0,0],[0,0,0],[0,10,0],[0,20,13],[0,0,0],[40,33,18],
    [36,46,29],[1,14,48],[2,42,19],[7,0,16],[6,47,49],[8,0,43],[3,24,37],
    [4,28,31],[11,30,38],[21,0,26],[15,34,0],[22,51,39],[53,0,32],[41,0,55],
    [50,52,35],[44,23,5],[54,27,12],[56,45,9],[57,25,17]] : List (List ℕ)).getD r.val []).getD p.val 0

structure Edge where
  a : R
  p : P
  b : R
  q : P
  v : ℕ
  w : ℕ
  deriving Inhabited

def edge (e : E) : Edge :=
  ([⟨0,0,8,0,0,348888⟩,⟨0,0,9,0,0,254800⟩,⟨0,0,13,0,0,309960⟩,
    ⟨0,1,14,0,1,309912⟩,⟨0,1,22,2,1,222040⟩,⟨22,2,11,0,1,770833⟩,
    ⟨0,2,10,0,2,309960⟩,⟨0,2,12,0,2,222040⟩,⟨0,2,24,2,2,348888⟩,
    ⟨24,2,3,1,2,569249⟩,⟨24,2,15,0,2,703265⟩,⟨24,2,23,2,2,699809⟩,
    ⟨3,1,4,2,2,334042⟩,⟨1,0,8,1,3,741957⟩,⟨8,1,17,0,3,666918⟩,
    ⟨17,0,10,2,3,572069⟩,⟨1,1,25,2,4,709189⟩,⟨25,2,6,2,4,310410⟩,
    ⟨25,2,9,2,4,304549⟩,⟨9,2,4,1,4,333902⟩,⟨1,2,16,0,5,709189⟩,
    ⟨1,2,18,0,5,741957⟩,⟨2,0,22,1,6,683046⟩,⟨22,1,13,1,6,367257⟩,
    ⟨22,1,25,1,6,738101⟩,⟨13,1,16,2,6,189236⟩,⟨2,1,23,1,7,683046⟩,
    ⟨23,1,14,1,7,310042⟩,⟨2,2,7,2,8,683046⟩,⟨2,2,15,1,8,703013⟩,
    ⟨3,0,14,2,9,309402⟩,⟨3,0,19,2,9,440602⟩,⟨3,2,6,1,10,309402⟩,
    ⟨3,2,17,1,10,475482⟩,⟨3,2,21,2,10,371098⟩,⟨4,0,7,0,11,583585⟩,
    ⟨7,0,13,2,11,365273⟩,⟨5,0,15,2,12,328030⟩,⟨5,0,18,2,12,855467⟩,
    ⟨15,2,6,0,12,345306⟩,⟨5,1,20,0,13,855467⟩,⟨20,0,9,1,13,246609⟩,
    ⟨20,0,12,2,13,82524⟩,⟨20,0,22,0,13,148598⟩,⟨5,2,24,1,14,328030⟩,
    ⟨24,1,7,1,14,569249⟩,⟨24,1,11,1,14,758547⟩,⟨7,1,8,2,14,365273⟩,
    ⟨10,1,11,2,15,738099⟩,⟨16,1,21,0,15,339354⟩,⟨12,1,18,1,16,793771⟩,
    ⟨12,1,21,1,16,826507⟩,⟨17,2,19,0,17,381649⟩,⟨17,2,23,0,17,572069⟩,
    ⟨19,1,20,2,18,535726⟩,⟨19,1,24,0,18,25828⟩,⟨20,1,25,0,19,82524⟩] : List Edge).getD e.val default

def forced (t : Edge) (r : R) (p : P) (b : Bool) : Bool :=
  if varAt r p = t.v then
    if b then r == t.a && p == t.p else r == t.b && p == t.q
  else t.w.testBit (varAt r p) == b

theorem colors : ∀ e : E, ∀ r : R, ∃ p q : P,
    forced (edge e) r p true = true ∧ forced (edge e) r q false = true := by
  decide +kernel

theorem ranks : ∀ e : E, rank (edge e).a (edge e).p < rank (edge e).b (edge e).q ∧
    rank (edge e).b (edge e).q = e.val + 1 := by decide +kernel

theorem repeated {m : ℕ} (row : Fin m → R) (u : Fin m × P → ℕ) (label : ℕ → ℕ)
    (al : ∀ i p, label (u (i,p)) = varAt (row i) p)
    (bad : ∀ B : ℕ → Bool, (∀ i, ∃ p q : P, B (u (i,p)) ≠ B (u (i,q))) → False)
    (e : E) : ∃ i j, row i = (edge e).a ∧ row j = (edge e).b ∧
      u (i,(edge e).p) = u (j,(edge e).q) := by
  classical
  let t := edge e
  by_contra hn
  let mark (x : ℕ) := decide (∃ i, row i = t.a ∧ u (i,t.p) = x)
  let B (x : ℕ) := if label x = t.v then mark x else t.w.testBit (label x)
  have val (i : Fin m) (p : P) (b : Bool) (h : forced t (row i) p b = true) :
      B (u (i,p)) = b := by
    by_cases hv : varAt (row i) p = t.v
    · simp only [B,al,hv]
      cases b with
      | false =>
        obtain ⟨hi,hp⟩ : row i = t.b ∧ p = t.q := by simpa [forced,hv] using h
        subst p
        apply decide_eq_false
        rintro ⟨j,hj,he⟩
        exact hn ⟨j,i,hj,hi,he⟩
      | true =>
        obtain ⟨hi,hp⟩ : row i = t.a ∧ p = t.p := by simpa [forced,hv] using h
        exact decide_eq_true ⟨i,hi,by rw [hp]⟩
    · simpa [B,al,forced,hv] using h
  apply bad B
  intro i
  obtain ⟨p,q,hp,hq⟩ := colors e (row i)
  exact ⟨p,q,by rw [val i p true hp,val i q false hq]; decide⟩

theorem countSlots {m : ℕ} (bound : m ≤ 28) (row : Fin m → R) (u : Fin m × P → ℕ)
    (used : ∀ x : Fin m, ∃ s, u s = x.val)
    (rep : ∀ e : E, ∃ i j, row i = (edge e).a ∧ row j = (edge e).b ∧
      u (i,(edge e).p) = u (j,(edge e).q)) : False := by
  classical
  let cost (s : Fin m × P) := rank (row s.1) s.2
  have least (x : Fin m) : ∃ s, u s = x.val ∧ ∀ z, u z = x.val → cost s ≤ cost z := by
    let S := Finset.univ.filter (fun s => u s = x.val)
    have mem (s) : s ∈ S ↔ u s = x.val := by simp [S]
    obtain ⟨z,hz⟩ := used x
    obtain ⟨s,hs,hm⟩ := S.exists_min_image cost ⟨z,(mem z).2 hz⟩
    exact ⟨s,(mem s).1 hs,fun z hz => hm z ((mem z).2 hz)⟩
  choose first hf hmin using least
  choose par child ha hb same using rep
  let extra (e : E) := (child e,(edge e).q)
  have key (e) : cost (extra e) = e.val+1 := by
    simpa only [cost,extra,hb] using (ranks e).2
  have dis (x) (e) : first x ≠ extra e := by
    intro eq
    have hu := hf x
    rw [eq] at hu
    have h := hmin x (par e,(edge e).p) ((same e).trans hu)
    rw [eq] at h
    simp only [cost,extra,ha,hb] at h
    exact (Nat.not_le_of_lt (ranks e).1) h
  have inj : Function.Injective (Sum.elim first extra) := by
    rintro (x|e) (y|d) h
    · exact congrArg Sum.inl (Fin.ext ((hf x).symm.trans ((congrArg u h).trans (hf y))))
    · exact (dis x d h).elim
    · exact (dis y e h.symm).elim
    · have k := congrArg cost h
      change cost (extra e) = cost (extra d) at k
      rw [key,key] at k
      exact congrArg Sum.inr (Fin.ext (by omega))
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at h
  omega

end PEqualNP.Outside.L_lib_27727

open PEqualNP.Outside.L_lib_27727

theorem PEqualNP.Outside.L_lib_27727 : (¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 4, 20], [22, 8, 4], [24, 26, 28], [24, 20, 8], [22, 28, 16], [0, 6, 28], [0, 26, 8], [4, 30, 6], [2, 28, 30], [4, 32, 26], [0, 12, 22], [2, 14, 18], [4, 16, 24], [10, 30, 12], [6, 20, 34], [10, 32, 24], [34, 36, 18], [26, 38, 36], [30, 32, 20], [26, 12, 2], [34, 14, 4], [36, 28, 4], [38, 12, 8]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 28)) := by
  classical
  intro h
  obtain ⟨Cp,f,⟨sq,bad,_,onto⟩,bound⟩ := h base rfl
  let img (l : ℕ) := 2 * (f (l/2) / 2) + (f (l/2) % 2 + l%2) % 2
  let src (i : Fin Cp.length) := Cp.getD i.val []
  have rows (i : Fin Cp.length) : ∃ r : R, (src i).map img = base.getD r.val [] := by
    obtain ⟨d,hd,he⟩ := onto i i.isLt
    exact ⟨⟨d,hd⟩,he⟩
  choose row he using rows
  have shape : ∀ r : R, (base.getD r.val []).length = 3 := by decide +kernel
  have even : ∀ r : R, ∀ p : P, lit r p % 2 = 0 := by decide +kernel
  have len (i) : (src i).length = 3 := by
    simpa only [List.length_map,shape] using congrArg List.length (he i)
  let raw (i) (p : P) := (src i).getD p.val 0
  let u (s : Fin Cp.length × P) := raw s.1 s.2 / 2
  have image (i) (p : P) : img (raw i p) = lit (row i) p := by
    have hp : p.val < (src i).length := (len i).symm ▸ p.isLt
    have H := congrArg (fun L : List ℕ => L.getD p.val 0) (he i)
    simpa [lit,raw,List.getD_eq_getElem?_getD,hp] using H
  have aligned (i) (p : P) : f (u (i,p)) / 2 = varAt (row i) p := by
    have e := image i p
    dsimp only [img] at e
    change f (raw i p / 2) / 2 = lit (row i) p / 2
    omega
  have parity (i) (p : P) : f (u (i,p)) % 2 = raw i p % 2 := by
    have e := image i p
    have ev := even (row i) p
    dsimp only [img] at e
    change f (raw i p / 2) % 2 = raw i p % 2
    omega
  apply countSlots bound row u
  · intro x
    obtain ⟨c,hc,p,hp,hv⟩ := sq.2 x x.isLt
    let i : Fin Cp.length := ⟨c,hc⟩
    change p < (src i).length at hp
    rw [len] at hp
    exact ⟨(i,⟨p,hp⟩),hv⟩
  · apply repeated row u (fun x => f x / 2) aligned
    intro B hB
    let A (x) := B x != (f x % 2 == 1)
    apply bad
    refine ⟨A,?_⟩
    intro c hc
    let i : Fin Cp.length := ⟨c,hc⟩
    have val (p : P) : (A (u (i,p)) != (raw i p % 2 == 1)) = B (u (i,p)) := by
      simp only [A,parity]
      cases B (u (i,p)) <;> cases (raw i p % 2 == 1) <;> rfl
    obtain ⟨p,q,hpq⟩ := hB i
    refine ⟨p.val,(len i).symm ▸ p.isLt,q.val,(len i).symm ▸ q.isLt,?_⟩
    change (A (u (i,p)) != (raw i p % 2 == 1)) ≠ (A (u (i,q)) != (raw i q % 2 == 1))
    rwa [val,val]
