import PEqualNP.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace PEqualNP.Outside.L_lib_27742

def base : List (List ℕ) :=
  [[0,2,4],[6,8,10],[12,14,16],[18,20,22],[18,24,26],[18,28,8],[30,20,26],
   [32,34,36],[22,38,34],[30,0,8],[32,4,6],[32,40,24],[22,26,4],[30,6,14],
   [22,8,16],[34,4,24],[42,44,4],[34,46,0],[20,36,14],[42,26,16],[24,0,48],
   [24,12,22],[38,14,32],[2,8,46],[2,14,50],[40,46,18],[28,36,44],[40,10,30],
   [46,50,30],[44,8,50],[46,10,36],[44,48,34],[44,14,10],[26,8,34],[36,52,8],
   [52,12,2],[48,14,4]]

abbrev R := Fin 37
abbrev P := Fin 3
abbrev E := Fin 83
def slot (r : R) (p : P) := 3*r.val+p.val
def lit (r : R) (p : P) := (base.getD r.val []).getD p.val 0
def varAt (s : ℕ) := ((base.getD (s/3) []).getD (s%3) 0)/2

def edges : List (ℕ × ℕ × ℕ) :=
  [(28,0,54413166),(53,0,56402766),(61,0,39756622),(69,1,56402765),(72,69,80319766),
   (107,69,16529561),(31,46,103963829),(38,2,54413163),(46,2,56402763),(50,2,52324203),
   (110,2,39756619),(32,3,103963833),(40,3,54396790),(17,70,16529547),(29,4,54396782),
   (70,4,54396781),(88,70,77846706),(100,70,80320310),(104,17,53200742),(82,98,79771825),
   (91,5,103963833),(98,5,54396766),(64,106,117688166),(106,6,13407124),(41,56,37619317),
   (56,73,119786402),(67,73,53897835),(73,7,13407060),(97,56,37619293),(109,97,79789483),
   (44,59,54421099),(59,8,13406932),(12,9,120803115),(15,12,96844554),(77,9,119791394),
   (19,54,37618421),(54,10,117690150),(24,36,80817365),(36,11,119791394),(42,24,54420587),
   (65,11,117690150),(35,13,30188366),(47,13,96844554),(60,47,39749454),(63,47,117692198),
   (20,99,53873369),(37,58,54413163),(58,14,13406932),(99,14,80524046),(78,16,69458610),
   (27,18,96599338),(39,27,53289589),(83,27,79804561),(86,27,6038229),(30,21,20351698),
   (33,21,53397350),(68,21,53898347),(26,45,79926164),(45,22,53832811),(51,22,53315446),
   (95,45,77814964),(101,45,79944998),(55,23,117951270),(79,23,53184374),(92,23,6527634),
   (102,23,53701739),(66,25,53898347),(75,34,104029361),(81,34,80820369),(57,48,81893524),
   (80,93,17532790),(87,93,98819362),(93,49,81909908),(96,93,52339534),(71,52,53897417),
   (76,52,111369393),(84,71,8140955),(90,52,112352409),(94,62,94461105),(108,62,96566571),
   (85,74,106310283),(89,74,103008931),(105,103,80515988)]

def edge (e : E) := edges.getD e.val (0,0,0)
def child (e : E) := (edge e).1
def parentPos (e : E) := (edge e).2.1
def depth (s : ℕ) := ([0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,2,0,2,2,0,0,0,2,0,2,1,
  1,1,1,2,1,1,0,1,1,2,1,2,1,3,3,0,2,1,1,1,0,0,1,1,0,1,1,1,2,1,1,1,2,1,0,2,2,1,1,2,
  1,1,1,1,2,1,0,1,1,1,1,1,2,1,2,2,2,1,2,2,2,1,1,1,1,1,1,2,2,3,1,1,2,2,1,0,3,1,1,2,
  1,4,1] : List ℕ).getD s 0

def fixed (e : E) (s : ℕ) (b : Bool) : Bool :=
  if varAt s = varAt (child e) then s == (if b then child e else parentPos e)
  else (edge e).2.2.testBit (varAt s) == b

theorem colors : ∀ e : E, ∀ r : R, ∀ b : Bool, ∃ p : P, fixed e (slot r p) b = true := by
  decide +kernel

theorem forest : ∀ e : E, depth (parentPos e) < depth (child e) := by decide +kernel
theorem uniqueChild : ∀ e d : E, child e = child d → e = d := by decide +kernel
theorem shape : ∀ r : R, (base.getD r.val []).length = 3 ∧
    ∀ p : P, lit r p = 2 * varAt (slot r p) := by decide +kernel

theorem count {m : ℕ} (tag : Fin m × P → ℕ) (u : Fin m × P → ℕ)
    (used : ∀ x : Fin m, ∃ s, u s = x.val)
    (links : ∀ e : E, ∃ s t, tag s = child e ∧ tag t = parentPos e ∧ u s = u t)
    (bound : m ≤ 39) : False := by
  classical
  let H (x : Fin m) (k : ℕ) := ∃ s, u s = x.val ∧ depth (tag s) = k
  have ex (x : Fin m) : ∃ k, H x k := by
    obtain ⟨s,hs⟩ := used x
    exact ⟨_,s,hs,rfl⟩
  have pick (x : Fin m) := Nat.find_spec (ex x)
  choose rep hrep hmin using pick
  choose src dst hc hp he using links
  have disj (x : Fin m) (e : E) : rep x ≠ src e := by
    intro eq
    have h := Nat.find_min' (ex x) (show H x (depth (tag (dst e))) from
      ⟨dst e,(he e).symm.trans (eq ▸ hrep x),rfl⟩)
    rw [← hmin x,eq,hc,hp] at h
    exact (Nat.not_le_of_lt (forest e)) h
  let pack : Fin m ⊕ E → Fin m × P := Sum.elim rep src
  have inj : Function.Injective pack := by
    intro a b h
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        change rep x = rep y at h
        exact congrArg Sum.inl (Fin.ext ((hrep x).symm.trans ((congrArg u h).trans (hrep y))))
      | inr e => exact (disj x e h).elim
    | inr e =>
      cases b with
      | inl x => exact (disj x e h.symm).elim
      | inr d =>
        change src e = src d at h
        exact congrArg Sum.inr (uniqueChild e d ((hc e).symm.trans ((congrArg tag h).trans (hc d))))
  have h := Fintype.card_le_of_injective pack inj
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,E,P] at h
  omega

def img (f : ℕ → ℕ) (l : ℕ) := 2*(f (l/2)/2) + (f (l/2)%2 + l%2)%2
def raw (F : List (List ℕ)) (A : ℕ → Bool) (i : ℕ) :=
  ∃ p : ℕ, p < (F.getD i []).length ∧ ∃ q : ℕ, q < (F.getD i []).length ∧
    (A ((F.getD i []).getD p 0 / 2) != ((F.getD i []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD i []).getD q 0 / 2) != ((F.getD i []).getD q 0 % 2 == 1))

theorem noFold (C : List (List ℕ)) (f : ℕ → ℕ)
    (hu : ∀ v < C.length, ∃ i < C.length, ∃ p < (C.getD i []).length, (C.getD i []).getD p 0 / 2 = v)
    (bad : ¬ ∃ A, ∀ i < C.length, raw C A i)
    (onto : ∀ i < C.length, ∃ j < base.length, (C.getD i []).map (img f) = base.getD j [])
    (sz : C.length ≤ 39) : False := by
  classical
  let I := Fin C.length
  have sel (i : I) : ∃ r : R, (C.getD i.val []).map (img f) = base.getD r.val [] := by
    obtain ⟨j,hj,e⟩ := onto i i.isLt
    exact ⟨⟨j,hj⟩,e⟩
  choose g hg using sel
  have len (i : I) : (C.getD i.val []).length = 3 := by
    simpa only [List.length_map,(shape (g i)).1] using congrArg List.length (hg i)
  let l (s : I × P) := (C.getD s.1.val []).getD s.2.val 0
  let u (s : I × P) := l s / 2
  let tag (s : I × P) := slot (g s.1) s.2
  have im (s : I × P) : img f (l s) = 2 * varAt (tag s) := by
    rw [← (shape (g s.1)).2 s.2]
    have hp : s.2.val < (C.getD s.1.val []).length := by rw [len]; exact s.2.isLt
    have hq : s.2.val < (base.getD (g s.1).val []).length := by rw [(shape _).1]; exact s.2.isLt
    have e := congrArg (fun t : List ℕ => t[s.2.val]?) (hg s.1)
    change ((C.getD s.1.val []).map (img f))[s.2.val]? = (base.getD (g s.1).val [])[s.2.val]? at e
    rw [List.getElem?_map,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq] at e
    simpa only [l,lit,List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq] using Option.some.inj e
  have align (s) : f (u s) / 2 = varAt (tag s) ∧ f (u s) % 2 = l s % 2 := by
    have h := im s
    unfold img at h
    dsimp only [u]
    omega
  apply count tag u _ _ sz
  · intro x
    obtain ⟨i,hi,p,hp,h⟩ := hu x x.isLt
    rw [len ⟨i,hi⟩] at hp
    exact ⟨(⟨i,hi⟩,⟨p,hp⟩),h⟩
  · intro e
    by_contra hn
    let marked (x : ℕ) := ∃ s, tag s = child e ∧ u s = x
    let B (x : ℕ) : Bool := if f x / 2 = varAt (child e) then decide (marked x)
      else (edge e).2.2.testBit (f x / 2)
    let A (x : ℕ) := B x != (f x % 2 == 1)
    have val (s) : (A (u s) != (l s % 2 == 1)) = B (u s) := by
      dsimp only [A]
      rw [(align s).2]
      cases B (u s) <;> cases (l s % 2 == 1) <;> rfl
    have force (s : I × P) (b : Bool) (h : fixed e (tag s) b = true) : B (u s) = b := by
      simp only [B,(align s).1]
      unfold fixed at h
      split <;> rename_i hv
      · simp only [hv, ↓reduceIte] at h
        cases b with
        | true => exact decide_eq_true (show marked (u s) from ⟨s,beq_iff_eq.mp h,rfl⟩)
        | false =>
          apply decide_eq_false
          rintro ⟨t,ht,hu'⟩
          exact hn ⟨t,s,ht,beq_iff_eq.mp h,hu'⟩
      · simp only [hv, ↓reduceIte] at h
        exact beq_iff_eq.mp h
    apply bad
    refine ⟨A,fun i hi => ?_⟩
    let j : I := ⟨i,hi⟩
    obtain ⟨p,hp⟩ := colors e (g j) true
    obtain ⟨q,hq⟩ := colors e (g j) false
    refine ⟨p.val,by rw [len j]; exact p.isLt,q.val,by rw [len j]; exact q.isLt,?_⟩
    change (A (u (j,p)) != (l (j,p) % 2 == 1)) ≠ (A (u (j,q)) != (l (j,q) % 2 == 1))
    rw [val,val,force (j,p) true hp,force (j,q) false hq]
    decide

end PEqualNP.Outside.L_lib_27742

open PEqualNP.Outside.L_lib_27742 in
theorem PEqualNP.Outside.L_lib_27742 : (¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [18, 24, 26], [18, 28, 8], [30, 20, 26], [32, 34, 36], [22, 38, 34], [30, 0, 8], [32, 4, 6], [32, 40, 24], [22, 26, 4], [30, 6, 14], [22, 8, 16], [34, 4, 24], [42, 44, 4], [34, 46, 0], [20, 36, 14], [42, 26, 16], [24, 0, 48], [24, 12, 22], [38, 14, 32], [2, 8, 46], [2, 14, 50], [40, 46, 18], [28, 36, 44], [40, 10, 30], [46, 50, 30], [44, 8, 50], [46, 10, 36], [44, 48, 34], [44, 14, 10], [26, 8, 34], [36, 52, 8], [52, 12, 2], [48, 14, 4]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 39)) := by
  intro h
  obtain ⟨C,f,⟨⟨_,hu⟩,bad,_,onto⟩,sz⟩ := h base rfl
  exact noFold C f hu bad onto sz
