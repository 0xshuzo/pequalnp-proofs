import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26073_aux

open Finset Matrix

abbrev Rows (I : Type) (d : I → ℕ) := ∀ i, Fin (d i) → I → ℤ
abbrev Weights (I : Type) (d : I → ℕ) := ∀ i, Fin (d i) → ℤ

def build {I : Type} {d : I → ℕ} (r : Rows I d) (w : Weights I d) : Matrix I I ℤ :=
  fun i => ∑ p, w i p • r i p

def positive {I : Type} {d : I → ℕ} (w : Weights I d) := ∀ i p, 0 < w i p

def score {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
    (r : Rows I d) (e : ℤ) (w : Weights I d) := e * (build r w).det

theorem buildUpdate {I : Type} [DecidableEq I] {d : I → ℕ}
    (r : Rows I d) (w : Weights I d) (i : I) (u : Fin (d i) → ℤ) :
    build r (Function.update w i u) = (build r w).updateRow i (∑ p, u p • r i p) := by
  funext j c
  change build r (Function.update w i u) j c =
    (Function.update (build r w) i (∑ p, u p • r i p) j) c
  unfold build
  by_cases h : j=i
  · subst j
    rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne h]

theorem scoreLinear {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
    (r : Rows I d) (e : ℤ) (w : Weights I d) (i : I) (u v : Fin (d i) → ℤ) (a b : ℤ) :
    score r e (Function.update w i (fun p => a*u p+b*v p)) =
      a * score r e (Function.update w i u) + b * score r e (Function.update w i v) := by
  have he : (∑ p, (a*u p+b*v p) • r i p) =
      a • (∑ p, u p • r i p) + b • (∑ p, v p • r i p) := by
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  unfold score
  rw [buildUpdate r w i, he, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.det_updateRow_smul, buildUpdate r w i, buildUpdate r w i]
  ring

def blend {I : Type} [DecidableEq I] {d : I → ℕ}
    (s : Finset I) (w u : Weights I d) : Weights I d :=
  fun i => if i∈s then u i else w i

theorem blendUpdate {I : Type} [DecidableEq I] {d : I → ℕ}
    (s : Finset I) (w u : Weights I d) (i : I) :
    blend (insert i s) w u = Function.update (blend s w u) i (u i) := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [blend]
  · simp [blend,hj]

theorem blendPos {I : Type} [DecidableEq I] {d : I → ℕ}
    (s : Finset I) {w u : Weights I d} (hw : positive w) (hu : positive u) :
    positive (blend s w u) := by
  intro i p
  unfold blend
  split <;> first | exact hw i p | exact hu i p

theorem updatePos {I : Type} [DecidableEq I] {d : I → ℕ}
    {w : Weights I d} {i : I} {u : Fin (d i) → ℤ}
    (hw : positive w) (hu : ∀ p,0<u p) :
    positive (Function.update w i u) := by
  intro j p
  by_cases hj : j=i
  · subst j
    simpa using hu p
  · rw [Function.update_of_ne hj]
    exact hw j p

theorem oneSign {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
    (r : Rows I d) (e : ℤ) (h : ∀ w, positive w → score r e w ≠ 0)
    {w u : Weights I d} (hw : positive w) (hu : positive u) (hroot : 0 < score r e w) :
    0 < score r e u := by
  have H (s : Finset I) : 0 < score r e (blend s w u) := by
    induction s using Finset.induction_on with
    | empty =>
      have hE : blend (∅ : Finset I) w u=w := funext (fun i => by simp [blend])
      rwa [hE]
    | @insert i s his ih =>
      let a := score r e (blend s w u)
      let b := score r e (blend (insert i s) w u)
      by_contra! hn
      have hb : b<0 := lt_of_le_of_ne hn (h _ (blendPos _ hw hu))
      have ha : 0<a := ih
      let v := Function.update (blend s w u) i (fun p => a*u i p+(-b)*(blend s w u) i p)
      have hv : positive v := updatePos (blendPos s hw hu) (fun p => by
        exact add_pos (mul_pos ha (hu i p)) (mul_pos (neg_pos.mpr hb) (blendPos s hw hu i p)))
      have eq : score r e v=0 := by
        unfold v
        rw [scoreLinear,← blendUpdate,Function.update_eq_self]
        change a*b+(-b)*a=0
        ring
      exact h v hv eq
  have hE : blend (univ : Finset I) w u=u := funext (fun i => by simp [blend])
  simpa only [hE] using H univ

theorem extendNeg {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
    (r : Rows I d) (e : ℤ) {w : Weights I d} (hw : ∀ i p, 0 ≤ w i p)
    (hneg : score r e w < 0) : ∃ u, positive u ∧ score r e u < 0 := by
  have H (s : Finset I) : ∃ u : Weights I d, (∀ i p,0≤u i p) ∧
      (∀ i∈s, ∀ p,0<u i p) ∧ score r e u < 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨w,hw,by simp,hneg⟩
    | @insert i s hi ih =>
      obtain ⟨u,hU,hS,hD⟩ := ih
      let a := score r e (Function.update u i (fun _ => 1))
      let N : ℤ := |a|+1
      let v := Function.update u i (fun p => N*u i p+1)
      have hn : 0<N := by have := abs_nonneg a; dsimp [N]; omega
      have vp (p : Fin (d i)) : 0<N*u i p+1 := by
        have := mul_nonneg hn.le (hU i p)
        omega
      refine ⟨v,?_,?_,?_⟩
      · intro j p
        by_cases h : j=i
        · subst j
          simpa [v] using (vp p).le
        · simpa [v,Function.update_of_ne h] using hU j p
      · intro j hj p
        by_cases h : j=i
        · subst j
          simpa [v] using vp p
        · simpa [v,Function.update_of_ne h] using hS j ((mem_insert.mp hj).resolve_left h) p
      · unfold v
        have eq := scoreLinear r e u i (u i) (fun _ => 1) N 1
        rw [Function.update_eq_self] at eq
        simp only [one_mul] at eq
        rw [eq]
        change N*score r e u+a<0
        have hh := mul_le_mul_of_nonneg_left (show score r e u≤-1 by omega) hn.le
        have hg := le_abs_self a
        dsimp [N] at *
        omega
  obtain ⟨u,_,hu,hf⟩ := H univ
  exact ⟨u,fun i p => hu i (mem_univ i) p,hf⟩

theorem expansion {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
    (r : Rows I d) (w : Weights I d) :
    (build r w).det = ∑ s : (∀ i, Fin (d i)), (∏ i, w i (s i)) * Matrix.det (fun i => r i (s i)) := by
  classical
  let f := (Matrix.detRowAlternating : (I → ℤ) [⋀^I]→ₗ[ℤ] ℤ).toMultilinearMap
  change f (fun i => ∑ p, w i p • r i p) = _
  rw [f.map_sum]
  apply sum_congr rfl
  intro s _
  exact f.map_smul_univ (fun i => w i (s i)) (fun i => r i (s i))

theorem oriented {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
    (r : Rows I d) (hn : ∀ w : Weights I d, positive w → (build r w).det ≠ 0) :
    ∃ e : ℤ, e≠0 ∧ (∀ s : (∀ i, Fin (d i)), 0≤e*Matrix.det (fun i => r i (s i))) ∧
      ∃ s : (∀ i, Fin (d i)), 0<e*Matrix.det (fun i => r i (s i)) := by
  classical
  let w : Weights I d := fun _ _ => 1
  have hw : positive w := by intro i p; decide
  let e : ℤ := if 0<(build r w).det then 1 else -1
  have he : e≠0 := by dsimp [e]; split <;> decide
  have hz : ∀ u, positive u → score r e u ≠ 0 := fun u hu => mul_ne_zero he (hn u hu)
  have hd : 0<score r e w := by
    unfold score e
    split_ifs with h <;> simp_all
    exact lt_of_le_of_ne h (hn w hw)
  refine ⟨e,he,?_,?_⟩
  · intro s
    let u : Weights I d := fun i p => if p=s i then 1 else 0
    have hu : ∀ i p,0≤u i p := by intro i p; dsimp [u]; split <;> decide
    have eq : build r u = (fun i => r i (s i)) := by
      funext i
      simp [build,u,ite_smul]
    by_contra! hh
    have hneg : score r e u<0 := by simpa [score,eq] using hh
    obtain ⟨v,hv,hv'⟩ := extendNeg r e hu hneg
    exact (not_lt_of_gt (oneSign r e hz hw hv hd)) hv'
  · by_contra! h
    have e0 : e*(build r w).det = ∑ s : (∀ i, Fin (d i)), e*Matrix.det (fun i => r i (s i)) := by
      rw [expansion, mul_sum]
      simp [w]
    unfold score at hd
    rw [e0] at hd
    exact not_lt_of_ge (sum_nonpos (fun s _ => h s)) hd

abbrev I (n : ℕ) := Fin (n+1)

def core {n : ℕ} (v a : Fin n) (k : ℤ) (j : I n) : ℤ :=
  if j=Fin.last n then (if a=v then k else 0) else (if a.castSucc=j then 1 else 0)

def pureM {n : ℕ} (v : Fin n) (s : I n → Fin n) (k : I n → ℤ) : Matrix (I n) (I n) ℤ :=
  fun i => core v (s i) (k i)

def baseM {n : ℕ} (s : I n → Fin n) : Matrix (I n) (I n) ℤ :=
  fun i j => if (s i).castSucc=j then 1 else 0

def masked {n : ℕ} (v : Fin n) (s : I n→Fin n) (k : I n→ℤ) : I n→ℤ :=
  fun i => if s i=v then k i else 0

theorem pureCol {n : ℕ} (v : Fin n) (s : I n → Fin n) (k : I n→ℤ) :
    pureM v s k = (baseM s).updateCol (Fin.last n) (masked v s k) := by
  funext i j
  by_cases h : j=Fin.last n
  · subst j
    simp [pureM,core,Matrix.updateCol,Function.update_self,masked]
  · simp [pureM,core,Matrix.updateCol,h,baseM]

theorem pureAgree {n : ℕ} {v : Fin n} {s : I n→Fin n} {a b : I n→ℤ}
    (h : ∀ i, s i=v → a i=b i) : pureM v s a=pureM v s b := by
  simp only [pureCol]
  have e : masked v s a=masked v s b := by
    funext i
    by_cases h' : s i=v <;> simp [masked,h',h i]
  rw [e]

theorem pureAdd {n : ℕ} (v : Fin n) (s : I n→Fin n) (a b : I n→ℤ) :
    (pureM v s (a+b)).det = (pureM v s a).det+(pureM v s b).det := by
  have e : masked v s (a+b) = masked v s a + masked v s b := by
    funext i
    by_cases h : s i=v <;> simp [masked,h]
  simp only [pureCol,e,Matrix.det_updateCol_add]

theorem pureScale {n : ℕ} (v : Fin n) (s : I n→Fin n) (a : ℤ) (b : I n→ℤ) :
    (pureM v s (a • b)).det = a*(pureM v s b).det := by
  have e : masked v s (a • b) = a • masked v s b := by
    funext i
    by_cases h : s i=v <;> simp [masked,h]
  simp only [pureCol,e,Matrix.det_updateCol_smul]

theorem pureConst {n : ℕ} (v : Fin n) (s : I n→Fin n) (a : ℤ) :
    (pureM v s (fun _ => a)).det=0 := by
  have e : masked v s (fun _ => a) = a • fun i => baseM s i v.castSucc := by
    funext i
    by_cases h : s i=v <;> simp [masked,baseM,h]
  rw [pureCol,e,Matrix.det_updateCol_smul,Matrix.det_updateCol_eq_zero (Fin.castSucc_ne_last v),mul_zero]

theorem fibers {n : ℕ} (s : I n→Fin n) (hs : Function.Surjective s) (v : Fin n) :
    ((univ.filter fun i => s i=v).card=1) ∨ ((univ.filter fun i => s i=v).card=2) := by
  let g (j : Fin n) := (univ.filter fun i => s i=j).card
  have H : ∑ j, g j = n+1 := by
    unfold g
    simpa using Finset.sum_card_fiberwise_eq_card_filter
      (univ : Finset (I n)) (univ : Finset (Fin n)) s
  have pos (i : Fin n) : 1≤g i := by
    obtain ⟨p,hp⟩ := hs i
    exact Finset.card_pos.mpr ⟨p,by simp [hp]⟩
  have H2 : n-1 ≤ ∑ j ∈ (univ : Finset (Fin n)).erase v, g j := by
    calc
      _ = ∑ _ ∈ (univ : Finset (Fin n)).erase v, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x _ => pos x)
  have e := Finset.sum_erase_add (univ : Finset (Fin n)) g (mem_univ v)
  rw [H] at e
  have hN := v.isLt
  have hV := pos v
  change g v=1 ∨ g v=2
  omega

theorem factor {n : ℕ} (v : Fin n) (s : I n → Fin n) :
    ∃ i j : I n, ∃ a : ℤ, ∀ k : I n→ℤ, (pureM v s k).det = a*(k j-k i) := by
  by_cases hs : Function.Surjective s
  · rcases fibers s hs v with h | h
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
      refine ⟨i,i,0,fun k => ?_⟩
      have eq : pureM v s k = pureM v s (fun _ => k i) := by
        apply pureAgree
        intro t ht
        have ht' : t ∈ univ.filter (fun l => s l=v) := by simp [ht]
        rw [hi,mem_singleton] at ht'
        rw [ht']
      rw [eq,pureConst,zero_mul]
    · obtain ⟨i,j,hij,hij'⟩ := Finset.card_eq_two.mp h
      let b (x : I n) : ℤ := if x=j then 1 else 0
      refine ⟨i,j,(pureM v s b).det,fun k => ?_⟩
      have hEq : pureM v s k =
          pureM v s ((fun _ => k i) + (k j-k i) • b) := by
        apply pureAgree
        intro t ht
        have ht' : t∈univ.filter (fun l => s l=v) := by simp [ht]
        rw [hij',mem_insert,mem_singleton] at ht'
        rcases ht' with e | e
        · subst t
          simp [b,hij]
        · subst t
          simp [b]
      rw [hEq,pureAdd,pureConst,zero_add,pureScale,mul_comm]
  · obtain ⟨j,hj⟩ := not_forall.mp hs
    refine ⟨0,0,0,fun k => ?_⟩
    rw [zero_mul]
    apply Matrix.det_eq_zero_of_column_eq_zero j.castSucc
    intro i
    have hne := Fin.castSucc_ne_last j
    have hne' : (s i).castSucc≠j.castSucc := fun h => hj ⟨i,Fin.ext (congrArg (fun z : I n => z.val) h)⟩
    simp [pureM,core,hne,hne']

def rows {n : ℕ} {d : I n → ℕ} (v : Fin n)
    (s : ∀ i, Fin (d i) → Fin n) (sg : Weights (I n) d) (k : I n→ℤ) : Rows (I n) d :=
  fun i p => sg i p • core v (s i p) (k i)

theorem rowFactor {n : ℕ} {d : I n → ℕ} (v : Fin n)
    (s : ∀ i, Fin (d i) → Fin n) (sg : Weights (I n) d) (t : ∀ i, Fin (d i)) :
    ∃ i j : I n, ∃ a : ℤ, ∀ k : I n→ℤ,
      Matrix.det (fun i => rows v s sg k i (t i)) = a*(k j-k i) := by
  obtain ⟨i,j,a,ha⟩ := factor v (fun i => s i (t i))
  refine ⟨i,j,(∏ i, sg i (t i))*a,fun k => ?_⟩
  have eq := (Matrix.detRowAlternating : (I n → ℤ) [⋀^I n]→ₗ[ℤ] ℤ).map_smul_univ
    (fun i => sg i (t i)) (pureM v (fun i => s i (t i)) k)
  change Matrix.det (fun i => rows v s sg k i (t i)) =
    (∏ i,sg i (t i)) * (pureM v (fun i => s i (t i)) k).det at eq
  rw [eq,ha,mul_assoc]

theorem thresholdMonotone (lo : ℤ) : Monotone (fun a : ℤ => if lo<a then (1:ℤ) else 0) := by
  intro x y h
  change (if lo<x then (1:ℤ) else 0) ≤ (if lo<y then (1:ℤ) else 0)
  split_ifs <;> omega

theorem keepNonneg {e a x y : ℤ} {f : ℤ→ℤ} (hM : Monotone f) (hh : 0≤e*(a*(y-x))) :
    0≤e*(a*(f y-f x)) := by
  repeat' rw [← mul_assoc] at hh ⊢
  rcases lt_trichotomy x y with h | rfl | h
  · have h₁ : 0≤e*a := nonneg_of_mul_nonneg_left hh (sub_pos.mpr h)
    exact mul_nonneg h₁ (sub_nonneg.mpr (hM h.le))
  · simp
  · have h₁ : e*a≤0 := nonpos_of_mul_nonneg_left hh (sub_neg.mpr h)
    exact mul_nonneg_of_nonpos_of_nonpos h₁ (sub_nonpos.mpr (hM h.le))

theorem keepPos {e a x y : ℤ} (hh : 0<e*(a*(y-x))) :
    let f : ℤ→ℤ := fun t => if min x y<t then 1 else 0
    0<e*(a*(f y-f x)) := by
  dsimp only
  repeat' rw [← mul_assoc] at hh ⊢
  rcases lt_trichotomy x y with h|rfl|h
  · have hp : 0<e*a := pos_of_mul_pos_left hh (sub_nonneg.mpr h.le)
    simpa [min_eq_left h.le,h] using hp
  · simp at hh
  · have hp : e*a<0 := neg_of_mul_pos_left hh (sub_nonpos.mpr h.le)
    simpa [min_eq_right h.le,h] using hp

theorem chooseBinary {n : ℕ} {d : I n→ℕ} (v : Fin n)
    (s : ∀ i, Fin (d i)→Fin n) (sg : Weights (I n) d) (lam : I n→ℤ)
    (h : ∀ w : Weights (I n) d, positive w → (build (rows v s sg lam) w).det≠0) :
    ∃ K : I n→Bool, ∀ w : Weights (I n) d, positive w →
      (build (rows v s sg (fun i => if K i then 1 else 0)) w).det≠0 := by
  classical
  obtain ⟨e,he,hn,t₀,ht⟩ := oriented (rows v s sg lam) h
  obtain ⟨i,j,a,ha⟩ := rowFactor v s sg t₀
  let lo := min (lam i) (lam j)
  let F (t : ℤ) : ℤ := if lo<t then 1 else 0
  let K (k : I n) : Bool := decide (lo < lam k)
  have FK : (fun k => if K k then (1:ℤ) else 0) = fun k => F (lam k) := by
    funext k
    simp [K,F]
  refine ⟨K,fun w hw => ?_⟩
  rw [FK]
  have h₁ (t : ∀ i, Fin (d i)) : 0 ≤ e * Matrix.det (fun i => rows v s sg (fun i => F (lam i)) i (t i)) := by
    obtain ⟨x,y,b,hb⟩ := rowFactor v s sg t
    have hh := hn t
    rw [hb] at hh ⊢
    exact keepNonneg (thresholdMonotone lo) hh
  have h₂ : 0<e*Matrix.det (fun i => rows v s sg (fun i => F (lam i)) i (t₀ i)) := by
    rw [ha] at ht ⊢
    exact keepPos ht
  have hp (t : ∀ i, Fin (d i)) : 0 < ∏ i, w i (t i) := Finset.prod_pos (fun i _ => hw i (t i))
  have hdet : 0 < e * (build (rows v s sg (fun i => F (lam i))) w).det := by
    rw [expansion,mul_sum]
    simp_rw [show ∀ c q : ℤ, e*(c*q)=c*(e*q) by intros; ring]
    exact sum_pos' (fun t _ => mul_nonneg (hp t).le (h₁ t)) ⟨t₀,mem_univ _,mul_pos (hp t₀) h₂⟩
  intro hz
  rw [hz,mul_zero] at hdet
  omega

theorem coreRead {n : ℕ} (v a : Fin n) (k : ℤ) (x : I n→ℤ) :
    (∑ j : I n, core v a k j * x j) = x a.castSucc + (if a=v then k*x (Fin.last n) else 0) := by
  rw [Fin.sum_univ_castSucc]
  simp [core,Fin.castSucc_ne_last,Fin.castSucc_inj,ite_mul]

theorem buildRead {n : ℕ} {d : I n→ℕ} (v : Fin n)
    (s : ∀ i, Fin (d i)→Fin n) (sg : Weights (I n) d) (k : I n→ℤ)
    (w : Weights (I n) d) (x : I n→ℤ) (i : I n) :
    ((build (rows v s sg k) w) *ᵥ x) i =
      ∑ p, w i p * sg i p * (x (s i p).castSucc + (if s i p=v then k i*x (Fin.last n) else 0)) := by
  simp only [Matrix.mulVec,dotProduct,build,rows,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  simp_rw [mul_assoc]
  rw [← mul_sum, ← mul_sum,coreRead]

def len (C : List (List ℕ)) (c : ℕ) := (C.getD c []).length
def lit (C : List (List ℕ)) (c p : ℕ) := (C.getD c []).getD p 0
def sign (C : List (List ℕ)) (c p : ℕ) : ℤ := if lit C c p%2=0 then 1 else -1

def rowX (C : List (List ℕ)) (v : ℕ) (k : ℕ→ℤ)
    (w : ℕ→ℕ→ℤ) (y : ℕ→ℤ) (z : ℤ) (c : ℕ) :=
  ∑ p ∈ Finset.range (len C c), w c p * sign C c p *
    (y (lit C c p/2) + (if lit C c p/2=v then k c*z else 0))

def Reg (C : List (List ℕ)) (n v : ℕ) (k : ℕ→ℤ) :=
  ∀ (w : ℕ→ℕ→ℤ) (y : ℕ→ℤ) (z : ℤ), (∀ c<C.length, ∀ p<len C c, 0<w c p) →
    (∀ c<C.length, rowX C v k w y z c=0) →
    (z=0 ∧ ∀ u<n, y u=0)

def Locations (C : List (List ℕ)) (n : ℕ) :=
  ∀ c<C.length, ∀ p<len C c, lit C c p/2<n

theorem vBound {C : List (List ℕ)} {n v : ℕ} {k : ℕ→ℤ}
    (h : Locations C n) (hd : Reg C n v k) : v<n := by
  by_contra! hv
  have zero : ∀ c<C.length, rowX C v k (fun _ _ => 1) (fun _ => 0) 1 c=0 := by
    intro c hc
    unfold rowX
    apply sum_eq_zero
    intro p hp
    have hlt := h c hc p (mem_range.mp hp)
    have hne : lit C c p/2≠v := by omega
    simp [hne]
  exact (by decide : (1:ℤ)≠0) (hd (fun _ _ => 1) (fun _ => 0) 1 (fun _ _ _ _ => by decide) zero).1

abbrev W (C : List (List ℕ)) (n : ℕ) := Weights (I n) (fun c => len C c.val)

def vars {C : List (List ℕ)} {n : ℕ} (h : Locations C n) (hL : C.length=n+1)
    (i : I n) (p : Fin (len C i.val)) : Fin n :=
  ⟨lit C i.val p.val/2, h i.val (hL.symm ▸ i.isLt) p.val p.isLt⟩

def natWeight {C : List (List ℕ)} {n : ℕ} (a : W C n) (c p : ℕ) : ℤ :=
  if hc : c<n+1 then
    if hp : p<len C c then a ⟨c,hc⟩ ⟨p,hp⟩ else 1
  else 1

def finWeight {C : List (List ℕ)} {n : ℕ} (a : ℕ→ℕ→ℤ) : W C n :=
  fun c p => a c.val p.val

theorem finExt {C : List (List ℕ)} {n : ℕ} (a : W C n) : finWeight (natWeight a) = a := by
  funext c p
  simp [finWeight,natWeight,c.isLt,p.isLt]

def actual {C : List (List ℕ)} {n : ℕ} (h : Locations C n) (hL : C.length=n+1)
    (v : Fin n) (k : ℕ→ℤ) : Rows (I n) (fun c => len C c.val) :=
  rows v (vars h hL) (fun c p => sign C c.val p.val) (fun c => k c.val)

theorem readActual {C : List (List ℕ)} {n : ℕ} (h : Locations C n) (hL : C.length=n+1)
    (v : Fin n) (k : ℕ→ℤ) (w : ℕ→ℕ→ℤ) (x : I n→ℤ) (y : ℕ→ℤ) (z : ℤ)
    (hy : ∀ j : Fin n, x j.castSucc=y j.val) (hz : x (Fin.last n)=z) (c : I n) :
    (build (actual h hL v k) (finWeight w) *ᵥ x) c = rowX C v.val k w y z c.val := by
  unfold actual rowX
  rw [buildRead]
  simp only [finWeight,hy,hz]
  have hf (p : Fin (len C c.val)) : vars h hL c p=v ↔ lit C c.val p.val/2=v.val :=
    Fin.ext_iff
  simp_rw [hf]
  rw [Finset.sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro p hp
  simp only [dite_eq_left (mem_range.mp hp),vars]

theorem regDet {C : List (List ℕ)} {n : ℕ} (h : Locations C n) (hL : C.length=n+1)
    (v : Fin n) (k : ℕ→ℤ) :
    Reg C n v.val k ↔ ∀ w : W C n, positive w → (build (actual h hL v k) w).det≠0 := by
  constructor
  · intro hg w hw hd
    obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    let y (u : ℕ) : ℤ := if hu : u<n then x (Fin.castSucc ⟨u,hu⟩) else 0
    have hy (j : Fin n) : x j.castSucc = y j.val := by
      rcases j with ⟨j,hj⟩
      simp only [y,dite_eq_left hj]
    let z := x (Fin.last n)
    have hp : ∀ c<C.length, ∀ p<len C c, 0<natWeight w c p := by
      intro c hc p hp
      have hc' : c<n+1 := hL ▸ hc
      simpa [natWeight,hc',hp] using hw ⟨c,hc'⟩ ⟨p,hp⟩
    have hrow : ∀ c<C.length, rowX C v.val k (natWeight w) y z c=0 := by
      intro c hc
      let i : I n := ⟨c,hL ▸ hc⟩
      have hh := readActual h hL v k (natWeight w) x y z hy rfl i
      rw [finExt,he] at hh
      exact hh.symm
    obtain ⟨hz,hY⟩ := hg (natWeight w) y z hp hrow
    apply hx
    funext a
    refine Fin.lastCases hz (fun i => ?_) a
    exact (hy i).trans (hY i.val i.isLt)
  · intro hg w y z hw he
    let x : I n→ℤ := Fin.lastCases z (fun i => y i.val)
    have hy (i : Fin n) : x i.castSucc=y i.val := Fin.lastCases_castSucc ..
    have hz : x (Fin.last n)=z := Fin.lastCases_last ..
    have hP : positive (finWeight (C:=C) (n:=n) w) :=
      fun c p => hw c.val (hL.symm ▸ c.isLt) p.val p.isLt
    have eq : build (actual h hL v k) (finWeight w) *ᵥ x=0 := by
      funext c
      exact (readActual h hL v k w x y z hy hz c).trans (he c.val (hL.symm ▸ c.isLt))
    have hZ : x=0 :=
      Matrix.eq_zero_of_mulVec_eq_zero (hg _ hP) eq
    refine ⟨?_,fun u hu => ?_⟩
    · rw [← hz,hZ]
      rfl
    · rw [← hy ⟨u,hu⟩,hZ]
      rfl

theorem result (C : List (List ℕ)) (n v : ℕ) (lam : ℕ→ℤ)
    (hl : Locations C n) (hm : C.length=n+1) (h : Reg C n v lam) :
    ∃ K : ℕ→Bool, Reg C n v (fun c => if K c then 1 else 0) := by
  let u : Fin n := ⟨v,vBound hl h⟩
  have hdet := (regDet hl hm u lam).mp h
  obtain ⟨K,hK⟩ := chooseBinary u (vars hl hm) (fun i p => sign C i.val p.val) (fun i => lam i.val) hdet
  let KN (c : ℕ) : Bool := if hc : c<n+1 then K ⟨c,hc⟩ else false
  refine ⟨KN,(regDet hl hm u _).mpr ?_⟩
  have hh : (fun i : I n => if KN i.val then (1:ℤ) else 0) =
      (fun i : I n => if K i then (1:ℤ) else 0) := by
    funext i
    rcases i with ⟨i,hi⟩
    simp only [KN,dite_eq_left hi]
  simp only [actual,hh]
  exact hK

end PEqualNP.Outside.L_lib_26073_aux

theorem PEqualNP.Outside.L_lib_26073 :
    ∀ (Cl : List (List ℕ)) (n v : ℕ) (lam : ℕ → ℤ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let rowx : (ℕ → ℤ) → (ℕ → ℕ → ℤ) → (ℕ → ℤ) → ℤ → ℕ → ℤ := fun k w y z c =>
    ∑ p ∈ Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) *
      (y (lit c p / 2) + (if lit c p / 2 = v then k c * z else 0))
  let reg : (ℕ → ℤ) → Prop := fun k =>
    ∀ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ) (z : ℤ), (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → 0 < w c p) →
      (∀ c : ℕ, c < m → rowx k w y z c = 0) → (z = 0 ∧ ∀ u : ℕ, u < n → y u = 0)
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → lit c p / 2 < n) →
  m = n + 1 →
  reg lam →
  ∃ K : ℕ → Bool, reg (fun c => if K c then (1 : ℤ) else 0) := by
  exact PEqualNP.Outside.L_lib_26073_aux.result
