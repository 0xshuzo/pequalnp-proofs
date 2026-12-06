import PEqualNP.Defs
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Data.Int.ModEq

namespace PEqualNP.Outside.L_lib_2297

private lemma wrapsum (m : Nat) (hm : 0 < m) (f : Nat → Int) :
    (∑ i ∈ Finset.range m, (f ((i+1)%m) - f i)) = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Finset.sum_range_succ]
  have eq := Finset.sum_congr (s₁ := Finset.range k) rfl
    (f := fun i => f ((i+1)%(k+1)) - f i)
    (g := fun i => f (i+1) - f i) (fun i hi => by
      have := Finset.mem_range.mp hi
      rw [Nat.mod_eq_of_lt (by omega : i+1 < k+1)])
  rw [eq, Finset.sum_range_sub, Nat.mod_self]
  omega

private abbrev property (p D : Nat) (b : Int) :=
  ∀ n : Nat, ∀ E : Fin n → Fin n → Prop, ∀ old c : Fin n → Fin n → Int,
    ∀ A : Fin n → Finset (Fin p), (∀ u, (A u).Nonempty) →
    (∑ u, (p - (A u).card)) ≤ D →
    (∀ u v, E u v → c u v ≤ old u v) →
    (∀ m : Nat, 0 < m → ∀ v : Nat → Fin n,
      (∀ i < m, ∀ j < m, v i = v j → i = j) →
      (∀ i < m, E (v i) (v ((i+1) % m))) →
      (∃ i < m, c (v i) (v ((i+1) % m)) < old (v i) (v ((i+1) % m))) →
      b ≤ ∑ i ∈ Finset.range m, c (v i) (v ((i+1) % m))) →
    let fits := fun (w : Fin n → Fin n → Int) => ∃ t : Fin n → Int,
      (∀ u, ∃ r ∈ A u, t u % (p : Int) = (r.val : Int)) ∧
      ∀ u v, E u v → t v - t u ≤ w u v
    (fits old ↔ fits c)

private lemma nonneg {p D : Nat} (hp : 2 ≤ p) {b : Int} (h : property p D b) : 0 ≤ b := by
  classical
  by_contra! hb
  let z : Fin p := ⟨0, by omega⟩
  have H := h 1 (fun _ _ => True) (fun _ _ => 0) (fun _ _ => -1)
    (fun _ => Finset.univ) (fun _ => ⟨z, by simp⟩) (by simp) (by simp)
    (by
      intro m hm v hinj he ht
      have : m = 1 := by
        by_contra! hn
        have := hinj 0 hm 1 (by omega) (Subsingleton.elim _ _)
        omega
      subst m
      simpa using (show b ≤ -1 by omega))
  obtain ⟨t, _, ht⟩ := H.mp ⟨fun _ => 0, fun _ => ⟨z, by simp, by simp [z]⟩, by simp⟩
  simpa using ht 0 0 trivial

private lemma sharp {p D : Nat} (hp : 2 ≤ p) {b : Int} (h : property p D b) :
    (D : Int) - p + 1 ≤ b := by
  classical
  have hb := nonneg hp h
  by_contra! bad
  let k := D - p + 1
  have hk : (k : Int) = D - (p : Int) + 1 := by dsimp [k]; omega
  let a : Fin p := ⟨0, by omega⟩
  let s : Fin p := ⟨1, by omega⟩
  let A (u : Fin (k+1)) := if u = 0 then {a} else Finset.univ.erase s
  let E (u v : Fin (k+1)) := v.val = u.val+1 ∨ (u.val = k ∧ v = 0)
  let c (u v : Fin (k+1)) : Int := if v = 0 then -1 else 1
  let old (u v : Fin (k+1)) : Int := if v = 0 then 0 else 1
  have ha (u) : a ∈ A u := by by_cases e : u = 0 <;> simp [A, a, s, e]
  have H := h (k+1) E old c A (fun u => ⟨a, ha u⟩) (by
    rw [Fin.sum_univ_succ]
    simp [A, Finset.card_erase_of_mem, k, show p - (p-1) = 1 by omega]
    omega) (by intro u v _; simp only [c, old]; split <;> decide)
    (by
      intro m hm v hinj he ht
      obtain ⟨j,hj,hs⟩ := ht
      have hz : v ((j+1)%m) = 0 := by
        by_contra hh
        simp [c,old,hh] at hs
      let d (i : Nat) : Int := ((v ((i+1)%m)).val : Int) - (v i).val
      have hc (i) (hi : i < m) :
          d i + (if i = j then b else 0) ≤ c (v i) (v ((i+1)%m)) := by
        rcases he i hi with hh | ⟨hu,hv⟩
        · have hn : v ((i+1)%m) ≠ 0 := by intro e; rw [e] at hh; simp at hh
          have hn' : i ≠ j := by rintro rfl; contradiction
          simp [c,hn,hn',d,hh]
        · simp only [c,hv,ite_true,d,Fin.val_zero,Nat.cast_zero,hu]
          split <;> omega
      have hh := Finset.sum_le_sum (s := Finset.range m) (fun i hi => hc i (Finset.mem_range.mp hi))
      rw [Finset.sum_add_distrib, show (∑ i ∈ Finset.range m, d i) = 0 from
        wrapsum m hm (fun i => (v i).val)] at hh
      simpa [Finset.mem_range.mpr hj] using hh)
  obtain ⟨t,hl,he⟩ := H.mp ⟨fun _ => 0, fun u => ⟨a, ha u, by simp [a]⟩,
    by intro u v _; simp [old]; split <;> decide⟩
  have hz : t 0 % (p : Int) = 0 := by
    obtain ⟨r,hr,eq⟩ := hl 0
    simp [A] at hr
    simpa [hr,a] using eq
  have hi (i : Nat) (hi : i < k+1) : t ⟨i,hi⟩ ≤ t 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      let u : Fin (k+1) := ⟨i,by omega⟩
      let v : Fin (k+1) := ⟨i+1,hi⟩
      have hn : v ≠ 0 := by simp [v,Fin.ext_iff]
      have e := he u v (Or.inl rfl)
      simp [c,hn] at e
      have hu : t u ≤ t 0 := ih (by omega)
      change t v ≤ t 0
      by_contra! hh
      have eq : t v = t 0 + 1 := by omega
      obtain ⟨r,hr,er⟩ := hl v
      have ne : r ≠ s := by simpa [A,hn] using hr
      rw [eq,Int.add_emod,hz] at er
      have one : (1 : Int) % p = 1 := Int.emod_eq_of_lt (by decide) (by omega)
      simp [one] at er
      apply ne
      apply Fin.ext
      dsimp [s]
      omega
  have hf := he (Fin.last k) 0 (Or.inr ⟨rfl,rfl⟩)
  have hh : t (Fin.last k) ≤ t 0 := hi k (by omega)
  simp [c] at hf
  omega

private def walk {X T : Type*} (src dst : T → X) : X → List T → X → Prop
  | x, [], y => x = y
  | x, e :: es, y => x = src e ∧ walk src dst (dst e) es y

private lemma joinWalk {X T : Type*} {s d : T → X} {x y : X} {l r : List T} :
    walk s d x (l ++ r) y ↔ ∃ z, walk s d x l z ∧ walk s d z r y := by
  induction l generalizing x with
  | nil => simp [walk]
  | cons e l ih =>
    simp only [List.cons_append,walk,ih]
    constructor
    · rintro ⟨hx,z,h₁,h₂⟩
      exact ⟨z,⟨hx,h₁⟩,h₂⟩
    · rintro ⟨z,⟨hx,h₁⟩,h₂⟩
      exact ⟨hx,z,h₁,h₂⟩

private lemma repeatSrc {X T : Type*} (s : T → X) (l : List T)
    (h : ¬ (l.map s).Nodup) :
    ∃ a e c f b, l = a ++ e :: (c ++ f :: b) ∧ s e = s f := by
  classical
  induction l with
  | nil => simp at h
  | cons e l ih =>
    by_cases hm : s e ∈ l.map s
    · obtain ⟨f,hf,eq⟩ := List.mem_map.mp hm
      obtain ⟨c,b,rfl⟩ := List.append_of_mem hf
      exact ⟨[],e,c,f,b,rfl,eq.symm⟩
    · obtain ⟨a,g,c,f,b,eq,hs⟩ := ih (by simpa [hm] using h)
      exact ⟨e::a,g,c,f,b,by simp [eq],hs⟩

private lemma walkInd {X T : Type*} {s d : T → X} (Q : X → List T → X → Prop)
    (base : ∀ x l y, walk s d x l y → (l.map s).Nodup → Q x l y)
    (ins : ∀ x a c r y z, Q x (a++r) y → Q z c z → Q x (a++c++r) y)
    (x l y) (w : walk s d x l y) : Q x l y := by
  classical
  by_cases hn : (l.map s).Nodup
  · exact base x l y w hn
  obtain ⟨a,e,c,f,b,eq,hs⟩ := repeatSrc s l hn
  subst l
  obtain ⟨z,wa,wz⟩ := joinWalk.mp w
  obtain ⟨he,wr⟩ := wz
  obtain ⟨v,wc,wf⟩ := joinWalk.mp wr
  have hv : v = s f := wf.1
  have vz : v = z := hv.trans (hs.symm.trans he.symm)
  rw [vz] at wc wf
  have h₁ := walkInd Q base ins x (a++f::b) y (joinWalk.mpr ⟨z,wa,wf⟩)
  have h₂ := walkInd Q base ins z (e::c) z ⟨he,wc⟩
  simpa using ins x a (e::c) (f::b) y z h₁ h₂
termination_by l.length
decreasing_by
  all_goals simp_all
  omega

private def cost {T : Type*} (w : T → Int) (l : List T) := (l.map w).sum

private lemma along {X T : Type*} {s d : T → X} {x y : X} {l : List T}
    (h : walk s d x l y) (t : X → Int) (w : T → Int)
    (he : ∀ e ∈ l, t (d e) - t (s e) ≤ w e) :
    t y - t x ≤ cost w l := by
  induction l generalizing x with
  | nil => change x = y at h; simp [h,cost]
  | cons e l ih =>
    obtain ⟨rfl,hw⟩ := h
    have h₁ := he e (by simp)
    have h₂ := ih hw (fun f hf => he f (by simp [hf]))
    simp only [cost,List.map_cons,List.sum_cons] at *
    omega

private lemma edgeAt {X T : Type*} {s d : T → X} {x y : X} {l : List T}
    (h : walk s d x l y) (i : Nat) (hi : i < l.length) :
    d l[i] = if hh : i+1 < l.length then s l[i+1] else y := by
  induction l generalizing x i with
  | nil => simp at hi
  | cons e l ih =>
    cases i with
    | zero => cases l with
              | nil => exact h.2
              | cons f l => exact h.2.1
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_lt_add_iff_right] using ih h.2 i hi'

private lemma asCycle {X T : Type*} {s d : T → X} {x : X} {l : List T}
    (w : walk s d x l x) (hn : (l.map s).Nodup) (hl : 0 < l.length) :
    ∃ v : Nat → X, (∀ i < l.length, ∀ j < l.length, v i = v j → i = j) ∧
      ∀ i (hi : i < l.length), s l[i] = v i ∧ d l[i] = v ((i+1)%l.length) := by
  let v (i : Nat) := if h : i < l.length then s l[i] else x
  refine ⟨v, ?_, ?_⟩
  · intro i hi j hj he
    have eq := (List.nodup_iff_injective_getElem.mp hn)
      (a₁ := (⟨i,by simpa using hi⟩ : Fin (l.map s).length))
      (a₂ := (⟨j,by simpa using hj⟩ : Fin (l.map s).length))
      (by simpa [v,hi,hj] using he)
    exact congrArg Fin.val eq
  · intro i hi
    refine ⟨by simp [v,hi], ?_⟩
    rw [edgeAt w]
    by_cases hh : i+1 < l.length
    · simp [hh,v,Nat.mod_eq_of_lt hh]
    · have eq : i+1 = l.length := by omega
      have hx : x = s l[0] := by cases l with
                                  | nil => simp at hl
                                  | cons _ _ => exact w.1
      simp [eq,v,hl,hx]

private lemma sumIndex {T : Type*} (l : List T) (w : T → Int) (f : Nat → Int)
    (hf : ∀ i (hi : i < l.length), f i = w l[i]) :
    (∑ i ∈ Finset.range l.length, f i) = cost w l := by
  induction l generalizing f with
  | nil => simp [cost]
  | cons e l ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    have eq := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by simpa))
    have h₀ := hf 0 (by simp)
    simp only [List.getElem_cons_zero] at h₀
    simp [eq,h₀,cost,add_comm]

private lemma closedBound {X T : Type*} {s d : T → X} (w : T → Int) (M : T → Prop)
    (b : Int)
    (simple : ∀ x l, walk s d x l x → (l.map s).Nodup →
      0 ≤ cost w l ∧ ((∃ e ∈ l, M e) → b ≤ cost w l))
    {x l} (h : walk s d x l x) :
    0 ≤ cost w l ∧ ((∃ e ∈ l, M e) → b ≤ cost w l) := by
  apply walkInd (s := s) (d := d)
    (fun x l y => x = y → 0 ≤ cost w l ∧ ((∃ e ∈ l, M e) → b ≤ cost w l))
    _ _ x l x h rfl
  · rintro x l _ hw hn rfl
    exact simple x l hw hn
  · intro x a c r y z h₁ h₂ eq
    obtain ⟨p₁,q₁⟩ := h₁ eq
    obtain ⟨p₂,q₂⟩ := h₂ rfl
    simp only [cost,List.map_append,List.sum_append] at *
    constructor
    · omega
    · rintro ⟨e,he,hm⟩
      simp only [List.mem_append] at he
      rcases he with (ha | hc) | hr
      · have := q₁ ⟨e,List.mem_append_left _ ha,hm⟩; omega
      · have := q₂ ⟨e,hc,hm⟩; omega
      · have := q₁ ⟨e,List.mem_append_right _ hr,hm⟩; omega

private lemma radius {X T : Type*} [Fintype X] [Fintype T]
    {s d : T → X} (w : T → Int) (hc : ∀ x l, walk s d x l x → 0 ≤ cost w l) :
    ∃ B : Int, ∀ x l y, walk s d x l y → B ≤ cost w l := by
  classical
  let K := ∑ e : T, |w e|
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have bound (l : List T) : -((l.length : Int) * K) ≤ cost w l := by
    induction l with
    | nil => simp [cost]
    | cons e l ih =>
      have hk : |w e| ≤ K := Finset.single_le_sum (f := fun i => |w i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ e)
      have he := neg_abs_le (w e)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,cost,
        List.map_cons,List.sum_cons] at *
      omega
  refine ⟨-((Fintype.card X : Int) * K),fun x l y hw => ?_⟩
  apply walkInd (s := s) (d := d) (fun x l y =>
    -((Fintype.card X : Int) * K) ≤ cost w l ∧ (x = y → 0 ≤ cost w l)) _ _ x l y hw |>.1
  · intro x l y h hn
    have len := hn.length_le_card
    simp only [List.length_map] at len
    exact ⟨le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast len) hK)) (bound l),
      fun eq => hc x l (eq ▸ h)⟩
  · intro x a c r y z hr hc'
    have := hc'.2 rfl
    obtain ⟨ha,hb⟩ := hr
    simp only [cost,List.map_append,List.sum_append] at *
    exact ⟨by omega,fun eq => by have := hb eq; omega⟩

private abbrev Edge {n : Nat} (E : Fin n → Fin n → Prop) := {e : Fin n × Fin n // E e.1 e.2}
private abbrev Hole {n p : Nat} (A : Fin n → Finset (Fin p)) :=
  (u : Fin n) × {r : Fin p // r ∉ A u}
private abbrev Arc {n p : Nat} (E : Fin n → Fin n → Prop) (A : Fin n → Finset (Fin p)) :=
  (Edge E × Fin p) ⊕ Hole A

section
variable {n p : Nat} {E : Fin n → Fin n → Prop} {A : Fin n → Finset (Fin p)}

private def start : Arc E A → Fin n × Fin p
  | .inl (e,r) => (e.val.1,r)
  | .inr ⟨u,r⟩ => (u,r.val)

private def residue (hp : 0 < p) (z : Int) : Fin p :=
  ⟨(z % p).toNat, by have := Int.emod_lt_of_pos z (show (0:Int) < p by omega); omega⟩

private lemma residueVal (hp : 0 < p) (z : Int) :
    ((residue hp z).val : Int) = z % p := by
  have := Int.emod_nonneg z (show (p : Int) ≠ 0 by omega)
  exact Int.toNat_of_nonneg this

private def weight (c : Fin n → Fin n → Int) : Arc E A → Int
  | .inl (e,_) => c e.val.1 e.val.2
  | .inr _ => -1

private def finish (hp : 0 < p) (c : Fin n → Fin n → Int) (e : Arc E A) : Fin n × Fin p :=
  (match e with | .inl (g,_) => g.val.2 | .inr h => h.1,
   residue hp ((start e).2.val + weight c e))

private def project : List (Arc E A) → List (Edge E)
  | [] => []
  | .inl (e,_) :: l => e :: project l
  | .inr _ :: l => project l

private def holes : List (Arc E A) → List (Hole A)
  | [] => []
  | .inl _ :: l => holes l
  | .inr h :: l => h :: holes l

private lemma holesMem (l : List (Arc E A)) (h : Hole A) :
    h ∈ holes l → Sum.inr h ∈ l := by
  induction l with
  | nil => simp [holes]
  | cons a l ih => cases a <;> simp [holes,List.mem_cons] <;> grind

private lemma holesNodup (l : List (Arc E A)) (hn : (l.map start).Nodup) : (holes l).Nodup := by
  induction l with
  | nil => simp [holes]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    cases a with
    | inl _ => exact ih hl
    | inr h =>
      exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_map_of_mem (holesMem l h hm)),ih hl⟩

private lemma projectCost (c : Fin n → Fin n → Int) (l : List (Arc E A)) :
    cost (weight c) l = cost (fun e : Edge E => c e.val.1 e.val.2) (project l) - (holes l).length := by
  induction l with
  | nil => simp [cost,project,holes]
  | cons a l ih =>
    cases a with
    | inl g =>
      obtain ⟨e,r⟩ := g
      simp [project,holes,cost,weight] at *
      omega
    | inr g => simp [project,holes,cost,weight] at *; omega

private lemma projectWalk {hp : 0 < p} {c : Fin n → Fin n → Int} {x y : Fin n × Fin p}
    {l : List (Arc E A)} (w : walk start (finish hp c) x l y) :
    walk (fun e : Edge E => e.val.1) (fun e => e.val.2) x.1 (project l) y.1 := by
  induction l generalizing x with
  | nil => exact congrArg Prod.fst w
  | cons a l ih =>
    obtain ⟨rfl,hw⟩ := w
    cases a with
    | inl g => obtain ⟨e,r⟩ := g; exact ⟨rfl,ih hw⟩
    | inr g => exact ih (x := finish hp c (.inr g)) hw

private lemma endResidue {hp : 0 < p} {c : Fin n → Fin n → Int} {x y : Fin n × Fin p}
    {l : List (Arc E A)} (w : walk start (finish hp c) x l y) :
    (x.2.val : Int) + cost (weight c) l ≡ y.2.val [ZMOD (p : Int)] := by
  induction l generalizing x with
  | nil => change x = y at w; simp [cost,w]
  | cons a l ih =>
    obtain ⟨rfl,hw⟩ := w
    have h₁ : (start a).2.val + weight c a ≡ ((finish hp c a).2.val : Int) [ZMOD (p : Int)] := by
      change _ % _ = _ % _
      rw [show ((finish hp c a).2.val : Int) = _ from residueVal hp _,Int.emod_emod]
    have hh := (h₁.add_right (cost (weight c) l)).trans (ih hw)
    simpa [cost,add_assoc] using hh

private def ceiling (p : Nat) (z r : Int) := z + (r-z) % p

private lemma ceilingResidue (z r : Int) : ceiling p z r ≡ r [ZMOD (p : Int)] := by
  change (z + (r-z) % p) % p = r % p
  rw [Int.add_emod,Int.emod_emod,← Int.add_emod]
  congr 1
  omega

private lemma ceilingLeast {z r a : Int} (ha : z ≤ a) (hm : a ≡ r [ZMOD (p : Int)]) :
    ceiling p z r ≤ a := by
  have eq : (a-z) % p = (r-z) % p := hm.sub_right z
  obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a-z by omega)
  have hh : (a-z) % p ≤ a-z := by
    rw [hi,← Int.natCast_mod]
    exact_mod_cast Nat.mod_le i p
  unfold ceiling
  omega

private lemma unchanged {hp : 0 < p} {old c : Fin n → Fin n → Int} {t : Fin n → Int}
    (hl : ∀ u, ∃ r ∈ A u, t u % (p : Int) = (r.val : Int))
    (ht : ∀ u v, E u v → t v - t u ≤ old u v)
    {x : Fin n × Fin p} {l : List (Arc E A)} (w : walk start (finish hp c) x l x)
    (hn : ∀ e ∈ project l, old e.val.1 e.val.2 = c e.val.1 e.val.2) :
    0 ≤ cost (weight c) l := by
  let F (v : Fin n × Fin p) := ceiling p (t v.1) v.2.val
  have lo (v : Fin n × Fin p) : t v.1 ≤ F v := by
    dsimp [F,ceiling]
    have := Int.emod_nonneg ((v.2.val : Int) - t v.1) (show (p : Int) ≠ 0 by omega)
    omega
  have hm (e : Arc E A) :
      F (start e) + weight c e ≡ ((finish hp c e).2.val : Int) [ZMOD (p : Int)] := by
    apply ((ceilingResidue (p := p) (t (start e).1) (start e).2.val).add_right _).trans
    change _ % _ = _ % _
    rw [show ((finish hp c e).2.val : Int) = _ from residueVal hp _, Int.emod_emod]
  have hstep (e : Arc E A) (he : e ∈ l) : F (finish hp c e) - F (start e) ≤ weight c e := by
    suffices h : t (finish hp c e).1 ≤ F (start e) + weight c e by
      have hh := ceilingLeast h (hm e)
      change ceiling p _ _ - _ ≤ _
      omega
    cases e with
    | inl g =>
      obtain ⟨e,r⟩ := g
      have mem (l' : List (Arc E A)) (he' : Sum.inl (e,r) ∈ l') : e ∈ project l' := by
        induction l' with
        | nil => simp at he'
        | cons a l' ih =>
          rcases List.mem_cons.mp he' with h | h
          · subst a; simp [project]
          · cases a with
            | inl g => obtain ⟨f,s⟩ := g; exact List.mem_cons_of_mem _ (ih h)
            | inr _ => exact ih h
      have hh := ht _ _ e.property
      rw [hn _ (mem l he)] at hh
      have h₀ : t e.val.1 ≤ F (e.val.1,r) := lo _
      change t e.val.2 ≤ F (e.val.1,r) + c _ _
      omega
    | inr g =>
      obtain ⟨u,⟨r,hr⟩⟩ := g
      have hh : t u ≤ F (u,r) := lo _
      have ne : t u ≠ F (u,r) := by
        intro eq
        obtain ⟨r',hr',hmod⟩ := hl u
        have heq : F (u,r) % p = (r.val : Int) % p := ceilingResidue _ _
        rw [← eq,hmod,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.isLt)] at heq
        have er : r' = r := Fin.ext (by exact_mod_cast heq)
        exact hr (er ▸ hr')
      change t u ≤ F (u,r) + -1
      omega
  simpa using along w F (weight c) hstep

private lemma solveLift (hp : 0 < p) (c : Fin n → Fin n → Int)
    (cycle : ∀ x (l : List (Arc E A)), walk start (finish hp c) x l x → 0 ≤ cost (weight c) l) :
    ∃ t : Fin n → Int, (∀ u, ∃ r ∈ A u, t u % (p : Int) = (r.val : Int)) ∧
      ∀ u v, E u v → t v - t u ≤ c u v := by
  classical
  obtain ⟨B,hB⟩ := radius (weight c) cycle
  let reach (u : Fin n) (z : Int) := ∃ x y : Fin n × Fin p, ∃ l : List (Arc E A),
    walk start (finish hp c) x l y ∧ y.1 = u ∧ z = x.2.val + cost (weight c) l
  have minimum (u : Fin n) : ∃ lb, reach u lb ∧ ∀ z, reach u z → lb ≤ z := by
    apply Int.exists_least_of_bdd
    · refine ⟨B,?_⟩
      rintro z ⟨x,y,l,h,_,rfl⟩
      have := hB _ _ _ h
      omega
    · let r : Fin p := ⟨0,hp⟩
      exact ⟨0,(u,r),(u,r),[],rfl,rfl,by simp [cost,r]⟩
  choose t reachT least using minimum
  let r (u : Fin n) := residue hp (t u)
  have extend (u : Fin n) (e : Arc E A) (hs : start e = (u,r u)) :
      t (finish hp c e).1 ≤ t u + weight c e := by
    apply least
    obtain ⟨x,y,l,hw,hu,he⟩ := reachT u
    have hy : y = (u,r u) := by
      apply Prod.ext hu
      apply Fin.ext
      have hm := endResidue hw
      change (_ + _) % _ = _ % _ at hm
      rw [← he,Int.emod_eq_of_lt (show (0 : Int) ≤ y.2.val by positivity)
        (by exact_mod_cast y.2.isLt : (y.2.val : Int) < p)] at hm
      have eq := residueVal hp (t u)
      change y.2.val = (residue hp (t u)).val
      omega
    exact ⟨x,finish hp c e,l++[e],joinWalk.mpr ⟨y,hw,hy.trans hs.symm,rfl⟩,rfl,
      by simp [he,cost,add_assoc]⟩
  refine ⟨t,fun u => ⟨r u,?_,(residueVal hp _).symm⟩,?_⟩
  · by_contra hr
    have hh := extend u (.inr ⟨u,r u,hr⟩) rfl
    change t u ≤ t u + -1 at hh
    omega
  · intro u v he
    have hh := extend u (.inl (⟨(u,v),he⟩,r u)) rfl
    change t v ≤ t u + c u v at hh
    omega

end

private lemma sufficient {p D : Nat} (hp : 2 ≤ p) {b : Int}
    (hb : max 0 ((D : Int) - p + 1) ≤ b) : property p D b := by
  classical
  intro n E old c A _ hD tighten cycles
  dsimp only
  constructor
  swap
  · rintro ⟨t,hl,ht⟩
    exact ⟨t,hl,fun u v he => (ht u v he).trans (tighten u v he)⟩
  rintro ⟨t,hl,ht⟩
  have pos : 0 < p := by omega
  let s (e : Edge E) := e.val.1
  let d (e : Edge E) := e.val.2
  let w (e : Edge E) := c (s e) (d e)
  let M (e : Edge E) := c (s e) (d e) < old (s e) (d e)
  have simple (x l) (hw : walk s d x l x) (hn : (l.map s).Nodup) :
      0 ≤ cost w l ∧ ((∃ e ∈ l, M e) → b ≤ cost w l) := by
    by_cases changed : ∃ e ∈ l, M e
    · obtain ⟨e,he,hM⟩ := changed
      obtain ⟨j,hj,eq⟩ := List.getElem_of_mem he
      obtain ⟨v,inj,atv⟩ := asCycle hw hn (by omega)
      have hcy := cycles l.length (by omega) v inj (by
        intro i hi
        obtain ⟨h₁,h₂⟩ := atv i hi
        rw [← h₁,← h₂]
        exact l[i].property) (by
          obtain ⟨h₁,h₂⟩ := atv j hj
          exact ⟨j,hj,by rw [← h₁,← h₂,eq]; exact hM⟩)
      rw [sumIndex l w _ (by
        intro i hi
        obtain ⟨h₁,h₂⟩ := atv i hi
        rw [← h₁,← h₂])] at hcy
      exact ⟨(le_trans (le_max_left _ _) hb).trans hcy,fun _ => hcy⟩
    · refine ⟨?_,fun h => (changed h).elim⟩
      have hh := along hw t w (by
        intro e he
        have ne : ¬ M e := fun hm => changed ⟨e,he,hm⟩
        exact (ht _ _ e.property).trans (le_of_not_gt ne))
      simpa using hh
  apply solveLift pos c
  intro x l hw
  apply (closedBound (weight c) (fun _ => False) 0 _ hw).1
  intro y a ha hn
  refine ⟨?_,by simp⟩
  by_cases changed : ∃ e ∈ project a, M e
  · have hpwalk := projectWalk ha
    have hcost := (closedBound w M b simple hpwalk).2 changed
    have hnum := (holesNodup a hn).length_le_card
    have hcard : Fintype.card (Hole A) = ∑ u, (p - (A u).card) := by
      simp [Hole,Fintype.card_sigma,Fintype.card_subtype_compl,Fintype.card_coe]
    rw [hcard] at hnum
    have hc := projectCost c a
    change cost (weight c) a = cost w (project a) - (holes a).length at hc
    by_contra! neg
    have hmod := endResidue ha
    have hmod' : cost (weight c) a ≡ 0 [ZMOD (p : Int)] := by
      apply Int.ModEq.add_left_cancel (Int.ModEq.refl (y.2.val : Int))
      simpa using hmod
    have hh := Int.le_of_dvd (by omega : 0 < -cost (weight c) a)
      (dvd_neg.mpr (Int.modEq_zero_iff_dvd.mp hmod'))
    omega
  · apply unchanged hl ht ha
    intro e he
    have h₁ := tighten _ _ e.property
    have h₂ : ¬ M e := fun h => changed ⟨e,he,h⟩
    exact le_antisymm (le_of_not_gt h₂) h₁

end PEqualNP.Outside.L_lib_2297

theorem PEqualNP.Outside.L_lib_2297 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ p D : Nat, 2 ≤ p → ∀ b : Int,
  (∀ n : Nat, ∀ E : Fin n → Fin n → Prop, ∀ old newCost : Fin n → Fin n → Int,
    ∀ A : Fin n → Finset (Fin p), (∀ u, (A u).Nonempty) →
    (∑ u, (p - (A u).card)) ≤ D →
    (∀ u v, E u v → newCost u v ≤ old u v) →
    (∀ m : Nat, 0 < m → ∀ v : Nat → Fin n,
      (∀ i < m, ∀ j < m, v i = v j → i = j) →
      (∀ i < m, E (v i) (v ((i+1) % m))) →
      (∃ i < m, newCost (v i) (v ((i+1) % m)) < old (v i) (v ((i+1) % m))) →
      b ≤ ∑ i ∈ Finset.range m, newCost (v i) (v ((i+1) % m))) →
    let fits := fun (c : Fin n → Fin n → Int) => ∃ t : Fin n → Int,
      (∀ u, ∃ r ∈ A u, t u % (p : Int) = (r.val : Int)) ∧
      ∀ u v, E u v → t v - t u ≤ c u v
    (fits old ↔ fits newCost)) ↔ max 0 ((D : Int) - (p : Int) + 1) ≤ b) := by
  intro p D hp b
  change L_lib_2297.property p D b ↔ _
  constructor
  · intro h
    exact max_le (L_lib_2297.nonneg hp h) (L_lib_2297.sharp hp h)
  · exact L_lib_2297.sufficient hp
