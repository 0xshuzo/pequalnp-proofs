import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171441_aux

section FinitePorts
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem greedy {q : ℕ} (hq : 0 < q) (R : V → Finset V)
    (hs : ∀ x y, x ∈ R y → y ∈ R x) (hcard : ∀ x, (R x).card < q) :
    ∀ U : Finset V, ∃ color : V → Fin q,
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → y ∈ R x → color x ≠ color y := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hq⟩, by simp⟩
  | @insert a U ha ih =>
    obtain ⟨c, hc⟩ := ih
    have hex : ∃ z : Fin q, z ∉ (R a).image c := by
      by_contra! allmem
      have hh : (Finset.univ : Finset (Fin q)) ⊆ (R a).image c := fun z _ => allmem z
      have h1 := Finset.card_le_card hh
      have h2 : ((R a).image c).card ≤ (R a).card := Finset.card_image_le
      simpa using (not_lt_of_ge (show q ≤ (R a).card by simpa using h1.trans h2) (hcard a))
    obtain ⟨z, hz⟩ := hex
    refine ⟨fun u => if u = a then z else c u, ?_⟩
    intro x hx y hy hxy hr
    by_cases xa : x = a
    · have ya : y ≠ a := fun eq => hxy (xa.trans eq.symm)
      simp only [if_pos xa, if_neg ya]
      intro h
      exact hz (Finset.mem_image.mpr ⟨y, xa ▸ hr, h.symm⟩)
    · by_cases ya : y = a
      · simp only [if_neg xa, if_pos ya]
        intro h
        have hmem : x ∈ R a := ya ▸ hs y x hr
        exact hz (Finset.mem_image.mpr ⟨x,hmem,h⟩)
      · have xU := (Finset.mem_insert.mp hx).resolve_left xa
        have yU := (Finset.mem_insert.mp hy).resolve_left ya
        simpa only [if_neg xa, if_neg ya] using hc x xU y yU hxy hr

theorem portColor (nb : V → Finset V) (symm : ∀ u v, v ∈ nb u → u ∈ nb v)
    (D : ℕ) (degree : ∀ u, (nb u).card ≤ D) :
    ∃ col : V → Fin (D^2+1),
      ∀ u v w, v ∈ nb u → w ∈ nb u → col v = col w → v = w := by
  classical
  let R (v : V) := (nb v).biUnion nb
  have sy (x y : V) (h : x ∈ R y) : y ∈ R x := by
    obtain ⟨w, hw, hx⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨w,symm w x hx,symm y w hw⟩
  have hc (v : V) : (R v).card < D^2+1 := by
    have sumBound : (∑ w ∈ nb v, (nb w).card) ≤ (nb v).card * D := by
      calc
        _ ≤ ∑ _w ∈ nb v, D := Finset.sum_le_sum fun w _ => degree w
        _ = _ := by simp
    have union : (R v).card ≤ ∑ w ∈ nb v, (nb w).card := Finset.card_biUnion_le
    have bound := union.trans sumBound
    exact Nat.lt_succ_of_le (by simpa only [R,pow_two] using bound.trans (Nat.mul_le_mul_right D (degree v)))
  obtain ⟨col, H⟩ := greedy (q := D^2+1) (by omega) R sy hc Finset.univ
  refine ⟨col, ?_⟩
  intro u v w hv hw eq
  by_contra h
  exact H v (Finset.mem_univ _) w (Finset.mem_univ _) h
    (Finset.mem_biUnion.mpr ⟨u, symm u v hv, hw⟩) eq

end FinitePorts

inductive Follow {V K : Type} (adj : V → V → Prop) (col : V → K) : V → List K → V → Prop
| nil (u : V) : Follow adj col u [] u
| step {u v w : V} {k : K} {tail : List K} (uv : adj u v) (cv : col v = k) (vw : Follow adj col v tail w) :
    Follow adj col u (k :: tail) w

theorem uniqueTarget {V K : Type} {A : V → V → Prop} {col : V → K}
    (hinj : ∀ u v w, A u v → A u w → col v = col w → v = w)
    {u x : V} {l : List K} (first : Follow A col u l x) :
    ∀ y, Follow A col u l y → x = y := by
  induction first with
  | nil u => intro y h; cases h; rfl
  | @step u v x k t huv cv htail ih =>
    intro y h
    cases h with
    | step huq cq hqy =>
      have same := hinj _ _ _ huv huq (cv.trans cq.symm)
      cases same
      exact ih _ hqy

theorem walkWord {V K : Type} {A : V → V → Prop} (col : V → K)
    {u v : V} {p : List V} (h : Follow A id u p v) :
    Follow A col u (p.map col) v := by
  induction h with
  | nil => exact Follow.nil _
  | step uv cv htail ih => exact Follow.step uv (congrArg col cv) ih

theorem relabel {V W K : Type} {A : V → V → Prop} {B : W → W → Prop}
    {col : V → K} {tint : W → K} (e : V ≃ W)
    (adj : ∀ u v, B (e u) (e v) ↔ A u v) (color : ∀ v, tint (e v) = col v) :
    ∀ {u w q}, Follow A col u w q → Follow B tint (e u) w (e q) := by
  intro u w q h
  induction h with
  | nil => exact Follow.nil _
  | @step a b z k tail ab cb _ ih =>
    exact Follow.step ((adj _ _).mpr ab) ((color b).trans cb) ih

inductive Steps {V : Type} (A : V → V → Prop) (root : V) : ℕ → V → Prop
| zero : Steps A root 0 root
| next {n : ℕ} {x y : V} : Steps A root n x → A x y → Steps A root (n+1) y

theorem rootedRefinement {V K J : Type} {A : V → V → Prop} {s : V}
    (port : V → K) (rank : ℕ → V → J)
    (inj : ∀ u v w, A u v → A u w → port v = port w → v = w)
    (root : ∀ y, rank 0 s = rank 0 y → s = y)
    (init : ∀ x y, rank 0 x = rank 0 y → port x = port y)
    (keep : ∀ n x y, rank (n+1) x = rank (n+1) y → rank n x = rank n y)
    (read : ∀ n x y, rank (n+1) x = rank (n+1) y →
      ∀ u, A u x → ∃ v, A v y ∧ rank n u = rank n v) :
    ∀ {n x}, Steps A s n x → ∀ y, rank n x = rank n y → x = y := by
  have portEq : ∀ n x y, rank n x = rank n y → port x = port y := by
    intro n
    induction n with
    | zero => exact init
    | succ n ih => exact fun x y h => ih x y (keep n x y h)
  intro n x path
  induction path with
  | zero => exact root
  | @next depth u x _ ux ih =>
    intro y h
    obtain ⟨v,vy,e⟩ := read depth x y h u ux
    have huv := ih v e
    cases huv
    exact inj _ _ _ ux vy (portEq _ _ _ h)

theorem repeatedArm {a q : ℕ} (many : q*q < a) (inner outer : Fin a → Fin q) :
    ∃ i j : Fin a, i ≠ j ∧ inner i = inner j ∧ outer i = outer j := by
  classical
  by_contra no
  have inj : Function.Injective (fun i : Fin a => (inner i, outer i)) := by
    intro x y h
    by_contra hn
    exact no ⟨x,y,hn,congrArg Prod.fst h,congrArg Prod.snd h⟩
  have hcard := Fintype.card_le_of_injective _ inj
  simp at hcard
  omega

section Anchors
variable {V K : Type} [Fintype V] [DecidableEq K]
private def countClass (label : V → K) : ℕ := (Finset.univ.image label).card

private theorem splitGain (c : V → K) (flag : V → Bool) {x y : V}
    (same : c x = c y) (different : flag x ≠ flag y) :
    countClass c + 1 ≤ countClass (fun z => (c z,flag z)) := by
  classical
  let P := Finset.univ.image (fun z => (c z, flag z))
  have hp : P.image Prod.fst = Finset.univ.image c := by
    ext a
    simp [P]
  have mx : (c x,flag x) ∈ P := Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have my : (c y,flag y) ∈ P := Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
  have hh : (P.image Prod.fst).card < P.card := by
    by_contra! h
    have inj := Finset.card_image_iff.mp (le_antisymm (Finset.card_image_le (s := P) (f := Prod.fst)) h)
    exact different (congrArg Prod.snd (inj mx my same))
  have hlt : countClass c < countClass (fun z => (c z, flag z)) := by
    simpa only [hp, countClass, P] using hh
  omega

theorem twoClassGain [DecidableEq V] (c : V → K) (edge : V → V → Bool)
    (stable : ∀ x y, c x = c y → ∀ w, (∀ z, c z = c w → z = w) → edge x w = edge y w)
    {x y w : V} (same : c x = c y) (xw : x ≠ w) (yw : y ≠ w) (split : edge x w ≠ edge y w) :
    countClass c + 2 ≤ countClass (fun z => ((c z,decide (z = w)),edge z w)) := by
  classical
  have nontrivial : ∃ z, c z = c w ∧ z ≠ w := by
    by_contra! h
    exact split (stable x y same w h)
  obtain ⟨z, cz, zw⟩ := nontrivial
  have first := splitGain c (fun u => decide (u = w)) cz (by simp [zw])
  have key : (c x,decide (x = w)) = (c y,decide (y = w)) := by simp [same,xw,yw]
  have second := splitGain (fun u => (c u, decide (u = w))) (fun u => edge u w) key split
  omega

inductive Stages {A : Type} (R : A → A → Prop) : A → ℕ → A → Prop
| nil (a : A) : Stages R a 0 a
| first {a b z : A} {n : ℕ} : R a b → Stages R b n z → Stages R a (n+1) z

theorem halfBudget {A : Type} (m : ℕ) (size : A → ℕ) (R : A → A → Prop) (ok : A → Prop)
    (cap : ∀ x, size x ≤ m)
    (gain : ∀ x, ¬ok x → ∃ y, R x y ∧ size x + 2 ≤ size y) (x : A) :
    ∃ n y, Stages R x n y ∧ ok y ∧ 2*n + size x ≤ m := by
  classical
  suffices all : ∀ fuel x, m - size x ≤ fuel →
      ∃ n y, Stages R x n y ∧ ok y ∧ 2*n + size x ≤ m by
    exact all _ x le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro a remn
    by_cases h : ok a
    · exact ⟨0,a,Stages.nil _,h,by simpa using cap a⟩
    · obtain ⟨b,_,hb⟩ := gain a h
      have := cap b
      omega
  | succ fuel ih =>
    intro a remn
    by_cases h : ok a
    · exact ⟨0,a,Stages.nil _,h,by simpa using cap a⟩
    · obtain ⟨b,ab,hb⟩ := gain a h
      obtain ⟨n,y,path,hy,hn⟩ := ih b (by omega)
      exact ⟨n+1,y,Stages.first ab path,hy,by omega⟩
end Anchors

end PEqualNP.Outside.L_meta_171441_aux
