import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2348_aux

open Finset

private inductive Route {V : Type} (A : V → V → Prop) : V → V → List V → Prop
  | stop (s : V) : Route A s s [s]
  | go {s u t : V} {L : List V} : A s u → Route A u t L → s ∉ L → Route A s t (s::L)

private theorem route_first {V : Type} {A : V → V → Prop} {s t : V} {L : List V}
    (h : Route A s t L) : s ∈ L := by cases h <;> simp

private theorem route_last {V : Type} {A : V → V → Prop} {s t : V} {L : List V}
    (h : Route A s t L) : t ∈ L := by induction h <;> simp_all

private theorem route_suffix {V : Type} {A : V → V → Prop} {s t : V} {L : List V}
    (h : Route A s t L) (u : V) (hu : u∈L) : ∃ U, Route A u t U := by
  induction h with
  | stop s =>
    have h := List.mem_singleton.mp hu
    subst u
    exact ⟨_,.stop _⟩
  | @go s a t L hs hR hn ih =>
    rcases List.mem_cons.mp hu with rfl|hi
    · exact ⟨_,.go hs hR hn⟩
    · exact ih hi

private theorem route_of_reach {V : Type} {A : V → V → Prop} {s t : V}
    (h : Relation.ReflTransGen A s t) : ∃ L, Route A s t L := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,.stop _⟩
  | @head s u hsu _ ih =>
    obtain ⟨L,hL⟩ := ih
    by_cases hs : s∈L
    · exact route_suffix hL s hs
    · exact ⟨_,.go hsu hL hs⟩

section Flow

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private def gridBound (l u : E → ℤ) (v : E → ℤ) := ∀ e, l e ≤ v e ∧ v e ≤ u e

private def flag (v w : V) : ℤ := if v=w then 1 else 0

private def divFlow (p q : E → V) (f : E → ℤ) (s : V) : ℤ :=
  ∑ e, (flag (p e) s-flag (q e) s)*f e

private def moveArrow (p q : E → V) (l u f : E → ℤ) (s t : V) :=
  ∃ e, (p e=s ∧ q e=t ∧ f e<u e) ∨ (q e=s ∧ p e=t ∧ l e<f e)

private theorem update_div (p q : E → V) (f : E → ℤ) (e : E) (d : ℤ) (s : V) :
    divFlow p q (Function.update f e (f e+d)) s =
      divFlow p q f s+(flag (p e) s-flag (q e) s)*d := by
  let c (v : E) := flag (p v) s-flag (q v) s
  have same (v : E) :
      c v * Function.update f e (f e+d) v = c v*f v+(if v=e then c e*d else 0) := by
    by_cases h : v=e
    · subst v
      simp [mul_add]
    · simp [Function.update_of_ne h,h]
  unfold divFlow
  simp only [same,sum_add_distrib,sum_ite_eq',mem_univ,if_true,c]

private theorem transfer (p q : E → V) (l u f : E → ℤ) (hF : gridBound l u f)
    {s t : V} {P : List V} (h : Route (moveArrow p q l u f) s t P) :
    ∃ g : E → ℤ, gridBound l u g ∧
      (∀ v, divFlow p q g v=divFlow p q f v+flag s v-flag t v) ∧
      ∀ e, p e∉P ∨ q e∉P → g e=f e := by
  induction h with
  | stop s => exact ⟨f,hF,fun _ => by ring,fun _ _ => rfl⟩
  | @go s a t P hst hp hn ih =>
    obtain ⟨g,hG,delta,kept⟩ := ih
    obtain ⟨e,he⟩ := hst
    have ne : s≠a := fun h => hn (h.symm ▸ route_first hp)
    have mk (d : ℤ) (hb : l e≤g e+d ∧ g e+d≤u e)
        (hd : ∀ r, (flag (p e) r-flag (q e) r)*d=flag s r-flag a r) :
        ∃ f' : E → ℤ, gridBound l u f' ∧
          (∀ v, divFlow p q f' v=divFlow p q f v+flag s v-flag t v) ∧
          ∀ e, p e∉s::P ∨ q e∉s::P → f' e=f e := by
      let f' := Function.update g e (g e+d)
      refine ⟨f',fun j => ?_,fun v => ?_,fun j hj => ?_⟩
      · by_cases h : j=e
        · subst j; simpa [f'] using hb
        · simpa [f',Function.update_of_ne h] using hG j
      · change divFlow p q (Function.update g e (g e+d)) v = _
        rw [update_div,delta,hd]
        ring
      · have h : j≠e := by
          intro h
          subst j
          rcases he with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩
          · exact hj.elim (fun e => e (h₁.symm ▸ List.mem_cons_self ..))
              (fun e => e (h₂.symm ▸ List.mem_cons_of_mem _ (route_first hp)))
          · exact hj.elim (fun e => e (h₂.symm ▸ List.mem_cons_of_mem _ (route_first hp)))
              (fun e => e (h₁.symm ▸ List.mem_cons_self ..))
        change Function.update g e (g e+d) j = f j
        rw [Function.update_of_ne h]
        exact kept j (hj.imp (fun e hm => e (List.mem_cons_of_mem _ hm)) (fun e hm => e (List.mem_cons_of_mem _ hm)))
    rcases he with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
    · have he : g e=f e := kept e (Or.inl (h₁.symm ▸ hn))
      refine mk 1 ?_ (fun r => by rw [h₁,h₂,mul_one])
      rw [he]
      have hf := hF e
      omega
    · have he : g e=f e := kept e (Or.inr (h₁.symm ▸ hn))
      refine mk (-1) ?_ (fun r => by rw [h₁,h₂]; ring)
      rw [he]
      have hf := hF e
      omega

private def netCut (p q : E → V) (f : E → ℤ) (R : Finset V) :=
  ∑ e, if p e∈R ∧ q e∉R then f e else if p e∉R ∧ q e∈R then -(f e) else 0

private def topCut (p q : E → V) (l u : E → ℤ) (R : Finset V) :=
  ∑ e, if p e∈R ∧ q e∉R then u e else if p e∉R ∧ q e∈R then -(l e) else 0

private theorem cut_divergence (p q : E → V) (f : E → ℤ) (R : Finset V) :
    (∑ v∈R,divFlow p q f v)=netCut p q f R := by
  unfold divFlow netCut
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have flag_sum (s : V) : (∑ v∈R,flag s v) = if s∈R then 1 else 0 := by
    unfold flag
    by_cases h : s∈R <;> simp [eq_comm,h]
  rw [←sum_mul,sum_sub_distrib,flag_sum,flag_sum]
  by_cases hp : p e∈R <;> by_cases hq : q e∈R <;> simp [hp,hq]

private def violation (lo hi : ℤ) (val : ℤ) : ℕ :=
  ((lo-val).toNat)+((val-hi).toNat)

private theorem violation_zero {lo hi d : ℤ} : violation lo hi d=0 ↔ lo≤d ∧ d≤hi := by
  unfold violation
  omega

private def penalty (p q : E → V) (ext : V) (lo hi : V → ℤ) (f : E → ℤ) : ℕ :=
  ((univ : Finset V).erase ext).sum (fun s => violation (lo s) (hi s) (divFlow p q f s))

private theorem improve_low (p q : E → V) (ext : V) (l u : E → ℤ) (lo hi : V → ℤ)
    (hlo : ∀ a, lo a≤hi a)
    (cut : ∀ R : Finset V, ext∉R → (∑ a∈R,lo a)≤topCut p q l u R)
    (f : E → ℤ) (hf : gridBound l u f) {s : V} (hs : s≠ext) (hl : divFlow p q f s<lo s) :
    ∃ g : E → ℤ, gridBound l u g ∧ penalty p q ext lo hi g < penalty p q ext lo hi f := by
  classical
  let reachable := (univ : Finset V).filter (fun t => Relation.ReflTransGen (moveArrow p q l u f) s t)
  have mem (v : V) : v∈reachable ↔ Relation.ReflTransGen (moveArrow p q l u f) s v := by simp [reachable]
  have hsR : s∈reachable := (mem s).mpr .refl
  have donor : ∃ t∈reachable, t=ext ∨ lo t<divFlow p q f t := by
    by_contra! none
    have outside : ext∉reachable := fun h => (none ext h).1 rfl
    have maxed : netCut p q f reachable=topCut p q l u reachable := by
      unfold netCut topCut
      apply sum_congr rfl
      intro e _
      by_cases hp : p e∈reachable <;> by_cases hq : q e∈reachable
      · simp [hp,hq]
      · have hE : f e=u e := by
          have nt : ¬f e<u e := fun hn => hq ((mem _).mpr (((mem _).mp hp).tail
            ⟨e,Or.inl ⟨rfl,rfl,hn⟩⟩))
          exact (hf e).2.antisymm (le_of_not_gt nt)
        simp [hp,hq,hE]
      · have hE : f e=l e := by
          have nt : ¬l e<f e := fun hn => hp ((mem _).mpr (((mem _).mp hq).tail
            ⟨e,Or.inr ⟨rfl,rfl,hn⟩⟩))
          exact (le_of_not_gt nt).antisymm (hf e).1
        simp [hp,hq,hE]
      · simp [hp,hq]
    have low : (∑ t∈reachable,divFlow p q f t)<∑ t∈reachable,lo t :=
      sum_lt_sum (fun t ht => (none t ht).2) ⟨s,hsR,hl⟩
    rw [cut_divergence,maxed] at low
    exact (not_lt_of_ge (cut _ outside)) low
  obtain ⟨t,ht,hDon⟩ := donor
  have hst : s≠t := fun e => hDon.elim (fun h => hs (e.trans h)) (fun h => (not_lt_of_ge (e ▸ hl.le)) h)
  obtain ⟨P,hP⟩ := route_of_reach ((mem t).mp ht)
  obtain ⟨g,hG,hDelta,_⟩ := transfer p q l u f hf hP
  refine ⟨g,hG,?_⟩
  unfold penalty
  apply sum_lt_sum
  · intro a ha
    rw [hDelta]
    by_cases has : a=s
    · subst a
      simp only [flag,if_true,if_neg hst.symm,sub_zero]
      unfold violation
      have hg := hlo s
      omega
    · by_cases hat : a=t
      · subst a
        have ht' : t≠ext := (mem_erase.mp ha).1
        have h := hDon.resolve_left ht'
        simp only [flag,if_neg hst,if_true,add_zero]
        unfold violation
        have h' := hlo t
        omega
      · simp [flag,Ne.symm has,Ne.symm hat]
  · refine ⟨s,mem_erase.mpr ⟨hs,mem_univ _⟩,?_⟩
    rw [hDelta]
    simp only [flag,if_true,if_neg hst.symm,sub_zero]
    unfold violation
    have h' := hlo s
    omega

private theorem div_reverse (p q : E → V) (f : E → ℤ) (s : V) :
    divFlow q p f s= -(divFlow p q f s) := by
  unfold divFlow
  rw [←sum_neg_distrib]
  exact sum_congr rfl (fun e _ => by ring)

private theorem penalty_reverse (p q : E → V) (ext : V) (lo hi : V → ℤ) (f : E → ℤ) :
    penalty q p ext (fun i => -hi i) (fun i => -lo i) f = penalty p q ext lo hi f := by
  unfold penalty
  apply sum_congr rfl
  intro s _
  rw [div_reverse]
  unfold violation
  dsimp only
  omega

private theorem cut_feasible (p q : E → V) (ext : V) (l u : E → ℤ) (lo hi : V → ℤ)
    (hLU : ∀ e, l e≤u e) (hlo : ∀ a, lo a≤hi a)
    (cut₁ : ∀ R : Finset V, ext∉R → (∑ a∈R,lo a)≤topCut p q l u R)
    (cut₂ : ∀ R : Finset V, ext∉R → (∑ a∈R,-hi a)≤topCut q p l u R) :
    ∃ f : E → ℤ, gridBound l u f ∧ ∀ a, a≠ext → lo a≤divFlow p q f a ∧ divFlow p q f a≤hi a := by
  classical
  let possible (n : ℕ) := ∃ f : E → ℤ, gridBound l u f ∧ penalty p q ext lo hi f=n
  have hx : ∃ n,possible n := ⟨_,l,fun e => ⟨le_rfl,hLU e⟩,rfl⟩
  obtain ⟨f,hf,hmin⟩ := Nat.find_spec hx
  refine ⟨f,hf,fun a ha => ?_⟩
  have none (g : E → ℤ) (hg : gridBound l u g) : penalty p q ext lo hi f ≤ penalty p q ext lo hi g := by
    rw [hmin]
    exact Nat.find_min' hx ⟨g,hg,rfl⟩
  constructor
  · by_contra! h
    obtain ⟨g,hg,hg'⟩ := improve_low p q ext l u lo hi hlo cut₁ f hf ha h
    exact (not_lt_of_ge (none g hg)) hg'
  · by_contra! h
    have low : divFlow q p f a < -hi a := by rw [div_reverse]; omega
    obtain ⟨g,hg,hg'⟩ := improve_low q p ext l u (fun a => -hi a) (fun a => -lo a)
      (fun a => neg_le_neg (hlo a)) cut₂ f hf ha low
    rw [penalty_reverse,penalty_reverse] at hg'
    exact (not_lt_of_ge (none g hg)) hg'

private def trimLen (K L : ℕ) := min L (K+(L-K)%2)

private theorem trim_le (K L : ℕ) : trimLen K L≤L := min_le_left _ _

private theorem trim_small (K L : ℕ) (h : L≤K) : trimLen K L=L := by
  unfold trimLen
  exact min_eq_left (h.trans (Nat.le_add_right _ _))

private theorem trim_large (K L : ℕ) (h : K<L) : K≤trimLen K L := by
  unfold trimLen
  exact le_min h.le (Nat.le_add_right _ _)

private theorem trim_par (K L : ℕ) : trimLen K L%2=L%2 := by
  unfold trimLen
  rw [min_def]
  split <;> omega

private def leastRep (x : ℤ) := (x+2)%6-2
private theorem least_res (x : ℤ) : leastRep x%6=x%6 := by unfold leastRep; omega
private theorem least_range (x : ℤ) : -2≤leastRep x ∧ leastRep x≤3 := by unfold leastRep; omega

private theorem least_abs (x : ℤ) : |leastRep x|≤|x| := by
  have hn := abs_nonneg x
  have hr := least_res x
  have ⟨h₁,h₂⟩ := least_range x
  have hx := abs_le.mp (le_refl |x|)
  apply abs_le.mpr
  rcases le_or_gt 3 |x| with h|h
  · omega
  · have he : leastRep x=x ∨ leastRep x=3 ∧ x = -3 := by omega
    rcases he with he|he
    · rw [he]
      exact hx
    · omega

private def upperAt (L : ℕ) (r : ℤ) := ((L:ℤ)-r)/6
private def lowerAt (L : ℕ) (r : ℤ) := -(((L:ℤ)+r)/6)

private theorem transformed {L : ℕ} {r g : ℤ} :
    lowerAt L r≤g ∧ g≤upperAt L r ↔ |r+6*g| ≤ (L:ℤ) := by
  rw [abs_le]
  unfold lowerAt upperAt
  omega

private theorem cap_room {K L : ℕ} (hK : 3≤K) (g : ℤ) (hg : |g|≤(L:ℤ)) :
    |leastRep g|≤(trimLen K L:ℤ) := by
  by_cases h : L≤K
  · rw [trim_small _ _ h]
    exact (least_abs g).trans hg
  · have H := trim_large K L (lt_of_not_ge h)
    have ⟨h₁,h₂⟩ := least_range g
    apply abs_le.mpr
    omega

private theorem cap_short {L : ℕ} {r : ℤ} (hR : -2≤r ∧ r≤3) (h : |r|≤(L:ℤ)) :
    -2≤r+6*upperAt L r ∧ -2≤-(r+6*lowerAt L r) := by
  have hb := (transformed (L:=L) (r:=r) (g:=0)).mpr (by simpa using h)
  have ⟨hn,hp⟩ := hR
  constructor
  · omega
  · by_cases h' : r≤2
    · omega
    · have HH := (abs_le.mp h).2
      unfold lowerAt
      omega

private theorem cap_long {K L : ℕ} {r : ℤ} (hL : K≤L) (h : r%2=(L:ℤ)%2) :
    (K:ℤ)-4≤r+6*upperAt L r ∧ (K:ℤ)-4≤-(r+6*lowerAt L r) := by
  unfold upperAt lowerAt
  omega

private theorem sum_scale (p q : E → V) (A G : E → ℤ) (v : V) :
    divFlow p q (fun e => A e+6*G e) v = divFlow p q A v+6*divFlow p q G v := by
  simp only [divFlow,mul_add,sum_add_distrib,mul_sum]
  apply congrArg (divFlow p q A v+·)
  apply sum_congr rfl
  intro e _
  ring

private theorem cut_scale (p q : E → V) (A G : E → ℤ) (R : Finset V) :
    netCut p q (fun e => A e+6*G e) R = netCut p q A R+6*netCut p q G R := by
  rw [←cut_divergence,←cut_divergence,←cut_divergence]
  simp only [sum_scale,sum_add_distrib,mul_sum]

private def crossing (p q : E → V) (R : Finset V) (e : E) :=
  (p e∈R ∧ q e∉R) ∨ (p e∉R ∧ q e∈R)

private theorem cap_clip {K M : ℕ} (p q : E → V) (ext : V) (L : E → ℕ) (A : E → ℤ)
    (lo hi ref : V → ℤ)
    (hLo : ∀ a, lo a≤ref a ∧ ref a≤hi a)
    (hB : ∀ R : Finset V, ext∉R → (∑ a∈R,ref a)≤(M:ℤ))
    (hK : 3*M+Fintype.card E+2 ≤ K) (hThree : 3 ≤ K)
    (ha : ∀ e, |A e|≤(L e:ℤ) ∧ A e%2=(L e:ℤ)%2)
    (div₆ : ∀ a, a≠ext → (6:ℤ) ∣ divFlow p q A a)
    (src : ∀ a, a≠ext → 6*lo a≤divFlow p q A a)
    (dups : ∀ R : Finset V, ext∉R →
      (∃ e, crossing p q R e ∧ K<L e) →
      ∃ i j, i≠j ∧ crossing p q R i ∧ K<L i ∧ crossing p q R j ∧ K<L j) :
    let C (e : E) := trimLen K (L e)
    let s (e : E) := leastRep (A e)
    let t := fun a : V => divFlow p q s a
    ∀ R : Finset V, ext∉R →
      (∑ a ∈ R, (lo a - t a / 6)) ≤ topCut p q (fun e => lowerAt (C e) (s e)) (fun e => upperAt (C e) (s e)) R := by
  classical
  dsimp only
  let C (e : E) := trimLen K (L e)
  let s (e : E) := leastRep (A e)
  let t (a : V) := divFlow p q s a
  let d (e : E) := (A e-s e)/6
  have eq (e : E) : A e=s e+6*d e := by
    have h := least_res (A e)
    change s e%6=A e%6 at h
    change A e=s e+6*((A e-s e)/6)
    omega
  have divD (a : V) : divFlow p q A a = t a+6*divFlow p q d a := by
    calc
      _ = divFlow p q (fun e => s e+6*d e) a := congrArg (fun v => divFlow p q v a) (funext eq)
      _ = _ := sum_scale p q s d a
  have divS (a : V) (ha : a≠ext) : 6*(t a/6)=t a := by
    obtain ⟨y,hy⟩ := div₆ a ha
    have e := divD a
    omega
  intro R hR
  let F (e : E) : ℤ :=
    if p e∈R ∧ q e∉R then s e+6*upperAt (C e) (s e) else
    if p e∉R ∧ q e∈R then -(s e+6*lowerAt (C e) (s e)) else 0
  let G := topCut p q (fun e => lowerAt (C e) (s e)) (fun e => upperAt (C e) (s e)) R
  have cap : ∑ e,F e=netCut p q s R+6*G := by
    unfold G netCut topCut
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases hp : p e∈R <;> by_cases hq : q e∈R <;> simp [F,hp,hq] <;> ring
  have ht : (∑ a∈R,t a)=netCut p q s R := cut_divergence p q s R
  have t6 : 6*(∑ a∈R,t a/6)=∑ a∈R,t a := by
    rw [mul_sum]
    exact sum_congr rfl (fun a ha => divS a (fun e => hR (e ▸ ha)))
  have wish : 6*(∑ a∈R,lo a)≤∑ e,F e := by
    by_cases any : ∃ e, crossing p q R e ∧ K<L e
    · obtain ⟨i,j,hij,hi,hiK,hj,hjK⟩ := dups R hR any
      have bounds (e : E) : (K:ℤ)-4≤F e ∨ -2≤F e := by
        have h := cap_short (least_range (A e)) (cap_room hThree _ (ha e).1)
        right
        unfold F
        split
        · exact h.1
        split
        · exact h.2
        · omega
      have large (e : E) (hc : crossing p q R e) (he : K<L e) : (K:ℤ)-4≤F e := by
        have hp : s e%2=(C e:ℤ)%2 := by
          have X := least_res (A e)
          have Z := ha e
          have v := trim_par K (L e)
          change s e%6=A e%6 at X
          change C e%2=L e%2 at v
          omega
        have h := cap_long (trim_large K (L e) he) hp
        rcases hc with hq|hq
        · simpa [F,hq] using h.1
        · have hq' : ¬(p e∈R ∧ q e∉R) := fun h' => hq.1 h'.1
          simpa [F,hq,hq'] using h.2
      have hI := large i hi hiK
      have hJ := large j hj hjK
      let rest := ((univ : Finset E).erase i).erase j
      have hj₀ : j∈(univ : Finset E).erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
      have eqSum : (∑ e : E,F e)=(∑ e∈rest,F e)+F j+F i := by
        rw [show (∑ e∈rest,F e)+F j=∑ e∈(univ : Finset E).erase i,F e from sum_erase_add _ _ hj₀]
        exact (sum_erase_add univ F (mem_univ i)).symm
      have nrest : rest.card+2=Fintype.card E := by
        have h₂ := card_erase_add_one hj₀
        have h₁ := card_erase_add_one (mem_univ i : i∈(univ : Finset E))
        change rest.card+1=((univ : Finset E).erase i).card at h₂
        rw [card_univ] at h₁
        omega
      have hrest : -2*(rest.card:ℤ)≤∑ e∈rest,F e := by
        have q : (∑ _e∈rest,(-2:ℤ))≤∑ e∈rest,F e := sum_le_sum (fun e _ => by
          rcases bounds e with h|h <;> omega)
        simpa [nsmul_eq_mul,mul_comm] using q
      have hRef := (sum_le_sum (fun a _ => (hLo a).1) : (∑ a∈R,lo a)≤∑ a∈R,ref a).trans (hB R hR)
      rw [eqSum]
      omega
    · have hUpper : netCut p q A R ≤ ∑ e,F e := by
        unfold netCut
        apply sum_le_sum
        intro e _
        by_cases hp : p e∈R <;> by_cases hq : q e∈R
        · simp [F,hp,hq]
        · have hle : L e≤K := by by_contra! h; exact any ⟨e,Or.inl ⟨hp,hq⟩,h⟩
          have hγ : |s e+6*d e|≤(L e:ℤ) := (eq e) ▸ (ha e).1
          have he := ((transformed).mpr hγ).2
          have ident : C e=L e := trim_small _ _ hle
          simp only [F,hp,hq,not_false_eq_true,and_self,if_true,ident]
          have η := eq e
          omega
        · have hle : L e≤K := by by_contra! h; exact any ⟨e,Or.inr ⟨hp,hq⟩,h⟩
          have hγ : |s e+6*d e|≤(L e:ℤ) := (eq e) ▸ (ha e).1
          have he := ((transformed).mpr hγ).1
          have ident : C e=L e := trim_small _ _ hle
          simp only [F,hp,hq,not_false_eq_true,and_self,if_true,false_and,if_false,ident]
          have η := eq e
          omega
        · simp [F,hp,hq]
      have hh : (∑ a∈R,6*lo a)≤∑ a∈R,divFlow p q A a := sum_le_sum
        (fun a ha => src a (fun e => hR (e ▸ ha)))
      rw [←mul_sum,cut_divergence] at hh
      exact hh.trans hUpper
  rw [cap, ←ht, ←t6] at wish
  change (∑ a ∈ R, (lo a-t a/6)) ≤ G
  simp only [sum_sub_distrib]
  omega

private theorem restore_gains {K M : ℕ} (p q : E → V) (ext : V) (L : E → ℕ) (A : E → ℤ)
    (lo hi ref : V → ℤ)
    (hf : ∀ a, lo a≤ref a ∧ ref a≤hi a)
    (hB : ∀ R : Finset V, ext∉R → |∑ a∈R,ref a|≤(M:ℤ))
    (hK : 3*M+Fintype.card E+2 ≤ K) (h3 : 3≤K)
    (ha : ∀ e, |A e|≤(L e:ℤ) ∧ A e%2=(L e:ℤ)%2)
    (div₆ : ∀ a, a≠ext → (6:ℤ) ∣ divFlow p q A a)
    (src : ∀ a, a≠ext → 6*lo a≤divFlow p q A a ∧ divFlow p q A a≤6*hi a)
    (dups : ∀ R : Finset V, ext∉R →
      (∃ e, crossing p q R e ∧ K<L e) →
      ∃ i j, i≠j ∧ crossing p q R i ∧ K<L i ∧ crossing p q R j ∧ K<L j) :
    ∃ G : E → ℤ, (∀ e, |G e|≤(trimLen K (L e):ℤ) ∧ G e%6=A e%6) ∧
      ∀ a, a≠ext → 6*lo a≤divFlow p q G a ∧ divFlow p q G a≤6*hi a := by
  classical
  let C (e : E) := trimLen K (L e)
  let s (e : E) := leastRep (A e)
  let t (a : V) := divFlow p q s a
  let ca (e : E) := lowerAt (C e) (s e)
  let cb (e : E) := upperAt (C e) (s e)
  let lb (a : V) := lo a-t a/6
  let ub (a : V) := hi a-t a/6
  have eqs (v : V) (hv : v≠ext) : 6*(t v/6)=t v := by
    let d (e : E) := (A e-s e)/6
    have Aeq : A=fun e => s e+6*d e := by
      funext e
      have he := least_res (A e)
      change s e%6=A e%6 at he
      change A e=s e+6*((A e-s e)/6)
      omega
    have h := div₆ v hv
    rw [Aeq,sum_scale] at h
    obtain ⟨z,h⟩ := h
    change t v+6*divFlow p q d v=6*z at h
    omega
  have hlo (e : E) : ca e≤0 ∧ 0≤cb e :=
    (transformed (L:=C e) (r:=s e) (g:=0)).mpr (by simpa using cap_room h3 (A e) (ha e).1)
  have fl (R : Finset V) (hR : ext∉R) : (∑ a∈R,lb a)≤topCut p q ca cb R :=
    cap_clip p q ext L A lo hi ref hf (fun R hR => (abs_le.mp (hB R hR)).2) hK h3 ha div₆
      (fun a ha => (src a ha).1) dups R hR
  have reverse_cross (R : Finset V) (e : E) : crossing q p R e ↔ crossing p q R e := by
    unfold crossing
    tauto
  have fr (R : Finset V) (hR : ext∉R) : (∑ a∈R,-ub a)≤topCut q p ca cb R := by
    have out := cap_clip q p ext L A (fun a => -hi a) (fun a => -lo a) (fun a => -ref a)
      (fun a => ⟨neg_le_neg (hf a).2,neg_le_neg (hf a).1⟩)
      (fun R hR => by
        rw [sum_neg_distrib]
        have h := (abs_le.mp (hB R hR)).1
        omega) hK h3 ha
      (fun a ha => by rw [div_reverse]; exact dvd_neg.mpr (div₆ a ha))
      (fun a ha => by rw [div_reverse]; have h := (src a ha).2; omega)
      (fun R hR ⟨e,he,hK⟩ => by
        obtain ⟨i,j,hne,hi,hKi,hj,hKj⟩ := dups R hR ⟨e,(reverse_cross R e).mp he,hK⟩
        exact ⟨i,j,hne,(reverse_cross R i).mpr hi,hKi,(reverse_cross R j).mpr hj,hKj⟩) R hR
    apply le_trans _ out
    apply sum_le_sum
    intro v hv
    have eq := eqs v (fun e => hR (e ▸ hv))
    change -(hi v-t v/6) ≤ -hi v - (divFlow q p s v)/6
    rw [div_reverse]
    change -(hi v-t v/6)≤ -hi v - (-(t v))/6
    omega
  obtain ⟨f,hF,hD⟩ := cut_feasible p q ext ca cb lb ub (fun e => (hlo e).1.trans (hlo e).2)
    (fun a => sub_le_sub_right ((hf a).1.trans (hf a).2) _) fl fr
  let G (e : E) := s e+6*f e
  refine ⟨G,fun e => ⟨(transformed).mp (hF e),?_⟩,fun v hv => ?_⟩
  · have hh := least_res (A e)
    change s e % 6 = A e % 6 at hh
    change (s e+6*f e)%6=A e%6
    omega
  · have ht := eqs v hv
    obtain ⟨hx,hy⟩ := hD v hv
    change 6*lo v≤divFlow p q (fun e => s e+6*f e) v ∧ divFlow p q (fun e => s e+6*f e) v≤6*hi v
    rw [sum_scale]
    change 6*lo v≤t v+6*divFlow p q f v ∧ t v+6*divFlow p q f v≤6*hi v
    change lo v-t v/6≤divFlow p q f v at hx
    change divFlow p q f v≤hi v-t v/6 at hy
    omega
end Flow

private abbrev Color := Fin 3
private abbrev Coloring := ℕ → ℕ → Color
private abbrev Grid := ℕ → ℕ → ℤ
private abbrev Segments (n m : ℕ) :=
  (Fin n × Fin (m+1)) ⊕ (Fin (n+1) × Fin m)
private abbrev Region (n m h : ℕ) := Option ((Fin n × Fin m) ⊕ Fin h)

private def run (f : ℕ → ℤ) (i n : ℕ) := ∑ j∈range n,f (i+j)
private def start (a : ℕ → ℕ) (i : ℕ) := ∑ j∈range i,a j

private theorem next (a : ℕ → ℕ) (i : ℕ) : start a (i+1)=start a i+a i := by
  unfold start
  rw [sum_range_succ]

private theorem start_zero (a : ℕ → ℕ) : start a 0=0 := by simp [start]

private theorem start_asc {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i < n, 0 < a i)
    {i j : ℕ} (h : i < j) (hj : j ≤ n) : start a i < start a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [next]
    have pos := ha j (by omega)
    by_cases hJ : i=j
    · rw [hJ]
      omega
    · have hh := ih (by omega) (by omega)
      omega

private theorem start_mono {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i < n, 0 < a i)
    {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) : start a i ≤ start a j := by
  rcases h.eq_or_lt with rfl|h
  · rfl
  · exact (start_asc ha h hj).le

private theorem start_reflect {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i < n, 0 < a i)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : start a i ≤ start a j ↔ i ≤ j := by
  exact ⟨fun h => le_of_not_gt (fun e => (not_lt_of_ge h) (start_asc ha e hi)),
    fun h => start_mono ha h hj⟩

private theorem run_append (f : ℕ → ℤ) (x i j : ℕ) :
    run f x (i+j)=run f x i+run f (x+i) j := by
  unfold run
  rw [sum_range_add]
  simp only [Nat.add_assoc]

private theorem run_lengths (f : ℕ → ℤ) (a : ℕ → ℕ) (i k : ℕ) :
    run f (start a i) (start a (i+k)-start a i) =
      ∑ j∈range k, run f (start a (i+j)) (a (i+j)) := by
  have mono (j : ℕ) : start a i ≤ start a (i+j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.add_succ,next]; omega
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.add_succ,next,show start a (i+k)+a (i+k)-start a i=
      (start a (i+k)-start a i)+a (i+k) by have := mono k; omega,
      run_append,ih,sum_range_succ]
    have h := mono k
    have eq : start a i+(start a (i+k)-start a i)=start a (i+k) := by omega
    rw [eq]

private theorem unit_sum (d : ℕ → ℤ) (t n : ℕ) (h : ∀ i < n, |d (t+i)|=1) :
    |run d t n|≤(n:ℤ) ∧ (run d t n)%2=(n:ℤ)%2 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hd := h n (Nat.lt_succ_self n)
    rw [abs_eq (show (0:ℤ)≤1 by omega)] at hd
    have h₀ := abs_le.mp ha
    rw [run,sum_range_succ]
    change |run d t n+d (t+n)|≤_ ∧ (run d t n+d (t+n))%2=_
    exact ⟨abs_le.mpr (by omega),by omega⟩

private def jump (a b : Color) : ℤ := if (a.val+1)%3=b.val then 1 else -1
private def hz (f : Coloring) : Grid := fun x y => jump (f x y) (f (x+1) y)
private def vz (f : Coloring) : Grid := fun x y => jump (f x y) (f x (y+1))
private theorem jump_unit (a b : Color) : |jump a b|=1 := by unfold jump; split <;> norm_num
private theorem jump_mod : ∀ a b : Color, a≠b →
    (jump a b - ((b.val:ℤ)-(a.val:ℤ)))%3=0 := by decide +kernel

private theorem path_mod (f : ℕ → Color) (s n : ℕ) (hf : ∀ i < n, f (s+i)≠f (s+i+1)) :
    (run (fun x => jump (f x) (f (x+1))) s n)%3=((f (s+n)).val-(f s).val:ℤ)%3 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have pp := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hh := jump_mod (f (s+n)) (f (s+n+1)) (hf n (Nat.lt_succ_self n))
    rw [run,sum_range_succ]
    change (run (fun x => jump (f x) (f (x+1))) s n+jump (f (s+n)) (f (s+n+1)))%3=_
    rw [show s+(n+1)=s+n+1 by omega]
    omega

private def curl (h v : Grid) (x y : ℕ) := h x y+v (x+1) y-h x (y+1)-v x y

private def ringSum (h v : Grid) (x y a b : ℕ) :=
  run (fun u => h u y) x a - run (fun u => h u (y+b)) x a +
    (run (v (x+a)) y b-run (v x) y b)

private theorem ring_x (h v : Grid) (x y a b c : ℕ) :
    ringSum h v x y (a+b) c=ringSum h v x y a c+ringSum h v (x+a) y b c := by
  unfold ringSum
  rw [run_append,run_append,Nat.add_assoc]
  ring

private theorem ring_y (h v : Grid) (x y a b c : ℕ) :
    ringSum h v x y a (b+c)=ringSum h v x y a b+ringSum h v x (y+b) a c := by
  unfold ringSum
  rw [run_append,run_append,Nat.add_assoc]
  ring

private theorem ring_square (h v : Grid) (x y : ℕ) : ringSum h v x y 1 1 = curl h v x y := by
  simp [ringSum,run,curl]
  ring

private theorem ring_cells (h v : Grid) (x y a b : ℕ) :
    ringSum h v x y a b = ∑ i∈range a,∑ j∈range b,curl h v (x+i) (y+j) := by
  have strip (x b : ℕ) : ringSum h v x y 1 b=∑ j∈range b,curl h v x (y+j) := by
    induction b with
    | zero => simp [ringSum,run]
    | succ b ih => rw [ring_y,ring_square,ih,sum_range_succ]
  induction a with
  | zero => simp [ringSum,run]
  | succ a ih => rw [ring_x,strip,ih,sum_range_succ]

private theorem cell_flat : ∀ a b c d : Color, a≠b → b≠d → c≠d → a≠c →
    jump a b+jump b d-jump c d-jump a c=0 := by decide +kernel

private structure Holes (n m h : ℕ) where
  left : Fin h → ℕ
  right : Fin h → ℕ
  bot : Fin h → ℕ
  top : Fin h → ℕ
  room : ∀ q, 0 < left q ∧ left q < right q ∧ right q < n ∧ 0 < bot q ∧ bot q < top q ∧ top q < m
  sep : ∀ q r, q≠r → right q < left r ∨ right r < left q ∨ top q < bot r ∨ top r < bot q

private def hiddenCell {n m h : ℕ} (D : Holes n m h) (q : Fin h) (i j : ℕ) :=
  D.left q ≤ i ∧ i < D.right q ∧ D.bot q ≤ j ∧ j < D.top q

private theorem hidden_unique {n m h : ℕ} (D : Holes n m h) {q r : Fin h} {i j : ℕ}
    (hq : hiddenCell D q i j) (hr : hiddenCell D r i j) : q=r := by
  by_contra hn
  have he := D.sep q r hn
  unfold hiddenCell at *
  omega

private def inMesh {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (x y : ℕ) :=
  ∀ q : Fin h, ¬ (start a (D.left q) < x ∧ x < start a (D.right q) ∧
    start b (D.bot q) < y ∧ y < start b (D.top q))

private def cellGood {n m h : ℕ} (D : Holes n m h) (i j : ℕ) :=
  ∀ q : Fin h, ¬ hiddenCell D q i j

private theorem intact_box {n m h : ℕ} (D : Holes n m h) {a b : ℕ → ℕ} (ha : ∀ i < n, 0 < a i) (hb : ∀ j < m, 0 < b j)
    {i j u v : ℕ} (hi : i < n) (hj : j < m) (hu : u ≤ a i) (hv : v ≤ b j)
    (hG : cellGood D i j) : inMesh D a b (start a i+u) (start b j+v) := by
  intro q h
  have p := D.room q
  have x₁ : D.left q ≤ i := by
    by_contra! e
    have he := start_mono ha (show i+1≤D.left q by omega) (by omega : D.left q≤n)
    rw [next] at he
    omega
  have x₂ : i<D.right q := by
    by_contra! e
    have he := start_mono ha e hi.le
    omega
  have y₁ : D.bot q ≤ j := by
    by_contra! e
    have he := start_mono hb (show j+1 ≤ D.bot q by omega) (by omega : D.bot q ≤ m)
    rw [next] at he
    omega
  have y₂ : j<D.top q := by
    by_contra! e
    have he := start_mono hb e hj.le
    omega
  exact hG q ⟨x₁,x₂,y₁,y₂⟩

private noncomputable def faceAt {n m h : ℕ} (D : Holes n m h) (i j : ℕ) : Region n m h := by
  classical
  exact if hj : i < n ∧ j < m then if hn : ∃ q,hiddenCell D q i j then some (.inr hn.choose)
    else some (.inl (⟨i,hj.1⟩,⟨j,hj.2⟩)) else none

private theorem face_hole {n m h : ℕ} (D : Holes n m h) (q : Fin h) (i j : ℕ) :
    faceAt D i j=some (.inr q) ↔ hiddenCell D q i j := by
  classical
  constructor
  · intro h
    unfold faceAt at h
    split at h
    · split at h
      · rename_i he
        have e := Sum.inr.inj (Option.some.inj h)
        exact e ▸ he.choose_spec
      · simp at h
    · simp at h
  · intro h
    have p := D.room q
    have state : i < n ∧ j < m := by unfold hiddenCell at h; omega
    have he : ∃ q,hiddenCell D q i j := ⟨q,h⟩
    unfold faceAt
    rw [dite_eq_left state,dite_eq_left he,hidden_unique D he.choose_spec h]

private theorem face_intact {n m h : ℕ} (D : Holes n m h) (p : Fin n × Fin m) (i j : ℕ) :
    faceAt D i j=some (.inl p) ↔ i=p.1.val ∧ j=p.2.val ∧ cellGood D i j := by
  classical
  unfold faceAt
  split
  · split
    · constructor
      · simp
      · rintro ⟨_,_,hg⟩
        exact (hg _ (Exists.choose_spec ‹∃ q,hiddenCell D q i j›)).elim
    · have hg : cellGood D i j := fun q h => ‹¬∃ q,hiddenCell D q i j› ⟨q,h⟩
      constructor
      · intro h
        have e := Sum.inl.inj (Option.some.inj h)
        exact ⟨congrArg (fun p : Fin n×Fin m => p.1.val) e,congrArg (fun p : Fin n×Fin m => p.2.val) e,hg⟩
      · rintro ⟨h₁,h₂,_⟩
        exact congrArg (fun p : Fin n×Fin m => some (Sum.inl p)) (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  · simp only [reduceCtorEq,false_iff]
    rintro ⟨rfl,rfl,_⟩
    exact ‹¬(p.1.val < n ∧ p.2.val < m)› ⟨p.1.isLt,p.2.isLt⟩

private noncomputable def fromEdge {n m h : ℕ} (D : Holes n m h) : Segments n m → Region n m h
  | .inl e => faceAt D e.1.val e.2.val
  | .inr e => if e.1.val=0 then none else faceAt D (e.1.val-1) e.2.val
private noncomputable def intoEdge {n m h : ℕ} (D : Holes n m h) : Segments n m → Region n m h
  | .inl e => if e.2.val=0 then none else faceAt D e.1.val (e.2.val-1)
  | .inr e => faceAt D e.1.val e.2.val

private def across {n m : ℕ} (a b : ℕ → ℕ) : Segments n m → ℕ
  | .inl e => a e.1.val
  | .inr e => b e.2.val

private def readEdge {n m : ℕ} (h v : Grid) : Segments n m → ℤ
  | .inl e => h e.1.val e.2.val
  | .inr e => v e.1.val e.2.val

private def originalH (a b : ℕ → ℕ) (f : Coloring) : Grid :=
  fun i j => run (fun x => hz f x (start b j)) (start a i) (a i)
private def originalV (a b : ℕ → ℕ) (f : Coloring) : Grid :=
  fun i j => run (vz f (start a i)) (start b j) (b j)

private theorem original_ring (a b : ℕ → ℕ) (f : Coloring) (i j u v : ℕ) :
    ringSum (originalH a b f) (originalV a b f) i j u v =
    ringSum (hz f) (vz f) (start a i) (start b j)
      (start a (i+u)-start a i) (start b (j+v)-start b j) := by
  have ordering (a : ℕ → ℕ) (x c : ℕ) : start a x ≤ start a (x+c) := by
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.add_succ,next]; omega
  unfold ringSum
  rw [Nat.add_sub_of_le (ordering a i u),Nat.add_sub_of_le (ordering b j v)]
  rw [run_lengths,run_lengths,run_lengths,run_lengths]
  rfl

private theorem line_cross (F : ℕ → Prop) {M k : ℕ} (hk : k≤M) (h : F k ↔ ¬F (k+1))
    (he : F 0 ↔ F (M+1)) :
    ∃ l≤M, l≠k ∧ (F l ↔ ¬ F (l+1)) := by
  classical
  by_contra hn
  have hh (l : ℕ) (hl : l≤M) (hL : l≠k) : F l ↔ F (l+1) := by
    by_contra! hr
    exact hn ⟨l,hl,hL,by tauto⟩
  have below (l : ℕ) (hl : l≤k) : F l ↔ F 0 := by
    induction l with
    | zero => rfl
    | succ l ih => exact (hh l (by omega) (by omega)).symm.trans (ih (by omega))
  have above (l : ℕ) (hl : l≤M-k) : F (k+1+l) ↔ F (k+1) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.add_succ]
      exact (hh (k+1+l) (by omega) (by omega)).symm.trans (ih (by omega))
  have e := above (M-k) (by omega)
  rw [show k+1+(M-k)=M+1 by omega] at e
  have z := below k le_rfl
  tauto

private theorem dual_repeat {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (K : ℕ) (R : Finset (Region n m h))
    (hR : none ∉ R) (hs : ∃ e, crossing (fromEdge D) (intoEdge D) R e ∧ K<across a b e) :
    ∃ i j, i≠j ∧ crossing (fromEdge D) (intoEdge D) R i ∧ K<across a b i ∧
      crossing (fromEdge D) (intoEdge D) R j ∧ K<across a b j := by
  classical
  obtain ⟨e,he,heL⟩ := hs
  cases e with
  | inl e =>
    let F (k : ℕ) : Prop := (if k=0 then none else faceAt D e.1.val (k-1))∈R
    have swap (k : Fin (m+1)) : crossing (fromEdge D) (intoEdge D) R (.inl (e.1,k)) ↔
        (F k.val ↔ ¬ F (k.val+1)) := by
      unfold crossing fromEdge intoEdge F
      simp
      tauto
    have hb : F 0 ↔ F (m+1) := by simp [F,faceAt,hR]
    obtain ⟨l,hl,hL,hC⟩ := line_cross F (show e.2.val ≤ m by omega) ((swap e.2).mp he) hb
    refine ⟨.inl e,.inl (e.1,⟨l,by omega⟩),?_,he,heL,(swap ⟨l,by omega⟩).mpr hC,heL⟩
    intro eq
    exact hL (congrArg (fun p : Fin n×Fin (m+1) => p.2.val) (Sum.inl.inj eq)).symm
  | inr e =>
    let F (k : ℕ) : Prop := (if k=0 then none else faceAt D (k-1) e.2.val)∈R
    have swap (k : Fin (n+1)) : crossing (fromEdge D) (intoEdge D) R (.inr (k,e.2)) ↔
        (F k.val ↔ ¬ F (k.val+1)) := by
      unfold crossing fromEdge intoEdge F
      simp
      tauto
    have hb : F 0 ↔ F (n+1) := by simp [F,faceAt,hR]
    obtain ⟨l,hl,hL,hC⟩ := line_cross F (show e.1.val ≤ n by omega) ((swap e.1).mp he) hb
    refine ⟨.inr e,.inr (⟨l,by omega⟩,e.2),?_,he,heL,(swap ⟨l,by omega⟩).mpr hC,heL⟩
    intro eq
    exact hL (congrArg (fun p : Fin (n+1)×Fin m => p.1.val) (Sum.inr.inj eq)).symm

private theorem flag_hor {n m h : ℕ} (D : Holes n m h) (w : (Fin n × Fin m) ⊕ Fin h)
    (i : Fin n) (j : Fin (m+1)) :
    flag (fromEdge D (.inl (i,j))) (some w)-flag (intoEdge D (.inl (i,j))) (some w) =
      flag (faceAt D i.val j.val) (some w)-
        (if j.val=0 then 0 else flag (faceAt D i.val (j.val-1)) (some w)) := by
  simp only [fromEdge,intoEdge]
  split <;> simp [*,flag]

private theorem flag_ver {n m h : ℕ} (D : Holes n m h) (w : (Fin n × Fin m) ⊕ Fin h)
    (i : Fin (n+1)) (j : Fin m) :
    flag (fromEdge D (.inr (i,j))) (some w)-flag (intoEdge D (.inr (i,j))) (some w) =
      (if i.val=0 then 0 else flag (faceAt D (i.val-1) j.val) (some w))-
        flag (faceAt D i.val j.val) (some w) := by
  simp only [fromEdge,intoEdge]
  split <;> simp [*,flag]

private theorem diff_shift (M : ℕ) (c f : ℕ → ℤ) (h : c M=0) :
    (∑ j∈range (M+1),(c j - (if j=0 then 0 else c (j-1)))*f j) =
      ∑ j∈range M,c j*(f j-f (j+1)) := by
  simp only [sub_mul,sum_sub_distrib]
  rw [sum_range_succ, h,zero_mul,add_zero,sum_range_succ']
  simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_true,zero_mul,add_zero,mul_sub,sum_sub_distrib]

private theorem fin_prod_sum (d e : ℕ) (F : ℕ → ℕ → ℤ) :
    (∑ i : Fin d,∑ j : Fin e,F i.val j.val)=∑ i∈range d,∑ j∈range e,F i j := by
  calc
    _ = ∑ i : Fin d,∑ j∈range e,F i.val j :=
      sum_congr rfl (fun i _ => Fin.sum_univ_eq_sum_range (F i.val) e)
    _ = _ := Fin.sum_univ_eq_sum_range (fun i => ∑ j∈range e,F i j) d

private theorem divergence_cells {n m h : ℕ} (D : Holes n m h) (w : (Fin n×Fin m) ⊕ Fin h)
    (H V : Grid) :
    divFlow (fromEdge D) (intoEdge D) (readEdge H V) (some w) =
      ∑ i∈range n,∑ j∈range m,flag (faceAt D i j) (some w)*curl H V i j := by
  classical
  unfold divFlow
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,readEdge,flag_hor,flag_ver]
  rw [fin_prod_sum n (m+1) (fun i j =>
    (flag (faceAt D i j) (some w)-(if j=0 then 0 else flag (faceAt D i (j-1)) (some w)))*H i j),
    fin_prod_sum (n+1) m (fun i j =>
    ((if i=0 then 0 else flag (faceAt D (i-1) j) (some w))-flag (faceAt D i j) (some w))*V i j)]
  have ho (i : ℕ) := diff_shift m (fun j => flag (faceAt D i j) (some w)) (H i) (by simp [flag,faceAt])
  have ve (j : ℕ) := diff_shift n (fun i => flag (faceAt D i j) (some w)) (fun i => V i j) (by simp [flag,faceAt])
  have Hsum :
      (∑ i∈range n, ∑ j∈range (m+1), (flag (faceAt D i j) (some w)-
        (if j=0 then 0 else flag (faceAt D i (j-1)) (some w)))*H i j)
      = ∑ i∈range n,∑ j∈range m,flag (faceAt D i j) (some w)*(H i j-H i (j+1)) :=
    sum_congr rfl (fun i _ => ho i)
  rw [Hsum]
  rw [sum_comm (s:=range (n+1)) (t:=range m)]
  have Vsum :
      (∑ j∈range m, ∑ i∈range (n+1), ((if i=0 then 0 else flag (faceAt D (i-1) j) (some w))-
        flag (faceAt D i j) (some w))*V i j) =
      ∑ j∈range m,∑ i∈range n,flag (faceAt D i j) (some w)*(V (i+1) j-V i j) := by
    apply sum_congr rfl
    intro j _
    trans -(∑ i∈range (n+1), (flag (faceAt D i j) (some w) -
      (if i=0 then 0 else flag (faceAt D (i-1) j) (some w)))*V i j)
    · rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      ring
    · rw [ve]
      rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      ring
  rw [Vsum,sum_comm (s:=range m) (t:=range n),←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold curl
  ring

private theorem one_face {n m h : ℕ} (D : Holes n m h) (p : Fin n×Fin m) (H V : Grid) :
    divFlow (fromEdge D) (intoEdge D) (readEdge H V) (some (.inl p)) =
      @ite ℤ (cellGood D p.1.val p.2.val) (Classical.propDecidable _) (curl H V p.1.val p.2.val) 0 := by
  classical
  rw [divergence_cells]
  rw [sum_eq_single p.1.val]
  · rw [sum_eq_single p.2.val]
    · by_cases h : cellGood D p.1.val p.2.val
      · have e := (face_intact D p p.1.val p.2.val).mpr ⟨rfl,rfl,h⟩
        simp [flag,e,h]
      · have e : faceAt D p.1.val p.2.val≠some (.inl p) := fun z => h ((face_intact D p ..).mp z).2.2
        simp [flag,e,h]
    · intro j _ hj
      have ne : faceAt D p.1.val j≠some (.inl p) := fun e => hj ((face_intact D p ..).mp e).2.1
      simp [flag,ne]
    · intro h
      exact (h (mem_range.mpr p.2.isLt)).elim
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    have ne : faceAt D i j≠some (.inl p) := fun e => hi ((face_intact D p ..).mp e).1
    simp [flag,ne]
  · intro h
    exact (h (mem_range.mpr p.1.isLt)).elim

private theorem restrict_window (F : ℕ → ℤ) (N i j : ℕ) (hi : i≤j) (hj : j≤N) :
    (∑ k∈range N, if i ≤ k ∧ k < j then F k else 0) = ∑ k∈range (j-i), F (i+k) := by
  rcases Nat.le.dest hj with ⟨s,hs⟩
  rw [←hs,sum_range_add]
  have ez : (∑ k∈range s, if i ≤ j+k ∧ j+k < j then F (j+k) else 0) = 0 := by simp
  rw [ez,add_zero,show range j = range (i+(j-i)) by rw [Nat.add_sub_of_le hi],sum_range_add]
  have e₁ : (∑ k∈range i, if i ≤ k ∧ k < j then F k else 0) = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [mem_range] at hk
    simp [Nat.not_le_of_lt hk]
  rw [e₁,zero_add]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [if_pos (by omega)]

private theorem hole_face {n m h : ℕ} (D : Holes n m h) (q : Fin h) (H V : Grid) :
    divFlow (fromEdge D) (intoEdge D) (readEdge H V) (some (.inr q)) =
    ringSum H V (D.left q) (D.bot q) (D.right q-D.left q) (D.top q-D.bot q) := by
  classical
  rw [divergence_cells,ring_cells]
  have hr := D.room q
  simp only [flag,face_hole,hiddenCell,ite_mul,one_mul,zero_mul]
  calc
    _ = ∑ i∈range n, if D.left q ≤ i ∧ i < D.right q then
        ∑ j∈range (D.top q-D.bot q),curl H V i (D.bot q+j) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : D.left q ≤ i ∧ i < D.right q
      · simp only [hi.1,hi.2,true_and,if_true]
        exact restrict_window _ _ _ _ hr.2.2.2.2.1.le hr.2.2.2.2.2.le
      · simp [hi,show ∀ j, ¬ (D.left q ≤ i ∧ i < D.right q ∧ D.bot q ≤ j ∧ j < D.top q)
            from fun _ h => hi ⟨h.1,h.2.1⟩]
    _ = _ := restrict_window _ _ _ _ hr.2.1.le hr.2.2.1.le

private theorem bracket {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i < n, 0 < a i) {x : ℕ}
    (hx : x < start a n) : ∃ i < n, start a i ≤ x ∧ x < start a (i+1) := by
  induction n with
  | zero => simp [start] at hx
  | succ n ih =>
    by_cases h : x < start a n
    · obtain ⟨i,hi,hx,hy⟩ := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi)) h
      exact ⟨i,by omega,hx,hy⟩
    · exact ⟨n,by omega,by omega,hx⟩

private theorem bracket_weak {n : ℕ} {a : ℕ → ℕ} (hn : 0 < n) (ha : ∀ i < n,0 < a i) {x : ℕ}
    (hx : x ≤ start a n) : ∃ i < n, start a i ≤ x ∧ x ≤ start a (i+1) := by
  rcases hx.eq_or_lt with h|h
  · refine ⟨n-1,by omega,?_,?_⟩
    · rw [h]
      exact start_mono ha (by omega) le_rfl
    · rw [show n-1+1=n by omega,h]
  · obtain ⟨i,hi,hx,h₁⟩ := bracket ha h
    exact ⟨i,hi,hx,h₁.le⟩

private theorem bracket_touch {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i < n, 0 < a i)
    {i k x : ℕ} (hi : i < n) (hk : k < n) (hx : start a i ≤ x ∧ x ≤ start a (i+1))
    (hy : start a k ≤ x ∧ x ≤ start a (k+1)) (e : i < k) :
    k=i+1 ∧ x=start a k := by
  have p := start_mono ha (show i+1≤k by omega) hk.le
  have q := (start_reflect ha (show k≤n by omega) (show i+1≤n by omega)).mp (hy.1.trans hx.2)
  exact ⟨by omega,by omega⟩

private def Box {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (i j x X y Y : ℕ) :=
  i < n ∧ j < m ∧ cellGood D i j ∧ start a i ≤ x ∧ X ≤ start a (i+1) ∧ start b j ≤ y ∧ Y ≤ start b (j+1)

private theorem bot_good {n m h : ℕ} (D : Holes n m h) {i j : ℕ} (q : Fin h)
    (hh : hiddenCell D q i j) : cellGood D i (D.bot q-1) := by
  intro r hr
  have p := D.room q
  unfold hiddenCell at hh hr
  have hne : q≠r := fun he => by subst r; omega
  have hs := D.sep q r hne
  omega

private theorem top_good {n m h : ℕ} (D : Holes n m h) {i j : ℕ} (q : Fin h)
    (hh : hiddenCell D q i j) : cellGood D i (D.top q) := by
  intro r hr
  unfold hiddenCell at hh hr
  have hne : q≠r := fun he => by subst r; omega
  have hs := D.sep q r hne
  omega

private def flipped {n m h : ℕ} (D : Holes n m h) : Holes m n h where
  left := D.bot
  right := D.top
  bot := D.left
  top := D.right
  room := fun q => by have p := D.room q; tauto
  sep := fun q r h => by have p := D.sep q r h; tauto

private theorem flip_cell {n m h : ℕ} (D : Holes n m h) (i j : ℕ) :
    cellGood (flipped D) j i ↔ cellGood D i j := by
  constructor <;> intro h q he <;> apply h q <;> unfold hiddenCell flipped at * <;> tauto

private theorem flip_mesh {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (x y : ℕ) :
    inMesh (flipped D) b a y x ↔ inMesh D a b x y := by
  constructor <;> intro h q he <;> apply h q <;> dsimp [flipped] at * <;> tauto

private theorem left_good {n m h : ℕ} (D : Holes n m h) {i j : ℕ} (q : Fin h)
    (hh : hiddenCell D q i j) : cellGood D (D.left q-1) j :=
  (flip_cell D ..).mp (bot_good (flipped D) q ⟨hh.2.2.1,hh.2.2.2,hh.1,hh.2.1⟩)

private theorem right_good {n m h : ℕ} (D : Holes n m h) {i j : ℕ} (q : Fin h)
    (hh : hiddenCell D q i j) : cellGood D (D.right q) j :=
  (flip_cell D ..).mp (top_good (flipped D) q ⟨hh.2.2.1,hh.2.2.2,hh.1,hh.2.1⟩)

private theorem hor_box {n m h : ℕ} (D : Holes n m h) {a b : ℕ → ℕ} (ha : ∀ i < n, 0 < a i)
    (hb : ∀ j < m, 0 < b j) (hm : 0 < m)
    (width : ∀ q, start a (D.left q)+2 ≤ start a (D.right q))
    {x y : ℕ} (hx : x < start a n) (hy : y ≤ start b m)
    (h₁ : inMesh D a b x y) (h₂ : inMesh D a b (x+1) y) :
    ∃ i j, Box D a b i j x (x+1) y y := by
  classical
  obtain ⟨i,hi,xi,xi'⟩ := bracket ha hx
  obtain ⟨j,hj,yj,yj'⟩ := bracket_weak hm hb hy
  by_cases hg : cellGood D i j
  · exact ⟨i,j,hi,hj,hg,xi,by omega,yj,yj'⟩
  simp only [cellGood,not_forall,not_not] at hg
  obtain ⟨q,hq⟩ := hg
  have p := D.room q
  have xl := (start_mono ha hq.1 hi.le).trans xi
  have xr := (Nat.succ_le_of_lt xi').trans (start_mono ha (by have := hq.2.1; omega) p.2.2.1.le)
  have yl := (start_mono hb hq.2.2.1 hj.le).trans yj
  have yr := yj'.trans (start_mono hb (by have := hq.2.2.2; omega) p.2.2.2.2.2.le)
  by_cases hb₀ : y=start b (D.bot q)
  · have hJ : D.bot q-1+1=D.bot q := by omega
    refine ⟨i,D.bot q-1,hi,by omega,bot_good D q hq,xi,by omega,?_,by rw [hJ,hb₀]⟩
    rw [hb₀]
    exact start_mono hb (by omega) (by omega)
  by_cases ht₀ : y=start b (D.top q)
  · refine ⟨i,D.top q,hi,p.2.2.2.2.2,top_good D q hq,xi,by omega,ht₀.ge,?_⟩
    rw [ht₀]
    exact start_mono hb (by omega) (by omega)
  have x₁ := h₁ q
  have x₂ := h₂ q
  have ww := width q
  omega

private theorem ver_box {n m h : ℕ} (D : Holes n m h) {a b : ℕ → ℕ} (ha : ∀ i < n, 0 < a i)
    (hb : ∀ j < m, 0 < b j) (hn : 0 < n)
    (width : ∀ q, start b (D.bot q)+2 ≤ start b (D.top q))
    {x y : ℕ} (hx : x ≤ start a n) (hy : y < start b m)
    (h₁ : inMesh D a b x y) (h₂ : inMesh D a b x (y+1)) :
    ∃ i j, Box D a b i j x x y (y+1) := by
  obtain ⟨j,i,hi,hj,hg,h₃,h₄,h₅,h₆⟩ := hor_box (flipped D) hb ha hn width hy hx
    ((flip_mesh D a b ..).mpr h₁) ((flip_mesh D a b ..).mpr h₂)
  exact ⟨i,j,hj,hi,(flip_cell D i j).mp hg,h₅,h₆,h₃,h₄⟩

private theorem at_corner {n m h : ℕ} (D : Holes n m h) {a b : ℕ → ℕ} (ha : ∀ i < n, 0 < a i)
    (hb : ∀ j < m, 0 < b j) {i j x y : ℕ}
    (hi : i ≤ n) (hj : j ≤ m)
    (hh : Box D a b x y (start a i) (start a i) (start b j) (start b j)) :
    (i=x ∨ i=x+1) ∧ (j=y ∨ j=y+1) := by
  obtain ⟨hx,hy,_,h₁,h₂,h₃,h₄⟩ := hh
  have e₁ := (start_reflect ha hx.le hi).mp h₁
  have e₂ := (start_reflect ha hi (by omega)).mp h₂
  have e₃ := (start_reflect hb hy.le hj).mp h₃
  have e₄ := (start_reflect hb hj (by omega)).mp h₄
  omega

private theorem point_box {n m h : ℕ} (D : Holes n m h) {a b : ℕ → ℕ} (ha : ∀ i < n, 0 < a i)
    (hb : ∀ j < m, 0 < b j) (hn : 0 < n) (hm : 0 < m) {x y : ℕ}
    (hx : x ≤ start a n) (hy : y ≤ start b m)
    (hM : inMesh D a b x y) : ∃ i j, Box D a b i j x x y y := by
  classical
  obtain ⟨i,hi,xi,xi'⟩ := bracket_weak hn ha hx
  obtain ⟨j,hj,yj,yj'⟩ := bracket_weak hm hb hy
  by_cases hg : cellGood D i j
  · exact ⟨i,j,hi,hj,hg,xi,xi',yj,yj'⟩
  simp only [cellGood,not_forall,not_not] at hg
  obtain ⟨q,hq⟩ := hg
  have p := D.room q
  have xl := (start_mono ha hq.1 hi.le).trans xi
  have xr := xi'.trans (start_mono ha (by have := hq.2.1; omega) p.2.2.1.le)
  have yl := (start_mono hb hq.2.2.1 hj.le).trans yj
  have yr := yj'.trans (start_mono hb (by have := hq.2.2.2; omega) p.2.2.2.2.2.le)
  by_cases eq : x=start a (D.left q)
  · have hh : D.left q-1+1=D.left q := by omega
    refine ⟨D.left q-1,j,by omega,hj,left_good D q hq,?_,by rw [hh,eq],yj,yj'⟩
    rw [eq]
    exact start_mono ha (by omega) (by omega)
  by_cases eq' : x=start a (D.right q)
  · refine ⟨D.right q,j,p.2.2.1,hj,right_good D q hq,eq'.ge,?_,yj,yj'⟩
    rw [eq']
    exact start_mono ha (by omega) (by omega)
  by_cases eq₀ : y=start b (D.bot q)
  · have hh : D.bot q-1+1=D.bot q := by omega
    refine ⟨i,D.bot q-1,hi,by omega,bot_good D q hq,xi,xi',?_,by rw [hh,eq₀]⟩
    rw [eq₀]
    exact start_mono hb (by omega) (by omega)
  have eq₁ : y=start b (D.top q) := by have hh := hM q; omega
  refine ⟨i,D.top q,hi,p.2.2.2.2.2,top_good D q hq,xi,xi',eq₁.ge,?_⟩
  rw [eq₁]
  exact start_mono hb (by omega) (by omega)

private def ridge (L R W u : ℤ) := min (L+u) (R+W-u)
private def roof (A B C D W H u v : ℤ) :=
  min (ridge A B W u+v) (ridge C D W u+H-v)

private theorem ridge_zero {L R W : ℤ} (h : |R-L| ≤ W) : ridge L R W 0=L := by
  have h' := abs_le.mp h
  unfold ridge
  omega

private theorem ridge_end {L R W : ℤ} (h : |R-L| ≤ W) : ridge L R W W=R := by
  have h' := abs_le.mp h
  unfold ridge
  omega

private theorem ridge_gap {L R L' R' W H : ℤ} (u : ℤ) (h₁ : |L'-L|≤H) (h₂ : |R'-R|≤H) :
    |ridge L' R' W u-ridge L R W u|≤H := by
  have h₁ := abs_le.mp h₁
  have h₂ := abs_le.mp h₂
  apply abs_le.mpr
  unfold ridge
  omega

private theorem ridge_mod (L R W u : ℤ) (h : (R-L)%2=W%2) :
    ridge L R W u%2=(L+u)%2 := by unfold ridge; omega

private theorem roof_step_x (A B C D W H u v : ℤ) :
    |roof A B C D W H (u+1) v-roof A B C D W H u v|≤1 := by
  have e (X Y : ℤ) : -1 ≤ ridge X Y W (u+1)-ridge X Y W u ∧
      ridge X Y W (u+1)-ridge X Y W u ≤ 1 := by unfold ridge; omega
  have e₁ := e A B
  have e₂ := e C D
  apply abs_le.mpr
  unfold roof
  omega

private theorem roof_step_y (A B C D W H u v : ℤ) :
    |roof A B C D W H u (v+1)-roof A B C D W H u v|≤1 := by
  apply abs_le.mpr
  unfold roof
  omega

private theorem roof_mod (A B C D W H u v : ℤ)
    (hab : (B-A)%2 = W%2) (hcd : (D-C)%2 = W%2) (hac : (C-A)%2 = H%2) :
    roof A B C D W H u v % 2 = (A+u+v)%2 := by
  have h₁ := ridge_mod A B W u hab
  have h₂ := ridge_mod C D W u hcd
  unfold roof
  omega

private theorem roof_down {A B C D W H : ℤ} (u : ℤ) (h₁ : |C-A|≤H) (h₂ : |D-B|≤H) :
    roof A B C D W H u 0 = ridge A B W u := by
  have hh := abs_le.mp (ridge_gap u h₁ h₂ (W:=W))
  unfold roof
  omega

private theorem roof_up {A B C D W H : ℤ} (u : ℤ) (h₁ : |C-A|≤H) (h₂ : |D-B|≤H) :
    roof A B C D W H u H = ridge C D W u := by
  have hh := abs_le.mp (ridge_gap u h₁ h₂ (W:=W))
  unfold roof
  omega

private theorem roof_left {A B C D W H : ℤ} (v : ℤ) (h₁ : |B-A|≤W) (h₂ : |D-C|≤W) :
    roof A B C D W H 0 v = ridge A C H v := by unfold roof; rw [ridge_zero h₁,ridge_zero h₂]; rfl

private theorem roof_right {A B C D W H : ℤ} (v : ℤ) (h₁ : |B-A|≤W) (h₂ : |D-C|≤W) :
    roof A B C D W H W v = ridge B D H v := by unfold roof; rw [ridge_end h₁,ridge_end h₂]; rfl

private def hue (z : ℤ) : Color := ⟨(z%3).toNat,by omega⟩
private theorem hue_mod (z : ℤ) : ((hue z).val:ℤ)=z%3 := by unfold hue; simp; omega
private theorem same_hue (u v : ℤ) (h : u%3=v%3) : hue u=hue v := by
  apply Fin.ext
  simp only [hue,h]

private theorem hue_anchor (u : ℤ) (p : Color) (h : u%3=(p.val:ℤ)%3) : hue u=p := by
  rw [same_hue u p.val h]
  apply Fin.ext
  have hp := p.isLt
  have h := hue_mod p.val
  omega

private theorem jump_hue {u v : ℤ} (e : |v-u|=1) :
    hue u ≠ hue v ∧ jump (hue u) (hue v)=v-u := by
  have se := (abs_eq (show (0:ℤ)≤1 by omega)).mp e
  have hu := hue_mod u
  have hv := hue_mod v
  constructor
  · intro he
    rw [he] at hu
    omega
  · unfold jump
    split <;> rename_i h
    · omega
    · have e : ((hue u).val+1)%3 ≠ (hue v).val := h
      omega

private def edgeOK (n : ℕ) (g : ℤ) := |g|≤(n:ℤ) ∧ g%2=(n:ℤ)%2
private def toneOK (c d : Color) (g : ℤ) := (g+(c.val:ℤ))%3=(d.val:ℤ)%3

private structure Tile (a b : ℕ → ℕ) (C : Coloring) (H V : Grid) (i j : ℕ) : Prop where
  down : edgeOK (a i) (H i j)
  up : edgeOK (a i) (H i (j+1))
  left : edgeOK (b j) (V i j)
  right : edgeOK (b j) (V (i+1) j)
  flat : curl H V i j=0
  toneDown : toneOK (C i j) (C (i+1) j) (H i j)
  toneUp : toneOK (C i (j+1)) (C (i+1) (j+1)) (H i (j+1))
  toneLeft : toneOK (C i j) (C i (j+1)) (V i j)
  toneRight : toneOK (C (i+1) j) (C (i+1) (j+1)) (V (i+1) j)

private def datum (C : Coloring) (i j : ℕ) : ℤ := (C i j).val

private def peak (a b : ℕ → ℕ) (C : Coloring) (H V : Grid) (i j x y : ℕ) :=
  roof (datum C i j) (datum C i j+H i j) (datum C i j+V i j)
    (datum C i j+H i j+V (i+1) j) (a i) (b j)
    ((x:ℤ)-start a i) ((y:ℤ)-start b j)

private theorem tile_corners {a b : ℕ → ℕ} {C : Coloring} {H V : Grid} {i j : ℕ}
    (T : Tile a b C H V i j) :
    datum C i j+H i j+V (i+1) j = datum C i j+V i j+H i (j+1) := by
  have h := T.flat
  unfold curl at h
  omega

private theorem peak_down {a b : ℕ → ℕ} {C : Coloring} {H V : Grid} {i j : ℕ}
    (T : Tile a b C H V i j) (x : ℕ) :
    peak a b C H V i j x (start b j)=ridge (datum C i j) (datum C i j+H i j) (a i) ((x:ℤ)-start a i) := by
  unfold peak
  rw [sub_self]
  apply roof_down
  · simpa [edgeOK] using T.left.1
  · simpa [edgeOK] using T.right.1

private theorem peak_up {a b : ℕ → ℕ} {C : Coloring} {H V : Grid} {i j : ℕ}
    (T : Tile a b C H V i j) (x : ℕ) :
    peak a b C H V i j x (start b (j+1))=
      ridge (datum C i j+V i j) (datum C i j+V i j+H i (j+1)) (a i) ((x:ℤ)-start a i) := by
  unfold peak
  rw [next, Nat.cast_add, add_sub_cancel_left]
  rw [roof_up _ (by simpa using T.left.1) (by simpa using T.right.1),tile_corners T]

private theorem peak_left {a b : ℕ → ℕ} {C : Coloring} {H V : Grid} {i j : ℕ}
    (T : Tile a b C H V i j) (y : ℕ) :
    peak a b C H V i j (start a i) y=ridge (datum C i j) (datum C i j+V i j) (b j) ((y:ℤ)-start b j) := by
  unfold peak
  rw [sub_self,tile_corners T]
  apply roof_left
  · simpa using T.down.1
  · simpa using T.up.1

private theorem peak_right {a b : ℕ → ℕ} {C : Coloring} {H V : Grid} {i j : ℕ}
    (T : Tile a b C H V i j) (y : ℕ) :
    peak a b C H V i j (start a (i+1)) y=
      ridge (datum C i j+H i j) (datum C i j+H i j+V (i+1) j) (b j) ((y:ℤ)-start b j) := by
  unfold peak
  rw [next,Nat.cast_add,add_sub_cancel_left]
  have hd : |datum C i j+H i j-datum C i j|≤(a i:ℤ) := by simpa using T.down.1
  have hu : |datum C i j+H i j+V (i+1) j-(datum C i j+V i j)|≤(a i:ℤ) := by
    rw [tile_corners T]
    simpa using T.up.1
  exact roof_right _ hd hu

private theorem peak_parity {a b : ℕ → ℕ} {C : Coloring} {H V : Grid} {i j : ℕ}
    (T : Tile a b C H V i j) (x y : ℕ) :
    peak a b C H V i j x y %2 =
      (datum C i j + ((x:ℤ)-start a i) + ((y:ℤ)-start b j)) % 2 := by
  unfold peak
  apply roof_mod
  · simpa using T.down.2
  · rw [tile_corners T]
    simpa using T.up.2
  · simpa using T.left.2

private theorem peak_step {a b : ℕ → ℕ} {C : Coloring} {H V : Grid} {i j : ℕ}
    (T : Tile a b C H V i j) (x y : ℕ) :
    |peak a b C H V i j (x+1) y-peak a b C H V i j x y|=1 ∧
    |peak a b C H V i j x (y+1)-peak a b C H V i j x y|=1 := by
  have ox := peak_parity T (x+1) y
  have oy := peak_parity T x (y+1)
  have oo := peak_parity T x y
  push_cast at ox oy
  have xx : ((↑(x+1) : ℤ) - start a i) = ((x:ℤ)-start a i)+1 := by push_cast; ring
  have yy : ((↑(y+1) : ℤ) - start b j) = ((y:ℤ)-start b j)+1 := by push_cast; ring
  have bx : |peak a b C H V i j (x+1) y-peak a b C H V i j x y|≤1 := by
    simp only [peak,xx,roof_step_x]
  have by₀ : |peak a b C H V i j x (y+1)-peak a b C H V i j x y|≤1 := by
    simp only [peak,yy,roof_step_y]
  have hx := abs_le.mp bx
  have hy := abs_le.mp by₀
  refine ⟨(abs_eq (show (0:ℤ)≤1 by omega)).mpr (by omega),
    (abs_eq (show (0:ℤ)≤1 by omega)).mpr (by omega)⟩

private theorem peak_vertex {a b : ℕ → ℕ} {C : Coloring} {H V : Grid} {i j : ℕ}
    (T : Tile a b C H V i j) {k l : ℕ} (hk : k=i ∨ k=i+1) (hl : l=j ∨ l=j+1) :
    hue (peak a b C H V i j (start a k) (start b l))=C k l := by
  have te : datum C i j+H i j+V (i+1) j = datum C i j+V i j+H i (j+1) := tile_corners T
  have eb : |datum C i j+H i j-datum C i j|≤(a i:ℤ) := by simpa using T.down.1
  have et : |datum C i j+V i j+H i (j+1)-(datum C i j+V i j)|≤(a i:ℤ) := by simpa using T.up.1
  rcases hk with eh|eh <;> subst k <;> rcases hl with ev|ev <;> subst l
  · rw [peak_down T,sub_self,ridge_zero eb]
    exact hue_anchor _ _ rfl
  · rw [peak_up T,sub_self,ridge_zero et]
    apply hue_anchor
    have h := T.toneLeft
    unfold toneOK datum at *
    omega
  · rw [peak_down T,next,Nat.cast_add,add_sub_cancel_left,ridge_end eb]
    apply hue_anchor
    have h := T.toneDown
    unfold toneOK datum at *
    omega
  · rw [peak_up T,next,Nat.cast_add,add_sub_cancel_left,ridge_end et,←te]
    apply hue_anchor
    have h₁ := T.toneDown
    have h₂ := T.toneRight
    unfold toneOK datum at *
    omega

private theorem ridge_hue (a b d W u : ℤ) (h : a % 3 = b % 3) :
    hue (ridge a (a+d) W u)=hue (ridge b (b+d) W u) := by
  have eq (a : ℤ) : ridge a (a+d) W u=a+min u (d+W-u) := by unfold ridge; omega
  rw [eq,eq]
  apply same_hue
  omega

private theorem tile_contact_x {a b : ℕ → ℕ} {C : Coloring} {H V : Grid} {i j : ℕ}
    (T : Tile a b C H V i j) (U : Tile a b C H V (i+1) j) (y : ℕ) :
    hue (peak a b C H V i j (start a (i+1)) y) =
      hue (peak a b C H V (i+1) j (start a (i+1)) y) := by
  rw [peak_right T,peak_left U]
  apply ridge_hue
  simpa [datum,toneOK,add_comm] using T.toneDown

private theorem tile_contact_y {a b : ℕ → ℕ} {C : Coloring} {H V : Grid} {i j : ℕ}
    (T : Tile a b C H V i j) (U : Tile a b C H V i (j+1)) (x : ℕ) :
    hue (peak a b C H V i j x (start b (j+1))) =
      hue (peak a b C H V i (j+1) x (start b (j+1))) := by
  rw [peak_up T,peak_down U]
  apply ridge_hue
  simpa [datum,toneOK,add_comm] using T.toneLeft

private theorem contact_index {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i < n,0<a i)
    {i k x : ℕ} (hi : i < n) (hk : k < n) (hx : start a i ≤ x ∧ x ≤ start a (i+1))
    (hy : start a k ≤ x ∧ x ≤ start a (k+1)) (e : i≠k) :
    ∃ s, x=start a s ∧ (s=i ∨ s=i+1) ∧ (s=k ∨ s=k+1) := by
  rcases lt_or_gt_of_ne e with h|h
  · obtain ⟨rfl,hx⟩ := bracket_touch ha hi hk hx hy h
    exact ⟨i+1,hx,Or.inr rfl,Or.inl rfl⟩
  · obtain ⟨rfl,hx⟩ := bracket_touch ha hk hi hy hx h
    exact ⟨k+1,hx,Or.inl rfl,Or.inr rfl⟩

private theorem agree {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C : Coloring} {H V : Grid}
    (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j)
    {i j k l x y : ℕ} (p : Box D a b i j x x y y) (q : Box D a b k l x x y y)
    (T : Tile a b C H V i j) (U : Tile a b C H V k l) :
    hue (peak a b C H V i j x y)=hue (peak a b C H V k l x y) := by
  obtain ⟨hi,hj,_,px,px',py,py'⟩ := p
  obtain ⟨hk,hl,_,qx,qx',qy,qy'⟩ := q
  by_cases e : i=k
  · subst k
    rcases lt_trichotomy j l with h|rfl|h
    · obtain ⟨rfl,rfl⟩ := bracket_touch hb hj hl ⟨py,py'⟩ ⟨qy,qy'⟩ h
      exact tile_contact_y T U x
    · rfl
    · obtain ⟨rfl,rfl⟩ := bracket_touch hb hl hj ⟨qy,qy'⟩ ⟨py,py'⟩ h
      exact (tile_contact_y U T x).symm
  by_cases e' : j=l
  · subst l
    rcases lt_or_gt_of_ne e with h|h
    · obtain ⟨rfl,rfl⟩ := bracket_touch ha hi hk ⟨px,px'⟩ ⟨qx,qx'⟩ h
      exact tile_contact_x T U y
    · obtain ⟨rfl,rfl⟩ := bracket_touch ha hk hi ⟨qx,qx'⟩ ⟨px,px'⟩ h
      exact (tile_contact_x U T y).symm
  obtain ⟨s,rfl,h₁,h₂⟩ := contact_index ha hi hk ⟨px,px'⟩ ⟨qx,qx'⟩ e
  obtain ⟨t,rfl,h₃,h₄⟩ := contact_index hb hj hl ⟨py,py'⟩ ⟨qy,qy'⟩ e'
  exact (peak_vertex T h₁ h₃).trans (peak_vertex U h₂ h₄).symm

private def AllTiles {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (C : Coloring) (H V : Grid) :=
  ∀ i < n, ∀ j < m, cellGood D i j → Tile a b C H V i j

private noncomputable def painted {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (C : Coloring) (H V : Grid) :
    Coloring := by
  classical
  exact fun x y => if e : ∃ i j, Box D a b i j x x y y then
    hue (peak a b C H V e.choose e.choose_spec.choose x y) else 0

private theorem painted_eq {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C : Coloring} {H V : Grid}
    (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j) (W : AllTiles D a b C H V)
    {i j x y : ℕ} (Q : Box D a b i j x x y y) :
    painted D a b C H V x y = hue (peak a b C H V i j x y) := by
  classical
  have e : ∃ i j, Box D a b i j x x y y := ⟨i,j,Q⟩
  unfold painted
  rw [dite_eq_left e]
  have P := e.choose_spec.choose_spec
  exact agree ha hb P Q (W _ P.1 _ P.2.1 P.2.2.1) (W _ Q.1 _ Q.2.1 Q.2.2.1)

private theorem run_congr {f g : ℕ → ℤ} {s len : ℕ} (h : ∀ i < len, f (s+i)=g (s+i)) :
    run f s len=run g s len := by
  unfold run
  exact sum_congr rfl (fun i hi => h i (mem_range.mp hi))

private theorem run_telescopes (f : ℕ → ℤ) (s len : ℕ) :
    run (fun i => f (i+1)-f i) s len=f (s+len)-f s := by
  induction len with
  | zero => simp [run]
  | succ len ih =>
    rw [run,sum_range_succ]
    change run (fun i => f (i+1)-f i) s len + (f (s+len+1)-f (s+len))=_
    rw [ih,show s+len.succ=s+len+1 by omega]
    ring

private theorem hor_paint {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C : Coloring} {H V : Grid}
    (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j) (W : AllTiles D a b C H V)
    {i j l : ℕ} (hi : i < n) (hj : j < m) (hg : cellGood D i j) (hl : l=j ∨ l=j+1) :
    originalH a b (painted D a b C H V) i l=H i l := by
  let y := start b l
  let P := fun x => peak a b C H V i j x y
  have T := W i hi j hj hg
  have hY : start b j≤y ∧ y ≤ start b (j+1) := by
    rcases hl with rfl|rfl <;> simp [y,next]
  have read (x : ℕ) (hx : start a i≤x) (hex : x ≤ start a (i+1)) :
      painted D a b C H V x y=hue (P x) := painted_eq ha hb W ⟨hi,hj,hg,hx,hex,hY.1,hY.2⟩
  unfold originalH
  trans run (fun x => P (x+1)-P x) (start a i) (a i)
  · apply run_congr
    intro u hu
    have q := next a i
    change jump (painted D a b C H V (start a i+u) y)
      (painted D a b C H V (start a i+u+1) y)=_
    rw [read (start a i+u) (by omega) (by omega),read (start a i+u+1) (by omega) (by omega)]
    exact (jump_hue (peak_step T _ _).1).2
  rw [run_telescopes,←next]
  rcases hl with hl|hl <;> subst l
  · change peak a b C H V i j (start a (i+1)) (start b j) -
      peak a b C H V i j (start a i) (start b j) = H i j
    simp only [peak_down T,sub_self,next a i,Nat.cast_add,add_sub_cancel_left]
    have he : |datum C i j+H i j-datum C i j|≤(a i:ℤ) := by simpa using T.down.1
    rw [ridge_end he,ridge_zero he]
    ring
  · change peak a b C H V i j (start a (i+1)) (start b (j+1)) -
      peak a b C H V i j (start a i) (start b (j+1)) = H i (j+1)
    simp only [peak_up T,sub_self,next a i,Nat.cast_add,add_sub_cancel_left]
    have he : |datum C i j+V i j+H i (j+1)-(datum C i j+V i j)|≤(a i:ℤ) := by simpa using T.up.1
    rw [ridge_end he,ridge_zero he]
    ring

private theorem ver_paint {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C : Coloring} {H V : Grid}
    (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j) (W : AllTiles D a b C H V)
    {i j l : ℕ} (hi : i < n) (hj : j < m) (hg : cellGood D i j) (hl : l=i ∨ l=i+1) :
    originalV a b (painted D a b C H V) l j=V l j := by
  let x := start a l
  let P := fun y => peak a b C H V i j x y
  have T := W i hi j hj hg
  have hX : start a i≤x ∧ x ≤ start a (i+1) := by
    rcases hl with rfl|rfl <;> simp [x,next]
  have read (y : ℕ) (hy : start b j≤y) (hey : y ≤ start b (j+1)) :
      painted D a b C H V x y=hue (P y) := painted_eq ha hb W ⟨hi,hj,hg,hX.1,hX.2,hy,hey⟩
  unfold originalV
  trans run (fun y => P (y+1)-P y) (start b j) (b j)
  · apply run_congr
    intro u hu
    have q := next b j
    change jump (painted D a b C H V x (start b j+u))
      (painted D a b C H V x (start b j+u+1))=_
    rw [read (start b j+u) (by omega) (by omega),read (start b j+u+1) (by omega) (by omega)]
    exact (jump_hue (peak_step T _ _).2).2
  rw [run_telescopes,←next]
  rcases hl with hl|hl <;> subst l
  · change peak a b C H V i j (start a i) (start b (j+1)) -
      peak a b C H V i j (start a i) (start b j) = V i j
    simp only [peak_left T,sub_self,next b j,Nat.cast_add,add_sub_cancel_left]
    have he : |datum C i j+V i j-datum C i j|≤(b j:ℤ) := by simpa using T.left.1
    rw [ridge_end he,ridge_zero he]
    ring
  · change peak a b C H V i j (start a (i+1)) (start b (j+1)) -
      peak a b C H V i j (start a (i+1)) (start b j) = V (i+1) j
    simp only [peak_right T,sub_self,next b j,Nat.cast_add,add_sub_cancel_left]
    have he : |datum C i j+H i j+V (i+1) j-(datum C i j+H i j)|≤(b j:ℤ) := by simpa using T.right.1
    rw [ridge_end he,ridge_zero he]
    ring

private def properOn {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (f : Coloring) :=
  ∀ x ≤ start a n, ∀ y ≤ start b m, inMesh D a b x y →
    (x < start a n → inMesh D a b (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < start b m → inMesh D a b x (y+1) → f x y ≠ f x (y+1))

private def pins {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (f C : Coloring) :=
  ∀ i ≤ n, ∀ j ≤ m, inMesh D a b (start a i) (start b j) → f (start a i) (start b j) = C i j

private def rings {n m h : ℕ} (D : Holes n m h) (H V : Grid) (q : Fin h) :=
  ringSum H V (D.left q) (D.bot q) (D.right q-D.left q) (D.top q-D.bot q)

private def rise {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (f : Coloring) (q : Fin h) :=
  ringSum (hz f) (vz f) (start a (D.left q)) (start b (D.bot q))
    (start a (D.right q)-start a (D.left q)) (start b (D.top q)-start b (D.bot q))

private theorem rings_orig {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (f : Coloring) (q : Fin h) :
    rings D (originalH a b f) (originalV a b f) q=rise D a b f q := by
  have p := D.room q
  unfold rings rise
  rw [original_ring,Nat.add_sub_of_le p.2.1.le,Nat.add_sub_of_le p.2.2.2.2.1.le]

private def Fits {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (C : Coloring) (lo hi : Fin h → ℤ) :=
  ∃ f, properOn D a b f ∧ pins D a b f C ∧ ∀ q, 6*lo q≤rise D a b f q ∧ rise D a b f q≤6*hi q

private structure WireData {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (C : Coloring)
    (lo hi : Fin h → ℤ) (H V : Grid) : Prop where
  bounds : ∀ e : Segments n m, edgeOK (across a b e) (readEdge H V e)
  tiles : AllTiles D a b C H V
  winds : ∀ q, 6*lo q≤rings D H V q ∧ rings D H V q≤6*hi q

private theorem hor_path {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {f : Coloring}
    (P : properOn D a b f) {x y L : ℕ}
    (hx : x+L ≤ start a n) (hy : y ≤ start b m)
    (hm : ∀ k ≤ L, inMesh D a b (x+k) y) :
    ∀ k < L, f (x+k) y≠f (x+k+1) y := by
  intro k hk
  exact (P (x+k) (by omega) y hy (hm k hk.le)).1 (by omega) (by
    rw [Nat.add_assoc]
    exact hm (k+1) (by omega))

private theorem ver_path {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {f : Coloring}
    (P : properOn D a b f) {x y L : ℕ} (hx : x ≤ start a n) (hy : y+L ≤ start b m)
    (hm : ∀ k ≤ L, inMesh D a b x (y+k)) :
    ∀ k < L, f x (y+k)≠f x (y+k+1) := by
  intro k hk
  exact (P x hx (y+k) (by omega) (hm k hk.le)).2 (by omega) (by
    rw [Nat.add_assoc]
    exact hm (k+1) (by omega))

private theorem hor_bound (a b : ℕ → ℕ) (f : Coloring) (i j : ℕ) :
    edgeOK (a i) (originalH a b f i j) := unit_sum _ _ _ (fun k _ => jump_unit ..)

private theorem ver_bound (a b : ℕ → ℕ) (f : Coloring) (i j : ℕ) :
    edgeOK (b j) (originalV a b f i j) := unit_sum _ _ _ (fun k _ => jump_unit ..)

private theorem source_tile {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C f : Coloring}
    (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j)
    (P : properOn D a b f) (Q : pins D a b f C) {i j : ℕ} (hi : i < n) (hj : j < m)
    (hg : cellGood D i j) :
    Tile a b C (originalH a b f) (originalV a b f) i j := by
  let X := start a i
  let Y := start b j
  have nx : X+a i ≤ start a n := by
    rw [←next]
    exact start_mono ha (Nat.succ_le_of_lt hi) le_rfl
  have ny : Y+b j ≤ start b m := by
    rw [←next]
    exact start_mono hb (Nat.succ_le_of_lt hj) le_rfl
  have mesh (u v : ℕ) (hu : u≤a i) (hv : v≤b j) : inMesh D a b (X+u) (Y+v) :=
    intact_box D ha hb hi hj hu hv hg
  have knot (k l : ℕ) (hk : k=i ∨ k=i+1) (hl : l=j ∨ l=j+1) :
      f (start a k) (start b l)=C k l := by
    apply Q k (by omega) l (by omega)
    rcases hk with rfl|rfl <;> rcases hl with rfl|rfl
    · simpa [X,Y] using mesh 0 0 (by omega) (by omega)
    · simpa [X,Y,next b j] using mesh 0 (b j) (by omega) le_rfl
    · simpa [X,Y,next a i] using mesh (a i) 0 le_rfl (by omega)
    · simpa [X,Y,next a i,next b j] using mesh (a i) (b j) le_rfl le_rfl
  refine ⟨hor_bound ..,hor_bound ..,ver_bound ..,ver_bound ..,?_,?_,?_,?_,?_⟩
  · rw [←ring_square,original_ring,next a i,next b j,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,ring_cells]
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    have hu := mem_range.mp hu
    have hv := mem_range.mp hv
    have m00 := mesh u v hu.le hv.le
    have m10 := mesh (u+1) v (by omega) hv.le
    have m01 := mesh u (v+1) hu.le (by omega)
    have m11 := mesh (u+1) (v+1) (by omega) (by omega)
    simp only [←Nat.add_assoc] at m10 m01 m11
    have p := P (X+u) (by omega) (Y+v) (by omega) m00
    have l := (P (X+u+1) (by omega) (Y+v) (by omega) m10).2 (by omega) m11
    have u := (P (X+u) (by omega) (Y+v+1) (by omega) m01).1 (by omega) m11
    exact cell_flat _ _ _ _ (p.1 (by omega) m10) l u (p.2 (by omega) m01)
  · have hor (l : ℕ) (hl : l=j ∨ l=j+1) :
        toneOK (C i l) (C (i+1) l) (originalH a b f i l) := by
      have yl : start b l ≤ start b m := start_mono hb (by omega) le_rfl
      have hm (k : ℕ) (hk : k≤a i) : inMesh D a b (X+k) (start b l) := by
        rcases hl with rfl|rfl
        · simpa [Y] using mesh k 0 hk (by omega)
        · simpa [Y,next b j] using mesh k (b j) hk le_rfl
      have p := path_mod (fun x => f x (start b l)) X (a i) (hor_path P nx yl hm)
      change (originalH a b f i l)%3=
        ((f (X+a i) (start b l)).val-(f X (start b l)).val:ℤ)%3 at p
      have eq : X+a i=start a (i+1) := (next a i).symm
      rw [eq,knot _ _ (Or.inr rfl) hl,show X=start a i from rfl,knot _ _ (Or.inl rfl) hl] at p
      unfold toneOK
      omega
    exact hor j (Or.inl rfl)
  · have yl : start b (j+1) ≤ start b m := by simpa [Y,next b j] using ny
    have hm (k : ℕ) (hk : k≤a i) : inMesh D a b (X+k) (start b (j+1)) := by
      simpa [Y,next b j] using mesh k (b j) hk le_rfl
    have p := path_mod (fun x => f x (start b (j+1))) X (a i) (hor_path P nx yl hm)
    change (originalH a b f i (j+1))%3=
      ((f (X+a i) (start b (j+1))).val-(f X (start b (j+1))).val:ℤ)%3 at p
    rw [(next a i).symm,knot _ _ (Or.inr rfl) (Or.inr rfl),show X=start a i from rfl,
      knot _ _ (Or.inl rfl) (Or.inr rfl)] at p
    unfold toneOK
    omega
  · have xl : start a i ≤ start a n := by omega
    have hm (k : ℕ) (hk : k≤b j) : inMesh D a b (start a i) (Y+k) := by
      simpa [X] using mesh 0 k (by omega) hk
    have p := path_mod (f (start a i)) Y (b j) (ver_path P xl ny hm)
    change (originalV a b f i j)%3=
      ((f (start a i) (Y+b j)).val-(f (start a i) Y).val:ℤ)%3 at p
    rw [(next b j).symm,knot _ _ (Or.inl rfl) (Or.inr rfl),show Y=start b j from rfl,
      knot _ _ (Or.inl rfl) (Or.inl rfl)] at p
    unfold toneOK
    omega
  · have xl : start a (i+1) ≤ start a n := by simpa [X,next a i] using nx
    have hm (k : ℕ) (hk : k≤b j) : inMesh D a b (start a (i+1)) (Y+k) := by
      simpa [X,next a i] using mesh (a i) k le_rfl hk
    have p := path_mod (f (start a (i+1))) Y (b j) (ver_path P xl ny hm)
    change (originalV a b f (i+1) j)%3=
      ((f (start a (i+1)) (Y+b j)).val-(f (start a (i+1)) Y).val:ℤ)%3 at p
    rw [(next b j).symm,knot _ _ (Or.inr rfl) (Or.inr rfl),show Y=start b j from rfl,
      knot _ _ (Or.inr rfl) (Or.inl rfl)] at p
    unfold toneOK
    omega

private theorem rim_mesh {n m h : ℕ} (D : Holes n m h) {a b : ℕ → ℕ}
    (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j) (q : Fin h)
    {x y : ℕ} (hx : start a (D.left q)≤x ∧ x ≤ start a (D.right q))
    (hy : start b (D.bot q)≤y ∧ y ≤ start b (D.top q))
    (rim : x=start a (D.left q) ∨ x=start a (D.right q) ∨ y=start b (D.bot q) ∨ y=start b (D.top q)) :
    inMesh D a b x y := by
  intro r h
  by_cases e : q=r
  · subst r
    omega
  have p := D.room q
  have z := D.room r
  rcases D.sep q r e with e|e|e|e
  · have w := start_mono ha e.le (by omega : D.left r ≤ n)
    omega
  · have w := start_mono ha e.le (by omega : D.left q ≤ n)
    omega
  · have w := start_mono hb e.le (by omega : D.bot r ≤ m)
    omega
  · have w := start_mono hb e.le (by omega : D.bot q ≤ m)
    omega

private theorem rim_six {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {f : Coloring}
    (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j) (P : properOn D a b f) (q : Fin h) :
    (6:ℤ) ∣ rise D a b f q := by
  let L := start a (D.left q)
  let R := start a (D.right q)
  let B := start b (D.bot q)
  let T := start b (D.top q)
  have p := D.room q
  have x : L≤R := start_mono ha p.2.1.le p.2.2.1.le
  have y : B≤T := start_mono hb p.2.2.2.2.1.le p.2.2.2.2.2.le
  have X : R ≤ start a n := start_mono ha p.2.2.1.le le_rfl
  have Y : T ≤ start b m := start_mono hb p.2.2.2.2.2.le le_rfl
  have hor (j : ℕ) (hj : j=B ∨ j=T) : ∀ u < R-L, f (L+u) j ≠ f (L+u+1) j := by
    apply hor_path P (by omega) (by omega)
    intro k hk
    exact rim_mesh D ha hb q ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (Or.inr (Or.inr hj))
  have ver (i : ℕ) (hi : i=L ∨ i=R) : ∀ v < T-B, f i (B+v) ≠ f i (B+v+1) := by
    apply ver_path P (by omega) (by omega)
    intro k hk
    exact rim_mesh D ha hb q ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (hi.elim Or.inl (fun v => Or.inr (Or.inl v)))
  have h₁ := path_mod (fun i => f i B) L (R-L) (hor B (Or.inl rfl))
  have h₂ := path_mod (fun i => f i T) L (R-L) (hor T (Or.inr rfl))
  have h₃ := path_mod (f L) B (T-B) (ver L (Or.inl rfl))
  have h₄ := path_mod (f R) B (T-B) (ver R (Or.inr rfl))
  simp only [Nat.add_sub_of_le x,Nat.add_sub_of_le y] at h₁ h₂ h₃ h₄
  have p₁ := (unit_sum (fun i => hz f i B) L (R-L) (fun i _ => jump_unit ..)).2
  have p₂ := (unit_sum (fun i => hz f i T) L (R-L) (fun i _ => jump_unit ..)).2
  have p₃ := (unit_sum (vz f L) B (T-B) (fun i _ => jump_unit ..)).2
  have p₄ := (unit_sum (vz f R) B (T-B) (fun i _ => jump_unit ..)).2
  change (6:ℤ) ∣ ringSum (hz f) (vz f) L B (R-L) (T-B)
  unfold ringSum hz vz at *
  rw [Nat.add_sub_of_le x,Nat.add_sub_of_le y]
  omega

private theorem extract_wires {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C : Coloring} {lo hi : Fin h → ℤ}
    (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j) (P : Fits D a b C lo hi) :
    ∃ H V, WireData D a b C lo hi H V ∧ ∀ q, (6:ℤ) ∣ rings D H V q := by
  obtain ⟨f,hP,hC,hw⟩ := P
  refine ⟨originalH a b f,originalV a b f,⟨?_,?_,?_⟩,?_⟩
  · intro e
    rcases e with ⟨i,j⟩|⟨i,j⟩
    · exact hor_bound a b f i.val j.val
    · exact ver_bound a b f i.val j.val
  · exact fun _ hi _ hj hg => source_tile ha hb hP hC hi hj hg
  · intro q
    rw [rings_orig]
    exact hw q
  · intro q
    rw [rings_orig]
    exact rim_six ha hb hP q

private theorem painted_rings {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C : Coloring} {H V : Grid}
    (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j) (W : AllTiles D a b C H V) (q : Fin h) :
    rings D (originalH a b (painted D a b C H V)) (originalV a b (painted D a b C H V)) q = rings D H V q := by
  let F := painted D a b C H V
  have p := D.room q
  have H1 : run (fun i => originalH a b F i (D.bot q)) (D.left q) (D.right q-D.left q) =
      run (fun i => H i (D.bot q)) (D.left q) (D.right q-D.left q) := by
    apply run_congr
    intro u hu
    have hh : hiddenCell D q (D.left q+u) (D.bot q) :=
      ⟨by omega,by omega,le_rfl,p.2.2.2.2.1⟩
    exact hor_paint ha hb W (by omega) (by omega : D.bot q-1 < m)
      (bot_good D q hh) (Or.inr (by omega))
  have H2 : run (fun i => originalH a b F i (D.top q)) (D.left q) (D.right q-D.left q) =
      run (fun i => H i (D.top q)) (D.left q) (D.right q-D.left q) := by
    apply run_congr
    intro u hu
    have hh : hiddenCell D q (D.left q+u) (D.bot q) :=
      ⟨by omega,by omega,le_rfl,p.2.2.2.2.1⟩
    exact hor_paint ha hb W (by omega) p.2.2.2.2.2 (top_good D q hh) (Or.inl rfl)
  have V1 : run (originalV a b F (D.left q)) (D.bot q) (D.top q-D.bot q) =
      run (V (D.left q)) (D.bot q) (D.top q-D.bot q) := by
    apply run_congr
    intro u hu
    have hh : hiddenCell D q (D.left q) (D.bot q+u) := ⟨le_rfl,p.2.1,by omega,by omega⟩
    exact ver_paint ha hb W (by omega : D.left q-1 < n) (by omega)
      (left_good D q hh) (Or.inr (by omega))
  have V2 : run (originalV a b F (D.right q)) (D.bot q) (D.top q-D.bot q) =
      run (V (D.right q)) (D.bot q) (D.top q-D.bot q) := by
    apply run_congr
    intro u hu
    have hh : hiddenCell D q (D.left q) (D.bot q+u) := ⟨le_rfl,p.2.1,by omega,by omega⟩
    exact ver_paint ha hb W p.2.2.1 (by omega) (right_good D q hh) (Or.inl rfl)
  unfold rings ringSum
  rw [Nat.add_sub_of_le p.2.1.le,Nat.add_sub_of_le p.2.2.2.2.1.le,H1,H2,V1,V2]

private theorem install_wires {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C : Coloring}
    {lo hi : Fin h → ℤ} {H V : Grid}
    (hn : 0 < n) (hm : 0 < m) (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j)
    (horizontal : ∀ q, start a (D.left q)+2 ≤ start a (D.right q))
    (vertical : ∀ q, start b (D.bot q)+2 ≤ start b (D.top q))
    (P : WireData D a b C lo hi H V) : Fits D a b C lo hi := by
  let f := painted D a b C H V
  refine ⟨f,?_,?_,?_⟩
  · intro x hx y hy hp
    constructor
    · intro hL hR
      obtain ⟨i,j,hi,hj,hg,x₁,x₂,y₁,y₂⟩ := hor_box D ha hb hm horizontal hL hy hp hR
      have p₁ : Box D a b i j x x y y := ⟨hi,hj,hg,x₁,by omega,y₁,y₂⟩
      have p₂ : Box D a b i j (x+1) (x+1) y y := ⟨hi,hj,hg,by omega,x₂,y₁,y₂⟩
      dsimp only [f]
      rw [painted_eq ha hb P.tiles p₁,painted_eq ha hb P.tiles p₂]
      exact (jump_hue (peak_step (P.tiles i hi j hj hg) x y).1).1
    · intro hL hR
      obtain ⟨i,j,hi,hj,hg,x₁,x₂,y₁,y₂⟩ := ver_box D ha hb hn vertical hx hL hp hR
      have p₁ : Box D a b i j x x y y := ⟨hi,hj,hg,x₁,x₂,y₁,by omega⟩
      have p₂ : Box D a b i j x x (y+1) (y+1) := ⟨hi,hj,hg,x₁,x₂,by omega,y₂⟩
      dsimp only [f]
      rw [painted_eq ha hb P.tiles p₁,painted_eq ha hb P.tiles p₂]
      exact (jump_hue (peak_step (P.tiles i hi j hj hg) x y).2).1
  · intro i hi j hj hg
    obtain ⟨k,l,Q⟩ := point_box D ha hb hn hm (start_mono ha hi le_rfl) (start_mono hb hj le_rfl) hg
    have hp := at_corner D ha hb hi hj Q
    dsimp only [f]
    rw [painted_eq ha hb P.tiles Q]
    exact peak_vertex (P.tiles k Q.1 l Q.2.1 Q.2.2.1) hp.1 hp.2
  · intro q
    dsimp only [f]
    rw [←rings_orig,painted_rings ha hb P.tiles q]
    exact P.winds q

private def unpackH {n m : ℕ} (G : Segments n m → ℤ) : Grid :=
  fun i j => if h : i < n ∧ j ≤ m then G (.inl (⟨i,h.1⟩,⟨j,Nat.lt_succ_of_le h.2⟩)) else 0
private def unpackV {n m : ℕ} (G : Segments n m → ℤ) : Grid :=
  fun i j => if h : i ≤ n ∧ j < m then G (.inr (⟨i,Nat.lt_succ_of_le h.1⟩,⟨j,h.2⟩)) else 0

private theorem unpack_read {n m : ℕ} (G : Segments n m → ℤ) :
    readEdge (unpackH G) (unpackV G) = G := by
  funext e
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · exact dite_eq_left ⟨i.isLt,Nat.le_of_lt_succ j.isLt⟩
  · exact dite_eq_left ⟨Nat.le_of_lt_succ i.isLt,j.isLt⟩

private theorem tone_move {c d : Color} {v w : ℤ} (h : toneOK c d v) (e : w%6=v%6) :
    toneOK c d w := by unfold toneOK at *; omega

private theorem move_wires {n m h : ℕ} {D : Holes n m h} {a b a' b' : ℕ → ℕ} {C : Coloring}
    {lo hi : Fin h → ℤ} {H V H' V' : Grid}
    (old : WireData D a b C lo hi H V)
    (bounds : ∀ e : Segments n m, edgeOK (across a' b' e) (readEdge H' V' e))
    (res : ∀ e : Segments n m, readEdge H' V' e % 6=readEdge H V e % 6)
    (flat : ∀ i < n, ∀ j < m, cellGood D i j → curl H' V' i j=0)
    (winds : ∀ q, 6*lo q≤rings D H' V' q ∧ rings D H' V' q≤6*hi q) :
    WireData D a' b' C lo hi H' V' := by
  refine ⟨bounds,?_,winds⟩
  intro i hi j hj hg
  let e : Segments n m := .inl (⟨i,hi⟩,⟨j,by omega⟩)
  let f : Segments n m := .inl (⟨i,hi⟩,⟨j+1,by omega⟩)
  let g : Segments n m := .inr (⟨i,by omega⟩,⟨j,hj⟩)
  let k : Segments n m := .inr (⟨i+1,by omega⟩,⟨j,hj⟩)
  have T := old.tiles i hi j hj hg
  exact ⟨bounds e,bounds f,bounds g,bounds k,flat i hi j hj hg,
    tone_move T.toneDown (res e),tone_move T.toneUp (res f),
    tone_move T.toneLeft (res g),tone_move T.toneRight (res k)⟩

private def sector {n m h : ℕ} (r : Fin h → ℤ) : Region n m h → ℤ
  | some (.inr q) => r q
  | _ => 0

private theorem sector_bound {n m h M : ℕ} (r : Fin h → ℤ) (hr : (∑ q,(r q).natAbs) ≤ M)
    (R : Finset (Region n m h)) : |∑ a∈R,sector r a| ≤ (M:ℤ) := by
  classical
  calc
    _ ≤ ∑ a∈R, |sector r a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Region n m h, |sector r a| :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
    _ = ∑ q, |r q| := by simp [Fintype.sum_option,Fintype.sum_sum_type,sector]
    _ = (↑(∑ q, (r q).natAbs):ℤ) := by simp only [Nat.cast_sum,Int.natCast_natAbs]
    _ ≤ _ := by exact_mod_cast hr

private theorem merged_curl {n m h : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C : Coloring}
    {lo hi : Fin h → ℤ} {H V : Grid}
    (P : WireData D a b C lo hi H V) (p : Fin n×Fin m) :
    divFlow (fromEdge D) (intoEdge D) (readEdge H V) (some (.inl p)) = 0 := by
  classical
  rw [one_face]
  split
  · exact (P.tiles p.1.val p.1.isLt p.2.val p.2.isLt ‹cellGood D p.1.val p.2.val›).flat
  · rfl

private theorem trim_across {n m : ℕ} (K : ℕ) (a b : ℕ → ℕ) (e : Segments n m) :
    across (fun i => trimLen K (a i)) (fun j => trimLen K (b j)) e = trimLen K (across a b e) := by
  cases e <;> rfl

private theorem shorten_wires {n m h K B : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C : Coloring}
    {lo hi r : Fin h → ℤ} {H V : Grid} (P : WireData D a b C lo hi H V)
    (six : ∀ q, (6:ℤ) ∣ rings D H V q) (hr : ∀ q, lo q≤r q ∧ r q≤hi q)
    (hB : (∑ q,(r q).natAbs)≤B) (hK : 3*B+Fintype.card (Segments n m)+2 ≤ K) (h3 : 3 ≤ K) :
    ∃ H' V', WireData D (fun i => trimLen K (a i)) (fun j => trimLen K (b j)) C lo hi H' V' := by
  classical
  have reference (v : Region n m h) : sector lo v ≤ sector r v ∧ sector r v ≤ sector hi v := by
    rcases v with _|p
    · simp [sector]
    rcases p with _|p
    · simp [sector]
    exact hr p
  have mult (v : Region n m h) (hv : v≠none) : (6:ℤ) ∣ divFlow (fromEdge D) (intoEdge D) (readEdge H V) v := by
    rcases v with _|p
    · exact (hv rfl).elim
    rcases p with p|q
    · rw [merged_curl P p]
      exact dvd_zero _
    · rw [hole_face]
      exact six q
  have feasible (v : Region n m h) (hv : v≠none) :
      6*sector lo v ≤ divFlow (fromEdge D) (intoEdge D) (readEdge H V) v ∧
      divFlow (fromEdge D) (intoEdge D) (readEdge H V) v ≤ 6*sector hi v := by
    rcases v with _|p
    · exact (hv rfl).elim
    rcases p with p|q
    · rw [merged_curl P p]
      simp [sector]
    · rw [hole_face]
      exact P.winds q
  obtain ⟨G,hG,hD⟩ := restore_gains (K:=K) (M:=B) (fromEdge D) (intoEdge D) none
    (across a b) (readEdge H V) (sector lo) (sector hi) (sector r) reference
    (fun R _ => sector_bound r hB R) hK h3 P.bounds mult feasible (dual_repeat D a b K)
  refine ⟨unpackH G,unpackV G,move_wires P ?_ ?_ ?_ ?_⟩
  · intro e
    rw [unpack_read,trim_across]
    obtain ⟨hb,hres⟩ := hG e
    refine ⟨hb,?_⟩
    have p := (P.bounds e).2
    have t := trim_par K (across a b e)
    omega
  · intro e
    rw [unpack_read]
    exact (hG e).2
  · intro i hi j hj hg
    let p : Fin n×Fin m := (⟨i,hi⟩,⟨j,hj⟩)
    have he := one_face D p (unpackH G) (unpackV G)
    rw [unpack_read] at he
    have e : cellGood D p.1.val p.2.val := hg
    rw [if_pos e] at he
    have f := hD (some (.inl p)) (by simp)
    change 0≤divFlow (fromEdge D) (intoEdge D) G (some (.inl p)) ∧
      divFlow (fromEdge D) (intoEdge D) G (some (.inl p))≤0 at f
    exact he ▸ le_antisymm f.2 f.1
  · intro q
    have he := hole_face D q (unpackH G) (unpackV G)
    rw [unpack_read] at he
    have f := hD (some (.inr q)) (by simp)
    rw [he] at f
    exact f

private theorem lengthen_wires {n m h K : ℕ} {D : Holes n m h} {a b : ℕ → ℕ} {C : Coloring}
    {lo hi : Fin h → ℤ} {H V : Grid}
    (P : WireData D (fun i => trimLen K (a i)) (fun j => trimLen K (b j)) C lo hi H V) :
    WireData D a b C lo hi H V := by
  refine move_wires P ?_ (fun _ => rfl) (fun _ hi _ hj hg => (P.tiles _ hi _ hj hg).flat) P.winds
  intro e
  have pe := P.bounds e
  rw [trim_across] at pe
  have bound := trim_le K (across a b e)
  have parity := trim_par K (across a b e)
  unfold edgeOK at *
  omega

private theorem trim_positive {K k : ℕ} (hK : 3≤K) (hk : 0<k) : 0 < trimLen K k := by
  by_cases h : k≤K
  · simpa [trim_small K k h] using hk
  · have ht := trim_large K k (by omega)
    omega

private theorem trim_span {n K : ℕ} {a : ℕ → ℕ} (hK : 3≤K) (ha : ∀ i < n,0<a i)
    {i j : ℕ} (hij : i < j) (hj : j≤n) (hw : start a i+2 ≤ start a j) :
    start (fun k => trimLen K (a k)) i+2 ≤ start (fun k => trimLen K (a k)) j := by
  let d := fun k => trimLen K (a k)
  have hd (u : ℕ) (hu : u < n) : 0 < d u := trim_positive hK (ha u hu)
  change start d i+2 ≤ start d j
  by_cases e : j=i+1
  · rw [e,next] at hw ⊢
    have two : 2≤d i := by
      by_cases h : a i≤K
      · change 2 ≤ trimLen K (a i)
        rw [trim_small K _ h]
        omega
      · exact (show 2≤K by omega).trans (trim_large K _ (by omega))
    omega
  have p := start_mono hd (show i+2 ≤ j by omega) hj
  have h₁ := hd i (by omega)
  have h₂ := hd (i+1) (by omega)
  rw [show i+2=i+1+1 by omega,next d (i+1),next d i] at p
  omega

private theorem clip_grid {n m h B K : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (C : Coloring)
    (lo hi r : Fin h → ℤ) (hn : 0 < n) (hm : 0 < m) (ha : ∀ i < n,0<a i) (hb : ∀ j < m,0<b j)
    (wx : ∀ q, start a (D.left q)+2 ≤ start a (D.right q))
    (wy : ∀ q, start b (D.bot q)+2 ≤ start b (D.top q))
    (hK : 3*B+n*(m+1)+m*(n+1)+2 ≤ K) (hr : ∀ q, lo q ≤ r q ∧ r q ≤ hi q)
    (hB : (∑ q,(r q).natAbs)≤B) :
    Fits D a b C lo hi ↔ Fits D (fun i => trimLen K (a i)) (fun j => trimLen K (b j)) C lo hi := by
  have pos : 0 < n*(m+1) := Nat.mul_pos hn (by omega)
  have h3 : 3≤K := by omega
  have card : Fintype.card (Segments n m)=n*(m+1)+m*(n+1) := by
    simp [Segments,Nat.mul_comm]
  have hK' : 3*B+Fintype.card (Segments n m)+2 ≤ K := by rw [card]; omega
  have ha' (i : ℕ) (hi : i < n) := trim_positive h3 (ha i hi)
  have hb' (j : ℕ) (hj : j < m) := trim_positive h3 (hb j hj)
  have wx' (q : Fin h) := trim_span h3 ha (D.room q).2.1 (D.room q).2.2.1.le (wx q)
  have wy' (q : Fin h) := trim_span h3 hb (D.room q).2.2.2.2.1 (D.room q).2.2.2.2.2.le (wy q)
  constructor
  · intro F
    obtain ⟨H,V,P,six⟩ := extract_wires ha hb F
    obtain ⟨H',V',P'⟩ := shorten_wires P six hr hB hK' h3
    exact install_wires hn hm ha' hb' wx' wy' P'
  · intro F
    obtain ⟨H,V,P,_⟩ := extract_wires ha' hb' F
    exact install_wires hn hm ha hb wx wy (lengthen_wires P)

private def asGrid {n m : ℕ} (C : Fin (n+1) → Fin (m+1) → Color) : Coloring :=
  fun i j => if h : i ≤ n ∧ j ≤ m then C ⟨i,Nat.lt_succ_of_le h.1⟩ ⟨j,Nat.lt_succ_of_le h.2⟩ else 0

private theorem pins_fin {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (f : Coloring)
    (C : Fin (n+1) → Fin (m+1) → Color) :
    pins D a b f (asGrid C) ↔
      ∀ i : Fin (n+1), ∀ j : Fin (m+1), inMesh D a b (start a i.val) (start b j.val) →
        f (start a i.val) (start b j.val)=C i j := by
  constructor
  · intro p i j h
    have u : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have v : j.val ≤ m := Nat.le_of_lt_succ j.isLt
    have e : i.val ≤ n ∧ j.val ≤ m := ⟨u,v⟩
    simpa only [asGrid,dite_eq_left e] using p _ u _ v h
  · intro p i hi j hj h
    have e : i ≤ n ∧ j ≤ m := ⟨hi,hj⟩
    simpa only [asGrid,dite_eq_left e] using p ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩ h

private theorem rise_terms {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (f : Coloring) (q : Fin h) :
    let x := start a (D.left q)
    let y := start b (D.bot q)
    let dx := start a (D.right q)-x
    let dy := start b (D.top q)-y
    rise D a b f q = (∑ i∈range dx, (jump (f (x+i) y) (f (x+i+1) y) -
      jump (f (x+i) (y+dy)) (f (x+i+1) (y+dy)))) +
      (∑ j∈range dy, (jump (f (x+dx) (y+j)) (f (x+dx) (y+j+1)) -
        jump (f x (y+j)) (f x (y+j+1)))) := by
  simp only [rise,ringSum,run,hz,vz,sum_sub_distrib]

private theorem fits_fin {n m h : ℕ} (D : Holes n m h) (a b : ℕ → ℕ) (lo hi : Fin h → ℤ)
    (C : Fin (n+1) → Fin (m+1) → Color) :
    Fits D a b (asGrid C) lo hi ↔
      ∃ f, properOn D a b f ∧
        (∀ i : Fin (n+1), ∀ j : Fin (m+1), inMesh D a b (start a i.val) (start b j.val) →
          f (start a i.val) (start b j.val)=C i j) ∧
        ∀ q,
          let x := start a (D.left q)
          let y := start b (D.bot q)
          let dx := start a (D.right q)-x
          let dy := start b (D.top q)-y
          let v := (∑ i∈range dx, (jump (f (x+i) y) (f (x+i+1) y) -
            jump (f (x+i) (y+dy)) (f (x+i+1) (y+dy)))) +
            (∑ j∈range dy, (jump (f (x+dx) (y+j)) (f (x+dx) (y+j+1)) -
              jump (f x (y+j)) (f x (y+j+1))))
          6*lo q≤v ∧ v≤6*hi q := by
  unfold Fits
  simp only [pins_fin,rise_terms]

private theorem jump_public (a b : Color) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     if (a.val+1)%3=b.val then (1:ℤ) else -1) = jump a b := by
  by_cases h : (a.val+1)%3=b.val <;> simp [jump,h]

end PEqualNP.Outside.L_lib_2348_aux

theorem PEqualNP.Outside.L_lib_2348 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ nx ny h : Nat, 0 < nx → 0 < ny →
  ∀ left right bot top : Fin h → Nat,
  (∀ q, 0 < left q ∧ left q < right q ∧ right q < nx ∧
    0 < bot q ∧ bot q < top q ∧ top q < ny) →
  (∀ q r, q ≠ r → right q < left r ∨ right r < left q ∨ top q < bot r ∨ top r < bot q) →
  ∀ a b : Nat → Nat, (∀ i < nx, 0 < a i) → (∀ j < ny, 0 < b j) →
  let pos := fun (s : Nat → Nat) (j : Nat) => ∑ i ∈ Finset.range j, s i
  (∀ q, pos a (left q) + 2 ≤ pos a (right q) ∧ pos b (bot q) + 2 ≤ pos b (top q)) →
  ∀ B K : Nat, 3*B + nx*(ny+1) + ny*(nx+1) + 2 ≤ K →
  let clip := fun (t : Nat) => min t (K + (t-K) % 2)
  ∀ lo hi r : Fin h → Int, (∀ q, lo q ≤ r q ∧ r q ≤ hi q) →
  (∑ q, (r q).natAbs) ≤ B →
  ∀ C : Fin (nx+1) → Fin (ny+1) → Fin 3,
    let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
    let fits := fun (s t : Nat → Nat) =>
      let X := pos s
      let Y := pos t
      let mesh := fun (x y : Nat) => ∀ q : Fin h,
        ¬ (X (left q) < x ∧ x < X (right q) ∧ Y (bot q) < y ∧ y < Y (top q))
      ∃ f : Nat → Nat → Fin 3,
        (∀ x ≤ X nx, ∀ y ≤ Y ny, mesh x y →
          (x < X nx → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
          (y < Y ny → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
        (∀ i : Fin (nx+1), ∀ j : Fin (ny+1),
          mesh (X i.val) (Y j.val) → f (X i.val) (Y j.val) = C i j) ∧
        ∀ q : Fin h,
          let x := X (left q)
          let y := Y (bot q)
          let dx := X (right q) - x
          let dy := Y (top q) - y
          let rise := (∑ i ∈ Finset.range dx, (step (f (x+i) y) (f (x+i+1) y) -
            step (f (x+i) (y+dy)) (f (x+i+1) (y+dy)))) +
          (∑ j ∈ Finset.range dy, (step (f (x+dx) (y+j)) (f (x+dx) (y+j+1)) -
            step (f x (y+j)) (f x (y+j+1))))
          6*lo q ≤ rise ∧ rise ≤ 6*hi q
    fits a b ↔ fits (fun i => clip (a i)) (fun j => clip (b j)) := by
  dsimp only
  intro n m h hn hm left right bot top room sep a b ha hb sizes B K hK lo hi r hr hB C
  let D : PEqualNP.Outside.L_lib_2348_aux.Holes n m h := ⟨left,right,bot,top,room,sep⟩
  have t := PEqualNP.Outside.L_lib_2348_aux.clip_grid D a b (PEqualNP.Outside.L_lib_2348_aux.asGrid C) lo hi r hn hm ha hb
    (fun q => (sizes q).1) (fun q => (sizes q).2) hK hr hB
  simp only [PEqualNP.Outside.L_lib_2348_aux.jump_public]
  exact (PEqualNP.Outside.L_lib_2348_aux.fits_fin D a b lo hi C).symm.trans
    (t.trans (PEqualNP.Outside.L_lib_2348_aux.fits_fin D _ _ lo hi C))
