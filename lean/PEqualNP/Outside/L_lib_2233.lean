import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2233_aux

open Finset Function
open scoped Classical

noncomputable section

abbrev Color := Nat → Nat → Fin 3

section Rounding

variable {E V : Type} [Fintype E] [Fintype V]
variable (l r : E→V)

def load {K : Type} [Ring K] (cap frac : E→K) (v : V) :=
  ∑ e, ((if r e=v then frac e else 0)+(if l e=v then cap e-frac e else 0))

abbrev Copies (cap : E→Nat) := Σ e, Fin (cap e)

def weight (cap : E→Nat) (f : E→ℚ) (e : E) (v : V) :=
  (if r e=v then f e/(cap e : ℚ) else 0) +
    (if l e=v then ((cap e : ℚ)-f e)/(cap e : ℚ) else 0)

theorem weight_nonneg {cap : E→Nat} {f : E→ℚ}
    (hf : ∀ e, 0≤f e ∧ f e≤cap e) (e : E) (v : V) : 0≤weight l r cap f e v := by
  obtain ⟨a,b⟩ := hf e
  unfold weight
  apply add_nonneg <;> split <;> try exact le_refl _
  · exact div_nonneg a (by positivity)
  · exact div_nonneg (sub_nonneg.mpr b) (by positivity)

theorem weight_sum {cap : E→Nat} {f : E→ℚ} (a : Copies cap) (P : Finset V)
    (hl : l a.1∈P) (hr : r a.1∈P) : ∑ v∈P, weight l r cap f a.1 v=1 := by
  have h : (cap a.1 : ℚ)≠0 := by have h := a.2.isLt; exact_mod_cast (by omega : cap a.1≠0)
  unfold weight
  rw [sum_add_distrib]
  simp only [sum_ite_eq,hl,hr,if_true]
  field_simp
  ring

theorem column_sum {cap : E→Nat} {f : E→ℚ}
    (hf : ∀ e, 0≤f e ∧ f e≤cap e) (v : V) :
    (∑ a : Copies cap, weight l r cap f a.1 v)=load l r (fun e => (cap e : ℚ)) f v := by
  rw [Fintype.sum_sigma]
  unfold load
  apply sum_congr rfl
  intro e _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases h : cap e=0
  · have h' : f e=0 := le_antisymm (by simpa only [h,Nat.cast_zero] using (hf e).2) (hf e).1
    simp [h,h']
  · have he : (cap e : ℚ)≠0 := by exact_mod_cast h
    by_cases hl : l e=v <;> by_cases hr : r e=v
    all_goals simp [weight,hl,hr,Nat.cast_ofNat,mul_add,mul_div_cancel₀,he]

theorem load_all (cap : E→ℚ) (f : E→ℚ) :
    (∑ v,load l r cap f v)=∑ e, cap e := by
  unfold load
  rw [sum_comm]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  rw [sum_sub_distrib]
  abel

theorem round_load (cap : E→Nat) (f : E→ℚ) (num : V→Nat)
    (hf : ∀ e, 0≤f e ∧ f e≤cap e)
    (loads : ∀ v, load l r (fun e => (cap e:ℚ)) f v=(num v:ℚ)) :
    ∃ z : E→Nat, (∀ e, z e≤cap e) ∧
      ∀ v, load l r (fun e => (cap e:ℚ)) (fun e => (z e:ℚ)) v=(num v:ℚ) := by
  classical
  -- Each edge copy chooses one endpoint slot. The fractional assignment gives Hall's inequalities.
  let choice (a : Copies cap) : Finset (Copies num) :=
    univ.filter (fun w => w.1=l a.1 ∨ w.1=r a.1)
  have hall (S : Finset (Copies cap)) : S.card≤(S.biUnion choice).card := by
    let P := S.image (fun a => l a.1) ∪ S.image (fun a => r a.1)
    have he : S.biUnion choice=P.sigma (fun _ => univ) := by
      ext w
      obtain ⟨v,i⟩ := w
      simp only [choice,P,mem_biUnion,mem_filter,mem_univ,true_and,mem_sigma,mem_union,mem_image,and_true]
      constructor
      · rintro ⟨a,ha,h|h⟩
        · exact Or.inl ⟨a,ha,h.symm⟩
        · exact Or.inr ⟨a,ha,h.symm⟩
      · rintro (⟨a,ha,h⟩|⟨a,ha,h⟩)
        · exact ⟨a,ha,Or.inl h.symm⟩
        · exact ⟨a,ha,Or.inr h.symm⟩
    rw [he,card_sigma]
    simp only [card_univ,Fintype.card_fin]
    exact_mod_cast (show (S.card:ℚ) ≤ ((∑ v∈P, num v : Nat):ℚ) by
      calc
        (S.card:ℚ) = ∑ a∈S, ∑ v∈P, weight l r cap f a.1 v := by
          have h₀ (a : Copies cap) (ha : a∈S) :
              ∑ v∈P, weight l r cap f a.1 v=1 :=
            weight_sum l r a P (mem_union_left _ (mem_image_of_mem _ ha))
              (mem_union_right _ (mem_image_of_mem _ ha))
          rw [show (∑ a∈S, ∑ v∈P, weight l r cap f a.1 v)=∑ _a∈S, (1:ℚ) from sum_congr rfl h₀]
          simp
        _ = ∑ v∈P, ∑ a∈S, weight l r cap f a.1 v := sum_comm
        _ ≤ ∑ v∈P, ∑ a : Copies cap, weight l r cap f a.1 v :=
          sum_le_sum (fun v _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => weight_nonneg l r hf a.1 v))
        _ = _ := by simp only [column_sum l r hf,loads,Nat.cast_sum])
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective choice).mp hall
  have cardeq : Fintype.card (Copies cap)=Fintype.card (Copies num) := by
    have hq := load_all l r (fun e => (cap e:ℚ)) f
    simp only [loads,←Nat.cast_sum] at hq
    simp only [Fintype.card_sigma,Fintype.card_fin]
    exact_mod_cast hq.symm
  have bij : Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,cardeq⟩
  let S (e : E) := (univ : Finset (Fin (cap e))).filter (fun i => (g ⟨e,i⟩).1=r e)
  let z (e : E) := (S e).card
  have zle (e : E) : z e≤cap e := (card_filter_le _ _).trans (by simp)
  have at_row (v : V) :
      (∑ a : Copies cap, if (g a).1=v then (1 : ℚ) else 0)=(num v:ℚ) := by
    let g' := Equiv.ofBijective g bij
    calc
      _ = ∑ a : Copies num, if a.1=v then (1 : ℚ) else 0 :=
        g'.sum_comp (fun a : Copies num => if a.1=v then (1:ℚ) else 0)
      _ = _ := by
        rw [Fintype.sum_sigma]
        have bin (u : V) : (∑ _i : Fin (num u), (if u=v then (1:ℚ) else 0)) =
            if u=v then (num u:ℚ) else 0 := by
          by_cases h : u=v <;> simp [h]
        simp_rw [bin]
        simp [sum_ite_eq']
  refine ⟨z,zle,fun v => ?_⟩
  rw [←at_row v,Fintype.sum_sigma]
  unfold load
  apply sum_congr rfl
  intro e _
  have av (i : Fin (cap e)) : (g ⟨e,i⟩).1=l e ∨ (g ⟨e,i⟩).1=r e := (mem_filter.mp (hg ⟨e,i⟩)).2
  have he (i : Fin (cap e)) :
      (if (g ⟨e,i⟩).1=v then (1:ℚ) else 0) =
        (if r e=v then (if i∈S e then 1 else 0) else 0) +
        (if l e=v then (if i∉S e then 1 else 0) else 0) := by
    by_cases h : (g ⟨e,i⟩).1=r e
    · have hS : i∈S e := mem_filter.mpr ⟨mem_univ _,h⟩
      by_cases h' : r e=v <;> simp [hS,h,h']
    · have e' := (av i).resolve_right h
      have hS : i∉S e := fun t => h (mem_filter.mp t).2
      by_cases h' : l e=v <;> simp [hS,e',h']
  rw [show (∑ i : Fin (cap e), if (g ⟨e,i⟩).1=v then (1:ℚ) else 0)=
      ∑ i : Fin (cap e), ((if r e=v then (if i∈S e then 1 else 0) else 0) +
        (if l e=v then (if i∉S e then 1 else 0) else 0)) from sum_congr rfl (fun i _ => he i)]
  rw [sum_add_distrib]
  have count (T : Finset (Fin (cap e))) :
      (∑ i : Fin (cap e), if i∈T then (1 : ℚ) else 0)=(T.card:ℚ) := by
    rw [←sum_filter]
    simp
  have ncount :
      (∑ i : Fin (cap e), if i∉S e then (1 : ℚ) else 0)=(cap e:ℚ)-(z e:ℚ) := by
    have he := count ((S e)ᶜ)
    rw [card_compl,Fintype.card_fin,Nat.cast_sub (zle e)] at he
    simpa only [mem_compl] using he
  by_cases hL : l e=v <;> by_cases hR : r e=v <;> simp only [hL,hR,if_true,if_false,count,ncount,sum_const_zero,z]

end Rounding

section Network

variable {E V : Type} [Fintype E] [Fintype V]

structure Network (E V : Type) where
  tail : E→V
  head : E→V

variable (G : Network E V)
abbrev Flow (E : Type) := E→ℚ

def bal (x : Flow E) (v : V) :=
  ∑ e, ((if G.head e=v then x e else 0)-(if G.tail e=v then x e else 0))

theorem bal_scale (r : ℚ) (f : Flow E) (v : V) :
    bal G (fun e => r*f e) v=r*bal G f v := by
  unfold bal
  simp only [mul_sum,mul_sub,mul_ite,mul_zero]

theorem bal_add (f g : Flow E) (v : V) :
    bal G (fun e => f e+g e) v=bal G f v+bal G g v := by
  unfold bal
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hl : G.tail e=v <;> by_cases hr : G.head e=v <;> simp [hl,hr] <;> ring

theorem bal_sub (f g : Flow E) (v : V) :
    bal G (fun e => f e-g e) v=bal G f v-bal G g v := by
  have h := bal_add G f (fun i => (-1:ℚ)*g i) v
  rw [bal_scale] at h
  simpa only [neg_one_mul,← sub_eq_add_neg] using h

theorem bal_sum (x : Flow E) : (∑ v, bal G x v)=0 := by
  unfold bal
  rw [sum_comm]
  simp [sum_sub_distrib,sum_ite_eq]

theorem bal_load (cap f : Flow E) (v : V) :
    load G.tail G.head cap f v=bal G f v+∑ e, (if G.tail e=v then cap e else 0) := by
  unfold load bal
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases hl : G.tail e=v <;> by_cases hr : G.head e=v <;> simp [hl,hr] <;> ring

theorem bal_integer (z : E→Nat) (v : V) : ∃ t : Int, bal G (fun e => z e) v=(t:ℚ) := by
  refine ⟨∑ e, ((if G.head e=v then z e else 0 : Int)-(if G.tail e=v then z e else 0 : Int)),?_⟩
  push_cast
  unfold bal
  rfl

theorem round_box (lo hi : E→Nat) (x : Flow E)
    (box : ∀ e, (lo e:ℚ)≤x e ∧ x e≤hi e)
    (lock : ∀ v, ∃ k : Int, bal G x v=(k:ℚ)) :
    ∃ z : E→Nat, (∀ e, lo e≤z e ∧ z e≤hi e) ∧
      ∀ v, bal G (fun e => z e) v=bal G x v := by
  let cap (e : E) := hi e-lo e
  let f (e : E) := x e-lo e
  have lebox (e : E) : lo e≤hi e := by exact_mod_cast (box e).1.trans (box e).2
  have rf (e : E) : 0≤f e ∧ f e≤cap e := by
    dsimp [f,cap]
    rw [Nat.cast_sub (lebox e)]
    obtain ⟨a,b⟩ := box e
    exact ⟨by linarith,by linarith⟩
  have intload (v : V) : ∃ n : Nat, load G.tail G.head (fun e => (cap e:ℚ)) f v=(n:ℚ) := by
    obtain ⟨k,hk⟩ := lock v
    obtain ⟨c,hc⟩ := bal_integer G lo v
    let B : Nat := ∑ e, if G.tail e=v then cap e else 0
    have hb : (B:ℚ)=∑ e, if G.tail e=v then (cap e:ℚ) else 0 := by
      unfold B
      push_cast
      rfl
    have eq : load G.tail G.head (fun e => (cap e:ℚ)) f v=(k-c+(B:Int):Int) := by
      rw [bal_load]
      change bal G (fun e => x e-(lo e:ℚ)) v+_ = _
      rw [bal_sub,hk,hc,←hb]
      push_cast
      rfl
    have hpos : 0≤k-c+(B:Int) := by
      have p : 0≤load G.tail G.head (fun e => (cap e:ℚ)) f v := by
        unfold load
        apply sum_nonneg
        intro e _
        obtain ⟨h₁,h₂⟩ := rf e
        apply add_nonneg
        · split <;> linarith
        · split <;> linarith
      rw [eq] at p
      exact_mod_cast p
    refine ⟨(k-c+(B:Int)).toNat,?_⟩
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hpos]
    exact eq
  choose num hnum using intload
  obtain ⟨y,hy,he⟩ := round_load G.tail G.head cap f num rf hnum
  let z (e : E) := lo e+y e
  refine ⟨z,fun e => ⟨by dsimp [z]; omega,?_⟩,?_⟩
  · have b := hy e
    have h := lebox e
    dsimp [z,cap] at *
    omega
  · intro v
    have h' := (he v).trans (hnum v).symm
    rw [bal_load,bal_load,add_left_inj] at h'
    unfold z
    push_cast
    rw [bal_add,h',show f=(fun e => x e-(lo e:ℚ)) by rfl,bal_sub]
    ring

def collapse (S : Finset V) (v : V) : Option {v // v∈S} :=
  if h : v∈S then some ⟨v,h⟩ else none

def contracted (S : Finset V) : Network E (Option {v // v∈S}) := ⟨collapse S ∘ G.tail,collapse S ∘ G.head⟩

theorem collapse_iff (S : Finset V) (v : {v // v∈S}) (w : V) :
    collapse S w=some v ↔ w=v.val := by
  constructor
  · intro h
    unfold collapse at h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h)
    · contradiction
  · rintro rfl
    exact dif_pos v.property

theorem contracted_bal (S : Finset V) (x : Flow E) (v : {v // v∈S}) :
    bal (contracted G S) x (some v)=bal G x v.val := by
  unfold bal
  apply sum_congr rfl
  intro e _
  simp only [contracted,comp_apply,collapse_iff]

theorem round_partial (S : Finset V) (lo hi : E→Nat) (x : Flow E)
    (box : ∀ e, (lo e:ℚ)≤x e ∧ x e≤hi e)
    (locks : ∀ v∈S, ∃ k : Int, bal G x v=(k:ℚ)) :
    ∃ z : E→Nat, (∀ e, lo e≤z e ∧ z e≤hi e) ∧
      ∀ v∈S, bal G (fun e => z e) v=bal G x v := by
  let G' := contracted G S
  have hb : ∀ v : Option {v // v∈S}, ∃ k : Int, bal G' x v=(k:ℚ) := by
    intro v
    cases v with
    | some i => exact (contracted_bal G S x i).symm ▸ locks i.val i.property
    | none =>
      have h := bal_sum G' x
      rw [Fintype.sum_option] at h
      have known (i : {v // v∈S}) : ∃ z : Int, bal G' x (some i)=(z:ℚ) := by
        rw [contracted_bal]
        exact locks i.val i.property
      choose k hk using known
      refine ⟨-(∑ i,k i),?_⟩
      rw [Int.cast_neg,Int.cast_sum]
      simp_rw [hk] at h
      linarith
  obtain ⟨z,he,hz⟩ := round_box G' lo hi x box hb
  refine ⟨z,he,fun v hv => ?_⟩
  have hh := hz (some (⟨v,hv⟩ : {v // v∈S}))
  simpa only [G',contracted_bal] using hh

def saturated (n : ℚ) (x : Flow E) : Finset E :=
  univ.filter (fun e => x e=0 ∨ x e=n)

def Bounded (n : ℚ) (x : Flow E) := ∀ e, 0≤x e ∧ x e≤n

def directions (L : Finset V) (S : Finset E) : Submodule ℚ (Flow E) :=
  ⟨⟨⟨{x | (∀ e∈S, x e=0) ∧ ∀ v∈L, bal G x v=0}, by
    rintro x y ⟨xe,xv⟩ ⟨ye,yv⟩
    constructor
    · intro e he
      change x e+y e=0
      rw [xe e he,ye e he,add_zero]
    · intro v hv
      change bal G (fun e => x e+y e) v=0
      rw [bal_add,xv v hv,yv v hv,add_zero]⟩,by simp [bal]⟩, by
    rintro r f ⟨he,hv⟩
    refine ⟨?_,?_⟩
    · intro e eS
      change r*f e=0
      rw [he e eS,mul_zero]
    · intro v vS
      change bal G (fun e => r*f e) v=0
      rw [bal_scale,hv v vS,mul_zero]⟩

theorem direction_zero {L : Finset V} {S : Finset E} {x : Flow E}
    (h : x∈directions G L S) (e : E) (he : e∈S) : x e=0 := h.1 e he
theorem direction_bal {L : Finset V} {S : Finset E} {x : Flow E}
    (h : x∈directions G L S) (v : V) (hv : v∈L) : bal G x v=0 := h.2 v hv

theorem direction_antitone (L : Finset V) {S T : Finset E} (h : S⊆T) :
    directions G L T ≤ directions G L S := fun _ a => ⟨fun z hz => a.1 z (h hz),a.2⟩

theorem fixed_max {n : Nat} (x : E→Nat) (hx : ∀ e, x e≤n) :
    ∃ z : E→Nat, (∀ e, z e≤n) ∧ (∀ v, bal G (fun e => z e) v=bal G (fun e => x e) v) ∧
      saturated (n:ℚ) (fun e => x e) ⊆ saturated (n:ℚ) (fun e => z e) ∧
      (∀ e, x e=0 ∨ x e=n → z e=x e) ∧
      ∀ f : E→Nat, (∀ e, f e≤n) →
        (∀ v, bal G (fun e => f e) v=bal G (fun e => x e) v) →
        (∀ e, x e=0 ∨ x e=n → f e=x e) →
        (saturated (n:ℚ) (fun e => f e)).card ≤ (saturated (n:ℚ) (fun e => z e)).card := by
  let S : Finset (E→Fin (n+1)) := univ.filter
    (fun g => (∀ v, bal G (fun e => (g e).val) v=bal G (fun e => x e) v) ∧
      ∀ e, x e=0 ∨ x e=n → (g e).val=x e)
  have hne : S.Nonempty := ⟨fun e => ⟨x e,Nat.lt_succ_of_le (hx e)⟩,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  let score (g : E→Fin (n+1)) := (saturated (n:ℚ) (fun e => (g e).val)).card
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup S hne score
  obtain ⟨ma,pa⟩ := (mem_filter.mp ha).2
  refine ⟨fun e => (a e).val,fun e => Nat.le_of_lt_succ (a e).isLt,ma,?_,pa,?_⟩
  · intro e he
    simp only [saturated,mem_filter,mem_univ,true_and,Nat.cast_eq_zero,Nat.cast_inj] at he ⊢
    simpa only [pa e he] using he
  · intro f hf hs hp
    let g (e : E) : Fin (n+1) := ⟨f e,Nat.lt_succ_of_le (hf e)⟩
    have gg : g∈S := mem_filter.mpr ⟨mem_univ _,hs,hp⟩
    exact (le_sup (f := score) gg).trans_eq ea

theorem sat_member (n : ℚ) (x : Flow E) (e : E) :
    e∈saturated n x ↔ x e=0 ∨ x e=n := by simp [saturated]

theorem round_at {n : Nat} (x : Flow E) (h : Bounded n x)
    (i : ∀ v, ∃ z : Int, bal G x v=(z:ℚ)) :
    ∃ z : E→Nat, (∀ e, z e≤n) ∧ (∀ v, bal G (fun e => z e) v=bal G x v) ∧
      ∀ e∈saturated n x, (z e:ℚ)=x e := by
  let lo (e : E) := if x e=(n:ℚ) then n else 0
  let hi (e : E) := if x e=0 then 0 else n
  have hb (e : E) : (lo e:ℚ)≤x e ∧ x e≤hi e := by
    constructor
    · unfold lo
      split
      · exact le_of_eq (by assumption : x e=(n:ℚ)).symm
      · simpa only [Nat.cast_zero] using (h e).1
    · unfold hi
      split
      · exact le_of_eq (by assumption : x e=0)
      · exact (h e).2
  obtain ⟨z,hb',hz⟩ := round_box G lo hi x hb i
  refine ⟨z,fun e => (hb' e).2.trans ?_,hz,?_⟩
  · unfold hi
    split <;> omega
  · intro e he
    rcases (sat_member _ _ _).mp he with h₀|h₁
    · have hn : z e≤0 := (hb' e).2.trans_eq (if_pos h₀)
      simp [h₀,Nat.eq_zero_of_le_zero hn]
    · have hn : n≤z e := (if_pos h₁).symm.trans_le (hb' e).1
      have hu : z e≤n := (hb' e).2.trans (by unfold hi; split <;> omega)
      rw [le_antisymm hu hn,h₁]

def margin (n x d : ℚ) := if 0 < d then (n-x)/d else x/(-d)

theorem margin_pos {n x d : ℚ} (h : 0 < x ∧ x < n) (d0 : d≠0) : 0 < margin n x d := by
  unfold margin
  split
  · exact div_pos (sub_pos.mpr h.2) (by assumption)
  · exact div_pos h.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) d0))

theorem margin_stays {n x d t : ℚ} (h : 0≤x ∧ x≤n) (ht : 0≤t) (u : t ≤ margin n x d) :
    0≤x+t*d ∧ x+t*d≤n := by
  by_cases he : d=0
  · simpa only [he,mul_zero,add_zero] using h
  by_cases hp : 0 < d
  · have h₀ := (le_div_iff₀ hp).mp (by simpa only [margin,if_pos hp] using u)
    exact ⟨add_nonneg h.1 (mul_nonneg ht hp.le),by linarith only [h₀]⟩
  · have hn : 0 < -d := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) he)
    have h₀ := (le_div_iff₀ hn).mp (by simpa only [margin,if_neg hp] using u)
    have h₁ := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hp)
    exact ⟨by linarith only [h₀],by linarith only [h₁,h.2]⟩

theorem margin_hits {n x d : ℚ} (hd : d≠0) :
    x+margin n x d*d=0 ∨ x+margin n x d*d=n := by
  by_cases hp : 0 < d
  · right
    rw [margin,if_pos hp,div_mul_cancel₀ _ hd]
    ring
  · left
    have hb := div_mul_cancel₀ x (neg_ne_zero.mpr hd)
    rw [margin,if_neg hp]
    linarith only [hb]

set_option maxHeartbeats 480000 in
theorem perturb {n : ℚ} {x d : Flow E} (h : Bounded n x)
    (dS : ∀ e∈saturated n x, d e=0) (ne : d≠0) :
    ∃ r : ℚ, let z : Flow E := fun e => x e+r*d e
      Bounded n z ∧ (∀ e∈saturated n x, z e=x e) ∧ saturated n x ⊂ saturated n z := by
  let F := (univ : Finset E).filter (fun e => d e≠0)
  have dne : ∃ e, d e≠0 := by
    by_contra hm
    exact ne (funext (fun i => Classical.byContradiction (fun hh => hm ⟨i,hh⟩)))
  have nonempty : F.Nonempty := by
    obtain ⟨e,he⟩ := dne
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  let t (e : E) := margin n (x e) (d e)
  obtain ⟨e,he,em⟩ := exists_max_image F (fun e => -t e) nonempty
  let m := t e
  have h_min (a : E) (ha : d a≠0) : m≤t a :=
    neg_le_neg_iff.mp (em a (mem_filter.mpr ⟨mem_univ _,ha⟩))
  have free (a : E) (ha : d a≠0) : 0<x a ∧ x a<n := by
    have hs : a∉saturated n x := fun he => ha (dS a he)
    simp only [sat_member,not_or] at hs
    exact ⟨lt_of_le_of_ne (h a).1 (Ne.symm hs.1),lt_of_le_of_ne (h a).2 hs.2⟩
  have en : d e≠0 := (mem_filter.mp he).2
  have mpos : 0 < m := margin_pos (free e en) en
  let z (e : E) := x e+m*d e
  have zs (a : E) (ha : a∈saturated n x) : z a=x a := by simp [z,dS a ha]
  have fin : Bounded n z := by
    intro a
    by_cases hh : d a=0
    · simpa only [z,hh,mul_zero,add_zero] using h a
    · exact margin_stays (h a) mpos.le (h_min a hh)
  refine ⟨m,fin,zs,?_⟩
  have hn : e∈saturated n z := (sat_member n z e).mpr (margin_hits en)
  have enot : e∉saturated n x := fun h => en (dS e h)
  refine Finset.ssubset_iff_exists_subset_erase.mpr ⟨e,hn,?_⟩
  intro a ha
  refine mem_erase.mpr ⟨fun h => enot (h ▸ ha),?_⟩
  have E := (sat_member n x a).mp ha
  apply (sat_member n z a).mpr
  rw [zs a ha]
  exact E

def restrictedBal (C : Finset V) (L : Finset V) (S : Finset E) :
    directions G L S →ₗ[ℚ] ({v // v∈C}→ℚ) where
  toFun := fun x v => bal G x.val v.val
  map_add' a b := funext (fun v => bal_add G a.val b.val v.val)
  map_smul' r a := funext (fun v => bal_scale G r a.val v.val)

theorem max_rank {n : Nat} (x : E→Nat) (hx : ∀ e, x e≤n) (L C : Finset V) (v₀ : V)
    (all : ∀ v, v≠v₀ → v∈L ∨ v∈C) :
    ∃ z : E→Nat, (∀ e, z e≤n) ∧ (∀ v, bal G (fun e => z e) v=bal G (fun e => x e) v) ∧
      (∀ e, x e=0 ∨ x e=n → z e=x e) ∧
      Module.finrank ℚ (directions G L (saturated (n:ℚ) (fun e => z e)))≤C.card := by
  -- A direction preserving every balance could saturate another edge without freeing any old one.
  obtain ⟨z,bd,hb,hs,he,hmax⟩ := fixed_max G x hx
  refine ⟨z,bd,hb,he,?_⟩
  let X : Flow E := fun e => z e
  let S := saturated (n:ℚ) X
  let d := restrictedBal G C L S
  have hd : Injective d := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro a a0
    have hz (v : V) (h : v≠v₀) : bal G a.val v=0 := by
      rcases all v h with hL|hC
      · exact direction_bal G a.property v hL
      · exact congrFun a0 ⟨v,hC⟩
    have hz' : ∀ v, bal G a.val v=0 := by
      intro v
      by_cases he : v=v₀
      · subst v
        have hb := bal_sum G a.val
        rwa [sum_eq_single v₀ (fun j _ hj => hz j hj) (by simp)] at hb
      · exact hz v he
    by_contra a_ne
    have nv : a.val≠0 := fun he => a_ne (Subtype.ext he)
    have hx' : Bounded n X := fun e => ⟨by positivity,by change (z e:ℚ)≤n; exact_mod_cast bd e⟩
    obtain ⟨t,bounds,sat,strict⟩ := perturb hx' (direction_zero G a.property) nv
    have Yeq (v : V) : bal G (fun e => X e+t*a.val e) v=bal G X v := by
      rw [bal_add,bal_scale,hz' v,mul_zero,add_zero]
    have hn (v : V) : ∃ k : Int, bal G (fun e => X e+t*a.val e) v=(k:ℚ) := by
      rw [Yeq]
      exact bal_integer G z v
    obtain ⟨y,hY,hy,hyS⟩ := round_at G (fun e => X e+t*a.val e) bounds hn
    have hyX : ∀ e, x e=0 ∨ x e=n → y e=x e := by
      intro e hx'
      have hxS : e∈saturated (n:ℚ) (fun e => x e) := by
        apply (sat_member _ _ _).mpr
        exact hx'.imp (fun h => by simp [h]) (fun h => by simp [h])
      have d₀ := hs hxS
      have p : e∈saturated (n:ℚ) (fun e => X e+t*a.val e) := strict.le d₀
      have eq := (hyS e p).trans (sat e d₀)
      change (y e:ℚ)=(z e:ℚ) at eq
      exact (Nat.cast_inj.mp eq).trans (he e hx')
    have hnZ (v : V) : bal G (fun e => y e) v=bal G (fun e => x e) v :=
      (hy v).trans ((Yeq v).trans (hb v))
    have mt := hmax y hY hnZ hyX
    have sub : saturated (n:ℚ) (fun e => X e+t*a.val e)⊆saturated (n:ℚ) (fun e => y e) := by
      intro e he
      have h := (sat_member _ _ _).mp he
      apply (sat_member _ _ _).mpr
      rw [hyS e he]
      exact h
    exact (not_lt_of_ge mt) ((card_lt_card strict).trans_le (card_le_card sub))
  exact (LinearMap.finrank_le_finrank_of_injective hd).trans (by
    simp only [Module.finrank_pi,Fintype.card_coe,le_refl])

def Locked (L : Finset V) (q : V→Int) (n : Nat) (f : E→Nat) :=
  ∀ v∈L, bal G (fun e => f e) v=(n:ℚ)*(q v:ℚ)

theorem one_piece {L : Finset V} {q : V→Int} {n : Nat} {x : E→Nat} (hp : 0<n) (bd : ∀ e, x e≤n)
    (hx : Locked G L q n x) :
    ∃ f : E→Nat, (∀ e, f e≤1) ∧ Locked G L q 1 f ∧
      (∀ e, x e=0 → f e=0) ∧ (∀ e, x e=n → f e=1) := by
  let lo (e : E) := if x e=n then 1 else 0
  let hi (e : E) := if x e=0 then 0 else 1
  let X (e : E) : ℚ := (n:ℚ)⁻¹*(x e:ℚ)
  have pR : (0:ℚ)<n := by exact_mod_cast hp
  have nz : (n:ℚ)≠0 := pR.ne.symm
  have box (e : E) : (lo e:ℚ)≤X e ∧ X e≤hi e := by
    have h₁ : 0≤X e := by dsimp [X]; positivity
    have h₂ : X e≤1 := by
      have p : (x e:ℚ)≤n := by exact_mod_cast bd e
      simp only [X,inv_mul_eq_div,div_le_one pR]
      exact p
    by_cases h : x e=0
    · have hn : x e≠n := fun e => hp.ne' (e.symm.trans h)
      rw [show lo e=0 from if_neg hn,show hi e=0 from if_pos h]
      simp only [Nat.cast_zero,X,h,mul_zero,le_refl,and_self]
    · by_cases hn : x e=n
      · rw [show lo e=1 from if_pos hn,show hi e=1 from if_neg h]
        have u : X e=1 := by
          simp only [X,hn,inv_mul_cancel₀ nz]
        simp only [u,Nat.cast_one,le_refl,and_self]
      · exact ⟨by simpa [lo,hn] using h₁,by simpa [hi,h] using h₂⟩
  have lin (v : V) (hv : v∈L) : bal G X v=(q v:ℚ) := by
    unfold X
    rw [bal_scale,hx v hv,←mul_assoc,inv_mul_cancel₀ nz,one_mul]
  obtain ⟨f,bo,bl⟩ := round_partial G L lo hi X box (fun v hv => ⟨q v,lin v hv⟩)
  refine ⟨f,fun e => (bo e).2.trans (by unfold hi; split <;> omega),
    fun v hv => by rw [bl v hv,lin _ hv,Nat.cast_one,one_mul],?_ ,?_⟩
  · intro e he
    exact Nat.eq_zero_of_le_zero ((bo e).2.trans_eq (if_pos he))
  · intro e he
    have hb := (bo e).1
    have hc := (bo e).2
    have hz : x e≠0 := fun h => hp.ne' (he.symm.trans h)
    rw [show lo e=1 from if_pos he] at hb
    rw [show hi e=1 from if_neg hz] at hc
    omega

theorem step_units {n t : Nat} {x f : E→Nat} (tf : t≤n) (hX : ∀ e, x e≤n)
    (hF : ∀ e, f e≤1) (h : ∀ e, t ≤ (if f e=1 then x e else n-x e)) :
    (∀ e, t*f e≤x e) ∧ (∀ e, x e-t*f e≤n-t) := by
  have b (e : E) : f e=0 ∨ f e=1 := by have hd := hF e; omega
  constructor
  · intro e
    have p := h e
    rcases b e with h0|h1 <;> simp_all [Nat.mul_zero,Nat.mul_one]
  · intro e
    have p := h e
    have d := hX e
    rcases b e with h0|h1
    · simp only [h0,Nat.mul_zero,Nat.sub_zero] at *
      simp only [if_neg (by decide : ¬(0:Nat)=1)] at p
      omega
    · simp only [h1,Nat.mul_one] at *
      omega

theorem locked_residual {L : Finset V} {q : V→Int} {n t : Nat} {x f : E→Nat}
    (tf : t≤n) (hdom : ∀ e, t*f e≤x e) (hx : Locked G L q n x) (hf : Locked G L q 1 f) :
    Locked G L q (n-t) (fun e => x e-t*f e) := by
  intro v hv
  have h (e : E) : ((x e-t*f e : Nat):ℚ)=(x e:ℚ)-(t:ℚ)*(f e:ℚ) := by
    rw [Nat.cast_sub (hdom e),Nat.cast_mul]
  simp_rw [h]
  rw [bal_sub,bal_scale,hx v hv,hf v hv,Nat.cast_sub tf,Nat.cast_one,one_mul]
  ring

set_option maxHeartbeats 500000 in
theorem greedy (L : Finset V) (q : V→Int) (d : Nat) :
    ∀ (n : Nat) (x : E→Nat), (∀ e, x e≤n) → Locked G L q n x →
    Module.finrank ℚ (directions G L (saturated (n:ℚ) (fun e => x e)))≤d →
    2*(d+1)<n →
    ∃ f : E→Nat, (∀ e, f e≤1) ∧ Locked G L q 1 f ∧
      (∀ e, 3*f e≤x e ∧ x e-3*f e≤n-3) := by
  -- Peeling fewer than three copies activates a new equality and strictly lowers the free dimension.
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro n x bd hx hdim nBig
    have hp : 0<n := by omega
    obtain ⟨f,fb,fl,fz,fn⟩ := one_piece G hp bd hx
    let slack (e : E) := if f e=1 then x e else n-x e
    let C : Finset Nat := insert n (univ.image slack)
    let t := C.min' ⟨n,mem_insert_self n _⟩
    have min_t : t∈C := min'_mem _ _
    have tn : t≤n := min'_le _ _ (mem_insert_self n _)
    have tt (e : E) : t ≤ slack e := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
    have tp : 0<t := by
      rcases mem_insert.mp min_t with eq|h
      · omega
      · obtain ⟨e,_,ee⟩ := mem_image.mp h
        rw [←ee]
        unfold slack
        split
        · by_contra! he
          have zz := fz e (by omega)
          omega
        · have b := bd e
          by_contra! he
          have hh := fn e (by omega)
          contradiction
    by_cases tt3 : 3≤t
    · obtain ⟨h₀,h₁⟩ := step_units (tt3.trans tn) bd fb (fun e => tt3.trans (tt e))
      exact ⟨f,fb,fl,fun e => ⟨h₀ e,h₁ e⟩⟩
    · have th : t<n := by omega
      obtain ⟨e,_,es⟩ := mem_image.mp ((mem_insert.mp min_t).resolve_left th.ne)
      have dom (e : E) : t ≤ (if f e=1 then x e else n-x e) := tt e
      obtain ⟨a,b⟩ := step_units tn bd fb dom
      let y (e : E) := x e-t*f e
      have hy : Locked G L q (n-t) y := locked_residual G tn a hx fl
      let S := saturated (n:ℚ) (fun e => x e)
      let T := saturated ((n-t:Nat):ℚ) (fun e => y e)
      have hs : S⊆T := by
        intro i h
        have he : x i=0 ∨ x i=n := by simpa [S,sat_member] using h
        apply (sat_member _ _ _).mpr
        rcases he with h|h
        · left
          simp [y,h,fz i h]
        · right
          simp [y,h,fn i h]
      have h_pivot : e∈T := by
        apply (sat_member _ _ _).mpr
        by_cases h : f e=1
        · left
          rw [show slack e=x e by simp [slack,h]] at es
          simp [y,h,es]
        · right
          have f0 : f e=0 := by have b := fb e; omega
          have p := bd e
          rw [show slack e=n-x e by simp [slack,h]] at es
          have p' : x e=n-t := by omega
          simp [y,f0,p']
      have orig_free : e∉S := by
        intro he
        have k : x e=0 ∨ x e=n := by simpa [S,sat_member] using he
        rcases k with k|k
        · have eq : slack e=n := by simp [slack,k,fz e k]
          exact th.ne (es.symm.trans eq)
        · have eq : slack e=n := by simp [slack,k,fn e k]
          exact th.ne (es.symm.trans eq)
      let delta (e : E) : ℚ := (x e:ℚ)-(n:ℚ)*(f e:ℚ)
      have dS : delta∈directions G L S := by
        constructor
        · intro e he
          have h : x e=0 ∨ x e=n := by simpa [S,sat_member] using he
          rcases h with h|h
          · simp [delta,h,fz e h]
          · simp [delta,h,fn e h]
        · intro v hv
          change bal G (fun e => (x e:ℚ)-(n:ℚ)*(f e:ℚ)) v=0
          rw [bal_sub,bal_scale,hx v hv,fl v hv,Nat.cast_one,one_mul,sub_self]
      have dNZ : delta e≠0 := by
        intro z
        have mm : x e=0 ∨ x e=n := by
          have bb := fb e
          have cc : f e=0 ∨ f e=1 := by omega
          rcases cc with cc|cc
          · left
            simpa [delta,cc] using z
          · right
            have eq : (x e:ℚ)-(n:ℚ)=0 := by simpa [delta,cc] using z
            exact_mod_cast sub_eq_zero.mp eq
        exact orig_free (by simpa [S,sat_member] using mm)
      have strict : directions G L T < directions G L S := by
        apply lt_of_le_of_ne (direction_antitone G L hs)
        intro eq
        have dT : delta∈directions G L T := eq.symm ▸ dS
        exact dNZ (direction_zero G dT e h_pivot)
      let d' := Module.finrank ℚ (directions G L T)
      have deltaD : d'<d := (Submodule.finrank_lt_finrank_of_lt strict).trans_le hdim
      have range : 2*(d'+1)<n-t := by omega
      obtain ⟨g,gb,gl,ge⟩ := ih d' deltaD (n-t) y b hy le_rfl range
      refine ⟨g,gb,gl,fun e => ?_⟩
      obtain ⟨c,d⟩ := ge e
      have a := a e
      change 3*g e ≤ x e-t*f e at c
      change x e-t*f e-3*g e≤n-t-3 at d
      have opp : t*f e≤t := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left t (fb e)
      omega

end Network

section Heights

def mod3 (z : Int) : Fin 3 := ⟨(z % 3).toNat, by
  have h := Int.emod_nonneg z (by decide : (3:Int)≠0)
  have u := Int.emod_lt_of_pos z (by decide : (0:Int)<3)
  omega⟩

theorem mod3_add (x y : Int) : mod3 (x+y)=mod3 x+mod3 y := by
  apply Fin.ext
  have h₀ := Int.emod_nonneg x (by decide : (3:Int)≠0)
  have h₁ := Int.emod_nonneg y (by decide : (3:Int)≠0)
  have ht := Int.emod_nonneg (x+y) (by decide : (3:Int)≠0)
  change ((x+y) % 3).toNat=((x % 3).toNat+(y % 3).toNat) % 3
  omega

theorem mod3_neg (x : Int) : mod3 (-x)= -mod3 x := by
  have h := mod3_add (-x) x
  rw [neg_add_cancel] at h
  exact add_right_cancel (h.symm.trans (neg_add_cancel (mod3 x)).symm)

theorem mod3_sub (x y : Int) : mod3 (x-y)=mod3 x-mod3 y := by
  rw [sub_eq_add_neg,mod3_add,mod3_neg,sub_eq_add_neg]

theorem mod3_mul3 (x : Int) : mod3 (3*x)=0 := by
  apply Fin.ext
  change ((3*x) % 3).toNat=0
  omega

def spin (a b : Fin 3) : Int := if (a.val+1) % 3 = b.val then 1 else -1
def skipBit (a b : Fin 3) : Int := if (a.val+1) % 3 = b.val then 0 else 1

theorem skip_range (a b : Fin 3) : 0 ≤ skipBit a b ∧ skipBit a b≤1 := by
  unfold skipBit
  split <;> omega

theorem skip_spin (a b : Fin 3) : spin a b=1-2*skipBit a b := by
  unfold spin skipBit
  split <;> omega

theorem skip_inverse (a b : Fin 3) (h : a≠b) : skipBit b a=1-skipBit a b := by
  revert a b
  decide

theorem skip_of_delta (a b : Fin 3) (x : Int) (h : 0≤x ∧ x≤1) (eq : b=a+1+mod3 x) :
    a≠b ∧ skipBit a b=x := by
  have c : x=0 ∨ x=1 := by omega
  rcases c with rfl|rfl
  · revert a b
    decide
  · revert a b
    decide

theorem cell_closed (a b c d : Fin 3) (h₁ : a≠b) (h₂ : b≠c) (h₃ : d≠c) (h₄ : a≠d) :
    skipBit a b+skipBit b c-skipBit d c-skipBit a d=0 := by
  revert a b c d
  decide

def hx (f : Color) (x y : Nat) := skipBit (f x y) (f (x+1) y)
def hy (f : Color) (x y : Nat) := skipBit (f x y) (f x (y+1))
def segX (f : Color) (x y k : Nat) := ∑ i∈range k, hx f (x+i) y
def segY (f : Color) (x y k : Nat) := ∑ i∈range k, hy f x (y+i)

theorem segment_bounds (f : Color) (x y k : Nat) :
    (0 ≤ segX f x y k ∧ segX f x y k≤(k:Int)) ∧
      (0 ≤ segY f x y k ∧ segY f x y k≤(k:Int)) := by
  have b (F : Nat→Int) (h : ∀ i, 0≤F i ∧ F i≤1) :
      0≤(∑ i∈range k,F i) ∧ (∑ i∈range k,F i)≤(k:Int) := by
    refine ⟨sum_nonneg (fun i _ => (h i).1),?_⟩
    have hh := sum_le_sum (s := range k) (fun i _ => (h i).2)
    simpa using hh
  exact ⟨b _ (fun _ => skip_range _ _),b _ (fun _ => skip_range _ _)⟩

theorem telescopes (g h : Nat→Nat→Int) (a b k : Nat) :
    (∑ i∈range k, ∑ j∈range k,
      (g (a+i) (b+j)+h (a+i+1) (b+j)-g (a+i) (b+j+1)-h (a+i) (b+j))) =
    ∑ i∈range k, (g (a+i) b+h (a+k) (b+i)-g (a+i) (b+k)-h a (b+i)) := by
  have eq (i j : Nat) :
      g (a+i) (b+j)+h (a+i+1) (b+j)-g (a+i) (b+j+1)-h (a+i) (b+j) =
      (g (a+i) (b+j)-g (a+i) (b+(j+1)))+(h (a+(i+1)) (b+j)-h (a+i) (b+j)) := by
    simp only [Nat.add_assoc]
    ring
  simp_rw [eq,sum_add_distrib]
  have hg (i : Nat) :
      (∑ j∈range k, (g (a+i) (b+j)-g (a+i) (b+(j+1))))=g (a+i) b-g (a+i) (b+k) := by
    have e := Finset.sum_range_sub (fun j => g (a+i) (b+j)) k
    simp only [Nat.add_zero] at e
    calc
      _ = -(∑ j∈range k, (g (a+i) (b+(j+1))-g (a+i) (b+j))) := by
        rw [←sum_neg_distrib]
        exact sum_congr rfl (fun j _ => (neg_sub _ _).symm)
      _ = _ := by rw [e,neg_sub]
  simp_rw [hg]
  rw [sum_comm (s := range k) (t := range k) (f := fun i j => h (a+(i+1)) (b+j)-h (a+i) (b+j))]
  have hh (j : Nat) :
      (∑ i∈range k, (h (a+(i+1)) (b+j)-h (a+i) (b+j)))=h (a+k) (b+j)-h a (b+j) := by
    simpa only [Nat.add_zero] using Finset.sum_range_sub (fun i => h (a+i) (b+j)) k
  simp_rw [hh]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem rectangle_closed (f : Color) (x y k : Nat)
    (hf : ∀ i < k, ∀ j < k,
      f (x+i) (y+j)≠f (x+i+1) (y+j) ∧
      f (x+i+1) (y+j)≠f (x+i+1) (y+j+1) ∧
      f (x+i) (y+j+1)≠f (x+i+1) (y+j+1) ∧
      f (x+i) (y+j)≠f (x+i) (y+j+1)) :
    segX f x y k+segY f (x+k) y k-segX f x (y+k) k-segY f x y k=0 := by
  have eq := telescopes (hx f) (hy f) x y k
  have hz : (∑ i∈range k, ∑ j∈range k, (hx f (x+i) (y+j)+hy f (x+i+1) (y+j)-
      hx f (x+i) (y+j+1)-hy f (x+i) (y+j)))=0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    obtain ⟨a,b,c,d⟩ := hf i (mem_range.mp hi) j (mem_range.mp hj)
    exact cell_closed _ _ _ _ a b c d
  rw [hz,sum_sub_distrib,sum_sub_distrib,sum_add_distrib] at eq
  exact eq.symm

def interpolation (k a b c : Int) (i j : Int) :=
  ((k-i)*(k-j)*0 + i*(k-j)*a + (k-i)*j*b + i*j*c)/(k*k)

theorem edge_h_0 (k a b c i : Int) (hk : 0<k) :
    interpolation k a b c i 0=i*a/k := by
  unfold interpolation
  rw [show (k-i)*(k-0)*0+i*(k-0)*a+(k-i)*0*b+i*0*c = (i*a)*k by ring]
  exact Int.mul_ediv_mul_of_pos_left (i*a) k hk

theorem edge_v_0 (k a b c j : Int) (hk : 0<k) :
    interpolation k a b c 0 j=j*b/k := by
  unfold interpolation
  rw [show (k-0)*(k-j)*0+0*(k-j)*a+(k-0)*j*b+0*j*c = (j*b)*k by ring]
  exact Int.mul_ediv_mul_of_pos_left (j*b) k hk

theorem edge_h_1 (k a b c i : Int) (hk : 0<k) :
    interpolation k a b c i k=b+i*(c-b)/k := by
  unfold interpolation
  rw [show (k-i)*(k-k)*0+i*(k-k)*a+(k-i)*k*b+i*k*c = (i*(c-b))*k+b*(k*k) by ring]
  rw [Int.add_mul_ediv_right _ _ (ne_of_gt (mul_pos hk hk)),Int.mul_ediv_mul_of_pos_left _ k hk,add_comm]

theorem edge_v_1 (k a b c j : Int) (hk : 0<k) :
    interpolation k a b c k j=a+j*(c-a)/k := by
  unfold interpolation
  rw [show (k-k)*(k-j)*0+k*(k-j)*a+(k-k)*j*b+k*j*c = (j*(c-a))*k+a*(k*k) by ring]
  rw [Int.add_mul_ediv_right _ _ (ne_of_gt (mul_pos hk hk)),Int.mul_ediv_mul_of_pos_left _ k hk,add_comm]

theorem between_floor (n z d : Int) (hd : 0<d) (hz : 0≤z ∧ z≤d) :
    0≤(n+z)/d-n/d ∧ (n+z)/d-n/d≤1 := by
  have a := Int.ediv_le_ediv (a := n) (b := n+z) (c := d) hd (by omega)
  have b := Int.ediv_le_ediv (a := n+z) (b := n+d*1) (c := d) hd (by omega)
  rw [Int.add_mul_ediv_left _ _ (ne_of_gt hd)] at b
  omega

theorem interp_move (k a b c i j : Int) (hp : 0<k) (hJ : 0≤j ∧ j≤k)
    (h₁ : 0≤a ∧ a≤k) (h₂ : 0≤c-b ∧ c-b≤k) :
    0 ≤ interpolation k a b c (i+1) j-interpolation k a b c i j ∧
      interpolation k a b c (i+1) j-interpolation k a b c i j≤1 := by
  let d := (k-j)*a+j*(c-b)
  have l : 0≤d := add_nonneg (mul_nonneg (sub_nonneg.mpr hJ.2) h₁.1) (mul_nonneg hJ.1 h₂.1)
  have u : d≤k*k := by
    have l := mul_le_mul_of_nonneg_left h₁.2 (sub_nonneg.mpr hJ.2)
    have r := mul_le_mul_of_nonneg_left h₂.2 hJ.1
    dsimp [d]
    nlinarith
  unfold interpolation
  rw [show (k-(i+1))*(k-j)*0+(i+1)*(k-j)*a+(k-(i+1))*j*b+(i+1)*j*c =
    ((k-i)*(k-j)*0+i*(k-j)*a+(k-i)*j*b+i*j*c)+d by dsimp [d]; ring]
  exact between_floor _ d _ (mul_pos hp hp) ⟨l,u⟩

theorem interpolation_swap (k a b c i j : Int) :
    interpolation k a b c i j=interpolation k b a c j i := by
  unfold interpolation
  congr 1
  ring

end Heights

section Grid

structure Mesh where
  s : Nat
  b : Nat
  l : Nat
  s0 : 2 ≤ s
  b0 : 0 < b
  l0 : 2 ≤ l

variable (M : Mesh)
def Mesh.period := M.b+M.l
def Mesh.d := M.s*M.period+M.b
abbrev Tile := Fin M.d × Fin M.d
abbrev Hole := Fin M.s × Fin M.s
abbrev Axis := Fin M.d × Fin (M.d+1)
abbrev Edge := Axis M ⊕ Axis M
abbrev Face := Option (Tile M ⊕ Hole M)

def live (x y : Nat) :=
  x<M.d ∧ y<M.d ∧ (x % M.period < M.b ∨ y % M.period < M.b)
def alive (t : Tile M) := live M t.1.val t.2.val

theorem period_pos : 0<M.period := by unfold Mesh.period; have := M.b0; omega
theorem b_lt : M.b<M.period := by unfold Mesh.period; have := M.l0; omega
theorem d_pos : 0<M.d := by unfold Mesh.d; have := M.b0; omega

theorem div_slot (x n r : Nat) (h : r<x) :
    (n*x+r)/x=n ∧ (n*x+r) % x=r := by
  have h₀ : 0 < x := by omega
  constructor
  · rw [Nat.mul_comm n x,Nat.mul_add_div h₀,Nat.div_eq_of_lt h,Nat.add_zero]
  · simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt h]

theorem max_index {x : Nat} (hx : x<M.d) : x/M.period≤M.s := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (period_pos M)).mpr
  rw [Nat.succ_mul]
  have hb := b_lt M
  unfold Mesh.d at hx
  omega

theorem strict_index {x : Nat} (hx : x<M.d) (hr : M.b≤x % M.period) : x/M.period<M.s := by
  have q := max_index M hx
  by_contra! he
  have hEq : x/M.period=M.s := le_antisymm q he
  have h := Nat.mod_add_div x M.period
  rw [hEq,Nat.mul_comm M.period] at h
  unfold Mesh.d at hx
  omega

def tileFace (t : Tile M) : Tile M ⊕ Hole M :=
  if h : alive M t then .inl t else
    .inr (⟨t.1.val/M.period,by
      apply strict_index M t.1.isLt
      by_contra! e
      exact h ⟨t.1.isLt,t.2.isLt,Or.inl e⟩⟩,
      ⟨t.2.val/M.period,by
        apply strict_index M t.2.isLt
        by_contra! e
        exact h ⟨t.1.isLt,t.2.isLt,Or.inr e⟩⟩)

def lowerEdge (t : Tile M) : Edge M := .inl (t.1,t.2.castSucc)
def upperEdge (t : Tile M) : Edge M := .inl (t.1,t.2.succ)
def leftEdge (t : Tile M) : Edge M := .inr (t.2,t.1.castSucc)
def rightEdge (t : Tile M) : Edge M := .inr (t.2,t.1.succ)

def above (e : Axis M) : Option (Tile M) :=
  if h : e.2.val<M.d then some (e.1,⟨e.2.val,h⟩) else none
def below (e : Axis M) : Option (Tile M) :=
  if h : 0<e.2.val then some (e.1,⟨e.2.val-1,by have a := e.2.isLt; omega⟩) else none

def rawHead : Edge M→Option (Tile M)
  | .inl e => above M e
  | .inr e => (below M e).map Prod.swap
def rawTail : Edge M→Option (Tile M)
  | .inl e => below M e
  | .inr e => (above M e).map Prod.swap

def gridGraph : Network (Edge M) (Face M) :=
  ⟨fun e => (rawTail M e).map (tileFace M),fun e => (rawHead M e).map (tileFace M)⟩

theorem above_iff (e : Axis M) (t : Tile M) :
    above M e=some t ↔ e=(t.1,t.2.castSucc) := by
  by_cases h : e.2.val<M.d
  · rw [above,dif_pos h]
    constructor
    · intro he
      have he := Option.some.inj he
      exact Prod.ext (congrArg (fun t : Tile M => t.1) he) (Fin.ext (congrArg (fun z : Tile M => z.2.val) he))
    · intro he
      subst e
      cases t
      rfl
  · rw [above,dif_neg h]
    constructor
    · intro e
      cases e
    · intro e
      subst e
      exact (h t.2.isLt).elim

theorem below_iff (e : Axis M) (t : Tile M) :
    below M e=some t ↔ e=(t.1,t.2.succ) := by
  by_cases h : 0<e.2.val
  · rw [below,dif_pos h]
    constructor
    · intro he
      have eq := Option.some.inj he
      refine Prod.ext (congrArg (fun t : Tile M => t.1) eq) (Fin.ext ?_)
      have h' := congrArg (fun z : Tile M => z.2.val) eq
      change e.2.val-1=t.2.val at h'
      change e.2.val=t.2.val+1
      omega
    · intro he
      subst e
      cases t
      rfl
  · rw [below,dif_neg h]
    constructor
    · intro he
      cases he
    · intro he
      subst e
      exact (h (Nat.zero_lt_succ _)).elim

theorem map_swap_iff (a : Option (Tile M)) (t : Tile M) :
    a.map Prod.swap=some t ↔ a=some t.swap := by
  cases a with
  | none => simp
  | some a => cases a; cases t; simp [Prod.swap,and_comm]

def delta {K : Type} [AddCommGroup K] (A : Edge M→K) (t : Tile M) :=
  A (lowerEdge M t)+A (rightEdge M t)-A (upperEdge M t)-A (leftEdge M t)

theorem raw_eq (A : Edge M→ℚ) (t : Tile M) :
    bal ⟨rawTail M,rawHead M⟩ A (some t)=delta M A t := by
  unfold bal delta
  rw [sum_sub_distrib,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [rawHead,rawTail,above_iff,below_iff,map_swap_iff,sum_ite_eq',mem_univ,if_true,
    lowerEdge,upperEdge,rightEdge,leftEdge,Prod.swap]
  all_goals ring

theorem same_indicator {K : Type} {p q : Prop} {d : Decidable p} {e : Decidable q} {a b : K}
    (h : p ↔ q) : @ite K p d a b = @ite K q e a b := by
  have he := propext h
  subst q
  rw [Subsingleton.elim d e]

theorem aggregate (A : Edge M→ℚ) (q : Tile M ⊕ Hole M) :
    bal (gridGraph M) A (some q) =
      ∑ t∈univ.filter (fun t => tileFace M t=q), delta M A t := by
  let S := univ.filter (fun t => tileFace M t=q)
  have f (z : Option (Tile M)) (y : ℚ)
      (dec : Decidable (z.map (tileFace M)=some q)) :
      (@ite ℚ (z.map (tileFace M)=some q) dec y 0)=∑ t∈S, (if z=some t then y else 0) := by
    have hdec : dec=Classical.propDecidable (z.map (tileFace M)=some q) := Subsingleton.elim _ _
    rw [hdec]
    cases z with
    | none => simp
    | some t =>
      rw [Option.map_some]
      simp only [Option.some.injEq, sum_ite_eq,S,mem_filter,mem_univ,true_and]
  have h (e : Edge M) (d : Decidable ((gridGraph M).head e=some q)) :
      (@ite ℚ ((gridGraph M).head e=some q) d (A e) 0)=
        ∑ t∈S, (if rawHead M e=some t then A e else 0) := f (rawHead M e) (A e) d
  have t (e : Edge M) (d : Decidable ((gridGraph M).tail e=some q)) :
      (@ite ℚ ((gridGraph M).tail e=some q) d (A e) 0)=
        ∑ t∈S, (if rawTail M e=some t then A e else 0) := f (rawTail M e) (A e) d
  calc
    _ = ∑ t∈S, bal ⟨rawTail M,rawHead M⟩ A (some t) := by
      unfold bal
      calc
        _ = ∑ e, ((∑ t∈S, (if rawHead M e=some t then A e else 0)) -
                   ∑ t∈S, (if rawTail M e=some t then A e else 0)) := by
          apply sum_congr rfl
          intro e _
          rw [h,t]
        _ = ∑ t∈S, ∑ e, ((if rawHead M e=some t then A e else 0) -
                   (if rawTail M e=some t then A e else 0)) := by
          simp_rw [←sum_sub_distrib]
          exact sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro e _
          congr 1
          · exact same_indicator Iff.rfl
          · exact same_indicator Iff.rfl
    _ = _ := sum_congr rfl (fun t _ => raw_eq M A t)

theorem tile_tag (t u : Tile M) :
    tileFace M t=Sum.inl u ↔ t=u ∧ alive M u := by
  unfold tileFace
  by_cases h : alive M t
  · rw [dif_pos h]
    exact ⟨fun he => ⟨Sum.inl.inj he,Sum.inl.inj he ▸ h⟩,fun he => congrArg Sum.inl he.1⟩
  · rw [dif_neg h]
    simp only [reduceCtorEq,false_iff]
    exact fun he => h (he.1.symm ▸ he.2)

theorem face_tile (A : Edge M→ℚ) (t : Tile M) :
    bal (gridGraph M) A (some (Sum.inl t))=if alive M t then delta M A t else 0 := by
  rw [aggregate]
  by_cases h : alive M t
  · have e : (univ.filter (fun u => tileFace M u=Sum.inl t))={t} := by
      ext x
      simp [tile_tag,h]
    rw [if_pos h,e,sum_singleton]
  · have e : (univ.filter (fun u => tileFace M u=Sum.inl t))=∅ := by
      ext x
      simp [tile_tag,h]
    rw [if_neg h,e,sum_empty]

def corner (q : Fin M.s) := q.val*M.period+M.b

theorem corner_bound (q : Fin M.s) : corner M q + M.l ≤ M.d := by
  have ht := Nat.mul_le_mul_right M.period (Nat.succ_le_of_lt q.isLt)
  rw [Nat.succ_mul] at ht
  unfold corner Mesh.d Mesh.period at *
  omega

def fillHole (h : Hole M) :
    Fin M.l × Fin M.l → Tile M := fun q =>
  (⟨corner M h.1+q.1.val,by have a := corner_bound M h.1; have b := q.1.isLt; omega⟩,
    ⟨corner M h.2+q.2.val,by have a := corner_bound M h.2; have b := q.2.isLt; omega⟩)

theorem fillHole_inj (h : Hole M) : Injective (fillHole M h) := by
  intro a b eq
  have h₁ := congrArg (fun x : Tile M => x.1.val) eq
  have h₂ := congrArg (fun x : Tile M => x.2.val) eq
  exact Prod.ext (Fin.ext (Nat.add_left_cancel h₁)) (Fin.ext (Nat.add_left_cancel h₂))

theorem hole_tag (h : Hole M) (t : Tile M) :
    tileFace M t=Sum.inr h ↔ ∃ q, fillHole M h q=t := by
  have exactQ (h : Fin M.s) (q : Fin M.l) :
      (corner M h+q.val)/M.period=h.val ∧ (corner M h+q.val) % M.period=M.b+q.val := by
    unfold corner
    rw [Nat.add_assoc]
    apply div_slot
    have := q.isLt
    unfold Mesh.period
    omega
  constructor
  · intro eq
    unfold tileFace at eq
    split at eq
    · contradiction
    · rename_i h'
      have h0 : M.b≤t.1.val % M.period := Nat.le_of_not_gt (fun e => h' ⟨t.1.isLt,t.2.isLt,Or.inl e⟩)
      have h1 : M.b≤t.2.val % M.period := Nat.le_of_not_gt (fun e => h' ⟨t.1.isLt,t.2.isLt,Or.inr e⟩)
      have a := congrArg (fun y : Hole M => y.1.val) (Sum.inr.inj eq)
      have b := congrArg (fun y : Hole M => y.2.val) (Sum.inr.inj eq)
      change t.1.val/M.period=h.1.val at a
      change t.2.val/M.period=h.2.val at b
      let k := t.1.val % M.period
      let j := t.2.val % M.period
      have kk := Nat.mod_lt t.1.val (period_pos M)
      have jj := Nat.mod_lt t.2.val (period_pos M)
      have lk : k-M.b<M.l := by change k<M.b+M.l at kk; omega
      have lj : j-M.b<M.l := by change j<M.b+M.l at jj; omega
      refine ⟨(⟨k-M.b,lk⟩,⟨j-M.b,lj⟩),Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · change h.1.val*M.period+M.b+(k-M.b)=t.1.val
        have h := Nat.mod_add_div t.1.val M.period
        rw [a,Nat.mul_comm M.period] at h
        change k+_=_ at h
        change M.b≤k at h0
        omega
      · change h.2.val*M.period+M.b+(j-M.b)=t.2.val
        have h := Nat.mod_add_div t.2.val M.period
        rw [b,Nat.mul_comm M.period] at h
        change j+_=_ at h
        change M.b≤j at h1
        omega
  · rintro ⟨q,rfl⟩
    have hx := exactQ h.1 q.1
    have hy := exactQ h.2 q.2
    have dead : ¬alive M (fillHole M h q) := by
      rintro ⟨_,_,k|k⟩
      · change (corner M h.1+q.1.val) % M.period<M.b at k
        rw [hx.2] at k
        omega
      · change (corner M h.2+q.2.val) % M.period<M.b at k
        rw [hy.2] at k
        omega
    rw [tileFace,dif_neg dead]
    exact congrArg Sum.inr (Prod.ext (Fin.ext hx.1) (Fin.ext hy.1))

theorem face_hole (A : Edge M→ℚ) (h : Hole M) :
    bal (gridGraph M) A (some (Sum.inr h)) =
      ∑ q : Fin M.l × Fin M.l, delta M A (fillHole M h q) := by
  rw [aggregate]
  have e : univ.filter (fun t => tileFace M t=Sum.inr h)=univ.image (fillHole M h) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_image,hole_tag]
  rw [e,sum_image (fillHole_inj M h).injOn]

def elsewhere : Finset (Face M) :=
  {none} ∪ (univ : Finset (Tile M)).image (fun t => some (Sum.inl t))

def freeFaces (h : Hole M) : Finset (Face M) :=
  ((univ : Finset (Hole M)).erase h).image (fun t => some (Sum.inr t))

theorem free_count (h : Hole M) : (freeFaces M h).card=M.s*M.s-1 := by
  have inj : Injective (fun t : Hole M => (some (.inr t) : Face M)) := fun _ _ he =>
    Sum.inr.inj (Option.some.inj he)
  rw [freeFaces,card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_prod]
  simp only [Fintype.card_fin]

theorem faces_cover (h : Hole M) (v : Face M) (hv : v≠some (.inr h)) :
    v∈elsewhere M ∨ v∈freeFaces M h := by
  cases v with
  | none => exact Or.inl (mem_union_left _ (mem_singleton_self _))
  | some t =>
    rcases t with t|t
    · exact Or.inl (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    · have he : t≠h := fun he => hv (congrArg (fun z : Hole M => (some (.inr z) : Face M)) he)
      exact Or.inr (mem_image_of_mem _ (mem_erase.mpr ⟨he,mem_univ _⟩))

end Grid

section Coarse

variable (M : Mesh)

def fx {A : Type} [Zero A] (f : Edge M→A) (i j : Nat) : A :=
  if h : i<M.d ∧ j≤M.d then f (.inl (⟨i,h.1⟩,⟨j,Nat.lt_succ_of_le h.2⟩)) else 0

def fy {A : Type} [Zero A] (f : Edge M→A) (i j : Nat) : A :=
  if h : j<M.d ∧ i≤M.d then f (.inr (⟨j,h.1⟩,⟨i,Nat.lt_succ_of_le h.2⟩)) else 0

theorem fx_at {A : Type} [Zero A] (f : Edge M→A) (i : Fin M.d) (j : Fin (M.d+1)) :
    fx M f i.val j.val=f (.inl (i,j)) := dif_pos ⟨i.isLt,Nat.le_of_lt_succ j.isLt⟩

theorem fy_at {A : Type} [Zero A] (f : Edge M→A) (j : Fin M.d) (i : Fin (M.d+1)) :
    fy M f i.val j.val=f (.inr (j,i)) := dif_pos ⟨j.isLt,Nat.le_of_lt_succ i.isLt⟩

def circ {K : Type} [AddCommGroup K] (f : Edge M→K) (x y : Nat) :=
  fx M f x y+fy M f (x+1) y-fx M f x (y+1)-fy M f x y

theorem circ_eq {K : Type} [AddCommGroup K] (f : Edge M→K) (t : Tile M) :
    circ M f t.1.val t.2.val=delta M f t := by
  unfold circ delta lowerEdge upperEdge leftEdge rightEdge
  have a (i j : Fin M.d) := fx_at M f i j.castSucc
  have b (i j : Fin M.d) := fx_at M f i j.succ
  have c (i j : Fin M.d) := fy_at M f i j.castSucc
  have d (i j : Fin M.d) := fy_at M f i j.succ
  simp only [Fin.val_castSucc,Fin.val_succ] at a b c d
  rw [a,b,c,d]

def strip (x : Nat) := x % M.period≤M.b

theorem strip_zero : strip M 0 := by simp [strip]
theorem strip_end : strip M M.d := by
  unfold strip
  have h := (div_slot M.period M.s M.b (b_lt M)).2
  exact h.trans_le le_rfl

theorem band_bottom (q : Fin M.s) : strip M (corner M q) :=
  ((div_slot M.period q.val M.b (b_lt M)).2).trans_le le_rfl

theorem band_top (q : Fin M.s) : strip M (corner M q+M.l) := by
  have h : corner M q+M.l=(q.val+1)*M.period := by unfold corner; rw [Nat.succ_mul]; unfold Mesh.period; omega
  simp [strip,h,Nat.mul_mod]

theorem band_tile (x : Nat) (hx : x<M.d) (h : x % M.period<M.b) :
    strip M x ∧ strip M (x+1) := by
  have g := Nat.mod_add_div x M.period
  have eq : x+1=(x/M.period)*M.period+(x % M.period+1) := by rw [Nat.mul_comm]; omega
  refine ⟨h.le,?_⟩
  change (x+1) % M.period≤M.b
  rw [eq,(div_slot _ _ _ (lt_of_le_of_lt (by omega) (b_lt M))).2]
  omega

theorem same_band_step (x : Nat) (h : strip M x) (hn : strip M (x+1)) :
    x % M.period<M.b := by
  by_contra! hp
  have e : x % M.period=M.b := le_antisymm h hp
  have d := Nat.mod_add_div x M.period
  have eq : x+1=(x/M.period)*M.period+(M.b+1) := by rw [Nat.mul_comm,e] at d; omega
  have lt : M.b+1<M.period := by unfold Mesh.period; have := M.l0; omega
  simp only [strip,eq,(div_slot _ _ _ lt).2] at hn
  omega

def HSeg {K : Type} [AddCommMonoid K] [Zero K] (f : Edge M→K) (x y n : Nat) :=
  ∑ i∈range n, fx M f (x+i) y
def VSeg {K : Type} [AddCommMonoid K] [Zero K] (f : Edge M→K) (x y n : Nat) :=
  ∑ i∈range n, fy M f x (y+i)

theorem rectangle {K : Type} [AddCommGroup K] (f : Edge M→K) (x y n m : Nat) :
    (∑ i∈range n, ∑ j∈range m, circ M f (x+i) (y+j)) =
    HSeg M f x y n+VSeg M f (x+n) y m-HSeg M f x (y+m) n-VSeg M f x y m := by
  have dist (i j : Nat) : circ M f (x+i) (y+j) =
      (fx M f (x+i) (y+j)-fx M f (x+i) (y+(j+1)))+
        (fy M f (x+(i+1)) (y+j)-fy M f (x+i) (y+j)) := by
    simp only [circ,Nat.add_assoc]
    abel
  simp_rw [dist,sum_add_distrib]
  have h (i : Nat) : (∑ j∈range m, (fx M f (x+i) (y+j)-fx M f (x+i) (y+(j+1)))) =
      fx M f (x+i) y-fx M f (x+i) (y+m) := by
    calc
      _ = -(∑ j∈range m, (fx M f (x+i) (y+(j+1))-fx M f (x+i) (y+j))) := by
        rw [←sum_neg_distrib]
        exact sum_congr rfl (fun j _ => (neg_sub _ _).symm)
      _ = _ := by
        rw [Finset.sum_range_sub (fun j => fx M f (x+i) (y+j)),neg_sub,Nat.add_zero]
  simp_rw [h]
  rw [sum_comm (s := range n) (t := range m) (f := fun i j => fy M f (x+(i+1)) (y+j)-fy M f (x+i) (y+j))]
  have v (j : Nat) : (∑ i∈range n, (fy M f (x+(i+1)) (y+j)-fy M f (x+i) (y+j))) =
      fy M f (x+n) (y+j)-fy M f x (y+j) := by
    simpa only [Nat.add_zero] using Finset.sum_range_sub (fun i => fy M f (x+i) (y+j)) n
  simp_rw [v,sum_sub_distrib]
  unfold HSeg VSeg
  abel

def wind0 {K : Type} [AddCommGroup K] (f : Edge M→K) (h : Hole M) :=
  let x := corner M h.1
  let y := corner M h.2
  HSeg M f x y M.l+VSeg M f (x+M.l) y M.l-HSeg M f x (y+M.l) M.l-VSeg M f x y M.l

theorem sum_fin_range {K : Type} [AddCommMonoid K] (n : Nat) (f : Nat→K) :
    (∑ i : Fin n, f i.val)=∑ i∈range n,f i := by
  have h : Finset.univ.map (Fin.valEmbedding (n := n))=range n := by
    ext r
    simp only [mem_map,mem_univ,true_and,mem_range]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ i.isLt,fun h => ⟨⟨r,h⟩,rfl⟩⟩
  rw [←h,Finset.sum_map]
  rfl

theorem hole_circ {K : Type} [AddCommGroup K] (f : Edge M→K) (h : Hole M) :
    (∑ q : Fin M.l × Fin M.l, delta M f (fillHole M h q))=wind0 M f h := by
  rw [Fintype.sum_prod_type]
  simp_rw [←circ_eq]
  have e (q : Fin M.l) : (∑ r : Fin M.l, circ M f (corner M h.1+q.val) (corner M h.2+r.val)) =
      ∑ r∈range M.l,circ M f (corner M h.1+q.val) (corner M h.2+r) :=
    sum_fin_range M.l (fun r => circ M f (corner M h.1+q.val) (corner M h.2+r))
  change (∑ q : Fin M.l, ∑ r : Fin M.l,
    circ M f (corner M h.1+q.val) (corner M h.2+r.val))=_
  simp_rw [e]
  exact (sum_fin_range M.l (fun q => ∑ r∈range M.l,circ M f (corner M h.1+q) (corner M h.2+r))).trans
    (rectangle M f _ _ _ _)

theorem hole_net (f : Edge M→ℚ) (h : Hole M) :
    bal (gridGraph M) f (some (.inr h))=wind0 M f h :=
  (face_hole M f h).trans (hole_circ M f h)

def onRim (word : Nat→Bool) (e : Edge M) : Option Bool :=
  match e with
  | .inl (i,j) =>
    if j.val=0 then some (!(word i.val))
    else if j.val=M.d then some (word (2*M.d+(M.d-1-i.val))) else none
  | .inr (i,j) =>
    if j.val=0 then some (word (3*M.d+(M.d-1-i.val)))
    else if j.val=M.d then some (!(word (M.d+i.val))) else none

def Pins (word : Nat→Bool) (k : Nat) (f : Edge M→Nat) :=
  ∀ e c, onRim M word e=some c → f e=k*c.toNat

theorem raw_rim {u : Option (Tile M)}
    (h : u.map (tileFace M)=none) : u=none := by
  cases u <;> simp_all

theorem ext_raw (e : Edge M) (h : (gridGraph M).tail e=none ∨ (gridGraph M).head e=none) :
    ∃ c, onRim M (fun _ => false) e=some c := by
  have eh : rawTail M e=none ∨ rawHead M e=none := h.imp (raw_rim M) (raw_rim M)
  have b (e : Axis M) : below M e=none ↔ e.2.val=0 := by
    unfold below
    by_cases hp : 0 < e.2.val
    · simp only [dif_pos hp,reduceCtorEq,iff_false]
      exact ⟨False.elim,fun h => hp.ne.symm h⟩
    · rw [dif_neg hp]
      exact ⟨fun _ => by omega,fun _ => rfl⟩
  have a (e : Axis M) : above M e=none ↔ e.2.val=M.d := by
    have hb := e.2.isLt
    unfold above
    split <;> simp_all <;> omega
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · simp only [rawTail,rawHead,b,a] at eh
    rcases eh with h|h
    · simp [onRim,h]
    · simp [onRim,h,(d_pos M).ne.symm]
  · have helper (a : Option (Tile M)) : a.map Prod.swap=none ↔ a=none := by cases a <;> simp
    simp only [rawTail,rawHead,helper,b,a] at eh
    rcases eh with h|h
    · simp [onRim,h,(d_pos M).ne.symm]
    · simp [onRim,h]

def rimBase (word : Nat→Bool) (e : Edge M) : Nat := ((onRim M word e).getD false).toNat

theorem rim_on (word : Nat→Bool) (e : Edge M)
    (h : (gridGraph M).head e=none ∨ (gridGraph M).tail e=none) :
    onRim M word e=some ((onRim M word e).getD false) := by
  obtain ⟨c,he⟩ := ext_raw M e h.symm
  rcases e with ⟨i,j⟩|⟨i,j⟩
  all_goals
    by_cases a : j.val=0
    · simp [onRim,a]
    · by_cases b : j.val=M.d
      · simp [onRim,a,b,(d_pos M).ne.symm]
      · simp [onRim,a,b] at he

def baseDemands (word : Nat→Bool) : Face M→Int
  | none => ∑ e, ((if (gridGraph M).head e=none then rimBase M word e else 0) -
                 (if (gridGraph M).tail e=none then rimBase M word e else 0) : Int)
  | some _ => 0

theorem rim_bal (word : Nat→Bool) (k : Nat) (f : Edge M→Nat) (h : Pins M word k f) :
    bal (gridGraph M) (fun e => (f e:ℚ)) none=(k:ℚ)*(baseDemands M word none:ℚ) := by
  unfold bal baseDemands
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases p : (gridGraph M).head e=none <;> by_cases hn : (gridGraph M).tail e=none
  · simp [p,hn]
  · have a := h e _ (rim_on M word e (Or.inl p))
    simp [p,hn,a,rimBase]
  · have a := h e _ (rim_on M word e (Or.inr hn))
    simp [p,hn,a,rimBase]
  · simp [p,hn]

end Coarse

section Phase

variable (M : Mesh)

def Coil (z : Hole M→Int) (f : Edge M→Nat) :=
  ∀ h, wind0 M (fun e => (f e:Int)) h= -3*z h

def Closed (f : Edge M→Nat) :=
  ∀ t : Tile M, alive M t → delta M (fun e => (f e:Int)) t=0

def Rec (word : Nat→Bool) (k : Nat) (z : Hole M→Int) :=
  ∃ f : Edge M→Nat, (∀ e, f e≤k) ∧ Pins M word k f ∧ Closed M f ∧ Coil M z f

theorem mod3_sum {ι : Type} (s : Finset ι) (f : ι→Int) :
    mod3 (∑ i∈s, f i)=∑ i∈s,mod3 (f i) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hm ih =>
    rw [sum_insert hm,sum_insert hm,mod3_add,ih]

theorem mod3_arc (f : Edge M→Int) (x y : Nat) :
    mod3 (fx M f x y)=fx M (fun e => mod3 (f e)) x y ∧
      mod3 (fy M f x y)=fy M (fun e => mod3 (f e)) x y := by
  unfold fx fy
  constructor <;> split <;> rfl

theorem phase_circ (f : Edge M→Int) (x y : Nat) :
    mod3 (circ M f x y)=circ M (fun e => mod3 (f e)) x y := by
  unfold circ
  rw [mod3_sub,mod3_sub,mod3_add,(mod3_arc M f x y).1,(mod3_arc M f (x+1) y).2,
    (mod3_arc M f x (y+1)).1,(mod3_arc M f x y).2]

theorem phase_tile_zero {f : Edge M→Nat} (h : Closed M f) {x y : Nat} (a : live M x y) :
    circ M (fun e => mod3 (f e)) x y=0 := by
  let t : Tile M := (⟨x,a.1⟩,⟨y,a.2.1⟩)
  have e := h t a
  rw [←circ_eq] at e
  change circ M (fun i => (f i:Int)) x y=0 at e
  rw [←phase_circ M (fun i => (f i:Int)),e]
  rfl

theorem phase_hole_zero {f : Edge M→Nat} {z : Hole M→Int} (h : Coil M z f) (c : Hole M) :
    (∑ t : Fin M.l × Fin M.l, delta M (fun e => mod3 (f e)) (fillHole M c t))=0 := by
  have z' := h c
  rw [←hole_circ] at z'
  have e := congrArg mod3 z'
  rw [mod3_sum] at e
  simp_rw [←circ_eq,phase_circ] at e
  rw [show (-3:Int)*z c=3*(-z c) by ring,mod3_mul3] at e
  simpa only [circ_eq] using e

def Rect (x y n m : Nat) : Finset (Tile M) :=
  univ.filter (fun t => x≤t.1.val ∧ t.1.val<x+n ∧ y≤t.2.val ∧ t.2.val<y+m)

theorem rect_sum {K : Type} [AddCommGroup K] (f : Edge M→K) {x y n m : Nat}
    (hx : x+n≤M.d) (hy : y+m≤M.d) :
    (∑ t∈Rect M x y n m, delta M f t)=∑ i∈range n,∑ j∈range m, circ M f (x+i) (y+j) := by
  let fn (q : Fin n × Fin m) : Tile M := (⟨x+q.1.val,by have h := q.1.isLt; omega⟩,
    ⟨y+q.2.val,by have h := q.2.isLt; omega⟩)
  have inj : Injective fn := by
    intro a b eq
    have x := congrArg (fun t : Tile M => t.1.val) eq
    have y := congrArg (fun t : Tile M => t.2.val) eq
    exact Prod.ext (Fin.ext (Nat.add_left_cancel x)) (Fin.ext (Nat.add_left_cancel y))
  have ff : Rect M x y n m=univ.image fn := by
    ext t
    simp only [Rect,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨p₁,p₂,p₃,p₄⟩
      let a : Fin n := ⟨t.1.val-x,by omega⟩
      let b : Fin m := ⟨t.2.val-y,by omega⟩
      exact ⟨(a,b),Prod.ext (Fin.ext (Nat.add_sub_of_le p₁)) (Fin.ext (Nat.add_sub_of_le p₃))⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left a.isLt _,Nat.le_add_right _ _,Nat.add_lt_add_left b.isLt _⟩
  rw [ff,sum_image inj.injOn,Fintype.sum_prod_type]
  simp_rw [←circ_eq]
  change (∑ x' : Fin n, ∑ y' : Fin m, circ M f (x+x'.val) (y+y'.val))=_
  have eq (u : Fin n) : (∑ v : Fin m,circ M f (x+u.val) (y+v.val))=
      ∑ v∈range m, circ M f (x+u.val) (y+v) :=
    sum_fin_range m (fun v => circ M f (x+u.val) (y+v))
  simp_rw [eq]
  exact sum_fin_range n (fun u => ∑ v∈range m,circ M f (x+u) (y+v))

theorem rect_whole {f : Edge M→Nat} {z : Hole M→Int} (hc : Closed M f) (hz : Coil M z f)
    {x y n m : Nat} (hx : x+n≤M.d) (hy : y+m≤M.d)
    (whole : ∀ h : Hole M, (∀ q, fillHole M h q∈Rect M x y n m) ∨
      ∀ q, fillHole M h q∉Rect M x y n m) :
    (∑ i∈range n, ∑ j∈range m, circ M (fun e => mod3 (f e)) (x+i) (y+j))=0 := by
  -- A rectangle made of intact tiles and whole holes has zero phase sum modulo three.
  let C := Rect M x y n m
  let p (t : Tile M) := delta M (fun e => mod3 (f e)) t
  rw [←rect_sum M _ hx hy]
  rw [←Finset.sum_fiberwise C (tileFace M) p,Fintype.sum_sum_type]
  have alive_zero (t : Tile M) : (∑ u∈C.filter (fun u => tileFace M u=Sum.inl t),p u)=0 := by
    apply sum_eq_zero
    intro u hu
    obtain ⟨he,hc'⟩ := (tile_tag M u t).mp (mem_filter.mp hu).2
    rw [he]
    have hh := phase_tile_zero M hc hc'
    rwa [circ_eq] at hh
  have hole_zero (h : Hole M) : (∑ u∈C.filter (fun u => tileFace M u=Sum.inr h),p u)=0 := by
    rcases whole h with hh|hn
    · have e : C.filter (fun u => tileFace M u=Sum.inr h)=univ.image (fillHole M h) := by
        ext t
        simp only [mem_filter,mem_image,mem_univ,true_and,hole_tag]
        exact ⟨And.right,fun ⟨q,he⟩ => ⟨he ▸ hh q,⟨q,he⟩⟩⟩
      rw [e,sum_image (fillHole_inj M h).injOn]
      exact phase_hole_zero M hz h
    · apply sum_eq_zero
      intro t ht
      obtain ⟨q,eq⟩ := (hole_tag M h t).mp (mem_filter.mp ht).2
      exact (hn q (eq.symm ▸ (mem_filter.mp ht).1)).elim
  change (∑ t : Tile M, ∑ u∈C.filter (fun u => tileFace M u=Sum.inl t),p u)+
    (∑ h : Hole M, ∑ u∈C.filter (fun u => tileFace M u=Sum.inr h),p u)=0
  simp only [alive_zero,hole_zero,sum_const_zero,add_zero]

theorem disjoint_x {x : Nat} (h : strip M x) (q : Fin M.s) :
    x≤corner M q ∨ corner M q+M.l≤x := by
  by_contra! hn
  obtain ⟨a,b⟩ := hn
  have hp : M.b+(x-corner M q)<M.period := by unfold Mesh.period; omega
  have eq : x=q.val*M.period+(M.b+(x-corner M q)) := by unfold corner at *; omega
  have he := (div_slot M.period q.val (M.b+(x-corner M q)) hp).2
  rw [←eq] at he
  unfold strip at h
  omega

theorem disjoint_holes (q r : Fin M.s) (ne : q≠r) :
    corner M q+M.l≤corner M r ∨ corner M r+M.l≤corner M q := by
  have e : ∀ q r : Fin M.s, q<r → corner M q+M.l≤corner M r := by
    intro q r h
    have hh := Nat.mul_le_mul_right M.period (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    unfold corner Mesh.period at *
    omega
  rcases lt_or_gt_of_ne ne with a|a
  · exact Or.inl (e q r a)
  · exact Or.inr (e r q a)

theorem across_gap {f : Edge M→Nat} {z : Hole M→Int} (hc : Closed M f) (hz : Coil M z f)
    (x : Nat) (hx : x≤M.d) (hs : strip M x) (q : Fin M.s) :
    (∑ i∈range x, ∑ j∈range M.l, circ M (fun e => mod3 (f e)) i (corner M q+j))=0 := by
  have b := rect_whole M hc hz (x := 0) (n := x) (y := corner M q) (m := M.l)
    (by simpa using hx) (corner_bound M q) (fun h => ?_)
  · simpa only [Nat.zero_add] using b
  by_cases eq : h.2=q
  · rcases disjoint_x M hs h.1 with hx0|hx1
    · right
      intro a ha
      have hc := (mem_filter.mp ha).2.2.1
      change corner M h.1+a.1.val<0+x at hc
      omega
    · left
      intro a
      simp only [Rect,mem_filter,mem_univ,true_and,fillHole,Fin.val_mk,Nat.zero_add]
      have hu := a.1.isLt
      have hv := a.2.isLt
      rw [eq]
      omega
  · right
    intro a ha
    have e := (mem_filter.mp ha).2.2.2
    change corner M q≤corner M h.2+a.2.val ∧ corner M h.2+a.2.val<corner M q+M.l at e
    have hv := a.2.isLt
    rcases disjoint_holes M h.2 q eq with he|he <;> omega

def liftBase (f : Edge M→Fin 3) (x y : Nat) :=
  VSeg M f 0 0 y+HSeg M f 0 y x

theorem HSeg_succ {K : Type} [AddCommMonoid K] (f : Edge M→K) (x y n : Nat) :
    HSeg M f x y (n+1)=HSeg M f x y n+fx M f (x+n) y := by
  unfold HSeg
  rw [sum_range_succ]
theorem VSeg_succ {K : Type} [AddCommMonoid K] (f : Edge M→K) (x y n : Nat) :
    VSeg M f x y (n+1)=VSeg M f x y n+fy M f x (y+n) := by
  unfold VSeg
  rw [sum_range_succ]

theorem VSeg_chain {K : Type} [AddCommMonoid K] (f : Edge M→K) (x y a b : Nat) :
    VSeg M f x y (a+b)=VSeg M f x y a+VSeg M f x (y+a) b := by
  unfold VSeg
  rw [sum_range_add]
  simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem stepBase (f : Edge M→Fin 3) (x y : Nat) :
    liftBase M f (x+1) y=liftBase M f x y+fx M f x y := by simp only [liftBase,HSeg_succ,Nat.zero_add,add_assoc]

theorem travelBase (f : Edge M→Fin 3) (x y a : Nat)
    (h : (∑ i∈range x, ∑ j∈range a, circ M f i (y+j))=0) :
    liftBase M f x (y+a)=liftBase M f x y+VSeg M f x y a := by
  have eq := rectangle M f 0 y x a
  simp only [Nat.zero_add] at eq
  rw [h] at eq
  have e : HSeg M f 0 y x+VSeg M f x y a=HSeg M f 0 (y+a) x+VSeg M f 0 y a := by
    apply sub_eq_zero.mp
    rw [sub_add_eq_sub_sub,←eq]
  unfold liftBase
  rw [VSeg_chain]
  simp only [Nat.zero_add]
  rw [add_assoc,add_comm (VSeg M f 0 y a),←e,←add_assoc]

def foot (y : Nat) := (y/M.period)*M.period+M.b

theorem foot_at (y : Nat) :
    foot M y + (y % M.period-M.b)=y ↔ M.b ≤ y % M.period := by
  have h := Nat.mod_add_div y M.period
  rw [Nat.mul_comm M.period] at h
  unfold foot
  omega

def liftGrid (f : Edge M→Fin 3) (x y : Nat) :=
  if strip M y then liftBase M f x y else
    liftBase M f x (foot M y)+VSeg M f x (foot M y) (y % M.period-M.b)

theorem lift_zero (f : Edge M→Fin 3) : liftGrid M f 0 0=0 := by
  rw [liftGrid,if_pos (strip_zero M)]
  simp [liftBase,VSeg,HSeg]

theorem lift_horizontal {f : Edge M→Nat} (h : Closed M f)
    {x y : Nat} (hx : x<M.d) (hy : y≤M.d) (hxy : strip M y ∨ x % M.period<M.b) :
    liftGrid M (fun e => mod3 (f e)) (x+1) y =
      liftGrid M (fun e => mod3 (f e)) x y+fx M (fun e => mod3 (f e)) x y := by
  let F (e : Edge M) := mod3 (f e)
  by_cases hY : strip M y
  · simp only [liftGrid,if_pos hY,stepBase]
  let K := foot M y
  let W := y % M.period-M.b
  have eq : K+W=y := (foot_at M y).mpr (Nat.le_of_lt (Nat.lt_of_not_ge hY))
  have hc (i : Nat) (hi : i<W) : circ M F x (K+i)=0 := by
    have a : K+i<M.d := by omega
    exact phase_tile_zero M h ⟨hx,a,Or.inl (hxy.resolve_left hY)⟩
  have he := rectangle M F x K 1 W
  simp only [sum_range_one,Nat.add_zero,eq] at he
  have he0 : (∑ j∈range W,circ M F x (K+j))=0 :=
    sum_eq_zero (fun i hi => hc i (mem_range.mp hi))
  rw [he0] at he
  have mix : fx M F x K+VSeg M F (x+1) K W=fx M F x y+VSeg M F x K W := by
    have ev : HSeg M F x K 1=fx M F x K := by simp [HSeg]
    have ew : HSeg M F x y 1=fx M F x y := by simp [HSeg]
    rw [ev,ew] at he
    apply sub_eq_zero.mp
    rw [sub_add_eq_sub_sub,←he]
  unfold liftGrid
  simp only [if_neg hY,stepBase]
  change liftBase M F x K+fx M F x K+VSeg M F (x+1) K W =
    liftBase M F x K+VSeg M F x K W+fx M F x y
  rw [add_assoc,mix]
  ac_rfl

theorem foot_witness {y : Nat} (hy : y<M.d) (hn : ¬ strip M y) :
    ∃ q : Fin M.s, foot M y=corner M q ∧ y=corner M q+(y % M.period-M.b) ∧
      y % M.period-M.b<M.l := by
  have lower : M.b ≤ y % M.period := le_of_lt (lt_of_not_ge hn)
  let q : Fin M.s := ⟨y/M.period,strict_index M hy lower⟩
  have rem := Nat.mod_lt y (period_pos M)
  change y % M.period<M.b+M.l at rem
  refine ⟨q,rfl,?_ ,by omega⟩
  exact ((foot_at M y).mpr lower).symm

theorem lift_vertical {z : Hole M→Int} {f : Edge M→Nat} (hc : Closed M f) (hz : Coil M z f)
    {x y : Nat} (hx : x≤M.d) (hy : y<M.d)
    (hxy : strip M x ∨ y % M.period<M.b) :
    liftGrid M (fun e => mod3 (f e)) x (y+1) =
      liftGrid M (fun e => mod3 (f e)) x y+fy M (fun e => mod3 (f e)) x y := by
  let F (e : Edge M) := mod3 (f e)
  by_cases hY : strip M y <;> by_cases hN : strip M (y+1)
  · simp only [liftGrid,if_pos hY,if_pos hN]
    have H := same_band_step M y hY hN
    have eq : (∑ i∈range x, ∑ j∈range 1, circ M F i (y+j))=0 := by
      apply sum_eq_zero
      intro i hi
      simp only [sum_range_one,Nat.add_zero]
      exact phase_tile_zero M hc ⟨(mem_range.mp hi).trans_le hx,hy,Or.inr H⟩
    have e := travelBase M F x y 1 eq
    simpa [VSeg] using e
  · simp only [liftGrid,if_pos hY,if_neg hN]
    have he : y % M.period=M.b := by
      by_contra! hh
      exact hN (band_tile M y hy (lt_of_le_of_ne hY hh)).2
    have ho : y=(y/M.period)*M.period+M.b := by
      have h := Nat.mod_add_div y M.period
      rw [he,Nat.mul_comm M.period] at h
      omega
    have ho' : y+1=(y/M.period)*M.period+(M.b+1) := by omega
    have ha : M.b+1<M.period := by unfold Mesh.period; have := M.l0; omega
    obtain ⟨q,r⟩ := div_slot M.period (y/M.period) (M.b+1) ha
    rw [←ho'] at q r
    simp only [foot,q,←ho,r,show M.b+1-M.b=1 by omega,VSeg,sum_range_one,Nat.add_zero]
  · obtain ⟨q,pr,eq,O⟩ := foot_witness M hy hY
    let u := y % M.period-M.b
    change y=corner M q+u at eq
    have up : u+1=M.l := by
      by_contra! hn
      have t : M.b+(u+1)<M.period := by unfold Mesh.period; omega
      have E : y+1=q.val*M.period+(M.b+(u+1)) := by unfold corner at eq; omega
      have nmod := (div_slot M.period q.val _ t).2
      rw [←E] at nmod
      unfold strip at hN
      omega
    have bx : strip M x := hxy.resolve_right (fun yy => hY yy.le)
    have ev := travelBase M F x (corner M q) M.l (across_gap M hc hz x hx bx q)
    simp only [liftGrid,if_neg hY,if_pos hN,pr]
    have next : y+1=corner M q+M.l := by omega
    rw [next,ev,←up,VSeg_succ]
    change _ = liftBase M F x (corner M q)+VSeg M F x (corner M q) u+fy M F x y
    rw [←eq,←add_assoc]
  · obtain ⟨q,pr,eq,O⟩ := foot_witness M hy hY
    let u := y % M.period-M.b
    change y=corner M q+u at eq
    have up : u+1<M.l := by
      by_contra! hn
      have h : u+1=M.l := by omega
      have e : y+1=corner M q+M.l := by omega
      exact hN (e.symm ▸ band_top M q)
    have hp : M.b+(u+1)<M.period := by unfold Mesh.period; omega
    have E : y+1=q.val*M.period+(M.b+(u+1)) := by unfold corner at eq; omega
    obtain ⟨q',m'⟩ := div_slot M.period q.val _ hp
    rw [←E] at q' m'
    have ff : foot M (y+1)=corner M q := by rw [foot,q']; rfl
    have mr : (y+1) % M.period-M.b=u+1 := by rw [m']; omega
    simp only [liftGrid,if_neg hY,if_neg hN,pr,ff,mr,VSeg_succ,←add_assoc]
    rw [←eq]

end Phase

section Scale

variable (M : Mesh) (k : Nat)

def fineBand (x : Nat) := x % (k*M.period)≤k*M.b
def onMesh (x y : Nat) :=
  x≤k*M.d ∧ y≤k*M.d ∧ (fineBand M k x ∨ fineBand M k y)
def Proper (f : Color) :=
  ∀ x y, onMesh M k x y →
    (onMesh M k (x+1) y → f x y≠f (x+1) y) ∧
    (onMesh M k x (y+1) → f x y≠f x (y+1))

theorem fine_mod (hk : 0<k) (x : Nat) :
    x % (k*M.period)=k*((x/k) % M.period)+(x % k) := by
  let t := x/k
  let r := x % k
  let p := M.period
  have hr : r<k := Nat.mod_lt _ hk
  have hq : t % p<p := Nat.mod_lt _ (period_pos M)
  have e₀ : x=k*t+r := by simpa only [Nat.add_comm] using (Nat.mod_add_div x k).symm
  have e₁ : t=(t/p)*p+t % p := by
    simpa only [Nat.add_comm,Nat.mul_comm] using (Nat.mod_add_div t p).symm
  have bound : k*(t % p)+r<k*p := by
    have ht := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hq)
    rw [Nat.mul_succ] at ht
    omega
  have eq : x=(t/p)*(k*p)+(k*(t % p)+r) := by
    calc
      _ = k*t+r := e₀
      _ = k*((t/p)*p+t % p)+r := congrArg (fun t => k*t+r) e₁
      _ = _ := by ring
  calc
    x % (k*M.period) = ((t/p)*(k*p)+(k*(t % p)+r)) % (k*p) :=
      congrArg (fun d => d % (k*p)) eq
    _ = _ := (div_slot (k*p) (t/p) (k*(t % p)+r) bound).2

theorem fine_band_iff (hk : 0<k) (x : Nat) :
    fineBand M k x ↔ ((x/k) % M.period<M.b) ∨ ((x/k) % M.period=M.b ∧ x % k=0) := by
  unfold fineBand
  rw [fine_mod M k hk]
  let a := (x/k) % M.period
  let r := x % k
  have hr : r<k := Nat.mod_lt _ hk
  change k*a+r≤k*M.b ↔ a<M.b ∨ a=M.b ∧ r=0
  constructor
  · intro h
    have ha : a≤M.b := (Nat.le_of_mul_le_mul_left (by omega : k*a≤k*M.b) hk)
    rcases lt_or_eq_of_le ha with hlt|he
    · exact Or.inl hlt
    · right
      refine ⟨he,?_⟩
      rw [he] at h
      omega
  · rintro (h|⟨h₁,h₂⟩)
    · have c := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at c
      omega
    · simpa only [h₁,h₂,Nat.add_zero] using (le_refl (k*M.b))

theorem scaled_strip (hk : 0<k) (x : Nat) : fineBand M k (k*x) ↔ strip M x := by
  rw [fine_band_iff M k hk,Nat.mul_div_cancel_left _ hk]
  change _ ↔ x % M.period ≤ M.b
  simp only [Nat.mul_mod_right,true_and,and_true]
  exact ⟨fun h => h.elim le_of_lt le_of_eq,lt_or_eq_of_le⟩

theorem scaled_axis (hk : 0<k) {i a : Nat} (hi : i<M.d) (hb : i % M.period<M.b) (ha : a≤k) :
    fineBand M k (k*i+a) := by
  by_cases h : a=k
  · rw [h,←Nat.mul_succ,scaled_strip M k hk]
    exact (band_tile M i hi hb).2
  · have h' : a<k := lt_of_le_of_ne ha h
    rw [fine_band_iff M k hk,Nat.mul_comm k i,(div_slot k i a h').1]
    exact Or.inl hb

theorem tile_point (hk : 0<k) {i j a b : Nat} (h : live M i j) (ha : a≤k) (hb : b≤k) :
    onMesh M k (k*i+a) (k*j+b) := by
  have x := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h.1)
  have y := Nat.mul_le_mul_left k (Nat.succ_le_of_lt h.2.1)
  rw [Nat.mul_succ] at x y
  refine ⟨by omega,by omega,?_⟩
  exact h.2.2.imp (fun h' => scaled_axis M k hk h.1 h' ha) (fun h' => scaled_axis M k hk h.2.1 h' hb)

theorem band_left {q : Nat} (h : q % M.period=M.b) :
    0<q ∧ (q-1) % M.period<M.b := by
  have hb := M.b0
  have hp := b_lt M
  have hQ := Nat.mod_add_div q M.period
  rw [h,Nat.mul_comm M.period] at hQ
  refine ⟨by omega,?_⟩
  have e : q-1=(q/M.period)*M.period+(M.b-1) := by omega
  rw [e,(div_slot M.period _ _ (by omega)).2]
  omega

theorem band_cover (hk : 0<k) {x : Nat} (hx : x≤k*M.d) (hb : fineBand M k x) :
    ∃ i<M.d, i % M.period<M.b ∧ k*i≤x ∧ x≤k*i+k := by
  let q := x/k
  let r := x % k
  have qr : k*q+r=x := by simpa only [Nat.add_comm] using Nat.mod_add_div x k
  have hr : r<k := Nat.mod_lt _ hk
  have hq : q≤M.d := by
    have h : x/k≤(k*M.d)/k := Nat.div_le_div_right hx
    rw [Nat.mul_div_cancel_left _ hk] at h
    exact h
  rcases (fine_band_iff M k hk x).mp hb with a|⟨a,c⟩
  · change q % M.period<M.b at a
    have ha : q<M.d := lt_of_le_of_ne hq (fun eq => by
      have f : q % M.period=M.b := by
        rw [eq]
        exact (div_slot M.period M.s M.b (b_lt M)).2
      omega)
    exact ⟨q,ha,a,by omega,by omega⟩
  · obtain ⟨hp,h⟩ := band_left M a
    change 0 < q at hp
    have hn : q-1<M.d := (Nat.sub_lt hp (by decide)).trans_le hq
    have kt : k*(q-1)+k=k*q := by
      calc
        _ = k*(q-1+1) := (Nat.mul_succ _ _).symm
        _ = _ := congrArg (fun i => k*i) (Nat.sub_add_cancel hp)
    exact ⟨q-1,hn,h,by omega,by omega⟩

theorem point_cover (hk : 0<k) {x : Nat} (hx : x≤k*M.d) :
    ∃ i<M.d, k*i≤x ∧ x≤k*i+k := by
  let q := x/k
  let r := x % k
  have qr : k*q+r=x := by simpa only [Nat.add_comm] using Nat.mod_add_div x k
  have hr : r<k := Nat.mod_lt _ hk
  have hq : q≤M.d := by
    have h : x/k≤(k*M.d)/k := Nat.div_le_div_right hx
    rw [Nat.mul_div_cancel_left _ hk] at h
    exact h
  by_cases he : q=M.d
  · have h := d_pos M
    have kt : k*(M.d-1)+k=k*M.d := by
      rw [←Nat.mul_succ]
      exact congrArg (fun i => k*i) (Nat.sub_add_cancel h)
    have hh : x=k*M.d := by rw [he] at qr; omega
    exact ⟨M.d-1,by omega,by omega,by omega⟩
  · exact ⟨q,lt_of_le_of_ne hq he,by omega,by omega⟩

theorem both_fine (hk : 0<k) {x : Nat} (h : fineBand M k x) (h' : fineBand M k (x+1)) :
    (x/k) % M.period<M.b := by
  rcases (fine_band_iff M k hk x).mp h with hlt|⟨he,hr⟩
  · exact hlt
  · unfold fineBand at h'
    have eq : x % (k*M.period)=k*M.b := by rw [fine_mod M k hk,he,hr,Nat.add_zero]
    have kp : k*M.b+1<k*M.period := by
      have hh := Nat.mul_le_mul_left k M.l0
      unfold Mesh.period
      rw [Nat.mul_add]
      omega
    have e : (x+1) % (k*M.period)=k*M.b+1 := by
      have h := Nat.mod_add_div x (k*M.period)
      rw [eq,Nat.mul_comm (k*M.period)] at h
      rw [show x+1=(x/(k*M.period))*(k*M.period)+(k*M.b+1) by omega,
        (div_slot _ _ _ kp).2]
    omega

theorem pack_horizontal (hk : 0<k) {x y : Nat} (hx : onMesh M k x y) (hn : onMesh M k (x+1) y) :
    ∃ i j a b, live M i j ∧ a<k ∧ b≤k ∧ x=k*i+a ∧ y=k*j+b := by
  let i := x/k
  let a := x % k
  have e : x=k*i+a := by simpa only [Nat.add_comm] using (Nat.mod_add_div x k).symm
  have ha : a<k := Nat.mod_lt _ hk
  have hi : i<M.d := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm]; exact hn.1)
  by_cases h : fineBand M k y
  · obtain ⟨j,hj,hb,a',b'⟩ := band_cover M k hk hx.2.1 h
    exact ⟨i,j,a,y-k*j,⟨hi,hj,Or.inr hb⟩,ha,by omega,e,by omega⟩
  · obtain ⟨j,hj,a',b'⟩ := point_cover M k hk hx.2.1
    have p := both_fine M k hk (hx.2.2.resolve_right h) (hn.2.2.resolve_right h)
    exact ⟨i,j,a,y-k*j,⟨hi,hj,Or.inl p⟩,ha,by omega,e,by omega⟩

theorem pack_vertical (hk : 0<k) {x y : Nat} (hx : onMesh M k x y) (hn : onMesh M k x (y+1)) :
    ∃ i j a b, live M i j ∧ a≤k ∧ b<k ∧ x=k*i+a ∧ y=k*j+b := by
  have e {x y : Nat} (h : onMesh M k x y) : onMesh M k y x := ⟨h.2.1,h.1,h.2.2.symm⟩
  obtain ⟨i,j,a,b,h,h₁,h₂,h₃,h₄⟩ := pack_horizontal M k hk (e hx) (e hn)
  exact ⟨j,i,b,a,⟨h.2.1,h.1,h.2.2.symm⟩,h₂,h₁,h₄,h₃⟩

end Scale

section Refine

variable (M : Mesh) (k : Nat)

abbrev ZData := Edge M→Int
def asInt (a : Edge M→Nat) : ZData M := fun e => a e

structure TileEdges (i j : Nat) (n : ZData M) : Prop where
  eq : fx M n i j+fy M n (i+1) j = fx M n i (j+1)+fy M n i j

def localHeight (f : ZData M) (i j a b : Nat) : Int :=
  interpolation (k:Int) (fx M f i j) (fy M f i j) (fx M f i j+fy M f (i+1) j) a b

def localColor (f : ZData M) (g : Color) (i j a b : Nat) :=
  mod3 ((k*i+a+k*j+b : Nat):Int)+g i j+mod3 (localHeight M k f i j a b)

def finer (f : ZData M) (g : Color) (X Y : Nat) :=
  mod3 ((X+Y : Nat):Int)+g (X/k) (Y/k)+mod3 (localHeight M k f (X/k) (Y/k) (X % k) (Y % k))

theorem unroll_at (k : Nat) (hk : 0<k) (i a : Nat) (ha : a<k) :
    (k*i+a)/k=i ∧ (k*i+a) % k=a := by
  rw [Nat.mul_comm k i]
  exact div_slot k i a ha

theorem unroll_on (k : Nat) (hk : 0<k) (i : Nat) :
    (k*i+k)/k=i+1 ∧ (k*i+k) % k=0 := by
  rw [←Nat.mul_succ,Nat.mul_div_cancel_left _ hk,Nat.mul_mod_right]
  exact ⟨rfl,rfl⟩

theorem phase_h {f : Edge M→Nat} (hc : Closed M f) {i j : Nat} (t : live M i j) :
    let g := liftGrid M (fun e => mod3 (f e))
    g (i+1) j=g i j+mod3 (fx M (asInt M f) i j) ∧
      g (i+1) (j+1)=g i (j+1)+mod3 (fx M (asInt M f) i (j+1)) := by
  intro g
  have hb : strip M j ∨ i % M.period<M.b :=
    t.2.2.elim Or.inr (fun h => Or.inl (band_tile M j t.2.1 h).1)
  have ht : strip M (j+1) ∨ i % M.period<M.b :=
    t.2.2.elim Or.inr (fun h => Or.inl (band_tile M j t.2.1 h).2)
  refine ⟨?_,?_⟩
  · rw [(mod3_arc M (asInt M f) i j).1]
    exact lift_horizontal M hc t.1 t.2.1.le hb
  · rw [(mod3_arc M (asInt M f) i (j+1)).1]
    exact lift_horizontal M hc t.1 (Nat.succ_le_of_lt t.2.1) ht

theorem phase_v {f : Edge M→Nat} {z : Hole M→Int} (hc : Closed M f) (hz : Coil M z f)
    {i j : Nat} (t : live M i j) :
    let g := liftGrid M (fun e => mod3 (f e))
    g i (j+1)=g i j+mod3 (fy M (asInt M f) i j) ∧
      g (i+1) (j+1)=g (i+1) j+mod3 (fy M (asInt M f) (i+1) j) := by
  intro g
  have hb : strip M i ∨ j % M.period<M.b :=
    t.2.2.elim (fun h => Or.inl (band_tile M i t.1 h).1) Or.inr
  have ht : strip M (i+1) ∨ j % M.period<M.b :=
    t.2.2.elim (fun h => Or.inl (band_tile M i t.1 h).2) Or.inr
  refine ⟨?_,?_⟩
  · rw [(mod3_arc M (asInt M f) i j).2]
    exact lift_vertical M hc hz t.1.le t.2.1 hb
  · rw [(mod3_arc M (asInt M f) (i+1) j).2]
    exact lift_vertical M hc hz (Nat.succ_le_of_lt t.1) t.2.1 ht

theorem height_closed {f : Edge M→Nat} (hc : Closed M f) {i j : Nat} (t : live M i j) :
    TileEdges M i j (asInt M f) := by
  let tile : Tile M := (⟨i,t.1⟩,⟨j,t.2.1⟩)
  have e := hc tile t
  rw [←circ_eq] at e
  change circ M (asInt M f) i j=0 at e
  unfold circ at e
  exact ⟨by linarith⟩

theorem height_cut (a : ZData M) (hk : 0<k) {i j : Nat} (cl : TileEdges M i j a) :
    (∀ z, localHeight M k a i j z 0=(z:Int)*fx M a i j/(k:Int)) ∧
    (∀ z, localHeight M k a i j 0 z=(z:Int)*fy M a i j/(k:Int)) ∧
    (∀ z, localHeight M k a i j z k=fy M a i j+(z:Int)*fx M a i (j+1)/(k:Int)) ∧
    (∀ z, localHeight M k a i j k z=fx M a i j+(z:Int)*fy M a (i+1) j/(k:Int)) := by
  have H : (0:Int)<(k:Int) := by exact_mod_cast hk
  have h₁ : fx M a i j+fy M a (i+1) j-fy M a i j=fx M a i (j+1) := by rw [cl.eq,add_sub_cancel_right]
  have h₂ : fx M a i j+fy M a (i+1) j-fx M a i j=fy M a (i+1) j := add_sub_cancel_left _ _
  refine ⟨fun z => edge_h_0 _ _ _ _ _ H,fun z => edge_v_0 _ _ _ _ _ H,fun z => ?_,fun z => ?_⟩
  · unfold localHeight
    rw [edge_h_1 _ _ _ _ _ H,h₁]
  · unfold localHeight
    rw [edge_v_1 _ _ _ _ _ H,h₂]

theorem join_height (f : ZData M) (g : Color) (hk : 0<k) {i j a b : Nat}
    (cl : TileEdges M i j f) (hI : a≤k) (hJ : b≤k)
    (h₁ : g (i+1) j=g i j+mod3 (fx M f i j))
    (h₂ : g i (j+1)=g i j+mod3 (fy M f i j))
    (h₃ : g (i+1) (j+1)=g (i+1) j+mod3 (fy M f (i+1) j)) :
    finer M k f g (k*i+a) (k*j+b)=localColor M k f g i j a b := by
  have H : (0:Int)<(k:Int) := by exact_mod_cast hk
  have C := height_cut M k f hk cl
  unfold finer localColor
  rw [show k*i+a+(k*j+b)=k*i+a+k*j+b by omega]
  by_cases ir : a=k <;> by_cases jr : b=k
  · subst a; subst b
    obtain ⟨ix,ix'⟩ := unroll_on k hk i
    obtain ⟨iy,iy'⟩ := unroll_on k hk j
    rw [ix,ix',iy,iy',h₃,h₁,C.2.2.2 k]
    simp only [localHeight,edge_h_0 _ _ _ _ _ H,Int.natCast_zero,zero_mul,Int.zero_ediv,show mod3 0=0 by rfl,add_zero]
    rw [Int.mul_ediv_cancel_left _ (ne_of_gt H),mod3_add]
    ac_rfl
  · subst a
    obtain ⟨ix,ix'⟩ := unroll_on k hk i
    obtain ⟨iy,iy'⟩ := unroll_at k hk j b (lt_of_le_of_ne hJ jr)
    rw [ix,ix',iy,iy',h₁,C.2.2.2 b]
    simp only [localHeight,Int.natCast_zero,edge_v_0 _ _ _ _ _ H,mod3_add]
    ac_rfl
  · subst b
    obtain ⟨ix,ix'⟩ := unroll_at k hk i a (lt_of_le_of_ne hI ir)
    obtain ⟨iy,iy'⟩ := unroll_on k hk j
    rw [ix,ix',iy,iy',h₂,C.2.2.1 a]
    simp only [localHeight,Int.natCast_zero,edge_h_0 _ _ _ _ _ H,mod3_add]
    ac_rfl
  · obtain ⟨ix,ix'⟩ := unroll_at k hk i a (lt_of_le_of_ne hI ir)
    obtain ⟨iy,iy'⟩ := unroll_at k hk j b (lt_of_le_of_ne hJ jr)
    rw [ix,ix',iy,iy']

theorem finer_local {f : Edge M→Nat} {z : Hole M→Int} (hc : Closed M f) (hz : Coil M z f)
    (hk : 0<k) {i j a b : Nat} (tile : live M i j) (ha : a≤k) (hb : b≤k) :
    let g := liftGrid M (fun e => mod3 (f e))
    finer M k (asInt M f) g (k*i+a) (k*j+b)=localColor M k (asInt M f) g i j a b := by
  intro g
  have h := phase_h M hc tile
  have v := phase_v M hc hz tile
  exact join_height M k _ _ hk (height_closed M hc tile) ha hb h.1 v.1 v.2

theorem arch_bounds (f : Edge M→Nat) (hf : ∀ e, f e≤k) (i j : Nat) :
    (0≤fx M (asInt M f) i j ∧ fx M (asInt M f) i j≤(k:Int)) ∧
      (0≤fy M (asInt M f) i j ∧ fy M (asInt M f) i j≤(k:Int)) := by
  unfold fx fy asInt
  have real (e : Edge M) : (0:Int)≤(f e:Int) ∧ (f e:Int)≤(k:Int) :=
    ⟨by positivity,by exact_mod_cast hf e⟩
  have empty : (0:Int)≤0 ∧ (0:Int)≤(k:Int) := ⟨le_rfl,by positivity⟩
  constructor <;> split <;> first | exact real _ | exact empty

theorem raises_x (f : Edge M→Nat) (hf : ∀ e, f e≤k) (hk : 0<k)
    (i j a b : Nat) (hb : b≤k) (cl : TileEdges M i j (asInt M f)) :
    let F := asInt M f
    0≤localHeight M k F i j (a+1) b-localHeight M k F i j a b ∧
      localHeight M k F i j (a+1) b-localHeight M k F i j a b≤1 := by
  dsimp only
  unfold localHeight
  simp only [Nat.cast_succ]
  apply interp_move _ _ _ _ _ _ (by exact_mod_cast hk)
    ⟨by positivity, by exact_mod_cast hb⟩ (arch_bounds M k f hf i j).1
  rw [cl.eq,add_sub_cancel_right]
  exact (arch_bounds M k f hf i (j+1)).1

theorem raises_y (f : Edge M→Nat) (hf : ∀ e, f e≤k) (hk : 0<k)
    (i j a b : Nat) (ha : a≤k) :
    let F := asInt M f
    0≤localHeight M k F i j a (b+1)-localHeight M k F i j a b ∧
      localHeight M k F i j a (b+1)-localHeight M k F i j a b≤1 := by
  dsimp only
  unfold localHeight
  simp only [Nat.cast_succ]
  rw [interpolation_swap,interpolation_swap (k:Int) (fx M _ i j) (fy M _ i j)]
  apply interp_move _ _ _ _ _ _ (by exact_mod_cast hk)
    ⟨by positivity,by exact_mod_cast ha⟩ (arch_bounds M k f hf i j).2
  rw [add_sub_cancel_left]
  exact (arch_bounds M k f hf (i+1) j).2

theorem local_x_step (f : Edge M→Nat) (g : Color) (hf : ∀ e, f e≤k)
    (hk : 0<k) (i j a b : Nat) (hb : b≤k) (cl : TileEdges M i j (asInt M f)) :
    let F := asInt M f
    let x := localColor M k F g i j a b
    let y := localColor M k F g i j (a+1) b
    x≠y ∧ skipBit x y=localHeight M k F i j (a+1) b-localHeight M k F i j a b := by
  dsimp only
  apply skip_of_delta _ _ _ (raises_x M k f hf hk i j a b hb cl)
  unfold localColor
  have e : k*i+(a+1)+k*j+b=(k*i+a+k*j+b)+1 := by omega
  rw [e,Nat.cast_succ,mod3_add,show mod3 1=1 by rfl,mod3_sub]
  abel

theorem local_y_step (f : Edge M→Nat) (g : Color) (hf : ∀ e, f e≤k)
    (hk : 0<k) (i j a b : Nat) (ha : a≤k) :
    let F := asInt M f
    let x := localColor M k F g i j a b
    let y := localColor M k F g i j a (b+1)
    x≠y ∧ skipBit x y=localHeight M k F i j a (b+1)-localHeight M k F i j a b := by
  dsimp only
  apply skip_of_delta _ _ _ (raises_y M k f hf hk i j a b ha)
  unfold localColor
  rw [←Nat.add_assoc,Nat.cast_succ,mod3_add,show mod3 1=1 by rfl,mod3_sub]
  abel

theorem finer_proper {f : Edge M→Nat} {z : Hole M→Int} (bd : ∀ e, f e≤k)
    (hc : Closed M f) (hz : Coil M z f) (hk : 0<k) :
    Proper M k (finer M k (asInt M f) (liftGrid M (fun e => mod3 (f e)))) := by
  intro x y h
  constructor
  · intro h'
    obtain ⟨i,j,a,b,t,ha,hb,rfl,rfl⟩ := pack_horizontal M k hk h h'
    rw [show k*i+a+1=k*i+(a+1) by omega]
    rw [finer_local M k hc hz hk t ha.le hb,finer_local M k hc hz hk t (Nat.succ_le_of_lt ha) hb]
    exact (local_x_step M k f _ bd hk i j a b hb (height_closed M hc t)).1
  · intro h'
    obtain ⟨i,j,a,b,t,ha,hb,rfl,rfl⟩ := pack_vertical M k hk h h'
    rw [show k*j+b+1=k*j+(b+1) by omega]
    rw [finer_local M k hc hz hk t ha hb.le,finer_local M k hc hz hk t ha (Nat.succ_le_of_lt hb)]
    exact (local_y_step M k f _ bd hk i j a b ha).1

theorem edge_paths {f : Edge M→Nat} {z : Hole M→Int} (bd : ∀ e, f e≤k)
    (hc : Closed M f) (hz : Coil M z f) (hk : 0<k)
    {i j : Nat} (alive : live M i j) :
    let F := asInt M f
    let out := finer M k F (liftGrid M (fun e => mod3 (f e)))
    (∀ b≤k, segX out (k*i) (k*j+b) k=localHeight M k F i j k b-localHeight M k F i j 0 b) ∧
    (∀ a≤k, segY out (k*i+a) (k*j) k=localHeight M k F i j a k-localHeight M k F i j a 0) := by
  intro F out
  have v := height_closed M hc alive
  constructor
  · intro b hb
    unfold segX
    have eq (a : Nat) (ha : a<k) :
        hx out (k*i+a) (k*j+b)=localHeight M k F i j (a+1) b-localHeight M k F i j a b := by
      unfold hx
      change skipBit (finer M k F _ (k*i+a) (k*j+b)) (finer M k F _ (k*i+a+1) (k*j+b))=_
      rw [show k*i+a+1=k*i+(a+1) by omega,finer_local M k hc hz hk alive ha.le hb,
        finer_local M k hc hz hk alive (Nat.succ_le_of_lt ha) hb]
      exact (local_x_step M k f _ bd hk i j a b hb v).2
    rw [sum_congr rfl (fun a ha => eq a (mem_range.mp ha))]
    exact Finset.sum_range_sub (fun a => localHeight M k F i j a b) k
  · intro a ha
    unfold segY
    have eq (b : Nat) (hb : b<k) :
        hy out (k*i+a) (k*j+b)=localHeight M k F i j a (b+1)-localHeight M k F i j a b := by
      unfold hy
      change skipBit (finer M k F _ (k*i+a) (k*j+b)) (finer M k F _ (k*i+a) (k*j+b+1))=_
      rw [show k*j+b+1=k*j+(b+1) by omega,finer_local M k hc hz hk alive ha hb.le,
        finer_local M k hc hz hk alive ha (Nat.succ_le_of_lt hb)]
      exact (local_y_step M k f _ bd hk i j a b ha).2
    rw [sum_congr rfl (fun a ha => eq a (mem_range.mp ha))]
    exact Finset.sum_range_sub (fun b => localHeight M k F i j a b) k

theorem edge_net {f : Edge M→Nat} {z : Hole M→Int} (bd : ∀ e, f e≤k)
    (hc : Closed M f) (hz : Coil M z f) (hk : 0<k)
    {i j : Nat} (alive : live M i j) :
    let F := asInt M f
    let out := finer M k F (liftGrid M (fun e => mod3 (f e)))
    segX out (k*i) (k*j) k=fx M F i j ∧ segX out (k*i) (k*(j+1)) k=fx M F i (j+1) ∧
    segY out (k*i) (k*j) k=fy M F i j ∧ segY out (k*(i+1)) (k*j) k=fy M F (i+1) j := by
  intro F out
  have cl := height_closed M hc alive
  have v := height_cut M k F hk cl
  have H := edge_paths M k bd hc hz hk alive
  have kn : (k:Int)≠0 := by exact_mod_cast (ne_of_gt hk)
  have e₁ := H.1 0 (Nat.zero_le _)
  have e₂ := H.1 k le_rfl
  have e₃ := H.2 0 (Nat.zero_le _)
  have e₄ := H.2 k le_rfl
  rw [v.1,v.1,Int.natCast_zero,zero_mul,Int.zero_ediv,Int.mul_ediv_cancel_left _ kn,sub_zero,Nat.add_zero] at e₁
  rw [v.2.2.1,v.2.2.1,Int.natCast_zero,zero_mul,Int.zero_ediv,add_zero,Int.mul_ediv_cancel_left _ kn,
    ←Nat.mul_succ,add_sub_cancel_left] at e₂
  rw [v.2.1,v.2.1,Int.natCast_zero,zero_mul,Int.zero_ediv,Int.mul_ediv_cancel_left _ kn,sub_zero,Nat.add_zero] at e₃
  rw [v.2.2.2,v.2.2.2,Int.natCast_zero,zero_mul,Int.zero_ediv,add_zero,Int.mul_ediv_cancel_left _ kn,
    ←Nat.mul_succ,add_sub_cancel_left] at e₄
  exact ⟨e₁,e₂,e₃,e₄⟩

theorem fit_axis {j : Nat} (hj : j≤M.d) :
    ∃ y<M.d, (j=y ∨ j=y+1) ∧ (strip M j → y % M.period<M.b) := by
  by_cases hb : strip M j
  · rcases lt_or_eq_of_le hb with e|e
    · have hd : j<M.d := lt_of_le_of_ne hj (fun hh => by
        have a := (div_slot M.period M.s M.b (b_lt M)).2
        change M.d % M.period=M.b at a
        rw [hh,a] at e
        omega)
      exact ⟨j,hd,Or.inl rfl,fun _ => e⟩
    · obtain ⟨h,p⟩ := band_left M e
      exact ⟨j-1,by omega,Or.inr (Nat.sub_add_cancel h).symm,fun _ => p⟩
  · have jd : j<M.d := by
      apply lt_of_le_of_ne hj
      intro h
      exact hb (h.symm ▸ strip_end M)
    exact ⟨j,jd,Or.inl rfl,fun h => (hb h).elim⟩

theorem finer_edges {f : Edge M→Nat} {z : Hole M→Int} (bd : ∀ e, f e≤k)
    (hc : Closed M f) (hz : Coil M z f) (hk : 0<k) :
    let F := asInt M f
    let out := finer M k F (liftGrid M (fun e => mod3 (f e)))
    (∀ i j, i<M.d → j≤M.d → (i % M.period<M.b ∨ strip M j) →
      segX out (k*i) (k*j) k=fx M F i j) ∧
    (∀ i j, j<M.d → i≤M.d → (j % M.period<M.b ∨ strip M i) →
      segY out (k*i) (k*j) k=fy M F i j) := by
  intro F out
  constructor
  · intro i j hi hj hg
    obtain ⟨y,yn,e,hB⟩ := fit_axis M hj
    have a : live M i y := ⟨hi,yn,hg.imp id hB⟩
    rcases e with h|h
    · rw [h]
      exact (edge_net M k bd hc hz hk a).1
    · rw [h]
      exact (edge_net M k bd hc hz hk a).2.1
  · intro i j hj hi hg
    obtain ⟨x,xn,e,hB⟩ := fit_axis M hi
    have a : live M x j := ⟨xn,hj,hg.symm.imp hB id⟩
    rcases e with h|h
    · rw [h]
      exact (edge_net M k bd hc hz hk a).2.2.1
    · rw [h]
      exact (edge_net M k bd hc hz hk a).2.2.2

theorem finer_zero (f : Edge M→Nat) (hk : 0<k) :
    finer M k (asInt M f) (liftGrid M (fun e => mod3 (f e))) 0 0=0 := by
  have H : (0:Int)<(k:Int) := by exact_mod_cast hk
  unfold finer
  simp only [Nat.zero_add,Nat.zero_div,Nat.zero_mod,Int.natCast_zero,lift_zero,
    show mod3 (0:Int)=0 by rfl,add_zero,zero_add,localHeight,edge_h_0 _ _ _ _ _ H,zero_mul,Int.zero_ediv]

end Refine

section Readback

variable (M : Mesh) (k : Nat)

def rim (f : Color) (i : Nat) : Int := spin (f i 0) (f (i+1) 0)
def rrim (f : Color) (i : Nat) : Int := spin (f (k*M.d) i) (f (k*M.d) (i+1))
def trim (f : Color) (i : Nat) : Int := spin (f (k*M.d-i) (k*M.d)) (f (k*M.d-(i+1)) (k*M.d))
def lrim (f : Color) (i : Nat) : Int := spin (f 0 (k*M.d-i)) (f 0 (k*M.d-(i+1)))
def sign (word : Nat→Bool) (i : Nat) : Int := if word i then 1 else -1

def Rim (word : Nat→Bool) (f : Color) :=
  ∀ i<k*M.d, rim f i=sign word (i/k) ∧ rrim M k f i=sign word (M.d+i/k) ∧
    trim M k f i=sign word (2*M.d+i/k) ∧ lrim M k f i=sign word (3*M.d+i/k)

def winding (f : Color) (h : Hole M) : Int :=
  let x := k*corner M h.1
  let y := k*corner M h.2
  let l := k*M.l
  ∑ i∈range l, (spin (f (x+i) y) (f (x+i+1) y)+spin (f (x+l) (y+i)) (f (x+l) (y+i+1))-
    spin (f (x+i) (y+l)) (f (x+i+1) (y+l))-spin (f x (y+i)) (f x (y+i+1)))

def Att (word : Nat→Bool) (z : Hole M→Int) :=
  ∃ f : Color, f 0 0=0 ∧ Proper M k f ∧ Rim M k word f ∧ ∀ h, winding M k f h=6*z h

def samples (f : Color) (e : Edge M) : Nat :=
  (match e with
    | .inl (i,j) => segX f (k*i.val) (k*j.val) k
    | .inr (i,j) => segY f (k*j.val) (k*i.val) k).toNat

theorem sample_x (f : Color) (i : Fin M.d) (j : Fin (M.d+1)) :
    (samples M k f (.inl (i,j)):Int)=segX f (k*i.val) (k*j.val) k :=
  Int.toNat_of_nonneg (segment_bounds f _ _ k).1.1
theorem sample_y (f : Color) (i : Fin M.d) (j : Fin (M.d+1)) :
    (samples M k f (.inr (i,j)):Int)=segY f (k*j.val) (k*i.val) k :=
  Int.toNat_of_nonneg (segment_bounds f _ _ k).2.1
theorem sample_bd (f : Color) (e : Edge M) : samples M k f e≤k := by
  cases e with
  | inl a =>
    obtain ⟨i,j⟩ := a
    exact_mod_cast (sample_x M k f i j).trans_le (segment_bounds f _ _ k).1.2
  | inr a =>
    obtain ⟨i,j⟩ := a
    exact_mod_cast (sample_y M k f i j).trans_le (segment_bounds f _ _ k).2.2

theorem sample_circ (f : Color) {i j : Nat} (hi : i<M.d) (hj : j<M.d) :
    circ M (asInt M (samples M k f)) i j =
      segX f (k*i) (k*j) k+segY f (k*(i+1)) (k*j) k-
      segX f (k*i) (k*(j+1)) k-segY f (k*i) (k*j) k := by
  have x (i : Nat) (hi : i<M.d) (j : Nat) (hj : j≤M.d) :
      fx M (asInt M (samples M k f)) i j=segX f (k*i) (k*j) k := by
    let I : Fin M.d := ⟨i,hi⟩
    let J : Fin (M.d+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    exact (fx_at M _ I J).trans (sample_x M k f I J)
  have y (i : Nat) (hi : i≤M.d) (j : Nat) (hj : j<M.d) :
      fy M (asInt M (samples M k f)) i j=segY f (k*i) (k*j) k := by
    let I : Fin (M.d+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    let J : Fin M.d := ⟨j,hj⟩
    exact (fy_at M _ J I).trans (sample_y M k f J I)
  simp only [circ,x _ hi _ hj.le,x _ hi _ (Nat.succ_le_of_lt hj),
    y _ hi.le _ hj,y _ (Nat.succ_le_of_lt hi) _ hj]

theorem sample_closed (f : Color) (hk : 0<k) (proper : Proper M k f) :
    Closed M (samples M k f) := by
  intro t h
  obtain ⟨i,j⟩ := t
  have eq := circ_eq M (asInt M (samples M k f)) (i,j)
  change delta M (asInt M (samples M k f)) (i,j)=0
  rw [←eq]
  change circ M (asInt M (samples M k f)) i.val j.val=0
  rw [sample_circ M k f i.isLt j.isLt]
  simp only [Nat.mul_succ]
  apply rectangle_closed
  intro a ha b hb
  have p (a b : Nat) (aq : a≤k) (bq : b≤k) :=
    tile_point M k hk h aq bq
  have a₀ := p a b ha.le hb.le
  have a₁ := p (a+1) b (Nat.succ_le_of_lt ha) hb.le
  have a₂ := p a (b+1) ha.le (Nat.succ_le_of_lt hb)
  have a₃ := p (a+1) (b+1) (Nat.succ_le_of_lt ha) (Nat.succ_le_of_lt hb)
  simp only [←Nat.add_assoc] at a₁ a₂ a₃
  exact ⟨(proper _ _ a₀).1 a₁,(proper _ _ a₁).2 a₃,(proper _ _ a₂).1 a₃,(proper _ _ a₀).2 a₂⟩

theorem segX_append (f : Color) (x y n m : Nat) :
    segX f x y (n+m)=segX f x y n+segX f (x+n) y m := by
  unfold segX
  rw [sum_range_add]
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem segY_append (f : Color) (x y n m : Nat) :
    segY f x y (n+m)=segY f x y n+segY f x (y+n) m :=
  segX_append (fun x y => f y x) y x n m

theorem segX_pack (f : Color) (x y n : Nat) :
    segX f (k*x) y (k*n)=∑ i∈range n, segX f (k*(x+i)) y k := by
  induction n with
  | zero => simp [segX]
  | succ n ih => rw [Nat.mul_succ,segX_append,ih,sum_range_succ,Nat.mul_add]

theorem segY_pack (f : Color) (x y n : Nat) :
    segY f x (k*y) (k*n)=∑ i∈range n, segY f x (k*(y+i)) k :=
  segX_pack k (fun x y => f y x) y x n

theorem fine_circ_coarse (f : Color) (h : Hole M) :
    winding M k f h= -2*wind0 M (asInt M (samples M k f)) h := by
  simp only [winding,skip_spin,hx,hy]
  have defn (x y L : Nat) :
      (∑ i∈range L, ((1-2*(hx f (x+i) y))+(1-2*(hy f (x+L) (y+i)))-
        (1-2*(hx f (x+i) (y+L)))-(1-2*(hy f x (y+i))))) =
      -2*(segX f x y L+segY f (x+L) y L-segX f x (y+L) L-segY f x y L) := by
    unfold segX segY
    rw [mul_sub,mul_sub,mul_add]
    simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have T := defn (k*corner M h.1) (k*corner M h.2) (k*M.l)
  simp only [hx,hy] at T
  rw [T]
  simp only [←Nat.mul_add,segX_pack,segY_pack]
  unfold wind0 HSeg VSeg
  congr 1
  have he (i : Nat) (hi : i<M.l) :
      (corner M h.1+i)<M.d ∧ (corner M h.2+i)<M.d := by
    have h₁ := corner_bound M h.1
    have h₂ := corner_bound M h.2
    omega
  simp_rw [←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨ax,ay⟩ := he _ (mem_range.mp hi)
  have p := corner_bound M h.1
  have q := corner_bound M h.2
  have eX (x y : Nat) (hx : x<M.d) (hy : y≤M.d) :
      fx M (asInt M (samples M k f)) x y=segX f (k*x) (k*y) k :=
    (fx_at M _ ⟨x,hx⟩ ⟨y,Nat.lt_succ_of_le hy⟩).trans (sample_x M k f _ _)
  have eY (x y : Nat) (hx : x≤M.d) (hy : y<M.d) :
      fy M (asInt M (samples M k f)) x y=segY f (k*x) (k*y) k :=
    (fy_at M _ ⟨y,hy⟩ ⟨x,Nat.lt_succ_of_le hx⟩).trans (sample_y M k f _ _)
  rw [eX _ _ ax (by omega),eY _ _ p ay,eX _ _ ax q,eY _ _ (by omega) ay]

theorem rim_read_at (k n i t : Nat) (hk : 0<k) (iN : i<n) (ht : t<k) :
    let q := k*i+t
    let qr := k*n-(q+1)
    q<k*n ∧ q/k=i ∧ qr<k*n ∧ qr/k=n-1-i ∧ k*n-qr=q+1 ∧ k*n-(qr+1)=q := by
  intro q qr
  have A : q<k*n := by
    have h := Nat.mul_le_mul_left k (Nat.succ_le_of_lt iN)
    rw [Nat.mul_succ] at h
    dsimp [q]
    omega
  have eq : qr=k*(n-1-i)+(k-1-t) := by
    have e : n=i+(n-1-i)+1 := by omega
    have p := congrArg (fun d => k*d) e
    simp only [Nat.mul_add,Nat.mul_one] at p
    dsimp [q,qr]
    omega
  have h := (div_slot k (n-1-i) (k-1-t) (by omega)).1
  rw [Nat.mul_comm (n-1-i) k] at h
  refine ⟨A,(div_slot k i t ht).1 |> (fun hh => by simpa [q,Nat.mul_comm] using hh),by dsimp [qr]; omega,
    eq.symm ▸ h,by dsimp [qr]; omega,by dsimp [qr]; omega⟩

theorem sign_count (w : Bool) (a b : Fin 3) (h : spin a b=(if w then 1 else -1)) :
    skipBit a b=((!w).toNat:Int) := by revert w a b; decide

theorem rim_sample (f : Color) (word : Nat→Bool) (hk : 0<k)
    (pr : Proper M k f) (pin : Rim M k word f) : Pins M word k (samples M k f) := by
  have X (i : Fin M.d) (j : Fin (M.d+1)) (w : Bool)
      (all : ∀ t<k, skipBit (f (k*i.val+t) (k*j.val)) (f (k*i.val+t+1) (k*j.val))=(w.toNat:Int)) :
      samples M k f (.inl (i,j))=k*w.toNat := by
    apply Int.ofNat.inj
    change (samples M k f (.inl (i,j)):Int)=((k*w.toNat:Nat):Int)
    rw [sample_x M k f i j]
    unfold segX hx
    rw [sum_congr rfl (fun t ht => all t (mem_range.mp ht))]
    simp
  have Y (i : Fin M.d) (j : Fin (M.d+1)) (w : Bool)
      (all : ∀ t<k, skipBit (f (k*j.val) (k*i.val+t)) (f (k*j.val) (k*i.val+t+1))=(w.toNat:Int)) :
      samples M k f (.inr (i,j))=k*w.toNat := by
    apply Int.ofNat.inj
    change (samples M k f (.inr (i,j)):Int)=((k*w.toNat:Nat):Int)
    rw [sample_y M k f i j]
    unfold segY hy
    rw [sum_congr rfl (fun t ht => all t (mem_range.mp ht))]
    simp
  have ne (q : Nat) (hq : q<k*M.d) :
      f q (k*M.d)≠f (q+1) (k*M.d) ∧ f 0 q≠f 0 (q+1) := by
    have fx : fineBand M k (k*M.d) := (scaled_strip M k hk M.d).mpr (strip_end M)
    have f0 : fineBand M k 0 := by simp [fineBand]
    exact ⟨(pr _ _ ⟨hq.le,le_rfl,Or.inr fx⟩).1 ⟨Nat.succ_le_of_lt hq,le_rfl,Or.inr fx⟩,
      (pr _ _ ⟨Nat.zero_le _,hq.le,Or.inl f0⟩).2 ⟨Nat.zero_le _,Nat.succ_le_of_lt hq,Or.inl f0⟩⟩
  intro e c hc
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · simp only [onRim] at hc
    split at hc
    · rename_i j0
      have eq := Option.some.inj hc
      rw [←eq]
      apply X
      intro t ht
      obtain ⟨a,b,_,_,_,_⟩ := rim_read_at k M.d i.val t hk i.isLt ht
      have e := (pin _ a).1
      rw [b] at e
      rw [j0,Nat.mul_zero]
      exact sign_count _ _ _ e
    · split at hc
      · rename_i jd
        have eq := Option.some.inj hc
        rw [←eq]
        apply X
        intro t ht
        obtain ⟨a,_,b,h,c₁,c₂⟩ := rim_read_at k M.d i.val t hk i.isLt ht
        have e := (pin _ b).2.2.1
        rw [h] at e
        unfold trim at e
        rw [c₁,c₂] at e
        rw [jd,skip_inverse _ _ (Ne.symm (ne _ a).1),sign_count _ _ _ e]
        cases word (2*M.d+(M.d-1-i.val)) <;> decide
      · contradiction
  · simp only [onRim] at hc
    split at hc
    · rename_i j0
      have eq := Option.some.inj hc
      rw [←eq]
      apply Y
      intro t ht
      obtain ⟨a,_,b,h,c₁,c₂⟩ := rim_read_at k M.d i.val t hk i.isLt ht
      have e := (pin _ b).2.2.2
      rw [h] at e
      unfold lrim at e
      rw [c₁,c₂] at e
      rw [j0,Nat.mul_zero,skip_inverse _ _ (Ne.symm (ne _ a).2),sign_count _ _ _ e]
      cases word (3*M.d+(M.d-1-i.val)) <;> decide
    · split at hc
      · rename_i jd
        have eq := Option.some.inj hc
        rw [←eq]
        apply Y
        intro t ht
        obtain ⟨a,b,_,_,_,_⟩ := rim_read_at k M.d i.val t hk i.isLt ht
        have e := (pin _ a).2.1
        rw [b] at e
        rw [jd]
        exact sign_count _ _ _ e
      · contradiction

theorem forward {word : Nat→Bool} {z : Hole M→Int} (hk : 0<k) :
    Att M k word z→Rec M word k z := by
  rintro ⟨f,_,p,q,w⟩
  refine ⟨samples M k f,sample_bd M k f,rim_sample M k f word hk p q,sample_closed M k f hk p,?_⟩
  intro h
  have eq := (fine_circ_coarse M k f h).symm.trans (w h)
  change -2*wind0 M (asInt M (samples M k f)) h=6*z h at eq
  change wind0 M (asInt M (samples M k f)) h= -3*z h
  omega

theorem ediv_unit (a k w : Int) (hn : k≠0) : a*(k*w)/k=a*w := by
  rw [show a*(k*w)=(a*w)*k by ring,Int.mul_ediv_cancel _ hn]

theorem rim_back {f : Edge M→Nat} {z : Hole M→Int} {word : Nat→Bool} (hk : 0<k)
    (bd : ∀ e, f e≤k) (pin : Pins M word k f) (hc : Closed M f) (hz : Coil M z f) :
    Rim M k word (finer M k (asInt M f) (liftGrid M (fun e => mod3 (f e)))) := by
  let F := asInt M f
  let g := liftGrid M (fun e => mod3 (f e))
  let out := finer M k F g
  intro q hq
  have unpack (q : Nat) (hq : q<k*M.d) :
      ∃ i : Fin M.d, ∃ a<k, q=k*i.val+a ∧ q/k=i.val := by
    let i : Fin M.d := ⟨q/k,(Nat.div_lt_iff_lt_mul hk).mpr (by rwa [Nat.mul_comm])⟩
    refine ⟨i,q % k,Nat.mod_lt _ hk,?_ ,rfl⟩
    simpa only [i,Nat.add_comm] using (Nat.mod_add_div q k).symm
  have bot (i : Fin M.d) (a : Nat) (ha : a<k) :
      spin (out (k*i.val+a) 0) (out (k*i.val+a+1) 0)=sign word i.val := by
    have t : live M i.val 0 := ⟨i.isLt,d_pos M,Or.inr (by simpa using M.b0)⟩
    have v := height_cut M k F hk (height_closed M hc t)
    have p := pin (.inl (i,0)) (!(word i.val)) (by simp [onRim])
    have P : fx M F i.val 0=(k:Int)*((!word i.val).toNat:Int) := by
      have e : fx M F i.val 0=(f (.inl (i,0)):Int) := fx_at M F i (0 : Fin (M.d+1))
      rw [e, p]
      push_cast
      rfl
    have e := (local_x_step M k f g bd hk i.val 0 a 0 (Nat.zero_le _) (height_closed M hc t)).2
    rw [v.1,v.1,P] at e
    have K : (k:Int)≠0 := by exact_mod_cast (ne_of_gt hk)
    simp only [ediv_unit _ _ _ K,Int.natCast_succ] at e
    have e' : skipBit (localColor M k F g i.val 0 a 0) (localColor M k F g i.val 0 (a+1) 0)=
        ((!word i.val).toNat:Int) := by linarith only [e]
    dsimp only [out]
    rw [show (0:Nat)=k*0+0 by simp,show k*i.val+a+1=k*i.val+(a+1) by omega,
      finer_local M k hc hz hk t ha.le (Nat.zero_le _),
      finer_local M k hc hz hk t (Nat.succ_le_of_lt ha) (Nat.zero_le _),skip_spin,e']
    unfold sign
    cases word i.val <;> decide
  have top (i : Fin M.d) (a : Nat) (ha : a<k) :
      spin (out (k*i.val+a+1) (k*M.d)) (out (k*i.val+a) (k*M.d))=sign word (2*M.d+(M.d-1-i.val)) := by
    let j := M.d-1
    have jd : j+1=M.d := Nat.sub_add_cancel (d_pos M)
    have jb : j % M.period<M.b := by
      have h : M.d % M.period=M.b := (div_slot M.period M.s M.b (b_lt M)).2
      exact (band_left M h).2
    have t : live M i.val j := ⟨i.isLt,by omega,Or.inr jb⟩
    let w := word (2*M.d+(M.d-1-i.val))
    let J : Fin (M.d+1) := ⟨M.d,Nat.lt_succ_self _⟩
    have p := pin (.inl (i,J)) w (by simp [onRim,J,w,(d_pos M).ne.symm])
    have P : fx M F i.val (j+1)=(k:Int)*(w.toNat:Int) := by
      have e : fx M F i.val M.d=(f (.inl (i,J)):Int) := fx_at M F i J
      rw [jd,e,p]
      push_cast
      rfl
    have v := height_cut M k F hk (height_closed M hc t)
    have e := local_x_step M k f g bd hk i.val j a k le_rfl (height_closed M hc t)
    have h := e.2
    rw [v.2.2.1,v.2.2.1,P] at h
    have K : (k:Int)≠0 := by exact_mod_cast (ne_of_gt hk)
    simp only [ediv_unit _ _ _ K,Int.natCast_succ] at h
    have e' : skipBit (localColor M k F g i.val j a k) (localColor M k F g i.val j (a+1) k)=
        (w.toNat:Int) := by linarith only [h]
    have y : k*M.d=k*j+k := by rw [←jd,Nat.mul_succ]
    dsimp only [out]
    rw [y,show k*i.val+a+1=k*i.val+(a+1) by omega,
      finer_local M k hc hz hk t (Nat.succ_le_of_lt ha) le_rfl,
      finer_local M k hc hz hk t ha.le le_rfl,skip_spin,skip_inverse _ _ e.1,e']
    change _=(if w then (1:Int) else -1)
    cases w <;> decide
  have right (i : Fin M.d) (a : Nat) (ha : a<k) :
      spin (out (k*M.d) (k*i.val+a)) (out (k*M.d) (k*i.val+a+1))=sign word (M.d+i.val) := by
    let j := M.d-1
    have jd : j+1=M.d := Nat.sub_add_cancel (d_pos M)
    have jb : j % M.period<M.b := by
      have h : M.d % M.period=M.b := (div_slot M.period M.s M.b (b_lt M)).2
      exact (band_left M h).2
    have t : live M j i.val := ⟨by omega,i.isLt,Or.inl jb⟩
    let w := !(word (M.d+i.val))
    let J : Fin (M.d+1) := ⟨M.d,Nat.lt_succ_self _⟩
    have p := pin (.inr (i,J)) w (by simp [onRim,J,w,(d_pos M).ne.symm])
    have P : fy M F (j+1) i.val=(k:Int)*(w.toNat:Int) := by
      have e : fy M F M.d i.val=(f (.inr (i,J)):Int) := fy_at M F i J
      rw [jd,e,p]
      push_cast
      rfl
    have v := height_cut M k F hk (height_closed M hc t)
    have h := (local_y_step M k f g bd hk j i.val k a le_rfl).2
    rw [v.2.2.2,v.2.2.2,P] at h
    have K : (k:Int)≠0 := by exact_mod_cast (ne_of_gt hk)
    simp only [ediv_unit _ _ _ K,Int.natCast_succ] at h
    have e' : skipBit (localColor M k F g j i.val k a) (localColor M k F g j i.val k (a+1))=
        (w.toNat:Int) := by linarith only [h]
    have x : k*M.d=k*j+k := by rw [←jd,Nat.mul_succ]
    dsimp only [out]
    rw [x,show k*i.val+a+1=k*i.val+(a+1) by omega,
      finer_local M k hc hz hk t le_rfl ha.le,
      finer_local M k hc hz hk t le_rfl (Nat.succ_le_of_lt ha),skip_spin,e']
    unfold w sign
    cases word (M.d+i.val) <;> decide
  have left (i : Fin M.d) (a : Nat) (ha : a<k) :
      spin (out 0 (k*i.val+a+1)) (out 0 (k*i.val+a))=sign word (3*M.d+(M.d-1-i.val)) := by
    have t : live M 0 i.val := ⟨d_pos M,i.isLt,Or.inl (by simpa using M.b0)⟩
    have v := height_cut M k F hk (height_closed M hc t)
    let w := word (3*M.d+(M.d-1-i.val))
    have p := pin (.inr (i,0)) w (by simp [onRim,w])
    have P : fy M F 0 i.val=(k:Int)*(w.toNat:Int) := by
      have e : fy M F 0 i.val=(f (.inr (i,0)):Int) := fy_at M F i (0 : Fin (M.d+1))
      rw [e,p]
      push_cast
      rfl
    have e := local_y_step M k f g bd hk 0 i.val 0 a (Nat.zero_le _)
    have h := e.2
    rw [v.2.1,v.2.1,P] at h
    have K : (k:Int)≠0 := by exact_mod_cast (ne_of_gt hk)
    simp only [ediv_unit _ _ _ K,Int.natCast_succ] at h
    have e' : skipBit (localColor M k F g 0 i.val 0 a) (localColor M k F g 0 i.val 0 (a+1))=
        (w.toNat:Int) := by linarith only [h]
    dsimp only [out]
    rw [show (0:Nat)=k*0+0 by simp,show k*i.val+a+1=k*i.val+(a+1) by omega,
      finer_local M k hc hz hk t (Nat.zero_le _) (Nat.succ_le_of_lt ha),
      finer_local M k hc hz hk t (Nat.zero_le _) ha.le,skip_spin,skip_inverse _ _ e.1,e']
    change _=(if w then (1:Int) else -1)
    cases w <;> decide
  obtain ⟨i,a,ha,e₁,e₂⟩ := unpack q hq
  have R : k*M.d-(q+1)<k*M.d := by omega
  obtain ⟨j,b,hb,e₃,_⟩ := unpack (k*M.d-(q+1)) R
  obtain ⟨_,_,_,reverse,_,_⟩ := rim_read_at k M.d j.val b hk j.isLt hb
  have rev : k*M.d-(k*j.val+b+1)=q := by omega
  rw [rev] at reverse
  refine ⟨?_,?_,?_,?_⟩
  · unfold rim
    rw [e₂,e₁]
    exact bot i a ha
  · unfold rrim
    rw [e₂,e₁]
    exact right i a ha
  · unfold trim
    rw [reverse,e₃,show k*M.d-q=k*j.val+b+1 by omega]
    exact top j b hb
  · unfold lrim
    rw [reverse,e₃,show k*M.d-q=k*j.val+b+1 by omega]
    exact left j b hb

theorem coil_back {f : Edge M→Nat} {z : Hole M→Int} (hk : 0<k)
    (bd : ∀ e, f e≤k) (hc : Closed M f) (hz : Coil M z f) :
    ∀ h, winding M k (finer M k (asInt M f) (liftGrid M (fun e => mod3 (f e)))) h=6*z h := by
  intro h
  let F := asInt M f
  let out := finer M k F (liftGrid M (fun e => mod3 (f e)))
  let A := asInt M (samples M k out)
  rw [fine_circ_coarse]
  have ev : wind0 M A h=wind0 M F h := by
    have ep := finer_edges M k bd hc hz hk
    let x := corner M h.1
    let y := corner M h.2
    have X := corner_bound M h.1
    have Y := corner_bound M h.2
    unfold wind0 HSeg VSeg
    simp_rw [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hi := mem_range.mp hi
    have B (i j : Nat) (hi : i<M.d) (hj : j≤M.d) (h : strip M j) :
        fx M A i j=fx M F i j := by
      let v : Fin M.d := ⟨i,hi⟩
      let w : Fin (M.d+1) := ⟨j,Nat.lt_succ_of_le hj⟩
      exact (fx_at M A v w).trans ((sample_x M k out v w).trans (ep.1 i j hi hj (Or.inr h)))
    have C (i j : Nat) (hi : i≤M.d) (hj : j<M.d) (h : strip M i) :
        fy M A i j=fy M F i j := by
      let v : Fin M.d := ⟨j,hj⟩
      let w : Fin (M.d+1) := ⟨i,Nat.lt_succ_of_le hi⟩
      exact (fy_at M A v w).trans ((sample_y M k out v w).trans (ep.2 i j hj hi (Or.inr h)))
    change fx M A (x+i) y+fy M A (x+M.l) (y+i)-fx M A (x+i) (y+M.l)-fy M A x (y+i) =
      fx M F (x+i) y+fy M F (x+M.l) (y+i)-fx M F (x+i) (y+M.l)-fy M F x (y+i)
    rw [B _ _ (by omega) (by omega) (band_bottom M h.2),
      C _ _ X (by omega) (band_top M h.1),
      B _ _ (by omega) Y (band_top M h.2),C _ _ (by omega) (by omega) (band_bottom M h.1)]
  change -2*wind0 M A h=6*z h
  rw [ev,show wind0 M F h= -3*z h from hz h]
  ring

theorem backward {word : Nat→Bool} {z : Hole M→Int} (hk : 0<k) :
    Rec M word k z→Att M k word z := by
  rintro ⟨f,b,p,c,z'⟩
  exact ⟨_,finer_zero M k f hk,finer_proper M k b c z' hk,rim_back M k hk b p c z',coil_back M k hk b c z'⟩

end Readback

section Finish

variable (M : Mesh)

theorem delta_cast (f : Edge M→Nat) (t : Tile M) :
    delta M (fun e => (f e:ℚ)) t=((delta M (asInt M f) t : Int) : ℚ) := by
  unfold delta asInt
  push_cast
  rfl

theorem wind_cast (f : Edge M→Nat) (h : Hole M) :
    wind0 M (fun e => (f e:ℚ)) h=((wind0 M (asInt M f) h : Int) : ℚ) := by
  have i : ∀ a b, fx M (fun e => (f e:ℚ)) a b=(fx M (asInt M f) a b:Int) := by
    intro a b
    unfold fx asInt
    split <;> push_cast <;> rfl
  have j : ∀ a b, fy M (fun e => (f e:ℚ)) a b=(fy M (asInt M f) a b:Int) := by
    intro a b
    unfold fy asInt
    split <;> push_cast <;> rfl
  unfold wind0 HSeg VSeg
  push_cast
  simp only [i,j]

theorem tiles_iff (f : Edge M→Nat) :
    Closed M f ↔ ∀ t : Tile M, bal (gridGraph M) (fun e => (f e:ℚ)) (some (.inl t))=0 := by
  constructor
  · intro h t
    rw [face_tile,delta_cast]
    by_cases e : alive M t
    · have ht : delta M (asInt M f) t=0 := h t e
      rw [if_pos e,ht,Int.cast_zero]
    · rw [if_neg e]
  · intro h t ht
    have e := h t
    rw [face_tile,if_pos ht,delta_cast] at e
    exact_mod_cast e

theorem holes_iff (f : Edge M→Nat) (z : Hole M→Int) :
    Coil M z f ↔ ∀ h : Hole M, bal (gridGraph M) (fun e => (f e:ℚ)) (some (.inr h))=(-3:ℚ)*(z h:ℚ) := by
  constructor
  · intro u h
    rw [hole_net,wind_cast,show wind0 M (asInt M f) h= -3*z h from u h]
    push_cast
    rfl
  · intro u h
    have e := u h
    rw [hole_net,wind_cast] at e
    exact_mod_cast e

theorem sat_rim {n : Nat} {F f : Edge M→Nat} {word : Nat→Bool}
    (old : Pins M word n F) (new : ∀ e, F e=0 ∨ F e=n → f e=F e) :
    Pins M word n f := by
  intro e c h
  have a := old e c h
  have b : F e=0 ∨ F e=n := by
    cases c
    · exact Or.inl (by simpa using a)
    · exact Or.inr (by simpa using a)
  rw [new e b,a]

theorem split_rec (word : Nat→Bool) (k : Nat) (hk : 2*(M.s*M.s)-2≤k) (z : Hole M→Int) :
    Rec M word (k+3) z ↔ ∃ u v : Hole M→Int,
      Rec M word k u ∧ Rec M word 3 v ∧ ∀ i, z i=u i+v i := by
  let G := gridGraph M
  constructor
  · rintro ⟨f,bd,pin,hC,hZ⟩
    have pos : 0<M.s := by have := M.s0; omega
    let v₀ : Hole M := (⟨0,pos⟩,⟨0,pos⟩)
    let L := elsewhere M
    let C := freeFaces M v₀
    obtain ⟨x,xd,xe,xs,xr⟩ := max_rank G f bd L C (some (.inr v₀)) (faces_cover M v₀)
    have xp : Pins M word (k+3) x := sat_rim M pin xs
    have qb : Locked G L (baseDemands M word) (k+3) x := by
      intro v h
      rcases mem_union.mp h with h|h
      · have eq : v=none := mem_singleton.mp h
        subst v
        exact rim_bal M word (k+3) x xp
      · obtain ⟨t,_,rfl⟩ := mem_image.mp h
        change bal G (fun e => (x e:ℚ)) (some (.inl t))=(↑(k+3):ℚ)*0
        rw [xe, mul_zero]
        exact (tiles_iff M f).mp hC t
    have large : 2*(C.card+1)<k+3 := by
      have c : C.card=M.s*M.s-1 := free_count M v₀
      omega
    obtain ⟨g,gb,gl,gd⟩ := greedy G L (baseDemands M word) C.card (k+3) x xd qb xr large
    let F (e : Edge M) := x e-3*g e
    let T (e : Edge M) := 3*g e
    have tBound (e : Edge M) : T e≤3 := by
      unfold T
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 3 (gb e)
    have fBound (e : Edge M) : F e≤k := by have s := (gd e).2; simp only [Nat.add_sub_cancel] at s; exact s
    have join (e : Edge M) : F e+T e=x e := Nat.sub_add_cancel (gd e).1
    have wordT : Pins M word 3 T := by
      intro e c hc
      have p := xp e c hc
      have l := (gd e).1
      have u := (gd e).2
      have b := gb e
      change T e≤x e at l
      change F e≤k+3-3 at u
      have an := join e
      have h := tBound e
      cases c
      · change x e=0 at p
        change T e=0
        omega
      · change x e=(k+3)*1 at p
        change T e=3
        omega
    have wordF : Pins M word k F := by
      intro e c h
      have xh := xp e c h
      have th := wordT e c h
      have j := join e
      cases c
      · simp only [Bool.toNat_false,Nat.mul_zero] at xh th ⊢
        omega
      · simp only [Bool.toNat_true,Nat.mul_one] at xh th ⊢
        omega
    have tBal (v : Face M) :
        bal G (fun e => (T e:ℚ)) v=3*bal G (fun e => (g e:ℚ)) v := by
      simp only [T,Nat.cast_mul,Nat.cast_ofNat,bal_scale]
    have addBal (v : Face M) : bal G (fun e => (F e:ℚ)) v+bal G (fun e => (T e:ℚ)) v=
        bal G (fun e => (x e:ℚ)) v := by
      rw [←bal_add]
      have k (e : Edge M) : (F e:ℚ)+(T e:ℚ)=(x e:ℚ) := by exact_mod_cast join e
      simp_rw [k]
    have tClosed : Closed M T := (tiles_iff M T).mpr (fun t => by
      have ht : some (.inl t)∈L := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      have h := gl _ ht
      change bal G (fun e => (g e:ℚ)) (some (.inl t))=1*0 at h
      rw [tBal,h,mul_zero,mul_zero])
    have fClosed : Closed M F := (tiles_iff M F).mpr (fun t => by
      have bt := (tiles_iff M T).mp tClosed t
      have c := (tiles_iff M f).mp hC t
      have d := addBal (some (.inl t))
      rw [xe,bt,c,add_zero] at d
      exact d)
    have integ (h : Hole M) : ∃ v : Int, bal G (fun e => (g e:ℚ)) (some (.inr h))= -(v:ℚ) := by
      obtain ⟨a,b⟩ := bal_integer G g (some (.inr h))
      exact ⟨-a,by rw [b,Int.cast_neg,neg_neg]⟩
    choose v hv using integ
    let u (h : Hole M) := z h-v h
    have tCoil : Coil M v T := (holes_iff M T v).mpr (fun h => by
      rw [tBal,hv]
      ring)
    have fCoil : Coil M u F := (holes_iff M F u).mpr (fun h => by
      have s := addBal (some (.inr h))
      rw [xe,(holes_iff M f z).mp hZ h,(holes_iff M T v).mp tCoil h] at s
      unfold u
      push_cast
      linarith)
    exact ⟨u,v,⟨F,fBound,wordF,fClosed,fCoil⟩,⟨T,tBound,wordT,tClosed,tCoil⟩,fun h => by dsimp [u]; omega⟩
  · rintro ⟨u,v,⟨f,fb,fp,fc,fh⟩,⟨g,gb,gp,gc,gh⟩,hZ⟩
    let x (e : Edge M) := f e+g e
    have b (v : Face M) : bal G (fun e => (x e:ℚ)) v=
        bal G (fun e => (f e:ℚ)) v+bal G (fun e => (g e:ℚ)) v := by
      simp only [x,Nat.cast_add,bal_add]
    refine ⟨x,fun e => Nat.add_le_add (fb e) (gb e),?_,?_,?_⟩
    · intro e c h
      unfold x
      rw [fp e c h,gp e c h,Nat.add_mul]
    · apply (tiles_iff M x).mpr
      intro t
      rw [b,(tiles_iff M f).mp fc t,(tiles_iff M g).mp gc t,add_zero]
    · apply (holes_iff M x z).mpr
      intro h
      rw [b,(holes_iff M f u).mp fh h,(holes_iff M g v).mp gh h,hZ h,Int.cast_add,mul_add]

theorem main (word : Nat→Bool) (k : Nat) (hk : 2*(M.s*M.s)-2≤k) (z : Hole M→Int) :
    Att M (k+3) word z ↔ ∃ u v : Hole M→Int,
      Att M k word u ∧ Att M 3 word v ∧ ∀ i, z i=u i+v i := by
  have hk' : 0<k := by
    have h := Nat.mul_le_mul M.s0 M.s0
    omega
  have eq (i : Nat) (h : 0 < i) (z : Hole M→Int) : Att M i word z ↔ Rec M word i z :=
    ⟨forward M i h,backward M i h⟩
  simp only [eq (k+3) (by omega),eq k hk',eq 3 (by decide)]
  exact split_rec M word k hk z

end Finish

end

end PEqualNP.Outside.L_lib_2233_aux

theorem PEqualNP.Outside.L_lib_2233 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let d := s*(b+l)+b
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  ∀ word : Nat → Bool,
    let sign := fun i => if word i then (1 : Int) else -1
    let attainable := fun (k : Nat) (w : F → Int) =>
      let B := k*b
      let L := k*l
      let p := B+L
      let D := k*d
      let mesh := fun (x y : Nat) => x % p ≤ B ∨ y % p ≤ B
      ∃ f : C, (f 0 0).val = 0 ∧
        (∀ x ≤ D, ∀ y ≤ D, mesh x y →
          (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
          (y < D → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
        (∀ i < D,
          step (f i 0) (f (i+1) 0) = sign (i/k) ∧
          step (f D i) (f D (i+1)) = sign (d+i/k) ∧
          step (f (D-i) D) (f (D-(i+1)) D) = sign (2*d+i/k) ∧
          step (f 0 (D-i)) (f 0 (D-(i+1))) = sign (3*d+i/k)) ∧
        ∀ q : F,
          let x := q.1.val*p+B
          let y := q.2.val*p+B
          (∑ i ∈ Finset.range L,
            (step (f (x+i) y) (f (x+i+1) y) + step (f (x+L) (y+i)) (f (x+L) (y+i+1)) -
            step (f (x+i) (y+L)) (f (x+i+1) (y+L)) - step (f x (y+i)) (f x (y+i+1)))) = 6*w q
    ∀ k : Nat, 2*(s*s)-2 ≤ k → ∀ z : F → Int,
      attainable (k+3) z ↔ ∃ u v : F → Int,
        attainable k u ∧ attainable 3 v ∧ ∀ i, z i = u i + v i := by
  intro s b l hs hb hl F C d step word sign attainable k hk z
  let M : PEqualNP.Outside.L_lib_2233_aux.Mesh := ⟨s,b,l,hs,hb,hl⟩
  have st (a b : Fin 3) : step a b=PEqualNP.Outside.L_lib_2233_aux.spin a b := by
    unfold step PEqualNP.Outside.L_lib_2233_aux.spin
    by_cases h : (a.val+1) % 3=b.val
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
  have sg (i : Nat) : sign i=PEqualNP.Outside.L_lib_2233_aux.sign word i := by
    unfold sign PEqualNP.Outside.L_lib_2233_aux.sign
    by_cases h : word i=true
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
  have H (n : Nat) (w : F→Int) : attainable n w ↔ PEqualNP.Outside.L_lib_2233_aux.Att M n word w := by
    unfold PEqualNP.Outside.L_lib_2233_aux.Att attainable
    simp only [st,sg]
    apply exists_congr
    intro c
    apply and_congr
    · exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    apply and_congr
    · unfold PEqualNP.Outside.L_lib_2233_aux.Proper PEqualNP.Outside.L_lib_2233_aux.onMesh
        PEqualNP.Outside.L_lib_2233_aux.fineBand
      have period : n*b+n*l=n*M.period := by change _=n*(b+l); ring
      rw [period]
      constructor
      · intro h x y hc
        obtain ⟨a,g,b⟩ := hc
        obtain ⟨p,q⟩ := h x a y g b
        exact ⟨fun h => p (Nat.lt_of_succ_le h.1) h.2.2,fun h => q (Nat.lt_of_succ_le h.2.1) h.2.2⟩
      · intro h x hx y hy t
        obtain ⟨p,q⟩ := h x y ⟨hx,hy,t⟩
        exact ⟨fun a b => p ⟨Nat.succ_le_of_lt a,hy,b⟩,fun a b => q ⟨hx,Nat.succ_le_of_lt a,b⟩⟩
    apply and_congr
    · rfl
    · apply forall_congr'
      intro h
      have A (q : Fin s) : q.val*(n*b+n*l)+n*b=n*PEqualNP.Outside.L_lib_2233_aux.corner M q := by
        change _=n*(q.val*(b+l)+b)
        ring
      rw [A,A]
      rfl
  simp only [H]
  exact PEqualNP.Outside.L_lib_2233_aux.main M word k hk z
