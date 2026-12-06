import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1797_aux

open scoped Classical

abbrev Ternary := ZMod 3
abbrev Cyclo := QuadraticAlgebra ℤ (-1) (-1)
abbrev Mode (α : Type) := α → Ternary

def character (x : Ternary) : Cyclo :=
  if x=0 then ⟨1,0⟩ else if x=1 then ⟨0,1⟩ else ⟨-1,-1⟩

def sign3 (b : Bool) : Ternary := if b then 1 else -1

def signSum (x : Ternary) : ℤ := if x=0 then 2 else -1

theorem char_zero : character 0=1 := by decide

theorem char_add (x y : Ternary) : character (x+y)=character x*character y := by
  fin_cases x <;> fin_cases y <;> decide

theorem char_sum {α : Type} (s : Finset α) (a : α→Ternary) :
    character (∑ v∈s, a v) = ∏ v∈s, character (a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [char_zero]
  | @insert a s ha ih => simp [ha,ih,char_add]

theorem char_choices {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (f : α→β→Ternary) :
    (∑ s : α→β, character (∑ i, f i (s i))) = ∏ i, ∑ a, character (f i a) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  exact fun s _ => char_sum _ _

theorem char_sign (x : Ternary) :
    (∑ b : Bool, character (sign3 b*x)) = (signSum x : Cyclo) := by
  fin_cases x <;> decide

theorem char_sign_neg (x : Ternary) :
    (∑ b : Bool, character (-(sign3 b*x))) = (signSum x : Cyclo) := by
  fin_cases x <;> decide

theorem char_all (x : Ternary) :
    (∑ a : Ternary, character (a*x)) = if x=0 then 3 else 0 := by
  fin_cases x <;> decide

def dot {α : Type} [Fintype α] (a b : Mode α) : Ternary := ∑ i, a i*b i

theorem dot_comm {α : Type} [Fintype α] (a b : Mode α) : dot a b=dot b a := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dot_sub_left {α : Type} [Fintype α] (a b c : Mode α) :
    dot (a-b) c = dot a c-dot b c := by
  simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem dot_sub_right {α : Type} [Fintype α] (a b c : Mode α) :
    dot a (b-c) = dot a b-dot a c := by
  simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem ortho {α : Type} [Fintype α] (b : Mode α) :
    (∑ a : Mode α, character (dot a b)) =
      if b=0 then (3 : Cyclo)^Fintype.card α else 0 := by
  classical
  unfold dot
  rw [char_choices (fun v a => a*b v)]
  simp_rw [char_all]
  by_cases hb : b=0
  · simp [hb]
  · obtain ⟨v,hv⟩ := Function.ne_iff.mp hb
    simp only [Pi.zero_apply] at hv
    rw [if_neg hb]
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [hv]

noncomputable def synth {α : Type} [Fintype α] (p : Mode α→ℤ) (b : Mode α) : Cyclo :=
  ∑ a, (p a : Cyclo)*character (-(dot a b))

theorem inverse {α : Type} [Fintype α] (p : Mode α→ℤ) (a : Mode α) :
    (∑ b, synth p b * character (dot a b)) = (3 : Cyclo)^Fintype.card α*(p a : Cyclo) := by
  classical
  unfold synth
  simp only [Finset.sum_mul,mul_assoc,←char_add,←sub_eq_neg_add,←dot_sub_left]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum]
  simp_rw [dot_comm (a-_),ortho,sub_eq_zero]
  rw [Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro b _ h
    simp [h.symm]
  · simp

theorem cast_dvd (a b : ℤ) : ((a : Cyclo) ∣ (b : Cyclo)) ↔ a∣b := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c.re,by simpa using congrArg QuadraticAlgebra.re h⟩
  · rintro ⟨c,h⟩
    exact ⟨(c : Cyclo), by exact_mod_cast h⟩

theorem transfer {α : Type} [Fintype α] (t : ℕ) (p δ : Mode α→ℤ)
    (h : ∀ b, synth p b = (δ b : Cyclo)) :
    (∀ b, (2 : ℤ)^t ∣ δ b) ↔ ∀ a, (2 : ℤ)^t ∣ p a := by
  classical
  constructor
  · intro hb a
    have hsum : Int.cast ((2 : ℤ)^t) ∣ ∑ b, synth p b * character (dot a b) := by
      apply Finset.dvd_sum
      intro b _
      rw [h]
      exact dvd_mul_of_dvd_left ((cast_dvd ..).mpr (hb b)) _
    rw [inverse] at hsum
    have hsum' : (2 : ℤ)^t ∣ (3 : ℤ)^Fintype.card α * p a := (cast_dvd ..).mp
      (by simpa only [Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using hsum)
    have hc : IsCoprime (2 : ℤ) 3 := ⟨-1,1,by decide⟩
    have hpow : IsCoprime ((2 : ℤ)^t) ((3 : ℤ)^Fintype.card α) := hc.pow_left.pow_right
    exact hpow.dvd_of_dvd_mul_left hsum'
  · intro ha b
    apply (cast_dvd ..).mp
    rw [←h, synth]
    apply Finset.dvd_sum
    intro a _
    exact dvd_mul_of_dvd_left ((cast_dvd ..).mpr (ha a)) _

def edgeFrequency {α ε : Type} [Fintype α] (g : ε→Mode α) (a : Mode α) (e : ε) : Ternary :=
  dot a (g e)

def output {α ε : Type} [Fintype ε] (g : ε→Mode α) (s : ε→Bool) : Mode α :=
  fun i => ∑ e, sign3 (s e)*g e i

noncomputable def mass {α ε : Type} [Fintype ε] (g : ε→Mode α) (b : Mode α) : ℕ :=
  (Finset.univ.filter (fun s : ε→Bool => output g s=b)).card

noncomputable def spectrum {α ε : Type} [Fintype α] [Fintype ε] (g : ε→Mode α) (a : Mode α) : ℤ :=
  ∏ e, signSum (edgeFrequency g a e)

theorem dot_output {α ε : Type} [Fintype α] [Fintype ε] (g : ε→Mode α) (s : ε→Bool) (a : Mode α) :
    dot a (output g s) = ∑ e, sign3 (s e)*edgeFrequency g a e := by
  simp only [dot,output,edgeFrequency,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  exact fun i _ => mul_left_comm _ _ _

theorem char_spectrum {α ε : Type} [Fintype α] [Fintype ε] (g : ε→Mode α) (a : Mode α) :
    (∑ s : ε→Bool, character (dot a (output g s))) = (spectrum g a : Cyclo) := by
  simp only [dot_output, spectrum,Int.cast_prod]
  rw [char_choices (fun e b => sign3 b*edgeFrequency g a e)]
  simp_rw [char_sign]

theorem synth_mass {α ε : Type} [Fintype α] [Fintype ε] (g : ε→Mode α) (b : Mode α) :
    synth (spectrum g) b = ((3 : ℤ)^Fintype.card α*(mass g b : ℤ) : Cyclo) := by
  classical
  unfold synth
  simp only [←char_spectrum,Finset.sum_mul,←char_add,←sub_eq_add_neg,←dot_sub_right]
  rw [Finset.sum_comm]
  simp_rw [ortho,sub_eq_zero]
  rw [←Finset.sum_filter]
  simp [mass,mul_comm]
  congr! 3
  ext s
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem synth_sub {α : Type} [Fintype α] (p q : Mode α→ℤ) (b : Mode α) :
    synth (fun a => p a-q a) b = synth p b-synth q b := by
  simp only [synth,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem spectrum_count {α ε : Type} [Fintype α] [Fintype ε] (g : ε→Mode α) (a : Mode α) :
    spectrum g a = (2 : ℤ)^((Finset.univ.filter (fun e => edgeFrequency g a e=0)).card) *
      (-1 : ℤ)^((Finset.univ.filter (fun e => edgeFrequency g a e≠0)).card) := by
  unfold spectrum signSum
  classical
  rw [Finset.prod_ite]
  simp

theorem if_dvd_spectrum {α ε : Type} [Fintype α] [Fintype ε] (g : ε→Mode α) (a : Mode α) (t : ℕ) :
    (2 : ℤ)^t ∣ spectrum g a ↔ t ≤ (Finset.univ.filter (fun e => edgeFrequency g a e=0)).card := by
  rw [spectrum_count]
  rw [←Int.natAbs_dvd_natAbs]
  have h : (2 : ℤ).natAbs=2 := rfl
  simp only [Int.natAbs_mul,Int.natAbs_pow,h,Int.natAbs_neg,Int.natAbs_one,one_pow,mul_one]
  exact Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))

theorem mass_card {α ε : Type} [Fintype ε] (g : ε→Mode α) (b : Mode α) :
    Fintype.card {s : ε→Bool // output g s=b} = mass g b := by
  apply Fintype.card_of_subtype
  intro x
  simp

theorem output_restrict {α ε : Type} [Fintype ε] (g : ε→Mode α) (p : ε→Prop)
    (h : ∀ e, ¬p e → g e=0) (s : ε→Bool) :
    output g s = output (fun e : {e // p e} => g e.val) (fun e => s e.val) := by
  classical
  funext v
  simp only [output]
  let A := Finset.univ.filter p
  have hA (e : ε) : e∈A ↔ p e := by simp [A]
  rw [←Finset.sum_subtype A hA (fun e => sign3 (s e)*g e v)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  simp [h e (fun hp => he ((hA e).mpr hp))]

theorem mass_split {α ε : Type} [Fintype ε] (g : ε→Mode α) (p : ε→Prop)
    (h : ∀ e, ¬p e → g e=0) (b : Mode α) :
    mass g b =
      mass (fun e : {e // p e} => g e.val) b * 2^(Fintype.card {e // ¬p e}) := by
  classical
  let E : {s : ε→Bool // output g s=b} ≃
      {s : {e // p e}→Bool // output (fun e : {e // p e} => g e.val) s=b} × ({e // ¬p e}→Bool) :=
    { toFun := fun s => (⟨fun e => s.val e.val,(output_restrict g p h s.val).symm.trans s.property⟩,
        fun e => s.val e.val)
      invFun := fun x =>
        let s : ε→Bool := fun e => if hp : p e then x.1.val ⟨e,hp⟩ else x.2 ⟨e,hp⟩
        ⟨s,(output_restrict g p h s).trans (by
          have he : (fun e : {e // p e} => s e.val)=x.1.val := funext (fun e => by simp [s,e.property])
          rw [he]
          exact x.1.property)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext e
        change (if hp : p e then x.val e else x.val e)=x.val e
        split <;> rfl
      right_inv := by
        intro x
        apply Prod.ext
        · apply Subtype.ext
          funext e
          change (if hp : p e.val then x.1.val ⟨e.val,hp⟩ else x.2 ⟨e.val,hp⟩)=x.1.val e
          simp [e.property]
        · funext e
          change (if hp : p e.val then x.1.val ⟨e.val,hp⟩ else x.2 ⟨e.val,hp⟩)=x.2 e
          simp [e.property] }
  have he := Fintype.card_congr E
  rw [Fintype.card_prod,mass_card g b,Fintype.card_fun,Fintype.card_bool] at he
  rw [he]
  apply congrArg (fun u : ℕ => u * 2^(Fintype.card {e : ε // ¬p e}))
  unfold mass
  apply Fintype.card_of_subtype
  intro s
  simp

abbrev Visible {n : ℕ} (P : Finset (Fin n)) := {v : Fin n // v∈P}

def muted {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (e : Fin m) : Prop :=
  l e∉P ∧ r e∉P

abbrev Edges {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) :=
  {e : Fin m // ¬muted l r P e}

noncomputable def muteCount {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (muted l r P)).card

theorem muted_card {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) :
    Fintype.card {e : Fin m // muted l r P e} = muteCount l r P := by
  apply Fintype.card_of_subtype
  intro e
  simp

theorem kept_card {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) :
    Fintype.card (Edges l r P) = m-muteCount l r P := by
  rw [Fintype.card_subtype_compl,muted_card,Fintype.card_fin]

def endpointVec {n : ℕ} (P : Finset (Fin n)) (x : Fin n) (v : Visible P) : Ternary :=
  if x=v.val then 1 else 0

def edgeVec {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (e : Fin m) : Mode (Visible P) :=
  endpointVec P (l e)-endpointVec P (r e)

abbrev keptVec {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (e : Edges l r P) :
    Mode (Visible P) := edgeVec l r P e.val

theorem edge_mute {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (e : Fin m)
    (h : muted l r P e) : edgeVec l r P e=0 := by
  funext v
  have hl : l e≠v.val := fun he => h.1 (he.symm ▸ v.property)
  have hr : r e≠v.val := fun he => h.2 (he.symm ▸ v.property)
  simp [edgeVec,endpointVec,hl,hr]

theorem dot_endpoint {n : ℕ} (P : Finset (Fin n)) (a : Mode (Visible P)) (v : Fin n) :
    dot a (endpointVec P v) = if h : v∈P then a ⟨v,h⟩ else 0 := by
  classical
  by_cases hv : v∈P
  · rw [dif_pos hv]
    unfold dot
    rw [Finset.sum_eq_single (⟨v,hv⟩ : Visible P)]
    · simp [endpointVec]
    · intro u _ hu
      have hne : v≠u.val := fun he => hu (Subtype.ext he.symm)
      simp [endpointVec,hne]
    · simp
  · rw [dif_neg hv]
    apply Finset.sum_eq_zero
    intro u _
    have hne : v≠u.val := fun he => hv (he.symm ▸ u.property)
    simp [endpointVec,hne]

theorem edge_frequency {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (a : Mode (Visible P)) (e : Fin m) :
    edgeFrequency (edgeVec l r P) a e =
      (if h : l e∈P then a ⟨l e,h⟩ else 0)-(if h : r e∈P then a ⟨r e,h⟩ else 0) := by
  simp only [edgeFrequency,edgeVec,dot_sub_right,dot_endpoint]

theorem kept_frequency {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (a : Mode (Visible P)) (e : Edges l r P) :
    edgeFrequency (keptVec l r P) a e =
      (if h : l e.val∈P then a ⟨l e.val,h⟩ else 0)-(if h : r e.val∈P then a ⟨r e.val,h⟩ else 0) :=
  edge_frequency l r P a e.val

theorem mass_normalize {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (b : Mode (Visible P)) :
    mass (edgeVec l r P) b / 2^(muteCount l r P) = mass (keptVec l r P) b := by
  classical
  have he := mass_split (edgeVec l r P) (fun e => ¬muted l r P e)
    (fun e h => edge_mute l r P e (not_not.mp h)) b
  have hc : Fintype.card {e : Fin m // ¬¬muted l r P e} = muteCount l r P :=
    (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => not_not))).trans (muted_card l r P)
  have hE : mass (edgeVec l r P) b=mass (keptVec l r P) b*2^(muteCount l r P) := by
    rw [←hc]
    convert he using 4 <;> apply Subsingleton.elim
  rw [hE,Nat.mul_div_cancel _ (by positivity)]

def Adj {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (v w : Visible P) : Prop :=
  ∃ e, (l e=v.val ∧ r e=w.val) ∨ (r e=v.val ∧ l e=w.val)

def Conn {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) :=
  Relation.ReflTransGen (Adj l r P)

def Bip {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (side : Fin n→Bool) : Prop :=
  ∀ e, l e∈P → r e∈P → side (l e)≠side (r e)

theorem conn_symm {n m : ℕ} {l r : Fin m→Fin n} {P : Finset (Fin n)}
    {v w : Visible P} (h : Conn l r P v w) : Conn l r P w v := by
  induction h with
  | refl => exact .refl
  | @tail b c h₀ h₁ ih =>
    have he : Adj l r P c b := by
      obtain ⟨e,he|he⟩ := h₁
      · exact ⟨e,Or.inr ⟨he.2,he.1⟩⟩
      · exact ⟨e,Or.inl ⟨he.2,he.1⟩⟩
    exact (Relation.ReflTransGen.single he).trans ih

noncomputable def component {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (v : Visible P) :
    Finset (Visible P) := Finset.univ.filter (Conn l r P v)

theorem mem_component {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (v w : Visible P) :
    w∈component l r P v ↔ Conn l r P v w := by simp [component]

noncomputable def root {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (v : Visible P) :
    Visible P := (component l r P v).min' ⟨v,(mem_component ..).mpr .refl⟩

theorem root_conn {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (v : Visible P) :
    Conn l r P v (root l r P v) :=
  (mem_component ..).mp (Finset.min'_mem ..)

theorem root_le {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (v w : Visible P) (h : Conn l r P v w) : root l r P v ≤ w :=
  Finset.min'_le _ w ((mem_component ..).mpr h)

theorem root_same {n m : ℕ} {l r : Fin m→Fin n} {P : Finset (Fin n)}
    {v w : Visible P} (h : Conn l r P v w) : root l r P v=root l r P w :=
  le_antisymm (root_le _ _ _ _ _ (h.trans (root_conn _ _ _ _)))
    (root_le _ _ _ _ _ ((conn_symm h).trans (root_conn _ _ _ _)))

noncomputable def reps {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) : Finset (Visible P) :=
  Finset.univ.filter (fun v => ∀ w, Conn l r P v w → v.val.val≤w.val.val)

theorem mem_reps {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (v : Visible P) :
    v∈reps l r P ↔ ∀ w, Conn l r P v w → v.val.val≤w.val.val := by simp [reps]

noncomputable def rootRep {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (v : Visible P) :
    ↥(reps l r P) :=
  ⟨root l r P v,(mem_reps ..).mpr (fun w hw => root_le l r P v w ((root_conn ..).trans hw))⟩

theorem root_rep_self {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (v : ↥(reps l r P)) :
    rootRep l r P v.val=v := by
  apply Subtype.ext
  exact le_antisymm (root_le l r P v.val v.val .refl)
    ((mem_reps ..).mp v.property _ (root_conn ..))

theorem root_fiber {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (v : Visible P) (w : ↥(reps l r P)) :
    rootRep l r P v=w ↔ Conn l r P w.val v := by
  constructor
  · intro h
    have hr := conn_symm (root_conn l r P v)
    change Conn l r P (rootRep l r P v).val v at hr
    rwa [h] at hr
  · intro h
    rw [←root_rep_self l r P w]
    apply Subtype.ext
    exact root_same (conn_symm h)

def orient (b : Bool) (x : Ternary) : Ternary := if b then -x else x

theorem orient_invol (b : Bool) (x : Ternary) : orient b (orient b x)=x := by
  cases b <;> simp [orient]

theorem orient_ne (b : Bool) (x : Ternary) : orient b x≠0 ↔ x≠0 := by
  cases b <;> simp [orient]

theorem sign_ne (b : Bool) : sign3 b≠0 := by cases b <;> decide

theorem sign_inj : Function.Injective sign3 := by
  intro b c
  cases b <;> cases c <;> decide

theorem sign_decode (x : Ternary) : x≠0 → sign3 (decide (x=1))=x := by
  fin_cases x
  · intro h
    exact (h rfl).elim
  · intro _
    change sign3 (decide ((1 : Ternary)=1))=1
    simp [sign3]
  · intro _
    change sign3 (decide ((2 : Ternary)=1))=2
    have h : (2 : Ternary)≠1 := by
      intro hh
      have he := congrArg ZMod.val hh
      change (2 : ℕ)=1 at he
      cases he
    simp [sign3,h] <;> rfl

theorem orient_mul (b : Bool) (x y : Ternary) : orient b x*y=x*orient b y := by
  cases b <;> simp [orient]

theorem align (b c : Bool) (x y : Ternary) :
    b≠c → x≠0 → y≠0 → x≠y → orient b x=orient c y := by
  cases b <;> cases c <;> fin_cases x <;> fin_cases y <;>
    intro h₀ h₁ h₂ h₃ <;> first
    | exact (h₀ rfl).elim
    | exact (h₁ rfl).elim
    | exact (h₂ rfl).elim
    | exact (h₃ rfl).elim
    | decide

theorem differ (b c : Bool) (x : Ternary) :
    b≠c → x≠0 → orient b x≠orient c x := by
  cases b <;> cases c <;> fin_cases x <;> intro hb hx <;> first
  | exact (hb rfl).elim
  | exact (hx rfl).elim
  | decide

theorem flip_eq (b c h k : Bool) :
    b≠c → (orient b (sign3 h)=orient c (sign3 k) ↔ h≠k) := by
  cases b <;> cases c <;> cases h <;> cases k <;> intro hh <;> first
  | exact (hh rfl).elim
  | decide

def Good {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (a : Mode (Visible P)) :=
  (∀ v, a v≠0) ∧ ∀ e (hl : l e∈P) (hr : r e∈P), a ⟨l e,hl⟩≠a ⟨r e,hr⟩

theorem adjusted_conn {n m : ℕ} {l r : Fin m→Fin n} {P : Finset (Fin n)}
    {side : Fin n→Bool} (hB : Bip l r P side) {a : Mode (Visible P)} (ha : Good l r P a)
    {v w : Visible P} (h : Conn l r P v w) :
    orient (side v.val) (a v) = orient (side w.val) (a w) := by
  have hadj (u v : Visible P) (hu : Adj l r P u v) :
      orient (side u.val) (a u)=orient (side v.val) (a v) := by
    obtain ⟨e,he|he⟩ := hu
    · have hl : l e∈P := he.1.symm ▸ u.property
      have hr : r e∈P := he.2.symm ▸ v.property
      have hu : (⟨l e,hl⟩ : Visible P)=u := Subtype.ext he.1
      have hv : (⟨r e,hr⟩ : Visible P)=v := Subtype.ext he.2
      exact align _ _ _ _ (by simpa [he.1,he.2] using hB e hl hr) (ha.1 _) (ha.1 _)
        (by simpa [hu,hv] using ha.2 e hl hr)
    · have hl : l e∈P := he.2.symm ▸ v.property
      have hr : r e∈P := he.1.symm ▸ u.property
      have hu : (⟨r e,hr⟩ : Visible P)=u := Subtype.ext he.1
      have hv : (⟨l e,hl⟩ : Visible P)=v := Subtype.ext he.2
      symm
      exact align _ _ _ _ (by simpa [he.1,he.2] using hB e hl hr) (ha.1 _) (ha.1 _)
        (by simpa [hu,hv] using ha.2 e hl hr)
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (hadj _ _ he)

noncomputable def expand {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (side : Fin n→Bool) (x : ↥(reps l r P)→Bool) : Mode (Visible P) :=
  fun v => orient (side v.val) (sign3 (x (rootRep l r P v)))

theorem expand_good {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (side : Fin n→Bool) (hb : Bip l r P side) (x : ↥(reps l r P)→Bool) :
    Good l r P (expand l r P side x) := by
  refine ⟨fun v => (orient_ne ..).mpr (sign_ne _),?_⟩
  intro e hl hr
  have he : Conn l r P ⟨l e,hl⟩ ⟨r e,hr⟩ :=
    Relation.ReflTransGen.single ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  have hh : rootRep l r P ⟨l e,hl⟩=rootRep l r P ⟨r e,hr⟩ := Subtype.ext (root_same he)
  unfold expand
  rw [hh]
  exact differ _ _ _ (hb e hl hr) (sign_ne _)

noncomputable def expand_equiv {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (side : Fin n→Bool) (hb : Bip l r P side) :
    (↥(reps l r P)→Bool) ≃ {a : Mode (Visible P) // Good l r P a} :=
  Equiv.ofBijective (fun x => ⟨expand l r P side x,expand_good l r P side hb x⟩) (by
    constructor
    · intro x y hxy
      funext v
      have h := congrFun (congrArg Subtype.val hxy) v.val
      change expand l r P side x v.val=expand l r P side y v.val at h
      unfold expand at h
      rw [root_rep_self] at h
      apply sign_inj
      simpa only [orient_invol] using congrArg (orient (side v.val.val)) h
    · intro a
      let x (v : ↥(reps l r P)) := decide (orient (side v.val.val) (a.val v.val)=1)
      refine ⟨x,Subtype.ext (funext (fun v => ?_))⟩
      have h := adjusted_conn hb a.property (root_conn l r P v)
      have hne := (orient_ne (side (root l r P v).val) (a.val (root l r P v))).mpr (a.property.1 _)
      change orient (side v.val) (sign3 (x (rootRep l r P v)))=a.val v
      change orient (side v.val) (sign3 (decide (orient (side (root l r P v).val) (a.val (root l r P v))=1)))=a.val v
      rw [sign_decode _ hne,←h,orient_invol])

noncomputable def altSum {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (side : Fin n→Bool) (b : Mode (Visible P)) (v : Visible P) : Ternary :=
  ∑ w∈component l r P v, orient (side w.val) (b w)

theorem dot_expand {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (side : Fin n→Bool) (x : ↥(reps l r P)→Bool) (b : Mode (Visible P)) :
    dot (expand l r P side x) b =
      ∑ v : ↥(reps l r P), sign3 (x v)*altSum l r P side b v.val := by
  classical
  unfold dot
  rw [←Finset.sum_fiberwise Finset.univ (rootRep l r P) (fun w => expand l r P side x w*b w)]
  apply Finset.sum_congr rfl
  intro v _
  have hF : Finset.univ.filter (fun w => rootRep l r P w=v)=component l r P v.val := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_component,root_fiber]
  unfold altSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr hF
  intro w hw
  have hw' := (root_fiber l r P w v).mpr ((mem_component l r P v.val w).mp hw)
  rw [expand,hw',orient_mul]

noncomputable def baseline {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (a : Mode (Visible P)) : ℤ :=
  if Good l r P a then (-1 : ℤ)^Fintype.card (Edges l r P) else 0

noncomputable def phaseValue {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (side : Fin n→Bool) (b : Mode (Visible P)) : ℤ :=
  (-1 : ℤ)^Fintype.card (Edges l r P) *
    ∏ v∈reps l r P, signSum (altSum l r P side b v)

theorem synth_phase {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (side : Fin n→Bool) (hb : Bip l r P side) (b : Mode (Visible P)) :
    synth (baseline l r P) b=(phaseValue l r P side b : Cyclo) := by
  classical
  let p : Cyclo := ((-1 : ℤ)^Fintype.card (Edges l r P) : Cyclo)
  let A := Finset.univ.filter (Good l r P)
  have hA (a : Mode (Visible P)) : a∈A ↔ Good l r P a := by simp [A]
  have hsel : synth (baseline l r P) b =
      ∑ a : {a : Mode (Visible P) // Good l r P a}, p * character (-dot a.val b) := by
    rw [←Finset.sum_subtype A hA (fun a => p * character (-dot a b))]
    unfold synth baseline
    rw [Finset.sum_filter]
    apply Finset.sum_congr (by ext a; simp only [Finset.mem_univ])
    intro a _
    by_cases h : Good l r P a <;> simp [h,p]
  rw [hsel]
  have he := Fintype.sum_equiv (expand_equiv l r P side hb)
    (fun x => p * character (-dot (expand l r P side x) b))
    (fun a => p * character (-dot a.val b)) (fun _ => rfl)
  rw [←he,←Finset.mul_sum]
  simp_rw [dot_expand,←Finset.sum_neg_distrib]
  rw [char_choices (fun (v : ↥(reps l r P)) (x : Bool) => -(sign3 x*altSum l r P side b v.val))]
  simp_rw [char_sign_neg]
  simp only [phaseValue,Int.cast_mul,Int.cast_prod]
  rw [Finset.prod_coe_sort (reps l r P) (fun v => (signSum (altSum l r P side b v) : Cyclo))] <;>
    simp only [p,Int.cast_pow]

noncomputable def extSet {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (v : Visible P) :
    Finset (Fin m) :=
  Finset.univ.filter (fun e => (l e=v.val ∧ r e∉P) ∨ (r e=v.val ∧ l e∉P))

noncomputable def cutSet {n m : ℕ} (l r : Fin m→Fin n) (P S : Finset (Fin n)) :
    Finset (Fin m) :=
  Finset.univ.filter (fun e => l e∈P ∧ r e∈P ∧ (decide (l e∈S) ≠ decide (r e∈S)))

noncomputable def defects {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (a : Mode (Visible P)) : Finset (Fin m) :=
  Finset.univ.filter (fun e => ¬muted l r P e ∧ edgeFrequency (edgeVec l r P) a e=0)

theorem filter_restrict_card {ε : Type} [Fintype ε] (p q : ε→Prop) [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter (fun e : {e // p e} => q e.val)).card =
      (Finset.univ.filter (fun e => p e ∧ q e)).card := by
  classical
  let E : {e : {e // p e} // q e.val} ≃ {e // p e ∧ q e} :=
    { toFun := fun e => ⟨e.val.val,e.val.property,e.property⟩
      invFun := fun e => ⟨⟨e.val,e.property.1⟩,e.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr E
  have h₀ : Fintype.card {e : {e // p e} // q e.val} =
      (Finset.univ.filter (fun e : {e // p e} => q e.val)).card :=
    Fintype.card_of_subtype _ (by simp)
  have h₁ : Fintype.card {e // p e ∧ q e} =
      (Finset.univ.filter (fun e => p e ∧ q e)).card := Fintype.card_of_subtype _ (by simp)
  exact h₀.symm.trans (h.trans h₁)

theorem spectrum_divisibility {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (t : ℕ) (a : Mode (Visible P)) :
    (2 : ℤ)^t ∣ spectrum (keptVec l r P) a ↔ t ≤ (defects l r P a).card := by
  rw [if_dvd_spectrum]
  change t ≤ (Finset.univ.filter (fun e : Edges l r P => edgeFrequency (edgeVec l r P) a e.val=0)).card ↔ _
  rw [filter_restrict_card (fun e => ¬muted l r P e)
    (fun e => edgeFrequency (edgeVec l r P) a e=0),defects]

theorem no_good_defect {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (a : Mode (Visible P)) (ha : Good l r P a) (e : Fin m) (he : ¬muted l r P e) :
    edgeFrequency (edgeVec l r P) a e≠0 := by
  rw [edge_frequency]
  by_cases hl : l e∈P <;> by_cases hr : r e∈P
  · simpa [hl,hr,sub_eq_zero] using ha.2 e hl hr
  · simpa [hl,hr] using ha.1 ⟨l e,hl⟩
  · simpa [hl,hr] using ha.1 ⟨r e,hr⟩
  · exact (he ⟨hl,hr⟩).elim

theorem good_spectrum {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (a : Mode (Visible P)) (ha : Good l r P a) :
    spectrum (keptVec l r P) a=baseline l r P a := by
  unfold spectrum baseline
  rw [if_pos ha]
  have h (e : Edges l r P) : signSum (edgeFrequency (keptVec l r P) a e)=-1 :=
    if_neg (no_good_defect l r P a ha e.val e.property)
  simp_rw [h]
  simp

theorem zeros_get_ext {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (a : Mode (Visible P)) (v : Visible P) (hv : a v=0) :
    extSet l r P v⊆defects l r P a := by
  intro e he
  rcases (Finset.mem_filter.mp he).2 with ⟨hL,hR⟩|⟨hR,hL⟩
  · have hl : l e∈P := hL.symm ▸ v.property
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => h.1 hl,?_⟩
    have he : (⟨l e,hl⟩ : Visible P)=v := Subtype.ext hL
    simp [edge_frequency,hl,hR,he,hv]
  · have hr : r e∈P := hR.symm ▸ v.property
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => h.2 hr,?_⟩
    have he : (⟨r e,hr⟩ : Visible P)=v := Subtype.ext hR
    simp [edge_frequency,hL,hr,he,hv]

def maskMode {n : ℕ} (P S : Finset (Fin n)) (side : Fin n→Bool) : Mode (Visible P) :=
  fun v => orient (side v.val) (sign3 (decide (v.val∈S)))

theorem mode_mask {n : ℕ} (P : Finset (Fin n)) (side : Fin n→Bool) (a : Mode (Visible P))
    (ha : ∀ v, a v≠0) : ∃ S ⊆ P, a=maskMode P S side := by
  classical
  let S := Finset.univ.filter (fun x => ∃ hx : x∈P, orient (side x) (a ⟨x,hx⟩)=1)
  refine ⟨S,fun v hv => ((Finset.mem_filter.mp hv).2).choose,?_⟩
  funext v
  have he : v.val∈S ↔ orient (side v.val) (a v)=1 := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨v.property,h⟩⟩
  have hd : decide (v.val∈S)=decide (orient (side v.val) (a v)=1) := by
    by_cases hh : v.val∈S
    · simp [hh,he.mp hh]
    · have hn : orient (side v.val) (a v)≠1 := fun hk => hh (he.mpr hk)
      simp [hh,hn]
  unfold maskMode
  rw [hd,sign_decode _ ((orient_ne ..).mpr (ha v)),orient_invol]

theorem mask_ne {n : ℕ} (P S : Finset (Fin n)) (side : Fin n→Bool) (v : Visible P) :
    maskMode P S side v≠0 := (orient_ne ..).mpr (sign_ne _)

theorem mask_defects {n m : ℕ} (l r : Fin m→Fin n) (P S : Finset (Fin n))
    (side : Fin n→Bool) (hB : Bip l r P side) :
    defects l r P (maskMode P S side)=cutSet l r P S := by
  ext e
  simp only [defects,cutSet,Finset.mem_filter,Finset.mem_univ,true_and,edge_frequency]
  by_cases hl : l e∈P <;> by_cases hr : r e∈P
  · simp [hl,hr,muted,sub_eq_zero,maskMode,flip_eq _ _ _ _ (hB e hl hr)]
  · simp [hl,hr,mask_ne P S side (⟨l e,hl⟩ : Visible P)]
  · simp [hl,hr,mask_ne P S side (⟨r e,hr⟩ : Visible P)]
  · simp [hl,hr,muted]

def zeroMode {n : ℕ} (P : Finset (Fin n)) (side : Fin n→Bool) (v : Visible P) :
    Mode (Visible P) := fun x => if x=v then 0 else orient (side x.val) 1

theorem zero_mode_iff {n : ℕ} (P : Finset (Fin n)) (side : Fin n→Bool) (v w : Visible P) :
    zeroMode P side v w=0 ↔ w=v := by
  by_cases h : w=v <;> simp [zeroMode,h,(orient_ne (side w.val) 1).mpr (by decide : (1:Ternary)≠0)]

theorem zero_mode_defects {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n))
    (side : Fin n→Bool) (hB : Bip l r P side) (hlr : ∀ e, l e≠r e)
    (v : Visible P) : defects l r P (zeroMode P side v)=extSet l r P v := by
  ext e
  simp only [defects,extSet,Finset.mem_filter,Finset.mem_univ,true_and,edge_frequency]
  by_cases hl : l e∈P <;> by_cases hr : r e∈P
  · have hne : zeroMode P side v ⟨l e,hl⟩≠zeroMode P side v ⟨r e,hr⟩ := by
      by_cases heL : (⟨l e,hl⟩ : Visible P)=v
      · have heR : (⟨r e,hr⟩ : Visible P)≠v := fun he =>
          hlr e (congrArg Subtype.val (heL.trans he.symm))
        rw [(zero_mode_iff ..).mpr heL]
        exact Ne.symm ((zero_mode_iff ..).not.mpr heR)
      · by_cases heR : (⟨r e,hr⟩ : Visible P)=v
        · rw [(zero_mode_iff ..).mpr heR]
          exact (zero_mode_iff ..).not.mpr heL
        · simp only [zeroMode,if_neg heL,if_neg heR]
          exact differ _ _ _ (hB e hl hr) (by decide)
    simp [hl,hr,sub_eq_zero,hne]
  · simp [hl,hr,muted,zero_mode_iff,Subtype.ext_iff]
  · simp [hl,hr,muted,zero_mode_iff,Subtype.ext_iff]
  · have hL : l e≠v.val := fun h => hl (h.symm ▸ v.property)
    have hR : r e≠v.val := fun h => hr (h.symm ▸ v.property)
    simp [hl,hr,muted,hL,hR]

theorem min_defects {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (side : Fin n→Bool)
    (hB : Bip l r P side) (hlr : ∀ e, l e≠r e) (t : ℕ) :
    (∀ a, ¬Good l r P a → t≤(defects l r P a).card) ↔
    (∀ v, t≤(extSet l r P v).card) ∧ (∀ S⊆P, 0<(cutSet l r P S).card → t≤(cutSet l r P S).card) := by
  classical
  constructor
  · intro h
    constructor
    · intro v
      rw [←zero_mode_defects l r P side hB hlr v]
      apply h
      intro hd
      exact hd.1 v ((zero_mode_iff ..).mpr rfl)
    · intro S _ hS
      rw [←mask_defects l r P S side hB]
      apply h
      intro hd
      obtain ⟨e,he⟩ := Finset.card_pos.mp hS
      rw [←mask_defects l r P S side hB] at he
      have hp := (Finset.mem_filter.mp he).2
      exact no_good_defect l r P _ hd _ hp.1 hp.2
  · rintro ⟨hE,hC⟩ a ha
    by_cases hn : ∀ v, a v≠0
    · obtain ⟨S,hS,rfl⟩ := mode_mask P side a hn
      rw [mask_defects l r P S side hB]
      apply hC S hS
      apply Finset.card_pos.mpr
      by_contra! hx
      apply ha
      refine ⟨hn,fun e hl hr he => ?_⟩
      have hD : e∈defects l r P (maskMode P S side) := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,fun hm => hm.1 hl,by simp [edge_frequency,hl,hr,he]⟩
      rw [mask_defects l r P S side hB,hx] at hD
      exact Finset.notMem_empty _ hD
    · push Not at hn
      obtain ⟨v,hv⟩ := hn
      exact (hE v).trans (Finset.card_le_card (zeros_get_ext l r P a v hv))

theorem result {n m : ℕ} (l r : Fin m→Fin n) (P : Finset (Fin n)) (side : Fin n→Bool)
    (hB : Bip l r P side) (hlr : ∀ e, l e≠r e) (t : ℕ) :
    (∀ b, (2 : ℤ)^t ∣ (3 : ℤ)^P.card *
      ((mass (edgeVec l r P) b / 2^(muteCount l r P) : ℕ) : ℤ) - phaseValue l r P side b) ↔
    (∀ v, t≤(extSet l r P v).card) ∧ (∀ S⊆P, 0<(cutSet l r P S).card → t≤(cutSet l r P S).card) := by
  classical
  simp_rw [mass_normalize]
  have ht := transfer t (fun a => spectrum (keptVec l r P) a-baseline l r P a)
    (fun b => (3 : ℤ)^P.card*(mass (keptVec l r P) b : ℤ)-phaseValue l r P side b) (by
      intro b
      rw [synth_sub,synth_mass,synth_phase l r P side hB,Fintype.card_coe,Int.cast_sub]
      push_cast <;> rfl)
  rw [ht,←min_defects l r P side hB hlr]
  constructor
  · intro h a ha
    have hd := h a
    rw [baseline,if_neg ha,sub_zero,spectrum_divisibility] at hd
    exact hd
  · intro h a
    by_cases he : Good l r P a
    · rw [good_spectrum l r P a he,sub_self]
      exact dvd_zero _
    · rw [baseline,if_neg he,sub_zero,spectrum_divisibility]
      exact h a he


end PEqualNP.Outside.L_lib_1797_aux

theorem PEqualNP.Outside.L_lib_1797 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (n m : Nat) (l r : Fin m → Fin n) (P : Finset (Fin n)) (side : Fin n → Bool) (t : Nat),
  (∀ e, l e ≠ r e) →
  (∀ e, l e ∈ P → r e ∈ P → side (l e) ≠ side (r e)) →
  let T := {v : Fin n // v ∈ P}
  let adj := fun v w : T => ∃ e, (l e = v.val ∧ r e = w.val) ∨ (r e = v.val ∧ l e = w.val)
  let reach := Relation.ReflTransGen adj
  let reps := Finset.univ.filter (fun v : T => ∀ w, reach v w → v.val.val ≤ w.val.val)
  let ext := fun v : T => (Finset.univ.filter (fun e =>
    (l e = v.val ∧ r e ∉ P) ∨ (r e = v.val ∧ l e ∉ P))).card
  let cut := fun S : Finset (Fin n) => (Finset.univ.filter (fun e =>
    l e ∈ P ∧ r e ∈ P ∧ (decide (l e ∈ S) ≠ decide (r e ∈ S)))).card
  let u := (Finset.univ.filter (fun e => l e ∉ P ∧ r e ∉ P)).card
  let sign := fun (s : Fin m → Bool) (e : Fin m) => if s e then (1 : Fin 3) else -1
  let report := fun s (v : T) => ∑ e : Fin m,
    if l e = v.val then sign s e else if r e = v.val then -sign s e else 0
  let count := fun (b : T → Fin 3) =>
    (Finset.univ.filter (fun s : Fin m → Bool => ∀ v, report s v = b v)).card
  let phase := fun (b : T → Fin 3) => (-1 : Int)^(m-u) * ∏ v ∈ reps,
    if (∑ w ∈ Finset.univ.filter (reach v), if side w.val then -(b w) else b w) = 0
    then (2 : Int) else -1
  (∀ b, (2 : Int)^t ∣ (3 : Int)^P.card * ((count b / 2^u : Nat) : Int) - phase b) ↔
    (∀ v, t ≤ ext v) ∧ (∀ S ⊆ P, 0 < cut S → t ≤ cut S) := by
  intro n m l r P side t hlr hb
  dsimp only
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let V := PEqualNP.Outside.L_lib_1797_aux.Visible P
  let sg (s : Fin m→Bool) (e : Fin m) : Fin 3 := if s e then 1 else -1
  let report (s : Fin m→Bool) (v : V) : Fin 3 :=
    ∑ e : Fin m, if l e=v.val then sg s e else if r e=v.val then -sg s e else 0
  let reach := PEqualNP.Outside.L_lib_1797_aux.Conn l r P
  have hO (s : Fin m→Bool) (v : V) :
      PEqualNP.Outside.L_lib_1797_aux.output (PEqualNP.Outside.L_lib_1797_aux.edgeVec l r P) s v=report s v := by
    unfold PEqualNP.Outside.L_lib_1797_aux.output report
    apply Finset.sum_congr rfl
    intro e _
    by_cases hL : l e=v.val <;> by_cases hR : r e=v.val
    · exact (hlr e (hL.trans hR.symm)).elim
    · cases hs : s e <;> simp [PEqualNP.Outside.L_lib_1797_aux.edgeVec,PEqualNP.Outside.L_lib_1797_aux.endpointVec,
        PEqualNP.Outside.L_lib_1797_aux.sign3,hL,hR,sg,hs] <;> rfl
    · cases hs : s e <;> simp [PEqualNP.Outside.L_lib_1797_aux.edgeVec,PEqualNP.Outside.L_lib_1797_aux.endpointVec,
        PEqualNP.Outside.L_lib_1797_aux.sign3,hL,hR,sg,hs] <;> rfl
    · simp [PEqualNP.Outside.L_lib_1797_aux.edgeVec,PEqualNP.Outside.L_lib_1797_aux.endpointVec,hL,hR] <;> rfl
  have hM (b : V→Fin 3) :
      PEqualNP.Outside.L_lib_1797_aux.mass (PEqualNP.Outside.L_lib_1797_aux.edgeVec l r P) b =
        (Finset.univ.filter (fun s : Fin m→Bool => ∀ v, report s v=b v)).card := by
    unfold PEqualNP.Outside.L_lib_1797_aux.mass
    congr 1
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h v => (hO s v).symm.trans (congrFun h v),fun h => funext (fun v => (hO s v).trans (h v))⟩
  have hU : PEqualNP.Outside.L_lib_1797_aux.muteCount l r P =
      (Finset.univ.filter (fun e => l e∉P ∧ r e∉P)).card := by
    unfold PEqualNP.Outside.L_lib_1797_aux.muteCount
    congr 1 <;> ext e <;>
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,PEqualNP.Outside.L_lib_1797_aux.muted]
  have hR : PEqualNP.Outside.L_lib_1797_aux.reps l r P =
      Finset.univ.filter (fun v : V => ∀ w, reach v w → v.val.val≤w.val.val) := by
    ext v
    simp only [PEqualNP.Outside.L_lib_1797_aux.mem_reps,Finset.mem_filter,Finset.mem_univ,true_and,reach]
  have hAlt (b : V→Fin 3) (v : V) :
      PEqualNP.Outside.L_lib_1797_aux.altSum l r P side b v =
        ∑ w∈Finset.univ.filter (reach v), if side w.val then -(b w) else b w := by
    unfold PEqualNP.Outside.L_lib_1797_aux.altSum
    apply Finset.sum_congr
    · ext w
      simp only [PEqualNP.Outside.L_lib_1797_aux.mem_component,Finset.mem_filter,Finset.mem_univ,true_and,reach]
    · intro w _
      cases he : side w.val <;> simp [PEqualNP.Outside.L_lib_1797_aux.orient,he] <;> rfl
  have hP (b : V→Fin 3) :
      PEqualNP.Outside.L_lib_1797_aux.phaseValue l r P side b =
        (-1 : ℤ)^(m-(Finset.univ.filter (fun e => l e∉P ∧ r e∉P)).card) *
        ∏ v∈Finset.univ.filter (fun v : V => ∀ w, reach v w → v.val.val≤w.val.val),
          if (∑ w∈Finset.univ.filter (reach v), if side w.val then -(b w) else b w)=0
          then (2 : ℤ) else -1 := by
    unfold PEqualNP.Outside.L_lib_1797_aux.phaseValue
    rw [PEqualNP.Outside.L_lib_1797_aux.kept_card l r P,hU,hR]
    apply congrArg (fun x : ℤ => (-1)^(m-(Finset.univ.filter (fun e => l e∉P ∧ r e∉P)).card)*x)
    apply Finset.prod_congr rfl
    intro v _
    rw [PEqualNP.Outside.L_lib_1797_aux.signSum,hAlt b v]
    exact ite_cond_congr rfl
  have hE (v : V) : PEqualNP.Outside.L_lib_1797_aux.extSet l r P v =
      Finset.univ.filter (fun e => (l e=v.val ∧ r e∉P) ∨ (r e=v.val ∧ l e∉P)) := by
    ext e
    simp only [PEqualNP.Outside.L_lib_1797_aux.extSet,Finset.mem_filter,Finset.mem_univ,true_and]
  have hC (S : Finset (Fin n)) : PEqualNP.Outside.L_lib_1797_aux.cutSet l r P S =
      Finset.univ.filter (fun e => l e∈P ∧ r e∈P ∧ (decide (l e∈S) ≠ decide (r e∈S))) := by
    ext e
    by_cases hh : l e∈S <;> by_cases hh' : r e∈S <;>
      simp [PEqualNP.Outside.L_lib_1797_aux.cutSet,hh,hh']
  refine Iff.trans ?_ (Iff.trans (PEqualNP.Outside.L_lib_1797_aux.result l r P side hb hlr t) ?_)
  · constructor
    · intro H b
      rw [hM b,hU,hP b]
      exact H b
    · intro H b
      have hh := H b
      rw [hM b,hU,hP b] at hh
      exact hh
  · simp only [hE,hC]
