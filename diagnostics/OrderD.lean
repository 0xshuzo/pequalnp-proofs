import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_pcx_617.Flat
variable {k m : ℕ}
def n (k m s : ℕ) := k+m*(s-1)
def vertex (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) (t : ℕ) :=
  if t=0 then (src e).val else if t=s then (dst e).val else k+e.val*(s-1)+(t-1)
def proper (src dst : Fin m → Fin k) (s : ℕ) (g : ℕ → Fin 3) :=
  ∀ e t, t < s → g (vertex src dst s e t) ≠ g (vertex src dst s e (t+1))
def inside (k s e t : ℕ) := k+e*(s-1)+(t-1)
lemma vertex_zero (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) : vertex src dst s e 0=(src e).val := by simp [vertex]
lemma vertex_end (src dst : Fin m → Fin k) (s : ℕ) (hs : 0 < s) (e : Fin m) : vertex src dst s e s=(dst e).val := by simp [vertex,Nat.ne_of_gt hs]
lemma vertex_inside (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) (t : ℕ) (h : 0 < t) (ht : t < s) : vertex src dst s e t=inside k s e.val t := by simp [vertex,inside,Nat.ne_of_gt h,Nat.ne_of_lt ht]
lemma inside_ge (k s e t : ℕ) : k ≤ inside k s e t := by simp [inside]
lemma inside_lt {s t : ℕ} (e : Fin m) (ht : 0 < t) (hs : t < s) : inside k s e.val t < n k m s := by
  have h := Nat.mul_le_mul_right (s-1) (show e.val+1 ≤ m from e.isLt)
  rw [Nat.add_mul] at h
  simp only [one_mul] at h
  unfold inside n
  omega
lemma inside_owner {s t : ℕ} (e : Fin m) (ht : 0 < t) (hs : t < s) :
    (inside k s e.val t-k)/(s-1)=e.val := by
  have h : 0 < s-1 := by omega
  have q : t-1 < s-1 := by omega
  have id : inside k s e.val t-k = (t-1)+e.val*(s-1) := by unfold inside;omega
  rw [id,Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt q, Nat.zero_add]
lemma inside_pos {s t : ℕ} (e : Fin m) (ht : 0 < t) (hs : t < s) :
    (inside k s e.val t-k) % (s-1)+1=t := by
  have id : inside k s e.val t-k = (t-1)+e.val*(s-1) := by unfold inside;omega
  rw [id,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  omega
lemma vertex_lt (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) (t : ℕ) (ht : t ≤ s) :
    vertex src dst s e t < n k m s := by
  by_cases a : t=0
  · subst t;rw [vertex_zero];have := (src e).isLt;unfold n;omega
  by_cases b : t=s
  · subst t;rw [vertex_end _ _ _ (by omega)];have := (dst e).isLt;unfold n;omega
  rw [vertex_inside _ _ _ _ _ (by omega) (by omega)]
  exact inside_lt e (by omega) (by omega)
lemma vertex_ne (src dst : Fin m → Fin k) (s : ℕ) (hn : ∀ e,src e ≠ dst e) (e : Fin m)
    (t : ℕ) (ht : t < s) : vertex src dst s e t ≠ vertex src dst s e (t+1) := by
  by_cases a : t=0
  · subst t;rw [vertex_zero]
    by_cases b : s=1
    · subst s;rw [vertex_end _ _ _ (by omega)];exact fun h => hn e (Fin.ext h)
    · rw [vertex_inside _ _ _ _ _ (by omega) (by omega)];have := (src e).isLt;have := inside_ge k s e.val 1;omega
  rw [vertex_inside _ _ _ _ _ (by omega) ht]
  by_cases b : t+1=s
  · rw [b,vertex_end _ _ _ (by omega)];have := (dst e).isLt;have := inside_ge k s e.val t;omega
  rw [vertex_inside _ _ _ _ _ (by omega) (by omega)]
  unfold inside
  omega

def sign (b : Bool) : ℤ := if b then 1 else -1
def disp (u : List (ℕ×Bool)) (a : ℕ) : ℤ := (u.map (fun z => if z.1=a then sign z.2 else 0)).sum
def step (x : ℕ → ℤ) (z : ℕ×Bool) (a : ℕ) := x a + if z.1=a then sign z.2 else 0
lemma disp_append (u v : List (ℕ×Bool)) (a : ℕ) : disp (u++v) a=disp u a+disp v a := by simp [disp]
lemma disp_nil (a : ℕ) : disp [] a=0 := by simp [disp]
lemma disp_one (z : ℕ×Bool) (a : ℕ) : disp [z] a=if z.1=a then sign z.2 else 0 := by simp [disp]
def tone (h : ℤ) := Fin.ofNat 3 (h % 3).toNat
lemma tone_spec (h : ℤ) : ((tone h).val:ℤ)=h % 3 := by
  change (((h % 3).toNat % 3:ℕ):ℤ)=_
  omega
lemma tone_eq_iff (a b : ℤ) : tone a=tone b ↔ a % 3=b % 3 := by
  constructor
  · intro h;rw [←tone_spec,←tone_spec b,h]
  · intro h;apply Fin.ext;have := tone_spec a;have := tone_spec b;omega
lemma tone_shift (a b : ℤ) (h : a % 3=b % 3) (z : ℤ) : tone (a+2*z)=tone (b+2*z) := by
  rw [tone_eq_iff];omega
lemma tone_proper {a b : ℤ} (h : |a-b|=1) : tone a ≠ tone b := by
  intro eq;have mo := (tone_eq_iff _ _).mp eq;rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at h;omega
end PEqualNP.Outside.L_pcx_617.Flat
namespace PEqualNP.Outside.L_pcx_617.Seed
open Flat
variable {k m : ℕ}
def forward (a b : Fin 3) : Bool := b.val == (a.val+1) % 3
def rise (a b : Fin 3) : ℤ := if forward a b then 1 else -1
lemma rise_unit (a b : Fin 3) : rise a b=1 ∨ rise a b= -1 := by unfold rise;split <;> simp
lemma rise_color (a b : Fin 3) (hab : a ≠ b) (h : ℤ) (hh : h % 3=(a.val:ℤ)) :
    (h+rise a b) % 3=(b.val:ℤ) := by
  have ne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  have := a.isLt;have := b.isLt
  unfold rise forward
  split <;> rename_i eq <;> simp only [beq_iff_eq] at eq <;> omega

def heights (g : ℕ → Fin 3) (v : Fin m → ℕ → ℕ) (e : Fin m) : ℕ → ℤ
  | 0 => (g (v e 0)).val
  | t+1 => heights g v e t + rise (g (v e t)) (g (v e (t+1)))

def unit (s : ℕ) (H : Fin m → ℕ → ℤ) := ∀ e t, t < s → |H e (t+1)-H e t|=1
def view (v : Fin m → ℕ → ℕ) (H : Fin m → ℕ → ℤ) (x : ℕ → ℤ) (e : Fin m) (t : ℕ) := H e t+2*x (v e t)
lemma initial_unit (s : ℕ) (g : ℕ → Fin 3) (v : Fin m → ℕ → ℕ) : unit s (heights g v) := by
  intro e t ht
  rw [heights,add_sub_cancel_left,abs_eq (by decide : (0:ℤ) ≤ 1)]
  exact rise_unit _ _
lemma residue (s : ℕ) (g : ℕ → Fin 3) (v : Fin m → ℕ → ℕ)
    (ok : ∀ e t, t < s → g (v e t) ≠ g (v e (t+1))) (e : Fin m) (t : ℕ) (ht : t ≤ s) :
    heights g v e t % 3=((g (v e t)).val:ℤ) := by
  induction t with
  | zero => change ((g (v e 0)).val:ℤ) % 3=_;exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (g (v e 0)).isLt)
  | succ t ih => exact rise_color _ _ (ok e t (by omega)) _ (ih (by omega))
lemma height_count (g : ℕ → Fin 3) (v : Fin m → ℕ → ℕ) (e : Fin m) (t : ℕ) :
    heights g v e t-heights g v e 0 = 2*(((List.range t).countP (fun i=>forward (g (v e i)) (g (v e (i+1))))):ℤ)-(t:ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show heights g v e (t+1)=heights g v e t+rise (g (v e t)) (g (v e (t+1))) from rfl,List.range_succ,List.countP_append]
    cases h : forward (g (v e t)) (g (v e (t+1))) <;> simp [rise,h] at ih ⊢ <;> omega
lemma span {s : ℕ} {H : Fin m → ℕ → ℤ} (u : unit s H) (e : Fin m) (t : ℕ) (ht : t ≤ s) :
    |H e t-H e 0| ≤ (t:ℤ) := by
  rw [abs_le]
  induction t with
  | zero => simp
  | succ t ih =>
    have old := ih (by omega)
    have next := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (u e t (by omega))
    push_cast;omega

lemma preserve_unit {v : Fin m → ℕ → ℕ} {s : ℕ} (distinct : ∀ e t,t < s → v e t ≠ v e (t+1))
    {H : Fin m → ℕ → ℤ} {x : ℕ → ℤ} (ok : unit s (view v H x)) (z : ℕ×Bool)
    (ne : ∀ e t,t < s → tone (view v H (step x z) e t) ≠ tone (view v H (step x z) e (t+1))) :
    unit s (view v H (step x z)) := by
  intro e t ht
  have old := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (ok e t ht)
  have diff := (tone_eq_iff _ _).not.mp (ne e t ht)
  have d := distinct e t ht
  unfold view step at *
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
  rcases z with ⟨a,b⟩
  cases b <;> by_cases he : a=v e t <;> by_cases ho : a=v e (t+1) <;> simp_all [sign] <;> omega

lemma all_prefix {v : Fin m → ℕ → ℕ} {s : ℕ} (distinct : ∀ e t,t < s → v e t ≠ v e (t+1))
    (g : ℕ → Fin 3) (go : ∀ e t,t < s → g (v e t) ≠ g (v e (t+1))) (u : List (ℕ×Bool))
    (legal : ∀ j ≤ u.length, ∀ e t,t < s → tone (((g (v e t)).val:ℤ)+2*disp (u.take j) (v e t)) ≠ 
      tone (((g (v e (t+1))).val:ℤ)+2*disp (u.take j) (v e (t+1)))) (j : ℕ) (hj : j ≤ u.length) :
    unit s (view v (heights g v) (disp (u.take j))) := by
  induction j with
  | zero => simpa [unit,view,disp] using initial_unit s g v
  | succ j ih =>
    have hj' : j < u.length := by omega
    have upd : disp (u.take (j+1))=step (disp (u.take j)) u[j] := by
      funext a;rw [List.take_succ_eq_append_getElem hj',disp_append,disp_one];rfl
    rw [upd]
    apply preserve_unit distinct (ih (by omega))
    intro e t ht
    rw [←upd]
    unfold view
    have cc (i : ℕ) (hi : i ≤ s) : tone (heights g v e i+2*disp (u.take (j+1)) (v e i))=
        tone (((g (v e i)).val:ℤ)+2*disp (u.take (j+1)) (v e i)) := by
      apply tone_shift
      rw [residue s g v go e i hi,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (g (v e i)).isLt)]
    rw [cc t (by omega),cc (t+1) (by omega)]
    exact legal _ hj e t ht
end PEqualNP.Outside.L_pcx_617.Seed
namespace PEqualNP.Outside.L_pcx_617.Order
open Flat Seed
lemma arrange (rel : ℕ → ℕ → Prop) (rank : ℕ → ℕ) (S : Finset ℕ)
    (dep : ∀ a ∈ S, ∀ b, rel b a → b ∈ S ∧ rank b < rank a) :
    ∃ vs : List ℕ, vs.toFinset=S ∧ vs.Nodup ∧
      ∀ j, ∀ a ∈ vs.take j, ∀ b, rel b a → b ∈ vs.take j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S=∅
    · subst S;exact ⟨[],by simp,by simp,by simp⟩
    obtain ⟨z,hz,maximal⟩ := Finset.exists_max_image S rank (Finset.nonempty_iff_ne_empty.mpr empty)
    let T := S.erase z
    have sub : T ⊂ S := Finset.erase_ssubset hz
    have small : ∀ a ∈ T, ∀ b, rel b a → b ∈ T ∧ rank b < rank a := by
      intro a ha b hb
      have eq := Finset.mem_erase.mp ha
      obtain ⟨mem,lt⟩ := dep a eq.2 b hb
      have cap := maximal a eq.2
      exact ⟨Finset.mem_erase.mpr ⟨fun h=>by subst b;omega,mem⟩,lt⟩
    obtain ⟨ws,ww,nd,pre⟩ := ih T sub small
    have missed : z ∉ ws := by intro h;have hz' := List.mem_toFinset.mpr h;rw [ww] at hz';exact (Finset.mem_erase.mp hz').1 rfl
    have all : (ws++[z]).toFinset=S := by simp [ww,T,Finset.insert_erase hz]
    refine ⟨ws++[z],all,by simpa using And.intro nd missed,?_⟩
    intro j a ha b hb
    by_cases short : j ≤ ws.length
    · simpa only [List.take_append_of_le_length short] using pre j a (by simpa only [List.take_append_of_le_length short] using ha) b hb
    · have len : (ws++[z]).length ≤ j := by simp;omega
      rw [List.take_of_length_le len] at ha ⊢
      apply List.mem_toFinset.mp
      rw [all]
      apply (dep a ?_ b hb).1
      rw [←all];exact List.mem_toFinset.mpr ha

def lower {m : ℕ} (s : ℕ) (v : Fin m → ℕ → ℕ) (F : Fin m → ℕ → ℤ) (a b : ℕ) :=
  ∃ e t, t < s ∧ ((v e t=a ∧ v e (t+1)=b ∧ F e t < F e (t+1)) ∨
    (v e (t+1)=a ∧ v e t=b ∧ F e (t+1) < F e t))

lemma shifted_unit {m s : ℕ} {v : Fin m → ℕ → ℕ} {F : Fin m → ℕ → ℤ} (uf : unit s F)
    (S : Finset ℕ) (down : ∀ a ∈ S,∀ b,lower s v F b a → b ∈ S) :
    unit s (fun e t=>F e t+if v e t ∈ S then 2 else 0) := by
  intro e t ht
  have d := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (uf e t ht)
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
  by_cases a : v e t ∈ S <;> by_cases b : v e (t+1) ∈ S <;> simp only [a,b,ite_true,ite_false]
  all_goals first | omega | skip
  · have h : ¬ F e (t+1) < F e t := fun lt => b (down _ a _ ⟨e,t,ht,Or.inr ⟨rfl,rfl,lt⟩⟩);omega
  · have h : ¬ F e t < F e (t+1) := fun lt => a (down _ b _ ⟨e,t,ht,Or.inl ⟨rfl,rfl,lt⟩⟩);omega

lemma disp_uniform (vs : List ℕ) (b : Bool) (a : ℕ) (nd : vs.Nodup) :
    disp (vs.map (fun v=>(v,b))) a=if a ∈ vs then sign b else 0 := by
  induction vs with
  | nil => simp [disp]
  | cons v vs ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp nd
    change (if v=a then sign b else 0)+disp (vs.map (fun x=>(x,b))) a = if a ∈ v::vs then sign b else 0
    rw [ih hs]
    by_cases h : v=a
    · subst v;simp [hn]
    · simp [h,Ne.symm h]

lemma orientation (b : Bool) (x y : ℤ) : (sign b)*((sign b)*x)=x ∧
    |sign b*x-sign b*y|=|x-y| := by
  cases b
  · change (-1:ℤ)*(-1*x)=x ∧ |(-1:ℤ)*x-(-1)*y|=|x-y|
    constructor
    · ring
    · rw [show (-1:ℤ)*x-(-1)*y= -(x-y) by ring,abs_neg]
  · change (1:ℤ)*(1*x)=x ∧ |(1:ℤ)*x-1*y|=|x-y|
    simp

end PEqualNP.Outside.L_pcx_617.Order
