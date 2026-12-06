import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1718_aux

open Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev F := ZMod 3
abbrev Vec (n : ℕ) := Fin n → F

def legalColor {d : ℕ} (c : Vec d → F) : Prop :=
  c 0 = 0 ∧ ∀ x j, c x ≠ c (Function.update x j (x j + 1))

theorem affine_line (f : F → F) (h : ∀ x, f x ≠ f (x+1)) :
    ∀ x, f x = f 0 + (f 1 - f 0)*x := by
  have h01 : f 0 ≠ f 1 := by simpa using h 0
  have h12 : f 1 ≠ f 2 := by simpa [show (1:F)+1=2 by decide] using h 1
  have h20 : f 2 ≠ f 0 := by simpa [show (2:F)+1=0 by decide] using h 2
  have last : ∀ a b c : F, a ≠ b → b ≠ c → c ≠ a → c = a+(b-a)*2 := by decide +kernel
  intro x
  fin_cases x
  · change f 0 = f 0 + (f 1 - f 0)*0
    simp
  · change f 1 = f 0 + (f 1 - f 0)*1
    ring
  · exact last _ _ _ h01 h12 h20

theorem affine_disjoint : ∀ a b c d : F,
    (∀ t : F, a + b*t ≠ c + d*t) → b = d := by decide +kernel

theorem ternary_offsets : ∀ a b : F, b = a ∨ b = a+1 ∨ b = a+1+1 := by decide +kernel

def slope {d : ℕ} (c : Vec d → F) (j : Fin d) (x : Vec d) : F :=
  c (Function.update x j 1) - c (Function.update x j 0)

theorem color_line {d : ℕ} {c : Vec d → F} (hc : legalColor c) (x : Vec d) (j : Fin d) (a : F) :
    c (Function.update x j a) = c (Function.update x j 0) + slope c j x * a := by
  apply affine_line (fun a => c (Function.update x j a)) _ a
  intro b
  simpa [Function.update_idem] using hc.2 (Function.update x j b) j

theorem slope_step {d : ℕ} {c : Vec d → F} (hc : legalColor c) (x : Vec d)
    (j k : Fin d) : slope c j (Function.update x k (x k+1)) = slope c j x := by
  by_cases he : j = k
  · subst k
    simp [slope, Function.update_idem]
  · symm
    apply affine_disjoint (c (Function.update x j 0)) _
      (c (Function.update (Function.update x k (x k+1)) j 0)) _
    intro a
    rw [← color_line hc x j a, ← color_line hc (Function.update x k (x k+1)) j a]
    simpa [Function.update_of_ne (Ne.symm he), Function.update_comm he] using
      hc.2 (Function.update x j a) k

theorem slope_update {d : ℕ} {c : Vec d → F} (hc : legalColor c) (x : Vec d)
    (j k : Fin d) (a : F) : slope c j (Function.update x k a) = slope c j x := by
  rcases ternary_offsets (x k) a with h | h | h
  · rw [h, Function.update_eq_self]
  · rw [h]
    exact slope_step hc x j k
  · let y := Function.update x k (x k+1)
    have hy := slope_step hc y j k
    simpa [y,h,Function.update_idem,slope_step hc x j k] using hy

theorem update_constant {d : ℕ} {T : Type} (f : Vec d → T)
    (hf : ∀ x j a, f (Function.update x j a) = f x) : ∀ x, f x = f 0 := by
  intro x
  let patchv (U : Finset (Fin d)) : Vec d := fun j => if j ∈ U then x j else 0
  have h (U : Finset (Fin d)) : f (patchv U) = f 0 := by
    induction U using Finset.induction_on with
    | empty => change f (fun j => if j ∈ (∅ : Finset (Fin d)) then x j else 0) = f (fun _ => 0); simp
    | @insert j U _ hu =>
      have eq : patchv (insert j U) = Function.update (patchv U) j (x j) := by
        funext k
        by_cases he : k = j
        · subst k
          simp [patchv]
        · simp [patchv,he,Function.update_of_ne he]
      rw [eq, hf, hu]
  simpa [patchv] using h univ

def linear {d : ℕ} (e x : Vec d) : F := ∑ j, (e j * x j)

theorem linear_update {d : ℕ} (e x : Vec d) (j : Fin d) (a : F) :
    linear e (Function.update x j a) = linear e x + e j * (a-x j) := by
  have term (k : Fin d) : e k * Function.update x j a k =
      e k * x k + (if k = j then e j * (a-x j) else 0) := by
    by_cases he : k = j
    · subst k
      simp only [Function.update_self, ite_true]
      ring
    · simp [he,Function.update_of_ne he]
  simp [linear, term, sum_add_distrib]

theorem affine_color {d : ℕ} (c : Vec d → F) :
    legalColor c ↔ ∃ e : Vec d, (∀ j, e j ≠ 0) ∧ c = linear e := by
  constructor
  · intro hc
    let e : Vec d := fun j => slope c j 0
    refine ⟨e, ?_,?_⟩
    · intro j
      have h := hc.2 0 j
      simpa [e,slope,Function.update_eq_self,sub_eq_zero,ne_comm] using h
    · have hsl (x : Vec d) (j : Fin d) : slope c j x = e j :=
        update_constant (slope c j) (fun z k a => slope_update hc z j k a) x
      have hstep (x : Vec d) (j : Fin d) (a : F) :
          c (Function.update x j a) = c x + e j * (a-x j) := by
        have ha := color_line hc x j a
        have hx := color_line hc x j (x j)
        rw [Function.update_eq_self,hsl] at hx
        rw [hsl] at ha
        rw [ha,hx]
        ring
      funext x
      have hcon := update_constant (fun x => c x - linear e x)
        (fun x j a => by rw [hstep,linear_update]; ring) x
      have hz : linear e 0 = 0 := by simp [linear]
      have he : c x - linear e x = 0 := by simpa [hc.1,hz] using hcon
      exact sub_eq_zero.mp he
  · rintro ⟨e,he,rfl⟩
    refine ⟨by simp [linear], ?_⟩
    intro x j
    rw [linear_update]
    simp [he j]

variable {d k : ℕ}

def cols (p : Fin k → Vec d) (j : Fin d) : Vec k := fun i => p i j

def signSum (A : Fin d → Vec k) (e : Vec d) : Vec k := ∑ j, e j • A j

def profiles (A : Fin d → Vec k) : Set (Vec k) :=
  {u | ∃ e : Vec d, (∀ j, e j ≠ 0) ∧ signSum A e = u}

theorem sign_update (A : Fin d → Vec k) (e : Vec d) (j : Fin d) (a : F) :
    signSum A (Function.update e j a) = signSum A e + (a-e j) • A j := by
  funext i
  simp only [signSum, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h := linear_update (fun j => A j i) e j a
  simpa [linear,mul_comm] using h

theorem profiles_iff_color (p : Fin k → Vec d) (u : Vec k) :
    u ∈ profiles (cols p) ↔ ∃ c : Vec d → F, legalColor c ∧ (∀ i, c (p i) = u i) := by
  constructor
  · rintro ⟨e,he,rfl⟩
    exact ⟨linear e,(affine_color _).2 ⟨e,he,rfl⟩,fun i => by
      simp [linear,signSum,cols,Finset.sum_apply,smul_eq_mul]⟩
  · rintro ⟨c,hc,hu⟩
    obtain ⟨e,he,rfl⟩ := (affine_color c).1 hc
    refine ⟨e,he,?_⟩
    funext i
    simpa [linear,signSum,cols,Finset.sum_apply,smul_eq_mul] using hu i

def stabilizer (S : Set (Vec k)) : Submodule F (Vec k) := by
  refine {carrier := {v | ∀ u ∈ S, u+v ∈ S}, zero_mem' := by simp, add_mem' := ?_, smul_mem' := ?_}
  ·
    intro a b ha hb u hu
    simpa [add_assoc] using hb (u+a) (ha u hu)
  · intro c a ha u hu
    fin_cases c
    · change u + (0:F) • a ∈ S
      simpa using hu
    · change u + (1:F) • a ∈ S
      simpa using ha u hu
    · change u + (2:F) • a ∈ S
      simpa [two_smul,add_assoc] using ha (u+a) (ha u hu)

theorem mem_stabilizer (S : Set (Vec k)) (v : Vec k) :
    v ∈ stabilizer S ↔ ∀ u ∈ S, u+v ∈ S := Iff.rfl

theorem two_coeffs : ∀ (s t : F), s ≠ 0 → ∃ a b : F,
    a ≠ 0 ∧ b ≠ 0 ∧ a+s*b=t := by decide +kernel

theorem profile_stabilizes (A : Fin d → Vec k) (i j : Fin d) (hij : i ≠ j) (s : F)
    (hs : s ≠ 0) (hA : A j - s • A i ∈ stabilizer (profiles A)) :
    A i ∈ stabilizer (profiles A) := by
  let K := stabilizer (profiles A)
  have hAj : K.mkQ (A j) = s • K.mkQ (A i) := by
    have hh : K.mkQ (A j - s • A i) = 0 := by
      exact (Submodule.Quotient.mk_eq_zero K).mpr hA
    rw [map_sub,map_smul] at hh
    exact sub_eq_zero.mp hh
  apply (mem_stabilizer _ _).2
  intro u hu
  obtain ⟨e,he,heu⟩ := hu
  obtain ⟨a,b,ha,hb,hab⟩ := two_coeffs s (e i + s*e j + 1) hs
  let g := Function.update (Function.update e i a) j b
  have hg : ∀ t, g t ≠ 0 := by
    intro t
    by_cases ht : t = j
    · simpa [g,ht] using hb
    · by_cases ht' : t = i
      · simpa [g,ht',Function.update_of_ne hij] using ha
      · simpa [g,Function.update_of_ne ht,Function.update_of_ne ht'] using he t
  have hsum : K.mkQ (signSum A g) = K.mkQ (u + A i) := by
    unfold g
    rw [sign_update, sign_update, Function.update_of_ne (Ne.symm hij), heu,
      map_add,map_add,map_add,map_smul,map_smul,hAj,smul_smul]
    rw [add_assoc,← add_smul]
    have hx : a-e i + (b-e j)*s = 1 := by linear_combination hab
    rw [hx,one_smul]
  have hd : (u + A i) - signSum A g ∈ K := by
    apply (Submodule.Quotient.mk_eq_zero K).mp
    change K.mkQ ((u+A i) - signSum A g) = 0
    rw [map_sub,hsum,sub_self]
  have hn := (mem_stabilizer _ _).1 hd (signSum A g) ⟨g,hg,rfl⟩
  have heq : signSum A g + (u + A i - signSum A g) = u+A i := by abel
  rwa [heq] at hn

def stable (A : Fin d → Vec k) (H : Submodule F (Vec k)) : Prop :=
  ∀ i j, i ≠ j → (A i - A j ∈ H ∨ A i + A j ∈ H) → A i ∈ H

theorem stabilizer_stable (A : Fin d → Vec k) : stable A (stabilizer (profiles A)) := by
  intro i j hij h
  rcases h with h | h
  · apply profile_stabilizes A i j hij (1:F) one_ne_zero
    simpa [one_smul,neg_sub] using (stabilizer (profiles A)).neg_mem h
  · apply profile_stabilizes A i j hij (-1:F) (by decide)
    simpa [add_comm] using h

theorem residue_iff (A : Fin d → Vec k) (H : Submodule F (Vec k))
    (hH : ∀ T : Submodule F (Vec k), stable A T → H ≤ T) (u : Vec k) :
    (∃ v ∈ profiles A, H.mkQ v = H.mkQ u) ↔ u ∈ profiles A := by
  constructor
  · rintro ⟨v,hv,he⟩
    have hb : H ≤ stabilizer (profiles A) := hH _ (stabilizer_stable A)
    have hd : u-v ∈ H := by
      apply (Submodule.Quotient.mk_eq_zero H).mp
      change H.mkQ (u-v) = 0
      rw [map_sub,he,sub_self]
    have hh := (mem_stabilizer _ _).1 (hb hd) v hv
    have heq : v+(u-v)=u := by abel
    rwa [heq] at hh
  · intro hu
    exact ⟨u,hu,rfl⟩

theorem single_sum (u : Vec k) : (∑ i : Fin k, Pi.single i (u i)) = u := by
  classical
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

def grow {α : Type} (act : List α → Gate → α) (P : List Gate) (w : List α) : List α :=
  P.foldl (fun v a => v ++ [act v a]) w

theorem grow_len {α : Type} (act : List α → Gate → α) (P : List Gate) (w : List α) :
    (grow act P w).length = w.length+P.length := by
  induction P generalizing w with
  | nil => simp [grow]
  | cons a t ih =>
    change (grow act t (w++[_])).length = _
    rw [ih]
    simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil]
    omega

theorem grow_get {α : Type} (act : List α → Gate → α) (P : List Gate) (w : List α)
    (i : ℕ) (z : α) (hi : i < w.length) :
    (grow act P w).getD i z = w.getD i z := by
  induction P generalizing w with
  | nil => rfl
  | cons a t ih =>
    change (grow act t (w++[_])).getD i z = _
    rw [ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

theorem grow_append {α : Type} (act : List α → Gate → α) (P Q : List Gate) (w : List α) :
    grow act (P++Q) w = grow act Q (grow act P w) := by simp [grow,List.foldl_append]

theorem grow_push {α : Type} (act : List α → Gate → α) (P : List Gate) (w : List α) (a : Gate) :
    grow act (P++[a]) w = grow act P w ++ [act (grow act P w) a] := by
  rw [grow_append]
  rfl

theorem get_last_app {α : Type} (w : List α) (z fallback : α) :
    (w++[z]).getD w.length fallback = z := by simp

def valAct (w : List Bool) (g : Gate) := g.op.eval (g.inputs.map fun i => w.getD i false)
def depAct (w : List ℕ) (g : Gate) := (g.inputs.map fun i => w.getD i 0).foldr max 0 + 1
def vals (P : List Gate) (w : List Bool) := grow valAct P w
def levs (w : ℕ) (P : List Gate) := grow depAct P (List.replicate w 0)

def Valid (w cap : ℕ) (P : List Gate) : Prop :=
  Monotone2 ⟨P,0⟩ ∧ ReadsBack w ⟨P,0⟩ ∧ ∀ j ∈ levs w P, j ≤ cap

structure Wire {X : Type} (w : ℕ) (bits : X → List Bool) (P : List Gate)
    (f : X → Bool) (b : ℕ) where
  index : ℕ
  live : index < w+P.length
  eval : ∀ x, (vals P (bits x)).getD index false = f x
  deep : (levs w P).getD index 0 ≤ b

def Work (w cap : ℕ) (P : List Gate) (b : ℕ) (ret : List Gate → Prop) : Prop :=
  ∃ Q, P <+: Q ∧ Q.length ≤ P.length+b ∧ Valid w cap Q ∧ ret Q

theorem work_done {w cap : ℕ} {P : List Gate} (hp : Valid w cap P)
    {ret : List Gate → Prop} (hr : ret P) : Work w cap P 0 ret :=
  ⟨P,List.prefix_rfl,by simp,hp,hr⟩

theorem work_map {w cap b c : ℕ} {P : List Gate} {ret nxt : List Gate → Prop}
    (hw : Work w cap P b ret) (hb : b ≤ c)
    (f : ∀ Q, P <+: Q → ret Q → nxt Q) : Work w cap P c nxt := by
  obtain ⟨Q,hp,hq,hv,hr⟩ := hw
  exact ⟨Q,hp,hq.trans (Nat.add_le_add_left hb _),hv,f Q hp hr⟩

theorem work_then {w cap b c : ℕ} {P : List Gate} {ret nxt : List Gate → Prop}
    (hw : Work w cap P b ret)
    (f : ∀ Q, P <+: Q → Valid w cap Q → ret Q → Work w cap Q c nxt) :
    Work w cap P (b+c) nxt := by
  obtain ⟨Q,hp,hq,hv,hr⟩ := hw
  obtain ⟨R,hpq,hs,hvr,hret⟩ := f Q hp hv hr
  exact ⟨R,hp.trans hpq,by omega,hvr,hret⟩

theorem empty_valid (w cap : ℕ) : Valid w cap [] := by
  simp [Valid,Monotone2,ReadsBack,levs,grow,List.mem_replicate]

variable {X : Type} {w cap : ℕ} {bits : X → List Bool}

theorem wire_prefix (hb : ∀ x, (bits x).length = w) {P Q : List Gate} (hp : P <+: Q)
    {f : X → Bool} {d : ℕ} (h : Nonempty (Wire w bits P f d)) :
    Nonempty (Wire w bits Q f d) := by
  obtain ⟨tl,rfl⟩ := hp
  obtain ⟨u⟩ := h
  refine ⟨⟨u.index, ?_, ?_, ?_⟩⟩
  · simp only [List.length_append]
    exact u.live.trans_le (by omega)
  · intro x
    unfold vals
    rw [grow_append,grow_get _ _ _ _ _ (by rw [grow_len,hb]; exact u.live)]
    exact u.eval x
  · unfold levs
    rw [grow_append,grow_get _ _ _ _ _ (by simpa [grow_len] using u.live)]
    exact u.deep

theorem wire_fit {P : List Gate} {f g : X → Bool} {a b : ℕ} (hab : a ≤ b) (he : ∀ x, f x = g x)
    (h : Nonempty (Wire w bits P f a)) : Nonempty (Wire w bits P g b) := by
  obtain ⟨u⟩ := h
  exact ⟨⟨u.index,u.live,fun x => (u.eval x).trans (he x),u.deep.trans hab⟩⟩

theorem raw_wire (hb : ∀ x, (bits x).length=w) (P : List Gate) (i : ℕ) (hi : i<w) :
    Nonempty (Wire w bits P (fun x => (bits x).getD i false) 0) := by
  refine ⟨⟨i,hi.trans_le (Nat.le_add_right _ _),?_,?_⟩⟩
  · intro x
    exact grow_get _ _ _ _ _ (by rwa [hb])
  · unfold levs
    rw [grow_get _ _ _ _ _ (by simpa using hi)]
    simp [List.getD_replicate]

def applyBool (o a b : Bool) := if o then a || b else a && b
def gateBool (o : Bool) (i j : ℕ) : Gate := ⟨if o then .or else .and,[i,j]⟩

theorem emit (hb : ∀ x, (bits x).length = w) {P : List Gate} (hp : Valid w cap P)
    {f g : X → Bool} {a b : ℕ}
    (hf : Nonempty (Wire w bits P f a)) (hg : Nonempty (Wire w bits P g b))
    (hd : max a b+1 ≤ cap) (o : Bool) :
    Work w cap P 1 (fun Q => Nonempty (Wire w bits Q (fun x => applyBool o (f x) (g x)) (max a b+1))) := by
  obtain ⟨u⟩ := hf
  obtain ⟨v⟩ := hg
  let G := gateBool o u.index v.index
  have hgb : ∀ i ∈ G.inputs, i < w+P.length := by
    simp only [G, gateBool,List.mem_cons,List.not_mem_nil,or_false]
    rintro i (rfl|rfl)
    · exact u.live
    · exact v.live
  have dep :
      depAct (levs w P) G = max ((levs w P).getD u.index 0) ((levs w P).getD v.index 0)+1 := by
    simp [depAct,G,gateBool]
  have dp : depAct (levs w P) G ≤ max a b+1 := by
    rw [dep]
    exact Nat.add_le_add_right (max_le_max u.deep v.deep) _
  refine ⟨P++[G],⟨[G],rfl⟩,by simp,⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hp.1 z hz
    · have hz' : z = G := List.mem_singleton.mp hz
      subst z
      cases o <;> simp [G,gateBool]
  · intro j hj i hi
    change i ∈ ((P++[G]).getD j ⟨.or,[]⟩).inputs at hi
    by_cases h : j < P.length
    · rw [List.getD_append _ _ _ _ h] at hi
      exact hp.2.1 j h i hi
    · have he : j = P.length := by simp only [List.length_append,List.length_singleton] at hj; omega
      subst j
      simp at hi
      exact hgb i hi
  · intro j hj
    change j ∈ grow depAct (P++[G]) (List.replicate w 0) at hj
    rw [grow_push] at hj
    rcases List.mem_append.mp hj with hp'|hn
    · exact hp.2.2 _ hp'
    · have h := List.mem_singleton.mp hn
      rw [h]
      exact dp.trans hd
  · refine ⟨⟨w+P.length,by simp,?_,?_⟩⟩
    · intro x
      have hlen : (vals P (bits x)).length = w+P.length := by simp [vals,grow_len,hb]
      have heval : valAct (vals P (bits x)) G =
          applyBool o ((vals P (bits x)).getD u.index false) ((vals P (bits x)).getD v.index false) := by
        cases o <;> simp [valAct,G,gateBool,applyBool,GateOp.eval]
      unfold vals
      rw [grow_push,← hlen]
      change (vals P (bits x) ++ [valAct (vals P (bits x)) G]).getD (vals P (bits x)).length false = _
      rw [get_last_app,heval,u.eval,v.eval]
    · have hlen : (levs w P).length = w+P.length := by simp [levs,grow_len]
      unfold levs
      rw [grow_push,← hlen]
      change (levs w P ++ [depAct (levs w P) G]).getD (levs w P).length 0 ≤ _
      rw [get_last_app]
      exact dp

theorem work_list {I : Type} (hb : ∀ x, (bits x).length=w) (F : I → X → Bool) (lev : I → ℕ)
    (ls : List I) (P : List Gate) (hv : Valid w cap P) (b : ℕ)
    (job : ∀ Q, P <+: Q → Valid w cap Q → ∀ i ∈ ls,
      Work w cap Q b (fun R => Nonempty (Wire w bits R (F i) (lev i)))) :
    Work w cap P (ls.length*b) (fun Q => ∀ i ∈ ls, Nonempty (Wire w bits Q (F i) (lev i))) := by
  induction ls generalizing P with
  | nil =>
    simpa using (work_done hv (ret := fun Q => ∀ i ∈ ([] : List I),
      Nonempty (Wire w bits Q (F i) (lev i))) (by simp))
  | cons a t ih =>
    obtain ⟨Q,hPQ,hq,hvQ,hA⟩ := job P List.prefix_rfl hv a (by simp)
    obtain ⟨R,hQR,hr,hvR,hT⟩ := ih Q hvQ (fun U hqu hU i hi =>
      job U (hPQ.trans hqu) hU i (List.mem_cons_of_mem _ hi))
    refine ⟨R,hPQ.trans hQR,?_,hvR,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact wire_prefix hb hQR hA
      · exact hT i hi

theorem work_all {I : Type} [Fintype I] (hb : ∀ x, (bits x).length=w)
    (F : I → X → Bool) (lev : I → ℕ) (P : List Gate) (hv : Valid w cap P) (b : ℕ)
    (job : ∀ Q, P <+: Q → Valid w cap Q → ∀ i,
      Work w cap Q b (fun R => Nonempty (Wire w bits R (F i) (lev i)))) :
    Work w cap P (Fintype.card I*b) (fun Q => ∀ i, Nonempty (Wire w bits Q (F i) (lev i))) := by
  classical
  have ht := work_list hb F lev (Finset.univ : Finset I).toList P hv b
    (fun Q hp hq i _ => job Q hp hq i)
  simpa using ht

def joined (xs : List (X → Bool)) (x : X) : Bool := xs.any fun f => f x

theorem assemble_or (hb : ∀ x, (bits x).length=w)
    (hf : ∀ P : List Gate, Nonempty (Wire w bits P (fun _ : X => false) 0))
    (t : ℕ) {d : ℕ} (hd : d+t ≤ cap) (P : List Gate) (hp : Valid w cap P)
    (ls : List (X → Bool)) (ht : ls.length ≤ 2^t)
    (hs : ∀ f ∈ ls, Nonempty (Wire w bits P f d)) :
    Work w cap P (ls.length-1) (fun Q => Nonempty (Wire w bits Q (joined ls) (d+t))) := by
  induction t generalizing P ls with
  | zero =>
    cases ls with
    | nil =>
      exact work_done hp (wire_fit (by omega) (by intro x; rfl) (hf P))
    | cons f ls =>
      have h1 : ls.length+1 ≤ 1 := by simpa only [List.length_cons,pow_zero] using ht
      have he : ls = [] := List.length_eq_zero_iff.mp (by omega)
      subst ls
      exact work_done hp (wire_fit (by omega) (by simp [joined]) (hs f (by simp)))
  | succ t ih =>
    by_cases hn : ls.length ≤ 1
    · have hpow : 0 < (2:ℕ)^t := by positivity
      apply work_map (ih (by omega) P hp ls (hn.trans (by omega)) hs) le_rfl
      intro R _ h
      exact wire_fit (by omega) (fun _ => rfl) h
    · let l := ls.take (ls.length/2)
      let r := ls.drop (ls.length/2)
      have hsplit : l++r = ls := List.take_append_drop _ _
      have hl : l.length = ls.length/2 := by simp [l,Nat.div_le_self]
      have hr : r.length = ls.length-ls.length/2 := by simp [r]
      rw [pow_succ] at ht
      have htL : l.length ≤ 2^t := by omega
      have htR : r.length ≤ 2^t := by omega
      have subL : ∀ f ∈ l, f ∈ ls := by
        intro f hm
        rw [← hsplit]
        exact List.mem_append.mpr (Or.inl hm)
      have subR : ∀ f ∈ r, f ∈ ls := by
        intro f hm
        rw [← hsplit]
        exact List.mem_append.mpr (Or.inr hm)
      have workL := ih (by omega) P hp l htL (fun f hm => hs f (subL f hm))
      have total :
          Work w cap P ((l.length-1)+((r.length-1)+1))
            (fun Q => Nonempty (Wire w bits Q (joined ls) (d+(t+1)))) := by
        apply work_then workL
        intro Q hPQ hvQ hL
        have workR := ih (by omega) Q hvQ r htR
          (fun f hm => wire_prefix hb hPQ (hs f (subR f hm)))
        apply work_then workR
        intro R hQR hvR hR
        have hor := emit hb hvR (wire_prefix hb hQR hL) hR
          (by simpa [Nat.add_assoc] using hd : max (d+t) (d+t)+1 ≤ cap) true
        apply work_map hor le_rfl
        intro U _ h
        exact wire_fit (by simp [Nat.add_assoc]) (by intro x; rw [← hsplit]; simp [applyBool,joined]) h
      exact work_map total (by omega) (fun _ _ h => h)

theorem lay_or {I : Type} [Fintype I] (hb : ∀ x, (bits x).length=w)
    (hf : ∀ P : List Gate, Nonempty (Wire w bits P (fun _ : X => false) 0))
    (t : ℕ) {d : ℕ} (hd : d+t ≤ cap) (ht : Fintype.card I ≤ 2^t)
    (P : List Gate) (hp : Valid w cap P)
    (fs : I → X → Bool) (hs : ∀ i, Nonempty (Wire w bits P (fs i) d)) :
    Work w cap P (Fintype.card I-1)
      (fun Q => ∃ f : X → Bool, (∀ x, f x = true ↔ ∃ i, fs i x = true) ∧
        Nonempty (Wire w bits Q f (d+t))) := by
  classical
  let U := (Finset.univ : Finset I).toList.map fs
  have hU : U.length = Fintype.card I := by simp [U]
  have hWork := assemble_or hb hf t hd P hp U (hU ▸ ht)
    (fun f hm => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (show f ∈ _ from hm)
      exact hs i)
  rw [hU] at hWork
  apply work_map hWork le_rfl
  intro Q _ h
  exact ⟨joined U,fun x => by simp [joined,U,List.any_eq_true],h⟩

abbrev Menu (k : ℕ) := Fin k → F → Bool

def inputBits (L : Menu k) : List Bool :=
  (List.finRange k).flatMap (fun i => List.ofFn (fun a : Fin 3 => L i (a.val : F))) ++ [false,true]

theorem flat_len {α : Type} {n b : ℕ} (f : Fin n → Fin b → α) :
    ((List.ofFn (fun i => List.ofFn (f i))).flatten).length = n*b := by
  rw [List.length_flatten]
  simp [List.map_ofFn,List.sum_ofFn]

theorem flat_get {α : Type} {n b : ℕ} (f : Fin n → Fin b → α)
    (i : Fin n) (j : Fin b) (z : α) :
    ((List.ofFn (fun x => List.ofFn (f x))).flatten).getD (i.val*b+j.val) z = f i j := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,zero_mul,zero_add]
      rw [List.getD_append _ _ _ _ (by simpa using j.isLt)]
      rw [List.getD_eq_getElem _ _ (by simpa using j.isLt)]
      simp
    | succ i =>
      have hlen : (List.ofFn (f 0)).length = b := List.length_ofFn
      have hle : (List.ofFn (f 0)).length ≤ (i.val+1)*b+j.val := by
        rw [hlen,Nat.add_mul]
        omega
      simp only [List.getD_eq_getElem?_getD,Fin.val_succ]
      rw [List.getElem?_append_right hle,hlen,
        show (i.val+1)*b+j.val-b = i.val*b+j.val by rw [Nat.add_mul]; omega]
      simpa only [List.getD_eq_getElem?_getD] using ih (fun i => f i.succ) i

theorem bits_eq (L : Menu k) :
    inputBits L =
      (List.ofFn (fun i : Fin k => List.ofFn (fun a : Fin 3 => L i (a.val : F)))).flatten ++ [false,true] := by
  have hf {α β : Type} (l : List α) (f : α → List β) :
      l.flatMap f = (l.map f).flatten := by
    induction l <;> simp [*]
  simp only [inputBits,hf,List.finRange,List.map_ofFn,Function.comp_apply]
  rfl

def width (k : ℕ) := 3*k+2

theorem bits_len (L : Menu k) : (inputBits L).length = width k := by
  rw [bits_eq,List.length_append,flat_len]
  simp [width,Nat.mul_comm]

theorem input_wire (P : List Gate) (i : Fin k) (a : F) :
    Nonempty (Wire (width k) inputBits P (fun L => L i a) 0) := by
  let j : Fin 3 := ⟨a.val,ZMod.val_lt a⟩
  have hN : i.val*3+j.val < k*3 := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  apply wire_fit (a := 0) (by rfl) _ (raw_wire bits_len P (i.val*3+j.val) (by unfold width; omega))
  intro x
  rw [bits_eq,List.getD_append _ _ _ _ (by rwa [flat_len]),flat_get]
  simp [j,ZMod.natCast_zmod_val]

theorem fixed_wire (P : List Gate) (b : Bool) :
    Nonempty (Wire (width k) inputBits P (fun _ : Menu k => b) 0) := by
  let j := if b then 1 else 0
  have hj : j < 2 := by cases b <;> decide
  apply wire_fit (a := 0) (by rfl) _ (raw_wire bits_len P (k*3+j) (by unfold width; omega))
  intro x
  rw [bits_eq]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [flat_len]; omega),flat_len,
    show k*3+j-k*3=j by omega]
  cases b <;> rfl

noncomputable def test (p : Prop) : Bool := @decide p (Classical.propDecidable p)

theorem test_iff (p : Prop) : test p = true ↔ p := by simp [test]

theorem equalBool (a b : Bool) (h : a = true ↔ b = true) : a=b := by
  cases a <;> cases b <;> simp_all

section Trellis

variable {Q : Type} [AddCommGroup Q] [Fintype Q]
variable (δ : Fin k → F → Q) (R : Q → Prop)

def accum (U : Finset (Fin k)) (x : Vec k) : Q :=
  ∑ i ∈ U, δ i (x i)

def enabled (U : Finset (Fin k)) (L : Menu k) (x : Vec k) : Prop :=
  ∀ i ∈ U, L i (x i) = true

def feas (U : Finset (Fin k)) (L : Menu k) (P : Q → Prop) : Prop :=
  ∃ x : Vec k, enabled U L x ∧ P (accum δ U x)

theorem remove_one {i : Fin k} {U : Finset (Fin k)} (hi : i∉U)
    (L : Menu k) (P : Q → Prop) :
    feas δ (insert i U) L P ↔
      ∃ a : F, L i a = true ∧ feas δ U L (fun q => P (δ i a+q)) := by
  constructor
  · rintro ⟨x,hx,hP⟩
    refine ⟨x i,hx i (mem_insert_self _ _),x,fun j hj => hx j (mem_insert_of_mem hj),?_⟩
    simpa only [accum, sum_insert hi] using hP
  · rintro ⟨a,ha,x,hx,hP⟩
    let y := Function.update x i a
    have hit : y i = a := by simp [y]
    have same (j : Fin k) (hj : j ∈ U) : y j = x j := by
      apply Function.update_of_ne
      intro he
      subst j
      exact hi hj
    have sumY : accum δ U y = accum δ U x :=
      sum_congr rfl fun j hj => congrArg (δ j) (same j hj)
    refine ⟨y,?_ ,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa only [hit] using ha
      · exact same j hj ▸ hx j hj
    · have he : accum δ (insert i U) y = δ i a + accum δ U x := by
        unfold accum at *
        rw [sum_insert hi,hit,sumY]
      exact he ▸ hP

def firstSites (k n : ℕ) : Finset (Fin k) := univ.filter (fun i => i.val < n)
def lastSites (k n : ℕ) : Finset (Fin k) := univ.filter (fun i => n ≤ i.val)

theorem mem_first {n : ℕ} (i : Fin k) : i ∈ firstSites k n ↔ i.val < n := by simp [firstSites]
theorem mem_last {n : ℕ} (i : Fin k) : i ∈ lastSites k n ↔ n ≤ i.val := by simp [lastSites]

theorem first_insert (i : Fin k) :
    firstSites k (i.val+1) = insert i (firstSites k i.val) := by
  ext j
  simp only [mem_first,mem_insert,← Fin.val_inj]
  omega

theorem last_insert (i : Fin k) :
    lastSites k i.val = insert i (lastSites k (i.val+1)) := by
  ext j
  simp only [mem_last,mem_insert,← Fin.val_inj]
  omega

def front (n : ℕ) (q : Q) (L : Menu k) :=
  feas δ (firstSites k n) L (fun t => t = q)

def back (n : ℕ) (q : Q) (L : Menu k) :=
  feas δ (lastSites k n) L (fun t => R (q+t))

theorem front_zero (q : Q) (L : Menu k) : front δ 0 q L ↔ q = 0 := by
  have h : firstSites k 0 = ∅ := by ext; simp [mem_first]
  unfold front feas
  rw [h]
  constructor
  · rintro ⟨x,_,hx⟩
    simpa only [accum,sum_empty] using hx.symm
  · intro hq
    exact ⟨0,by simp [enabled],by simp [accum,hq]⟩

theorem back_end (q : Q) (L : Menu k) : back δ R k q L ↔ R q := by
  have h : lastSites k k = ∅ := by ext i; simp [mem_last,i.isLt.not_ge]
  simp [back,h,feas,enabled,accum]

theorem front_step (i : Fin k) (q : Q) (L : Menu k) :
    front δ (i.val+1) q L ↔
      ∃ a, L i a = true ∧ front δ i.val (q-δ i a) L := by
  unfold front
  rw [first_insert,remove_one δ (by simp [mem_first])]
  simp only [feas, add_comm (δ i _), ← eq_sub_iff_add_eq]

theorem back_step (i : Fin k) (q : Q) (L : Menu k) :
    back δ R i.val q L ↔
      ∃ a, L i a = true ∧ back δ R (i.val+1) (q+δ i a) L := by
  unfold back
  rw [last_insert,remove_one δ (by simp [mem_last])]
  simp [add_assoc]

theorem full_accum (i : Fin k) (x : Vec k) :
    accum δ univ x = accum δ (firstSites k i.val) x + δ i (x i) +
      accum δ (lastSites k (i.val+1)) x := by
  have hi : i ∉ lastSites k (i.val+1) := by simp [mem_last]
  have hd : Disjoint (firstSites k i.val) (insert i (lastSites k (i.val+1))) := by
    rw [Finset.disjoint_left]
    intro j hj hJ
    have hLt := (mem_first j).mp hj
    rcases mem_insert.mp hJ with rfl|hm
    · exact (lt_irrefl _) hLt
    · exact (Nat.not_lt_of_ge (by exact (Nat.le_succ _).trans ((mem_last j).mp hm))) hLt
  have he : firstSites k i.val ∪ insert i (lastSites k (i.val+1)) = univ := by
    ext j
    refine ⟨fun _ => mem_univ _,fun _ => ?_⟩
    by_cases hl : j.val < i.val
    · exact mem_union_left _ ((mem_first j).mpr hl)
    · by_cases hji : j = i
      · subst j
        exact mem_union_right _ (mem_insert_self _ _)
      · have hv : j.val ≠ i.val := fun e => hji (Fin.ext e)
        have hm : j ∈ lastSites k (i.val+1) := (mem_last j).mpr (by omega)
        exact mem_union_right _ (mem_insert_of_mem hm)
  unfold accum
  conv_lhs => rw [← he,sum_union hd,sum_insert hi]
  abel

def replacement (i : Fin k) (a : F) (L : Menu k) : Prop :=
  ∃ x : Vec k, x i = a ∧ (∀ j, j ≠ i → L j (x j) = true) ∧ R (accum δ univ x)

theorem replacement_cut (i : Fin k) (a : F) (L : Menu k) :
    replacement δ R i a L ↔
      ∃ q : Q, front δ i.val q L ∧ back δ R (i.val+1) (q+δ i a) L := by
  constructor
  · rintro ⟨x,hi,hw,hR⟩
    refine ⟨accum δ (firstSites k i.val) x, ⟨x,?_,rfl⟩, ⟨x,?_,?_⟩⟩
    · exact fun j hj => hw j (fun h => by subst j; exact (lt_irrefl _) ((mem_first i).mp hj))
    · exact fun j hj => hw j (fun h => by subst j; have := (mem_last i).mp hj; omega)
    · simpa only [full_accum δ i x,hi] using hR
  · rintro ⟨q,⟨x,hx,hq⟩,⟨y,hy,hR⟩⟩
    let z : Vec k := fun j => if j.val < i.val then x j else if j=i then a else y j
    have hzi : z i = a := by simp [z]
    have zL (j : Fin k) (hj : j ∈ firstSites k i.val) : z j = x j := by
      simp only [z,ite_eq_left ((mem_first j).mp hj)]
    have zR (j : Fin k) (hj : j ∈ lastSites k (i.val+1)) : z j = y j := by
      have hge := (mem_last j).mp hj
      have hne : j ≠ i := fun h => by subst j; omega
      have hlt : ¬j.val < i.val := by omega
      simp only [z,ite_eq_right hlt,ite_eq_right hne]
    refine ⟨z,hzi,?_,?_⟩
    · intro j hj
      by_cases hlt : j.val < i.val
      · have hm := (mem_first j).mpr hlt
        rw [zL j hm]
        exact hx j hm
      · have hne : j.val ≠ i.val := fun he => hj (Fin.ext he)
        have hm : j ∈ lastSites k (i.val+1) := (mem_last j).mpr (by omega)
        rw [zR j hm]
        exact hy j hm
    · have heL : accum δ (firstSites k i.val) z = q :=
        (sum_congr rfl fun j hj => congrArg (δ j) (zL j hj)).trans hq
      have heR : accum δ (lastSites k (i.val+1)) z = accum δ (lastSites k (i.val+1)) y :=
        sum_congr rfl fun j hj => congrArg (δ j) (zR j hj)
      rw [full_accum δ i z,heL,heR,hzi]
      exact hR

theorem back_zero (L : Menu k) : back δ R 0 0 L ↔
    ∃ x : Vec k, (∀ j, L j (x j) = true) ∧ R (accum δ univ x) := by
  have h : lastSites k 0 = univ := by ext; simp [mem_last]
  simp [back,feas,h,enabled]

end Trellis

theorem site_layer (i : Fin k) (pre : F → Menu k → Prop) (target : Menu k → Prop)
    (shape : ∀ L, target L ↔ ∃ a, L i a = true ∧ pre a L)
    {cap d : ℕ} (hd : d+3 ≤ cap) (P : List Gate) (hp : Valid (width k) cap P)
    (hw : ∀ a, Nonempty (Wire (width k) inputBits P (fun L => test (pre a L)) d)) :
    Work (width k) cap P 5 (fun T => Nonempty (Wire (width k) inputBits T
      (fun L => test (target L)) (d+3))) := by
  let f (a : F) (L : Menu k) := L i a && test (pre a L)
  have cardF : Fintype.card F = 3 := ZMod.card 3
  have wA : Work (width k) cap P 3
      (fun T => ∀ a, Nonempty (Wire (width k) inputBits T (f a) (d+1))) := by
    have wA := work_all bits_len f (fun _ => d+1) P hp 1 (fun T hPT ht a => by
      have wG := emit bits_len ht (input_wire T i a) (wire_prefix bits_len hPT (hw a))
        (by simp; omega : max 0 d+1 ≤ cap) false
      exact work_map wG le_rfl (fun _ _ h => wire_fit (by simp) (fun _ => rfl) h))
    simpa only [cardF,mul_one] using wA
  have wT : Work (width k) cap P (3+2)
      (fun T => Nonempty (Wire (width k) inputBits T (fun L => test (target L)) (d+3))) := by
    apply work_then wA
    intro T _ ht hT
    have wO := lay_or bits_len (fun T => fixed_wire T false) (I := F) 2
      (by omega : d+1+2 ≤ cap) (by rw [cardF]; decide) T ht f hT
    apply work_map wO (by rw [cardF])
    intro U _ h
    obtain ⟨g,hg,hw⟩ := h
    apply wire_fit (by omega) _ hw
    intro L
    apply equalBool
    simpa only [f,Bool.and_eq_true,test_iff,shape L] using hg L
  exact wT

theorem chain_build {Q : Type} [Fintype Q] (S : ℕ → Q → Menu k → Prop)
    (base : ∀ q, ∃ H : Prop, ∀ L, S 0 q L ↔ H)
    (step : ∀ n < k, ∃ (i : Fin k) (δ : Q → F → Q), ∀ q L,
      S (n+1) q L ↔ ∃ a, L i a = true ∧ S n (δ q a) L)
    {cap : ℕ} (hcap : 3*k ≤ cap) (P : List Gate) (hp : Valid (width k) cap P)
    (n : ℕ) (hn : n ≤ k) :
    Work (width k) cap P (n*(Fintype.card Q*5))
      (fun T => ∀ j ≤ n, ∀ q, Nonempty (Wire (width k) inputBits T (fun L => test (S j q L)) (3*j))) := by
  induction n with
  | zero =>
    simp only [zero_mul]
    apply work_done hp
    intro j hj q
    have hz : j=0 := Nat.eq_zero_of_le_zero hj
    subst j
    obtain ⟨H,hH⟩ := base q
    apply wire_fit (by simp) _ (fixed_wire P (test H))
    intro L
    exact equalBool _ _ ((test_iff H).trans ((hH L).symm.trans (test_iff _).symm))
  | succ n ih =>
    have hnk : n < k := hn
    have wP := ih hnk.le
    obtain ⟨i,δ,he⟩ := step n hnk
    rw [Nat.succ_mul]
    apply work_then wP
    intro T _ ht hT
    have wF : Work (width k) cap T (Fintype.card Q*5)
        (fun U => ∀ q, Nonempty (Wire (width k) inputBits U
          (fun L => test (S (n+1) q L)) (3*(n+1)))) :=
      work_all bits_len (fun q L => test (S (n+1) q L)) (fun _ => 3*(n+1)) T ht 5
      (fun U hTU hu q => by
        have wG := site_layer i (fun a L => S n (δ q a) L) (S (n+1) q) (he q)
          (by omega : 3*n+3 ≤ cap) U hu
          (fun a => wire_prefix bits_len hTU (hT n le_rfl (δ q a)))
        exact work_map wG le_rfl (fun _ _ h => wire_fit (by omega) (fun _ => rfl) h))
    apply work_map wF le_rfl
    intro U hTU hU j hj q
    by_cases he : j = n+1
    · subst j
      exact hU q
    · exact wire_prefix bits_len hTU (hT _ (by omega) q)

section Wiring

variable {Q : Type} [AddCommGroup Q] [Fintype Q]
variable (δ : Fin k → F → Q) (R : Q → Prop)

theorem out_work (h : ℕ) (hQ : Fintype.card Q ≤ 2^(2*h)) (P : List Gate)
    (hp : Valid (width k) (3*k+2*h+1) P)
    (hF : ∀ j ≤ k, ∀ q, Nonempty (Wire (width k) inputBits P
      (fun L => test (front δ j q L)) (3*j)))
    (hB : ∀ j ≤ k, ∀ q, Nonempty (Wire (width k) inputBits P
      (fun L => test (back δ R (k-j) q L)) (3*j)))
    (i : Fin k) (a : F) :
    Work (width k) (3*k+2*h+1) P (2*Fintype.card Q)
      (fun T => Nonempty (Wire (width k) inputBits T
        (fun L => test (replacement δ R i a L)) (3*k+2*h+1))) := by
  let cap := 3*k+2*h+1
  let f (q : Q) (L : Menu k) :=
    test (front δ i.val q L) && test (back δ R (i.val+1) (q+δ i a) L)
  have hPre q : Nonempty (Wire (width k) inputBits P (fun L => test (front δ i.val q L)) (3*k)) :=
    wire_fit (by have := i.isLt; omega) (fun _ => rfl) (hF i.val i.isLt.le q)
  have hPost q : Nonempty (Wire (width k) inputBits P
      (fun L => test (back δ R (i.val+1) (q+δ i a) L)) (3*k)) := by
    have hj : k-(i.val+1) ≤ k := Nat.sub_le _ _
    have hval : k-(k-(i.val+1)) = i.val+1 := by have := i.isLt; omega
    apply wire_fit (by omega) _ (hB _ hj (q+δ i a))
    intro L
    rw [hval]
  have wA : Work (width k) cap P (Fintype.card Q)
      (fun T => ∀ q, Nonempty (Wire (width k) inputBits T (f q) (3*k+1))) := by
    have h := work_all bits_len f (fun _ => 3*k+1) P hp 1 fun T hPT ht q => by
      have wg := emit bits_len ht (wire_prefix bits_len hPT (hPre q))
        (wire_prefix bits_len hPT (hPost q)) (by simp [cap]) false
      exact work_map wg le_rfl (fun _ _ hh => wire_fit (by simp) (fun _ => rfl) hh)
    simpa only [mul_one] using h
  have wT : Work (width k) cap P (Fintype.card Q+(Fintype.card Q-1))
      (fun T => Nonempty (Wire (width k) inputBits T
        (fun L => test (replacement δ R i a L)) cap)) := by
    apply work_then wA
    intro T _ ht hT
    have wO := lay_or bits_len (fun T => fixed_wire T false) (2*h)
      (by simp [cap]; omega : 3*k+1+2*h ≤ cap) hQ T ht f hT
    apply work_map wO le_rfl
    intro U _ h
    obtain ⟨g,hg,hu⟩ := h
    apply wire_fit (by simp [cap]; omega) _ hu
    intro L
    apply equalBool
    simpa only [f,Bool.and_eq_true,test_iff,replacement_cut δ R i a L] using hg L
  exact work_map wT (by omega) (fun _ _ h => h)

theorem trellis (h : ℕ) (hQ : Fintype.card Q ≤ 2^(2*h)) :
    ∃ (C : Circuit) (tap : Fin k → F → ℕ),
      Monotone2 C ∧ ReadsBack (width k) C ∧ C.output < width k + C.size ∧
      (∀ i a, tap i a < width k+C.size) ∧
      C.size ≤ 16*k*Fintype.card Q ∧
      (∀ v ∈ C.depths (width k), v ≤ 3*k+2*h+1) ∧
      ∀ L : Menu k,
        ((C.wires (inputBits L)).getD C.output false = true ↔
          ∃ x : Vec k, (∀ j, L j (x j) = true) ∧ R (accum δ univ x)) ∧
        ∀ i a, (C.wires (inputBits L)).getD (tap i a) false = true ↔ replacement δ R i a L := by
  classical
  let cap := 3*k+2*h+1
  have hcap : 3*k ≤ cap := by unfold cap; omega
  have wF : Work (width k) cap [] (k*(Fintype.card Q*5))
      (fun T => ∀ j ≤ k, ∀ q, Nonempty (Wire (width k) inputBits T
        (fun L => test (front δ j q L)) (3*j))) :=
    chain_build (front δ) (fun q => ⟨q=0,front_zero δ q⟩)
      (fun n hn => ⟨⟨n,hn⟩,fun q a => q-δ ⟨n,hn⟩ a,front_step δ ⟨n,hn⟩⟩)
      hcap [] (empty_valid _ _) k le_rfl
  obtain ⟨T,_,hLen,hT,hF⟩ := wF
  have bstep (n : ℕ) (hn : n<k) : ∃ (i : Fin k) (d : Q → F → Q), ∀ q L,
      back δ R (k-(n+1)) q L ↔
        ∃ a, L i a = true ∧ back δ R (k-n) (d q a) L := by
    let i : Fin k := ⟨k-(n+1),by omega⟩
    have he : i.val+1 = k-n := by change k-(n+1)+1 = k-n; omega
    exact ⟨i,fun q a => q+δ i a,fun q L => by simpa only [he] using back_step δ R i q L⟩
  have wB := chain_build (fun n => back δ R (k-n))
    (fun q => ⟨R q,fun L => by simpa using back_end δ R q L⟩) bstep hcap T hT k le_rfl
  obtain ⟨U,hTU,hUL,hU,hB⟩ := wB
  have wO := work_all (I := Fin k × F) bits_len (fun j L => test (replacement δ R j.1 j.2 L))
    (fun _ => cap) U hU (2*Fintype.card Q) fun G hG hValid j =>
      out_work δ R h hQ G hValid
        (fun n hn q => wire_prefix bits_len (hTU.trans hG) (hF n hn q))
        (fun n hn q => wire_prefix bits_len hG (hB n hn q)) j.1 j.2
  obtain ⟨G,hUG,hGL,hValid,hW⟩ := wO
  have hmain := wire_prefix bits_len hUG (hB k le_rfl (0:Q))
  rw [Nat.sub_self] at hmain
  obtain ⟨main⟩ := hmain
  let pick (i : Fin k) (a : F) := Classical.choice (hW (i,a))
  let C : Circuit := ⟨G,main.index⟩
  refine ⟨C,fun i a => (pick i a).index,hValid.1,hValid.2.1,main.live,
    fun i a => (pick i a).live,?_,hValid.2.2,?_⟩
  · change G.length ≤ _
    have cc : Fintype.card (Fin k × F) = k*3 := by simp [ZMod.card]
    rw [cc] at hGL
    simp only [List.length_nil,zero_add] at hLen
    calc
      _ ≤ k*(Fintype.card Q*5)+k*(Fintype.card Q*5)+(k*3)*(2*Fintype.card Q) := by omega
      _ = _ := by ring
  · intro L
    constructor
    · change (vals G (inputBits L)).getD main.index false = true ↔ _
      rw [main.eval,test_iff,back_zero]
    · intro i a
      change (vals G (inputBits L)).getD (pick i a).index false = true ↔ _
      rw [(pick i a).eval,test_iff]

end Wiring

theorem module_card (H : Submodule F (Vec k)) [Fintype (Vec k ⧸ H)] :
    Fintype.card (Vec k ⧸ H) = 3^(k-Module.finrank F H) := by
  have h := H.finrank_quotient_add_finrank
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  have hr : Module.finrank F (Vec k ⧸ H) = k-Module.finrank F H := by omega
  rw [Module.card_eq_pow_finrank (K := F),ZMod.card,hr]

theorem solve (p : Fin k → Vec d) (H : Submodule F (Vec k))
    (hH : ∀ T : Submodule F (Vec k), stable (cols p) T → H ≤ T) :
    let h := k-Module.finrank F H
    ∃ (C : Circuit) (tap : Fin k → F → ℕ),
      Monotone2 C ∧ ReadsBack (width k) C ∧ C.output < width k+C.size ∧
      (∀ i a, tap i a < width k+C.size) ∧ C.size ≤ 16*k*3^h ∧
      (∀ v ∈ C.depths (width k), v ≤ 3*k+2*h+1) ∧
      ∀ L : Menu k,
        ((C.wires (inputBits L)).getD C.output false = true ↔
          ∃ c : Vec d → F, legalColor c ∧ ∀ i, L i (c (p i)) = true) ∧
        ∀ i a, (C.wires (inputBits L)).getD (tap i a) false = true ↔
          ∃ c : Vec d → F, legalColor c ∧ c (p i) = a ∧ ∀ j, j ≠ i → L j (c (p j)) = true := by
  classical
  let Q := Vec k ⧸ H
  letI : Fintype Q := Fintype.ofFinite Q
  let h := k-Module.finrank F H
  let δ (i : Fin k) (a : F) : Q := H.mkQ (Pi.single i a)
  let R (q : Q) : Prop := ∃ v ∈ profiles (cols p), H.mkQ v = q
  have hQ : Fintype.card Q = 3^h := module_card H
  have hBound : Fintype.card Q ≤ 2^(2*h) := by
    rw [hQ,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) h
  obtain ⟨C,tap,hM,hBack,hO,hT,hSz,hD,hSol⟩ := trellis δ R h hBound
  have spec (x : Vec k) : R (accum δ univ x) ↔
      ∃ c : Vec d → F, legalColor c ∧ ∀ j, c (p j) = x j := by
    have hx : accum δ univ x = H.mkQ x := by
      change (∑ i, H.mkQ (Pi.single i (x i))) = H.mkQ x
      rw [← map_sum,single_sum]
    rw [hx]
    exact (residue_iff (cols p) H hH x).trans (profiles_iff_color p x)
  refine ⟨C,tap,hM,hBack,hO,hT,by simpa only [hQ] using hSz,hD,?_⟩
  intro L
  obtain ⟨hFull,hOne⟩ := hSol L
  constructor
  · rw [hFull]
    constructor
    · rintro ⟨x,hx,hP⟩
      obtain ⟨c,hc,he⟩ := (spec x).mp hP
      exact ⟨c,hc,fun j => (he j).symm ▸ hx j⟩
    · rintro ⟨c,hc,hL⟩
      exact ⟨_,hL,(spec _).mpr ⟨c,hc,fun _ => rfl⟩⟩
  · intro i a
    rw [hOne]
    constructor
    · rintro ⟨x,hxi,hx,hP⟩
      obtain ⟨c,hc,he⟩ := (spec x).mp hP
      exact ⟨c,hc,(he i).trans hxi,fun j hj => (he j).symm ▸ hx j hj⟩
    · rintro ⟨c,hc,ha,hL⟩
      exact ⟨_,ha,hL,(spec _).mpr ⟨c,hc,fun _ => rfl⟩⟩

theorem update_irrel {n : ℕ} (D E : DecidableEq (Fin n)) (x : Vec n) (i : Fin n) (a : F) :
    @Function.update (Fin n) (fun _ => F) D x i a = @Function.update (Fin n) (fun _ => F) E x i a := by
  rw [Subsingleton.elim D E]

end PEqualNP.Outside.L_lib_1718_aux

theorem PEqualNP.Outside.L_lib_1718 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d k : Nat) (p : Fin k → (Fin d → ZMod 3)),
  let V := Fin k → ZMod 3
  let A := fun (j : Fin d) (i : Fin k) => p i j
  let stable := fun (H : Submodule (ZMod 3) V) =>
    ∀ i j, i ≠ j → (A i - A j ∈ H ∨ A i + A j ∈ H) → A i ∈ H
  ∀ H : Submodule (ZMod 3) V, stable H →
    (∀ T : Submodule (ZMod 3) V, stable T → H ≤ T) →
    let h := k - Module.finrank (ZMod 3) H
    let width := 3*k+2
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ZMod 3 → Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack width C ∧
      C.output < width+C.size ∧ (∀ i a, tap i a < width+C.size) ∧
      C.size ≤ 16*k*3^h ∧ (∀ v ∈ C.depths width, v ≤ 3*k+2*h+1) ∧
      ∀ L : Fin k → ZMod 3 → Bool,
        let bits := (List.finRange k).flatMap (fun i => List.ofFn (fun a : Fin 3 => L i (a.val : ZMod 3)))
        let ws := C.wires (bits ++ [false,true])
        let good := fun (c : (Fin d → ZMod 3) → ZMod 3) =>
          c 0 = 0 ∧ ∀ x j, c x ≠ c (Function.update x j (x j + 1))
        (ws.getD C.output false = true ↔ ∃ c, good c ∧ ∀ i, L i (c (p i)) = true) ∧
        ∀ i a, ws.getD (tap i a) false = true ↔
          ∃ c, good c ∧ c (p i) = a ∧ ∀ j, j ≠ i → L j (c (p j)) = true := by
  intro d k p V A stable H _ hH h width
  obtain ⟨C,tap,hM,hB,hO,hTap,hN,hD,hSol⟩ := PEqualNP.Outside.L_lib_1718_aux.solve p H hH
  refine ⟨C,tap,hM,hB,hO,hTap,hN,hD,?_⟩
  intro L bits ws good
  have hgood (c : (Fin d → ZMod 3) → ZMod 3) :
      good c ↔ PEqualNP.Outside.L_lib_1718_aux.legalColor c := by
    dsimp only [good, PEqualNP.Outside.L_lib_1718_aux.legalColor]
    constructor <;> rintro ⟨hzero,hstep⟩ <;> refine ⟨hzero,?_⟩
    all_goals
      intro x j hh
      exact hstep x j (hh.trans (congrArg c
        (PEqualNP.Outside.L_lib_1718_aux.update_irrel _ _ x j (x j+1))))
  have hws : ws = C.wires (PEqualNP.Outside.L_lib_1718_aux.inputBits L) := rfl
  rw [hws]
  simp only [hgood]
  exact hSol L
