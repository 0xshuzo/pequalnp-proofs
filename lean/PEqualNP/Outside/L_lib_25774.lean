import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25774_aux

abbrev Formula := List (List ℕ)
abbrev Assignment := ℕ → Bool

def value (A : Assignment) (l : ℕ) : Bool := A (l/2) != (l%2==1)

def sat (A : Assignment) (L : List ℕ) : Prop :=
  ∃ p : ℕ, p < L.length ∧ ∃ q : ℕ, q < L.length ∧ value A (L.getD p 0)≠value A (L.getD q 0)

def Good (F : Formula) := ∃ A : Assignment, ∀ c : ℕ, c < F.length → sat A (F.getD c [])

lemma getMap {α β : Type} {l : List α} (f : α → β) {i : ℕ} (h : i < l.length)
    (d : β) (e : α) : (l.map f).getD i d = f (l.getD i e) := by
  rw [List.getD_eq_getElem (l.map f) d (by simpa using h), List.getD_eq_getElem l e h, List.getElem_map]

lemma getRange {i n : ℕ} (h : i < n) : (List.range n).getD i 0 = i := by
  rw [List.getD_eq_getElem (List.range n) 0 (by simpa using h),List.getElem_range]

lemma pairSat (A : Assignment) (l r : Nat) :
    sat A [l,r] ↔ value A l≠value A r := by
  constructor
  · rintro ⟨p,hp,q,hq,hn⟩
    have hp' : p<2 := hp
    have hq' : q<2 := hq
    interval_cases p <;> interval_cases q <;> simp_all [Ne.symm]
  · exact fun h => ⟨0,(by decide : (0:Nat) < 2),1,(by decide : (1:Nat) < 2),h⟩

def sign (g : Bool) : Nat := if g then 1 else 0

def code (v s : Nat) := 2*v+s

lemma value_code (A : Assignment) (v s : Nat) (hs : s<2) :
    value A (code v s)= (A v != (s==1)) := by
  unfold value code
  rw [show (2*v+s)/2=v by omega, show (2*v+s)%2=s by omega]

lemma beq_parity (s : Nat) (hs : s<2) (g : Bool) :
    (((s+sign g)%2)==1) = ((s==1) != g) := by
  interval_cases s <;> cases g <;> decide

lemma transport_first (A B : Assignment) (l v : Nat) (h : B v=A (l/2)) :
    value B (code v (l%2)) = value A l := by
  rw [value_code B _ _ (Nat.mod_lt _ (by decide)),h]
  rfl

lemma transport_second (A B : Assignment) (l v : Nat) (g : Bool)
    (he : B v=(A (l/2) != g)) :
    value B (code v ((l%2+sign g)%2)) = value A l := by
  rw [value_code B _ _ (Nat.mod_lt _ (by decide)),beq_parity _ (Nat.mod_lt _ (by decide)),he]
  unfold value
  cases A (l/2) <;> cases (l%2==1) <;> cases g <;> decide

lemma first_connect (B : Assignment) (v u : Nat) :
    sat B [code v 0,code u 1] ↔ B v=B u := by
  rw [pairSat,value_code B _ _ (by decide),value_code B _ _ (by decide)]
  cases B v <;> cases B u <;> decide

lemma second_connect (B : Assignment) (v u : Nat) (g : Bool) :
    sat B [code v 0,code u (if g then 0 else 1)] ↔ B v=(B u != g) := by
  cases g <;> rw [pairSat,value_code B _ _ (by decide),value_code B _ _ (by decide)] <;>
    cases B v <;> cases B u <;> decide

lemma mismatch_bit (a b : Bool) : a=(b != (a != b)) := by cases a <;> cases b <;> decide

structure Sketch where
  Cl : Formula
  Cr : Formula
  n : Nat

namespace Sketch

variable (S : Sketch)

def m := S.Cl.length
def k := S.Cr.length
def len (c : Nat) := (S.Cl.getD c []).length
def lit (c p : Nat) := (S.Cl.getD c []).getD p 0
def xc (s : Nat) := (S.Cr.getD s []).getD 0 0
def xp (s : Nat) := (S.Cr.getD s []).getD 1 0
def yc (s : Nat) := (S.Cr.getD s []).getD 2 0
def yp (s : Nat) := (S.Cr.getD s []).getD 3 0

def atX (c p s : Nat) := S.xc s=c ∧ S.xp s=p
def atY (c p s : Nat) := S.yc s=c ∧ S.yp s=p

def oldX (s : Nat) := S.lit (S.xc s) (S.xp s)
def oldY (s : Nat) := S.lit (S.yc s) (S.yp s)

def Bounded := ∀ c<S.m,∀ p<S.len c,S.lit c p/2<S.n

def Valid := ∀ s<S.k,
  S.xc s<S.m ∧ S.xp s<S.len (S.xc s) ∧ S.yc s<S.m ∧ S.yp s<S.len (S.yc s) ∧
  ¬ (S.xc s=S.yc s ∧ S.xp s=S.yp s)

def Unique := ∀ s<S.k,∀ r<S.k,s≠r →
  ¬(S.xc s=S.xc r ∧ S.xp s=S.xp r) ∧
  ¬(S.yc s=S.yc r ∧ S.yp s=S.yp r) ∧
  ¬(S.xc s=S.yc r ∧ S.xp s=S.yp r)

def gbit (A : Assignment) (s : Nat) := A (S.oldX s/2) != A (S.oldY s/2)

def first (s : Nat) := code (S.n+s) (S.oldX s%2)
def second (g : Nat → Bool) (s : Nat) := code (S.n+s) ((S.oldY s%2+sign (g s))%2)
def joinX (s : Nat) := [code (S.n+s) 0,code (S.oldX s/2) 1]
def joinY (g : Nat → Bool) (s : Nat) := [code (S.n+s) 0,code (S.oldY s/2) (if g s then 0 else 1)]

def IsResult (g : Nat → Bool) (F : Formula) :=
  F.length=S.m+2*S.k ∧
  (∀ c<S.m,(F.getD c []).length=S.len c ∧ ∀ p<S.len c,
     (∀ s<S.k,¬S.atX c p s ∧ ¬S.atY c p s) → (F.getD c []).getD p 0=S.lit c p) ∧
  ∀ s<S.k, (F.getD (S.xc s) []).getD (S.xp s) 0=S.first s ∧
    (F.getD (S.yc s) []).getD (S.yp s) 0=S.second g s ∧
    F.getD (S.m+2*s) []=S.joinX s ∧ F.getD (S.m+2*s+1) []=S.joinY g s

lemma X_unique (h : S.Unique) {c p s r : Nat} (hs : s<S.k) (hr : r<S.k)
    (hx : S.atX c p s) (hy : S.atX c p r) : s=r := by
  by_contra hn
  exact (h s hs r hr hn).1 ⟨hx.1.trans hy.1.symm,hx.2.trans hy.2.symm⟩

lemma Y_unique (h : S.Unique) {c p s r : Nat} (hs : s<S.k) (hr : r<S.k)
    (hx : S.atY c p s) (hy : S.atY c p r) : s=r := by
  by_contra hn
  exact (h s hs r hr hn).2.1 ⟨hx.1.trans hy.1.symm,hx.2.trans hy.2.symm⟩

lemma XY_excl (hV : S.Valid) (h : S.Unique) {c p s r : Nat} (hs : s<S.k) (hr : r<S.k)
    (hx : S.atX c p s) (hy : S.atY c p r) : False := by
  have he := And.intro (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)
  by_cases hn : s=r
  · subst r
    exact (hV s hs).2.2.2.2 he
  · exact (h s hs r hr hn).2.2 he

noncomputable def replacement (g : Nat → Bool) (c p : Nat) : Nat := by
  classical
  exact if h : ∃ s<S.k,S.atX c p s then S.first (Classical.choose h)
    else if h : ∃ s<S.k,S.atY c p s then S.second g (Classical.choose h) else S.lit c p

lemma replaceX (hU : S.Unique) (g : Nat → Bool) {s : Nat} (hs : s<S.k) :
    S.replacement g (S.xc s) (S.xp s)=S.first s := by
  classical
  have h : ∃ r<S.k,S.atX (S.xc s) (S.xp s) r := ⟨s,hs,rfl,rfl⟩
  unfold replacement
  rw [dif_pos h,S.X_unique hU (Classical.choose_spec h).1 hs (Classical.choose_spec h).2 ⟨rfl,rfl⟩]

lemma replaceY (hV : S.Valid) (hU : S.Unique) (g : Nat → Bool) {s : Nat} (hs : s<S.k) :
    S.replacement g (S.yc s) (S.yp s)=S.second g s := by
  classical
  have h : ∃ r<S.k,S.atY (S.yc s) (S.yp s) r := ⟨s,hs,rfl,rfl⟩
  have hx : ¬∃ r<S.k,S.atX (S.yc s) (S.yp s) r := by
    rintro ⟨r,hr,he⟩
    exact S.XY_excl hV hU hr hs he ⟨rfl,rfl⟩
  unfold replacement
  rw [dif_neg hx,dif_pos h,S.Y_unique hU (Classical.choose_spec h).1 hs (Classical.choose_spec h).2 ⟨rfl,rfl⟩]

noncomputable def firstPart (g : Nat → Bool) : Formula :=
  (List.range S.m).map (fun c => (List.range (S.len c)).map (S.replacement g c))

def lastPart (g : Nat → Bool) : Formula :=
  (List.range (2*S.k)).map (fun t => if t%2=0 then S.joinX (t/2) else S.joinY g (t/2))

noncomputable def build (g : Nat → Bool) := S.firstPart g ++ S.lastPart g

lemma build_main (g : Nat → Bool) {c : Nat} (hc : c<S.m) :
    (S.build g).getD c []=(List.range (S.len c)).map (S.replacement g c) := by
  have h : c<(S.firstPart g).length := by simpa [firstPart] using hc
  unfold build
  rw [List.getD_append _ _ _ _ h]
  unfold firstPart
  rw [getMap _ (by simpa using hc) _ 0,getRange hc]

lemma build_tail (g : Nat → Bool) {t : Nat} (ht : t<2*S.k) :
    (S.build g).getD (S.m+t) []=if t%2=0 then S.joinX (t/2) else S.joinY g (t/2) := by
  have hn : (S.firstPart g).length=S.m := by simp [firstPart]
  unfold build
  rw [List.getD_append_right _ _ _ _ (by omega),hn,Nat.add_sub_cancel_left]
  unfold lastPart
  rw [getMap _ (by simpa using ht) _ 0,getRange ht]

lemma build_result (hV : S.Valid) (hU : S.Unique) (g : Nat → Bool) : S.IsResult g (S.build g) := by
  classical
  have entry {c p : Nat} (hc : c<S.m) (hp : p<S.len c) :
      ((S.build g).getD c []).getD p 0=S.replacement g c p := by
    rw [S.build_main g hc,getMap _ (by simpa using hp) _ 0,getRange hp]
  refine ⟨by simp [build,firstPart,lastPart],fun c hc => ⟨by rw [S.build_main g hc]; simp,?_⟩,?_⟩
  · intro p hp he
    rw [entry hc hp]
    have x : ¬∃ s<S.k,S.atX c p s := fun ⟨s,hs,hx⟩ => (he s hs).1 hx
    have y : ¬∃ s<S.k,S.atY c p s := fun ⟨s,hs,hy⟩ => (he s hs).2 hy
    simp [replacement,x,y]
  · intro s hs
    have h := hV s hs
    refine ⟨(entry h.1 h.2.1).trans (S.replaceX hU g hs),
      (entry h.2.2.1 h.2.2.2.1).trans (S.replaceY hV hU g hs),?_,?_⟩
    · rw [S.build_tail g (t := 2*s) (by omega)]
      simp
    · rw [show S.m+2*s+1=S.m+(2*s+1) by omega,S.build_tail g (t := 2*s+1) (by omega)]
      rw [if_neg (by omega)]
      rw [show (2*s+1)/2=s by omega]

def extend (A : Assignment) (v : ℕ) : Bool :=
  if v<S.n then A v else A (S.oldX (v-S.n)/2)

lemma fresh (A : Assignment) (s : ℕ) : S.extend A (S.n+s)=A (S.oldX s/2) := by
  unfold extend
  rw [if_neg (by omega),Nat.add_sub_cancel_left]

lemma keep (A : Assignment) {v : ℕ} (h : v<S.n) : S.extend A v=A v := by simp [extend,h]

lemma any_place (c p : ℕ) :
    (∃ s<S.k,S.atX c p s) ∨ (∃ s<S.k,S.atY c p s) ∨
    (∀ s<S.k,¬S.atX c p s ∧ ¬S.atY c p s) := by
  classical
  by_cases hx : ∃ s<S.k,S.atX c p s
  · exact Or.inl hx
  by_cases hy : ∃ s<S.k,S.atY c p s
  · exact Or.inr (Or.inl hy)
  exact Or.inr (Or.inr (fun s hs => ⟨fun he => hx ⟨s,hs,he⟩,fun he => hy ⟨s,hs,he⟩⟩))

lemma emit (hB : S.Bounded) (hV : S.Valid) (hU : S.Unique) (h : Good S.Cl) :
    ∃ g F, S.IsResult g F ∧ Good F := by
  classical
  obtain ⟨A,hA⟩ := h
  let g := S.gbit A
  let B := S.extend A
  let F := S.build g
  have hF : S.IsResult g F := S.build_result hV hU g
  have lx (s : ℕ) (hs : s<S.k) : S.oldX s/2<S.n := hB _ (hV s hs).1 _ (hV s hs).2.1
  have ly (s : ℕ) (hs : s<S.k) : S.oldY s/2<S.n := hB _ (hV s hs).2.2.1 _ (hV s hs).2.2.2.1
  have hv (c p : ℕ) (hc : c<S.m) (hp : p<S.len c) :
      value B ((F.getD c []).getD p 0)=value A (S.lit c p) := by
    rcases S.any_place c p with ⟨s,hs,hx⟩|⟨s,hs,hy⟩|hn
    · obtain ⟨hc',hp'⟩ := hx
      subst c
      subst p
      rw [(hF.2.2 s hs).1]
      exact transport_first A B (S.oldX s) _ (S.fresh A s)
    · obtain ⟨hc',hp'⟩ := hy
      subst c
      subst p
      rw [(hF.2.2 s hs).2.1]
      apply transport_second
      rw [show B (S.n+s)=A (S.oldX s/2) from S.fresh A s]
      exact mismatch_bit _ _
    · rw [(hF.2.1 c hc).2 p hp hn]
      unfold value B
      rw [S.keep A (hB _ hc _ hp)]
  refine ⟨g,F,hF,B,fun c hc => ?_⟩
  by_cases hC : c<S.m
  · obtain ⟨p,hp,q,hq,hne⟩ := hA c hC
    have len := (hF.2.1 c hC).1
    refine ⟨p,by rwa [len],q,by rwa [len],?_⟩
    rw [hv c p hC hp,hv c q hC hq]
    exact hne
  · let s := (c-S.m)/2
    have hlen : F.length=S.m+2*S.k := hF.1
    have hs : s<S.k := by dsimp [s]; omega
    have hpar : c=S.m+2*s ∨ c=S.m+2*s+1 := by dsimp [s]; omega
    rcases hpar with he|he
    · rw [he,(hF.2.2 s hs).2.2.1]
      apply (first_connect _ _ _).2
      exact (S.fresh A s).trans (S.keep A (lx s hs)).symm
    · rw [he,(hF.2.2 s hs).2.2.2]
      apply (second_connect _ _ _ _).2
      rw [show B (S.n+s)=A (S.oldX s/2) from S.fresh A s,
        show B (S.oldY s/2)=A (S.oldY s/2) from S.keep A (ly s hs)]
      exact mismatch_bit _ _

lemma recover {g : Nat → Bool} {F : Formula} (hF : S.IsResult g F) (h : Good F) :
    Good S.Cl := by
  obtain ⟨A,hA⟩ := h
  have firstEq (s : Nat) (hs : s<S.k) : A (S.n+s)=A (S.oldX s/2) := by
    have he := hA (S.m+2*s) (by rw [hF.1]; omega)
    rw [(hF.2.2 s hs).2.2.1] at he
    exact (first_connect _ _ _).1 he
  have secondEq (s : Nat) (hs : s<S.k) : A (S.n+s)=(A (S.oldY s/2) != g s) := by
    have he := hA (S.m+2*s+1) (by rw [hF.1]; omega)
    rw [(hF.2.2 s hs).2.2.2] at he
    exact (second_connect _ _ _ _).1 he
  have hv (c p : ℕ) (hc : c<S.m) (hp : p<S.len c) :
      value A ((F.getD c []).getD p 0)=value A (S.lit c p) := by
    rcases S.any_place c p with ⟨s,hs,hx⟩|⟨s,hs,hy⟩|hn
    · obtain ⟨hc',hp'⟩ := hx
      subst c
      subst p
      rw [(hF.2.2 s hs).1]
      exact transport_first A A (S.oldX s) _ (firstEq s hs)
    · obtain ⟨hc',hp'⟩ := hy
      subst c
      subst p
      rw [(hF.2.2 s hs).2.1]
      exact transport_second A A (S.oldY s) _ _ (secondEq s hs)
    · rw [(hF.2.1 c hc).2 p hp hn]
  refine ⟨A,fun c hc => ?_⟩
  have hc' : c<S.m := hc
  obtain ⟨p,hp,q,hq,hne⟩ := hA c (by rw [hF.1]; omega)
  have hL := (hF.2.1 c hc).1
  rw [hL] at hp hq
  rw [hv c p hc hp,hv c q hc hq] at hne
  exact ⟨p,hp,q,hq,hne⟩

end Sketch

end PEqualNP.Outside.L_lib_25774_aux

theorem PEqualNP.Outside.L_lib_25774 :
    ∀ (Cl : List (List ℕ)) (n : ℕ) (Cr : List (List ℕ)),
  let m : ℕ := Cl.length
  let k : ℕ := Cr.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let xc : ℕ → ℕ := fun s => (Cr.getD s []).getD 0 0
  let xp : ℕ → ℕ := fun s => (Cr.getD s []).getD 1 0
  let yc : ℕ → ℕ := fun s => (Cr.getD s []).getD 2 0
  let yp : ℕ → ℕ := fun s => (Cr.getD s []).getD 3 0
  let good : List (List ℕ) → Prop := fun F =>
    ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → lit c p / 2 < n) →
  (∀ s : ℕ, s < k →
     (xc s < m ∧ xp s < len (xc s) ∧ yc s < m ∧ yp s < len (yc s) ∧ ¬ (xc s = yc s ∧ xp s = yp s))) →
  (∀ s : ℕ, s < k → ∀ r : ℕ, r < k → s ≠ r →
     (¬ (xc s = xc r ∧ xp s = xp r) ∧ ¬ (yc s = yc r ∧ yp s = yp r) ∧ ¬ (xc s = yc r ∧ xp s = yp r))) →
  ((good Cl) ↔
   (∃ (g : ℕ → Bool) (F : List (List ℕ)),
      F.length = m + 2 * k ∧
      (∀ c : ℕ, c < m → ((F.getD c []).length = len c ∧ (∀ p : ℕ, p < len c →
         (∀ s : ℕ, s < k → (¬ (xc s = c ∧ xp s = p) ∧ ¬ (yc s = c ∧ yp s = p))) →
         (F.getD c []).getD p 0 = lit c p))) ∧
      (∀ s : ℕ, s < k →
         ((F.getD (xc s) []).getD (xp s) 0 = 2 * (n + s) + lit (xc s) (xp s) % 2 ∧
          (F.getD (yc s) []).getD (yp s) 0 = 2 * (n + s) + (lit (yc s) (yp s) % 2 + (if g s = true then (1 : ℕ) else 0)) % 2 ∧
          F.getD (m + 2 * s) [] = [2 * (n + s), 2 * (lit (xc s) (xp s) / 2) + 1] ∧
          F.getD (m + 2 * s + 1) [] = [2 * (n + s), 2 * (lit (yc s) (yp s) / 2) + (if g s = true then (0 : ℕ) else 1)])) ∧
      good F)) := by
  intro Cl n Cr m k len lit xc xp yc yp good hB hV hU
  let S : L_lib_25774_aux.Sketch := ⟨Cl,Cr,n⟩
  have spec (g : Nat → Bool) (F : List (List Nat)) :
      S.IsResult g F ↔
      (F.length=m+2*k ∧
       (∀ c < m,(F.getD c []).length=len c ∧ ∀ p < len c,
         (∀ s < k,¬(xc s=c ∧ xp s=p) ∧ ¬(yc s=c ∧ yp s=p)) → (F.getD c []).getD p 0=lit c p) ∧
       ∀ s < k, (F.getD (xc s) []).getD (xp s) 0=2*(n+s)+lit (xc s) (xp s)%2 ∧
         (F.getD (yc s) []).getD (yp s) 0=2*(n+s)+(lit (yc s) (yp s)%2+(if g s=true then 1 else 0))%2 ∧
         F.getD (m+2*s) []=[2*(n+s),2*(lit (xc s) (xp s)/2)+1] ∧
         F.getD (m+2*s+1) []=[2*(n+s),2*(lit (yc s) (yp s)/2)+(if g s=true then 0 else 1)]) := by
    unfold L_lib_25774_aux.Sketch.IsResult L_lib_25774_aux.Sketch.first L_lib_25774_aux.Sketch.second
      L_lib_25774_aux.Sketch.joinX L_lib_25774_aux.Sketch.joinY L_lib_25774_aux.Sketch.atX
      L_lib_25774_aux.Sketch.atY L_lib_25774_aux.Sketch.oldX L_lib_25774_aux.Sketch.oldY
      L_lib_25774_aux.code L_lib_25774_aux.sign
    simp only [Nat.add_zero]
    rfl
  constructor
  · intro h
    obtain ⟨g,F,hF,hGood⟩ := S.emit hB hV hU h
    obtain ⟨hL,hM,hC⟩ := (spec g F).1 hF
    exact ⟨g,F,hL,hM,hC,hGood⟩
  · rintro ⟨g,F,hL,hM,hC,hGood⟩
    exact S.recover ((spec g F).2 ⟨hL,hM,hC⟩) hGood
