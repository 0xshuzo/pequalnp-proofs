import PEqualNP.Defs
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),and #142075 (Uwe Schwarz),Apache-2.0,
with 1-NOT cover-by-roots DAG compaction,edge-pair truncation,and exact kid-weight RSS splitting.
-/
namespace PEqualNP.Outside.L_meta_171519
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def Mh (A:Finset α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def La (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Mh bop uop A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def l8:List α->Finset α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',La bop uop s z s'/\l8 zs s'
variable {bop uop goal}
theorem n4 {zs:List α} {s:Finset α} (h:l8 bop uop goal zs s) :
  s.card ≤ zs.length+1:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=ih htl;rw [Finset.card_insert_of_notMem hzr] at ht
  have hu:=Finset.card_union_le A rest
  rcases hok with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    simp only [List.length_cons];omega
  . simp only [Finset.card_singleton,List.length_cons] at hu ⊢;omega
theorem O8 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (huop:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:List α} {s:Finset α} (h:l8 bop uop goal zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,rfl,rfl⟩,htl⟩
  obtain ⟨w,hw,hD⟩:=ih htl
  rcases Finset.mem_insert.mp hw with rfl | hw
  . rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨a,Finset.mem_union_left _ (by simp),huop a w hz hD⟩
  . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem I2 (D:α->Prop) (hd:D goal)
  (hbop:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:l8 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (Finset.mem_union_right _ hm)
  have ht:=n4 htl;rw [Finset.card_insert_of_notMem hzr] at ht
  have hu:=Finset.card_union_le A rest
  rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
  . have h1:=Finset.card_insert_le a {b};simp only [Finset.card_singleton] at h1
    have hcard':(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih htl hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases hbop a b w hz hD with ha | hb
      . exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
      . exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
    . exact ⟨w,Finset.mem_union_right _ hw,hD⟩
  . simp only [Finset.card_singleton,List.length_cons] at hu hc;omega
end Live
section Por
def v9:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\v9 xs ys)
 | _,_=>False
lemma Fx (pfx:List ℕ) {xs ys:List ℕ} (h:v9 xs ys) :
  v9 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact Or.inr ⟨rfl,ih⟩
lemma Hb:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ v9 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,hlen,hP⟩
  have hx:xs=[]:=List.eq_nil_of_length_eq_zero hlen
  subst hx
  exact ⟨[],rfl,hP,fun ys hly _=>by rw [List.eq_nil_of_length_eq_zero hly];exact id⟩
 | succ t ih =>
  intro P hex
  classical
  have hex_hd:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases hex with ⟨xs,hlen,hP⟩
   cases xs with
   | nil=>simp at hlen
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj hlen,hP⟩
  let a0:=Nat.find hex_hd
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec hex_hd
  obtain ⟨tl0,htl_len,htl_P,htl_min⟩:=ih (fun tl=>P (a0::tl)) ha0
  refine ⟨a0::tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex=>?_⟩
  cases ys with
  | nil=>simp at hly
  | cons b yt =>
   rcases hlex with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min hex_hd hlt ⟨yt,Nat.succ.inj hly,hPy⟩
   . exact htl_min yt (Nat.succ.inj hly) hPy hlex'
end Por
section Lists
theorem l7 {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2];rfl
theorem c8 {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
theorem Z {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Js {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem x5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=List.toFinset_card_of_nodup hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma J9 {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a≠b) :
  ∃ l0 l1 post,ws=l0++(a::(l1++(b::post)))\/ws=l0++(b::(l1++(a::post))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [List.mem_cons] at ha hb
  rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl hab
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem hb'
      exact ⟨[],l1,post,Or.inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,post,rfl⟩:=List.append_of_mem ha'
      exact ⟨[],l1,post,Or.inr rfl⟩
    . obtain ⟨l0,l1,post,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,post,Or.inl (by simp [h])⟩
      . exact ⟨x::l0,l1,post,Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma c9 (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma c7 (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma n2 (a b:ℕ):Nat.xor a b=a^^^b:=rfl
theorem i3 {α:Type} (f t:α) (c:Bool) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def a3 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma C8 (x l:ℕ):a3 x l=(x/64^l) % 64:=by
 unfold a3
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma j1 (x:ℕ):a3 x 0=x % 64:=by rw [C8];simp
lemma j0 (x l:ℕ):a3 x (l+1)=a3 (x/64) l:=by
 rw [C8,C8,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma o6 (x y l:ℕ):a3 (x&&&y) l=a3 x l&&&a3 y l:=by
 unfold a3
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma y8 (x y l:ℕ):a3 (x|||y) l=a3 x l|||a3 y l:=by
 unfold a3
 apply Nat.eq_of_testBit_eq;intro r
 simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma P1:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a3 x l+a3 y l < 64) ->
  x+y < 64^L/\∀ l < L,a3 (x+y) l=a3 x l+a3 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _
  have hx0:x=0:=by simp at hx;omega
  have hy0:y=0:=by simp at hy;omega
  subst hx0 hy0;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy hsum
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [j1] using hsum 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a3 (x/64) l+a3 (y/64) l < 64:=fun l hl=>by
   simpa [j0] using hsum (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hdiv:(x+y)/64=x/64+y/64:=by omega
  have hmod:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [Nat.pow_succ,Nat.mul_comm]
    omega
  . cases l with
    | zero=>rw [j1,j1,j1,hmod]
    | succ l=>rw [j0,j0,j0,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma f8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,a3 y l ≤ a3 x l) ->
  x - y < 64^L/\∀ l < L,a3 (x - y) l=a3 x l - a3 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _
  have hx0:x=0:=by simp at hx;omega
  have hy0:y=0:=by simp at hy;omega
  subst hx0 hy0;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy hle
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hy':y/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
  have h0:y % 64 ≤ x % 64:=by simpa [j1] using hle 0 (Nat.zero_lt_succ L)
  have htail:∀ l < L,a3 (y/64) l ≤ a3 (x/64) l:=fun l hl=>by
   simpa [j0] using hle (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',hl_eq⟩:=ih (x/64) (y/64) hx' hy' htail
  have hge_div:y/64 ≤ x/64:=by
   by_contra hlt
   have hgt:x/64 < y/64:=Nat.lt_of_not_le hlt
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,a3 b l ≤ a3 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h
     have ha':a/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
     have hb':b/64 < 64^k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [j1] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [j0] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' htail) (Nat.not_le_of_gt hgt)
  have hdiv:(x - y)/64=x/64 - y/64:=by omega
  have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [j1,j1,j1,hmod]
  | succ l=>rw [j0,j0,j0,hdiv];exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def e6:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*e6 L
def f9 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*f9 K rest
lemma o4:∀ (L x:ℕ),x < 64^L ->
  (x&&&e6 L=e6 L<->∀ l < L,32 ≤ a3 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx
  have hx0:x=0:=by simp at hx;omega
  subst hx0;simp [e6]
 | succ L ih =>
  intro x hx
  have hx':x/64 < 64^L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
  have hsplit:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b
   constructor
   . intro h;constructor
     . apply Nat.eq_of_testBit_eq;intro r
       have h64:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only [hr,decide_true,Bool.true_and];rw [← Nat.testBit_land,h]
       . simp [hr]
     . apply Nat.eq_of_testBit_eq;intro r
       have h64:(64:ℕ)=2^6:=by decide
       rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,← Nat.testBit_land,h]
   . rintro ⟨hlo,hhi⟩
     apply Nat.eq_of_testBit_eq;intro r
     by_cases hr:r < 6
     . have h64:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo
       rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1
       simp only [hr,decide_true,Bool.true_and] at h1
       rw [Nat.testBit_land];exact h1
     . have h64:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi
       rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1
       rw [hr',Nat.testBit_land];exact h1
  rw [hsplit]
  unfold e6
  have hm:(32+64*e6 L) % 64=32:=by omega
  have hd:(32+64*e6 L)/64=e6 L:=by omega
  rw [hm,hd,ih (x/64) hx']
  have hbit32:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,htl⟩ l hl
    cases l with
    | zero=>rw [j1];exact h0
    | succ l=>rw [j0];exact htl l (Nat.lt_of_succ_lt_succ hl)
  . intro h;exact ⟨by simpa [j1] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa [j0] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma H9 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  f9 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,a3 (f9 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [f9],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=hLb p (by simp)
  obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (List.mem_cons_of_mem _ hq))
  have hval:32+K - p.2 < 64:=by omega
  unfold f9
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];omega
  . cases l with
    | zero=>rw [j1];simp only [List.getD_cons_zero];omega
    | succ l =>
     rw [j0]
     have hdiv:((32+K - p.2)+64*f9 K rest)/64=f9 K rest:=by omega
     rw [hdiv];simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma x4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma K0 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma J5 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Hg {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Go {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Gu {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Hh {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Hz {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma t4 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def b2 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def c4 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def d1 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma D0 (M a b:ℕ):b2 M a b=b2 M b a:=by
 simp [b2,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma j2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma k4 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma y4 {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
 revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma o7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply Nat.eq_of_testBit_eq;intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
 revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma P8 {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:d1 M' av (a&&&M')) (hb:d1 M' av (b&&&M'))
  (hz:z ∈ b2 M a b) :
  d1 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ b2 M' a' b'):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 by_cases h0:z&&&M'=0
 . exact Or.inl (Or.inl h0)
 . by_cases h1:z&&&M'=M'
   . exact Or.inl (Or.inr (Or.inl h1))
   . rcases hz.1 with rfl | rfl
     . rw [j2] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . simp [ha0] at h0
       . left;rw [ha1,Nat.and_comm,j2];simpa [Nat.and_self] using hb
       . rcases hb with hb0 | hb1 | hbm
         . simp [hb0] at h0
         . left;rw [hb1,Nat.and_assoc,Nat.and_self];exact Or.inr (Or.inr ham)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.and_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [k4] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,Nat.or_comm,o7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
         exact absurd rfl h1
       . rcases hb with hb0 | hb1 | hbm
         . left;rw [hb0,Nat.or_zero];exact Or.inr (Or.inr ham)
         . rw [hb1,o7 (by rw [Nat.and_assoc,Nat.and_self])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact Or.inr (Or.inr hbm)
           . exact Or.inr ⟨a&&&M',ham,b&&&M',hbm,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma P9 {M M':ℕ} (hsub:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:d1 M' av (a&&&M')) (hz:z ∈ c4 M a) :
  d1 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ c4 M' a'):=by
 simp only [c4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 rw [y4 hsub]
 rcases ha with ha0 | ha1 | ham
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact Or.inl (Or.inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact Or.inl (Or.inr (Or.inl h1))
     . exact Or.inr ⟨a&&&M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def c1 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma l4 (M' w:ℕ):c1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold c1;simp
end MaskOps
section Encoding
def e7:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*e7 l
theorem t6 (l:List Bool) (i:ℕ):(e7 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [e7]
 | cons b l ih =>
  cases i with
  | zero=>simp only [e7,Nat.testBit_zero,List.getD_cons_zero];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
   congr 1;simp only [e7];cases b
   . simp
   . simp;omega
def e4 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=e7 (pairs.map fun pq=>w.testBit pq.1)
def f0 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ:=e7 (pairs.map fun pq=>w.testBit pq.2)
lemma R0 {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < l.length
 . simp [h]
 . simp [h]
lemma k3 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (e4 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [e4,t6,R0]
lemma k0 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (f0 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [f0,t6,R0]
lemma Lb (pairs:List (ℕ×ℕ)) (a b:ℕ):e4 pairs (a&&&b)=e4 pairs a&&&e4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,k3,k3,k3]
 split_ifs <;> simp
lemma Lx (pairs:List (ℕ×ℕ)) (a b:ℕ):e4 pairs (a|||b)=e4 pairs a|||e4 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,k3,k3,k3]
 split_ifs <;> simp
lemma Ko (pairs:List (ℕ×ℕ)) (a b:ℕ):f0 pairs (a&&&b)=f0 pairs a&&&f0 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_land,k0,k0,k0]
 split_ifs <;> simp
lemma Lm (pairs:List (ℕ×ℕ)) (a b:ℕ):f0 pairs (a|||b)=f0 pairs a|||f0 pairs b:=by
 apply Nat.eq_of_testBit_eq;intro r;rw [Nat.testBit_lor,k0,k0,k0]
 split_ifs <;> simp
lemma Lc {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  e4 pairs (M^^^a)=(2^pairs.length - 1)^^^e4 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k3,k3]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
lemma Kp {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  f0 pairs (M^^^a)=(2^pairs.length - 1)^^^f0 pairs a:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k0,k0]
 by_cases hr:r < pairs.length
 . simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
 . simp [hr]
def m5 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
lemma He (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ m5 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hpq
 simp only [m5,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
def S0 (pq:ℕ×ℕ):Bool:=pq.1/6==pq.2/6||pq.1 % 6==pq.2 % 6
def C4:List (ℕ×ℕ)->List (ℕ×ℕ)
 | []=>[]
 | p::ps=>p::((ps.filter S0++ps.filter (fun q=>!(S0 q))).take 61)
theorem Gl {ps:List (ℕ×ℕ)} {q:ℕ×ℕ} (hq:q ∈ C4 ps):q ∈ ps:=by
 cases ps with
 | nil=>exact hq
 | cons p ps =>
  rcases List.mem_cons.mp hq with eq | hm
  . exact List.mem_cons.mpr (Or.inl eq)
  . apply List.mem_cons.mpr
    apply Or.inr
    rcases List.mem_append.mp (List.mem_of_mem_take hm) with h | h
    . exact (List.mem_filter.mp h).1
    . exact (List.mem_filter.mp h).1
theorem Gm {ps:List (ℕ×ℕ)} (h:0 < ps.length):0 < (C4 ps).length:=by
 cases ps with
 | nil=>exact h
 | cons _ _=>simp [C4]
def v0 (M:ℕ):Bool:=([6125015,7722845,255651855,385971671,391999511,486659933,494260253,664537575,920350080,937168375]:List ℕ).contains M
def f4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 if v0 M then C4 (m5 M target cells) else m5 M target cells
theorem R9 {M target:ℕ} {cells:List ℕ}
  (h:0 < (m5 M target cells).length):0 < (f4 M target cells).length:=by
 unfold f4
 split
 . exact Gm h
 . exact h
lemma R4 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ f4 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq hp
 apply He M target cells pq
 unfold f4 at hp
 split at hp
 . exact Gl hp
 . exact hp
end Encoding
structure F where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure o3 where
 ls:ℕ
 pz:ℕ
 ws:List F
 deriving DecidableEq
section FastEval
def c6 (x y:Bool):Bool:=Bool.rec (motive:=fun _=>Bool) y true x
theorem f2 (x y:Bool):c6 x y=(x||y):=by cases x <;> rfl
def k8 (ls a b s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def o1 (ls a s:ℕ):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (Nat.ble s ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
theorem Le (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):k8 ls a b s=true:=by
 unfold k8;simp only [i3]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem Ki (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):o1 ls a s=true:=by
 unfold o1;simp only [i3]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [Nat.beq_eq]
 . have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
def b5 (d:Bool) (w:F):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def a2 (d:Bool) (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor (b5 d w) ih) ws
def u5 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s0 ih) ws
def A6 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.lor w.s1 ih) ws
theorem v3 (ws:List F):u5 ws=a2 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s0 (u5 ws)=Nat.lor w.s0 (a2 false ws);rw [ih]
theorem J6 (ws:List F):A6 ws=a2 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change Nat.lor w.s1 (A6 ws)=Nat.lor w.s1 (a2 true ws);rw [ih]
theorem p3 (d:Bool):a2 d []=0:=rfl
theorem d7 (d:Bool) (w:F) (ws:List F):a2 d (w::ws)=(b5 d w)|||a2 d ws:=rfl
theorem C5 (d:Bool) (l1 l2:List F):a2 d (l1++l2)=a2 d l1|||a2 d l2:=by
 induction l1 with
 | nil=>simp [p3]
 | cons x xs ih=>simp [d7,ih,Nat.or_assoc]
theorem C3 (d:Bool) (ws:List F) (r:ℕ) :
  (a2 d ws).testBit r=ws.any (fun w=>(b5 d w).testBit r):=by
 induction ws with
 | nil=>simp [p3]
 | cons w ws ih=>simp [d7,ih]
def v2 (m60:ℕ) (ws:List F):ℕ->ℕ->Bool :=
 List.rec (motive:=fun _=>ℕ->ℕ->Bool)
  (fun r0 sA=>Nat.beq (Nat.lor r0 sA) m60)
  (fun w tl ih =>
   let wA:=Nat.land w.hi w.s1
   let suf:=A6 tl
   fun r0 sA =>
    Bool.rec (motive:=fun _=>Bool)
     (let r1:=Nat.lor r0 w.s0
      let s1:=Nat.lor sA wA
      Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool)
        (c6
         (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
         (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
        (Bool.rec (motive:=fun _=>Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
        (Nat.beq s1 sA))
       (Bool.rec (motive:=fun _=>Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
       (Nat.beq r1 r0))
     true (Nat.beq (Nat.lor r0 sA) m60))
  ws
def u0 (m60:ℕ) (ws:List F):Bool :=
 Bool.rec (motive:=fun _=>Bool) (v2 m60 ws 0 0) true (Nat.beq (u5 ws) m60)
def L6 (z:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun x _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq z x.tt))
  ws
theorem Ly (z:ℕ) (ws:List F):L6 z ws=(ws.map F.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>Bool) (L6 z xs) true (Nat.beq z x.tt)=_
  rw [i3,ih,List.map_cons,List.contains_cons]
  have hq:Nat.beq z x.tt=(z==x.tt):=rfl
  rw [hq];cases z==x.tt <;> simp
def k7 (cell z:ℕ) (ws:List F):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) true false (L6 z ws))
   false (Nat.beq z cell))
  false (Nat.beq z 0)
theorem R1 {cell z:ℕ} {ws:List F} (h0:z≠0) (h1:z≠cell) (hm:z ∉ ws.map F.tt) :
  k7 cell z ws=true:=by
 unfold k7;simp only [i3,Ly]
 have b0:Nat.beq z 0=false:=by
  cases h:Nat.beq z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:Nat.beq z cell=false:=by
  cases h:Nat.beq z cell
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map F.tt).contains z=false:=by
  cases h:(ws.map F.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def n3 (xs acc:List F) (k:List F->Bool):Bool :=
 List.rec (motive:=fun _=>List F->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem K6 (xs:List F):∀ acc k,n3 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change n3 xs (x::acc) k=_;rw [ih];simp
def d8 (target:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool) (Nat.beq a.tt target) (fun _ _ _=>false) t) ws
theorem S3 (target:ℕ) (ws:List F):d8 target ws=(ws.map F.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [d8];rfl
  | cons _ _=>simp [d8]
def m6 (target ngoal:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c6 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c6 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def u4 (cell target ngoal:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (c6 (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (let ab:=Nat.land a.tt b.tt
     let aob:=Nat.lor a.tt b.tt
     c6 (Nat.beq a.tt target)
     (c6 (Nat.beq b.tt target)
     (c6 (Nat.beq ab target)
     (c6 (Nat.beq aob target)
     (c6 (Nat.beq ab ngoal)
     (c6 (Nat.beq aob ngoal)
      (let na:=Nat.xor cell a.tt
      let nb:=Nat.xor cell b.tt
      c6 (Nat.beq (Nat.land na b.tt) target)
      (c6 (Nat.beq (Nat.lor na b.tt) target)
      (c6 (Nat.beq (Nat.land a.tt nb) target)
         (Nat.beq (Nat.lor a.tt nb) target))))))))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=Nat.land a.tt b.tt
      let aob:=Nat.lor a.tt b.tt
      c6 (Nat.beq a.tt target)
      (c6 (Nat.beq b.tt target)
      (c6 (Nat.beq c.tt target)
      (c6 (Nat.beq (Nat.land ab c.tt) target)
      (c6 (Nat.beq (Nat.lor aob c.tt) target)
      (c6 (Nat.beq (Nat.lor ab c.tt) target)
      (c6 (Nat.beq (Nat.land aob c.tt) target)
      (c6 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
      (c6 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
      (c6 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
        (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def w6 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) ws
theorem T8 (ws:List F):w6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change w6 _+1=_+1;rw [ih]
def A0 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List F->Bool) (ls z:ℕ) (c:List F):Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) (next ls z c) (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (u0 m60 c)) chkS)
  (Bool.rec (motive:=fun _=>Bool) false (next ls z c) (Nat.beq (u5 c) m60))
  chkT
def K8 (m60:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List F->Bool)
  (pre mid post:List F) (tt x y zc pz0 zlo zhi zs1:ℕ):Bool :=
 n3 mid post fun m=>n3 pre m fun r =>
  A0 m60 false (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,Nat.land zlo zs1,zs1,x,y,zc⟩::r)
def G2 (m60:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List F->Bool)
  (keep:F) (pre mid post:List F) (tt x y zc pz1 zlo zhi zs1:ℕ):Bool :=
 n3 mid post fun m=>n3 pre m fun r =>
  A0 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz1 (⟨tt,zlo,zhi,Nat.land zlo zs1,zs1,x,y,zc⟩::keep::r)
def K9 (m60:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List F->Bool)
  (a b:F) (pre mid post:List F) (tt x y zc pz2 zlo zhi zs1:ℕ):Bool :=
 n3 mid post fun m=>n3 pre m fun r =>
  A0 m60 (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pz2 (⟨tt,zlo,zhi,Nat.land zlo zs1,zs1,x,y,zc⟩::a::b::r)
def J4 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List F->Bool)
  (a b:F) (sa sb:ℕ) (pre mid post:List F) (tt x y zc pz0 zlo zhi zs1 baseZ:ℕ):Bool :=
 c6
  (let pza:=Nat.sub pz0 a.c
   Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (G2 m60 d maxNext sz next a pre mid post tt x y zc pza zlo zhi zs1)
     (Nat.beq (Nat.lor baseZ sa) m60))
    (Nat.beq (Nat.land pza guard) guard))
 (c6
  (let pzb:=Nat.sub pz0 b.c
   Bool.rec (motive:=fun _=>Bool) false
    (Bool.rec (motive:=fun _=>Bool) false
     (G2 m60 d maxNext sz next b pre mid post tt x y zc pzb zlo zhi zs1)
     (Nat.beq (Nat.lor baseZ sb) m60))
    (Nat.beq (Nat.land pzb guard) guard))
  (Bool.rec (motive:=fun _=>Bool) false
   (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
    Bool.rec (motive:=fun _=>Bool) false
     (K9 m60 d maxNext sz next a b pre mid post tt x y zc pzab zlo zhi zs1)
     (Nat.beq (Nat.land pzab guard) guard))
   (Nat.ble (Nat.succ sz) maxNext)))
def G5 (m60 guard:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ->ℕ->List F->Bool)
  (a b:F) (sa sb pmCut:ℕ) (pre mid post:List F) (tt x y zc pz0 zlo zhi:ℕ):Bool :=
 let zs1:=Nat.xor zlo zhi
 let baseZ:=Nat.lor (Nat.lor pmCut (Bool.rec (motive:=fun _=>ℕ) (u5 post) (A6 post) d)) (Bool.rec (motive:=fun _=>ℕ) (Nat.land zlo zs1) zs1 d)
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) false
   (J4 m60 guard d maxNext sz next a b sa sb pre mid post tt x y zc pz0 zlo zhi zs1 baseZ)
   (Nat.ble sz maxNext))
  true
  (Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (K8 m60 d maxNext sz next pre mid post tt x y zc pz0 zlo zhi zs1)
    (Nat.beq baseZ m60))
   (Nat.ble (Nat.sub sz 1) maxNext))
def D1 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List F->Bool) (ws:List F)
  (a b:F) (sa sb pmCut:ℕ) (pre mid post:List F) (tt:ℕ):Bool :=
 let x:=Nat.lor a.a b.a
 let y:=Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 Bool.rec (motive:=fun _=>Bool) false
  (Bool.rec (motive:=fun _=>Bool) false
   (G5 m60 guard d maxNext sz next a b sa sb pmCut pre mid post tt x y zc pz0 (Nat.land a.lo b.lo) (Nat.land a.hi b.hi))
   (k7 cell tt ws))
  (Nat.beq (Nat.land pz0 guard) guard)
def E9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ->ℕ->List F->Bool) (ws:List F)
  (a b:F) (sa sb pmCut:ℕ) (pre mid post:List F) (tt:ℕ):Bool :=
 let x:=Nat.land a.a b.a
 let y:=Nat.lor a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 Bool.rec (motive:=fun _=>Bool) false
  (Bool.rec (motive:=fun _=>Bool) false
   (G5 m60 guard d maxNext sz next a b sa sb pmCut pre mid post tt x y zc pz0 (Nat.lor a.lo b.lo) (Nat.lor a.hi b.hi))
   (k7 cell tt ws))
  (Nat.beq (Nat.land pz0 guard) guard)
def G3 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List F->Bool) (ws:List F)
  (a:F) (sa:ℕ) (pre:List F) (rem mid:List F) (pmCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
  (fun b post ih mid pmCut =>
   let sb:=Bool.rec (motive:=fun _=>ℕ) b.s0 b.s1 d
   let tand:=Nat.land a.tt b.tt
   let tor:=Nat.lor a.tt b.tt
   Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (ih (b::mid) (Nat.lor pmCut sb)) true
     (Bool.rec (motive:=fun _=>Bool) false
      (E9 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post tor)
      (k8 ls a.tt b.tt tor)))
    true
    (Bool.rec (motive:=fun _=>Bool) false
     (D1 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post tand)
     (k8 ls a.tt b.tt tand)))
  rem mid pmCut
def A5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List F->Bool) (ws:List F)
  (rem pre:List F) (preCut:ℕ):Bool :=
 List.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
  (fun a rest ih pre preCut =>
   let sa:=Bool.rec (motive:=fun _=>ℕ) a.s0 a.s1 d
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut sa)) true
    (G3 cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
  rem pre preCut
def j8 (pre mid post:List F):List F:=pre.reverse++(mid.reverse++post)
def r3 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List F):List o3 :=
 if chkT then (if Nat.beq (a2 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if u0 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
theorem S1 (m60:ℕ) (chkT chkS:Bool) (next:ℕ->ℕ->List F->Bool) (ls pz:ℕ) (c:List F) :
  A0 m60 chkT chkS next ls pz c=(r3 m60 chkT chkS ls pz c).any (fun s=>next s.ls s.pz s.ws):=by
 unfold A0 r3;simp only [i3,v3]
 cases chkT <;> cases chkS <;> cases Nat.beq (a2 false c) m60 <;> cases u0 m60 c <;> simp
def j6 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List F)
  (a b:F) (sa sb pmCut:ℕ) (r post:List F) (isOr:Bool):List o3 :=
 let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
 if !k8 ls a.tt b.tt tt then [] else
 let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
 let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
 let zc:=Nat.lor x y
 let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !k7 cell tt ws then [] else
 let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
 let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
 let zs1:=Nat.xor zlo zhi
 let zs0:=Nat.land zlo zs1
 let nw:F:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=Nat.lor (Nat.lor pmCut (a2 d post)) (if d then zs1 else zs0)
 (if Nat.ble (Nat.sub sz 1) maxNext&&Nat.beq baseZ m60 then r3 m60 false (d&&Nat.beq sz maxNext) tt pz0 (nw::r) else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ sa) m60
  then r3 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pza (nw::a::r) else []) ++
 (let pzb:=Nat.sub pz0 b.c
  if Nat.ble sz maxNext&&Nat.beq (Nat.land pzb guard) guard&&Nat.beq (Nat.lor baseZ sb) m60
  then r3 m60 (d&&Nat.beq sz maxNext) (d&&Nat.beq (Nat.succ sz) maxNext) tt pzb (nw::b::r) else []) ++
 (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pzab guard) guard
  then r3 m60 (d&&Nat.beq (Nat.succ sz) maxNext) (d&&Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw::a::b::r) else [])
def p0 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List F) (a:F) (sa:ℕ) (pre:List F) :
  List F->List F->ℕ->List o3
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=b5 d b
  let r:=j8 pre mid post
  j6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
  j6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
  p0 cell m60 guard d maxNext sz ls pz ws a sa pre post (b::mid) (Nat.lor pmCut sb)
def l5 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List F):List F->List F->ℕ->List o3
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=b5 d a
  p0 cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
  l5 cell m60 guard d maxNext sz ls pz ws rest (a::pre) (Nat.lor preCut sa)
lemma I7 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma O4 {a b:ℕ} (h:Nat.ble a b=false):Nat.ble (Nat.succ a) b=false:=by
 cases h2:Nat.ble (Nat.succ a) b
 . rfl
 . exfalso
   have h1:=Nat.ble_eq.mp h2
   have h0:Nat.ble a b=true:=Nat.ble_eq.mpr (by omega)
   simp [h] at h0
theorem Ja (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List F->Bool)
  (ws:List F) (a b:F) (sa sb pmCut:ℕ) (pre mid post:List F) :
  Bool.rec (motive:=fun _=>Bool) false
   (D1 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post (Nat.land a.tt b.tt))
   (k8 ls a.tt b.tt (Nat.land a.tt b.tt)) =
   (j6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j8 pre mid post) post false).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold D1 G5 J4 K8 G2 K9 j6 j8
 simp only [i3,K6,f2,S1,v3,J6,Bool.false_eq_true,↓reduceIte]
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=fun b1 c=>by cases b1 <;> simp
 have ho:∀ (b1 c:Bool),(if b1=true then true else c)=(b1||c):=fun b1 c=>by cases b1 <;> simp
 have hnc:(if d=true then a2 true post else a2 false post)=a2 d post:=by cases d <;> rfl
 simp only [hnc]
 cases k8 ls a.tt b.tt (Nat.land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases k7 cell (Nat.land a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        I7,hd,ho,Bool.and_assoc]
       cases hble:Nat.ble sz maxNext
       . simp [O4 hble]
       . simp
theorem Jr (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List F->Bool)
  (ws:List F) (a b:F) (sa sb pmCut:ℕ) (pre mid post:List F) :
  Bool.rec (motive:=fun _=>Bool) false
   (E9 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post (Nat.lor a.tt b.tt))
   (k8 ls a.tt b.tt (Nat.lor a.tt b.tt)) =
   (j6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (j8 pre mid post) post true).any
    (fun s=>next s.ls s.pz s.ws):=by
 unfold E9 G5 J4 K8 G2 K9 j6 j8
 simp only [i3,K6,f2,S1,v3,J6,↓reduceIte]
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=fun b1 c=>by cases b1 <;> simp
 have ho:∀ (b1 c:Bool),(if b1=true then true else c)=(b1||c):=fun b1 c=>by cases b1 <;> simp
 have hnc:(if d=true then a2 true post else a2 false post)=a2 d post:=by cases d <;> rfl
 simp only [hnc]
 cases k8 ls a.tt b.tt (Nat.lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases k7 cell (Nat.lor a.tt b.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
        I7,hd,ho,Bool.and_assoc]
       cases hble:Nat.ble sz maxNext
       . simp [O4 hble]
       . simp
theorem Jq (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List F->Bool)
  (ws:List F) (a:F) (sa:ℕ) (pre:List F) :
  ∀ rem mid pmCut,
   G3 cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
    (p0 cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons b post ih =>
  intro mid pmCut
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (G3 cell m60 guard d maxNext sz ls pz next ws a sa pre post (b::mid) (Nat.lor pmCut (b5 d b))) true
    (Bool.rec (motive:=fun _=>Bool) false
     (E9 cell m60 guard d maxNext sz pz next ws a b sa (b5 d b) pmCut pre mid post (Nat.lor a.tt b.tt))
     (k8 ls a.tt b.tt (Nat.lor a.tt b.tt))))
   true
   (Bool.rec (motive:=fun _=>Bool) false
    (D1 cell m60 guard d maxNext sz pz next ws a b sa (b5 d b) pmCut pre mid post (Nat.land a.tt b.tt))
    (k8 ls a.tt b.tt (Nat.land a.tt b.tt)))=_
  rw [Ja,Jr,i3,i3,ih]
  simp only [p0,List.any_append]
  cases (j6 cell m60 guard d maxNext sz ls pz ws a b sa (b5 d b) pmCut (j8 pre mid post) post false).any (fun s=>next s.ls s.pz s.ws) <;>
  cases (j6 cell m60 guard d maxNext sz ls pz ws a b sa (b5 d b) pmCut (j8 pre mid post) post true).any (fun s=>next s.ls s.pz s.ws) <;> simp
theorem S9 (cell m60 guard:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ->ℕ->List F->Bool)
  (ws:List F) :
  ∀ rem pre preCut,
   A5 cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
    (l5 cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=>next s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro pre preCut
  change Bool.rec (motive:=fun _=>Bool)
   (A5 cell m60 guard d maxNext sz ls pz next ws rest (a::pre) (Nat.lor preCut (b5 d a))) true
   (G3 cell m60 guard d maxNext sz ls pz next ws a (b5 d a) pre rest [] preCut)=_
  rw [i3,ih,Jq]
  simp only [l5,List.any_append]
  cases (p0 cell m60 guard d maxNext sz ls pz ws a (b5 d a) pre rest [] preCut).any (fun s=>next s.ls s.pz s.ws) <;> simp
def b7 (ws:List F):ℕ :=
 List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def e2 (m60 guard binit k:ℕ) (l:List F):Bool :=
 !l.isEmpty&&Nat.ble l.length (k+1) &&
 Nat.beq (Nat.land (Nat.sub binit (b7 l)) guard) guard &&
 Nat.beq (a2 (!Nat.beq l.length (k+1)) l) m60 &&
 (if Nat.beq l.length k then u0 m60 l else true)
end FastEval
section Soundness
def z9 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,a3 x l ≤ 1/\(a3 x l=1->P l)
structure b3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:F):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=e4 pairs w.tt
 hhi:w.hi=f0 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:z9 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:z9 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma n5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:b3 M pairs lanes w) :
  z9 w.c lanes.length (fun l=>c1 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ t4 hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,y8]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=K0 ha1 hb1
 refine ⟨h1,fun he=>(l4 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact Or.inl (haP ha)
 . exact Or.inr (hbP hb)
lemma o5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:b3 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,k3,k0]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma C1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:b3 M pairs lanes w) (r:ℕ) :
  (w.hi&&&w.s1).testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,k3,k0]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma x8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hw:b3 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,k3,k0]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Lk {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F}
  (ha:b3 M pairs lanes a) (hb:b3 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  b3 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [j2,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Lb]
 . rw [ha.hhi,hb.hhi,Ko]
 . refine ⟨t4 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [y8]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=K0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [j2]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨x4 ha.hb.1,fun l hl=>?_⟩
   rw [o6]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=J5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [j2,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma Ma {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F}
  (ha:b3 M pairs lanes a) (hb:b3 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  b3 M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 . rw [k4,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Lx]
 . rw [ha.hhi,hb.hhi,Lm]
 . refine ⟨x4 ha.ha.1,fun l hl=>?_⟩
   rw [o6]
   have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=J5 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [k4,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t4 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [y8]
   have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=K0 u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only;rw [k4]
   rcases h2 he with h | h
   . rw [uP h,Nat.or_comm,o7 (by rw [Nat.and_assoc,Nat.and_self])]
   . rw [vP h,o7 (by rw [Nat.and_assoc,Nat.and_self])]
lemma Ll {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:F}
  (hM_p:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:b3 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  b3 M pairs lanes ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply Nat.eq_of_testBit_eq;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
   revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Lc (fun pq h=>(hM_p pq h).1)]
 . rw [ha.hhi,Kp (fun pq h=>(hM_p pq h).2)]
 . rw [ha.hs1]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_xor]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.hs1,ha.hlo,ha.hhi]
   apply Nat.eq_of_testBit_eq;intro r
   simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,k3,k0]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [y4 (hL_sub _ hmem),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
   dsimp only;rw [y4 (hL_sub _ hmem),hP he,Nat.xor_zero]
 . rw [ha.hc,Nat.or_comm]
lemma Gb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:F}
  (ha:b3 M pairs lanes a) (hb:b3 M pairs lanes b) (isOr:Bool) :
  ∀ l < lanes.length,
   let za:=if isOr then a.a&&&b.a else a.a|||b.a
   let zb:=if isOr then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   a3 (a.c&&&b.c) l ≤ a3 zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,o6,y8]
 . exact Go h1 h2 h3 h4
 . exact Gu h1 h2 h3 h4
lemma Kl (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Lj (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ c4 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [c4,Finset.mem_filter,Finset.mem_singleton] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [Nat.testBit_xor,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma v6 (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Jt (M p q a b z:ℕ) (hz:z ∈ b2 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [Nat.testBit_land,Nat.testBit_lor] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma u9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List F} (hwf:∀ w ∈ ws,b3 M pairs lanes w)
  (h:l8 (b2 M) (c4 M) target zs (ws.map F.tt).toFinset) :
  a2 true ws=2^pairs.length - 1:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [C3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=O8 (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    hgd (Kl M pairs[r].1 pairs[r].2) (Lj M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [x8 (hwf w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(b5 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at hwr
     rw [x8 (hwf w hw)] at hwr;simp [hr] at hwr
lemma u8 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List F} (hnd:(ws.map F.tt).Nodup)
  (hwf:∀ w ∈ ws,b3 M pairs lanes w)
  (h:l8 (b2 M) (c4 M) target zs (ws.map F.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  a2 false ws=2^pairs.length - 1:=by
 have hcard_le:=n4 h
 rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
 have hzeq:zs.length=k:=by omega
 apply Nat.eq_of_testBit_eq;intro r
 rw [C3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=I2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (v6 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [o5 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(b5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [o5 (hwf w hw)] at hwr;simp [hr] at hwr
theorem Fm {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (s:Finset ℕ),l8 (b2 M) (c4 M) target zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro s htr hc
  rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have htcard:=n4 htl;rw [Finset.card_insert_of_notMem hzr] at htcard
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases hreuse:a ∈ rest\/b ∈ rest
    . have hrc:rest.card ≥ zs.length:=by
       rw [hs'] at hc;simp only [List.length_cons] at hc
       rcases hreuse with ha' | hb'
       . rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
         have:=Finset.card_insert_le b rest;omega
       . rw [Finset.insert_eq_of_mem hb'] at hc
         have:=Finset.card_insert_le a rest;omega
      have ht_eq:(insert z rest).card=zs.length+1:=by
       rw [Finset.card_insert_of_notMem hzr];omega
      refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩
      have hpr:=hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:=I2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (v6 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases v6 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
        . exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
      . exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at hreuse;obtain ⟨ha_nr,hb_nr⟩:=hreuse
      have hsc:s.card=rest.card+2:=by
       rw [hs',Finset.card_insert_of_notMem (by simp [hab,ha_nr]),Finset.card_insert_of_notMem hb_nr]
      have ht_eq:(insert z rest).card=zs.length:=by
       rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
      obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih (insert z rest) htl ht_eq
      have hsubR:R'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have hsubS:S'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases hzR:z ∈ R'
      . have hzS:z ∉ S':=Finset.disjoint_left.mp hdisj hzR
        have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
         hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu huS
          rcases Finset.mem_insert.mp hu with rfl | hu1
          . exact ha_nr (hSrest huS)
          . rcases Finset.mem_insert.mp hu1 with rfl | hu2
            . exact hb_nr (hSrest huS)
            . exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
        . rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
          . by_cases hwz:w=z
            . subst hwz
              rcases v6 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
              . exact Or.inl ⟨a,by simp,h1⟩
              . exact Or.inl ⟨b,by simp,h2⟩
            . exact Or.inl ⟨w,by simp [hwz,hw],hw0⟩
          . exact Or.inr ⟨w,hw,hwA⟩
      . by_cases hzS:z ∈ S'
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu huR
            rcases Finset.mem_insert.mp hu with rfl | hu1
            . exact ha_nr (hRrest huR)
            . rcases Finset.mem_insert.mp hu1 with rfl | hu2
              . exact hb_nr (hRrest huR)
              . exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
          . rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
            . exact Or.inl ⟨w,hw,hw0⟩
            . by_cases hwz:w=z
              . subst hwz
                rcases Jt M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                . exact Or.inr ⟨a,by simp,h1⟩
                . exact Or.inr ⟨b,by simp,h2⟩
              . exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
        . have hRrest:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
          have hSrest:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
          exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
  . have hs':s=insert a rest:=by rw [hs];ext x;simp
    have ha_nr:a ∉ rest:=by
     intro hm;rw [hs',Finset.insert_eq_of_mem hm] at hc;simp only [List.length_cons] at hc;omega
    have hsc:s.card=rest.card+1:=by rw [hs',Finset.card_insert_of_notMem ha_nr]
    have ht_eq:(insert z rest).card=zs.length+1:=by
     rw [Finset.card_insert_of_notMem hzr];simp only [List.length_cons] at hc;omega
    have hzeq:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr ha_nr,fun r hr=>?_⟩
    have hpr:=hp _ (List.getElem_mem hr)
    obtain ⟨w,hw,hd⟩:=I2 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (v6 M pairs[r].1 pairs[r].2) htl ht_eq
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,Finset.mem_singleton_self _,?_⟩
      rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact Or.inl ⟨w,hw',hd⟩
lemma C9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (rest:List F) (hwf:∀ w ∈ rest,b3 M pairs lanes w)
  (R S:Finset ℕ) (r0 sA:ℕ)
  (hR:R ⊆ (rest.map F.tt).toFinset) (hS:S ⊆ (rest.map F.tt).toFinset)
  (hcov:∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true))
  (hhi:∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) :
  Nat.beq (Nat.lor (Nat.lor r0 sA) (a2 true rest)) (2^pairs.length - 1)=true:=by
 rw [Nat.beq_eq,c7,c7]
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,Nat.testBit_lor,C3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,Bool.or_eq_true]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   . exact Or.inl (Or.inl h1)
   . exact Or.inl (Or.inr h2)
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [x8 (hwf w hw)];simp [hr,hu1,hu2]
   . right;rw [List.any_eq_true]
     obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true;rw [x8 (hwf w hw)];simp [hr,hu1,hu2]
 . simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr)
   have h3:rest.any (fun w=>(b5 true w).testBit r)=false:=by
    cases hq:rest.any (fun w=>(b5 true w).testBit r)
    . rfl
    . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp hq
      change w.s1.testBit r=true at hwr
      rw [x8 (hwf w hw)] at hwr;simp [hr] at hwr
   simp [h1,h2,h3]
lemma Fw {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} :
  ∀ (ws:List F),(ws.map F.tt).Nodup->(∀ w ∈ ws,b3 M pairs lanes w) ->
  ∀ (R S:Finset ℕ) (r0 sA:ℕ),
   R ⊆ (ws.map F.tt).toFinset->S ⊆ (ws.map F.tt).toFinset->Disjoint R S ->
   (∀ r (hr:r < pairs.length),r0.testBit r=true\/sA.testBit r=true \/
    (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
    (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) ->
   (∀ r,pairs.length ≤ r->r0.testBit r=false/\sA.testBit r=false) ->
   v2 (2^pairs.length - 1) ws r0 sA=true:=by
 intro ws;induction ws with
 | nil =>
  intro _ _ R S r0 sA hR hS _ hcov hhi
  have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
  have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
  subst hR0 hS0
  change Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  rw [Nat.beq_eq,c7];apply Nat.eq_of_testBit_eq;intro r
  rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
  by_cases hr:r < pairs.length
  . simp only [hr,decide_true,Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
    . exact Or.inl h1
    . exact Or.inr h2
    . simp at hw
    . simp at hw
  . simp only [hr,decide_false]
    have ⟨h1,h2⟩:=hhi r (Nat.le_of_not_lt hr);simp [h1,h2]
 | cons w rest ih =>
  intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
  have hnd':w.tt ∉ rest.map F.tt/\(rest.map F.tt).Nodup:=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b3 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  change (let wA:=Nat.land w.hi w.s1
   let suf:=A6 rest
   fun r0 sA=>Bool.rec (let r1:=Nat.lor r0 w.s0;let s1:=Nat.lor sA wA;
    Bool.rec (Bool.rec (c6
     (Bool.rec false (v2 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Bool.rec false (v2 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1))))
     (Bool.rec false (v2 (2^pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2^pairs.length - 1)))
     (Nat.beq s1 sA))
     (Bool.rec false (v2 (2^pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2^pairs.length - 1)))
     (Nat.beq r1 r0))
    true (Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1))) r0 sA=true
  simp only [i3,J6]
  by_cases hdone:Nat.beq (Nat.lor r0 sA) (2^pairs.length - 1)=true
  . simp only [hdone,↓reduceIte]
  . simp only [hdone,Bool.false_eq_true,↓reduceIte]
    have hsub_er:∀ (A:Finset ℕ),A ⊆ ((w::rest).map F.tt).toFinset->A.erase w.tt ⊆ (rest.map F.tt).toFinset:=by
     intro A hA u hu
     have hu':=Finset.mem_erase.mp hu
     have hm:=List.mem_toFinset.mp (hA hu'.2)
     exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
    have hhi_r1:∀ r,pairs.length ≤ r->(Nat.lor r0 w.s0).testBit r=false/\sA.testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [c7,Nat.testBit_lor,o5 hwf_w];simp [h1,h2,hlt]
    have hhi_s1:∀ r,pairs.length ≤ r->r0.testBit r=false/\(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=false:=by
     intro r hr;have ⟨h1,h2⟩:=hhi r hr
     have hlt:¬ r < pairs.length:=by omega
     rw [c7,Nat.testBit_lor,c9,C1 hwf_w];simp [h1,h2,hlt]
    have hcov_R:w.tt ∉ S->∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
      (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwS r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;rw [c7,Nat.testBit_lor,h1];rfl
     . right;left;exact h2
     . by_cases huw:u=w.tt
       . subst huw;left;rw [c7,Nat.testBit_lor,o5 hwf_w];simp [hr,hu1,hu2]
       . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
     . right;right;right;exact ⟨u,hu,hu1,hu2⟩
    have hcov_S:w.tt ∉ R->∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
      (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
      (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
     intro hwR r hr
     rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
     . left;exact h1
     . right;left;rw [c7,Nat.testBit_lor,h2];rfl
     . right;right;left;exact ⟨u,hu,hu1,hu2⟩
     . by_cases huw:u=w.tt
       . subst huw;right;left;rw [c7,Nat.testBit_lor,c9,C1 hwf_w];simp [hr,hu1,hu2]
       . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
    by_cases hr1:Nat.beq (Nat.lor r0 w.s0) r0=true
    . simp only [hr1,↓reduceIte]
      have heq_r:Nat.lor r0 w.s0=r0:=Nat.beq_eq.mp hr1
      have hcov':∀ r (hr:r < pairs.length),r0.testBit r=true\/(Nat.lor sA (Nat.land w.hi w.s1)).testBit r=true \/
        (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
        (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
       intro r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       . left;exact h1
       . right;left;rw [c7,Nat.testBit_lor,h2];rfl
       . by_cases huw:u=w.tt
         . subst huw;left;rw [← heq_r,c7,Nat.testBit_lor,o5 hwf_w];simp [hr,hu1,hu2]
         . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
       . by_cases huw:u=w.tt
         . subst huw;right;left;rw [c7,Nat.testBit_lor,c9,C1 hwf_w];simp [hr,hu1,hu2]
         . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      have hsuf:=C9 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
      simp only [hsuf,↓reduceIte]
      exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
       (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
    . simp only [hr1,Bool.false_eq_true,↓reduceIte]
      by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA=true
      . simp only [hs1,↓reduceIte]
        have heq_s:Nat.lor sA (Nat.land w.hi w.s1)=sA:=Nat.beq_eq.mp hs1
        have hcov':∀ r (hr:r < pairs.length),(Nat.lor r0 w.s0).testBit r=true\/sA.testBit r=true \/
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         . left;rw [c7,Nat.testBit_lor,h1];rfl
         . right;left;exact h2
         . by_cases huw:u=w.tt
           . subst huw;left;rw [c7,Nat.testBit_lor,o5 hwf_w];simp [hr,hu1,hu2]
           . right;right;left;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
         . by_cases huw:u=w.tt
           . subst huw;right;left;rw [← heq_s,c7,Nat.testBit_lor,c9,C1 hwf_w];simp [hr,hu1,hu2]
           . right;right;right;exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:=C9 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
      . simp only [hs1,Bool.false_eq_true,↓reduceIte,f2,Bool.or_eq_true]
        by_cases hwS:w.tt ∈ S
        . right
          have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
          have hRrest:R ⊆ (rest.map F.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
          have hsuf:=C9 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
           hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
        . left
          have hSrest:S ⊆ (rest.map F.tt).toFinset:=fun u hu =>
           List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
          have hsuf:=C9 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
           (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma I0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k:ℕ} {zs:List ℕ} {ws:List F} (hnd:(ws.map F.tt).Nodup)
  (hwf:∀ w ∈ ws,b3 M pairs lanes w)
  (h:l8 (b2 M) (c4 M) target zs (ws.map F.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  u0 (2^pairs.length - 1) ws=true:=by
 unfold u0;rw [i3,v3]
 by_cases h0:Nat.beq (a2 false ws) (2^pairs.length - 1)=true
 . simp only [h0,↓reduceIte]
 . simp only [h0,Bool.false_eq_true,↓reduceIte]
   have hcard_le:=n4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
   by_cases htight:zs.length+1=k
   . exfalso
     have hcut0:=u8 hp hnd hwf h (Nat.le_refl _) (by omega)
     simp [hcut0] at h0
   . have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
      Fm hp zs (ws.map F.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
     exact Fw ws hnd hwf R S 0 0 hR hS hdisj
      (fun r hr=>Or.inr (Or.inr (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma Q1 {M target:ℕ} {zs:List ℕ} {ws:List F}
  (hnd:(ws.map F.tt).Nodup)
  (h:l8 (b2 M) (c4 M) target zs (ws.map F.tt).toFinset) (hle:zs.length ≤ 1) :
  m6 target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=x5 hnd h
  simp [m6,f2,ha]
 | cons z zs =>
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle;omega)
  subst hz0
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  change insert z rest={target} at htl
  have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
  have hr0:rest=∅:=by
   have hc:=congrArg Finset.card htl
   rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
   exact Finset.card_eq_zero.mp (by omega)
  subst hr0
  have hzg:z=target:=Finset.singleton_injective (by simpa using htl)
  subst hzg
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':(ws.map F.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map F.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
    match ws,hlen,hs' with
    | [x,y],_,hs' =>
     have hxy_fs:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have hxy:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      have hne:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [m6,f2,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [m6,f2,Bool.or_eq_true,Nat.beq_eq,c9];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [m6,f2,Bool.or_eq_true,Nat.beq_eq,c7];right;rw [h1,h2,Nat.or_comm,← he]
  . have hs':(ws.map F.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=x5 hnd hs'
    simp only [c4,Finset.mem_filter,Finset.mem_singleton] at hz
    have hae:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa [← Nat.xor_assoc] using this.symm
    simp [m6,f2,hx,hae]
lemma Q2 {M target:ℕ} {zs:List ℕ} {ws:List F}
  (hnd:(ws.map F.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:l8 (b2 M) (c4 M) target zs (ws.map F.tt).toFinset) (hle:zs.length ≤ 2) :
  u4 M target (M^^^target) ws=true:=by
 have hcomp_and_or:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha
    simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢
    revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply Nat.eq_of_testBit_eq;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha
    simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢
    revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length ≤ 1
 . have hr1:=Q1 hnd h h1
   cases ws with
   | nil=>simp [m6] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [u4,m6] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [m6,f2,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [u4,f2,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [m6] at hr1
 . have hlen2:zs.length=2:=by omega
   have hcard_ws:=n4 h
   rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
   match zs,hlen2 with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨c0,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
    change insert z2 rest2={target} at htl
    have hzr2:z2 ∉ rest2:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
    have hr20:rest2=∅:=by
     have hc:=congrArg Finset.card htl
     rw [Finset.card_insert_of_notMem hzr2,Finset.card_singleton] at hc
     exact Finset.card_eq_zero.mp (by omega)
    subst hr20
    have hz2g:z2=target:=Finset.singleton_injective (by simpa using htl)
    subst z2
    have hs1':insert z1 rest1=A2:=by simpa using hs1
    have hzr1:z1 ∉ rest1:=fun hm=>hout1 (hs0 ▸ Finset.mem_union_right _ hm)
    have hws_ne:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     rcases hok1 with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
      exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
    match ws,hcard_ws,hws_ne with
    | [x],_,_ =>
     have hxfs:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . exfalso
       have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
       have hb:b ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
       simp only [Finset.mem_singleton] at ha hb;exact hab (ha.trans hb.symm)
     . have hxa:x.tt=a:=by
        have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
        exact (Finset.mem_singleton.mp ha).symm
       have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
       have hr1_sub:rest1 ⊆ {a}:=by
        intro u hu;have:u ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_right _ hu
        simpa [hxa] using this
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . exfalso
         have hsub2:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
         have hu:u=z1\/u=a:=by simpa using hsub2 (by simp)
         have hv:v=z1\/v=a:=by simpa using hsub2 (by simp)
         have huv_pair:(u=z1/\v=a)\/(u=a/\v=z1):=by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
           first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . rcases hz2.1 with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
         . rcases hz2.1 with h | h
           . exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:target=M^^^z1:=by
          have:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rwa [← hu_eq] at this
         have hxt:x.tt=target:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,hxa]
         simp [u4,f2,hxt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
     have hxyfs:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     simp only [u4,f2,Bool.or_eq_true,Nat.beq_eq,c9,c7,n2]
     have hmem_xy:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← hxyfs] at hu;simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
     . have hab_xy:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
        have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
         first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
       have hz1_op:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
        rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact hz1.1
        . rcases hz1.1 with h | h
          . left;rw [h,Nat.and_comm]
          . right;rw [h,Nat.or_comm]
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . have hz1_uv:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
          simpa using this
         have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases hz1_uv with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
            exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
            exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,hpair⟩:=hother
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         have htz:target=z1&&&w\/target=z1|||w:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
           (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
          refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq;intro r;simp only [Nat.testBit_land,Nat.testBit_lor];cases p.testBit r <;> cases q.testBit r <;> rfl)
         rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
         . right;right;left;rw [h,(habsorb x.tt y.tt).1]
         . left;rw [h,(habsorb x.tt y.tt).2.1]
         . right;right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).1,Nat.and_comm]
         . right;left;rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).2.1]
         . left;rw [h,(habsorb x.tt y.tt).2.2.1]
         . right;right;right;left;rw [h,(habsorb x.tt y.tt).2.2.2]
         . right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
         . right;right;right;left;rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.2,Nat.or_comm]
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:z1=M^^^target:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rw [← hu_eq] at h1
          have:=congrArg (M^^^·) h1;simpa [← Nat.xor_assoc] using this.symm
         rcases hz1_op with he | he
         . right;right;right;right;left;exact he.symm.trans hz2_eq
         . right;right;right;right;right;left;exact he.symm.trans hz2_eq
     . have ha_xy:a=x.tt\/a=y.tt:=hmem_xy a (Finset.mem_union_left _ (by simp))
       have hz1_eq:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
       rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
       . have hz1_uv:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
          simpa using this
         have hother:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases hz1_uv with rfl | rfl
          . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left huv.symm
            exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left huv
            exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,hpair⟩:=hother
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
         have htz:target=z1&&&w\/target=z1|||w:=by
          rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
         . exfalso
           have hza:=hcomp_and_or x.tt (hsub x (by simp))
           rcases htz with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
         . rcases htz with h | h
           . right;right;right;right;right;right;left;exact (hz1_eq ▸ h).symm
           . right;right;right;right;right;right;right;left;exact (hz1_eq ▸ h).symm
         . rcases htz with h | h
           . right;right;right;right;right;right;right;right;left;rw [Nat.and_comm];exact (hz1_eq ▸ h).symm
           . right;right;right;right;right;right;right;right;right;rw [Nat.or_comm];exact (hz1_eq ▸ h).symm
         . exfalso
           have hza:=hcomp_and_or y.tt (hsub y (by simp))
           rcases htz with h | h
           . exact ht0 (h.trans (hz1_eq ▸ hza.1))
           . exact ht1 (h.trans (hz1_eq ▸ hza.2))
       . have hu_eq:z1=u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
         have hz2_eq:target=M^^^z1:=by
          have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
          rwa [← hu_eq] at h1
         have hat:a=target:=by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
         rcases ha_xy with rfl | rfl
         . left;exact hat
         . right;left;exact hat
    | [x,y,w],_,_ =>
     have hnd3:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp hnd
      have h2:=List.nodup_cons.mp h1.2
      exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have h3fs:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have hcard3:(A1 ∪ rest1).card=3:=by
      rw [← h3fs,Finset.card_insert_of_notMem (by simp [hnd3.1,hnd3.2.1]),
        Finset.card_insert_of_notMem (by simp [hnd3.2.2]),Finset.card_singleton]
     rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,_⟩
     . rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,_⟩
       . have hrcard:rest1.card=1:=by
          have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
         obtain ⟨c,hc_eq⟩:=Finset.card_eq_one.mp hrcard
         subst hc_eq
         have huv_pair:(u=z1/\v=c)\/(u=c/\v=z1):=by
          have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
          have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
           first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
         have habc:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
          rw [h3fs];ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];constructor <;> first | (rintro ((h | h) | h) <;> simp [h]) | (rintro (h | h | h) <;> simp [h])
         have ha_nc:a≠c:=by
          intro he;subst he
          have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
          rw [this] at hcard3;have:=Finset.card_insert_le a {b};simp at this;omega
         have hb_nc:b≠c:=by
          intro he;subst he
          have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
          rw [this] at hcard3;have:=Finset.card_insert_le a {b};simp at this;omega
         have hperm3:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
                (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
                (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
          have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
          have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
          have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=habc ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
          rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
           first
           | exact absurd rfl hab
           | exact absurd rfl ha_nc
           | exact absurd rfl hb_nc
           | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
           | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
           | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
           | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
         simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
         have htz:target=z1&&&c\/target=z1|||c:=by
          rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact hz2.1
          . rcases hz2.1 with h | h
            . left;rw [h,Nat.and_comm]
            . right;rw [h,Nat.or_comm]
         simp only [u4,f2,Bool.or_eq_true,Nat.beq_eq,c9,c7]
         have hl3:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
           (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
           (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
          refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
           (apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_land,Nat.testBit_lor];
            cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
         rcases hperm3 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
          rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
         all_goals
          try (rw [Nat.and_comm y.tt x.tt] at h)
          try (rw [Nat.or_comm y.tt x.tt] at h)
          try (rw [Nat.and_comm w.tt x.tt] at h)
          try (rw [Nat.or_comm w.tt x.tt] at h)
          try (rw [Nat.and_comm w.tt y.tt] at h)
          try (rw [Nat.or_comm w.tt y.tt] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
          try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
          simp [← h]
       . exfalso
         have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
         rw [Finset.card_insert_of_notMem hzr1] at hc1
         have hr0:rest1.card=0:=by omega
         have hu:=Finset.card_union_le ({a,b}:Finset ℕ) rest1
         have h2:=Finset.card_insert_le a {b};simp at h2;omega
     . exfalso
       have hrcard:rest1.card ≤ 1:=by
        rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
        . have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
          rw [Finset.card_insert_of_notMem hzr1] at hc2;omega
        . have hc1:(insert z1 rest1).card=1:=by rw [hs1',Finset.card_singleton]
          rw [Finset.card_insert_of_notMem hzr1] at hc1;omega
       have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1;rw [Finset.card_singleton] at hu;omega
    | _::_::_::_::_,hc,_=>simp only [List.length_cons] at hc;omega
def c3 (ws:List F) (l:ℕ):ℕ:=(ws.map fun w=>a3 w.c l).sum
lemma Gf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List F} (hnd:(ws.map F.tt).Nodup) (hwf:∀ w ∈ ws,b3 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  c3 ws l ≤ ((ws.map F.tt).toFinset.filter (fun t=>c1 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [c3]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp hnd
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b3 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have iht:=ih hnd'.2 hwf_r
  have ⟨hc1,hcP⟩:=(n5 hwf_w).2 l hl
  simp only [c3,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
  have hnm:w.tt ∉ (rest.map F.tt).toFinset.filter (fun t=>c1 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:c1 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm];unfold c3 at iht;omega
  . have hc0:a3 w.c l=0:=by
     by_contra hne;exact hf (hcP (by omega))
    simp only [hf,hc0,Nat.zero_add];exact iht
lemma Gd {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List F} {a b:F} :
  ∀ (l1 acc:List F) (accCut:ℕ) (post:List F) (c:o3),
   (c ∈ j6 cell m60 guard d maxNext sz ls pz ws a b (b5 d a) (b5 d b)
      (Nat.lor accCut (a2 d l1)) (j8 pre (l1.reverse++acc) post) post false \/
    c ∈ j6 cell m60 guard d maxNext sz ls pz ws a b (b5 d a) (b5 d b)
      (Nat.lor accCut (a2 d l1)) (j8 pre (l1.reverse++acc) post) post true) ->
   c ∈ p0 cell m60 guard d maxNext sz ls pz ws a (b5 d a) pre (l1++(b::post)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut post c hc
  simp only [List.nil_append,p0,List.mem_append,List.reverse_nil,p3,c7,Nat.or_zero] at hc ⊢
  rcases hc with h | h
  . exact Or.inl (Or.inl h)
  . exact Or.inl (Or.inr h)
 | cons y ys ih =>
  intro acc accCut post c hc
  simp only [List.cons_append,p0,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (b5 d y)) post c
  simpa [List.reverse_cons,List.append_assoc,d7,c7,Nat.or_assoc] using hc
lemma Ge {cell m60 guard:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List F} {a b:F} :
  ∀ (l0 acc:List F) (accCut:ℕ) (l1 post:List F) (c:o3),
   (c ∈ j6 cell m60 guard d maxNext sz ls pz ws a b (b5 d a) (b5 d b)
      (Nat.lor (Nat.lor accCut (a2 d l0)) (a2 d l1)) (j8 (l0.reverse++acc) l1.reverse post) post false \/
    c ∈ j6 cell m60 guard d maxNext sz ls pz ws a b (b5 d a) (b5 d b)
      (Nat.lor (Nat.lor accCut (a2 d l0)) (a2 d l1)) (j8 (l0.reverse++acc) l1.reverse post) post true) ->
   c ∈ l5 cell m60 guard d maxNext sz ls pz ws (l0++(a::(l1++(b::post)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 post c hc
  simp only [List.nil_append,l5,List.mem_append,List.reverse_nil,p3,c7,Nat.or_zero] at hc ⊢
  left;exact Gd l1 [] accCut post c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 post c hc
  simp only [List.cons_append,l5,List.mem_append];right
  apply ih (y::acc) (Nat.lor accCut (b5 d y)) l1 post c
  simpa [List.reverse_cons,List.append_assoc,d7,c7,Nat.or_assoc] using hc
lemma R3 {l1 l2:List F} (hp:l1.Perm l2) (l:ℕ):c3 l1 l=c3 l2 l :=
 (hp.map _).sum_eq
def j4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) 0 then 1 else 0)+64*j4 tt rest
def j5 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if Nat.beq (Nat.land tt m) m then 1 else 0)+64*j5 tt rest
lemma Gg (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  z9 (j4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [j4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold j4
  have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [j1];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*j4 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,c9] using he
    | succ l =>
     rw [j0]
     have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0)+64*j4 tt rest)/64 =
       j4 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma Gh (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  z9 (j5 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [j5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold j5
  have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [j1];simp only [List.getD_cons_zero]
     have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*j5 tt rest) % 64 =
       (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨hbit,fun he=>?_⟩
     simpa [Nat.beq_eq,c9] using he
    | succ l =>
     rw [j0]
     have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0)+64*j5 tt rest)/64 =
       j5 tt rest:=by omega
     rw [hd];simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma z4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List F} (hwf:∀ w ∈ ws,b3 M pairs lanes w) (hlen:ws.length ≤ 63) :
  b7 ws < 64^lanes.length /\
  ∀ l < lanes.length,a3 (b7 ws) l=c3 ws l/\c3 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [b7,c3,C8],by simp [c3]⟩⟩
 | cons w rest ih =>
  have hwf_w:=hwf w (by simp)
  have hwf_r:∀ x ∈ rest,b3 M pairs lanes x:=fun x hx=>hwf x (List.mem_cons_of_mem _ hx)
  have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen;omega)
  have hc_bl:=n5 hwf_w
  have hadd:=P1 lanes.length w.c (b7 rest) hc_bl.1 hlt_r (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).1;have:=(hl_r l hl).2
   simp only [List.length_cons] at hlen;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩
  change a3 (w.c+b7 rest) l=a3 w.c l+c3 rest l /\
   a3 w.c l+c3 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(hl_r l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(hl_r l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section LiveNB
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def d2:Bool->ℕ->Finset α->Prop
 | _,0,av=>goal ∈ av
 | nb,k+1,av=>d2 nb k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,d2 nb k (insert z av)) \/
   (nb=true/\∃ a ∈ av,∃ z ∈ uop a,d2 false k (insert z av))
def d6:Bool->ℕ->Finset α->Finset α->Prop
 | _,0,av0,av=>av ⊆ av0
 | used,u+1,av0,av=>d6 used u av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,d6 used u (insert z av0) av) \/
   (used=true/\∃ a ∈ av0,∃ z ∈ uop a,d6 false u (insert z av0) av)
def T6:Bool->Finset α->α->Prop
 | false,A,z=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true,A,z=>∃ a,A={a}/\z ∈ uop a
def j3 (u:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,T6 bop uop u A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def d3:Bool->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nb,z::zs,s =>
   (∃ s',j3 bop uop false s z s'/\d3 nb zs s') \/
   (nb=true/\∃ s',j3 bop uop true s z s'/\d3 false zs s')
variable {bop uop goal}
theorem I5 {nb:Bool} {k n:ℕ} {av:Finset α} (h:d2 bop uop goal nb k av) (hle:k ≤ n) :
  d2 bop uop goal nb n av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact Or.inl ih
theorem I1 {k:ℕ} {av:Finset α} (h:d2 bop uop goal false k av) :
  d2 bop uop goal true k av:=by
 induction k generalizing av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem x9 {nb:Bool} {k:ℕ} {av1 av2:Finset α} (h:d2 bop uop goal nb k av1) (hsub:av1 ⊆ av2) :
  d2 bop uop goal nb k av2:=by
 induction k generalizing nb av1 av2 with
 | zero=>exact hsub h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip hsub)
  . exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
  . exact Or.inr (Or.inr ⟨hnb,a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem H7 {used:Bool} {u:ℕ} {av0 av1 av2:Finset α}
  (h:d6 bop uop used u av0 av1) (hsub:av2 ⊆ av1):d6 bop uop used u av0 av2:=by
 induction u generalizing used av0 with
 | zero=>exact hsub.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,a,ha,z,hz,ih tail⟩)
theorem P0 {u:ℕ} {av0 av:Finset α} (h:d6 bop uop false u av0 av) :
  d6 bop uop true u av0 av:=by
 induction u generalizing av0 with
 | zero=>exact h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem P7 {nb:Bool} {u m:ℕ} {av0 av:Finset α}
  (hr:d6 bop uop (!nb) u av0 av) (hb:d2 bop uop goal nb m av) :
  d2 bop uop goal true (u+m) av0:=by
 have go:∀ (used nb':Bool) (u:ℕ) (av0:Finset α),
   (used=true->nb'=false) ->
   d6 bop uop used u av0 av->d2 bop uop goal nb' m av ->
   d2 bop uop goal (used||nb') (u+m) av0:=by
  intro used nb' u;induction u generalizing used with
  | zero =>
   intro av0 _ hr hb
   have hsub:=x9 hb hr
   rw [Nat.zero_add]
   cases used <;> cases nb' <;> simp only [Bool.false_or,Bool.true_or] at *
   . exact hsub
   . exact hsub
   . exact I1 hsub
   . exact hsub
  | succ u ih =>
   intro av0 hdisj hr hb
   rw [Nat.succ_add]
   rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨hu,a,ha,z,hz,tail⟩
   . exact Or.inl (ih used av0 hdisj skip hb)
   . exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih used (insert z av0) hdisj tail hb⟩)
   . subst hu
     have hnb0:nb'=false:=hdisj rfl
     subst hnb0
     have htl:=ih false (insert z av0) (fun h=>Bool.noConfusion h) tail hb
     exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,htl⟩)
 have hres:=go (!nb) nb u av0 (by cases nb <;> simp) hr hb
 cases nb <;> simpa using hres
theorem O9 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:d6 bop uop used u av0 av) :
  d6 bop uop used (u+1) av0 av:=Or.inl h
theorem P3 {used:Bool} {u:ℕ} {av0 av:Finset α} (h:d6 bop uop used u av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a≠b) (hz:z ∈ bop a b) :
  d6 bop uop used (u+1) av0 (insert z av):=by
 induction u generalizing used av0 with
 | zero =>
  exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hu,x,hx,w,hw,tail⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Or.inr (Or.inr ⟨hu,x,hx,w,hw,ih tail⟩)
theorem P4 {u:ℕ} {av0 av:Finset α} (h:d6 bop uop false u av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  d6 bop uop true (u+1) av0 (insert z av):=by
 induction u generalizing av0 with
 | zero =>
  exact Or.inr (Or.inr ⟨rfl,a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨hfl,_⟩
  . exact Or.inl (ih skip)
  . exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
  . exact Bool.noConfusion hfl
theorem Fg {used:Bool} {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:d6 bop uop used u av0 s) (hs:j3 bop uop false s z s') :
  d6 bop uop used (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact H7 (P3 hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
theorem Fh {u:ℕ} {av0 s s':Finset α} {z:α}
  (hr:d6 bop uop false u av0 s) (hs:j3 bop uop true s z s') :
  d6 bop uop true (u+1) av0 s':=by
 rcases hs with ⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩
 have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
 have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
 exact H7 (P4 hr ha hz) (Finset.insert_subset_insert z hsub)
theorem H8 {zs:List α} {s:Finset α} (h:d3 bop uop goal false zs s) :
  d3 bop uop goal true zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',hs,htl⟩ | ⟨hfl,_⟩
  . exact Or.inl ⟨s',hs,ih htl⟩
  . exact Bool.noConfusion hfl
theorem j9 {nb:Bool} {zs:List α} {s:Finset α}
  (h:d3 bop uop goal nb zs s):l8 bop uop goal zs s:=by
 induction zs generalizing nb s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨_,s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inr hok,hout,hs,rfl⟩,ih htl⟩
theorem Ff {zs:List α} {s:Finset α}
  (h:d3 bop uop goal false zs s):l8 bop (fun _=>∅) goal zs s:=by
 induction zs generalizing s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . exact ⟨insert z rest,⟨A,rest,Or.inl hok,hout,hs,rfl⟩,ih htl⟩
  . exact Bool.noConfusion hfl
theorem Q0 {nb:Bool} {k:ℕ} {av:Finset α} (h:d2 bop uop goal nb k av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,d3 bop uop goal nb zs s:=by
 induction k generalizing nb av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨hnb,a,ha,z,hz,tail⟩
  . obtain ⟨zs,hlen,s,hs,htr⟩:=ih skip
    exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
  . obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
    . have hzmem:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have hzout:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have hrest:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu
       exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
      refine ⟨z::zs,Nat.succ_le_succ hlen,s,hs,Or.inl ⟨insert z rest,
       ⟨{a,b},rest,⟨a,b,hab,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
  . subst hnb
    obtain ⟨zs,hlen,t,ht,htr⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,H8 htr⟩
    . have hzmem:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have hzout:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht)
      let rest:=t.erase z
      have hrest:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu
       exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ rest
      have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
      refine ⟨z::zs,Nat.succ_le_succ hlen,s,hs,Or.inr ⟨rfl,insert z rest,
       ⟨{a},rest,⟨a,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,Finset.insert_erase hzmem] using htr
theorem O5 {nb:Bool} {zs:List α} {s:Finset α} (h:d3 bop uop goal nb zs s) :
  d2 bop uop goal nb zs.length s:=by
 induction zs generalizing nb s with
 | nil=>change s={goal} at h;rw [h];exact Finset.mem_singleton_self goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩ |
         ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
  . have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
     b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,x9 hb hsub⟩)
  . subst hnb
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    exact Or.inr (Or.inr ⟨rfl,a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,x9 hb hsub⟩)
end LiveNB
section PorNB
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def y1 (u:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,T6 bop uop u A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i7:Bool->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nb,ls,z::zs,s =>
   (∃ s',y1 bop uop false ls s z s'/\i7 nb z zs s') \/
   (nb=true/\∃ s',y1 bop uop true ls s z s'/\i7 false z zs s')
def m2:Bool->List ℕ->Finset ℕ->Finset ℕ->Prop
 | used,[],s0,s=>used=false/\s=s0
 | used,z::zs,s0,s =>
   (∃ sm,j3 bop uop false s0 z sm/\m2 used zs sm s) \/
   (used=true/\∃ sm,j3 bop uop true s0 z sm/\m2 false zs sm s)
variable {bop uop goal}
theorem m8 {nb:Bool} {ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:i7 bop uop goal nb ls zs s):d3 bop uop goal nb zs s:=by
 induction zs generalizing nb ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩ | ⟨hnb,s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
  . exact Or.inl ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
  . exact Or.inr ⟨hnb,s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma Gj {u1 u2:Bool} {s0 s1 c0:Finset ℕ} {z1 z2:ℕ}
  (h1:j3 bop uop u1 s0 z1 s1) (h2:j3 bop uop u2 s1 z2 c0)
  (hnot:¬ y1 bop uop u2 z1 s1 z2 c0) :
  (∃ s' ⊆ s0,j3 bop uop u1 s' z1 c0) \/
  (z2 < z1/\∃ sm,j3 bop uop u2 s0 z2 sm/\j3 bop uop u1 sm z1 c0):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
 have hcond:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1 ∉ A2:=fun hm=>hcond (Or.inr (Or.inl hm))
 have hlt:z2 < z1:=by
  have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h=>hcond (Or.inr (Or.inr h)))
  omega
 have hz1_r2:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
  exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
 let Q:=r2.erase z1
 have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 r2
 have hr2_eq:r2=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
 have hz1_nr1:z1 ∉ r1:=fun hm=>hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
 have hr1_eq:r1=A2 ∪ Q:=by
  ext x
  have hmem:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [hz1_nr1,hz1_nA2,hz1_nQ]
  . simpa [Finset.mem_insert,hx] using hmem
 by_cases hz2_0:z2 ∈ s0
 . left
   have hz2_nr1:z2 ∉ r1:=fun hm=>hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
   have hz2_A1:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
   refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,hok1,?_,?_,?_⟩
   . rw [hs0,hr1_eq];exact Finset.union_subset_union_right Finset.subset_union_right
   . intro hm;exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
   . ext x;simp only [Finset.mem_union,Finset.mem_insert]
     constructor
     . rintro (h | h)
       . exact Or.inl h
       . exact Or.inr (Or.inr h)
     . rintro (h | rfl | h)
       . exact Or.inl h
       . exact Or.inl hz2_A1
       . exact Or.inr h
   . rw [hs2,hr2_eq,Finset.insert_comm]
 . right
   refine ⟨hlt,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,hok2,hz2_0,?_,rfl⟩,
    ⟨A1,insert z2 Q,hok1,?_,?_,?_⟩⟩
   . rw [hs0,hr1_eq];ext x;simp only [Finset.mem_union];constructor <;> first | (rintro ((h | h) | h) <;> simp [h]) | (rintro (h | h | h) <;> simp [h])
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact hne he
     . exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
   . rw [Finset.union_insert]
   . rw [hs2,hr2_eq,Finset.insert_comm]
lemma Gk {u1 u2:Bool} {p:List ℕ} {s0 s1 c0:Finset ℕ} {z:ℕ}
  (hdisj:u1=true->u2=false)
  (h1:m2 bop uop u1 p s0 s1) (h2:j3 bop uop u2 s1 z c0) :
  m2 bop uop (u1||u2) (p++[z]) s0 c0:=by
 induction p generalizing u1 s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases u2
  . exact Or.inl ⟨c0,h2,rfl,rfl⟩
  . exact Or.inr ⟨rfl,c0,h2,rfl,rfl⟩
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu1,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu1
    have hu2:u2=false:=hdisj rfl
    subst hu2
    exact Or.inr ⟨rfl,sm,hs,ih (fun h=>Bool.noConfusion h) htr⟩
lemma Fe {used nb:Bool} {p q:List ℕ} {s0 s1:Finset ℕ}
  (hdisj:used=true->nb=false)
  (h1:m2 bop uop used p s0 s1) (h2:d3 bop uop goal nb q s1) :
  d3 bop uop goal true (p++q) s0:=by
 induction p generalizing used s0 with
 | nil =>
  rcases h1 with ⟨rfl,rfl⟩
  cases nb
  . exact H8 h2
  . exact h2
 | cons w p ih =>
  rcases h1 with ⟨sm,hs,htr⟩ | ⟨hu,sm,hs,htr⟩
  . exact Or.inl ⟨sm,hs,ih hdisj htr⟩
  . subst hu
    have hnb0:nb=false:=hdisj rfl
    subst hnb0
    have htl:d3 bop uop goal false (p++q) sm:=by
     clear hdisj hs ih
     induction p generalizing sm with
     | nil=>rcases htr with ⟨_,rfl⟩;exact h2
     | cons y ps ihp =>
      rcases htr with ⟨sm',hs',htr'⟩ | ⟨hfl,_⟩
      . exact Or.inl ⟨sm',hs',ihp sm' htr'⟩
      . exact Bool.noConfusion hfl
    exact Or.inr ⟨rfl,sm,hs,htl⟩
lemma Fp {used:Bool} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (hsub:s0 ⊆ av0) (h:m2 bop uop used p s0 s) :
  d6 bop uop used p.length av0 s:=by
 have go:∀ (p:List ℕ) (u:ℕ) (u_pre u_rem:Bool) (s1 c0:Finset ℕ),
   (u_pre=true->u_rem=false) ->
   d6 bop uop u_pre u av0 s1->m2 bop uop u_rem p s1 c0 ->
   d6 bop uop (u_pre||u_rem) (u+p.length) av0 c0:=by
  intro p;induction p with
  | nil =>
   intro u u_pre u_rem s1 c0 _ hr htr
   rcases htr with ⟨rfl,rfl⟩
   simpa using hr
  | cons z p ih =>
   intro u u_pre u_rem s1 c0 hdisj hr htr
   rcases htr with ⟨sm,hst,htl⟩ | ⟨hu,sm,hst,htl⟩
   . have hr':=Fg hr hst
     have res:=ih (u+1) u_pre u_rem sm c0 hdisj hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . subst hu
     have hup:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj rfl))
     subst hup
     have hr':=Fh hr hst
     have res:=ih (u+1) true false sm c0 (fun _=>rfl) hr' htl
     simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 have hres:=go p 0 false used s0 s (fun h=>Bool.noConfusion h) hsub h
 simpa using hres
lemma Fl {used:Bool} {L:List ℕ} {z1:ℕ} {s0 s:Finset ℕ}
  (h:m2 bop uop used (L++[z1]) s0 s) :
  ∃ u_pre u1 s_prev,(u_pre=true->u1=false)/\(u_pre||u1)=used /\
   m2 bop uop u_pre L s0 s_prev/\j3 bop uop u1 s_prev z1 s:=by
 induction L generalizing used s0 with
 | nil =>
  simp only [List.nil_append] at h
  rcases h with ⟨sm,hs1,hsm⟩ | ⟨hu,sm,hs1,hsm⟩
  . rcases hsm with ⟨rfl,rfl⟩
    exact ⟨false,false,s0,fun h=>Bool.noConfusion h,rfl,⟨rfl,rfl⟩,hs1⟩
  . subst hu;rcases hsm with ⟨_,rfl⟩
    exact ⟨false,true,s0,fun h=>Bool.noConfusion h,rfl,⟨rfl,rfl⟩,hs1⟩
 | cons w L ih =>
  rcases h with ⟨sm,hsw,htl⟩ | ⟨hu,sm,hsw,htl⟩
  . obtain ⟨u_pre,u1,s_prev,hdisj,hor,htr_p,hst1⟩:=ih htl
    exact ⟨u_pre,u1,s_prev,hdisj,hor,Or.inl ⟨sm,hsw,htr_p⟩,hst1⟩
  . subst hu
    obtain ⟨u_pre,u1,s_prev,_,hor,htr_p,hst1⟩:=ih htl
    have hu0:u_pre=false/\u1=false:=by cases u_pre <;> cases u1 <;> simp at hor ⊢
    obtain ⟨rfl,rfl⟩:=hu0
    exact ⟨true,false,s_prev,fun _=>rfl,rfl,Or.inr ⟨rfl,sm,hsw,htr_p⟩,hst1⟩
lemma Fz {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d3 bop uop goal true zs s)
  (hmin_lex:∀ ys,ys.length=t->(∃ s' ⊆ av0,d3 bop uop goal true ys s')->¬ v9 ys full_zs) :
  ∀ (sfx pfx:List ℕ) (used:Bool) (s:Finset ℕ),
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   m2 bop uop used pfx s0 s ->
   d3 bop uop goal (!used) sfx s ->
   i7 bop uop goal (!used) (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx used s _ _ _ htr;exact htr
 | cons z2 sfx ih =>
  intro pfx used s heq_full hlen hreach htr
  have step_case:∀ (u2:Bool) (s_next:Finset ℕ),
    (used=true->u2=false) ->
    j3 bop uop u2 s z2 s_next ->
    d3 bop uop goal (!(used||u2)) sfx s_next ->
    y1 bop uop u2 (pfx.getLastD 0) s z2 s_next /\
    i7 bop uop goal (!(used||u2)) z2 sfx s_next:=by
   intro u2 s_next hdisj2 hst2 htr_tl
   have hpor2:y1 bop uop u2 (pfx.getLastD 0) s z2 s_next:=by
    cases hpeq:pfx.reverse with
    | nil =>
     have hp:pfx=[]:=List.reverse_eq_nil_iff.mp hpeq
     subst hp
     rcases hst2 with ⟨A,rest,hok,hz,hs,hs'⟩
     exact ⟨A,rest,hok,Or.inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:pfx=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse hpeq;simpa using this
     have hlast:pfx.getLastD 0=z1:=by rw [hp];simp
     rw [hlast]
     by_contra hnot
     rw [hp] at hreach
     obtain ⟨u_pre,u1,s_prev,hdisj1,hor1,hr_prev,hst1⟩:=Fl hreach
     rcases Gj hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
     . have hr_av:d6 bop uop u_pre prev_rev.reverse.length av0 s' :=
        H7 (Fp hs0 hr_prev) hs'sub
       have htr_short:d3 bop uop goal (!u_pre) (z1::sfx) s':=by
        subst hor1
        cases u1
        . refine Or.inl ⟨s_next,hst_short,?_⟩
          cases u_pre <;> cases u2 <;> simp at hdisj2 htr_tl ⊢
          . exact htr_tl
          . exact H8 htr_tl
          . exact htr_tl
        . have hup0:u_pre=false:=by cases u_pre;rfl;exact False.elim (Bool.noConfusion (hdisj1 rfl))
          subst hup0
          simp at hdisj2 htr_tl
          subst hdisj2
          exact Or.inr ⟨rfl,s_next,hst_short,by simpa using htr_tl⟩
       have hb_tl:d2 bop uop goal (!u_pre) (1+sfx.length) s':=by
        simpa [Nat.add_comm] using O5 htr_short
       have hinv_u:d6 bop uop (!(!u_pre)) prev_rev.reverse.length av0 s':=by simpa using hr_av
       have hb_all:d2 bop uop goal true (prev_rev.reverse.length+(1+sfx.length)) av0 :=
        P7 hinv_u hb_tl
       obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=Q0 hb_all
       have hlt_t:zs'.length < t:=by
        rw [← heq_full,hp] at hlen;simp only [List.length_append,List.length_cons,List.length_nil] at hlen;omega
       exact hmin_len zs' hlt_t s_w hs_w htr_w
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have htr_pair:d3 bop uop goal (!u_pre) (z2::z1::sfx) s_prev:=by
        subst hor1
        cases u_pre <;> cases u1 <;> cases u2 <;> simp at hdisj1 hdisj2 htr_tl ⊢
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inr ⟨rfl,sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inr ⟨rfl,s_next,hst_b,htr_tl⟩⟩
        . exact Or.inl ⟨sm,hst_a,Or.inl ⟨s_next,hst_b,htr_tl⟩⟩
       have htr_ys:d3 bop uop goal true ys s0 :=
        Fe (by cases u_pre <;> simp) hr_prev htr_pair
       have hlen_ys:ys.length=t:=by
        rw [← heq_full,hp] at hlen;simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢;omega
       have hlex:v9 ys full_zs:=by
        have heq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [← heq_full,hp];simp
        rw [heq];exact Fx prev_rev.reverse (Or.inl hlt)
       exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':m2 bop uop (used||u2) (pfx++[z2]) s0 s_next :=
    Gk hdisj2 hreach hst2
   have heq':(pfx++[z2])++sfx=full_zs:=by simpa [List.append_assoc] using heq_full
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (pfx++[z2]) (used||u2) s_next heq' hlen hreach' htr_tl
   rw [hlast'] at htl_por
   exact ⟨hpor2,htl_por⟩
  rcases htr with ⟨s_next,hst2,htr_tl⟩ | ⟨hnb,s_next,hst2,htr_tl⟩
  . have ⟨hpor2,htl_por⟩:=step_case false s_next (fun _=>rfl) hst2 (by simpa using htr_tl)
    exact Or.inl ⟨s_next,hpor2,by simpa using htl_por⟩
  . have hu0:used=false:=by cases used;rfl;simp at hnb
    subst hu0
    have ⟨hpor2,htl_por⟩:=step_case true s_next (fun h=>Bool.noConfusion h) hst2 (by simpa using htr_tl)
    exact Or.inr ⟨rfl,s_next,hpor2,by simpa using htl_por⟩
theorem Gp {k:ℕ} {av0:Finset ℕ} (h:d2 bop uop goal true k av0) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ av0,i7 bop uop goal true 0 zs s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=Q0 h
 have hex:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d3 bop uop goal true zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let t:=Nat.find hex
 have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have ht_spec:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,d3 bop uop goal true zs s:=Nat.find_spec hex
 have hmin_len:∀ zs,zs.length < t->∀ s ⊆ av0,¬ d3 bop uop goal true zs s:=by
  intro zs hlt s hs htr
  exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
  Hb t (fun xs=>∃ s ⊆ av0,d3 bop uop goal true xs s) ht_spec
 refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
 have hpor:=Fz hs hmin_len hlex_min zs [] false s rfl hzs_len ⟨rfl,rfl⟩ htr
 simpa using hpor
end PorNB
section NB1Kernel
theorem Fi {M M' target:ℕ} (hsub:M'&&&M=M')
  (ht0:target&&&M'≠0) (ht1:target&&&M'≠M') :
  ∀ (nb:Bool) (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
   d3 (b2 M) (c4 M) target nb zs s ->
   (∀ w ∈ s,d1 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>c1 M' w=true)).card ≤ zs.length /\
    d2 (b2 M') (c4 M') (target&&&M') nb m av:=by
 intro nb zs;induction zs generalizing nb with
 | nil =>
  intro s av htr hinv
  change s={target} at htr;subst htr
  have hnf:c1 M' target=false:=by
   cases h:c1 M' target
   . rfl
   . rcases (l4 M' target).mp h with h0 | h1
     . exact absurd h0 ht0
     . exact absurd h1 ht1
  have hfc:({target}:Finset ℕ).filter (fun w=>c1 M' w=true)=∅:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
   rintro rfl;simp [hnf]
  refine ⟨0,by simp [hfc],?_⟩
  rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hm
 | cons z zs ih =>
  intro s av htr hinv
  rcases htr with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ |
          ⟨hnb,s',⟨A,rest,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
  . have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,d1 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hb_inv:=hinv b hb_mem
    have hcard_s:(s.filter (fun w=>c1 M' w=true)).card ≤
      (rest.filter (fun w=>c1 M' w=true)).card +
      (if c1 M' a=true then 1 else 0)+(if c1 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=Finset.card_union_le (({a,b}:Finset ℕ).filter (fun w=>c1 M' w=true))
      (rest.filter (fun w=>c1 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>c1 M' w=true)).card ≤
       (if c1 M' a=true then 1 else 0)+(if c1 M' b=true then 1 else 0):=by
      rw [Finset.filter_insert,Finset.filter_singleton]
      split_ifs
      . exact le_trans (Finset.card_insert_le _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>c1 M' w=true)).card =
      (rest.filter (fun w=>c1 M' w=true)).card+(if c1 M' z=true then 1 else 0):=by
     rw [Finset.filter_insert]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    have hboth_flat:c1 M' a=true->c1 M' b=true->c1 M' z=true:=by
     intro hfa hfb
     rw [l4] at hfa hfb ⊢
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz.1 with rfl | rfl
     . rw [j2]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
     . rw [k4]
       rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
    by_cases htriv:c1 M' a=true\/c1 M' b=true\/c1 M' z=true
    . have hz_in:d1 M' av (z&&&M'):=by
       rcases htriv with hfa | hfb | hfz
       . rcases (l4 M' a).mp hfa with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j2,h0];left;simp
           . rw [k4,h0,Nat.zero_or];exact hb_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j2,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hb_inv
           . rw [k4,h1,Nat.or_comm,o7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (l4 M' b).mp hfb with h0 | h1
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j2,h0];left;simp
           . rw [k4,h0,Nat.or_zero];exact ha_inv
         . simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
           rcases hz.1 with rfl | rfl
           . rw [j2,h1,Nat.and_assoc,Nat.and_self];exact ha_inv
           . rw [k4,h1,o7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
       . rcases (l4 M' z).mp hfz with h0 | h1
         . exact Or.inl h0
         . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d1 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih nb (insert z rest) av htl hinv'
      refine ⟨m',?_,hb'⟩
      simp only [List.length_cons]
      cases hfa:c1 M' a <;> cases hfb:c1 M' b
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s';omega
      . have hfz:=hboth_flat hfa hfb
        simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s';omega
    . push Not at htriv
      obtain ⟨hfa,hfb,hfz⟩:=htriv
      have hfa':c1 M' a=false:=Bool.eq_false_iff.mpr hfa
      have hfb':c1 M' b=false:=Bool.eq_false_iff.mpr hfb
      have hfz':c1 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
      rcases P8 av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d1 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,d1 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hbm'⟩:=ih nb (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . subst hnb
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest,d1 M' av (w&&&M'):=fun w hw =>
     hinv w (hs ▸ Finset.mem_union_right _ hw)
    have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
    have ha_inv:=hinv a ha_mem
    have hzeq:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
    have hflat_eq:c1 M' z=c1 M' a:=by
     rw [hzeq,Bool.eq_iff_iff,l4,l4,y4 hsub]
     constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have hcard_s:(s.filter (fun w=>c1 M' w=true)).card ≤
      (rest.filter (fun w=>c1 M' w=true)).card+(if c1 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=Finset.card_union_le (if c1 M' a=true then {a} else ∅)
      (rest.filter (fun w=>c1 M' w=true))
     split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>c1 M' w=true)).card =
      (rest.filter (fun w=>c1 M' w=true)).card+(if c1 M' a=true then 1 else 0):=by
     rw [Finset.filter_insert,hflat_eq]
     split_ifs with hf
     . rw [Finset.card_insert_of_notMem (fun hm=>hzr (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases hfa:c1 M' a=true
    . have hz_in:d1 M' av (z&&&M'):=by
       rcases (l4 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
      have hinv':∀ w ∈ insert z rest,d1 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
      obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
      exact ⟨m',by simp only [List.length_cons];omega,I1 hb'⟩
    . rcases P9 hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,d1 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons];omega,I1 hb'⟩
      . have hinv':∀ w ∈ insert z rest,d1 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
         . rcases hinv_rest w hw' with h0 | h1 | hm
           . exact Or.inl h0
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        obtain ⟨m',hm',hb'⟩:=ih false (insert z rest) (insert (z&&&M') av) htl hinv'
        exact ⟨m'+1,by simp only [List.length_cons];omega,
         Or.inr (Or.inr ⟨rfl,a',ha',z&&&M',hz',hb'⟩)⟩
lemma Q5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List F} (hwf:∀ w ∈ ws,b3 M pairs lanes w)
  (h:d3 (b2 M) (c4 M) target false zs (ws.map F.tt).toFinset) :
  a2 false ws=2^pairs.length - 1:=by
 have hm:=Ff h
 apply Nat.eq_of_testBit_eq;intro r
 rw [C3,Nat.testBit_two_pow_sub_one]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,List.any_eq_true]
   have hpr:=hp _ (List.getElem_mem hr)
   have hgd:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=O8 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    hgd (v6 M pairs[r].1 pairs[r].2) (fun _ _ hz=>False.elim (Finset.notMem_empty _ hz)) hm
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [o5 (hwf w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(b5 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,hwr⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at hwr
     rw [o5 (hwf w hw)] at hwr;simp [hr] at hwr
def m9 (target:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c6 (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def z6 (target:ℕ) (ws:List F):Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a t _=>List.rec (motive:=fun _=>Bool)
   (Nat.beq a.tt target)
   (fun b t2 _=>List.rec (motive:=fun _=>Bool)
    (c6 (Nat.beq a.tt target)
    (c6 (Nat.beq b.tt target)
    (c6 (Nat.beq (Nat.land a.tt b.tt) target)
       (Nat.beq (Nat.lor a.tt b.tt) target))))
    (fun c t3 _=>List.rec (motive:=fun _=>Bool)
     (let ab:=Nat.land a.tt b.tt
      let aob:=Nat.lor a.tt b.tt
      c6 (Nat.beq a.tt target)
      (c6 (Nat.beq b.tt target)
      (c6 (Nat.beq c.tt target)
      (c6 (Nat.beq (Nat.land ab c.tt) target)
      (c6 (Nat.beq (Nat.lor aob c.tt) target)
      (c6 (Nat.beq (Nat.lor ab c.tt) target)
      (c6 (Nat.beq (Nat.land aob c.tt) target)
      (c6 (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
      (c6 (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
      (c6 (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
        (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
lemma P6 {M target:ℕ} {zs:List ℕ} {ws:List F}
  (hnd:(ws.map F.tt).Nodup)
  (h:d3 (b2 M) (c4 M) target false zs (ws.map F.tt).toFinset) (hle:zs.length ≤ 1) :
  m9 target ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=x5 hnd h
  simp [m9,ha]
 | cons z zs =>
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle;omega)
  subst hz0
  rcases h with ⟨s',⟨A,rest,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩ | ⟨hfl,_⟩
  . change insert z rest={target} at htl
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0:rest=∅:=by
     have hc:=congrArg Finset.card htl
     rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
     exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg:z=target:=Finset.singleton_injective (by simpa using htl)
    subst hzg
    have hs':(ws.map F.tt).toFinset={a,b}:=by simpa using hs
    have hlen:ws.length=2:=by
     rw [← List.length_map F.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
    match ws,hlen,hs' with
    | [x,y],_,hs' =>
     have hxy_fs:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have hxy:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      have hne:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
     simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [m9,f2,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [m9,f2,Bool.or_eq_true,Nat.beq_eq,c9];left;rw [h1,h2,Nat.and_comm,← he]
       . simp only [m9,f2,Bool.or_eq_true,Nat.beq_eq,c7];right;rw [h1,h2,Nat.or_comm,← he]
  . exact Bool.noConfusion hfl
lemma Gi {M target:ℕ} {zs:List ℕ} {ws:List F}
  (hnd:(ws.map F.tt).Nodup) (hsub:∀ w ∈ ws,w.tt&&&M=w.tt) (ht0:target≠0) (ht1:target≠M)
  (h:d3 (b2 M) (c4 M) target false zs (ws.map F.tt).toFinset) (hle:zs.length ≤ 2) :
  z6 target ws=true:=by
 by_cases h1:zs.length ≤ 1
 . have hr1:=P6 hnd h h1
   cases ws with
   | nil=>simp [m9] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [m9,z6] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [m9,f2,Bool.or_eq_true,Nat.beq_eq] at hr1
      simp only [z6,f2,Bool.or_eq_true,Nat.beq_eq]
      rcases hr1 with h' | h'
      . exact Or.inr (Or.inr (Or.inl h'))
      . exact Or.inr (Or.inr (Or.inr h'))
     | cons _ _=>simp [m9] at hr1
 . have hlen2:zs.length=2:=by omega
   match zs,hlen2,h with
   | [z1,z2],_,h =>
    rcases h with ⟨s1,⟨A1,r1,⟨a,b,hab,rfl,hz1⟩,hout1,hs0,rfl⟩,htl1⟩ | ⟨hfl,_⟩
    . rcases htl1 with ⟨c0,⟨A2,r2,⟨u,v,huv,rfl,hz2⟩,hout2,hs1,rfl⟩,htl2⟩ | ⟨hfl,_⟩
      . change insert z2 r2={target} at htl2
        have hz2_nr2:z2 ∉ r2:=fun hm=>hout2 (hs1 ▸ Finset.mem_union_right _ hm)
        have hr2_0:r2=∅:=by
         have hc:=congrArg Finset.card htl2
         rw [Finset.card_insert_of_notMem hz2_nr2,Finset.card_singleton] at hc
         exact Finset.card_eq_zero.mp (by omega)
        subst hr2_0
        have hz2_eq:z2=target:=Finset.singleton_injective (by simpa using htl2)
        subst hz2_eq
        have hs1':insert z1 r1={u,v}:=by simpa using hs1
        have hz1_nr1:z1 ∉ r1:=fun hm=>hout1 (hs0 ▸ Finset.mem_union_right _ hm)
        have hr1_card:r1.card=1:=by
         have hc:=congrArg Finset.card hs1'
         rw [Finset.card_insert_of_notMem hz1_nr1,Finset.card_pair huv] at hc;omega
        obtain ⟨c,rfl⟩:=Finset.card_eq_one.mp hr1_card
        have hz1_nc:z1≠c:=fun he=>hz1_nr1 (he ▸ Finset.mem_singleton_self _)
        have huv_eq:({u,v}:Finset ℕ)={z1,c}:=by simpa using hs1'.symm
        have hz2_zc:z2 ∈ b2 M z1 c:=by
         have hu:u ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         have hv:v ∈ ({z1,c}:Finset ℕ):=huv_eq ▸ by simp
         simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         . exact absurd rfl huv
         . exact hz2
         . exact D0 M u v ▸ hz2
         . exact absurd rfl huv
        have hcard_s:(ws.map F.tt).toFinset.card=ws.length:=by
         rw [List.toFinset_card_of_nodup hnd,List.length_map]
        by_cases hc_ab:c=a\/c=b
        ·
         have hs0':(ws.map F.tt).toFinset={a,b}:=by
          rw [hs0];ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];rcases hc_ab with rfl | rfl <;> constructor <;> first | (rintro ((h | h) | h) <;> simp [h]) | (rintro (h | h) <;> simp [h])
         have hlen:ws.length=2:=by rw [← hcard_s,hs0',Finset.card_pair hab]
         have hz2_simpl:z2=a\/z2=b\/z2=(a&&&b)\/z2=(a|||b):=by
          simp only [b2,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2_zc
          rcases hz1.1 with hz1e | hz1e <;> rcases hc_ab with hce | hce <;> rcases hz2_zc.1 with he | he
          . right;right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and];cases a.testBit i <;> cases b.testBit i <;> rfl
          . left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;right;right;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;left;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
          . right;right;right;rw [he,hz1e,hce];apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_or];cases a.testBit i <;> cases b.testBit i <;> rfl
         match ws,hlen,hs0' with
         | [x,y],_,hs0' =>
          have hxy_fs:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs0'
          have hxy:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
           have hx:x.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
           have hy:y.tt ∈ ({a,b}:Finset ℕ):=hxy_fs ▸ by simp
           simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
           have hne:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp hnd).1
           rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
          simp only [z6,f2,Bool.or_eq_true,Nat.beq_eq,c9,c7]
          rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . rcases hz2_simpl with he | he | he | he <;> simp [he]
          . rcases hz2_simpl with he | he | he | he
            . exact Or.inr (Or.inl he.symm)
            . exact Or.inl he.symm
            . exact Or.inr (Or.inr (Or.inl (by rw [Nat.and_comm,← he])))
            . exact Or.inr (Or.inr (Or.inr (by rw [Nat.or_comm,← he])))
        ·
         have hca:c≠a:=fun h=>hc_ab (Or.inl h)
         have hcb:c≠b:=fun h=>hc_ab (Or.inr h)
         have hlen3:ws.length=3:=by
          rw [← hcard_s,hs0]
          have h1:(({a,b}:Finset ℕ) ∪ {c})=insert c {a,b}:=by ext x;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];constructor <;> first | (rintro ((h | h) | h) <;> simp [h]) | (rintro (h | h | h) <;> simp [h])
          rw [h1,Finset.card_insert_of_notMem (by simp [hca,hcb]),Finset.card_pair hab]
         have h3:=Q2 hnd hsub ht0 ht1 (j9 h) (by omega)
         match ws,hlen3,h3 with
         | [x,y,w],_,h3=>exact h3
      . exact Bool.noConfusion hfl
    . exact Bool.noConfusion hfl
def Y8 (next0:ℕ->ℕ->List F->Bool) (a:F) (m60:ℕ) (pre post:List F) (tt pz0 zs0:ℕ):Bool :=
 n3 pre post fun r =>
  next0 tt pz0 (⟨tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,zs0,a.s1,a.b,a.a,a.c⟩::r)
def Y9 (next0:ℕ->ℕ->List F->Bool) (a:F) (m60:ℕ) (pre post:List F) (tt pza zs0:ℕ):Bool :=
 n3 pre post fun r =>
  next0 tt pza (⟨tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,zs0,a.s1,a.b,a.a,a.c⟩::a::r)
def Z0 (m60 guard:ℕ) (maxNext sz:ℕ) (next0:ℕ->ℕ->List F->Bool)
  (a:F) (preCut0:ℕ) (pre post:List F) (tt pz0:ℕ):Bool :=
 let zs0:=Nat.land a.hi a.s1
 let baseZ0:=Nat.lor (Nat.lor preCut0 (u5 post)) zs0
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) false
   (let pza:=Nat.sub pz0 a.c
    Bool.rec (motive:=fun _=>Bool) false
     (Bool.rec (motive:=fun _=>Bool) false
      (Y9 next0 a m60 pre post tt pza zs0)
      (Nat.beq (Nat.lor baseZ0 a.s0) m60))
     (Nat.beq (Nat.land pza guard) guard))
   (Nat.ble (Nat.succ sz) maxNext))
  true
  (Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool) false
    (Y8 next0 a m60 pre post tt pz0 zs0)
    (Nat.beq baseZ0 m60))
   (Nat.ble sz maxNext))
def G4 (cell m60 guard:ℕ) (maxNext sz pz:ℕ) (next0:ℕ->ℕ->List F->Bool) (ws:List F)
  (a:F) (preCut0:ℕ) (pre post:List F) (tt:ℕ):Bool :=
 let pz0:=Nat.sub pz a.c
 Bool.rec (motive:=fun _=>Bool) false
  (Bool.rec (motive:=fun _=>Bool) false
   (Z0 m60 guard maxNext sz next0 a preCut0 pre post tt pz0)
   (k7 cell tt ws))
  (Nat.beq (Nat.land pz0 guard) guard)
def L4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List F->Bool) (ws:List F)
  (rem pre:List F) (preCut0:ℕ):Bool :=
 List.rec (motive:=fun _=>List F->ℕ->Bool) (fun _ _=>false)
  (fun a post ih pre preCut0 =>
   let tt:=Nat.xor cell a.tt
   Bool.rec (motive:=fun _=>Bool) (ih (a::pre) (Nat.lor preCut0 a.s0)) true
    (Bool.rec (motive:=fun _=>Bool) false
     (G4 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post tt)
     (o1 ls a.tt tt)))
  rem pre preCut0
def t7 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List F) (a:F) (preCut0:ℕ) (r post:List F):List o3 :=
 let tt:=Nat.xor cell a.tt
 if !o1 ls a.tt tt then [] else
 let pz0:=Nat.sub pz a.c
 if !Nat.beq (Nat.land pz0 guard) guard then [] else
 if !k7 cell tt ws then [] else
 let zlo:=Nat.xor m60 a.lo
 let zhi:=Nat.xor m60 a.hi
 let zs0:=Nat.land a.hi a.s1
 let nw:F:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ0:=Nat.lor (Nat.lor preCut0 (a2 false post)) zs0
 (if Nat.ble sz maxNext&&Nat.beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=Nat.sub pz0 a.c
  if Nat.ble (Nat.succ sz) maxNext&&Nat.beq (Nat.land pza guard) guard&&Nat.beq (Nat.lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def r4 (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (ws:List F):List F->List F->ℕ->List o3
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  t7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post ++
  r4 cell m60 guard maxNext sz ls pz ws post (a::pre) (Nat.lor preCut0 a.s0)
theorem Kj (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List F->Bool)
  (ws:List F) (a:F) (preCut0:ℕ) (pre post:List F) :
  Bool.rec (motive:=fun _=>Bool) false
   (G4 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post (Nat.xor cell a.tt))
   (o1 ls a.tt (Nat.xor cell a.tt)) =
   (t7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any
    (fun s=>next0 s.ls s.pz s.ws):=by
 unfold G4 Z0 Y8 Y9 t7
 simp only [i3,K6,v3]
 have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=fun b1 c=>by cases b1 <;> simp
 have ho:∀ (b1 c:Bool),(if b1=true then true else c)=(b1||c):=fun b1 c=>by cases b1 <;> simp
 cases o1 ls a.tt (Nat.xor cell a.tt)
 . simp
 . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
   cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
   . simp
   . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
     cases k7 cell (Nat.xor cell a.tt) ws
     . simp
     . simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,I7,
        List.any_cons,List.any_nil,Bool.or_false,hd,ho,Bool.and_assoc]
theorem Li (cell m60 guard:ℕ) (maxNext sz ls pz:ℕ) (next0:ℕ->ℕ->List F->Bool)
  (ws:List F) :
  ∀ rem pre preCut0,
   L4 cell m60 guard maxNext sz ls pz next0 ws rem pre preCut0 =
    (r4 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s=>next0 s.ls s.pz s.ws):=by
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a post ih =>
  intro pre preCut0
  change Bool.rec (motive:=fun _=>Bool)
   (L4 cell m60 guard maxNext sz ls pz next0 ws post (a::pre) (Nat.lor preCut0 a.s0)) true
   (Bool.rec (motive:=fun _=>Bool) false
    (G4 cell m60 guard maxNext sz pz next0 ws a preCut0 pre post (Nat.xor cell a.tt))
    (o1 ls a.tt (Nat.xor cell a.tt)))=_
  rw [Kj,i3,ih]
  simp only [r4,List.any_append]
  cases (t7 cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse++post) post).any (fun s=>next0 s.ls s.pz s.ws) <;> simp
lemma Hc {cell m60 guard:ℕ} {maxNext sz ls pz:ℕ} {ws:List F} {a:F} :
  ∀ (l0 acc:List F) (accCut0:ℕ) (post:List F) (c:o3),
   c ∈ t7 cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut0 (a2 false l0)) ((l0.reverse++acc).reverse++post) post ->
   c ∈ r4 cell m60 guard maxNext sz ls pz ws (l0++(a::post)) acc accCut0:=by
 intro l0;induction l0 with
 | nil=>intro acc accCut0 post c hc;simp only [List.nil_append,List.reverse_nil,p3,c7,Nat.or_zero] at hc ⊢;exact List.mem_append_left _ hc
 | cons x l0 ih =>
  intro acc accCut0 post c hc
  simp only [List.cons_append,r4,List.mem_append];right
  apply ih (x::acc) (Nat.lor accCut0 x.s0) post c
  simpa [List.reverse_cons,List.append_assoc,d7,b5,c7,Nat.or_assoc] using hc
structure d4 where
 nb:Bool
 ls:ℕ
 pz:ℕ
 ws:List F
 deriving DecidableEq
def K2 (cell target m60 guard:ℕ) (nk:ℕ) (next0:ℕ->ℕ->List F->Bool) (ls pz:ℕ) (ws:List F):Bool :=
 let sz:=w6 ws
 Bool.rec (motive:=fun _=>Bool) (A5 cell m60 guard false (Nat.succ nk) sz ls pz next0 ws ws [] 0) true (d8 target ws)
def K7 (cell target m60 guard:ℕ) (nk:ℕ)
  (next1 next0:ℕ->ℕ->List F->Bool) (ls pz:ℕ) (ws:List F):Bool :=
 let sz:=w6 ws
 let maxNext:=Nat.succ nk
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (L4 cell m60 guard maxNext sz ls pz next0 ws ws [] 0) true
    (A5 cell m60 guard true maxNext sz ls pz next1 ws ws [] 0))
   (Bool.rec (motive:=fun _=>Bool) false (A5 cell m60 guard false maxNext sz ls pz next1 ws ws [] 0)
    (Nat.beq (u5 ws) m60))
   (Nat.beq sz (Nat.succ maxNext)))
  true (d8 target ws)
def v8 (cell target ngoal m60 guard:ℕ) :
  ℕ->(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool) :=
 Nat.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
  (fun _ _ ws=>d8 target ws,fun _ _ ws=>d8 target ws)
  (fun k ih =>
   Nat.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
    (fun _ _ ws=>m6 target ngoal ws,fun _ _ ws=>m9 target ws)
    (fun k1 _ =>
     Nat.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
      (fun _ _ ws=>u4 cell target ngoal ws,fun _ _ ws=>z6 target ws)
      (fun k2 _ =>
       Prod.rec (motive:=fun _=>(ℕ->ℕ->List F->Bool)×(ℕ->ℕ->List F->Bool))
        (fun ih1 ih0 =>
         (K7 cell target m60 guard (Nat.succ (Nat.succ k2)) ih1 ih0,
          K2 cell target m60 guard (Nat.succ (Nat.succ k2)) ih0))
        ih)
      k1)
    k)
def a1 (cell target ngoal m60 guard:ℕ) (nb:Bool) (k ls pz:ℕ) (ws:List F):Bool :=
 Bool.rec (motive:=fun _=>ℕ->ℕ->List F->Bool)
  (v8 cell target ngoal m60 guard k).2
  (v8 cell target ngoal m60 guard k).1
  nb ls pz ws
def e0 (cell m60 guard:ℕ) (nk:ℕ) (st0:d4):List d4 :=
 let sz:=w6 st0.ws
 let maxNext:=Nat.succ nk
 if st0.nb then
  if Nat.beq sz (Nat.succ maxNext) then
   if Nat.beq (a2 false st0.ws) m60 then
    (l5 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩)
   else []
  else
   (l5 cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨true,c.ls,c.pz,c.ws⟩) ++
   (r4 cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
 else
  (l5 cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0).map (fun c=>⟨false,c.ls,c.pz,c.ws⟩)
theorem T1 (cell target ngoal m60 guard:ℕ) (k:ℕ) (st0:d4) :
  a1 cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws =
   (d8 target st0.ws||(e0 cell m60 guard (k+2) st0).any
    (fun s=>a1 cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)):=by
 have ho:∀ (b1 c:Bool),(if b1=true then true else c)=(b1||c):=fun b1 c=>by cases b1 <;> simp
 cases hnb:st0.nb
 . unfold a1 e0
   simp only [hnb,Bool.false_eq_true,↓reduceIte]
   change K2 cell target m60 guard (k+2) (v8 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold K2
   simp only [i3,ho,S9,List.any_map,Function.comp_def,Bool.false_eq_true,↓reduceIte]
 . unfold a1 e0
   simp only [hnb,↓reduceIte]
   change K7 cell target m60 guard (k+2)
    (v8 cell target ngoal m60 guard (k+2)).1
    (v8 cell target ngoal m60 guard (k+2)).2 st0.ls st0.pz st0.ws=_
   unfold K7
   simp only [i3,ho,S9,Li,v3]
   congr 1
   cases Nat.beq (w6 st0.ws) (Nat.succ (Nat.succ (k+2)))
   . simp [List.any_append,List.any_map,Function.comp_def]
   . cases Nat.beq (a2 false st0.ws) m60 <;> simp [List.any_map,Function.comp_def]
theorem l3 (cell target ngoal m60 guard k:ℕ) (L:List d4)
  (h1:L.all (fun s=>!d8 target s.ws)=true)
  (h2:(L.flatMap (e0 cell m60 guard (k+2))).all
   (fun s=>!a1 cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!a1 cell target ngoal m60 guard s.nb (k+3) s.ls s.pz s.ws)=true:=by
 rw [List.all_eq_true];intro s hs
 rw [T1]
 have hng:d8 target s.ws=false:=by simpa using List.all_eq_true.mp h1 s hs
 rw [hng,Bool.false_or,Bool.not_eq_true']
 cases h:(e0 cell m60 guard (k+2) s).any (fun c=>a1 cell target ngoal m60 guard c.nb (k+2) c.ls c.pz c.ws)
 . rfl
 . exfalso
   obtain ⟨c,hc,hnc⟩:=List.any_eq_true.mp h
   have hm:c ∈ L.flatMap (e0 cell m60 guard (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=List.all_eq_true.mp h2 c hm
   simp [hnc] at this
theorem Ip (cell target ngoal m60 guard k:ℕ) (st0:d4)
  (h1:!d8 target st0.ws=true)
  (h2:(e0 cell m60 guard (k+2) st0).all
   (fun s=>!a1 cell target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  !a1 cell target ngoal m60 guard st0.nb (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=l3 cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
 simpa using h
def l6 (nb:Bool) (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k pz:ℕ) (ws:List F):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  a3 pz l ≤ 62 /\
  ∃ u:ℕ,∃ av:Finset ℕ,
   d6 (b2 M_l) (c4 M_l) (!nb) u (avM_fn M_l) av /\
   (∀ w ∈ ws,d1 M_l av (w.tt&&&M_l)) /\
   a3 pz l+lb_l+c3 ws l=32+u+k
lemma x7 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ d2 (b2 p.1) (c4 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k pz:ℕ} {zs:List ℕ} {ws:List F}
  (hnd:(ws.map F.tt).Nodup) (hwf:∀ w ∈ ws,b3 M pairs lanes w)
  (hinv:l6 nb avM_fn lanes k pz ws)
  (htr:d3 (b2 M) (c4 M) target nb zs (ws.map F.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&e6 lanes.length=e6 lanes.length:=by
 rw [o4 lanes.length pz hinv.1]
 intro l hl
 have hmem:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
 have hav_fs:∀ t ∈ (ws.map F.tt).toFinset,d1 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=Fi hsub_l ht0_l ht1_l nb zs (ws.map F.tt).toFinset av htr hav_fs
 have hb_all:=P7 hr_av hb_m
 have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact hno (I5 hb_all (by omega))
 have hfc:=Gf hnd hwf hl
 omega
lemma Fq {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {nb:Bool} {k pz:ℕ} {ws r:List F} {a b nw:F} (isOr:Bool)
  (hwf_a:b3 M pairs lanes a) (hwf_b:b3 M pairs lanes b)
  (hnw_tt:nw.tt=if isOr then a.tt|||b.tt else a.tt&&&b.tt)
  (hnw_c:nw.c=(if isOr then a.a&&&b.a else a.a|||b.a)|||(if isOr then a.b|||b.b else a.b&&&b.b))
  (hz_bop:nw.tt ∈ b2 M a.tt b.tt)
  (hperm:ws.Perm (a::b::r))
  (hinv:l6 nb avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32 ≤ a3 pz l)
  (keepA keepB:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match keepA,keepB with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match keepA,keepB with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  l6 nb avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a3 pz0 l ≤ 62 /\
   a3 pz0 l+a3 nw.c l=a3 pz l+a3 (a.c&&&b.c) l):=by
 have hac_bl:=n5 hwf_a
 have hbc_bl:=n5 hwf_b
 have habc_lt:a.c&&&b.c < 64^lanes.length:=x4 hac_bl.1
 have hzc_lt:nw.c < 64^lanes.length:=by
  rw [hnw_c];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  . exact t4 (t4 hwf_a.ha.1 hwf_b.ha.1) (x4 hwf_a.hb.1)
  . exact t4 (x4 hwf_a.ha.1) (t4 hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < lanes.length,a3 nw.c l ≤ 1:=by
  intro l hl;rw [hnw_c]
  have h1:=(hwf_a.ha.2 l hl).1;have h2:=(hwf_a.hb.2 l hl).1
  have h3:=(hwf_b.ha.2 l hl).1;have h4:=(hwf_b.hb.2 l hl).1
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,o6,y8]
  . exact Hh h1 h2 h3 h4
  . exact Hz h1 h2 h3 h4
 have habc_le1:∀ l < lanes.length,a3 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [o6]
  have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1
  exact (J5 h1 h2).1
 have hadd:=P1 lanes.length pz (a.c&&&b.c) hinv.1 habc_lt (fun l hl=>by
  have:=(hinv.2 l hl).1;have:=habc_le1 l hl;omega)
 have hsub0:=f8 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
  rw [hadd.2 l hl];have:=hge32 l hl;have:=hzc_le1 l hl;omega)
 have hcl:=Gb hwf_a hwf_b isOr
 have hpz0_props:∀ l < lanes.length,a3 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ a3 ((pz+(a.c&&&b.c)) - nw.c) l /\
   a3 ((pz+(a.c&&&b.c)) - nw.c) l+a3 nw.c l=a3 pz l+a3 (a.c&&&b.c) l:=by
  intro l hl
  rw [hsub0.2 l hl,hadd.2 l hl]
  have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hcz:=hzc_le1 l hl
  have hle_cz:a3 (a.c&&&b.c) l ≤ a3 nw.c l:=by rw [hnw_c];exact hcl l hl
  omega
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    d6 (b2 M_l) (c4 M_l) (!nb) u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),d1 M_l av' (w.tt&&&M_l)) /\
    a3 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+c3 (nw::r) l=32+u'+k:=by
  intro l hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:c3 ws l=a3 a.c l+a3 b.c l+c3 r l:=by
   rw [R3 hperm l];simp only [c3,List.map_cons,List.sum_cons];omega
  have hsum_nwr:c3 (nw::r) l=a3 nw.c l+c3 r l:=by
   simp only [c3,List.map_cons,List.sum_cons]
  have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
  have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases hboth0:a3 a.c l=0/\a3 b.c l=0
  . rcases P8 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,O9 hr_av,?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact hz_in
        . rw [hwa];exact hav_ws a ha_in
        . rw [hwb];exact hav_ws b hb_in
        . exact hav_ws w (hr_in w hrw)
      . have hab0:a3 (a.c&&&b.c) l=0:=by rw [o6,hboth0.1,hboth0.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,P3 hr_av ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        . rw [hwa];rcases hav_ws a ha_in with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rw [hwb];rcases hav_ws b hb_in with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        . rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          . exact Or.inl h0
          . exact Or.inr (Or.inl h1)
          . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . have hab0:a3 (a.c&&&b.c) l=0:=by rw [o6,hboth0.1,hboth0.2];rfl
        omega
  . have hone:a3 a.c l=1\/a3 b.c l=1:=by omega
    have hz_in:d1 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases hone with hca | hcb
     . rcases (l4 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j2,h0];left;simp
         . rw [k4,h0,Nat.zero_or];exact hav_ws b hb_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j2,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self];exact hav_ws b hb_in
         . rw [k4,h1,Nat.or_comm,o7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
     . rcases (l4 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j2,h0];left;simp
         . rw [k4,h0,Nat.or_zero];exact hav_ws a ha_in
       . rw [hnw_tt];cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
         . rw [j2,h1,Nat.and_assoc,Nat.and_self];exact hav_ws a ha_in
         . rw [k4,h1,o7 (by rw [Nat.and_assoc,Nat.and_self])];right;left;rfl
    refine ⟨u,av,hr_av,?_,?_⟩
    . intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hwb | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . rw [hwb];exact hav_ws b hb_in
      . exact hav_ws w (hr_in w hrw)
    . have hrel:=(Hg hca1 hcb1).2 hone
      rw [o6] at hpz0_eq
      omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;rcases hw with h | h <;> simp [h]),heq'⟩
 . have hsb:=f8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;rcases hw with h | h | h <;> simp [h]),?_⟩
   have hsc:c3 (nw::b::r) l=a3 b.c l+c3 (nw::r) l:=by
    simp only [c3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=f8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;rcases hw with h | h | h <;> simp [h]),?_⟩
   have hsc:c3 (nw::a::r) l=a3 a.c l+c3 (nw::r) l:=by
    simp only [c3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
 . have hsa:=f8 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=f8 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(hpz0_props l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1;have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:c3 (nw::a::b::r) l=a3 a.c l+a3 b.c l+c3 (nw::r) l:=by
    simp only [c3,List.map_cons,List.sum_cons];omega
   dsimp only at heq' ⊢;rw [hsc];omega
lemma Fu {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hL_sub:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List F} {a nw:F}
  (hwf_a:b3 M pairs lanes a)
  (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
  (hz_uop:nw.tt ∈ c4 M a.tt)
  (hperm:ws.Perm (a::r))
  (hinv:l6 true avM_fn lanes (k+1) pz ws)
  (hge32:∀ l < lanes.length,32 ≤ a3 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  l6 false avM_fn lanes k pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,a3 pz0 l ≤ 62/\a3 pz0 l=a3 pz l - a3 a.c l):=by
 have hac_bl:=n5 hwf_a
 have hsub0:=f8 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=>by
  have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
 have hstep_lane:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u':ℕ,∃ av':Finset ℕ,
    d6 (b2 M_l) (c4 M_l) true u' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),d1 M_l av' (w.tt&&&M_l)) /\
    a3 (pz - a.c) l+lb_l+c3 (nw::r) l=32+u'+k:=by
  intro l hl
  have hmem:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact List.getElem_mem hl
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:=hinv.2 l hl
  have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
  have hr_in:∀ x ∈ r,x ∈ ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
  have hsum_ws:c3 ws l=a3 a.c l+c3 r l:=by
   rw [R3 hperm l];simp only [c3,List.map_cons,List.sum_cons]
  have hsum_nwr:c3 (nw::r) l=a3 a.c l+c3 r l:=by
   simp only [c3,List.map_cons,List.sum_cons,hnw_c]
  have hca1:=(hac_bl.2 l hl).1;have h32:=hge32 l hl
  rw [hsub0.2 l hl]
  by_cases hca0:a3 a.c l=0
  . rcases P9 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,P0 (O9 hr_av),?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact hz_in
      . rw [hwa];exact hav_ws a ha_in
      . exact hav_ws w (hr_in w hrw)
    . refine ⟨u+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,P4 hr_av ha' hz',?_,by omega⟩
      intro w hw;simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      . exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      . rw [hwa];rcases hav_ws a ha_in with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      . rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
        . exact Or.inl h0
        . exact Or.inr (Or.inl h1)
        . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
  . have hca1':a3 a.c l=1:=by omega
    have hz_in:d1 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [hnw_tt,y4 (hL_sub _ hmem)]
     rcases (l4 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,av,P0 hr_av,?_,by omega⟩
    intro w hw;simp only [List.mem_cons] at hw
    rcases hw with rfl | hwa | hrw
    . exact hz_in
    . rw [hwa];exact hav_ws a ha_in
    . exact hav_ws w (hr_in w hrw)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,Bool.false_eq_true]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨by rw [hsub0.2 l hl];have:=(hinv.2 l hl).1;omega,u',av',hr',
    fun w hw=>hav' w (by simp only [List.mem_cons] at hw ⊢;rcases hw with h | h <;> simp [h]),heq'⟩
 . have hsa:=f8 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=hge32 l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',av',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hinv.2 l hl).1;have h32:=hge32 l hl;have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:c3 (nw::a::r) l=a3 a.c l+c3 (nw::r) l:=by
    simp only [c3,List.map_cons,List.sum_cons];omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma Iz {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ d2 (b2 p.1) (c4 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1))
  {nb:Bool} {k ls pz:ℕ} {zs:List ℕ} {ws:List F}
  (hnd:(ws.map F.tt).Nodup) (hwf:∀ w ∈ ws,b3 M pairs lanes w)
  (hinv:l6 nb avM_fn lanes (k+3) pz ws)
  (hpor:i7 (b2 M) (c4 M) target nb ls zs (ws.map F.tt).toFinset)
  (hle:zs.length ≤ k+3) (hng:ws.map F.tt≠[target]) :
  ∃ c ∈ e0 M (2^pairs.length - 1) (e6 lanes.length) (k+2) ⟨nb,ls,pz,ws⟩,
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,b3 M pairs lanes w) /\
    l6 c.nb avM_fn lanes (k+2) c.pz c.ws /\
    i7 (b2 M) (c4 M) target c.nb c.ls zs' (c.ws.map F.tt).toFinset:=by
 have htr:=m8 hpor
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=x5 hnd hpor
  exact absurd (by simp [hx]) hng
 | cons z zs' =>
  have hge32:∀ l < lanes.length,32 ≤ a3 pz l :=
   (o4 lanes.length pz hinv.1).mp (x7 hL_ok hnd hwf hinv htr hle)
  let m60:=2^pairs.length - 1
  let gd:=e6 lanes.length
  rcases hpor with ⟨s',⟨A,rest,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩ |
           ⟨hnb,s',⟨A,rest,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
  . have htl_tr:=m8 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=n4 (j9 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List F),
      (cws.map F.tt).Nodup->(∀ w ∈ cws,b3 M pairs lanes w) ->
      (cws.map F.tt).toFinset=insert z rest ->
      (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
      ⟨cls,cpz,cws⟩ ∈ r3 m60 chkT chkS cls cpz cws:=by
     intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
     unfold r3;cases chkT
     . simp only [Bool.false_eq_true,↓reduceIte]
       cases chkS
       . simp
       . have hd:=I0 hp hnc hwfc (hfc ▸ j9 htl_tr) hle' (hS rfl)
         simp [hd,m60]
     . have h0:=u8 hp hnc hwfc (hfc ▸ j9 htl_tr) hle' (hT rfl)
       simp [h0,m60]
    have ha_mem:a_tt ∈ ws.map F.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    have hb_mem:b_tt ∈ ws.map F.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨wa,hwa_in,rfl⟩:=List.mem_map.mp ha_mem
    obtain ⟨wb,hwb_in,rfl⟩:=List.mem_map.mp hb_mem
    have hwab:wa≠wb:=fun he=>hab_tt (congrArg F.tt he)
    have go:∀ {d:Bool} {a b:F} {l0 l1 post:List F},
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map F.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ b2 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ cws:List F,(cws.map F.tt).Nodup->(∀ w ∈ cws,b3 M pairs lanes w) ->
       (cws.map F.tt).toFinset=insert z rest->a2 d cws=m60) ->
      ∃ c ∈ l5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,b3 M pairs lanes w) /\
        l6 nb avM_fn lanes (k+2) c.pz c.ws /\
        i7 (b2 M) (c4 M) target nb c.ls zs' (c.ws.map F.tt).toFinset:=by
     intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
     let r:=l0++l1++post
     have hperm:ws.Perm (a::b::r):=by
      rw [hws]
      have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=List.perm_middle
      have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [List.append_assoc] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have hnd_abr:((a::b::r).map F.tt).Nodup:=(hperm.map F.tt).nodup_iff.mp hnd
     have ha_nr:a.tt ∉ r.map F.tt:=fun hm=>(List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
     have hb_nr:b.tt ∉ r.map F.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
     have hr_nd:(r.map F.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
     have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp hnd_abr).1 (by simp [he])
     have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
     have hwf_a:b3 M pairs lanes a:=hwf a (hperm.mem_iff.mpr (by simp))
     have hwf_b:b3 M pairs lanes b:=hwf b (hperm.mem_iff.mpr (by simp))
     have hwf_r:∀ w ∈ r,b3 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz'
     have hfr:k7 M z ws=true :=
      R1 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
     have hpor_b:k8 ls a.tt b.tt z=true:=Le ls a.tt b.tt z hpor_ab
     have hz_op:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
      rcases hz_props.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨isOr,hz_eq⟩:=hz_op
     let zlo:=if isOr then a.lo|||b.lo else a.lo&&&b.lo
     let zhi:=if isOr then a.hi|||b.hi else a.hi&&&b.hi
     let zs1:=zlo^^^zhi
     let zs0:=zlo&&&zs1
     let za:=if isOr then a.a&&&b.a else a.a|||b.a
     let zb:=if isOr then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let nw:F:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
     have hwf_nw:b3 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst hz_eq;exact Lk hwf_a hwf_b
      . subst hz_eq;exact Ma hwf_a hwf_b
     have henne:∀ v,v ∈ r.map F.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v
      have hbase:(ws.map F.tt).toFinset=insert a.tt (insert b.tt (r.map F.tt).toFinset):=by
       ext x;simp [(hperm.map F.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map F.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [← hbase,← hset]
      simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
      constructor
      . intro hv
        have h1:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
        have h2:v≠b.tt:=fun h=>hb_nr (h ▸ hv)
        rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (Or.inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ rest)
     let keepB:Bool:=decide (b.tt ∈ rest)
     let pz0:=(pz+(a.c&&&b.c)) - nw.c
     have hli:=Fq (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have h_cws_def:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map F.tt).Nodup/\(∀ w ∈ cws,b3 M pairs lanes w) /\
       (cws.map F.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have hz_nr:z ∉ r.map F.tt:=fun hm=>hzr (henne z |>.mp hm).1
      have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
      have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
      cases hka:keepA <;> cases hkb:keepB
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::r).map F.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        have hfs_c:((nw::r).map F.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have hlen_c:(nw::r).length ≤ k+3:=by
         rw [← List.length_map F.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::b::r).map F.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
        have hfs_c:((nw::b::r).map F.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=b.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,fun h=>ha' (h ▸ hv),h1⟩)
        have hlen_c:(nw::b::r).length ≤ k+3:=by
         rw [← List.length_map F.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::r).map F.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
        have hfs_c:((nw::a::r).map F.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . exact Or.inr (Or.inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have hlen_c:(nw::a::r).length ≤ k+3:=by
         rw [← List.length_map F.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw,hfs_c,hlen_c⟩
      . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
        have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
        have hnd_c:((nw::a::b::r).map F.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
        have hfs_c:((nw::a::b::r).map F.tt).toFinset=insert z rest:=by
         ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hb';exact Or.inr hv
         . rintro (rfl | hv);exact Or.inl rfl
           by_cases h1:v=a.tt
           . exact Or.inr (Or.inl h1)
           . by_cases h2:v=b.tt
             . exact Or.inr (Or.inr (Or.inl h2))
             . exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
        have hlen_c:(nw::a::b::r).length ≤ k+3:=by
         rw [← List.length_map F.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_b;exact hwf_r w hw,hfs_c,hlen_c⟩
     obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
     have hstep_inv':l6 nb avM_fn lanes (k+2) cpz cws:=by rw [hcws_eq,hcpz_eq];exact hstep_inv
     have hcpz_gd:cpz&&&gd=gd:=x7 hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
     have hpz0_gd:pz0&&&gd=gd:=by
      rw [o4 lanes.length pz0 hpz0_lt]
      intro l hl
      have h32c:=(o4 lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
      have hac_bl:=n5 hwf_a;have hbc_bl:=n5 hwf_b
      have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
      have h31_all:∀ j < lanes.length,31 ≤ a3 pz0 j:=by
       intro j hj
       have hrel:a3 pz0 j+a3 nw.c j=a3 pz j+a3 (a.c&&&b.c) j:=(hli.2.2 j hj).2
       have h32:=hge32 j hj
       have hzc1:a3 nw.c j ≤ 1:=((n5 hwf_nw).2 j hj).1
       omega
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcpz_eq <;> rw [hcpz_eq] at h32c
      . exact h32c
      . have hsb:=f8 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsb.2 l hl] at h32c;omega
      . have hsa:=f8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
      . have hsa:=f8 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
         have:=h31_all j hj;have:=(hac_bl.2 j hj).1;omega)
        have hsab:=f8 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
         rw [hsa.2 j hj];have:=h31_all j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
        rw [hsab.2 l hl,hsa.2 l hl] at h32c;omega
     have hcut:a2 d cws=m60:=hcut_c cws hnc hwfc hfc
     have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (a2 d l0)) (a2 d l1)) (a2 d post)=a2 d r:=by
      simp [r,C5,Nat.or_assoc]
     have hmem_one:⟨z,cpz,cws⟩ ∈ j6 M m60 gd d (k+3) ws.length ls pz ws a b (b5 d a) (b5 d b)
       (Nat.lor (Nat.lor 0 (a2 d l0)) (a2 d l1)) (j8 (l0.reverse++[]) l1.reverse post) post isOr:=by
      have hr_of:j8 (l0.reverse++[]) l1.reverse post=r:=by simp [j8,r,List.append_assoc]
      rw [hr_of]
      unfold j6
      have htt_eq:(if isOr=true then Nat.lor a.tt b.tt else Nat.land a.tt b.tt)=z:=by
       rw [hz_eq];cases isOr <;> rfl
      have hpor':k8 ls a.tt b.tt z=true:=hpor_b
      have hpz0_eq':Nat.sub (Nat.add pz (Nat.land a.c b.c))
        (Nat.lor (if isOr=true then Nat.land a.a b.a else Nat.lor a.a b.a)
         (if isOr=true then Nat.lor a.b b.b else Nat.land a.b b.b))=pz0:=by
       simp only [pz0,nw,zc,za,zb];cases isOr <;> rfl
      have hpz0_gd':Nat.beq (Nat.land pz0 gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
      simp only [htt_eq,hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0_eq',hpz0_gd',hfr]
      have hnw_eq:(⟨z,if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
        if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
        Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
         (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
        Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
         (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
        if isOr=true then Nat.land a.a b.a else Nat.lor a.a b.a,
        if isOr=true then Nat.lor a.b b.b else Nat.land a.b b.b,
        Nat.lor (if isOr=true then Nat.land a.a b.a else Nat.lor a.a b.a)
         (if isOr=true then Nat.lor a.b b.b else Nat.land a.b b.b)⟩:F)=nw:=by
       cases isOr <;> rfl
      have hbz_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (a2 d l0)) (a2 d l1)) (a2 d post))
        (if d=true then
         Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
         else
         Nat.land (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
          (Nat.xor (if isOr=true then Nat.lor a.lo b.lo else Nat.land a.lo b.lo)
           (if isOr=true then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
        b5 d nw|||a2 d r:=by
       rw [hbase_cut,c7,Nat.or_comm];cases d <;> cases isOr <;> rfl
      simp only [List.mem_append,hnw_eq,hbz_eq]
      cases hka:keepA <;> cases hkb:keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq <;> subst hcws_eq hcpz_eq
      . left;left;left
        have hle_b:Nat.ble (Nat.sub ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at hlen_c;omega)
        have hcut_b:Nat.beq (b5 d nw|||a2 d r) m60=true:=by simpa [Nat.beq_eq,d7] using hcut
        simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk false (d&&Nat.beq ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc
         (fun h=>Bool.noConfusion h)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (b5 d nw|||a2 d r) (b5 d b)) m60=true:=by
         rw [Nat.beq_eq];rw [d7,d7] at hcut
         rw [c7,Nat.or_assoc,Nat.or_comm (a2 d r) (b5 d b)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . left;left;right
        have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        have hcut_b:Nat.beq (Nat.lor (b5 d nw|||a2 d r) (b5 d a)) m60=true:=by
         rw [Nat.beq_eq];rw [d7,d7] at hcut
         rw [c7,Nat.or_assoc,Nat.or_comm (a2 d r) (b5 d a)];exact hcut
        simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq ws.length (k+3)) (d&&Nat.beq (Nat.succ ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . right
        have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
        have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
        simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
        exact hmem_chk (d&&Nat.beq (Nat.succ ws.length) (k+3)) (d&&Nat.beq (Nat.succ (Nat.succ ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc hwfc hfc
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have hmem_out:⟨z,cpz,cws⟩ ∈ l5 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have htmp:⟨z,cpz,cws⟩ ∈ l5 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Ge l0 [] 0 l1 post ⟨z,cpz,cws⟩
       cases isOr
       . exact Or.inl hmem_one
       . exact Or.inr hmem_one
      rwa [← hws] at htmp
     exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
    have hpor_pair:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases hpor_c with h0 | hm | hlt
     . exact Or.inl h0
     . simp only [Finset.mem_insert,Finset.mem_singleton] at hm
       rcases hm with h | h
       . exact Or.inr (Or.inl h)
       . exact Or.inr (Or.inr (Or.inl h))
     . exact Or.inr (Or.inr (Or.inr hlt))
    unfold e0;simp only [T8]
    cases hnb:nb
    . simp only [Bool.false_eq_true,↓reduceIte]
      have hcut_m:∀ (cws:List F),(cws.map F.tt).Nodup->(∀ w ∈ cws,b3 M pairs lanes w) ->
        (cws.map F.tt).toFinset=insert z rest->a2 false cws=m60 :=
       fun _ _ hwfc hfc=>Q5 hp hwfc (hfc ▸ (hnb ▸ htl_tr))
      obtain ⟨l0,l1,post,hws | hws⟩:=J9 hwa_in hwb_in hwab
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (D0 M wa.tt wb.tt ▸ hz) (by rcases hpor_pair with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr h))) hcut_m
        exact ⟨⟨false,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
    . simp only [↓reduceIte]
      split_ifs with htight hcut0
      . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List F),(cws.map F.tt).Nodup->(∀ w ∈ cws,b3 M pairs lanes w) ->
          (cws.map F.tt).toFinset=insert z rest->a2 false cws=m60:=by
         intro cws hnc hwfc hfc
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← List.length_map F.tt,← List.toFinset_card_of_nodup hnd,hs]
          have h1:=Finset.card_union_le ({wa.tt,wb.tt}:Finset ℕ) rest
          have h2:=Finset.card_insert_le wa.tt {wb.tt};simp at h2;omega
         have hclen:cws.length=k+3:=by
          rw [← List.length_map F.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr];omega
         exact u8 hp hnc hwfc (hfc ▸ j9 htl_tr) hle' hclen
        obtain ⟨l0,l1,post,hws | hws⟩:=J9 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (D0 M wa.tt wb.tt ▸ hz) (by rcases hpor_pair with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr h))) hcut_child
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_map.mpr ⟨c,hc,rfl⟩,zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
      . exfalso
        have h0:=u8 hp hnd hwf (j9 htr) hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      . obtain ⟨l0,l1,post,hws | hws⟩:=J9 hwa_in hwb_in hwab
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws hs hz hpor_pair
           (fun _ _ hwfc hfc=>u9 hp hwfc (hfc ▸ j9 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
        . obtain ⟨c,hc,zs'',hle'',hnc,hwfc,hinvc,hporc⟩:=go hws (by rw [hs,Finset.pair_comm]) (D0 M wa.tt wb.tt ▸ hz) (by rcases hpor_pair with h | h | h | h;exact Or.inl h;exact Or.inr (Or.inr (Or.inl h));exact Or.inr (Or.inl h);exact Or.inr (Or.inr (Or.inr h)))
           (fun _ _ hwfc hfc=>u9 hp hwfc (hfc ▸ j9 htl_tr))
          exact ⟨⟨true,c.ls,c.pz,c.ws⟩,List.mem_append_left _ (List.mem_map.mpr ⟨c,hc,rfl⟩),zs'',hle'',hnc,hwfc,hnb ▸ hinvc,hnb ▸ hporc⟩
  . subst hnb
    have htl_tr:=m8 htl_por
    have hzr:z ∉ rest:=fun hm=>hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length ≤ k+2:=by simp only [List.length_cons] at hle;omega
    have htr_card:=n4 (j9 htl_tr)
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have ha_mem:a_tt ∈ ws.map F.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
    obtain ⟨a,ha_in,rfl⟩:=List.mem_map.mp ha_mem
    have hz_props:=Finset.mem_filter.mp hz
    have hzeq:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1
    have hws_le:ws.length ≤ k+3:=by
     rw [← List.length_map F.tt,← List.toFinset_card_of_nodup hnd,hs]
     have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest;rw [Finset.card_singleton] at this;omega
    have hfr:k7 M z ws=true :=
     R1 hz_props.2.1 hz_props.2.2 (fun hm=>hout (List.mem_toFinset.mpr hm))
    have hpor_u:o1 ls a.tt z=true:=Ki ls a.tt z (by
     rcases hpor_c with h0 | hm | hlt
     . exact Or.inl h0
     . exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
     . exact Or.inr (Or.inr hlt))
    obtain ⟨l0,post,hws⟩:=List.append_of_mem ha_in
    let r:=l0++post
    have hperm:ws.Perm (a::r):=by rw [hws];exact List.perm_middle
    have hnd_ar:((a::r).map F.tt).Nodup:=(hperm.map F.tt).nodup_iff.mp hnd
    have ha_nr:a.tt ∉ r.map F.tt:=(List.nodup_cons.mp hnd_ar).1
    have hr_nd:(r.map F.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
    have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
    have hwf_a:b3 M pairs lanes a:=hwf a ha_in
    have hwf_r:∀ w ∈ r,b3 M pairs lanes w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
    let nw:F:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
    have hwf_nw:b3 M pairs lanes nw:=by
     subst hzeq
     exact Ll (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
    have henne:∀ v,v ∈ r.map F.tt<->v ∈ rest/\v≠a.tt:=by
     intro v
     have hbase:(ws.map F.tt).toFinset=insert a.tt (r.map F.tt).toFinset:=by
      ext x;simp [(hperm.map F.tt).mem_iff]
     have he:v ∈ insert a.tt (r.map F.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase,← hs]
     simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
     constructor
     . intro hv;have hne:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
       rcases he.mp (Or.inr hv) with h1 | hr
       . exact absurd h1 hne
       . exact ⟨hr,hne⟩
     . rintro ⟨hv,hne⟩
       rcases he.mpr (Or.inr hv) with h1 | hr
       . exact absurd h1 hne
       . exact hr
    let keepA:Bool:=decide (a.tt ∈ rest)
    have hli:=Fu (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
    have hstep_inv:=hli.1
    have hpz0_lt:=hli.2.1
    have hz_nr:z ∉ r.map F.tt:=fun hm=>hzr (henne z |>.mp hm).1
    have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
    let cws:=if keepA then nw::a::r else nw::r
    let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
    have hnd_c:(cws.map F.tt).Nodup:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
     . exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
    have hwfc:∀ w ∈ cws,b3 M pairs lanes w:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;exact hwf_r w hw
     . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_nw;rcases List.mem_cons.mp hw with rfl | hw;exact hwf_a;exact hwf_r w hw
    have hfc:(cws.map F.tt).toFinset=insert z rest:=by
     cases hka:keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
     . have ha':a.tt ∉ rest:=by simpa [keepA] using hka
       ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
       constructor
       . rintro (rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr hv
       . rintro (rfl | hv);exact Or.inl rfl;exact Or.inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
     . have ha':a.tt ∈ rest:=by simpa [keepA] using hka
       ext v;simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
       constructor
       . rintro (rfl | rfl | ⟨hv,_⟩);exact Or.inl rfl;exact Or.inr ha';exact Or.inr hv
       . rintro (rfl | hv);exact Or.inl rfl
         by_cases h1:v=a.tt
         . exact Or.inr (Or.inl h1)
         . exact Or.inr (Or.inr ⟨hv,h1⟩)
    have hlen_c:cws.length ≤ k+3:=by
     rw [← List.length_map F.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr];omega
    have hcpz_gd:cpz&&&gd=gd:=x7 hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
    have hpz0_gd:(pz - a.c)&&&gd=gd:=by
     rw [o4 lanes.length (pz - a.c) hpz0_lt]
     intro l hl
     have h32c:=(o4 lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
     cases hka:keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
     . exact h32c
     . have hac_bl:=n5 hwf_a
       have hsa:=f8 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
        (fun j hj=>by rw [(hli.2.2 j hj).2];have:=hge32 j hj;have:=(hac_bl.2 j hj).1;omega)
       rw [hsa.2 l hl] at h32c;omega
    have hcut0:a2 false cws=m60:=Q5 hp hwfc (hfc ▸ htl_tr)
    have hbase_cut0:Nat.lor (Nat.lor 0 (a2 false l0)) (a2 false post)=a2 false r:=by
     simp [r,C5]
    have hun:⟨z,cpz,cws⟩ ∈ t7 M m60 gd (k+3) ws.length ls pz ws a (Nat.lor 0 (a2 false l0)) r post:=by
     unfold t7
     have hpor':o1 ls a.tt (Nat.xor M a.tt)=true:=by simpa [n2,← hzeq] using hpor_u
     have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd=true:=Nat.beq_eq.mpr hpz0_gd
     have hfr':k7 M (Nat.xor M a.tt) ws=true:=by simpa [n2,← hzeq] using hfr
     simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
     have hnw_eq:(⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩:F)=nw:=by
      simp [nw,hzeq]
     have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (a2 false l0)) (a2 false post)) (Nat.land a.hi a.s1)=b5 false nw|||a2 false r:=by
      rw [hbase_cut0,c7,Nat.or_comm];rfl
     rw [hnw_eq,hbase_eq,show Nat.xor M a.tt=z from hzeq.symm]
     cases hka:keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
     . left
       have hle_b:Nat.ble ws.length (k+3)=true:=Nat.ble_eq.mpr hws_le
       have hcut_b:Nat.beq (b5 false nw|||a2 false r) m60=true:=by simpa [Nat.beq_eq,d7] using hcut0
       simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     . right
       have hle_b:Nat.ble (Nat.succ ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at hlen_c;omega)
       have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr hcpz_gd
       have hcut_b:Nat.beq (Nat.lor (b5 false nw|||a2 false r) a.s0) m60=true:=by
        rw [Nat.beq_eq];rw [d7,d7] at hcut0;simp only [b5] at hcut0
        change (nw.s0|||a2 false r)|||a.s0=m60
        rw [Nat.or_assoc,Nat.or_comm (a2 false r) a.s0];exact hcut0
       simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
    have hmem_un:⟨z,cpz,cws⟩ ∈ r4 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
     have htmp:⟨z,cpz,cws⟩ ∈ r4 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
      apply Hc l0 [] 0 post ⟨z,cpz,cws⟩
      simpa [r] using hun
     rwa [← hws] at htmp
    unfold e0;simp only [T8,↓reduceIte]
    have hne_cap:Nat.beq ws.length (k+4)=false:=by
     cases hb:Nat.beq ws.length (k+4)
     . rfl
     . have:=Nat.beq_eq.mp hb;omega
    simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
    exact ⟨⟨false,z,cpz,cws⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨z,cpz,cws⟩,hmem_un,rfl⟩),
     zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem Gw {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ht0:target≠0) (ht1:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (hL_ok:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ d2 (b2 p.1) (c4 p.1) (target&&&p.1) true (p.2 - 1) (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List F),
   (ws.map F.tt).Nodup->(∀ w ∈ ws,b3 M pairs lanes w) ->
   l6 nb avM_fn lanes k pz ws ->
   i7 (b2 M) (c4 M) target nb ls zs (ws.map F.tt).toFinset ->
   zs.length ≤ k ->
   a1 M target (M^^^target) (2^pairs.length - 1) (e6 lanes.length) nb k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws hnd _ _ hpor hle
  have hz0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  obtain ⟨x,rfl,hx⟩:=x5 hnd hpor
  cases nb <;> simp [a1,v8,S3,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws hnd _ _ hpor hle
   cases nb
   . exact P6 hnd (m8 hpor) hle
   . exact Q1 hnd (j9 (m8 hpor)) hle
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws hnd hwf _ hpor hle
    cases nb
    . exact Gi hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (m8 hpor) hle
    . exact Q2 hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 (j9 (m8 hpor)) hle
   | succ k =>
    intro nb ls pz zs ws hnd hwf hinv hpor hle
    have hst:=T1 M target (M^^^target) (2^pairs.length - 1) (e6 lanes.length) k ⟨nb,ls,pz,ws⟩
    rw [hst,Bool.or_eq_true]
    by_cases hg:ws.map F.tt=[target]
    . left;simp [S3,hg]
    . right;rw [List.any_eq_true]
      obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:=Iz hp hL_ok hnd hwf hinv hpor hle hg
      exact ⟨c,hc,ih c.nb c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
end NB1Kernel
section CircP
def b8:ℕ:=36
def c5:ℕ:=68719476735
def d5:ℕ:=27980548430
lemma Ju:c5=2^b8 - 1:=by decide +kernel
lemma o8 (r:ℕ):c5.testBit r=decide (r < b8):=by
 rw [Ju,Nat.testBit_two_pow_sub_one]
def T2:List (Fin 6×Fin 6):=[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(0,2),(1,2),(2,2),(3,2),(4,2),(5,2),(0,3),(1,3),(2,3),(3,3),(4,3),(5,3),(0,4),(1,4),(2,4),(3,4),(4,4),(5,4),(0,5),(1,5),(2,5),(3,5),(4,5),(5,5)]
def Mg (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def n9:List (List Bool):=T2.map Mg
def H:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def N3 (M:ℕ):Finset ℕ:=(H.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def w3 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:F):Bool :=
 Nat.beq (Nat.land w.tt M) w.tt&&!Nat.beq w.tt 0&&!Nat.beq w.tt M &&
 Nat.beq w.lo (e4 pairs w.tt)&&Nat.beq w.hi (f0 pairs w.tt) &&
 Nat.beq w.s1 (Nat.xor w.lo w.hi)&&Nat.beq w.s0 (Nat.land w.lo w.s1) &&
 Nat.beq w.a (j4 w.tt lanes)&&Nat.beq w.b (j5 w.tt lanes) &&
 Nat.beq w.c (Nat.lor w.a w.b)
def r9 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):F :=
 let lo:=e4 pairs w
 let hi:=f0 pairs w
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=j4 w lanes
 let b:=j5 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def k6:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then k6 xs acc else k6 xs (x::acc)
lemma C7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (h:w3 M pairs lanes w=true):b3 M pairs lanes w:=by
 unfold w3 at h
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,c9,c7,n2] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 . rw [ha];exact Gg w.tt lanes
 . rw [hb];exact Gh w.tt lanes
def f5 (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def b9 (F:List (List Bool)) (i:ℕ):ℕ:=e7 (F.map fun w=>w.getD i false)
theorem Ia (F:List (List Bool)) (i r:ℕ) :
  (F.map fun w=>w.getD i false).getD r false=(F.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases F[r]? <;> simp
theorem m3 (F:List (List Bool)) (i r:ℕ) :
  (b9 F i).testBit r=(F.getD r []).getD i false:=by
 rw [b9,t6,Ia]
theorem J8 {F:List (List Bool)} {r:ℕ} (h:r < F.length):F.getD r [] ∈ F:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
 exact List.getElem_mem h
theorem J7 {F:List (List Bool)} {r:ℕ} (h:F.length ≤ r):F.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Ic {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (f5 w g).getD i false=w.getD i false:=by
 simp only [f5,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Ib {w:List Bool} {g:Gate} :
  (f5 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [f5,List.getD_eq_getElem?_getD]
theorem R7 (F:List (List Bool)) (g:Gate) (r:ℕ) :
  (F.map (fun w=>f5 w g)).getD r []=if r < F.length then f5 (F.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < F.length
 . simp [h]
 . simp [h]
theorem K3 {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):b9 (F.map (fun w=>f5 w g)) i=b9 F i:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m3,m3,R7]
 by_cases h:r < F.length
 . simp only [h,↓reduceIte];rw [Ic (by rw [hl _ (J8 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [J7 (Nat.le_of_not_lt h)]
theorem Jb {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L) {i:ℕ}
  (hi:L ≤ i):b9 F i=0:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m3,Nat.zero_testBit]
 by_cases h:r < F.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (J8 h)];exact hi)
 . rw [J7 (Nat.le_of_not_lt h)];rfl
theorem Kk {F:List (List Bool)} (hN:F.length=b8) (i r:ℕ) (hr:b8 ≤ r) :
  (b9 F i).testBit r=false:=by
 rw [m3,J7 (by omega)];rfl
lemma T0 {x:ℕ} (hx:∀ r,b8 ≤ r->x.testBit r=false):x&&&c5=x:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_land,o8]
 by_cases h:r < b8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
lemma T5 {x:ℕ} (hx:∀ r,b8 ≤ r->x.testBit r=false):x|||c5=c5:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [Nat.testBit_lor,o8]
 by_cases h:r < b8 <;> simp [h];exact hx r (Nat.le_of_not_lt h)
def K5 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem n8 {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=b8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < b8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(F.getD r []).getD i false)) /\
   (b8 ≤ r->z.testBit r=false)) :
  b9 (F.map (fun w=>f5 w g)) L=z:=by
 apply Nat.eq_of_testBit_eq;intro r
 rw [m3,R7]
 by_cases h:r < F.length
 . simp only [h,↓reduceIte]
   have:=Ib (w:=F.getD r []) (g:=g)
   rw [hl _ (J8 h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def A4 (gs:List Gate) (F:List (List Bool)):List (List Bool) :=
 gs.foldl (fun F g=>F.map (fun w=>f5 w g)) F
theorem Jm (gs:List Gate) :
  ∀ F,A4 gs F=F.map (fun w=>gs.foldl f5 w):=by
 induction gs with
 | nil=>intro F;simp [A4]
 | cons g gs ih=>intro F;show A4 gs (F.map (fun w=>f5 w g))=_;rw [ih,List.map_map];rfl
lemma Mb:n9.length=b8:=by decide +kernel
lemma T7:∀ w ∈ n9,w.length=12:=by decide +kernel
lemma I3:d5≠0/\d5≠c5/\d5&&&c5=d5:=by decide +kernel
lemma Kn:(List.range 12).all (fun i =>
  let x:=b9 n9 i
  Nat.beq x 0||Nat.beq x c5||(H.map (fun u=>Nat.land u c5)).contains x)=true:=Eq.refl true
lemma Km:e7 (T2.map (fun p=>(11484298330:ℕ).testBit (6*p.1.val+p.2.val)))=d5:=by decide +kernel
def e3 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def v7:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::v7 xs (am/2) else v7 xs (am/2)
def B (am:ℕ):List ℕ:=v7 H am
theorem Jp {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):e3 M A ⊆ e3 M A':=by
 intro x hx
 simp only [e3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
 obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx
 exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem R6 (L:List ℕ):∀ (am a:ℕ),a ∈ v7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [v7] at ha
 | cons x xs ih =>
  intro am a ha
  simp only [v7] at ha
  split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (Or.inl rfl)
    . exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
  . exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
def f7 (M:ℕ) (req:List ℕ) (l:List F):Bool :=
 req.all (fun r=>(l.map F.tt).contains (Nat.land r M))
def d9 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List F :=
 let pairs:=f4 M target (List.range b8)
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 (k6 raw []).map (r9 pairs lanes)
def i6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List F)
  (A:List ℕ):Bool :=
 let pairs:=f4 M target (List.range b8)
 Nat.beq (Nat.land M c5) M &&
 Nat.beq target (Nat.land d5 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (e6 lanes.length) &&
 Nat.beq binit (f9 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d5 p.1) 0&&!Nat.beq (Nat.land d5 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K)) &&
 decide (inpw.map F.tt).Nodup &&
 inpw.all (w3 M pairs lanes) &&
 A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map F.tt).contains y) &&
 inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)
def n6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=f4 M target (List.range b8)
 Nat.beq (Nat.land M c5) M &&
 Nat.beq target (Nat.land d5 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (2^pairs.length - 1) &&
 Nat.beq guard (e6 lanes.length) &&
 Nat.beq binit (f9 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d5 p.1) 0&&!Nat.beq (Nat.land d5 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
theorem Gy (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (inpw:List F)
  (A:List ℕ) :
  i6 M target ngoal m60 guard binit K lanes inpw A =
   (n6 M target ngoal m60 guard binit K lanes &&
   decide (inpw.map F.tt).Nodup &&
   inpw.all (w3 M (f4 M target (List.range b8)) lanes) &&
   A.all (fun x=>let y:=Nat.land x M;Nat.beq y 0||Nat.beq y M||(inpw.map F.tt).contains y) &&
   inpw.all (fun w=>(A.map (fun x=>Nat.land x M)).contains w.tt)):=rfl
theorem R5:∀ (xs acc:List ℕ) (y:ℕ),y ∈ k6 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [k6]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=List.contains_iff_mem.mp hc
    rw [k6,if_pos hc,ih,List.mem_cons]
    constructor
    . rintro (h | h)
      . exact Or.inl (Or.inr h)
      . exact Or.inr h
    . rintro ((rfl | h) | h)
      . exact Or.inr hx
      . exact Or.inl h
      . exact Or.inr h
  . rw [k6,if_neg hc,ih,List.mem_cons,List.mem_cons]
    constructor <;> first | (rintro ((h | h) | h) <;> simp [h]) | (rintro (h | h | h) <;> simp [h])
theorem Ha:∀ (xs acc:List ℕ),acc.Nodup->(k6 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [k6];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [k6,if_pos hc];exact ih acc h
  . rw [k6,if_neg hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem Mc (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(r9 pairs lanes w).tt=w:=rfl
theorem Jk (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (r9 pairs lanes)).map F.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [List.map_cons,ih,Mc]
theorem S4 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (d9 M target lanes A).map F.tt =
   k6 ((A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)) [] :=
 Jk _ _ _
theorem Jc {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:Nat.land y M=y)
  (h0:Nat.beq y 0=false) (h1:Nat.beq y M=false) :
  w3 M pairs lanes (r9 pairs lanes y)=true:=by
 have e:w3 M pairs lanes (r9 pairs lanes y) =
   (Nat.beq (Nat.land y M) y&&!Nat.beq y 0&&!Nat.beq y M &&
   Nat.beq (e4 pairs y) (e4 pairs y)&&Nat.beq (f0 pairs y) (f0 pairs y) &&
   Nat.beq (Nat.xor (e4 pairs y) (f0 pairs y)) (Nat.xor (e4 pairs y) (f0 pairs y)) &&
   Nat.beq (Nat.land (e4 pairs y) (Nat.xor (e4 pairs y) (f0 pairs y)))
    (Nat.land (e4 pairs y) (Nat.xor (e4 pairs y) (f0 pairs y))) &&
   Nat.beq (j4 y lanes) (j4 y lanes)&&Nat.beq (j5 y lanes) (j5 y lanes) &&
   Nat.beq (Nat.lor (j4 y lanes) (j5 y lanes))
    (Nat.lor (j4 y lanes) (j5 y lanes))):=rfl
 rw [e,hy,h0,h1]
 simp [Nat.beq_refl]
theorem R8 {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:F}
  (hw:w ∈ d9 M target lanes A) :
  ∃ x ∈ A,w=r9 (f4 M target (List.range b8)) lanes (Nat.land x M) /\
   Nat.beq (Nat.land x M) 0=false/\Nat.beq (Nat.land x M) M=false:=by
 simp only [d9,List.mem_map] at hw
 obtain ⟨y,hy,rfl⟩:=hw
 have h:=(R5 _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
  Bool.not_eq_true'] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h
 exact ⟨x,hx,rfl,h0,h1⟩
theorem C2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:n6 M target ngoal m60 guard binit K lanes=true) :
  i6 M target ngoal m60 guard binit K lanes (d9 M target lanes A) A=true:=by
 rw [Gy,h,Bool.true_and]
 simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
 refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [S4];exact Ha _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=R8 hw
   exact Jc (by rw [c9,c9,Nat.and_assoc,Nat.and_self]) h0 h1
 . intro x hx
   show (Nat.beq (Nat.land x M) 0||Nat.beq (Nat.land x M) M ||
    ((d9 M target lanes A).map F.tt).contains (Nat.land x M))=true
   rw [S4]
   cases h0:Nat.beq (Nat.land x M) 0
   . cases h1:Nat.beq (Nat.land x M) M
     . simp only [Bool.false_or]
       apply List.contains_iff_mem.mpr
       apply (R5 _ _ _).mpr
       left
       simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
       exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=R8 hw
   exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
  ∀ x ∈ a::l,P x:=Js ha hl
theorem a9 {a b:Bool} (h:(a&&b)=true):a=true:=((Bool.and_eq_true _ _).mp h).1
theorem a8 {a b:Bool} (h:(a&&b)=true):b=true:=((Bool.and_eq_true _ _).mp h).2
theorem O {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):a=true:=a9 (a9 h)
theorem U {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):b=true:=a8 (a9 h)
theorem T {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):c=true:=a9 (a8 h)
theorem V {a b c d:Bool} (h:((a&&b)&&(c&&d))=true):d=true:=a8 (a8 h)
def G1 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
theorem Fj {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ G1 M A<->x ∈ e3 M A:=by
 simp only [G1,e3,List.mem_filter,List.mem_map,Finset.mem_filter,List.mem_toFinset,
  Bool.and_eq_true,Bool.not_eq_true',c9]
 have hne:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (Nat.beq_eq.mp hb) h
 simp only [hne]
theorem O7 {l inpw:List F}
  (hsub:l.Sublist inpw) (hnd:(inpw.map F.tt).Nodup)
  (hcov:∀ x ∈ inpw,x.tt ∈ l.map F.tt):l=inpw:=by
 have hle:inpw.length ≤ l.length:=by
  have hcard:(inpw.map F.tt).toFinset.card ≤ (l.map F.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>List.mem_toFinset.mpr (by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    exact hcov x hx))
  rw [List.toFinset_card_of_nodup hnd,List.length_map] at hcard
  exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)
section CircPNB
def k5 (g:Gate):Bool :=
 match g.op with
 | .not=>true
 | _=>false
theorem Fr (C:Circuit) :
  PEqualNP.NotBracket.notCount C=(C.gates.filter k5).length:=by
 unfold PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 rcases g with ⟨op,ins⟩
 cases op <;> rfl
theorem Hj {F:List (List Bool)} {L:ℕ} (hl:∀ w ∈ F,w.length=L)
  (hN:F.length=b8) (av:Finset ℕ) (hinv:∀ i,d1 c5 av (b9 F i))
  (g:Gate) (hg:K5 g) :
  ∃ z,(d1 c5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ b2 c5 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ c4 c5 a)) /\
   b9 (F.map (fun w=>f5 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=Kk hN
 have hmk:∀ r,b8 ≤ r->c5.testBit r=false:=fun r hr=>by rw [o8];simp;omega
 have hmk':∀ r,r < b8->c5.testBit r=true:=fun r hr=>by rw [o8];simp;omega
 match inputs,hlen with
 | [],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨c5,Or.inl (Or.inr (Or.inl rfl)),n8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
  . refine ⟨0,Or.inl (Or.inl rfl),n8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨c5,Or.inl (Or.inr (Or.inl rfl)),n8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b9 F i,Or.inl (hinv i),n8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [m3,GateOp.eval],hi i r⟩
  . refine ⟨b9 F i,Or.inl (hinv i),n8 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [m3,GateOp.eval],hi i r⟩
  . refine ⟨c5^^^b9 F i,?_,n8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:c5^^^b9 F i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:c5^^^b9 F i=c5
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,b9 F i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,m3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases hop with rfl | rfl | rfl
  . refine ⟨b9 F i&&&b9 F j,?_,n8 hl hN _ _ ?_⟩
    . by_cases hz0:b9 F i&&&b9 F j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:b9 F i&&&b9 F j=c5
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . simp [hi0] at hz0
          . left;rw [hi1,Nat.and_comm,T0 (hi j)];exact hinv j
          . rcases hinv j with hj0 | hj1 | hjm
            . simp [hj0] at hz0
            . left;rw [hj1,T0 (hi i)];exact hinv i
            . by_cases he:b9 F i=b9 F j
              . left;rw [he,Nat.and_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [m3,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨b9 F i|||b9 F j,?_,n8 hl hN _ _ ?_⟩
    . by_cases hz0:b9 F i|||b9 F j=0
      . exact Or.inl (Or.inl hz0)
      . by_cases hz1:b9 F i|||b9 F j=c5
        . exact Or.inl (Or.inr (Or.inl hz1))
        . rcases hinv i with hi0 | hi1 | him
          . left;rw [hi0,Nat.zero_or];exact hinv j
          . rw [hi1,Nat.or_comm,T5 (hi j)] at hz1;exact absurd rfl hz1
          . rcases hinv j with hj0 | hj1 | hjm
            . left;rw [hj0,Nat.or_zero];exact hinv i
            . rw [hj1,T5 (hi i)] at hz1;exact absurd rfl hz1
            . by_cases he:b9 F i=b9 F j
              . left;rw [he,Nat.or_self];exact hinv j
              . exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun _=>by simp [m3,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨c5^^^b9 F i,?_,n8 hl hN _ _ ?_⟩
    . rcases hinv i with h0 | h1 | hmem
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases hz0:c5^^^b9 F i=0
        . exact Or.inl (Or.inl hz0)
        . by_cases hz1:c5^^^b9 F i=c5
          . exact Or.inl (Or.inr (Or.inl hz1))
          . exact Or.inr (Or.inr ⟨rfl,b9 F i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [Nat.testBit_xor,hmk' r hr,m3,GateOp.eval],
       fun hr=>by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
theorem Jo (gs:List Gate) (hg:∀ g ∈ gs,K5 g)
  (ht0:d5≠0) (ht1:d5≠c5) :
  ∀ (nb:Bool) (L:ℕ) (F:List (List Bool)) (av:Finset ℕ),
   (gs.filter k5).length ≤ (if nb then 1 else 0) ->
   (∀ w ∈ F,w.length=L)->F.length=b8 ->
   (∀ i,d1 c5 av (b9 F i))->∀ o,b9 (A4 gs F) o=d5 ->
   d2 (b2 c5) (c4 c5) d5 nb gs.length av:=by
 induction gs with
 | nil =>
  intro nb L F av _ _ _ hinv o ho
  rcases (ho ▸ hinv o) with h0 | h1 | hmem
  . exact absurd h0 ht0
  . exact absurd h1 ht1
  . exact hmem
 | cons g gs ih =>
  intro nb L F av hnot hl hN hinv o ho
  obtain ⟨z,hz,hbz⟩:=Hj hl hN av hinv g (hg g (by simp))
  have hl':∀ w ∈ F.map (fun w=>f5 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=List.mem_map.mp hw;simp [f5,hl w0 hw0]
  have hN':(F.map (fun w=>f5 w g)).length=b8:=by simp [hN]
  have hnot_tail:(gs.filter k5).length ≤ (if nb then 1 else 0):=by
   have hfc:((g::gs).filter k5).length =
     (if k5 g then 1 else 0)+(gs.filter k5).length:=by
    cases h:k5 g <;> simp [h,Nat.add_comm]
   omega
  rw [List.length_cons]
  rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hgnot,a,ha,hz⟩
  . have hinv':∀ i,d1 c5 av (b9 (F.map (fun w=>f5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact hin
     . rw [K3 hl g hi];exact hinv i
    exact Or.inl (ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ av hnot_tail hl' hN' hinv' o ho)
  . have hinv':∀ i,d1 c5 (insert z av) (b9 (F.map (fun w=>f5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [K3 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) nb (L+1) _ (insert z av) hnot_tail hl' hN' hinv' o ho⟩)
  . have hfc:((g::gs).filter k5).length=1+(gs.filter k5).length:=by
     have hng:k5 g=true:=by simp [k5,hgnot]
     simp [hng,Nat.add_comm]
    have hnb_true:nb=true:=by
     cases nb
     . simp only [Bool.false_eq_true,↓reduceIte] at hnot;omega
     . rfl
    subst hnb_true
    have hnot0:(gs.filter k5).length ≤ 0:=by
     simp only [↓reduceIte] at hnot;omega
    have hinv':∀ i,d1 c5 (insert z av) (b9 (F.map (fun w=>f5 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [hbz];exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
     . rw [K3 hl g hi]
       rcases hinv i with h0 | h1 | hm
       . exact Or.inl h0
       . exact Or.inr (Or.inl h1)
       . exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    exact Or.inr (Or.inr ⟨rfl,a,ha,z,hz,
     ih (fun g hg'=>hg g (List.mem_cons_of_mem _ hg')) false (L+1) _ (insert z av) hnot0 hl' hN' hinv' o ho⟩)
def C6 (M:ℕ) (k:ℕ):Prop :=
 ¬ d2 (b2 M) (c4 M) (d5&&&M) true k (N3 M)
def G (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ d2 (b2 M) (c4 M) (d5&&&M) true k (e3 M A)
theorem P5 {M k:ℕ} (h:G M H k):C6 M k:=h
theorem O6 {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':G M A' k):G M A k :=
 fun hb=>h' (x9 hb (Jp h))
theorem c2 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':G M A' k):G M A k :=
 O6 (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem Fk (am:ℕ) {M k:ℕ} (h:C6 M k):G M (B am) k :=
 O6 (R6 H am) h
def X (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ e3 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ i7 (b2 M) (c4 M) (d5&&&M) true 0 zs S
theorem u7 {M K:ℕ} {A:List ℕ} (h:X M A K []) :
  G M A K:=by
 intro hb
 obtain ⟨zs,hle,S,hS,hpor⟩:=Gp hb
 exact h zs S hle hS (fun _ hr=>nomatch hr) hpor
theorem m0 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:X M A' K req) (h2:X M A K (w::req)):X M A K req:=by
 intro zs S hle hS hreq hpor
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S hle hS ?_ hpor
   intro r hr
   rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact hreq r hr'
 . refine h1 zs S hle ?_ hreq hpor
   intro x hx
   have hxA:=hS hx
   simp only [e3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
   obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA
   refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
   have hb:=List.all_eq_true.mp hA a ha
   simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
   rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
theorem C0 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List F}
  {A req:List ℕ}
  (hchk:i6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hRoots:((inpw.sublists.filter (fun l=>f7 M req l&&e2 m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (b7 l),l⟩:d4))).all
   (fun s=>!a1 M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  X M A K req:=by
 unfold i6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,c9,n2,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=f4 M target (List.range b8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R4 M target (List.range b8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ d2 (b2 p.1) (c4 p.1) (target&&&p.1) true (p.2 - 1) (e3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=d5&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 13+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map F.tt).Nodup :=
  hnd_inpw.sublist (List.Sublist.map F.tt List.filter_sublist)
 have hwf_l:∀ w ∈ l,b3 M pairs lanes w:=fun w hw =>
  C7 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map F.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i7 (b2 M) (c4 M) target true 0 zs (l.map F.tt).toFinset:=hl_fs ▸ hpor
 have htr':=m8 hpor'
 have htr_u:=j9 htr'
 have hcard_l:l.length ≤ K+1:=by
  have:=n4 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=H9 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=z4 hwf_l (by omega)
 have hsub_bi:=f8 lanes.length (f9 K lanes) (b7 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l6 true (fun M'=>e3 M' A) lanes K (binit - b7 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e3 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
  intro w hw
  have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
  have hwm:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [hwm]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - b7 l)&&&guard=guard:=by
  rw [hguard]
  exact x7 (avM_fn:=fun M'=>e3 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=u9 hpairs hwf_l htr_u
    rw [hl,p3] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < b8,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < b8
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,o8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < b8,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < b8
      . by_cases hMb:M.testBit b=true
        . have htb:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' hMb)
           . rfl
          rw [htb,hMb]
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,o8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ m5 M target (List.range b8):=by
      simp only [m5,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact R9 (List.length_pos_of_mem hmem)
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:e2 m60 guard binit K l=true:=by
  unfold e2
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,c9]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact u9 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact u8 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact I0 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:f7 M req l=true:=by
  simp only [f7,List.all_eq_true,c9,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>f7 M req l&&e2 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 have h1:=Gw (avM_fn:=fun M'=>e3 M' A) ht0 ht1 hpairs hL_props K true 0
  (binit - b7 l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=List.all_eq_true.mp hRoots ⟨true,0,Nat.sub binit (b7 l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
 change !a1 M target ngoal m60 guard true K 0 (binit - b7 l) l=true at h2
 rw [h1] at h2;exact Bool.noConfusion h2
def E8:List F->ℕ->List F
 | [],_=>[]
 | w::ws,m=>if m % 2==1 then w::E8 ws (m/2) else E8 ws (m/2)
theorem S6 {α:Type} {l1 l2:List α} {p:α->Bool}
  (heq:l1=l2) (h:l2.all p=true):l1.all p=true:=heq ▸ h
def m4 (M:ℕ) (req:List ℕ):List F->List (List F)
 | []=>[[]]
 | w::ws =>
  let rest:=m4 M req ws
  if req.any (fun r=>Nat.land r M==w.tt) then
   rest.map (w::·)
  else
   rest++rest.map (w::·)
theorem Fy {M:ℕ} {req:List ℕ} {I l:List F}
  (hsub:List.Sublist l I) (hnd:(I.map F.tt).Nodup)
  (hreq:∀ r ∈ req,Nat.land r M ∈ I.map F.tt->Nat.land r M ∈ l.map F.tt) :
  l ∈ m4 M req I:=by
 induction hsub with
 | slnil=>simp [m4]
 | @cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hfalse:req.any (fun r=>Nat.land r M==w.tt)=false:=by
   rw [List.any_eq_false]
   intro r hr hbeq
   have heq:Nat.land r M=w.tt:=beq_iff_eq.mp hbeq
   have hmem:w.tt ∈ l.map F.tt:=heq ▸ hreq r hr (by rw [heq];exact List.mem_cons_self)
   exact hnd.1 ((hsub'.map F.tt).subset hmem)
  simp only [m4,hfalse,Bool.false_eq_true,↓reduceIte]
  exact List.mem_append_left _ (ih hnd.2 (fun r hr hws=>hreq r hr (List.mem_cons_of_mem _ hws)))
 | @cons_cons l ws w hsub' ih =>
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hih:l ∈ m4 M req ws:=ih hnd.2 (fun r hr hws=>by
   have hne:Nat.land r M≠w.tt:=fun h=>hnd.1 (h ▸ hws)
   have hmem:=hreq r hr (List.mem_cons_of_mem _ hws)
   simp only [List.map_cons,List.mem_cons] at hmem
   exact hmem.resolve_left hne)
  simp only [m4]
  split
  . exact List.mem_map_of_mem hih
  . exact List.mem_append_right _ (List.mem_map_of_mem hih)
theorem P2 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:n6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hRoots:(((m4 M req (d9 M target lanes A)).filter
   (fun l=>f7 M req l&&e2 m60 guard binit K l)).map
   (fun l=>(⟨true,0,Nat.sub binit (b7 l),l⟩:d4))).all
   (fun s=>!a1 M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  X M A K req:=by
 have hchkA:=C2 (A:=A) hchk
 apply C0 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((d9 M target lanes A).map F.tt).Nodup:=by
  unfold i6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hreq':∀ r ∈ req,Nat.land r M ∈ (d9 M target lanes A).map F.tt->Nat.land r M ∈ l.map F.tt:=by
  simp only [f7,List.all_eq_true,List.contains_iff_mem] at hreq
  exact fun r hr _=>hreq r hr
 have hmem:l ∈ m4 M req (d9 M target lanes A):=Fy hsub hnd hreq'
 rw [List.all_eq_true] at hRoots
 exact hRoots _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hmem,(Bool.and_eq_true _ _).mpr ⟨hreq,hok⟩⟩))
theorem Gt {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:n6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hRoots:(((m4 M [] (d9 M target lanes A)).filter
   (e2 m60 guard binit K)).map
   (fun l=>(⟨true,0,Nat.sub binit (b7 l),l⟩:d4))).all
   (fun s=>!a1 M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  G M A K:=by
 refine u7 (P2 (req:=[]) hchk hL ?_)
 simpa [f7] using hRoots
theorem Fs {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:n6 M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hOne:(let inpw:=d9 M target lanes A
       if e2 m60 guard binit K inpw then
        !a1 M target ngoal m60 guard true K 0 (Nat.sub binit (b7 inpw)) inpw
       else true)=true) :
  X M A K A:=by
 have hchkA:=C2 (A:=A) hchk
 apply C0 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:((d9 M target lanes A).map F.tt).Nodup:=by
  unfold i6 at hchkA
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA
  exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ d9 M target lanes A,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold i6 at hchkA
  simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA
  exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map F.tt:=by
  simp only [f7,List.all_eq_true,List.contains_iff_mem] at hreq
  exact hreq
 have hcov:∀ w ∈ d9 M target lanes A,w.tt ∈ l.map F.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw)
  exact heq ▸ hreq' r hr
 have hleq:l=d9 M target lanes A:=O7 hsub hnd hcov
 subst hleq
 simpa [hok] using hOne
theorem Gz {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List F}
  {A req:List ℕ}
  (hchk:i6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hRoots:∀ l ∈ inpw.sublists.filter (fun l=>f7 M req l&&e2 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ i7 (b2 M) (c4 M) target true 0 zs (l.map F.tt).toFinset) :
  X M A K req:=by
 unfold i6 at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,c9,n2,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:target≠0:=fun he=>by simp [he] at ht0_b
 have ht1:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=f4 M target (List.range b8)
 have hpairs:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=R4 M target (List.range b8)
 have hL_props:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ d2 (b2 p.1) (c4 p.1) (target&&&p.1) true (p.2 - 1) (e3 p.1 A):=by
  intro p hp
  obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
  have htp_eq:target&&&p.1=d5&&&p.1:=by
   rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
  refine ⟨hp_sub,?_,?_,hp1,?_⟩
  . rw [htp_eq];intro he;simp [he] at htp0
  . rw [htp_eq];intro he;simp [he] at htp1
  . rw [htp_eq];exact hL p hp
 have hL_bnd:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 13+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S hzs_le hS_sub hreq hpor
 rw [← ht_eq] at hpor
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map F.tt).Nodup:=hnd_inpw.sublist (List.Sublist.map F.tt List.filter_sublist)
 have hwf_l:∀ w ∈ l,b3 M pairs lanes w:=fun w hw=>C7 (hwf_inpw w (List.mem_filter.mp hw).1)
 have hl_fs:(l.map F.tt).toFinset=S:=by
  ext x;simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
  . intro hxS
    have hx_av:=hS_sub hxS
    simp only [e3,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
    rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
    rcases hcov_inpw u hu_in with (h0 | h1) | hmem
    . exact absurd h0 hx0
    . exact absurd h1 hx1
    . obtain ⟨w,hw_in,hw_tt⟩:=List.mem_map.mp hmem
      exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':i7 (b2 M) (c4 M) target true 0 zs (l.map F.tt).toFinset:=hl_fs ▸ hpor
 have htr':=m8 hpor'
 have htr_u:=j9 htr'
 have hcard_l:l.length ≤ K+1:=by
  have:=n4 htr_u
  rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this;omega
 have hbi:=H9 K lanes (by omega)
  (fun p hp=>⟨(hL_bnd p hp).1,by have:=(hL_bnd p hp).2;omega⟩)
 have hsc:=z4 hwf_l (by omega)
 have hsub_bi:=f8 lanes.length (f9 K lanes) (b7 l) hbi.1 hsc.1 (fun idx hidx=>by
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have:=hL_bnd _ hmem
  rw [hbi.2 idx hidx,(hsc.2 idx hidx).1];have:=(hsc.2 idx hidx).2;omega)
 have hinv_l:l6 true (fun M'=>e3 M' A) lanes K (binit - b7 l) l:=by
  rw [hbinit]
  refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
  have hmem:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
  have hlp:=hL_props _ hmem
  have hlb:=hL_bnd _ hmem
  rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
  have hsl:=(hsc.2 idx hidx).2
  refine ⟨by omega,0,e3 (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
  intro w hw
  have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
  obtain ⟨u,hu_in,hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
  have hwm:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
  rw [hwm]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact Or.inl h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact Or.inr (Or.inl h1)
    . exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - b7 l)&&&guard=guard:=by
  rw [hguard]
  exact x7 (avM_fn:=fun M'=>e3 M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
 have hne:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=u9 hpairs hwf_l htr_u
    rw [hl,p3] at h1
    have hp_pos:0 < pairs.length:=by
     have hpos:∃ b < b8,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ht0;apply Nat.eq_of_testBit_eq;intro b
      rw [Nat.zero_testBit]
      by_cases hb':b < b8
      . by_cases hMb:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' hMb)
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,o8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     have hneg:∃ b < b8,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply ht1;apply Nat.eq_of_testBit_eq;intro b
      by_cases hb':b < b8
      . by_cases hMb:M.testBit b=true
        . have htb:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' hMb)
           . rfl
          rw [htb,hMb]
        . have hm0:M.testBit b=false:=Bool.eq_false_iff.mpr hMb
          rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
      . have hMb:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) hM_sub
         rw [Nat.testBit_land,o8] at this;simp [hb'] at this;exact this
        rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
     obtain ⟨p,hp1,hp2,hp3⟩:=hpos
     obtain ⟨q,hq1,hq2,hq3⟩:=hneg
     have hmem:(p,q) ∈ m5 M target (List.range b8):=by
      simp only [m5,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
       Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
     exact R9 (List.length_pos_of_mem hmem)
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
    omega
  . rfl
 have hok:e2 m60 guard binit K l=true:=by
  unfold e2
  simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,c9]
  refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:Nat.beq l.length (K+1)
    . simp only [Bool.not_false];exact u9 hpairs hwf_l htr_u
    . simp only [Bool.not_true];exact u8 hpairs hl_nd hwf_l htr_u hzs_le (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact I0 hpairs hl_nd hwf_l htr_u hzs_le h
    . rfl
 have hreq_l:f7 M req l=true:=by
  simp only [f7,List.all_eq_true,c9,List.contains_iff_mem]
  intro r hr
  have hrS:=hreq r hr
  rw [← hl_fs] at hrS
  exact List.mem_toFinset.mp hrS
 have hl_root:l ∈ inpw.sublists.filter (fun l=>f7 M req l&&e2 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
 exact hRoots l hl_root zs hzs_le hpor'
def z8 (a b w:ℕ):ℕ :=
 if a < 6&&b < 6&&a != b then
  let sa:=Nat.mul 6 a
  let sb:=Nat.mul 6 b
  let d:=Nat.land (Nat.xor (Nat.shiftRight w sa) (Nat.shiftRight w sb)) 63
  Nat.xor w (Nat.lor (Nat.shiftLeft d sa) (Nat.shiftLeft d sb))
 else w
def z7 (a b w:ℕ):ℕ :=
 if a < 6&&b < 6&&a != b then
  let d:=Nat.land (Nat.xor (Nat.shiftRight w a) (Nat.shiftRight w b)) 1090785345
  Nat.xor w (Nat.lor (Nat.shiftLeft d a) (Nat.shiftLeft d b))
 else w
def t9 (shift mask w:ℕ):ℕ :=
 let d:=Nat.land (Nat.xor w (Nat.shiftRight w shift)) mask
 Nat.xor w (Nat.lor d (Nat.shiftLeft d shift))
def N2 (w:ℕ):ℕ :=
 t9 25 32 (t9 20 2064 (t9 15 132104 (t9 10 8454660 (t9 5 541098242 w))))
def S8 (rc w:ℕ):ℕ :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ) (fun _ w=>w)
  (fun _ ih c w =>
   Bool.rec (motive:=fun _=>ℕ)
    (let d:=Nat.sub (Nat.mod c 64) 1
     z8 (Nat.div d 8) (Nat.mod d 8) (ih (Nat.div c 64) w))
    w (Nat.beq c 0))
  6 rc w
def S7 (cc w:ℕ):ℕ :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ) (fun _ w=>w)
  (fun _ ih c w =>
   Bool.rec (motive:=fun _=>ℕ)
    (let d:=Nat.sub (Nat.mod c 64) 1
     z7 (Nat.div d 8) (Nat.mod d 8) (ih (Nat.div c 64) w))
    w (Nat.beq c 0))
  6 cc w
def e1 (tr:Bool) (rc cc w:ℕ):ℕ :=
 let w1:=S7 cc w
 let w2:=S8 rc w1
 Bool.rec (motive:=fun _=>ℕ) w2 (N2 w2) tr
def J (tr:Bool) (rc cc M M':ℕ) (A A':List ℕ):Bool :=
 Nat.beq (e1 tr rc cc M) M' &&
 Nat.beq (e1 tr rc cc (Nat.land d5 M)) (Nat.land d5 M') &&
 let L1:=(G1 M A).map (e1 tr rc cc)
 let B9:=G1 M' A'
 L1.all (fun x=>B9.contains x)&&B9.all (fun x=>L1.contains x)
lemma Jn (r:ℕ):(63:ℕ).testBit r=decide (r < 6):=by
 have h:(63:ℕ)=2^6 - 1:=by decide
 rw [h,Nat.testBit_two_pow_sub_one]
lemma Gx (r:ℕ):(1090785345:ℕ).testBit r=decide (r < 36/\r % 6=0):=by
 by_cases hr:r < 36
 . have h:∀ k:Fin 36,(1090785345:ℕ).testBit k.1=decide (k.1 < 36/\k.1 % 6=0):=by decide
   exact h ⟨r,hr⟩
 . have hlt:(1090785345:ℕ) < 2^r :=
    lt_of_lt_of_le (by decide:(1090785345:ℕ) < 2^36) (Nat.pow_le_pow_right (by decide) (by omega))
   simp [Nat.testBit_lt_two_pow hlt,hr]
lemma L3 (x n:ℕ):Nat.shiftRight x n=x/2^n:=Nat.shiftRight_eq_div_pow x n
lemma w4 (x n:ℕ):Nat.shiftLeft x n=x*2^n:=Nat.shiftLeft_eq x n
def v5 (a b k:ℕ):ℕ :=
 if a < 6/\b < 6/\a≠b then
  if k/6=a then 6*b+k % 6 else if k/6=b then 6*a+k % 6 else k
 else k
def I9 (a b:ℕ):Equiv.Perm ℕ :=
 ⟨v5 a b,v5 a b,
  fun k=>by unfold v5;split_ifs <;> omega,
  fun k=>by unfold v5;split_ifs <;> omega⟩
lemma Is (a b w k:ℕ) :
  (z8 a b w).testBit k=w.testBit (I9 a b k):=by
 change (z8 a b w).testBit k=w.testBit (v5 a b k)
 unfold z8 v5
 by_cases h:a < 6/\b < 6/\a≠b
 . have hb:(a < 6&&b < 6&&a != b)=true:=by simp [h.1,h.2.1,h.2.2]
   simp only [hb,↓reduceIte];simp only [h,Nat.mul_def,c9,c7,n2,L3,w4]
   rw [Nat.testBit_xor,Nat.testBit_lor]
   simp only [Nat.testBit_mul_two_pow,Nat.testBit_land,Nat.testBit_xor,
    Nat.testBit_div_two_pow,Jn]
   by_cases hka:k/6=a
   . have h1:6*a ≤ k/\k - 6*a < 6:=by omega
     have h3:k - 6*a+6*a=k:=by omega
     have h4:k - 6*a+6*b=6*b+k % 6:=by omega
     simp only [hka,↓reduceIte,h1.1,h1.2,decide_true,Bool.true_and,Bool.and_true,h3,h4]
     by_cases hkb:6*b ≤ k
     . have hnb:¬(k - 6*b < 6):=by omega
       simp [hkb,hnb,h.2.2]
     . simp [hkb,h.2.2]
   . by_cases hkb:k/6=b
     . have h2:6*b ≤ k/\k - 6*b < 6:=by omega
       have h3:k - 6*b+6*b=k:=by omega
       have h4:k - 6*b+6*a=6*a+k % 6:=by omega
       simp only [hkb,↓reduceIte,h2.1,h2.2,decide_true,Bool.true_and,Bool.and_true,h3,h4]
       by_cases hka':6*a ≤ k
       . have hna:¬(k - 6*a < 6):=by omega
         simp [hka',hna,h.2.2,Ne.symm h.2.2];cases w.testBit k <;> cases w.testBit _ <;> rfl
       . simp [hka',h.2.2,Ne.symm h.2.2];cases w.testBit k <;> cases w.testBit _ <;> rfl
     . simp only [hka,hkb,↓reduceIte]
       by_cases ha':6*a ≤ k
       . have hna:¬(k - 6*a < 6):=by omega
         by_cases hb':6*b ≤ k
         . have hnb:¬(k - 6*b < 6):=by omega
           simp [ha',hna,hb',hnb]
         . simp [ha',hna,hb']
       . by_cases hb':6*b ≤ k
         . have hnb:¬(k - 6*b < 6):=by omega
           simp [ha',hb',hnb]
         . simp [ha',hb']
 . have hb:(a < 6&&b < 6&&a != b)=false:=by
    cases h1:decide (a < 6) <;> cases h2:decide (b < 6) <;> cases h3:(a != b) <;> simp_all
   simp [hb,h]
def v4 (a b k:ℕ):ℕ :=
 if a < 6/\b < 6/\a≠b then
  if k < 36/\k % 6=a then k - a+b else if k < 36/\k % 6=b then k - b+a else k
 else k
def I8 (a b:ℕ):Equiv.Perm ℕ :=
 ⟨v4 a b,v4 a b,
  fun k=>by unfold v4;split_ifs <;> omega,
  fun k=>by unfold v4;split_ifs <;> omega⟩
lemma Ir (a b w k:ℕ) :
  (z7 a b w).testBit k=w.testBit (I8 a b k):=by
 change (z7 a b w).testBit k=w.testBit (v4 a b k)
 unfold z7 v4
 by_cases h:a < 6/\b < 6/\a≠b
 . have hb:(a < 6&&b < 6&&a != b)=true:=by simp [h.1,h.2.1,h.2.2]
   simp only [hb,↓reduceIte];simp only [h,c9,c7,n2,L3,w4]
   rw [Nat.testBit_xor,Nat.testBit_lor]
   simp only [Nat.testBit_mul_two_pow,Nat.testBit_land,Nat.testBit_xor,
    Nat.testBit_div_two_pow,Gx]
   by_cases hka:k < 36/\k % 6=a
   . have h1:a ≤ k/\k - a < 36/\(k - a) % 6=0:=by omega
     have h3:k - a+a=k:=by omega
     simp only [hka,↓reduceIte,h1.1,h1.2.1,h1.2.2,and_self,decide_true,Bool.true_and,Bool.and_true,h3]
     by_cases hkb:b ≤ k
     . have hnb:¬(k - b < 36/\(k - b) % 6=0):=by omega
       simp [hkb,hnb,h.2.2]
     . simp [hkb,h.2.2]
   . by_cases hkb:k < 36/\k % 6=b
     . have h2:b ≤ k/\k - b < 36/\(k - b) % 6=0:=by omega
       have h3:k - b+b=k:=by omega
       simp only [hkb,↓reduceIte,h2.1,h2.2.1,h2.2.2,and_self,decide_true,Bool.true_and,Bool.and_true,h3]
       by_cases hka':a ≤ k
       . have hna:¬(k - a < 36/\(k - a) % 6=0):=by omega
         simp [hka',hna,h.2.2,Ne.symm h.2.2];cases w.testBit k <;> cases w.testBit _ <;> rfl
       . simp [hka',h.2.2,Ne.symm h.2.2];cases w.testBit k <;> cases w.testBit _ <;> rfl
     . simp only [hka,hkb,↓reduceIte]
       by_cases ha':a ≤ k
       . have hna:¬(k - a < 36/\(k - a) % 6=0):=by omega
         by_cases hb':b ≤ k
         . have hnb:¬(k - b < 36/\(k - b) % 6=0):=by omega
           simp [ha',hna,hb',hnb]
         . simp [ha',hna,hb']
       . by_cases hb':b ≤ k
         . have hnb:¬(k - b < 36/\(k - b) % 6=0):=by omega
           simp [ha',hb',hnb]
         . simp [ha',hb']
 . have hb:(a < 6&&b < 6&&a != b)=false:=by
    cases h1:decide (a < 6) <;> cases h2:decide (b < 6) <;> cases h3:(a != b) <;> simp_all
   simp [hb,h]
def u6 (k:ℕ):ℕ:=if k < 36 then 6*(k % 6)+k/6 else k
def T9:Equiv.Perm ℕ :=
 ⟨u6,u6,
  fun k=>by unfold u6;split_ifs <;> omega,
  fun k=>by unfold u6;split_ifs <;> omega⟩
def o0 (shift mask k:ℕ):ℕ :=
 if mask.testBit k then k+shift
 else if shift ≤ k/\mask.testBit (k - shift) then k - shift
 else k
lemma y3 (shift mask w k:ℕ)
  (hdisj:∀ j,mask.testBit j=true->mask.testBit (j+shift)=false) :
  (t9 shift mask w).testBit k=w.testBit (o0 shift mask k):=by
 unfold t9 o0
 simp only [c9,c7,n2,L3,w4]
 rw [Nat.testBit_xor,Nat.testBit_lor]
 simp only [Nat.testBit_mul_two_pow,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_div_two_pow]
 by_cases h1:mask.testBit k=true
 . have h2:¬(shift ≤ k/\mask.testBit (k - shift)=true):=by
    rintro ⟨hge,hm⟩
    have:=hdisj (k - shift) hm
    rw [Nat.sub_add_cancel hge] at this
    rw [h1] at this;exact Bool.noConfusion this
   by_cases hge:shift ≤ k
   . have hm:mask.testBit (k - shift)=false:=by
      cases hc:mask.testBit (k - shift)
      . rfl
      . exact absurd ⟨hge,hc⟩ h2
     simp [h1,hge,hm,Nat.add_comm]
   . simp [h1,hge,Nat.add_comm]
 . have h1f:mask.testBit k=false:=Bool.eq_false_iff.mpr h1
   by_cases h2:shift ≤ k/\mask.testBit (k - shift)=true
   . have hadd:shift+(k - shift)=k:=by omega
     simp [h1f,h2.1,h2.2];cases w.testBit k <;> cases w.testBit (k - shift) <;> rfl
   . by_cases hge:shift ≤ k
     . have hm:mask.testBit (k - shift)=false:=by
        cases hc:mask.testBit (k - shift)
        . rfl
        . exact absurd ⟨hge,hc⟩ h2
       simp [h1f,hge,hm]
     . simp [h1f,hge]
lemma z5 (shift mask:ℕ) (hbnd:mask < 2^36)
  (hfin:∀ j:Fin 36,mask.testBit j.1=true->mask.testBit (j.1+shift)=false) :
  ∀ j,mask.testBit j=true->mask.testBit (j+shift)=false:=by
 intro j hj
 by_cases hlt:j < 36
 . exact hfin ⟨j,hlt⟩ hj
 . have hlt2:mask < 2^j:=lt_of_lt_of_le hbnd (Nat.pow_le_pow_right (by decide) (by omega))
   rw [Nat.testBit_lt_two_pow hlt2] at hj;exact Bool.noConfusion hj
lemma Lh (w k:ℕ):(N2 w).testBit k=w.testBit (T9 k):=by
 have hd1:∀ j,(541098242:ℕ).testBit j=true->(541098242:ℕ).testBit (j+5)=false :=
  z5 5 541098242 (by decide) (by decide)
 have hd2:∀ j,(8454660:ℕ).testBit j=true->(8454660:ℕ).testBit (j+10)=false :=
  z5 10 8454660 (by decide) (by decide)
 have hd3:∀ j,(132104:ℕ).testBit j=true->(132104:ℕ).testBit (j+15)=false :=
  z5 15 132104 (by decide) (by decide)
 have hd4:∀ j,(2064:ℕ).testBit j=true->(2064:ℕ).testBit (j+20)=false :=
  z5 20 2064 (by decide) (by decide)
 have hd5:∀ j,(32:ℕ).testBit j=true->(32:ℕ).testBit (j+25)=false :=
  z5 25 32 (by decide) (by decide)
 unfold N2
 rw [y3 25 32 _ _ hd5,y3 20 2064 _ _ hd4,y3 15 132104 _ _ hd3,
   y3 10 8454660 _ _ hd2,y3 5 541098242 _ _ hd1]
 congr 1
 by_cases hk:k < 36
 . have hfin:∀ i:Fin 36,o0 5 541098242 (o0 10 8454660 (o0 15 132104
     (o0 20 2064 (o0 25 32 i.1))))=u6 i.1:=by decide
   exact hfin ⟨k,hk⟩
 . have hfix:∀ s m,m < 2^(36 - s)->∀ j,36 ≤ j->o0 s m j=j:=by
    intro s m hm j hj
    unfold o0
    have h1:m < 2^j:=lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1]
    by_cases hge:s ≤ j
    . have h2:m < 2^(j - s):=lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow h2]
    . simp [hge]
   rw [hfix 25 32 (by decide) k (by omega),hfix 20 2064 (by decide) k (by omega),
     hfix 15 132104 (by decide) k (by omega),hfix 10 8454660 (by decide) k (by omega),
     hfix 5 541098242 (by decide) k (by omega)]
   change k=u6 k
   unfold u6;simp [hk]
def Q8 (rc:ℕ):Equiv.Perm ℕ :=
 Nat.rec (motive:=fun _=>ℕ->Equiv.Perm ℕ) (fun _=>Equiv.refl _)
  (fun _ ih c =>
   Bool.rec (motive:=fun _=>Equiv.Perm ℕ)
    (let d:=Nat.sub (Nat.mod c 64) 1
     (I9 (Nat.div d 8) (Nat.mod d 8)).trans (ih (Nat.div c 64)))
    (Equiv.refl _) (Nat.beq c 0))
  6 rc
def Q6 (cc:ℕ):Equiv.Perm ℕ :=
 Nat.rec (motive:=fun _=>ℕ->Equiv.Perm ℕ) (fun _=>Equiv.refl _)
  (fun _ ih c =>
   Bool.rec (motive:=fun _=>Equiv.Perm ℕ)
    (let d:=Nat.sub (Nat.mod c 64) 1
     (I8 (Nat.div d 8) (Nat.mod d 8)).trans (ih (Nat.div c 64)))
    (Equiv.refl _) (Nat.beq c 0))
  6 cc
def I4 (tr:Bool) (rc cc:ℕ):Equiv.Perm ℕ :=
 (Bool.rec (motive:=fun _=>Equiv.Perm ℕ) (Equiv.refl _) T9 tr).trans
  ((Q8 rc).trans (Q6 cc))
lemma Q9 (rc w k:ℕ):(S8 rc w).testBit k=w.testBit (Q8 rc k):=by
 suffices h:∀ n c w k,
   (Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ) (fun _ w=>w)
    (fun _ ih c w=>Bool.rec (motive:=fun _=>ℕ)
     (let d:=Nat.sub (Nat.mod c 64) 1
      z8 (Nat.div d 8) (Nat.mod d 8) (ih (Nat.div c 64) w))
     w (Nat.beq c 0)) n c w).testBit k =
   w.testBit (Nat.rec (motive:=fun _=>ℕ->Equiv.Perm ℕ) (fun _=>Equiv.refl _)
    (fun _ ih c=>Bool.rec (motive:=fun _=>Equiv.Perm ℕ)
     (let d:=Nat.sub (Nat.mod c 64) 1
      (I9 (Nat.div d 8) (Nat.mod d 8)).trans (ih (Nat.div c 64)))
     (Equiv.refl _) (Nat.beq c 0)) n c k) from h 6 rc w k
 intro n;induction n with
 | zero=>intro _ _ _;rfl
 | succ n ih =>
  intro c w k;dsimp only
  cases hbeq:Nat.beq c 0
  . dsimp only;rw [Is,ih];rfl
  . rfl
lemma Q7 (cc w k:ℕ):(S7 cc w).testBit k=w.testBit (Q6 cc k):=by
 suffices h:∀ n c w k,
   (Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ) (fun _ w=>w)
    (fun _ ih c w=>Bool.rec (motive:=fun _=>ℕ)
     (let d:=Nat.sub (Nat.mod c 64) 1
      z7 (Nat.div d 8) (Nat.mod d 8) (ih (Nat.div c 64) w))
     w (Nat.beq c 0)) n c w).testBit k =
   w.testBit (Nat.rec (motive:=fun _=>ℕ->Equiv.Perm ℕ) (fun _=>Equiv.refl _)
    (fun _ ih c=>Bool.rec (motive:=fun _=>Equiv.Perm ℕ)
     (let d:=Nat.sub (Nat.mod c 64) 1
      (I8 (Nat.div d 8) (Nat.mod d 8)).trans (ih (Nat.div c 64)))
     (Equiv.refl _) (Nat.beq c 0)) n c k) from h 6 cc w k
 intro n;induction n with
 | zero=>intro _ _ _;rfl
 | succ n ih =>
  intro c w k;dsimp only
  cases hbeq:Nat.beq c 0
  . dsimp only;rw [Ir,ih];rfl
  . rfl
lemma y2 (tr:Bool) (rc cc w k:ℕ) :
  (e1 tr rc cc w).testBit k=w.testBit (I4 tr rc cc k):=by
 unfold e1 I4
 cases tr
 . dsimp only;rw [Q9,Q7];rfl
 . dsimp only;rw [Lh,Q9,Q7];rfl
theorem Hx (tr:Bool) (rc cc:ℕ):Function.Injective (e1 tr rc cc):=by
 intro x y eq;apply Nat.eq_of_testBit_eq;intro k
 obtain ⟨j,rfl⟩:=(I4 tr rc cc).surjective k
 simpa only [y2] using congrArg (fun z:ℕ=>z.testBit j) eq
theorem Hw (tr:Bool) (rc cc a b:ℕ) :
  e1 tr rc cc (a&&&b)=e1 tr rc cc a&&&e1 tr rc cc b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [y2,Nat.testBit_land]
theorem It (tr:Bool) (rc cc a b:ℕ) :
  e1 tr rc cc (a|||b)=e1 tr rc cc a|||e1 tr rc cc b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [y2,Nat.testBit_lor]
theorem Hy (tr:Bool) (rc cc a b:ℕ) :
  e1 tr rc cc (a^^^b)=e1 tr rc cc a^^^e1 tr rc cc b:=by
 apply Nat.eq_of_testBit_eq;intro j;simp only [y2,Nat.testBit_xor]
theorem Hf (tr:Bool) (rc cc:ℕ):e1 tr rc cc 0=0:=by
 apply Nat.eq_of_testBit_eq;intro j;simp [y2]
theorem Gn (tr:Bool) (rc cc m g:ℕ) (nb:Bool) (k:ℕ) (s:Finset ℕ) :
  d2 (b2 m) (c4 m) g nb k s ->
  d2 (b2 (e1 tr rc cc m)) (c4 (e1 tr rc cc m))
   (e1 tr rc cc g) nb k (s.image (e1 tr rc cc)):=by
 let f:=e1 tr rc cc
 have fi:Function.Injective f:=Hx tr rc cc
 have z0:f 0=0:=Hf tr rc cc
 have proper {x:ℕ} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nb s with
 | zero=>intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨hnb,a,ha,z,hz,next⟩)
  . exact Or.inl (ih nb s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (Or.inl (Hw tr rc cc a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (It tr rc cc a b)))
    . simpa only [Finset.image_insert] using ih nb _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine Or.inr (Or.inr ⟨hnb,f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Hy tr rc cc m a)
    . simpa only [Finset.image_insert] using ih false _ next
theorem N (tr:Bool) (rc cc:ℕ) {M M' k:ℕ} {A A':List ℕ}
  (hchk:J tr rc cc M M' A A'=true)
  (h:G M' A' k):G M A k:=by
 unfold J at hchk
 simp only [Bool.and_eq_true,Nat.beq_eq,c9,List.all_eq_true,List.contains_iff_mem] at hchk
 obtain ⟨⟨hM,hT⟩,h12,h21⟩:=hchk
 intro hb
 have hb':=Gn tr rc cc M (d5&&&M) true k (e3 M A) hb
 have hA:(e3 M A).image (e1 tr rc cc)=e3 M' A':=by
  ext y;simp only [Finset.mem_image,← Fj]
  constructor
  . rintro ⟨x,hx,rfl⟩;exact h12 _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  . intro hy;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (h21 y hy);exact ⟨x,hx,rfl⟩
 rw [hM,hT,hA] at hb'
 exact h hb'
def A3 (w:ℕ):List ℕ->ℕ
 | []=>0
 | b::bs=>Nat.add (Bool.rec (motive:=fun _=>ℕ) 0 1 (Nat.testBit w b)) (Nat.shiftLeft (A3 w bs) 1)
def G6 (n0:ℕ) (hb:ℕ):ℕ->ℕ
 | 0=>0
 | n+1=>Nat.lor hb (Nat.shiftLeft (G6 n0 hb n) n0)
def G7 (n0 full0 w:ℕ):List ℕ->ℕ
 | []=>0
 | p::ps =>
  let rest:=Nat.shiftLeft (G7 n0 full0 w ps) n0
  Bool.rec (motive:=fun _=>ℕ) rest (Nat.lor full0 rest) (Nat.testBit w p)
def u3 (M target:ℕ):List ℕ :=
 (List.range b8).filter (fun b=>Nat.testBit M b&&Nat.testBit target b)
def t8 (M target:ℕ):List ℕ :=
 (List.range b8).filter (fun b=>Nat.testBit M b&&!(Nat.testBit target b))
def S5 (ones zeros:List ℕ) (n1 n0 full0:ℕ) (lanes:List (ℕ×ℕ)) (w:ℕ):F :=
 let lo:=G7 n0 full0 w ones
 let hb:=A3 w zeros
 let hi:=G6 n0 hb n1
 let s1:=Nat.xor lo hi
 let s0:=Nat.land lo s1
 let a:=j4 w lanes
 let b:=j5 w lanes
 ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
lemma S2 (l1 l2:List Bool):e7 (l1++l2)=e7 l1|||(e7 l2<<<l1.length):=by
 apply Nat.eq_of_testBit_eq;intro i
 rw [t6,Nat.testBit_lor,Nat.shiftLeft_eq,Nat.testBit_mul_two_pow,t6,t6]
 by_cases hi:i < l1.length
 . have hge:¬(l1.length ≤ i):=by omega
   simp [hge,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
 . have hge:l1.length ≤ i:=by omega
   have hnone:l1[i]?=none:=List.getElem?_eq_none hge
   simp [hge,List.getD_eq_getElem?_getD,List.getElem?_append_right hge]
lemma Jd (w:ℕ) (bs:List ℕ):A3 w bs=e7 (bs.map fun b=>w.testBit b):=by
 induction bs with
 | nil=>rfl
 | cons b bs ih =>
  simp only [A3,List.map_cons,e7,ih,w4,Nat.pow_one]
  cases w.testBit b
  . change 0+e7 (bs.map fun b=>w.testBit b)*2=0+2*e7 (bs.map fun b=>w.testBit b);omega
  . change 1+e7 (bs.map fun b=>w.testBit b)*2=1+2*e7 (bs.map fun b=>w.testBit b);omega
lemma Hi (n:ℕ) (b:Bool) :
  e7 (List.replicate n b)=if b then 2^n - 1 else 0:=by
 apply Nat.eq_of_testBit_eq;intro i
 rw [t6,List.getD_eq_getElem?_getD,List.getElem?_replicate]
 cases b <;> by_cases hi:i < n <;> simp [hi,Nat.testBit_two_pow_sub_one]
lemma Lg (ones zeros:List ℕ) (w:ℕ) :
  G7 zeros.length (Nat.sub (Nat.shiftLeft 1 zeros.length) 1) w ones =
  e7 ((ones.flatMap fun p=>zeros.map fun q=>(p,q)).map fun pq=>w.testBit pq.1):=by
 induction ones with
 | nil=>rfl
 | cons p ps ih =>
  simp only [G7,List.flatMap_cons,List.map_append,S2,
   List.map_map,Function.comp_def,List.length_map,← ih]
  have hmap:(zeros.map fun _=>w.testBit p)=List.replicate zeros.length (w.testBit p):=by
   apply List.ext_getElem <;> simp
  rw [hmap,Hi]
  cases w.testBit p
  . simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_or];rfl
  . simp only [↓reduceIte,c7];rw [Nat.sub_eq,w4,Nat.one_mul];rfl
lemma Lf (ones zeros:List ℕ) (w:ℕ) :
  G6 zeros.length (A3 w zeros) ones.length =
  e7 ((ones.flatMap fun p=>zeros.map fun q=>(p,q)).map fun pq=>w.testBit pq.2):=by
 induction ones with
 | nil=>rfl
 | cons p ps ih =>
  simp only [G6,List.length_cons,List.flatMap_cons,List.map_append,S2,
   List.map_map,Function.comp_def,List.length_map,← ih,Jd,c7]
  rfl
structure Fb where
 w:F
 suf1:ℕ
 isReq:Bool
def i9 (M:ℕ) (req:List ℕ):List F->List Fb×ℕ
 | []=>([],0)
 | w::ws =>
  let r:=i9 M req ws
  let isR:=req.any (fun q=>Nat.beq (Nat.land q M) w.tt)
  (⟨w,r.2,isR⟩::r.1,Nat.lor w.s1 r.2)
def m1 (M target ngoal m60 guard K:ℕ) :
  List Fb->ℕ->ℕ->ℕ->ℕ->List F->Bool
 | [],len,pz,s0,s1,acc =>
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) true
     (Bool.rec (motive:=fun _=>Bool)
      (!a1 M target ngoal m60 guard true K 0 pz acc)
      (Bool.rec (motive:=fun _=>Bool) true
       (!a1 M target ngoal m60 guard true K 0 pz acc)
       (u0 m60 acc))
      (Nat.beq len K))
     (Nat.beq s1 m60))
    (Bool.rec (motive:=fun _=>Bool) true
     (!a1 M target ngoal m60 guard true K 0 pz acc)
     (Nat.beq s0 m60))
    (Nat.beq len (Nat.succ K)))
   true (Nat.beq len 0)
 | wi::rest,len,pz,s0,s1,acc =>
  let w:=wi.w
  let pz1:=Nat.sub pz w.c
  let okInc :=
   Bool.rec (motive:=fun _=>Bool) true
    (Bool.rec (motive:=fun _=>Bool) true
     (m1 M target ngoal m60 guard K rest (Nat.succ len) pz1 (Nat.lor s0 w.s0) (Nat.lor s1 w.s1) (w::acc))
     (Nat.beq (Nat.land pz1 guard) guard))
    (Nat.ble (Nat.succ len) (Nat.succ K))
  Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) okInc
    (Bool.rec (motive:=fun _=>Bool) false okInc
     (m1 M target ngoal m60 guard K rest len pz s0 s1 acc))
    (Nat.beq (Nat.lor s1 wi.suf1) m60))
   okInc wi.isReq
lemma Jl (M:ℕ) (req:List ℕ) (ws:List F) :
  (i9 M req ws).2=a2 true ws:=by
 induction ws with
 | nil=>simp [i9,a2]
 | cons w ws ih=>simp only [i9,d7,b5,c7,ih]
lemma Gs (d:Bool) {l1 l2:List F} (h:l1.Sublist l2) :
  a2 d l1|||a2 d l2=a2 d l2:=by
 induction h with
 | slnil=>simp [a2]
 | @cons l1 l2 a _ ih =>
  rw [d7];apply Nat.eq_of_testBit_eq;intro i
  have hi:=congrArg (fun n=>n.testBit i) ih
  simp only [Nat.testBit_lor] at hi ⊢
  cases h1:(a2 d l1).testBit i <;> cases h2:(b5 d a).testBit i <;> cases h3:(a2 d l2).testBit i <;> simp_all
 | @cons_cons l1 l2 a _ ih =>
  rw [d7,d7];apply Nat.eq_of_testBit_eq;intro i
  have hi:=congrArg (fun n=>n.testBit i) ih
  simp only [Nat.testBit_lor] at hi ⊢
  cases h1:(a2 d l1).testBit i <;> cases h2:(b5 d a).testBit i <;> cases h3:(a2 d l2).testBit i <;> simp_all
lemma Q3 {a b c m60:ℕ} (hsub:b|||c=c) (heq:a|||b=m60) (hle:c|||m60=m60) :
  a|||c=m60:=by
 apply Nat.eq_of_testBit_eq;intro i
 have h1:=congrArg (fun n=>n.testBit i) hsub
 have h2:=congrArg (fun n=>n.testBit i) heq
 have h3:=congrArg (fun n=>n.testBit i) hle
 simp only [Nat.testBit_lor] at h1 h2 h3 ⊢
 cases ha:a.testBit i <;> cases hb:b.testBit i <;> cases hc:c.testBit i <;> cases hm:m60.testBit i <;> simp_all
lemma t5 (w:F) (ws:List F):b7 (w::ws)=w.c+b7 ws:=rfl
lemma Hd (l1 l2:List F):b7 (l1++l2)=b7 l1+b7 l2:=by
 induction l1 with
 | nil=>simp [b7]
 | cons w ws ih=>rw [List.cons_append,t5,t5,ih,Nat.add_assoc]
lemma Q4 (l:List F):b7 l.reverse=b7 l:=by
 induction l with
 | nil=>rfl
 | cons w ws ih =>
  rw [List.reverse_cons,Hd,t5,t5,ih]
  simp [b7,Nat.add_comm]
lemma Gr (d:Bool) (l:List F):a2 d l.reverse=a2 d l:=by
 induction l with
 | nil=>rfl
 | cons w ws ih =>
  rw [List.reverse_cons,C5,d7,d7,p3,Nat.or_zero,ih,Nat.or_comm]
lemma Gq (l:List F) (h:∀ w ∈ l,w.s0|||w.s1=w.s1) :
  a2 false l|||a2 true l=a2 true l:=by
 induction l with
 | nil=>simp [a2]
 | cons w ws ih =>
  rw [d7,d7]
  have hw:=h w List.mem_cons_self
  have htl:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
  apply Nat.eq_of_testBit_eq;intro i
  have h1:=congrArg (fun n=>n.testBit i) hw
  have h2:=congrArg (fun n=>n.testBit i) htl
  simp only [b5,Nat.testBit_lor] at h1 h2 ⊢
  cases a:w.s0.testBit i <;> cases b:w.s1.testBit i <;>
   cases c:(a2 false ws).testBit i <;> cases d:(a2 true ws).testBit i <;> simp_all
lemma R2 (m60:ℕ) (l:List F) (h:∀ w ∈ l,w.s1|||m60=m60) :
  a2 true l|||m60=m60:=by
 induction l with
 | nil=>simp [a2]
 | cons w ws ih =>
  rw [d7]
  have hw:=h w List.mem_cons_self
  have htl:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
  apply Nat.eq_of_testBit_eq;intro i
  have h1:=congrArg (fun n=>n.testBit i) hw
  have h2:=congrArg (fun n=>n.testBit i) htl
  simp only [b5,Nat.testBit_lor] at h1 h2 ⊢
  cases a:w.s1.testBit i <;> cases b:(a2 true ws).testBit i <;> cases c:m60.testBit i <;> simp_all
lemma Ga (M target ngoal m60 guard binit K:ℕ) (req:List ℕ) :
  ∀ (ws:List F) (len pz s0 s1:ℕ) (acc:List F),
   m1 M target ngoal m60 guard K (i9 M req ws).1 len pz s0 s1 acc=true ->
   (ws.map F.tt).Nodup ->
   (∀ w ∈ ws,w.s0|||w.s1=w.s1/\w.s1|||m60=m60) ->
   (∀ w ∈ acc,w.s0|||w.s1=w.s1/\w.s1|||m60=m60) ->
   ∀ (sub:List F),sub.Sublist ws ->
    (∀ r ∈ req,Nat.land r M ∈ ws.map F.tt->Nat.land r M ∈ sub.map F.tt) ->
    (∀ l1 l2:List F,l1++l2=sub->(pz - b7 l1)&&&guard=guard) ->
    len=acc.length ->
    s0=a2 false acc ->
    s1=a2 true acc ->
    e2 m60 guard binit K (sub.reverse++acc)=true ->
    !a1 M target ngoal m60 guard true K 0 (pz - b7 sub) (sub.reverse++acc)=true:=by
 intro ws;induction ws with
 | nil =>
  intro len pz s0 s1 acc hall _ _ _ sub hsub _ _ hlen hs0 hs1 hok
  have hsub_nil:sub=[]:=List.sublist_nil.mp hsub
  subst hsub_nil
  simp only [i9,m1,List.reverse_nil,List.nil_append,b7,Nat.sub_zero] at hall hok ⊢
  unfold e2 at hok
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.ble_eq,Nat.beq_eq,c9] at hok
  obtain ⟨⟨⟨⟨hne,hle⟩,_⟩,hcut⟩,hdisj⟩:=hok
  have hlen0:Nat.beq len 0=false:=by
   cases h:Nat.beq len 0
   . rfl
   . have h0:acc.length=0:=hlen ▸ Nat.beq_eq.mp h
     have ha:acc=[]:=List.eq_nil_of_length_eq_zero h0
     subst ha;simp at hne
  simp only [hlen0] at hall
  cases hkp1:Nat.beq len (Nat.succ K)
  . simp only [hkp1] at hall
    have hkp1':Nat.beq acc.length (K+1)=false:=hlen ▸ hkp1
    simp only [hkp1',Bool.not_false] at hcut
    have hs1_eq:Nat.beq s1 m60=true:=Nat.beq_eq.mpr (hs1.trans hcut)
    simp only [hs1_eq] at hall
    cases hk:Nat.beq len K
    . simp only [hk] at hall;exact hall
    . simp only [hk] at hall
      have hk':acc.length=K:=hlen ▸ Nat.beq_eq.mp hk
      simp only [hk',↓reduceIte] at hdisj
      simp only [hdisj] at hall;exact hall
  . simp only [hkp1] at hall
    have hkp1':Nat.beq acc.length (K+1)=true:=hlen ▸ hkp1
    simp only [hkp1',Bool.not_true] at hcut
    have hs0_eq:Nat.beq s0 m60=true:=Nat.beq_eq.mpr (hs0.trans hcut)
    simp only [hs0_eq] at hall;exact hall
 | cons w ws ih =>
  intro len pz s0 s1 acc hall hnd hws_s hacc_s sub hsub hreq hgd hlen hs0 hs1 hok
  simp only [List.map_cons,List.nodup_cons] at hnd
  have hws_s':∀ x ∈ ws,x.s0|||x.s1=x.s1/\x.s1|||m60=m60 :=
   fun x hx=>hws_s x (List.mem_cons_of_mem _ hx)
  simp only [i9,m1] at hall
  have hsuf:=Jl M req ws
  cases hsub with
  | @cons sub _ w hsub' =>
   have hnotreq:req.any (fun q=>Nat.beq (Nat.land q M) w.tt)=false:=by
    rw [List.any_eq_false]
    intro q hq hbeq
    have heq:Nat.land q M=w.tt:=Nat.beq_eq.mp hbeq
    have hmem:w.tt ∈ sub.map F.tt:=heq ▸ hreq q hq (by rw [heq];exact List.mem_cons_self)
    exact hnd.1 ((hsub'.map F.tt).subset hmem)
   simp only [hnotreq] at hall
   have hreq':∀ r ∈ req,Nat.land r M ∈ ws.map F.tt->Nat.land r M ∈ sub.map F.tt :=
    fun r hr hmem=>hreq r hr (List.mem_cons_of_mem _ hmem)
   have hs1_full:a2 true (sub.reverse++acc)=m60:=by
    unfold e2 at hok
    simp only [Bool.and_eq_true,Nat.beq_eq] at hok
    have hcut:=hok.1.2
    cases hkp:Nat.beq (sub.reverse++acc).length (K+1)
    . simp only [hkp,Bool.not_false] at hcut;exact hcut
    . simp only [hkp,Bool.not_true] at hcut
      have hsub_le:a2 false (sub.reverse++acc)|||a2 true (sub.reverse++acc) =
        a2 true (sub.reverse++acc):=Gq _ (fun x hx=>by
       rcases List.mem_append.mp hx with hx1 | hx2
       . exact (hws_s' x (hsub'.subset (List.mem_reverse.mp hx1))).1
       . exact (hacc_s x hx2).1)
      have hle_m:a2 true (sub.reverse++acc)|||m60=m60:=R2 m60 _ (fun x hx=>by
       rcases List.mem_append.mp hx with hx1 | hx2
       . exact (hws_s' x (hsub'.subset (List.mem_reverse.mp hx1))).2
       . exact (hacc_s x hx2).2)
      have h0:0|||a2 false (sub.reverse++acc)=m60:=by rw [Nat.zero_or];exact hcut
      have:=Q3 hsub_le h0 hle_m
      rwa [Nat.zero_or] at this
   have hs1_suf:Nat.beq (Nat.lor s1 (i9 M req ws).2) m60=true:=by
    rw [Nat.beq_eq,c7,hs1,hsuf]
    have heq_or:a2 true acc|||a2 true sub=m60:=by
     rw [C5,Gr,Nat.or_comm] at hs1_full;exact hs1_full
    exact Q3 (Gs true hsub') heq_or
     (R2 m60 ws (fun x hx=>(hws_s' x hx).2))
   simp only [hs1_suf] at hall
   have hskip:m1 M target ngoal m60 guard K (i9 M req ws).1 len pz s0 s1 acc=true:=by
    cases hc:m1 M target ngoal m60 guard K (i9 M req ws).1 len pz s0 s1 acc
    . simp only [hc] at hall;exact Bool.noConfusion hall
    . rfl
   exact ih len pz s0 s1 acc hskip hnd.2 hws_s' hacc_s sub hsub' hreq' hgd hlen hs0 hs1 hok
  | @cons_cons sub _ w hsub' =>
   have hokInc :
     Bool.rec (motive:=fun _=>Bool) true
      (Bool.rec (motive:=fun _=>Bool) true
       (m1 M target ngoal m60 guard K (i9 M req ws).1 (Nat.succ len) (Nat.sub pz w.c)
        (Nat.lor s0 w.s0) (Nat.lor s1 w.s1) (w::acc))
       (Nat.beq (Nat.land (Nat.sub pz w.c) guard) guard))
      (Nat.ble (Nat.succ len) (Nat.succ K))=true:=by
    cases hr:req.any (fun q=>Nat.beq (Nat.land q M) w.tt)
    . simp only [hr] at hall
      cases hs:Nat.beq (Nat.lor s1 (i9 M req ws).2) m60
      . simp only [hs] at hall;exact hall
      . simp only [hs] at hall
        cases hrec:m1 M target ngoal m60 guard K (i9 M req ws).1 len pz s0 s1 acc
        . simp only [hrec] at hall;exact Bool.noConfusion hall
        . simp only [hrec] at hall;exact hall
    . simp only [hr] at hall;exact hall
   have hle_len:Nat.ble (Nat.succ len) (Nat.succ K)=true:=by
    unfold e2 at hok
    simp only [Bool.and_eq_true,Nat.ble_eq,List.length_append,List.length_reverse,List.length_cons] at hok
    rw [Nat.ble_eq];omega
   have hgd_w:Nat.beq (Nat.land (Nat.sub pz w.c) guard) guard=true:=by
    rw [Nat.beq_eq,c9]
    have h1:=hgd [w] sub rfl
    have hsc:b7 [w]=w.c:=by rw [t5];simp [b7]
    rw [hsc] at h1;exact h1
   simp only [hle_len,hgd_w] at hokInc
   have hreq':∀ r ∈ req,Nat.land r M ∈ ws.map F.tt->Nat.land r M ∈ sub.map F.tt:=by
    intro r hr hmem
    have hne:Nat.land r M≠w.tt:=fun he=>hnd.1 (he ▸ hmem)
    have hm:=hreq r hr (List.mem_cons_of_mem _ hmem)
    simp only [List.map_cons,List.mem_cons] at hm
    exact hm.resolve_left hne
   have hgd':∀ l1 l2:List F,l1++l2=sub->((Nat.sub pz w.c) - b7 l1)&&&guard=guard:=by
    intro l1 l2 hl12
    have h1:=hgd (w::l1) l2 (by rw [List.cons_append,hl12])
    rw [t5] at h1
    change (pz - w.c - b7 l1)&&&guard=guard
    rwa [Nat.sub_sub]
   have hacc_s':∀ x ∈ w::acc,x.s0|||x.s1=x.s1/\x.s1|||m60=m60:=by
    intro x hx;rcases List.mem_cons.mp hx with heq | hx'
    . rw [heq];exact hws_s w List.mem_cons_self
    . exact hacc_s x hx'
   have heq_list:(w::sub).reverse++acc=sub.reverse++(w::acc):=by
    rw [List.reverse_cons,List.append_assoc];rfl
   have hok':e2 m60 guard binit K (sub.reverse++(w::acc))=true:=heq_list ▸ hok
   have hgoal:=ih (Nat.succ len) (Nat.sub pz w.c) (Nat.lor s0 w.s0) (Nat.lor s1 w.s1) (w::acc)
    hokInc hnd.2 hws_s' hacc_s' sub hsub' hreq' hgd'
    (by simp [hlen])
    (by rw [d7,c7,hs0,Nat.or_comm];rfl)
    (by rw [d7,c7,hs1,Nat.or_comm];rfl)
    hok'
   rw [heq_list,t5,← Nat.sub_sub]
   exact hgoal
lemma Hv {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:F}
  (hwf:b3 M pairs lanes w) :
  w.s0|||w.s1=w.s1/\w.s1|||(2^pairs.length - 1)=2^pairs.length - 1:=by
 constructor
 . rw [hwf.hs0];apply Nat.eq_of_testBit_eq;intro i
   simp only [Nat.testBit_lor,Nat.testBit_land]
   cases w.lo.testBit i <;> cases w.s1.testBit i <;> rfl
 . rw [hwf.hs1,hwf.hlo,hwf.hhi];apply Nat.eq_of_testBit_eq;intro i
   simp only [Nat.testBit_lor,Nat.testBit_xor,k3,k0,Nat.testBit_two_pow_sub_one]
   by_cases hi:i < pairs.length <;> simp [hi]
lemma Ft {K:ℕ} {lanes:List (ℕ×ℕ)} {M:ℕ} {pairs:List (ℕ×ℕ)}
  {l1 l2:List F} (hK:K ≤ 18)
  (hLb:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 13+K)
  (hwf:∀ w ∈ l1++l2,b3 M pairs lanes w)
  (hlen:(l1++l2).length ≤ K+1)
  (hgd:(f9 K lanes - b7 (l1++l2))&&&e6 lanes.length=e6 lanes.length) :
  (f9 K lanes - b7 l1)&&&e6 lanes.length=e6 lanes.length:=by
 have hbi:=H9 K lanes (by omega)
  (fun p hp=>⟨(hLb p hp).1,by have:=(hLb p hp).2;omega⟩)
 have hlen1:l1.length ≤ K+1:=by simp at hlen;omega
 have hsc_all:=z4 hwf (by omega)
 have hsc1:=z4 (fun w hw=>hwf w (List.mem_append_left _ hw)) (by omega)
 have hsc2:=z4 (fun w hw=>hwf w (List.mem_append_right _ hw)) (by simp at hlen;omega)
 have hsub_all:=f8 lanes.length (f9 K lanes) (b7 (l1++l2)) hbi.1 hsc_all.1
  (fun idx hidx=>by
   have hmem:lanes.getD idx (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
   have:=hLb _ hmem
   rw [hbi.2 idx hidx,(hsc_all.2 idx hidx).1];have:=(hsc_all.2 idx hidx).2;omega)
 have hsub1:=f8 lanes.length (f9 K lanes) (b7 l1) hbi.1 hsc1.1
  (fun idx hidx=>by
   have hmem:lanes.getD idx (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx];exact List.getElem_mem hidx
   have:=hLb _ hmem
   rw [hbi.2 idx hidx,(hsc1.2 idx hidx).1];have:=(hsc1.2 idx hidx).2;omega)
 have hsum_le:∀ idx < lanes.length,c3 l1 idx ≤ c3 (l1++l2) idx:=by
  intro idx _
  simp only [c3,List.map_append,List.sum_append];omega
 rw [o4 lanes.length _ hsub1.1]
 rw [o4 lanes.length _ hsub_all.1] at hgd
 intro idx hidx
 have hall:=hgd idx hidx
 rw [hsub_all.2 idx hidx,hbi.2 idx hidx,(hsc_all.2 idx hidx).1] at hall
 rw [hsub1.2 idx hidx,hbi.2 idx hidx,(hsc1.2 idx hidx).1]
 have:=hsum_le idx hidx
 omega
end CircPNB
theorem t0 (req:List ℕ) {M K:ℕ} {A:List ℕ}
  (h:G M A K):X M A K req:=by
 intro zs S hle hS _ hpor
 exact h (I5 (x9 (O5 (m8 hpor)) hS) hle)
theorem Fn {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List F} {A:List ℕ}
  (hchkA:i6 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hOne:(if e2 m60 guard binit K inpw then
        !a1 M target ngoal m60 guard true K 0 (Nat.sub binit (b7 inpw)) inpw
       else true)=true) :
  X M A K A:=by
 apply C0 hchkA hL
 rw [List.all_eq_true];intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hnd:(inpw.map F.tt).Nodup:=by
  unfold i6 at hchkA;simp only [Bool.and_eq_true,decide_eq_true_eq] at hchkA;exact hchkA.1.1.1.2
 have hsubA:∀ w ∈ inpw,w.tt ∈ A.map (fun x=>Nat.land x M):=by
  unfold i6 at hchkA;simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hchkA;exact hchkA.2
 have hreq':∀ r ∈ A,Nat.land r M ∈ l.map F.tt:=by
  simp only [f7,List.all_eq_true,List.contains_iff_mem] at hreq;exact hreq
 have hcov:∀ w ∈ inpw,w.tt ∈ l.map F.tt:=fun w hw=>by
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp (hsubA w hw);exact heq ▸ hreq' r hr
 have hleq:l=inpw:=O7 hsub hnd hcov
 subst hleq;simpa [hok] using hOne
theorem Fd {M target ngoal m60 guard binit k:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List F} {A:List ℕ}
  (hchk:i6 M target ngoal m60 guard binit (k+3) lanes inpw A=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (h1:!d8 target inpw=true)
  (h2:(e0 M m60 guard (k+2) ⟨true,0,Nat.sub binit (b7 inpw),inpw⟩).all
   (fun s=>!a1 M target ngoal m60 guard s.nb (k+2) s.ls s.pz s.ws)=true) :
  X M A (k+3) A:=by
 apply Fn hchk hL
 split_ifs
 . exact Ip M target ngoal m60 guard k _ h1 h2
 . rfl
abbrev a4 (am:ℕ) {M k:ℕ} (h:G M H k):G M (B am) k :=
 Fk am (P5 h)
def o9 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List F :=
 let raw:=(A.map (fun x=>Nat.land x M)).filter (fun y=>!Nat.beq y 0&&!Nat.beq y M)
 let dd:=k6 raw []
 Bool.rec (motive:=fun _=>List F)
  (let ones:=u3 M target
   let zeros:=t8 M target
   let n1:=ones.length
   let n0:=zeros.length
   let full0:=Nat.sub (Nat.shiftLeft 1 n0) 1
   dd.map (S5 ones zeros n1 n0 full0 lanes))
  (let pairs:=f4 M target (List.range b8)
   dd.map (r9 pairs lanes))
  (v0 M)
def Y (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let np:=Bool.rec (motive:=fun _=>ℕ)
  (Nat.mul (u3 M target).length (t8 M target).length)
  (f4 M target (List.range b8)).length
  (v0 M)
 Nat.beq (Nat.land M c5) M &&
 Nat.beq target (Nat.land d5 M)&&!Nat.beq target 0&&!Nat.beq target M &&
 Nat.beq ngoal (Nat.xor M target) &&
 Nat.beq m60 (Nat.sub (Nat.shiftLeft 1 np) 1) &&
 Nat.beq guard (e6 lanes.length) &&
 Nat.beq binit (f9 K lanes) &&
 Nat.ble K 18 &&
 lanes.all (fun p=>Nat.beq (Nat.land p.1 M) p.1 &&
  !Nat.beq (Nat.land d5 p.1) 0&&!Nat.beq (Nat.land d5 p.1) p.1 &&
  Nat.ble 1 p.2&&Nat.ble p.2 (13+K))
lemma x6 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) :
  Y M target ngoal m60 guard binit K lanes =
  n6 M target ngoal m60 guard binit K lanes:=by
 unfold Y n6
 have hnp:(Bool.rec (motive:=fun _=>ℕ)
   (Nat.mul (u3 M target).length (t8 M target).length)
   (f4 M target (List.range b8)).length
   (v0 M))=(f4 M target (List.range b8)).length:=by
  unfold f4
  cases hu:v0 M
  . simp only [Bool.false_eq_true,↓reduceIte]
    unfold m5 u3 t8
    rw [List.length_flatMap]
    have hmap:(((List.range b8).filter fun b=>M.testBit b&&target.testBit b).map
      fun p=>(((List.range b8).filter fun b=>M.testBit b&&!target.testBit b).map
      fun q=>(p,q)).length) =
      List.replicate ((List.range b8).filter fun b=>M.testBit b&&target.testBit b).length
       ((List.range b8).filter fun b=>M.testBit b&&!target.testBit b).length:=by
     apply List.ext_getElem <;> simp
    rw [hmap,List.sum_replicate];rfl
  . rfl
 simp only [hnp,w4,Nat.one_mul];rfl
theorem y0 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  o9 M target lanes A=d9 M target lanes A:=by
 unfold o9 d9
 cases hu:v0 M
 . dsimp only
   apply List.map_congr_left
   intro w _
   have h1:=Lg (u3 M target) (t8 M target) w
   have h2:=Lf (u3 M target) (t8 M target) w
   simp only [S5,r9,f4,hu,Bool.false_eq_true,↓reduceIte,m5,e4,f0]
   unfold u3 t8 at h1 h2 ⊢
   rw [h1,h2]
 . rfl
abbrev K1 (M t m60 gd bi K:ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):List d4 :=
 ((m4 M [] (o9 M t L A)).filter (e2 m60 gd bi K)).map (fun l=>⟨true,0,Nat.sub bi (b7 l),l⟩)
abbrev K4 (M t m60 gd bi K:ℕ) (L:List (ℕ×ℕ)) (A req:List ℕ):List d4 :=
 ((m4 M req (o9 M t L A)).filter (fun l=>f7 M req l&&e2 m60 gd bi K l)).map (fun l=>⟨true,0,Nat.sub bi (b7 l),l⟩)
abbrev a5 (M t ng m60 gd bi K:ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 let wis:=(i9 M [] (o9 M t L A).reverse).1
 m1 M t ng m60 gd K wis 0 bi 0 0 []
abbrev n7 (M t ng m60 gd bi K:ℕ) (L:List (ℕ×ℕ)) (A req:List ℕ):Bool :=
 let inpw:=o9 M t L A
 if req.all (fun r=>(inpw.map F.tt).contains (Nat.land r M)) then
  let wis:=(i9 M req inpw.reverse).1
  m1 M t ng m60 gd K wis 0 bi 0 0 []
 else true
abbrev b4 (M t ng m60 gd bi K:ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 let inpw:=o9 M t L A
 if e2 m60 gd bi K inpw then !a1 M t ng m60 gd true K 0 (Nat.sub bi (b7 inpw)) inpw else true
theorem t1 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hRoots:n7 M target ngoal m60 guard binit K lanes A req=true) :
  X M A K req:=by
 have hchkS:n6 M target ngoal m60 guard binit K lanes=true :=
  (x6 M target ngoal m60 guard binit K lanes).symm ▸ hchk
 have hchkA:=C2 (A:=A) hchkS
 apply C0 hchkA hL
 rw [List.all_eq_true]
 intro s hs
 obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
 rw [List.mem_filter,List.mem_sublists,Bool.and_eq_true] at hl
 obtain ⟨hsub,hreq,hok⟩:=hl
 have hchkA':=hchkA
 unfold i6 at hchkA'
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,c9,n2,
  decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchkA'
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK18⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA'
 have hreq_all:req.all (fun r=>((d9 M target lanes A).map F.tt).contains (Nat.land r M))=true:=by
  rw [List.all_eq_true]
  intro r hr
  rw [List.contains_iff_mem]
  simp only [f7,List.all_eq_true,List.contains_iff_mem] at hreq
  exact (hsub.map F.tt).subset (hreq r hr)
 unfold n7 at hRoots
 simp only [y0,hreq_all,↓reduceIte] at hRoots
 have hsub_rev:l.reverse.Sublist (d9 M target lanes A).reverse:=List.reverse_sublist.mpr hsub
 have hnd_rev:((d9 M target lanes A).reverse.map F.tt).Nodup:=by
  rw [List.map_reverse];exact List.nodup_reverse.mpr hnd_inpw
 have hws_s:∀ w ∈ (d9 M target lanes A).reverse,w.s0|||w.s1=w.s1/\w.s1|||m60=m60:=by
  intro w hw
  rw [hm60]
  exact Hv (C7 (hwf_inpw w (List.mem_reverse.mp hw)))
 have hreq_rev:∀ r ∈ req,Nat.land r M ∈ (d9 M target lanes A).reverse.map F.tt ->
   Nat.land r M ∈ l.reverse.map F.tt:=by
  intro r hr _
  simp only [f7,List.all_eq_true,List.contains_iff_mem] at hreq
  rw [List.map_reverse,List.mem_reverse];exact hreq r hr
 have hgd_rev:∀ l1 l2:List F,l1++l2=l.reverse->(binit - b7 l1)&&&guard=guard:=by
  intro l1 l2 hl12
  have hok':=hok
  unfold e2 at hok'
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,c9] at hok'
  rw [hbinit,hguard]
  apply Ft hK18 (fun p hp=>⟨(hL_chk p hp).1.2,(hL_chk p hp).2⟩)
   (M:=M) (pairs:=f4 M target (List.range b8))
  . intro w hw
    rw [hl12] at hw
    exact C7 (hwf_inpw w (hsub.subset (List.mem_reverse.mp hw)))
  . rw [hl12,List.length_reverse];exact hok'.1.1.1.2
  . rw [hl12,Q4,← hbinit,← hguard];exact hok'.1.1.2
 have hres:=Ga M target ngoal m60 guard binit K req
  (d9 M target lanes A).reverse 0 binit 0 0 [] hRoots hnd_rev hws_s (fun _ h=>nomatch h)
  l.reverse hsub_rev hreq_rev hgd_rev rfl rfl rfl (by simpa using hok)
 simpa [Q4] using hres
theorem a7 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hRoots:a5 M target ngoal m60 guard binit K lanes A=true) :
  G M A K:=by
 refine u7 (t1 (req:=[]) hchk hL ?_)
 unfold n7;simpa [a5] using hRoots
theorem b6 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hOne:b4 M target ngoal m60 guard binit K lanes A=true) :
  X M A K A:=by
 apply Fs ((x6 M target ngoal m60 guard binit K lanes).symm ▸ hchk) hL
 simpa only [b4,y0] using hOne
theorem Fv {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hRoots:(K1 M target m60 guard binit K lanes A).all
   (fun s=>!a1 M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  G M A K:=by
 apply Gt ((x6 M target ngoal m60 guard binit K lanes).symm ▸ hchk) hL
 simpa only [K1,y0] using hRoots
theorem Fo {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  {A req:List ℕ}
  (hchk:Y M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,G p.1 A (p.2 - 1))
  (hRoots:(K4 M target m60 guard binit K lanes A req).all
   (fun s=>!a1 M target ngoal m60 guard s.nb K s.ls s.pz s.ws)=true) :
  X M A K req:=by
 apply P2 ((x6 M target ngoal m60 guard binit K lanes).symm ▸ hchk) hL
 simpa only [K4,y0] using hRoots
def Zz:F:=⟨23,273804165375,0x11118c4004440163,273804165276,0x11118c7fc444019c,0x1041001000001000,0,0x1041001000001000⟩
def aA:F:=⟨1472,0x7fc000007f00,0x2626000648083604,0x7fc000004900,0x26267fc648084904,0x40000000000040040,0,0x40000000000040040⟩
def aB:F:=⟨94208,0xff8000003f8000,0x800309880b18808,0xff8000000e0000,0x8ffb098808e0808,4399137030145,0,4399137030145⟩
def aC:F:=⟨6029312,0x3f0000003fc00000,0xc8432133024090,0x3f0000000cc00000,0x3fc843210cc24090,0,0,0⟩
def aD:F:=⟨266305,0xf0003c003c00f00,0x1010940880d08921,0xf0003c003000600,0x1f1097c883108621,0x1000040000000000,0,0x1000040000000000⟩
def aE:F:=⟨532610,7516192799,0x2a6a61b21121121c,7516192771,0x2a6a61b3d1211203,0x40000001040000000,0,0x40000001040000000⟩
def aF:F:=⟨1065220,0xffc3e0003f0e0,0x80020122024080,0xffc3e0001b060,0x8ffe3f2201b060,0x40000001000000,0,0x40000001000000⟩
def aG:F:=⟨4260880,0x30f000003c3c0000,0x50508444c0c2442,0x30f0000030300000,0x35f5084470302442,281474976972800,0,281474976972800⟩
def aH:F:=⟨63,0xfffffffffffffff,0x7000070000700007000070000700007000070000700007000070000700007000070000700007,0xffff8ffff8ffff8,0x7000070000700007000070000700007000070000700007000070000700007ffff8ffff8ffff8,0x40000001000000040040040000001,0,0x40000001000000040040040000001⟩
def aI:F:=⟨4032,0xfffffffffffffff000000000000000,0x38000380003800038000380003800038000380003800038000380003800038000380003800038,0xfffc7fffc7fffc7000000000000000,0x38000380003800038000380003800038000380003800038fffc7fffc7fffc7000380003800038,0x1000040000040000000001040,0,0x1000040000040000000001040⟩
def Xo:F:=⟨258048,0xffffffffff000000000000000000000000000000,0x3c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0003c0,0xffc3fffc3f000000000000000000000000000000,0x3c0003c0003c0003c0003c0003c0003c0003c0ffc3fffc3f003c0003c0003c0003c0003c0003c0,0x41041041001041041,0,0x41041041001041041⟩
def Xp:F:=⟨16515072,0xfffffffffffffff0000000000000000000000000000000000000000,0x1c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c0001c00,0xfe3fffe3fffe3ff0000000000000000000000000000000000000000,0x1c0001c0001c0001c0001c00fe3fffe3fffe3ff01c0001c0001c0001c0001c0001c0001c0001c00,0x40000001000000040041040001,0,0x40000001000000040041040001⟩
def Xq:F:=⟨1056964608,0xffffffffff0000000000000000000000000000000000000000000000000000000,0x1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e000,0xe1fffe1fff0000000000000000000000000000000000000000000000000000000,0x1e0001e0001e000e1fffe1fff1e0001e0001e0001e0001e0001e0001e0001e0001e0001e0001e000,0x41001001000000000,0,0x41001001000000000⟩
def Xr:F:=⟨67645734912,0xfffffffffffffff00000000000000000000000000000000000000000000000000000000000000000,0xe0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000,0x1ffff1ffff1ffff00000000000000000000000000000000000000000000000000000000000000000,0x1ffff1ffff1ffffe0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000e0000,0x1000040000000000000000041040,0,0x1000040000000000000000041040⟩
def Xs:F:=⟨1090785345,0xfffff0000000000fffff00000000000000000000fffff000000000000000,0x20041200412004120041200412004120041200412004120041200412004120041200412004120041,0xdffbe0000000000dffbe00000000000000000000dffbe000000000000000,0x20041200412004120041dffbe2004120041dffbe20041200412004120041dffbe200412004120041,0x41041000001000000000000000,0,0x41041000001000000000000000⟩
def Xt:F:=⟨2181570690,0xffffffffff0000000000000000000000000000000000000000000000000000000fffff,0x488004880048800488004880048800488004880048800488004880048800488004880048800488,0xffb77ffb770000000000000000000000000000000000000000000000000000000ffb77,0x48800488ffb77ffb770048800488004880048800488004880048800488004880048800488ffb77,0x41000000041040000000001000000,0,0x41000000041040000000001000000⟩
def Xu:F:=⟨4363141380,0xfffff00000fffff0000000000fffff00000,0x42800428004280042800428004280042800428004280042800428004280042800428004280042800,0xbd7ff00000bd7ff0000000000bd7ff00000,0x428004280042800428004280042800428004280042800bd7ff42800bd7ff4280042800bd7ff42800,0x40041000040041,0,0x40041000040041⟩
def Xv:F:=⟨8726282760,0xfffff0000000000000000000000000000000000000000000000000000000fffff0000000000,0x5110051100511005110051100511005110051100511005110051100511005110051100511005110,0xfaeef0000000000000000000000000000000000000000000000000000000faeef0000000000,0x5110faeef0511005110051100511005110051100511005110051100511005110faeef0511005110,0x41041000001001041040001000,0,0x41041000001001041040001000⟩
def Xw:F:=⟨17452565520,0xfffff0000000000000000000000000fffff00000fffff00000000000000000000000000000000000,0x8022080220802208022080220802208022080220802208022080220802208022080220802208022,0xf7fdd0000000000000000000000000f7fdd00000f7fdd00000000000000000000000000000000000,0xf7fdd0802208022080220802208022f7fdd08022f7fdd08022080220802208022080220802208022,0x41000041041001,0,0x41000041041001⟩
def Xx:F:=⟨34905131040,0xfffff00000000000000000000fffff0000000000000000000000000,0x90204902049020490204902049020490204902049020490204902049020490204902049020490204,0x6fdfb000000000000000000006fdfb0000000000000000000000000,0x90204902049020490204902046fdfb902049020490204902046fdfb9020490204902049020490204,0x41000000041040001001041000040,0,0x41000000041040001001041000040⟩
def Xy:F:=⟨23,1048575,0xc0300c0300c0300c0300c03,1045500,0xc0300c0300c0300c03ff3fc,0x40000040000040000000000040,0,0x40000040000040000000000040⟩
def Xz:F:=⟨1472,0xfffff00000,0x300c0300c0300c0300c0300c,0xfcff300000,0x300c0300c0300cfcff30300c,0x1001001000040041,0,0x1001001000040041⟩
def Ya:F:=⟨94208,0xfffff0000000000,0xc0300c0300c0300c0300c030,0xf3fcf0000000000,0xc0300c030f3fcf0c0300c030,0x1040041040001001000,0,0x1040041040001001000⟩
def Yb:F:=⟨6029312,0xfffff000000000000000,0x300c0300c0300c0300c0300c0,0xcff3f000000000000000,0x300c0cff3f300c0300c0300c0,0x1001041040000000000000,0,0x1001041040000000000000⟩
def Yc:F:=⟨385875968,0xfffff00000000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff00000000000000000000,0x3fcffc0300c0300c0300c0300,1090785280,0,1090785280⟩
def Yd:F:=⟨17043521,0x3ff003ff00000003ff00000,0x441104411044110441104411,0x3ee003ee00000003ee00000,0x47ee047ee04411047ee04411,0x1000040041000000000001000,0,0x1000040041000000000001000⟩
def Ye:F:=⟨68174084,0x3ffffc00ffc00,0x6018060180601806018060180,703274051828736,0x60180601806027f9fd809fd80,0x40040001000001000000000000,0,0x40040001000001000000000000⟩
def Yf:F:=⟨272696336,0xffc00ffc000000000000,0x82a0a82a0a82a0a82a0a82a0a,0x7d4007d4000000000000,0x82a0a7d60a7d60a82a0a82a0a,0x1041041000001040041,0,0x1041041000001040041⟩
abbrev Ez:List (ℕ×ℕ):=[]
abbrev B9:List (ℕ×ℕ):=[]
abbrev Fa:List (ℕ×ℕ):=[(5506389,6),(1835463,6),(5768598,6),(4981971,6)]
abbrev Dj:List (ℕ×ℕ):=[(1863687,6),(374865942,6),(119304192,6),(318844947,6),(352407573,6),(357826581,6),(374956032,6),(5058579,6),(391905303,8),(391999488,8),(119304199,8),(323825683,8),(357912597,8),(374956054,8),(385970199,8),(6123543,8)]
abbrev Dk:List (ℕ×ℕ):=[]
abbrev Dl:List (ℕ×ℕ):=[(5592384,6)]
abbrev Dm:List (ℕ×ℕ):=[(323825683,8),(460062747,8),(436314138,6),(6656025,6)]
abbrev Dn:List (ℕ×ℕ):=[(851971200,6),(637692288,6),(374956032,6),(886263040,7),(647498112,6),(369190272,6),(852172800,6),(14380416,7)]
abbrev Do:List (ℕ×ℕ):=[]
abbrev Dp:List (ℕ×ℕ):=[(352407573,6),(218157069,6),(218104653,6),(352408896,6),(469876764,5)]
abbrev Dq:List (ℕ×ℕ):=[]
abbrev Dr:List (ℕ×ℕ):=[]
abbrev Ds:List (ℕ×ℕ):=[]
abbrev Dt:List (ℕ×ℕ):=[]
abbrev Du:List (ℕ×ℕ):=[(1311045,5),(455,5)]
abbrev Dv:List (ℕ×ℕ):=[(4719762,5)]
abbrev Dw:List (ℕ×ℕ):=[(5506389,6),(5058579,6),(4981971,6),(79059,6),(87360,5),(5591040,5),(1863680,5),(455,5),(4527168,5),(1835463,7),(1863687,7),(1331520,5),(1311045,5)]
abbrev Dx:List (ℕ×ℕ):=[(455,5),(184549387,5),(117440519,5),(83886405,5),(50331843,5),(845,5),(184550091,7),(218104653,7)]
abbrev Dy:List (ℕ×ℕ):=[(119275975,9)]
abbrev Dz:List (ℕ×ℕ):=[]
abbrev Ea:List (ℕ×ℕ):=[(2275,4)]
abbrev Eb:List (ℕ×ℕ):=[(402751512,5),(285282321,5),(318844947,7),(436314138,7),(453095424,5),(110619,5)]
abbrev Z1:List (ℕ×ℕ):=[(20401173715,9)]
abbrev Z2:List (ℕ×ℕ):=[(1835463,7),(455,5),(1311045,5),(50331843,5),(83886405,5),(117440519,5),(51118083,5),(119275527,7)]
abbrev Z3:List (ℕ×ℕ):=[(4981971,7),(357826581,7),(119275975,9)]
abbrev Z4:List (ℕ×ℕ):=[(117440519,5),(385970199,8),(79059,6),(318844947,6),(352407573,6),(455,5),(50331843,5),(83886405,5),(74898,5),(90134,5)]
abbrev Z5:List (ℕ×ℕ):=[(4981971,7),(4719762,5),(74898,5),(12483,5),(798723,5),(5058579,7)]
abbrev Z6:List (ℕ×ℕ):=[(455,5),(90134,5),(1835463,7),(5857302,7),(5059795,9)]
abbrev Z7:List (ℕ×ℕ):=[(6030807,8),(6123543,8),(6124992,7),(1863687,6),(4981971,6),(5506389,6),(5592384,6),(5768598,6),(1864128,5),(5059776,5),(5858688,5),(5591061,6)]
def On:List F:=[Zz,aA,aB,aC,aD,aE,aF,aG]
abbrev Bw:List d4:=K4 6125015 4538694 0x3fffffffffffffff 2398662340505216616480 2624708152305673709665 9 Z7 H [63,258048,16515072,1090785345,2181570690,4363141380,17452565520]
abbrev A7:List d4:=[253,255].map (fun m=>let l:=E8 On m;⟨true,0,Nat.sub 2624708152305673709665 (b7 l),l⟩)
abbrev i4 (k:ℕ) (s:d4):Bool:=!a1 6125015 4538694 1586321 0x3fffffffffffffff 2398662340505216616480 s.nb k s.ls s.pz s.ws
abbrev j7:List d4:=A7.flatMap (e0 6125015 0x3fffffffffffffff 2398662340505216616480 8)
abbrev Z8:List (ℕ×ℕ):=[(374956054,8),(374865942,6),(374956032,6),(637692288,6),(647495718,6),(851971200,6),(647498150,8),(886263040,7),(920128950,9),(920346678,9),(920350080,9),(906194358,9),(14380470,10)]
abbrev Z9:List (ℕ×ℕ):=[(184550091,7)]
abbrev Aa:List (ℕ×ℕ):=[]
abbrev Ab:List (ℕ×ℕ):=[(218104653,7),(83886405,5),(845,5),(5452595205,5),(21810380820,5),(30064771100,5),(27262976025,6),(486541149,8),(31138514781,8),(150995529,5)]
abbrev Ac:List (ℕ×ℕ):=[(7722845,10),(494260253,10)]
abbrev Ad:List (ℕ×ℕ):=[(6657625,9),(426086425,9)]
abbrev Ae:List (ℕ×ℕ):=[(251659215,9),(671091240,5),(2470,5),(687868521,7)]
abbrev Af:List (ℕ×ℕ):=[(357913941,10)]
abbrev Ag:List (ℕ×ℕ):=[(357913920,9),(486658077,9)]
abbrev Ah:List (ℕ×ℕ):=[(184550091,6),(184594443,5)]
abbrev Ai:List (ℕ×ℕ):=[(218157069,6),(119304199,8),(3407885,4),(187432971,6),(3461133,6),(187478027,7)]
abbrev Aj:List (ℕ×ℕ):=[(352408896,6),(218157069,6),(352407573,6),(357826581,6),(486659933,9),(357912597,8),(357912576,6),(425984025,6),(7722845,10),(494143325,9)]
abbrev Lz:List (ℕ×ℕ):=[(46892321472,8),(460062747,8),(664535079,8),(721423083,8),(14176748365,8),(7633662400,8),(20406076627,8),(55616474304,8),(7518028231,8),(46903590912,8),(57996217782,10),(31146116957,10),(31625172829,11),(31632773149,11),(58902408576,11),(920350134,11),(58902405174,11),(58888252854,11),(494262109,11),(31632774976,11)]
def G0:List F:=[aH,aI,Xo,Xp,Xq,Xr,Xs,Xt,Xu,Xv,Xw,Xx]
abbrev a6:List d4:=e0 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 13 ⟨true,0,Nat.sub 738459997658286671052469412518586790 (b7 G0),G0⟩
abbrev y9:List d4:=(a6.take 1).flatMap (e0 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 12)
abbrev J0:List d4:=((a6.drop 1).take 1).flatMap (e0 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 12)
abbrev z3:List d4:=((a6.drop 8).take 1).flatMap (e0 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 12)
abbrev J1:List d4:=((a6.drop 9).take 1).flatMap (e0 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 12)
abbrev J2:List d4:=((a6.drop 16).take 1).flatMap (e0 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 12)
abbrev y5:List d4:=((a6.drop 24).take 1).flatMap (e0 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 12)
abbrev I6:List d4:=((a6.drop 25).take 1).flatMap (e0 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 12)
abbrev y6:List d4:=((a6.drop 32).take 1).flatMap (e0 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 12)
abbrev y7:List d4:=((a6.drop 33).take 1).flatMap (e0 68719476735 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 12)
abbrev Ak:List (ℕ×ℕ):=[(664535079,8),(647495718,6),(83886405,5),(100663686,5),(117440519,5),(117440960,5),(579340416,5),(587204800,5),(596377600,5),(647498112,7)]
abbrev V3:List (ℕ×ℕ):=[(31632774976,11),(31146116957,10),(57996217782,10),(494260253,10),(391999511,10),(58902408576,11),(58888252854,11),(31625172829,11),(55629843648,10)]
abbrev W7:List (ℕ×ℕ):=[(58902408576,11),(920350134,11),(31625172829,11),(31632773149,11),(31632774976,11),(58888252854,11),(58902405174,11),(6125015,10),(16357786575,10)]
abbrev Al:List (ℕ×ℕ):=[(218157069,6)]
abbrev Am:List (ℕ×ℕ):=[(4981971,7),(715,4),(6555225,7)]
abbrev An:List (ℕ×ℕ):=[(715,4)]
abbrev Ao:List (ℕ×ℕ):=[(4981971,6),(715,4),(6815770,4),(2883595,4),(6555225,6)]
abbrev Ap:List (ℕ×ℕ):=[(3407885,4),(3461133,6),(218157069,6),(681574440,5),(613416996,5),(153354249,5),(151031817,5),(85196805,5),(10649640,5),(2396169,5),(630456357,7),(698613801,7),(9699365,4),(755159085,7),(11714604,6),(766771245,8),(9584676,4),(754974765,5),(11980845,7),(83906565,4)]
abbrev W0:List (ℕ×ℕ):=[(31632773149,11),(31146116957,10),(6657625,9),(44722028544,7),(687868521,7),(47256357632,9),(64440241980,10),(62159588985,10)]
abbrev U6:List (ℕ×ℕ):=[(64440241980,10),(57996217782,10),(704645802,7),(45812809728,7),(53687299250,9),(47256354860,9),(50175937408,10),(988286650,10)]
abbrev Y5:List (ℕ×ℕ):=[(14380470,10),(7722845,10),(31625172829,11),(31632773149,11),(453095451,9),(58902408576,11),(16357847040,9),(855850176,9),(664694784,9)]
abbrev Aq:List (ℕ×ℕ):=[(4719762,5),(374865942,6),(5768598,6),(340787220,5)]
abbrev Ar:List (ℕ×ℕ):=[(74898,5),(90134,5),(4719762,5),(5857302,7),(4792338,5),(5324820,5),(374867350,8),(369100182,5)]
abbrev Y7:List (ℕ×ℕ):=[(6125015,10),(64440241980,10),(31625054045,10),(766955565,10),(426086425,9),(988286650,10),(40812308902,10)]
abbrev Y6:List (ℕ×ℕ):=[(920350134,11),(31625172829,11),(57996217782,10),(54526160000,9),(7635497408,10),(7518056903,10),(62159588985,10)]
abbrev Y4:List (ℕ×ℕ):=[(31632773149,11),(31632774976,11),(57996217782,10),(647651366,9),(60144455224,10),(323826899,10),(49085153325,10)]
abbrev Y2:List (ℕ×ℕ):=[(31632773149,11),(58902408576,11),(31146116957,10),(14176801600,9),(53700406450,10),(20719940819,10),(50175937408,10)]
abbrev Y3:List (ℕ×ℕ):=[(494262109,11),(664537575,10),(58902405174,11),(58888252854,11),(31632774976,11),(31625052189,9),(647653760,9),(852176000,9),(27263078425,9),(14176800781,9)]
abbrev Y1:List (ℕ×ℕ):=[(31146116957,10),(391906775,10),(16357848000,10),(460173339,10)]
abbrev X4:List (ℕ×ℕ):=[(57996217782,10),(7633633735,9),(55616683200,10),(664694823,10)]
abbrev As:List (ℕ×ℕ):=[(687868521,7),(218104653,7),(698613801,7),(630456357,7),(11537196,7),(3408717,7)]
abbrev At:List (ℕ×ℕ):=[(2470,5),(630456357,7),(119275975,9),(8915106,5),(9963942,7),(587204835,6)]
abbrev Au:List (ℕ×ℕ):=[(436314138,6),(318844947,6),(4792338,5),(184549387,5),(426086425,9),(5058579,7),(187432971,7)]
abbrev Av:List (ℕ×ℕ):=[(664535079,8),(596377600,5),(13107250,5),(9175075,5),(3250,5),(587204835,7),(851971200,7),(13110450,7),(920128896,9),(654313959,9),(391906775,10),(869010675,10),(664537575,10),(920128950,10)]
abbrev Y0:List (ℕ×ℕ):=[(33806092255,12)]
abbrev X9:List (ℕ×ℕ):=[(33806092255,12)]
abbrev Aw:List (ℕ×ℕ):=[]
abbrev Ax:List (ℕ×ℕ):=[]
abbrev Ay:List (ℕ×ℕ):=[(104025,8)]
abbrev Az:List (ℕ×ℕ):=[(184549387,5),(425984025,7)]
abbrev Ba:List (ℕ×ℕ):=[(30534533148,6)]
abbrev Bb:List (ℕ×ℕ):=[(6657625,9),(3461133,6),(99864,5),(7456512,6),(120669,9),(7720989,9),(7722816,9)]
abbrev X8:List (ℕ×ℕ):=[(24696157655,11)]
abbrev Bc:List (ℕ×ℕ):=[]
abbrev Bd:List (ℕ×ℕ):=[]
abbrev Be:List (ℕ×ℕ):=[(5324820,5),(340787220,5),(5591061,7),(357912576,7)]
abbrev Bf:List (ℕ×ℕ):=[(340787220,5),(340788480,5),(5506368,5),(5244180,5)]
abbrev Bg:List (ℕ×ℕ):=[(5324820,5),(5592384,8),(357912597,9),(357827925,9)]
abbrev X7:List (ℕ×ℕ):=[(22554170709,11)]
abbrev X6:List (ℕ×ℕ):=[(33806092255,12)]
abbrev X5:List (ℕ×ℕ):=[(33806092255,12)]
abbrev X3:List (ℕ×ℕ):=[(937168375,12)]
abbrev X2:List (ℕ×ℕ):=[(937168375,12)]
abbrev X1:List (ℕ×ℕ):=[(6125015,11)]
abbrev X0:List (ℕ×ℕ):=[(937168375,12)]
abbrev W9:List (ℕ×ℕ):=[(937168375,12)]
abbrev W8:List (ℕ×ℕ):=[(23628178838,11)]
abbrev Bh:List (ℕ×ℕ):=[(1311045,5),(5506389,6),(5591061,6),(5324820,5)]
abbrev Bi:List (ℕ×ℕ):=[(1311045,5),(340787220,5),(374957462,10),(391999511,10),(391906775,10),(385971671,10),(119275527,7),(5058579,7),(4981971,7),(374867350,8),(1835463,7),(85196805,5),(6125015,10),(119275975,9),(5059795,9),(51118083,5),(5324820,5),(4792338,5),(798723,5),(5592405,8)]
abbrev W6:List (ℕ×ℕ):=[(392000983,12)]
abbrev Bj:List (ℕ×ℕ):=[(117440967,8),(100688256,4),(100663686,5),(455,5),(83906880,5),(117469632,7),(83886405,5),(117440960,5)]
abbrev Bk:List (ℕ×ℕ):=[(117469639,10)]
abbrev W5:List (ℕ×ℕ):=[(251720655,11)]
abbrev W4:List (ℕ×ℕ):=[(392000983,12)]
abbrev W3:List (ℕ×ℕ):=[(25088061440,11)]
abbrev W2:List (ℕ×ℕ):=[(25087967255,11)]
abbrev Bl:List (ℕ×ℕ):=[(30064885760,5),(21474919680,5)]
abbrev Bm:List (ℕ×ℕ):=[(14176800768,8),(22900987200,9),(30064887552,8)]
abbrev W1:List (ℕ×ℕ):=[(31625172800,11)]
abbrev Bn:List (ℕ×ℕ):=[(5244180,5),(6293016,5)]
abbrev Bo:List (ℕ×ℕ):=[(7341852,8)]
abbrev Bp:List (ℕ×ℕ):=[(954207800,9),(956305017,9),(698613801,8),(6555225,8)]
abbrev V9:List (ℕ×ℕ):=[(971247225,11)]
abbrev V8:List (ℕ×ℕ):=[(7722845,11)]
abbrev V7:List (ℕ×ℕ):=[(7722845,11)]
abbrev V6:List (ℕ×ℕ):=[(31146235712,11)]
abbrev Bq:List (ℕ×ℕ):=[(419532825,8),(30534647836,9),(31625052189,9),(14176800768,8)]
abbrev V5:List (ℕ×ℕ):=[(31625170973,11)]
abbrev V4:List (ℕ×ℕ):=[(30072227612,11)]
abbrev V2:List (ℕ×ℕ):=[(392000983,12)]
abbrev V1:List (ℕ×ℕ):=[(385971671,11)]
abbrev V0:List (ℕ×ℕ):=[(392000983,12)]
abbrev U9:List (ℕ×ℕ):=[(357913941,11)]
abbrev Br:List (ℕ×ℕ):=[(425984025,6),(357912576,6),(357826581,6),(419532825,8),(357912597,9),(477216796,8),(419532800,5)]
abbrev Bs:List (ℕ×ℕ):=[(31632654365,11)]
abbrev U8:List (ℕ×ℕ):=[(66537652285,12)]
abbrev U7:List (ℕ×ℕ):=[(29451091968,10)]
abbrev Bt:List (ℕ×ℕ):=[(218157069,6),(352407573,6),(453095451,9),(100687878,5),(90134,5),(114716,5),(486658048,5),(369188886,7)]
abbrev Bu:List (ℕ×ℕ):=[(1863687,6),(1835463,6)]
abbrev Bv:List (ℕ×ℕ):=[(119304199,8),(119304192,6),(5768598,6),(1863687,6),(1835463,6),(6125015,10),(391999511,10),(391906775,10),(51118083,5),(117440960,5),(100687878,5),(100663686,5),(50331843,5),(374957440,9),(385971671,10),(323826899,10),(374957462,10),(323826880,7)]
def Oo:List F:=[Xy,Xz,Ya,Yb,Yc,Yd,Ye,Yf]
abbrev Bx:List d4:=K1 392000983 54870342 0xfffffffffffffffffffffffff 164834820905867543762872899340320 185197716588132735609793360058723 11 Bv (B 3967)
abbrev A8:List d4:=[254,253,251,247,239,255].map (fun m=>let l:=E8 Oo m;⟨true,0,Nat.sub 185197716588132735609793360058723 (b7 l),l⟩)
abbrev r5 (k:ℕ) (s:d4):Bool:=!a1 392000983 54870342 337130641 0xfffffffffffffffffffffffff 164834820905867543762872899340320 s.nb k s.ls s.pz s.ws
abbrev w5:List d4:=A8.flatMap (e0 392000983 0xfffffffffffffffffffffffff 164834820905867543762872899340320 10)
abbrev U5:List (ℕ×ℕ):=[(57996438966,12)]
abbrev U4:List (ℕ×ℕ):=[(57996438966,12)]
abbrev U3:List (ℕ×ℕ):=[(57996438966,12)]
abbrev U2:List (ℕ×ℕ):=[(57996438966,12)]
abbrev U1:List (ℕ×ℕ):=[(664694823,11)]
abbrev U0:List (ℕ×ℕ):=[(57996438966,12)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((Y 1835463 262470 1572993 0xfffff 0 0 5 Ez&&Y 1863687 278534 1585153 0xfffff 0 0 5 B9)&&(Y 6030807 4456774 1574033 0xfffffffff 8521760 8788065 7 Fa&&Y 391999511 54870022 337129489 0x3fffffffffffffff 40242876197721568301482641440 41500466078900376246617520355 9 Dj))&&((Y 5592384 4538688 1053696 0x3ffff 0 0 5 Dk&&Y 6124992 4538688 1586304 0xfffffffff 32 32 6 Dl)&&(Y 460173339 54853642 405319697 0x7fffffffffffffff 8521760 9054240 8 Dm&&Y 920350080 46221568 874128512 0x3fffffffffffffff 142971416741920 147509083515042 8 Dn)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((Y 1864128 278848 1585280 0xfffff 0 0 4 Do&&Y 486659933 16859468 469800465 0x3fffffffffffffff 545392672 596256930 8 Dp)&&(Y 79059 65602 13457 0x3ffff 0 0 5 Dq&&Y 1311045 262468 1048577 0xff 0 0 4 Dr))&&((Y 12483 66 12417 0xff 0 0 4 Ds&&Y 455 326 129 0xff 0 0 4 Dt)&&(Y 1835463 262470 1572993 0xfffff 2080 2145 6 Du&&Y 4981971 4456514 525457 0xfffff 32 33 6 Dv)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((Y 6125015 4538694 1586321 0x3fffffffffffffff 153514389792333863454752 172701346644569363462371 9 Dw&&Y 251659215 50331982 201327233 0x7ffffffff 142971416741920 147441455085795 8 Dx)&&(Y 391906775 54788422 337118353 0xffffffffffffffff 32 32 9 Dy&&Y 715 74 641 0x1ff 0 0 3 Dz))&&((Y 3315 2114 1201 0x7fff 32 32 4 Ea&&Y 453095451 50397194 402698257 0x7ffffffff 34905131040 38176954595 8 Eb)&&(Y 24696157655 19327435078 5368722577 0xffffffffffffffff 32 32 9 Z1&&Y 119275975 50594118 68681857 0x7ffffffff 142971416741920 147578894039265 8 Z2)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:(((Y 391906775 54788422 337118353 0xffffffffffffffff 133152 133282 9 Z3&&Y 385971671 50413894 335557777 0x3fffffffffffffff 585610922974906400 658812288329726052 9 Z4)&&(Y 5059795 4522050 537745 0x7ffffffff 34905131040 36030003425 8 Z5&&Y 6125015 4538694 1586321 0x3fffffffffffffff 545392672 545925412 9 Z6))&&((Y 6125015 4538694 1586321 0x3fffffffffffffff 2398662340505216616480 2624708152305673709665 9 Z7&&Y 920350134 46221574 874128560 0x7ffffffffffffffffffffffff 153514389792333863454752 153589347999342736328994 10 Z8)&&(Y 452986587 50331722 402654865 0x7ffffffff 32 32 7 Z9&&Y 786627 262210 524417 0x1ff 0 0 4 Aa)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((Y 31625054045 25786581324 5838472721 0x7fffffffffffffff 585610922974906400 657954600557627682 9 Ab&&Y 494262109 21315916 472946193 0x7ffffffffffffffffffffffff 2080 2080 10 Ac)&&(Y 494262109 21315916 472946193 0x7ffffffffffffffffffffffff 2080 2145 10 Ad&&Y 788532207 50334030 738198177 0xffffffffffffff 8521760 9062688 9 Ae))&&((Y 494262109 21315916 472946193 0x7ffffffffffffffffffffffff 32 32 10 Af&&Y 494262109 21315916 472946193 0x7ffffffffffffffffffffffff 2080 2145 10 Ag)&&(Y 184595147 50331722 134263425 0x7ffffffff 2080 2144 6 Ah&&Y 255651855 50610190 205041665 0x3fffffffffffffff 34905131040 36012967970 8 Ai)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5:(((Y 494262109 21315916 472946193 0x7ffffffffffffffffffffffff 585610922974906400 603643190713665828 10 Aj&&i6 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 738459997658286671052469412518586790 14 Lz G0 (B 4095))&&(Y 664537575 58984774 605552801 0x3fffffffffffffff 585610922974906400 622783491327805665 9 Ak&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10289474165688611 14 V3))&&((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10293872195156195 14 W7&&Y 755159085 16793612 738365473 0xffffffff 32 32 6 Al)&&(Y 7079643 4456522 2623121 0x7ffffffff 133152 133344 7 Am&&Y 1755 74 1681 0x7fff 32 32 4 An)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q6:(((Y 7079643 4456522 2623121 0x7ffffffff 545392672 545925280 6 Ao&&Y 766955565 25444364 741511201 0xfffffffffffffff 675163426430433459252727395697952800 779679080555459791591116651654953189 9 Ap)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160843968698659 14 W0&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160843935152420 14 U6))&&((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10579882690885924 14 Y5&&Y 374867350 37748998 337118352 0x7ffffffff 8521760 9050210 7 Aq)&&(Y 374957462 37830918 337126544 0xffffffffffffff 142971416741920 160636684880164 9 Ar&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513186212132 14 Y7)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7:(((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169696995 14 Y6&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169696995 14 Y4)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169696995 14 Y2&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 677112629655648547 14 Y3))&&((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9586980 14 Y1&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9587044 14 X4)&&(Y 766774125 25430348 741343777 0xffffffffffffffff 34905131040 37086701730 9 As&&Y 664537575 58984774 605552801 0x3fffffffffffffff 34905131040 38160959652 9 At)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8:(((Y 460173339 54853642 405319697 0x7fffffffffffffff 2233928386592 2373515888867 9 Au&&Y 937168375 63179078 873989297 0x3fffffffffffffff 9824920946709367261104160 10131949744603312078612899 11 Av)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 Y0&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X9))&&((Y 30534533148 25769803788 4764729360 0xfffff 0 0 5 Aw&&Y 419532825 16842760 402690065 0x3ffff 0 0 7 Ax)&&(Y 120669 82252 38417 0xfffffffff 32 32 8 Ay&&Y 460062747 54788106 405274641 0xfffffffff 2080 2147 8 Az)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9:(((Y 30534647836 25769885708 4764762128 0xfffffffff 32 34 8 Ba&&Y 7722845 4538700 3184145 0x3fffffffffffffff 2233928386592 2303739451681 10 Bb)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 X8&&Y 5592384 4538688 1053696 0x3ffff 0 0 7 Bc))&&((Y 357912576 21315584 336596992 0xfffff 0 0 6 Bd&&Y 357912597 21315588 336597009 0xfffffffff 8521760 8788195 8 Be)&&(Y 357827925 21233988 336593937 0xfffffffff 8521760 9320675 8 Bf&&Y 357913941 21315908 336598033 0xffffffffffffff 8521760 8788133 10 Bg)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 X7&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X6)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X5&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X3))&&((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X2&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 X1)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X0&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 W9)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 W8&&Y 5592405 4538692 1053713 0x7ffffffff 8521760 9050210 7 Bh)&&(Y 392000983 54870342 337130641 0xfffffffffffffffffffffffff 675163426430433459252727395697952800 739449006505118008852424488177244582 11 Bi&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 W6))&&((Y 117469639 50348358 67121281 0x7ffffffff 142971416741920 160840696351073 9 Bj&&Y 251720655 50348366 201372289 0xffffffffffffffff 32 32 10 Bk)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 W5&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 W4)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 W3&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 W2)&&(Y 30064887552 25769885952 4295001600 0xfffff 2080 2210 7 Bl&&Y 31625172800 25786663232 5838509568 0x7fffffffffffffff 133152 141410 10 Bm))&&((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 W1&&Y 7341852 4194572 3147280 0xfffff 2080 2210 7 Bn)&&(Y 477103900 4194572 472909328 0xffffffff 32 32 8 Bo&&Y 971247225 29624392 941622833 0x7fffffffffffffff 8521760 9054305 10 Bp)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V9&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V8)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V7&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V6))&&((Y 31625170973 25786662924 5838508049 0x7fffffffffffffff 8521760 9050210 10 Bq&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V5)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V4&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 V2)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V1&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 V0)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 U9&&Y 494260253 21315596 472944657 0x3fffffffffffffff 2233928386592 2579690572068 10 Br))&&((Y 66537652285 25799426060 40738226225 0xffffffffffffffffffffffff 32 32 11 Bs&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U8)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 14 U7&&Y 520220703 50413582 469807121 0xffffffffffffff 142971416741920 152046750796003 9 Bt)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((Y 1864135 278854 1585281 0xfffffffff 2080 2080 6 Bu&&Y 392000983 54870342 337130641 0xfffffffffffffffffffffffff 164834820905867543762872899340320 185197716588132735609793360058723 11 Bv)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U5&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U4))&&((Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U3&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U2)&&(Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 U1&&Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U0)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g8:((((J false 4 13149 5506389 1835463 H H&&J false 11 349 5768598 1863687 H H)&&(J false 267 578909 4981971 1863687 H H&&J false 104163174 50470 46892321472 6030807 H H))&&((J false 853 788 460062747 6030807 H H&&J false 853 742 664535079 6030807 H H)&&(J false 861 50470 721423083 6030807 H H&&J true 3495782 11 14176748365 6030807 H H)))&&(((J true 583006 148 7633662400 6030807 H H&&J true 25894 861 20406076627 6030807 H H)&&(J false 104163174 3495782 55616474304 6030807 H H&&J true 50470 724 7518028231 6030807 H H))&&((J false 25430 50470 46903590912 6030807 H H&&J false 21 21213 374865942 1863687 H H)&&(J false 21332 3 119304192 1863687 H H&&J false 21853 1365341 318844947 1863687 H H))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g9:((((J false 221 861 352407573 1863687 H H&&J false 277 13149 357826581 1863687 H H)&&(J false 832797 570717 374956032 1863687 H H&&J false 4 9565 5058579 1863687 H H))&&((J false 853 11 391905303 6030807 H H&&J false 13085 725 391999488 6030807 H H)&&(J true 789 20 119304199 6030807 H H&&J true 17173 157 323825683 6030807 H H)))&&(((J true 840989 54621 357912597 6030807 H H&&J true 13149 8925 374956054 6030807 H H)&&(J false 1365341 203 385970199 6030807 H H&&J false 267 13013 6123543 6030807 H H))&&((J false 36521894 570782 57996217782 391999511 H H&&J false 46502 724 31146116957 391999511 H H)&&(J false 157 583590 637692288 1863687 H H&&J false 21 1619878 647495718 1863687 H H))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h5:((((J false 1099037 37054310 851971200 1863687 H H&&J true 578909 571302 647498150 6030807 H H)&&(J true 9053 46430 886263040 6124992 H H&&J false 1373 1361181 436314138 1863687 H H))&&((J false 4 17173 6656025 1863687 H H&&J false 17109 845670 920128950 460173339 H H)&&(J false 277 13150 920346678 460173339 H H&&J false 9501 36530086 647498112 1863687 H H)))&&(((J false 13021 9053 369190272 1863687 H H&&J false 17181 583006 852172800 1863687 H H)&&(J false 724 874342 14380416 6124992 H H&&J false 29 12 218157069 1863687 H H))&&((J false 29 12 218104653 1835463 H H&&J false 221 861 352408896 1835463 H H)&&(J true 13149 46365 469876764 1864128 H H&&J false 203 10086 906194358 486659933 H H))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h6:((((J true 1309 1373 79059 79059 (B 4031) (B 4094)&&J true 203 733 87360 1311045 (B 4031) (B 4094))&&(J true 13012 54621 5591040 1311045 (B 4031) (B 4094)&&J true 204 11 1863680 12483 (B 4031) (B 4094)))&&((J true 11 724 455 1311045 (B 4031) (B 4094)&&J true 212 54621 4527168 455 (B 4031) (B 4094))&&(J true 788 724 1835463 1835463 (B 4031) (B 4094)&&J false 788 21853 4719762 12483 (B 4094) (B 4094))))&&(((J true 50461 20 1863687 4981971 (B 4031) (B 4094)&&J true 13076 11 1331520 455 (B 4031) (B 4094))&&(J true 788 11 1311045 455 (B 4031) (B 4094)&&J false 11 5 6125015 6125015 (B 3071) (B 4031)))&&((J false 54621 788 184549387 455 (B 4094) (B 4094)&&J false 54621 11 117440519 455 (B 4094) (B 4094))&&(J false 29 0 83886405 1311045 (B 4094) (B 4094)&&J false 861 11 50331843 1311045 (B 4094) (B 4094)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h7:((((J false 0 12 845 455 (B 4094) (B 4094)&&J false 861 788 184550091 1835463 (B 4094) (B 4094))&&(J false 29 12 218104653 1835463 (B 4094) (B 4094)&&J true 21 1309 119275975 251659215 (B 4031) (B 4094)))&&((J false 17109 13013 6125015 391906775 (B 3839) (B 4031)&&J false 832861 1103133 402751512 12483 (B 4091) (B 4094))&&(J false 13149 54621 285282321 12483 (B 4091) (B 4094)&&J false 13021 141 318844947 4981971 (B 4091) (B 4094))))&&(((J false 841053 578909 436314138 4981971 (B 4091) (B 4094)&&J false 2 10150 2275 715 H H)&&(J false 13149 55206 453095424 3315 (B 4091) (B 4094)&&J false 203 9054 110619 3315 (B 4091) (B 4094)))&&((J true 845094 139 20401173715 453095451 (B 4031) (B 4091)&&J false 10086 2 6125015 24696157655 (B 3967) (B 4031))&&(J false 853 11 357826581 4981971 (B 4094) (B 4094)&&J false 853 11 51118083 1311045 (B 4094) (B 4094)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h8:((((J false 853 11 119275527 1835463 (B 4094) (B 4094)&&J false 17109 13013 6125015 391906775 (B 4087) (B 4094))&&(J false 11 21853 74898 12483 (B 4094) (B 4094)&&J false 11 349 90134 455 (B 4094) (B 4094)))&&((J false 221 13 6125015 385971671 (B 4091) (B 4094)&&J false 11 349 5857302 1835463 (B 4094) (B 4094))&&(J false 12 0 798723 12483 (B 4094) (B 4094)&&J false 11 5 5058579 4981971 (B 4094) (B 4094))))&&(((J false 12 1373 5059776 1864128 H H&&J false 724 13661 5858688 1864128 H H)&&(J false 267 832861 5591061 1835463 H H&&(H).all (fun a=>a==63||((B 4094)).contains a)))&&(((H).all (fun a=>a==258048||((B 4091)).contains a)&&(H).all (fun a=>a==16515072||((B 4087)).contains a))&&((H).all (fun a=>a==1090785345||((B 4031)).contains a)&&(H).all (fun a=>a==2181570690||((B 3967)).contains a)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h9:(((((H).all (fun a=>a==4363141380||((B 3839)).contains a)&&(H).all (fun a=>a==17452565520||((B 3071)).contains a))&&(J false 11 22374 14380470 6125015 H H&&J false 8926 10150 31625172829 920350134 H H))&&((J false 270 9566 31632773149 920350134 H H&&J false 396 21 58902408576 920350134 H H)&&(J false 11 332 7722845 6125015 (B 3071) (B 4031)&&J false 3499878 11 5452595205 12483 (B 4094) (B 4094))))&&(((J false 58718 1357149 21810380820 12483 (B 4094) (B 4094)&&J false 3762086 1357085 30064771100 455 (B 4094) (B 4094))&&(J false 1664870 54557 27262976025 1863687 H H&&J false 13 11 486541149 452986587 (B 4094) (B 4094)))&&((J false 10150 268 31138514781 6030807 H H&&J false 29 788 150995529 786627 (B 4094) (B 4094))&&(J true 0 1357734 494260253 31625054045 (B 3071) (B 4094)&&J true 13077 20 6657625 453095451 (B 3583) (B 4091)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i0:((((J true 836893 20 426086425 453095451 (B 3583) (B 4091)&&J false 1373 1623462 671091240 12483 (B 4094) (B 4094))&&(J false 0 26534 2470 455 (B 4094) (B 4094)&&J false 861 50470 687868521 4981971 (B 4094) (B 4094)))&&((J true 17126 203 357913941 788532207 (B 3839) (B 4094)&&J true 836893 11 357913920 251659215 (B 4031) (B 4094))&&(J true 853 50525 486658077 5059795 (B 4031) (B 4094)&&J false 13085 46429 357912576 1835463 H H)))&&(((J false 277 1103133 425984025 1863687 H H&&J false 0 12 7722845 6125015 H H)&&(J false 788 11 3407885 715 H H&&J false 853 788 187432971 1835463 H H))&&((J false 0 12 3461133 1863687 H H&&J false 861 788 184550091 1835463 H H)&&(J true 46429 3 184594443 1864128 H H&&J false 12 0 187478027 184595147 H H))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i1:((((J true 1309 21 494143325 255651855 H H&&(H).all (fun a=>a==1090785345||((B 4031)).contains a))&&((H).all (fun a=>a==4363141380||((B 3839)).contains a)&&(H).all (fun a=>a==8726282760||((B 3583)).contains a)))&&(((H).all (fun a=>a==17452565520||((B 3071)).contains a)&&J false 270 9566 58902405174 494262109 H H)&&(J false 158 158 58888252854 494262109 H H&&J false 396 21 31632774976 494262109 H H)))&&(((!d8 27980548430 G0&&J false 349 3 83886405 1311045 (B 4079) (B 4094))&&(J false 21341 203 100663686 1311045 (B 4079) (B 4094)&&J false 1365341 203 117440519 455 (B 4079) (B 4094)))&&((J false 21853 3 117440960 455 (B 4079) (B 4094)&&J false 341 1664934 579340416 786627 (B 4079) (B 4094))&&(J false 21853 1664934 587204800 455 (B 4079) (B 4094)&&J false 21269 1664934 596377600 455 (B 4079) (B 4094)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i2:((((J false 21269 26022 647498112 4981971 (B 4079) (B 4094)&&J true 17301 158 55629843648 664537575 (B 3071) (B 4079))&&(J true 1373 21 16357786575 664537575 (B 3839) (B 4079)&&J true 1107230 1107366 44722028544 4981971 (B 3583) (B 4094)))&&((J true 2 1107366 687868521 4981971 (B 3583) (B 4094)&&J true 17702 832806 47256357632 453095451 (B 3583) (B 4091))&&(J false 1619238 53565286 64440241980 391999511 H H&&J false 789 1623462 681574440 12483 (B 4094) (B 4094))))&&(((J false 789 103638950 613416996 12483 (B 4094) (B 4094)&&J false 50461 788 153354249 786627 (B 4094) (B 4094))&&(J false 861 788 151031817 12483 (B 4094) (B 4094)&&J false 50461 11 85196805 786627 (B 4094) (B 4094)))&&((J false 12 1623462 10649640 12483 (B 4094) (B 4094)&&J false 12 788 2396169 12483 (B 4094) (B 4094))&&(J false 853 742 630456357 4981971 (B 4094) (B 4094)&&J false 853 50470 698613801 4981971 (B 4094) (B 4094)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g0:((((J false 17172 833446 9699365 715 H H&&J false 0 1623974 11714604 1863687 H H)&&(J false 0 788 6555225 4981971 (B 4094) (B 4094)&&J false 853 742 766771245 7079643 (B 4094) (B 4094)))&&((J true 17172 845734 9584676 715 H H&&J false 54621 742 754974765 1755 (B 4094) (B 4094))&&(J false 788 341 6815770 715 H H&&J false 788 0 2883595 715 H H)))&&(((J false 267 1103133 6555225 1863687 H H&&J false 267 833446 11980845 7079643 H H)&&(J true 1365341 203 83906565 715 H H&&J true 36530086 17766 62159588985 766955565 (B 3583) (B 4094)))&&((J true 0 1623462 704645802 4981971 (B 2047) (B 4094)&&J true 25366 1623462 45812809728 4981971 (B 2047) (B 4094))&&(J true 845094 9630 53687299250 453095451 (B 2047) (B 4091)&&J true 104425382 53307302 47256354860 453095451 (B 2047) (B 4091)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g1:((((J true 1631654 1632166 50175937408 766955565 (B 2047) (B 4094)&&J true 46374 104421286 988286650 766955565 (B 2047) (B 4094))&&(J false 25502 21 16357847040 453095451 (B 4091) (B 4091)&&J false 2 158 855850176 453095451 (B 4091) (B 4091)))&&((J false 268 608166 664694784 453095451 (B 4091) (B 4091)&&J false 13 788 426086425 5059795 (B 4094) (B 4094))&&(J false 725 1631654 988286650 766955565 (B 4094) (B 4094)&&J false 11 21853 4792338 786627 (B 4094) (B 4094))))&&(((J false 11 21341 5324820 1311045 (B 4094) (B 4094)&&J false 789 1357149 340787220 12483 (B 4094) (B 4094))&&(J false 13021 9053 369100182 1864128 H H&&J false 742 38 40812308902 374957462 (B 4094) (B 4094)))&&((J false 9054 583070 54526160000 5059795 (B 4093) (B 4094)&&J false 574814 1094941 7635497408 374957462 (B 4093) (B 4094))&&(J false 571302 17181 7518056903 374957462 (B 4093) (B 4094)&&J false 570718 1132454 62159588985 766955565 (B 4093) (B 4094)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g2:((((J false 269 583078 647651366 5059795 (B 4087) (B 4094)&&J false 1095078 3757990 60144455224 374957462 (B 4087) (B 4094))&&(J false 277 205 323826899 374957462 (B 4087) (B 4094)&&J false 17766 17694 49085153325 766955565 (B 4087) (B 4094)))&&((J false 1628006 50461 14176801600 5059795 (B 4063) (B 4094)&&J false 1619238 87910 53700406450 374957462 (B 4063) (B 4094))&&(J false 1631582 13141 20719940819 374957462 (B 4063) (B 4094)&&J false 104421286 25494 50175937408 766955565 (B 4063) (B 4094))))&&(((J false 1660774 836893 31625052189 453095451 (B 4079) (B 4091)&&J false 21204 230 647653760 5059795 (B 4079) (B 4094))&&(J false 331 1398630 852176000 5059795 (B 4079) (B 4094)&&J false 21342 17172 27263078425 5059795 (B 4079) (B 4094)))&&((J false 86861670 13021 14176800781 5059795 (B 4079) (B 4094)&&J true 1631582 87974 16357848000 31625054045 (B 4031) (B 4094))&&(J true 21 1958 460173339 31625054045 (B 4031) (B 4094)&&J true 9566 9501 7633633735 251659215 (B 3967) (B 4094)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g3:((((J true 9566 166 55616683200 31625054045 (B 3967) (B 4094)&&J true 277 608102 664694823 31625054045 (B 3967) (B 4094))&&(J true 17173 10150 596377600 1311045 (B 3967) (B 4094)&&J true 17172 578910 13107250 786627 (B 3967) (B 4094)))&&((J true 17172 10150 9175075 786627 (B 3967) (B 4094)&&J true 2 583006 3250 12483 (B 3967) (B 4094))&&(J true 9565 10150 587204835 1835463 (B 3967) (B 4094)&&J true 17236 578910 851971200 4981971 (B 3967) (B 4094))))&&(((J true 17181 578910 13110450 4981971 (B 3967) (B 4094)&&J true 578909 570718 920128896 5059795 (B 3967) (B 4094))&&(J true 9565 608166 654313959 119275975 (B 3967) (B 4094)&&J false 17237 9045 391906775 6125015 (B 3967) (B 4031)))&&((J false 0 1623974 11537196 1835463 (B 4094) (B 4094)&&J false 0 12 3408717 1835463 (B 4094) (B 4094))&&(J true 1095014 158 869010675 766774125 (B 3967) (B 4094)&&J false 0 1664934 8915106 786627 (B 4094) (B 4094)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g4:((((J false 0 26534 9963942 1835463 (B 4094) (B 4094)&&J false 9053 37316518 587204835 1835463 H H)&&(J true 612198 608166 664537575 664537575 (B 3967) (B 4094)&&J false 853 788 187432971 1835463 (B 4094) (B 4094)))&&((J true 157 9566 920128950 460173339 (B 3967) (B 4094)&&J false 158 158 33806092255 937168375 (B 4031) (B 3967))&&(((B 4030)).all (fun a=>((B 4031)).contains a)&&((B 4029)).all (fun a=>((B 4031)).contains a))))&&(((J false 203 1103133 99864 12483 (B 4091) (B 4094)&&J true 54621 833446 7456512 30534533148 (B 3579) (B 3567))&&(J false 13085 29 104025 419532825 (B 3069) (B 3567)&&J false 139 349 120669 120669 (B 3579) (B 3069)))&&((J true 21853 4 184549387 1311045 (B 3583) (B 4094)&&J true 17172 17237 425984025 4981971 (B 3583) (B 4094))&&(((B 3567)).all (fun a=>((B 3583)).contains a)&&((B 3567)).all (fun a=>((B 3583)).contains a)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3:((((J false 21 331 7720989 460062747 (B 3579) (B 3567)&&J true 54621 14246 7722816 30534647836 (B 3579) (B 3567))&&(((B 3579)).all (fun a=>((B 3583)).contains a)&&((B 3579)).all (fun a=>((B 4091)).contains a)))&&((J false 10150 140 24696157655 7722845 (B 4027) (B 3579)&&J true 12 1357149 5324820 455 (B 3071) (B 4094))&&(J false 17173 13149 340787220 12483 (B 4087) (B 4094)&&J false 267 832861 5591061 1835463 (B 4087) (B 4094))))&&(((((B 3063)).all (fun a=>((B 3071)).contains a)&&((B 3063)).all (fun a=>((B 4087)).contains a))&&(((B 3063)).all (fun a=>((B 4087)).contains a)&&J false 277 13149 340788480 12483 (B 4087) (B 4094)))&&((J true 148 1365341 5506368 1311045 (B 3071) (B 4094)&&J false 268 13149 5244180 786627 (B 4087) (B 4094))&&(((B 3063)).all (fun a=>((B 4087)).contains a)&&((B 3063)).all (fun a=>((B 3071)).contains a)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f6:((((((B 3063)).all (fun a=>((B 4087)).contains a)&&J false 742 5 22554170709 357913941 (B 4023) (B 3063))&&(((B 4015)).all (fun a=>((B 4031)).contains a)&&((B 3999)).all (fun a=>((B 4031)).contains a)))&&((((B 3966)).all (fun a=>((B 3967)).contains a)&&((B 3965)).all (fun a=>((B 3967)).contains a))&&(J false 0 12 6125015 7722845 (B 3963) (B 3579)&&((B 3959)).all (fun a=>((B 3967)).contains a))))&&(((((B 3951)).all (fun a=>((B 3967)).contains a)&&J false 571302 333 23628178838 357913941 (B 3935) (B 3063))&&(((B 3838)).all (fun a=>((B 4094)).contains a)&&J false 13149 50461 117440967 5592384 (B 3837) (B 3063)))&&((J true 21853 3 100688256 715 H H&&J true 21853 3 100663686 455 (B 3839) (B 4094))&&(J false 2 2 455 455 (B 4093) (B 4094)&&J true 21213 203 83906880 455 (B 3839) (B 4094)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g5:((((J true 21213 13012 117469632 1835463 (B 3839) (B 4094)&&J true 1365341 203 83886405 455 (B 3839) (B 4094))&&(J true 1365341 13012 117440960 1311045 (B 3839) (B 4094)&&((B 3837)).all (fun a=>((B 3839)).contains a)))&&((((B 3837)).all (fun a=>((B 4093)).contains a)&&((B 3837)).all (fun a=>((B 3839)).contains a))&&(((B 3837)).all (fun a=>((B 3839)).contains a)&&((B 3837)).all (fun a=>((B 3839)).contains a))))&&(((((B 3837)).all (fun a=>((B 3839)).contains a)&&J false 221 13 392000983 392000983 (B 4091) (B 4094))&&(((B 3835)).all (fun a=>((B 4091)).contains a)&&J false 845085 574813 25088061440 7722845 (B 3831) (B 3579)))&&((J false 58726 21268 25087967255 7722845 (B 3823) (B 3579)&&J false 53303142 17757 14176800768 419532825 (B 3807) (B 3567))&&(J true 8926 21789 22900987200 460062747 (B 3807) (B 3567)&&J true 1632166 205 30064885760 1311045 (B 3839) (B 4094)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g6:((((J true 26534 13149 21474919680 455 (B 3839) (B 4094)&&((B 3807)).all (fun a=>((B 3839)).contains a))&&(((B 3807)).all (fun a=>((B 3839)).contains a)&&J false 17172 1103133 6293016 12483 (B 4087) (B 4094)))&&((((B 3063)).all (fun a=>((B 4087)).contains a)&&J false 4 1437 954207800 477103900 (B 3582) (B 3063))&&(J true 836893 918 956305017 477103900 (B 3582) (B 3063)&&J false 17237 571302 698613801 7341852 (B 3582) (B 3063))))&&(((J false 4 8925 6555225 7341852 (B 3582) (B 3063)&&J false 11 5 7722845 7722845 (B 3581) (B 3579))&&(J false 1619238 213 31146235712 7722845 (B 3575) (B 3579)&&J false 25502 21 14176800768 419532825 (B 3567) (B 3567)))&&((((B 3567)).all (fun a=>((B 4079)).contains a)&&J false 571302 21341 30072227612 357913941 (B 3551) (B 3063))&&(((B 3070)).all (fun a=>((B 4094)).contains a)&&J false 13021 8989 385971671 7722845 (B 3069) (B 3579)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g7:((((((B 3067)).all (fun a=>((B 4091)).contains a)&&J false 3 29 419532825 419532825 (B 3055) (B 3567))&&(J true 836893 20 357912597 460062747 (B 3055) (B 3567)&&J true 11 21269 477216796 452986587 (B 3071) (B 4094)))&&((J true 1357149 1365277 419532800 12483 (B 3071) (B 4094)&&((B 3055)).all (fun a=>((B 3071)).contains a))&&(((B 3055)).all (fun a=>((B 3071)).contains a)&&J false 22 20 31632654365 494260253 (B 3055) (B 3055))))&&(((J true 17238 9044 29451091968 117469639 (B 3039) (B 3837)&&J true 17173 2 51118083 455 (B 3967) (B 4094))&&(J true 9565 148 117440960 1311045 (B 3967) (B 4094)&&J true 13149 139 100687878 455 (B 3967) (B 4094)))&&((J true 578909 139 100663686 455 (B 3967) (B 4094)&&J true 9565 2 50331843 455 (B 3967) (B 4094))&&(J true 17108 203 374957440 453095451 (B 3967) (B 4091)&&J false 13021 141 385971671 6125015 (B 3967) (B 4031)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i8:(((J false 13021 2 100687878 1311045 (B 4091) (B 4094)&&(J false 203 9053 90134 455 (B 4091) (B 4094)&&J false 203 269 114716 455 (B 4091) (B 4094)))&&((J false 13149 733 486658048 1755 (B 4091) (B 4094)&&J false 13021 9053 369188886 1835463 (B 4091) (B 4094))&&(J true 13077 11 323826899 520220703 (B 3967) (B 4091)&&J true 17108 203 374957462 520220703 (B 3967) (B 4091))))&&(((J false 21268 21853 323826880 1864135 H H&&J false 1095078 54089574 57996438966 392000983 (B 2047) (B 3967))&&(((B 2046)).all (fun a=>((B 2047)).contains a)&&((B 2045)).all (fun a=>((B 2047)).contains a)))&&((((B 2043)).all (fun a=>((B 2047)).contains a)&&((B 2039)).all (fun a=>((B 2047)).contains a))&&(J true 276 836902 664694823 494260253 (B 2031) (B 3055)&&((B 2015)).all (fun a=>((B 2047)).contains a)))))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F0:((a5 1835463 262470 1572993 0xfffff 0 0 5 Ez H&&a5 1863687 278534 1585153 0xfffff 0 0 5 B9 H)&&(a5 6030807 4456774 1574033 0xfffffffff 8521760 8788065 7 Fa H&&a5 391999511 54870022 337129489 0x3fffffffffffffff 40242876197721568301482641440 41500466078900376246617520355 9 Dj H))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F1:((a5 5592384 4538688 1053696 0x3ffff 0 0 5 Dk H&&a5 6124992 4538688 1586304 0xfffffffff 32 32 6 Dl H)&&(a5 460173339 54853642 405319697 0x7fffffffffffffff 8521760 9054240 8 Dm H&&a5 920350080 46221568 874128512 0x3fffffffffffffff 142971416741920 147509083515042 8 Dn H))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F2:((a5 1864128 278848 1585280 0xfffff 0 0 4 Do H&&a5 79059 65602 13457 0x3ffff 0 0 5 Dq (B 4094))&&(a5 1311045 262468 1048577 0xff 0 0 4 Dr (B 4094)&&a5 12483 66 12417 0xff 0 0 4 Ds (B 4094)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F3:((a5 455 326 129 0xff 0 0 4 Dt (B 4094)&&a5 1835463 262470 1572993 0xfffff 2080 2145 6 Du (B 4094))&&(a5 4981971 4456514 525457 0xfffff 32 33 6 Dv (B 4094)&&a5 391906775 54788422 337118353 0xffffffffffffffff 32 32 9 Dy (B 4031)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F4:((a5 715 74 641 0x1ff 0 0 3 Dz H&&a5 3315 2114 1201 0x7fff 32 32 4 Ea (B 4094))&&(a5 24696157655 19327435078 5368722577 0xffffffffffffffff 32 32 9 Z1 (B 4031)&&a5 119275975 50594118 68681857 0x7ffffffff 142971416741920 147578894039265 8 Z2 (B 4094)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F5:((a5 391906775 54788422 337118353 0xffffffffffffffff 133152 133282 9 Z3 (B 4094)&&a5 5059795 4522050 537745 0x7ffffffff 34905131040 36030003425 8 Z5 (B 4094))&&(a5 6125015 4538694 1586321 0x3fffffffffffffff 545392672 545925412 9 Z6 (B 4094)&&a5 452986587 50331722 402654865 0x7ffffffff 32 32 7 Z9 (B 4094)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F6:((a5 786627 262210 524417 0x1ff 0 0 4 Aa (B 4094)&&n7 494262109 21315916 472946193 0x7ffffffffffffffffffffffff 2080 2080 10 Ac (B 3071) [])&&(n7 494262109 21315916 472946193 0x7ffffffffffffffffffffffff 2080 2145 10 Ad (B 3583) [17452565520]&&a5 788532207 50334030 738198177 0xffffffffffffff 8521760 9062688 9 Ae (B 4094)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F7:((n7 494262109 21315916 472946193 0x7ffffffffffffffffffffffff 32 32 10 Af (B 3839) [8726282760,17452565520]&&n7 494262109 21315916 472946193 0x7ffffffffffffffffffffffff 2080 2145 10 Ag (B 4031) [4363141380,8726282760,17452565520])&&(a5 184595147 50331722 134263425 0x7ffffffff 2080 2144 6 Ah H&&a5 255651855 50610190 205041665 0x3fffffffffffffff 34905131040 36012967970 8 Ai H))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F8:((a5 755159085 16793612 738365473 0xffffffff 32 32 6 Al (B 4094)&&a5 7079643 4456522 2623121 0x7ffffffff 133152 133344 7 Am (B 4094))&&(a5 1755 74 1681 0x7fff 32 32 4 An (B 4094)&&a5 7079643 4456522 2623121 0x7ffffffff 545392672 545925280 6 Ao H))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F9:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160843968698659 14 W0 (B 3583)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 142971416741920 160843935152420 14 U6 (B 2047))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10579882690885924 14 Y5 (B 4091)&&a5 374867350 37748998 337118352 0x7ffffffff 8521760 9050210 7 Aq (B 4094)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D2:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513186212132 14 Y7 (B 4094)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169696995 14 Y6 (B 4093))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169696995 14 Y4 (B 4087)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2233928386592 2513169696995 14 Y2 (B 4063)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D3:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 585610922974906400 677112629655648547 14 Y3 (B 4079)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9586980 14 Y1 (B 4031))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 8521760 9587044 14 X4 (B 3967)&&a5 766774125 25430348 741343777 0xffffffffffffffff 34905131040 37086701730 9 As (B 4094)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D4:((a5 664537575 58984774 605552801 0x3fffffffffffffff 34905131040 38160959652 9 At (B 4094)&&a5 460173339 54853642 405319697 0x7fffffffffffffff 2233928386592 2373515888867 9 Au (B 4094))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 Y0 (B 4030)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X9 (B 4029)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D5:((a5 30534533148 25769803788 4764729360 0xfffff 0 0 5 Aw (B 3567)&&a5 419532825 16842760 402690065 0x3ffff 0 0 7 Ax (B 3567))&&(a5 120669 82252 38417 0xfffffffff 32 32 8 Ay (B 3069)&&a5 460062747 54788106 405274641 0xfffffffff 2080 2147 8 Az (B 3567)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D6:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 X8 (B 4027)&&a5 5592384 4538688 1053696 0x3ffff 0 0 7 Bc (B 3063))&&(a5 357912576 21315584 336596992 0xfffff 0 0 6 Bd (B 3063)&&a5 357912597 21315588 336597009 0xfffffffff 8521760 8788195 8 Be (B 3063)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D7:((a5 357827925 21233988 336593937 0xfffffffff 8521760 9320675 8 Bf (B 3063)&&a5 357913941 21315908 336598033 0xffffffffffffff 8521760 8788133 10 Bg (B 3063))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 X7 (B 4023)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X6 (B 4015)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D8:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X5 (B 3999)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X3 (B 3966))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X2 (B 3965)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 X1 (B 3963)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma D9:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 X0 (B 3959)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 W9 (B 3951))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 W8 (B 3935)&&a5 5592405 4538692 1053713 0x7ffffffff 8521760 9050210 7 Bh (B 4094)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E0:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 W6 (B 3838)&&a5 251720655 50348366 201372289 0xffffffffffffffff 32 32 10 Bk (B 3837))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 W5 (B 3837)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 W4 (B 3835)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E1:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 W3 (B 3831)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 W2 (B 3823))&&(a5 30064887552 25769885952 4295001600 0xfffff 2080 2210 7 Bl (B 3807)&&a5 31625172800 25786663232 5838509568 0x7fffffffffffffff 133152 141410 10 Bm (B 3807)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E2:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 W1 (B 3807)&&a5 7341852 4194572 3147280 0xfffff 2080 2210 7 Bn (B 3063))&&(a5 477103900 4194572 472909328 0xffffffff 32 32 8 Bo (B 3063)&&a5 971247225 29624392 941622833 0x7fffffffffffffff 8521760 9054305 10 Bp (B 3582)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E3:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V9 (B 3582)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V8 (B 3581))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V7 (B 3579)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V6 (B 3575)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E4:((a5 31625170973 25786662924 5838508049 0x7fffffffffffffff 8521760 9050210 10 Bq (B 3567)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V5 (B 3567))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V4 (B 3551)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 V2 (B 3070)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E5:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 V1 (B 3069)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 V0 (B 3067))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 U9 (B 3063)&&a5 66537652285 25799426060 40738226225 0xffffffffffffffffffffffff 32 32 11 Bs (B 3055)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E6:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U8 (B 3055)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 36 14 U7 (B 3039))&&(a5 1864135 278854 1585281 0xfffffffff 2080 2080 6 Bu H&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U5 (B 2046)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma E7:((b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U4 (B 2045)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U3 (B 2043))&&(b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U2 (B 2039)&&b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 35 14 U1 (B 2031)))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ld:b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 32 34 14 U0 (B 2015)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yg:a5 486659933 16859468 469800465 0x3fffffffffffffff 545392672 596256930 8 Dp H=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yh:a5 6125015 4538694 1586321 0x3fffffffffffffff 153514389792333863454752 172701346644569363462371 9 Dw (B 4031)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:a5 251659215 50331982 201327233 0x7ffffffff 142971416741920 147441455085795 8 Dx (B 4094)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:a5 453095451 50397194 402698257 0x7ffffffff 34905131040 38176954595 8 Eb (B 4091)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Os:a5 385971671 50413894 335557777 0x3fffffffffffffff 585610922974906400 658812288329726052 9 Z4 (B 4094)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Og:Bw=A7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Op:A7.all (fun s=>!d8 4538694 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ln:(j7.take 16).all (i4 8)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lo:((j7.drop 16).take 16).all (i4 8)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lp:((j7.drop 32).take 16).all (i4 8)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lq:((j7.drop 48).take 16).all (i4 8)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lr:((j7.drop 64).take 16).all (i4 8)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ls:((j7.drop 80).take 16).all (i4 8)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lt:(j7.drop 96).all (i4 8)=true:=Eq.refl true
lemma Oj:j7.all (i4 8)=true:=l7 j7 (i4 8) 16 Ln (c8 j7 (i4 8) 16 16 Lo (c8 j7 (i4 8) 32 16 Lp (c8 j7 (i4 8) 48 16 Lq (c8 j7 (i4 8) 64 16 Lr (c8 j7 (i4 8) 80 16 Ls Lt)))))
lemma Ol:A7.all (i4 9)=true:=l3 6125015 4538694 1586321 0x3fffffffffffffff 2398662340505216616480 6 A7 Op Oj
lemma Ot:Bw.all (i4 9)=true:=S6 Og Ol
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ou:n7 920350134 46221574 874128560 0x7ffffffffffffffffffffffff 153514389792333863454752 153589347999342736328994 10 Z8 H []=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ov:a5 31625054045 25786581324 5838472721 0x7fffffffffffffff 585610922974906400 657954600557627682 9 Ab (B 4094)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ow:n7 494262109 21315916 472946193 0x7ffffffffffffffffffffffff 585610922974906400 603643190713665828 10 Aj H [1090785345,4363141380,8726282760,17452565520]=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jf:(a6.take 1).all (fun s=>!d8 27980548430 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Id:(y9.take 12).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ie:((y9.drop 12).take 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma If:(y9.drop 28).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
lemma Kq:(a6.take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=l3 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 10 (a6.take 1) Jf (l7 y9 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 12 Id (c8 y9 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 12 16 Ie If))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jg:((a6.drop 1).take 1).all (fun s=>!d8 27980548430 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ig:(J0.take 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ih:(J0.drop 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
lemma Kr:((a6.drop 1).take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=l3 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 10 ((a6.drop 1).take 1) Jg (l7 J0 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 16 Ig Ih)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ks:((a6.drop 2).take 2).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kt:((a6.drop 4).take 4).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jh:((a6.drop 8).take 1).all (fun s=>!d8 27980548430 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ii:(z3.take 10).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ij:((z3.drop 10).take 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ik:(z3.drop 26).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
lemma Ku:((a6.drop 8).take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=l3 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 10 ((a6.drop 8).take 1) Jh (l7 z3 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 10 Ii (c8 z3 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 10 16 Ij Ik))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ji:((a6.drop 9).take 1).all (fun s=>!d8 27980548430 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Il:(J1.take 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Im:(J1.drop 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
lemma Kv:((a6.drop 9).take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=l3 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 10 ((a6.drop 9).take 1) Ji (l7 J1 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 16 Il Im)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kw:((a6.drop 10).take 2).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kx:((a6.drop 12).take 4).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jj:((a6.drop 16).take 1).all (fun s=>!d8 27980548430 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma In:(J2.take 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Io:(J2.drop 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
lemma Ky:((a6.drop 16).take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=l3 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 10 ((a6.drop 16).take 1) Jj (l7 J2 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 16 In Io)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kz:((a6.drop 17).take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jv:((a6.drop 18).take 2).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jw:((a6.drop 20).take 4).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iu:((a6.drop 24).take 1).all (fun s=>!d8 27980548430 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hk:(y5.take 10).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hl:((y5.drop 10).take 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hm:(y5.drop 26).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
lemma Jx:((a6.drop 24).take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=l3 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 10 ((a6.drop 24).take 1) Iu (l7 y5 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 10 Hk (c8 y5 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 10 16 Hl Hm))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iv:((a6.drop 25).take 1).all (fun s=>!d8 27980548430 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hn:(I6.take 15).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ho:(I6.drop 15).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
lemma Jy:((a6.drop 25).take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=l3 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 10 ((a6.drop 25).take 1) Iv (l7 I6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 15 Hn Ho)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Jz:((a6.drop 26).take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ka:((a6.drop 27).take 5).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iw:((a6.drop 32).take 1).all (fun s=>!d8 27980548430 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hp:(y6.take 15).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hq:((y6.drop 15).take 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hr:(y6.drop 31).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
lemma Kb:((a6.drop 32).take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=l3 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 10 ((a6.drop 32).take 1) Iw (l7 y6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 15 Hp (c8 y6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 15 16 Hq Hr))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ix:((a6.drop 33).take 1).all (fun s=>!d8 27980548430 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hs:(y7.take 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ht:((y7.drop 16).take 16).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Hu:(y7.drop 32).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws)=true:=Eq.refl true
lemma Kc:((a6.drop 33).take 1).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=l3 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 10 ((a6.drop 33).take 1) Ix (l7 y7 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 16 Hs (c8 y7 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 12 s.ls s.pz s.ws) 16 16 Ht Hu))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kd:((a6.drop 34).take 2).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ke:((a6.drop 36).take 12).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kf:((a6.drop 48).take 2).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kg:((a6.drop 50).take 5).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kh:(a6.drop 55).all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=Eq.refl true
lemma Mf:a6.all (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws)=true:=l7 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 1 Kq (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 1 1 Kr (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 2 2 Ks (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 4 4 Kt (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 8 1 Ku (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 9 1 Kv (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 10 2 Kw (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 12 4 Kx (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 16 1 Ky (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 17 1 Kz (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 18 2 Jv (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 20 4 Jw (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 24 1 Jx (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 25 1 Jy (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 26 1 Jz (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 27 5 Ka (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 32 1 Kb (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 33 1 Kc (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 34 2 Kd (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 36 12 Ke (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 48 2 Kf (c8 a6 (fun s=>!a1 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 675163426430433459252727395697952800 s.nb 13 s.ls s.pz s.ws) 50 5 Kg Kh)))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ox:a5 664537575 58984774 605552801 0x3fffffffffffffff 585610922974906400 622783491327805665 9 Ak (B 4079)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10289474165688611 14 V3 (B 3071)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Me:b4 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 9150170671482912 10293872195156195 14 W7 (B 3839)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oy:a5 766955565 25444364 741511201 0xfffffffffffffff 675163426430433459252727395697952800 779679080555459791591116651654953189 9 Ap (B 4094)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oz:a5 374957462 37830918 337126544 0xffffffffffffff 142971416741920 160636684880164 9 Ar (B 4094)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pa:a5 937168375 63179078 873989297 0x3fffffffffffffff 9824920946709367261104160 10131949744603312078612899 11 Av (B 3967)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pb:a5 30534647836 25769885708 4764762128 0xfffffffff 32 34 8 Ba (B 3567)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pc:a5 7722845 4538700 3184145 0x3fffffffffffffff 2233928386592 2303739451681 10 Bb (B 3579)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pd:a5 392000983 54870342 337130641 0xfffffffffffffffffffffffff 675163426430433459252727395697952800 739449006505118008852424488177244582 11 Bi (B 4094)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pe:a5 117469639 50348358 67121281 0x7ffffffff 142971416741920 160840696351073 9 Bj (B 3837)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pf:a5 494260253 21315596 472944657 0x3fffffffffffffff 2233928386592 2579690572068 10 Br (B 3055)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pg:a5 520220703 50413582 469807121 0xffffffffffffff 142971416741920 152046750796003 9 Bt (B 4091)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oh:Bx=A8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Oq:A8.all (fun s=>!d8 54870342 s.ws)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lu:(w5.take 16).all (r5 10)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lv:((w5.drop 16).take 16).all (r5 10)=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lw:(w5.drop 32).all (r5 10)=true:=Eq.refl true
lemma Ok:w5.all (r5 10)=true:=l7 w5 (r5 10) 16 Lu (c8 w5 (r5 10) 16 16 Lv Lw)
lemma Om:A8.all (r5 11)=true:=l3 392000983 54870342 337130641 0xfffffffffffffffffffffffff 164834820905867543762872899340320 8 A8 Oq Ok
lemma Ph:Bx.all (r5 11)=true:=S6 Oh Om
lemma s0:G 1835463 H 5:=a7 (a9 (O q0)) Z (O F0)
lemma s1:G 5506389 H 5:=N false 4 13149 (O (O g8)) s0
lemma c0:G 1863687 H 5:=a7 (a8 (O q0)) Z (U F0)
lemma H5:G 5768598 H 5:=N false 11 349 (U (O g8)) c0
lemma H6:G 4981971 H 5:=N false 267 578909 (T (O g8)) c0
lemma e9:G 6030807 H 7:=a7 (a9 (U q0)) (E s1 (E s0 (E H5 (E H6 Z)))) (T F0)
lemma aJ:G 46892321472 H 7:=N false 104163174 50470 (V (O g8)) e9
lemma Fc:G 460062747 H 7:=N false 853 788 (O (U g8)) e9
lemma O3:G 664535079 H 7:=N false 853 742 (U (U g8)) e9
lemma aK:G 721423083 H 7:=N false 861 50470 (T (U g8)) e9
lemma Yk:G 14176748365 H 7:=N true 3495782 11 (V (U g8)) e9
lemma Yl:G 7633662400 H 7:=N true 583006 148 (O (T g8)) e9
lemma Ym:G 20406076627 H 7:=N true 25894 861 (U (T g8)) e9
lemma Yn:G 55616474304 H 7:=N false 104163174 3495782 (T (T g8)) e9
lemma Yo:G 7518028231 H 7:=N true 50470 724 (V (T g8)) e9
lemma Yp:G 46903590912 H 7:=N false 25430 50470 (O (V g8)) e9
lemma N4:G 374865942 H 5:=N false 21 21213 (U (V g8)) c0
lemma Ec:G 119304192 H 5:=N false 21332 3 (T (V g8)) c0
lemma N5:G 318844947 H 5:=N false 21853 1365341 (V (V g8)) c0
lemma B6:G 352407573 H 5:=N false 221 861 (O (O g9)) c0
lemma N6:G 357826581 H 5:=N false 277 13149 (U (O g9)) c0
lemma N7:G 374956032 H 5:=N false 832797 570717 (T (O g9)) c0
lemma Ed:G 5058579 H 5:=N false 4 9565 (V (O g9)) c0
lemma Yq:G 391905303 H 7:=N false 853 11 (O (U g9)) e9
lemma Yr:G 391999488 H 7:=N false 13085 725 (U (U g9)) e9
lemma N8:G 119304199 H 7:=N true 789 20 (T (U g9)) e9
lemma Ee:G 323825683 H 7:=N true 17173 157 (V (U g9)) e9
lemma Ef:G 357912597 H 7:=N true 840989 54621 (O (T g9)) e9
lemma Eg:G 374956054 H 7:=N true 13149 8925 (U (T g9)) e9
lemma Eh:G 385970199 H 7:=N false 1365341 203 (T (T g9)) e9
lemma Ei:G 6123543 H 7:=N false 267 13013 (V (T g9)) e9
lemma x0:G 391999511 H 9:=a7 (a8 (U q0)) (E c0 (E N4 (E Ec (E N5 (E B6 (E N6 (E N7 (E Ed (E Yq (E Yr (E N8 (E Ee (E Ef (E Eg (E Eh (E Ei Z)))))))))))))))) (V F0)
lemma x1:G 57996217782 H 9:=N false 36521894 570782 (O (V g9)) x0
lemma B7:G 31146116957 H 9:=N false 46502 724 (U (V g9)) x0
lemma Ej:G 637692288 H 5:=N false 157 583590 (T (V g9)) c0
lemma Ek:G 647495718 H 5:=N false 21 1619878 (V (V g9)) c0
lemma El:G 851971200 H 5:=N false 1099037 37054310 (O (O h5)) c0
lemma Ys:G 647498150 H 7:=N true 578909 571302 (U (O h5)) e9
lemma Em:G 5592384 H 5:=a7 (a9 (T q0)) Z (O F1)
lemma N9:G 6124992 H 6:=a7 (a8 (T q0)) (E Em Z) (U F1)
lemma En:G 886263040 H 6:=N true 9053 46430 (T (O h5)) N9
lemma Eo:G 436314138 H 5:=N false 1373 1361181 (V (O h5)) c0
lemma Yt:G 6656025 H 5:=N false 4 17173 (O (U h5)) c0
lemma Ep:G 460173339 H 8:=a7 (a9 (V q0)) (E Ee (E Fc (E Eo (E Yt Z)))) (T F1)
lemma Yu:G 920128950 H 8:=N false 17109 845670 (U (U h5)) Ep
lemma Yv:G 920346678 H 8:=N false 277 13150 (T (U h5)) Ep
lemma Yw:G 647498112 H 5:=N false 9501 36530086 (V (U h5)) c0
lemma Yx:G 369190272 H 5:=N false 13021 9053 (O (T h5)) c0
lemma Yy:G 852172800 H 5:=N false 17181 583006 (U (T h5)) c0
lemma Yz:G 14380416 H 6:=N false 724 874342 (T (T h5)) N9
lemma Za:G 920350080 H 8:=a7 (a8 (V q0)) (E El (E Ej (E N7 (E En (E Yw (E Yx (E Yy (E Yz Z)))))))) (V F1)
lemma x2:G 218157069 H 5:=N false 29 12 (V (T h5)) c0
lemma Zb:G 218104653 H 5:=N false 29 12 (O (V h5)) s0
lemma Eq:G 352408896 H 5:=N false 221 861 (U (V h5)) s0
lemma x3:G 1864128 H 4:=a7 (a9 (O q1)) Z (O F2)
lemma Zc:G 469876764 H 4:=N true 13149 46365 (T (V h5)) x3
lemma Er:G 486659933 H 8:=a7 (a8 (O q1)) (E B6 (E x2 (E Zb (E Eq (E Zc Z))))) Yg
lemma Zd:G 906194358 H 8:=N false 203 10086 (V (V h5)) Er
lemma Es:G 79059 (B 4094) 5:=a7 (a9 (U q1)) Z (U F2)
lemma Ze:G 79059 (B 4031) 5:=N true 1309 1373 (O (O h6)) Es
lemma f1:G 1311045 (B 4094) 4:=a7 (a8 (U q1)) Z (T F2)
lemma Zf:G 87360 (B 4031) 4:=N true 203 733 (U (O h6)) f1
lemma Zg:G 5591040 (B 4031) 4:=N true 13012 54621 (T (O h6)) f1
lemma e5:G 12483 (B 4094) 4:=a7 (a9 (T q1)) Z (V F2)
lemma Zh:G 1863680 (B 4031) 4:=N true 204 11 (V (O h6)) e5
lemma Zi:G 455 (B 4031) 4:=N true 11 724 (O (U h6)) f1
lemma d0:G 455 (B 4094) 4:=a7 (a8 (T q1)) Z (O F3)
lemma Zj:G 4527168 (B 4031) 4:=N true 212 54621 (U (U h6)) d0
lemma i5:G 1835463 (B 4094) 6:=a7 (a9 (V q1)) (E f1 (E d0 Z)) (U F3)
lemma Zk:G 1835463 (B 4031) 6:=N true 788 724 (T (U h6)) i5
lemma H2:G 4719762 (B 4094) 4:=N false 788 21853 (V (U h6)) e5
lemma e8:G 4981971 (B 4094) 6:=a7 (a8 (V q1)) (E H2 Z) (T F3)
lemma Zl:G 1863687 (B 4031) 6:=N true 50461 20 (O (T h6)) e8
lemma Zm:G 1331520 (B 4031) 4:=N true 13076 11 (U (T h6)) d0
lemma Zn:G 1311045 (B 4031) 4:=N true 788 11 (T (T h6)) d0
lemma B8:G 6125015 (B 4031) 9:=a7 (a9 (O q2)) (E (a4 4031 s1) (E (a4 4031 Ed) (E (a4 4031 H6) (E Ze (E Zf (E Zg (E Zh (E Zi (E Zj (E Zk (E Zl (E Zm (E Zn Z))))))))))))) Yh
lemma Zo:G 6125015 (B 3071) 9:=N false 11 5 (V (T h6)) B8
lemma Zp:X 6125015 (B 3071) 9 []:=t0 [] Zo
lemma Et:G 184549387 (B 4094) 4:=N false 54621 788 (O (V h6)) d0
lemma O0:G 117440519 (B 4094) 4:=N false 54621 11 (U (V h6)) d0
lemma H3:G 83886405 (B 4094) 4:=N false 29 0 (T (V h6)) f1
lemma O1:G 50331843 (B 4094) 4:=N false 861 11 (V (V h6)) f1
lemma Eu:G 845 (B 4094) 4:=N false 0 12 (O (O h7)) d0
lemma Ev:G 184550091 (B 4094) 6:=N false 861 788 (U (O h7)) i5
lemma O2:G 218104653 (B 4094) 6:=N false 29 12 (T (O h7)) i5
lemma H4:G 251659215 (B 4094) 8:=a7 (a8 (O q2)) (E d0 (E Et (E O0 (E H3 (E O1 (E Eu (E Ev (E O2 Z)))))))) Yi
lemma Zq:G 119275975 (B 4031) 8:=N true 21 1309 (V (O h7)) H4
lemma Ew:G 391906775 (B 4031) 9:=a7 (a9 (U q2)) (E Zq Z) (V F3)
lemma Ex:G 6125015 (B 3839) 9:=N false 17109 13013 (O (U h7)) Ew
lemma Zr:X 6125015 (B 3839) 9 [17452565520]:=t0 [17452565520] Ex
lemma Zs:G 402751512 (B 4091) 4:=N false 832861 1103133 (U (U h7)) e5
lemma Zt:G 285282321 (B 4091) 4:=N false 13149 54621 (T (U h7)) e5
lemma Zu:G 318844947 (B 4091) 6:=N false 13021 141 (V (U h7)) e8
lemma Zv:G 436314138 (B 4091) 6:=N false 841053 578909 (O (T h7)) e8
lemma m7:G 715 H 3:=a7 (a8 (U q2)) Z (O F4)
lemma Zw:G 2275 H 3:=N false 2 10150 (U (T h7)) m7
lemma Ey:G 3315 (B 4094) 4:=a7 (a9 (T q2)) (E (a4 4094 Zw) Z) (U F4)
lemma Zx:G 453095424 (B 4091) 4:=N false 13149 55206 (T (T h7)) Ey
lemma Zy:G 110619 (B 4091) 4:=N false 203 9054 (V (T h7)) Ey
lemma k9:G 453095451 (B 4091) 8:=a7 (a8 (T q2)) (E Zs (E Zt (E Zu (E Zv (E Zx (E Zy Z)))))) Yj
lemma Pi:G 20401173715 (B 4031) 8:=N true 845094 139 (O (V h7)) k9
lemma Pj:G 24696157655 (B 4031) 9:=a7 (a9 (V q2)) (E Pi Z) (T F4)
lemma By:G 6125015 (B 3967) 9:=N false 10086 2 (U (V h7)) Pj
lemma Pk:X 6125015 (B 3967) 9 [4363141380,17452565520]:=t0 [4363141380,17452565520] By
lemma Pl:X 6125015 (B 4031) 9 [2181570690,4363141380,17452565520]:=t0 [2181570690,4363141380,17452565520] B8
lemma Pm:G 357826581 (B 4094) 6:=N false 853 11 (T (V h7)) e8
lemma Bz:G 51118083 (B 4094) 4:=N false 853 11 (V (V h7)) f1
lemma Ca:G 119275527 (B 4094) 6:=N false 853 11 (O (O h8)) i5
lemma G8:G 119275975 (B 4094) 8:=a7 (a8 (V q2)) (E i5 (E d0 (E f1 (E O1 (E H3 (E O0 (E Bz (E Ca Z)))))))) (V F4)
lemma Cb:G 391906775 (B 4094) 9:=a7 (a9 (O q3)) (E e8 (E Pm (E G8 Z))) (O F5)
lemma Pn:G 6125015 (B 4087) 9:=N false 17109 13013 (U (O h8)) Cb
lemma Po:X 6125015 (B 4087) 9 [1090785345,2181570690,4363141380,17452565520]:=t0 [1090785345,2181570690,4363141380,17452565520] Pn
lemma L7:G 74898 (B 4094) 4:=N false 11 21853 (T (O h8)) e5
lemma L8:G 90134 (B 4094) 4:=N false 11 349 (V (O h8)) d0
lemma Cc:G 385971671 (B 4094) 9:=a7 (a8 (O q3)) (E O0 (E (a4 4094 Eh) (E Es (E (a4 4094 N5) (E (a4 4094 B6) (E d0 (E O1 (E H3 (E L7 (E L8 Z)))))))))) Os
lemma Pp:G 6125015 (B 4091) 9:=N false 221 13 (O (U h8)) Cc
lemma Pq:X 6125015 (B 4091) 9 [16515072,1090785345,2181570690,4363141380,17452565520]:=t0 [16515072,1090785345,2181570690,4363141380,17452565520] Pp
lemma Cd:G 5857302 (B 4094) 6:=N false 11 349 (U (U h8)) i5
lemma Ce:G 798723 (B 4094) 4:=N false 12 0 (T (U h8)) e5
lemma L9:G 5058579 (B 4094) 6:=N false 11 5 (V (U h8)) e8
lemma l9:G 5059795 (B 4094) 8:=a7 (a9 (U q3)) (E e8 (E H2 (E L7 (E e5 (E Ce (E L9 Z)))))) (U F5)
lemma M0:G 6125015 (B 4094) 9:=a7 (a8 (U q3)) (E d0 (E L8 (E i5 (E Cd (E l9 Z))))) (T F5)
lemma Pr:X 6125015 (B 4094) 9 [258048,16515072,1090785345,2181570690,4363141380,17452565520]:=t0 [258048,16515072,1090785345,2181570690,4363141380,17452565520] M0
lemma Ps:G 5059776 H 4:=N false 12 1373 (O (T h8)) x3
lemma Pt:G 5858688 H 4:=N false 724 13661 (U (T h8)) x3
lemma Cf:G 5591061 H 5:=N false 267 832861 (T (T h8)) s0
lemma Pu:X 6125015 H 9 [63,258048,16515072,1090785345,2181570690,4363141380,17452565520]:=Fo (a9 (T q3)) (E e9 (E Ei (E N9 (E c0 (E H6 (E s1 (E Em (E H5 (E x3 (E Ps (E Pt (E Cf Z)))))))))))) Ot
lemma Pv:X 6125015 H 9 [258048,16515072,1090785345,2181570690,4363141380,17452565520]:=m0 63 (V (T h8)) Pr Pu
lemma Pw:X 6125015 H 9 [16515072,1090785345,2181570690,4363141380,17452565520]:=m0 258048 (O (V h8)) Pq Pv
lemma Px:X 6125015 H 9 [1090785345,2181570690,4363141380,17452565520]:=m0 16515072 (U (V h8)) Po Pw
lemma Py:X 6125015 H 9 [2181570690,4363141380,17452565520]:=m0 1090785345 (T (V h8)) Pl Px
lemma Pz:X 6125015 H 9 [4363141380,17452565520]:=m0 2181570690 (V (V h8)) Pk Py
lemma Qa:X 6125015 H 9 [17452565520]:=m0 4363141380 (O (O h9)) Zr Pz
lemma Qb:X 6125015 H 9 []:=m0 17452565520 (U (O h9)) Zp Qa
lemma Cg:G 6125015 H 9:=u7 Qb
lemma Ch:G 14380470 H 9:=N false 11 22374 (T (O h9)) Cg
lemma Qc:X 920350134 H 10 []:=t1 (a8 (T q3)) (E Eg (E N4 (E N7 (E Ej (E Ek (E El (E Ys (E En (E Yu (E Yv (E Za (E Zd (E Ch Z))))))))))))) Ou
lemma w7:G 920350134 H 10:=u7 Qc
lemma A9:G 31625172829 H 10:=N false 8926 10150 (V (O h9)) w7
lemma w8:G 31632773149 H 10:=N false 270 9566 (O (U h9)) w7
lemma B0:G 58902408576 H 10:=N false 396 21 (U (U h9)) w7
lemma Qd:G 7722845 (B 3071) 9:=N false 11 332 (T (U h9)) B8
lemma Qe:G 5452595205 (B 4094) 4:=N false 3499878 11 (V (U h9)) e5
lemma Qf:G 21810380820 (B 4094) 4:=N false 58718 1357149 (O (T h9)) e5
lemma Qg:G 30064771100 (B 4094) 4:=N false 3762086 1357085 (U (T h9)) d0
lemma Qh:G 27262976025 H 5:=N false 1664870 54557 (T (T h9)) c0
lemma Ci:G 452986587 (B 4094) 7:=a7 (a9 (V q3)) (E Ev Z) (V F5)
lemma Qi:G 486541149 (B 4094) 7:=N false 13 11 (V (T h9)) Ci
lemma Qj:G 31138514781 H 7:=N false 10150 268 (O (V h9)) e9
lemma o2:G 786627 (B 4094) 4:=a7 (a8 (V q3)) Z (O F6)
lemma Qk:G 150995529 (B 4094) 4:=N false 29 788 (U (V h9)) o2
lemma w9:G 31625054045 (B 4094) 9:=a7 (a9 (O q4)) (E O2 (E H3 (E Eu (E Qe (E Qf (E Qg (E (a4 4094 Qh) (E Qi (E (a4 4094 Qj) (E Qk Z)))))))))) Ov
lemma Cj:G 494260253 (B 3071) 9:=N true 0 1357734 (T (V h9)) w9
lemma Ql:X 494262109 (B 3071) 10 []:=t1 (a8 (O q4)) (E Qd (E Cj Z)) (U F6)
lemma M1:G 6657625 (B 3583) 8:=N true 13077 20 (V (V h9)) k9
lemma Qm:G 426086425 (B 3583) 8:=N true 836893 20 (O (O i0)) k9
lemma Qn:X 494262109 (B 3583) 10 [17452565520]:=t1 (a9 (U q4)) (E M1 (E Qm Z)) (T F6)
lemma Qo:G 671091240 (B 4094) 4:=N false 1373 1623462 (U (O i0)) e5
lemma Ck:G 2470 (B 4094) 4:=N false 0 26534 (T (O i0)) d0
lemma Cl:G 687868521 (B 4094) 6:=N false 861 50470 (V (O i0)) e8
lemma Qp:G 788532207 (B 4094) 9:=a7 (a8 (U q4)) (E H4 (E Qo (E Ck (E Cl Z)))) (V F6)
lemma Qq:G 357913941 (B 3839) 9:=N true 17126 203 (O (U i0)) Qp
lemma Qr:X 494262109 (B 3839) 10 [8726282760,17452565520]:=t1 (a9 (T q4)) (E Qq Z) (O F7)
lemma Qs:G 357913920 (B 4031) 8:=N true 836893 11 (U (U i0)) H4
lemma Qt:G 486658077 (B 4031) 8:=N true 853 50525 (T (U i0)) l9
lemma Qu:X 494262109 (B 4031) 10 [4363141380,8726282760,17452565520]:=t1 (a8 (T q4)) (E Qs (E Qt Z)) (U F7)
lemma Cm:G 357912576 H 5:=N false 13085 46429 (V (U i0)) s0
lemma Cn:G 425984025 H 5:=N false 277 1103133 (O (T i0)) c0
lemma Co:G 7722845 H 9:=N false 0 12 (U (T i0)) Cg
lemma Cp:G 3407885 H 3:=N false 788 11 (T (T i0)) m7
lemma Qv:G 187432971 H 5:=N false 853 788 (V (T i0)) s0
lemma M2:G 3461133 H 5:=N false 0 12 (O (V i0)) c0
lemma Qw:G 184550091 H 5:=N false 861 788 (U (V i0)) s0
lemma Qx:G 184594443 H 4:=N true 46429 3 (T (V i0)) x3
lemma Qy:G 184595147 H 6:=a7 (a9 (V q4)) (E Qw (E Qx Z)) (T F7)
lemma Qz:G 187478027 H 6:=N false 12 0 (V (V i0)) Qy
lemma Ra:G 255651855 H 8:=a7 (a8 (V q4)) (E x2 (E N8 (E Cp (E Qv (E M2 (E Qz Z)))))) (V F7)
lemma Rb:G 494143325 H 8:=N true 1309 21 (O (O i1)) Ra
lemma Rc:X 494262109 H 10 [1090785345,4363141380,8726282760,17452565520]:=t1 (a9 (O q5)) (E Eq (E x2 (E B6 (E N6 (E Er (E Ef (E Cm (E Cn (E Co (E Rb Z)))))))))) Ow
lemma Rd:X 494262109 H 10 [4363141380,8726282760,17452565520]:=m0 1090785345 (U (O i1)) Qu Rc
lemma Re:X 494262109 H 10 [8726282760,17452565520]:=m0 4363141380 (T (O i1)) Qr Rd
lemma Rf:X 494262109 H 10 [17452565520]:=m0 8726282760 (V (O i1)) Qn Re
lemma Rg:X 494262109 H 10 []:=m0 17452565520 (O (U i1)) Ql Rf
lemma B1:G 494262109 H 10:=u7 Rg
lemma M3:G 58902405174 H 10:=N false 270 9566 (U (U i1)) B1
lemma G9:G 58888252854 H 10:=N false 158 158 (T (U i1)) B1
lemma B2:G 31632774976 H 10:=N false 396 21 (V (U i1)) B1
lemma Of:X 68719476735 (B 4095) 14 (B 4095):=Fd (k:=11) (a8 (O q5)) (E aJ (E Fc (E O3 (E aK (E Yk (E Yl (E Ym (E Yn (E Yo (E Yp (E x1 (E B7 (E A9 (E w8 (E B0 (E w7 (E M3 (E G9 (E B1 (E B2 Z)))))))))))))))))))) (O (T i1)) Mf
lemma Rh:G 83886405 (B 4079) 4:=N false 349 3 (U (T i1)) f1
lemma Ri:G 100663686 (B 4079) 4:=N false 21341 203 (T (T i1)) f1
lemma Rj:G 117440519 (B 4079) 4:=N false 1365341 203 (V (T i1)) d0
lemma Rk:G 117440960 (B 4079) 4:=N false 21853 3 (O (V i1)) d0
lemma Rl:G 579340416 (B 4079) 4:=N false 341 1664934 (U (V i1)) o2
lemma Rm:G 587204800 (B 4079) 4:=N false 21853 1664934 (T (V i1)) d0
lemma Rn:G 596377600 (B 4079) 4:=N false 21269 1664934 (V (V i1)) d0
lemma Ro:G 647498112 (B 4079) 6:=N false 21269 26022 (O (O i2)) e8
lemma M4:G 664537575 (B 4079) 9:=a7 (a9 (U q5)) (E (a4 4079 O3) (E (a4 4079 Ek) (E Rh (E Ri (E Rj (E Rk (E Rl (E Rm (E Rn (E Ro Z)))))))))) Ox
lemma Rp:G 55629843648 (B 3071) 9:=N true 17301 158 (U (O i2)) M4
lemma Mv:X 68719476735 (B 3071) 14 (B 3071):=b6 (a8 (U q5)) (E (a4 3071 B2) (E (a4 3071 B7) (E (a4 3071 x1) (E Cj (E (a4 3071 x0) (E (a4 3071 B0) (E (a4 3071 G9) (E (a4 3071 A9) (E Rp Z))))))))) Md
lemma Rq:G 16357786575 (B 3839) 9:=N true 1373 21 (T (O i2)) M4
lemma Nk:X 68719476735 (B 3839) 14 (B 3839):=b6 (a9 (T q5)) (E (a4 3839 B0) (E (a4 3839 w7) (E (a4 3839 A9) (E (a4 3839 w8) (E (a4 3839 B2) (E (a4 3839 G9) (E (a4 3839 M3) (E Ex (E Rq Z))))))))) Me
lemma Rr:G 44722028544 (B 3583) 6:=N true 1107230 1107366 (V (O i2)) e8
lemma Rs:G 687868521 (B 3583) 6:=N true 2 1107366 (O (U i2)) e8
lemma Rt:G 47256357632 (B 3583) 8:=N true 17702 832806 (U (U i2)) k9
lemma M5:G 64440241980 H 9:=N false 1619238 53565286 (T (U i2)) x0
lemma Ru:G 681574440 (B 4094) 4:=N false 789 1623462 (V (U i2)) e5
lemma Rv:G 613416996 (B 4094) 4:=N false 789 103638950 (O (T i2)) e5
lemma Rw:G 153354249 (B 4094) 4:=N false 50461 788 (U (T i2)) o2
lemma Rx:G 151031817 (B 4094) 4:=N false 861 788 (T (T i2)) e5
lemma Cq:G 85196805 (B 4094) 4:=N false 50461 11 (V (T i2)) o2
lemma Ry:G 10649640 (B 4094) 4:=N false 12 1623462 (O (V i2)) e5
lemma Rz:G 2396169 (B 4094) 4:=N false 12 788 (U (V i2)) e5
lemma M6:G 630456357 (B 4094) 6:=N false 853 742 (T (V i2)) e8
lemma Cr:G 698613801 (B 4094) 6:=N false 853 50470 (V (V i2)) e8
lemma Sa:G 9699365 H 3:=N false 17172 833446 (O (O g0)) m7
lemma Sb:G 755159085 (B 4094) 6:=a7 (a8 (T q5)) (E (a4 4094 x2) Z) (O F8)
lemma Sc:G 11714604 H 5:=N false 0 1623974 (U (O g0)) c0
lemma Sd:G 6555225 (B 4094) 6:=N false 0 788 (T (O g0)) e8
lemma Se:G 7079643 (B 4094) 7:=a7 (a9 (V q5)) (E e8 (E (a4 4094 m7) (E Sd Z))) (U F8)
lemma Sf:G 766771245 (B 4094) 7:=N false 853 742 (V (O g0)) Se
lemma Sg:G 9584676 H 3:=N true 17172 845734 (O (U g0)) m7
lemma Cs:G 1755 (B 4094) 4:=a7 (a8 (V q5)) (E (a4 4094 m7) Z) (T F8)
lemma Sh:G 754974765 (B 4094) 4:=N false 54621 742 (U (U g0)) Cs
lemma Si:G 6815770 H 3:=N false 788 341 (T (U g0)) m7
lemma Sj:G 2883595 H 3:=N false 788 0 (V (U g0)) m7
lemma Sk:G 6555225 H 5:=N false 267 1103133 (O (T g0)) c0
lemma Sl:G 7079643 H 6:=a7 (a9 (O q6)) (E H6 (E m7 (E Si (E Sj (E Sk Z))))) (V F8)
lemma Sm:G 11980845 H 6:=N false 267 833446 (U (T g0)) Sl
lemma Sn:G 83906565 H 3:=N true 1365341 203 (T (T g0)) m7
lemma r6:G 766955565 (B 4094) 9:=a7 (a8 (O q6)) (E (a4 4094 Cp) (E (a4 4094 M2) (E (a4 4094 x2) (E Ru (E Rv (E Rw (E Rx (E Cq (E Ry (E Rz (E M6 (E Cr (E (a4 4094 Sa) (E Sb (E (a4 4094 Sc) (E Sf (E (a4 4094 Sg) (E Sh (E (a4 4094 Sm) (E (a4 4094 Sn) Z)))))))))))))))))))) Oy
lemma So:G 62159588985 (B 3583) 9:=N true 36530086 17766 (V (T g0)) r6
lemma Nc:X 68719476735 (B 3583) 14 (B 3583):=b6 (a9 (U q6)) (E (a4 3583 w8) (E (a4 3583 B7) (E M1 (E Rr (E Rs (E Rt (E (a4 3583 M5) (E So Z)))))))) (O F9)
lemma Sp:G 704645802 (B 2047) 6:=N true 0 1623462 (O (V g0)) e8
lemma Sq:G 45812809728 (B 2047) 6:=N true 25366 1623462 (U (V g0)) e8
lemma Sr:G 53687299250 (B 2047) 8:=N true 845094 9630 (T (V g0)) k9
lemma Ss:G 47256354860 (B 2047) 8:=N true 104425382 53307302 (V (V g0)) k9
lemma Su:G 50175937408 (B 2047) 9:=N true 1631654 1632166 (O (O g1)) r6
lemma Sv:G 988286650 (B 2047) 9:=N true 46374 104421286 (U (O g1)) r6
lemma Mo:X 68719476735 (B 2047) 14 (B 2047):=b6 (a8 (U q6)) (E (a4 2047 M5) (E (a4 2047 x1) (E Sp (E Sq (E Sr (E Ss (E Su (E Sv Z)))))))) (U F9)
lemma Sw:G 16357847040 (B 4091) 8:=N false 25502 21 (T (O g1)) k9
lemma Sx:G 855850176 (B 4091) 8:=N false 2 158 (V (O g1)) k9
lemma Sy:G 664694784 (B 4091) 8:=N false 268 608166 (O (U g1)) k9
lemma Oc:X 68719476735 (B 4091) 14 (B 4091):=b6 (a9 (T q6)) (E (a4 4091 Ch) (E (a4 4091 Co) (E (a4 4091 A9) (E (a4 4091 w8) (E k9 (E (a4 4091 B0) (E Sw (E Sx (E Sy Z))))))))) (T F9)
lemma Ct:G 426086425 (B 4094) 8:=N false 13 788 (U (U g1)) l9
lemma Sz:G 988286650 (B 4094) 9:=N false 725 1631654 (T (U g1)) r6
lemma M7:G 4792338 (B 4094) 4:=N false 11 21853 (V (U g1)) o2
lemma M8:G 5324820 (B 4094) 4:=N false 11 21341 (O (T g1)) f1
lemma Cu:G 340787220 (B 4094) 4:=N false 789 1357149 (U (T g1)) e5
lemma Cv:G 374867350 (B 4094) 7:=a7 (a8 (T q6)) (E H2 (E (a4 4094 N4) (E (a4 4094 H5) (E Cu Z)))) (V F9)
lemma Ta:G 369100182 H 4:=N false 13021 9053 (T (T g1)) x3
lemma r7:G 374957462 (B 4094) 9:=a7 (a9 (V q6)) (E L7 (E L8 (E H2 (E Cd (E M7 (E M8 (E Cv (E (a4 4094 Ta) Z)))))))) Oz
lemma Tb:G 40812308902 (B 4094) 9:=N false 742 38 (V (T g1)) r7
lemma Oe:X 68719476735 (B 4094) 14 (B 4094):=b6 (a8 (V q6)) (E M0 (E (a4 4094 M5) (E w9 (E r6 (E Ct (E Sz (E Tb Z))))))) (O D2)
lemma Tc:G 54526160000 (B 4093) 8:=N false 9054 583070 (O (V g1)) l9
lemma Td:G 7635497408 (B 4093) 9:=N false 574814 1094941 (U (V g1)) r7
lemma Te:G 7518056903 (B 4093) 9:=N false 571302 17181 (T (V g1)) r7
lemma Tf:G 62159588985 (B 4093) 9:=N false 570718 1132454 (V (V g1)) r6
lemma Od:X 68719476735 (B 4093) 14 (B 4093):=b6 (a9 (O q7)) (E (a4 4093 w7) (E (a4 4093 A9) (E (a4 4093 x1) (E Tc (E Td (E Te (E Tf Z))))))) (U D2)
lemma Tg:G 647651366 (B 4087) 8:=N false 269 583078 (O (O g2)) l9
lemma Th:G 60144455224 (B 4087) 9:=N false 1095078 3757990 (U (O g2)) r7
lemma Ti:G 323826899 (B 4087) 9:=N false 277 205 (T (O g2)) r7
lemma Tj:G 49085153325 (B 4087) 9:=N false 17766 17694 (V (O g2)) r6
lemma Ob:X 68719476735 (B 4087) 14 (B 4087):=b6 (a8 (O q7)) (E (a4 4087 w8) (E (a4 4087 B2) (E (a4 4087 x1) (E Tg (E Th (E Ti (E Tj Z))))))) (T D2)
lemma Tk:G 14176801600 (B 4063) 8:=N false 1628006 50461 (O (U g2)) l9
lemma Tl:G 53700406450 (B 4063) 9:=N false 1619238 87910 (U (U g2)) r7
lemma Tm:G 20719940819 (B 4063) 9:=N false 1631582 13141 (T (U g2)) r7
lemma Tn:G 50175937408 (B 4063) 9:=N false 104421286 25494 (V (U g2)) r6
lemma Nz:X 68719476735 (B 4063) 14 (B 4063):=b6 (a9 (U q7)) (E (a4 4063 w8) (E (a4 4063 B0) (E (a4 4063 B7) (E Tk (E Tl (E Tm (E Tn Z))))))) (V D2)
lemma Cw:G 31625052189 (B 4079) 8:=N false 1660774 836893 (O (T g2)) k9
lemma To:G 647653760 (B 4079) 8:=N false 21204 230 (U (T g2)) l9
lemma Tp:G 852176000 (B 4079) 8:=N false 331 1398630 (T (T g2)) l9
lemma Tq:G 27263078425 (B 4079) 8:=N false 21342 17172 (V (T g2)) l9
lemma Tr:G 14176800781 (B 4079) 8:=N false 86861670 13021 (O (V g2)) l9
lemma Oa:X 68719476735 (B 4079) 14 (B 4079):=b6 (a8 (U q7)) (E (a4 4079 B1) (E M4 (E (a4 4079 M3) (E (a4 4079 G9) (E (a4 4079 B2) (E Cw (E To (E Tp (E Tq (E Tr Z)))))))))) (O D3)
lemma Ts:G 16357848000 (B 4031) 9:=N true 1631582 87974 (U (V g2)) w9
lemma Tt:G 460173339 (B 4031) 9:=N true 21 1958 (T (V g2)) w9
lemma Ny:X 68719476735 (B 4031) 14 (B 4031):=b6 (a9 (T q7)) (E (a4 4031 B7) (E Ew (E Ts (E Tt Z)))) (U D3)
lemma Tu:G 7633633735 (B 3967) 8:=N true 9566 9501 (V (V g2)) H4
lemma Tv:G 55616683200 (B 3967) 9:=N true 9566 166 (O (O g3)) w9
lemma Tw:G 664694823 (B 3967) 9:=N true 277 608102 (U (O g3)) w9
lemma Nr:X 68719476735 (B 3967) 14 (B 3967):=b6 (a8 (T q7)) (E (a4 3967 x1) (E Tu (E Tv (E Tw Z)))) (T D3)
lemma Tx:G 596377600 (B 3967) 4:=N true 17173 10150 (T (O g3)) f1
lemma Ty:G 13107250 (B 3967) 4:=N true 17172 578910 (V (O g3)) o2
lemma Tz:G 9175075 (B 3967) 4:=N true 17172 10150 (O (U g3)) o2
lemma Ua:G 3250 (B 3967) 4:=N true 2 583006 (U (U g3)) e5
lemma Ub:G 587204835 (B 3967) 6:=N true 9565 10150 (T (U g3)) i5
lemma Uc:G 851971200 (B 3967) 6:=N true 17236 578910 (V (U g3)) e8
lemma Ud:G 13110450 (B 3967) 6:=N true 17181 578910 (O (T g3)) e8
lemma Ue:G 920128896 (B 3967) 8:=N true 578909 570718 (U (T g3)) l9
lemma Uf:G 654313959 (B 3967) 8:=N true 9565 608166 (T (T g3)) G8
lemma Cx:G 391906775 (B 3967) 9:=N false 17237 9045 (V (T g3)) B8
lemma Ug:G 11537196 (B 4094) 6:=N false 0 1623974 (O (V g3)) i5
lemma Uh:G 3408717 (B 4094) 6:=N false 0 12 (U (V g3)) i5
lemma Ui:G 766774125 (B 4094) 9:=a7 (a9 (V q7)) (E Cl (E O2 (E Cr (E M6 (E Ug (E Uh Z)))))) (V D3)
lemma Uj:G 869010675 (B 3967) 9:=N true 1095014 158 (T (V g3)) Ui
lemma Uk:G 8915106 (B 4094) 4:=N false 0 1664934 (V (V g3)) o2
lemma Ul:G 9963942 (B 4094) 6:=N false 0 26534 (O (O g4)) i5
lemma Um:G 587204835 H 5:=N false 9053 37316518 (U (O g4)) s0
lemma Un:G 664537575 (B 4094) 9:=a7 (a8 (V q7)) (E Ck (E M6 (E G8 (E Uk (E Ul (E (a4 4094 Um) Z)))))) (O D4)
lemma Uo:G 664537575 (B 3967) 9:=N true 612198 608166 (T (O g4)) Un
lemma Up:G 187432971 (B 4094) 6:=N false 853 788 (V (O g4)) i5
lemma Uq:G 460173339 (B 4094) 9:=a7 (a9 (O q8)) (E (a4 4094 Eo) (E (a4 4094 N5) (E M7 (E Et (E Ct (E L9 (E Up Z))))))) (U D4)
lemma Ur:G 920128950 (B 3967) 9:=N true 157 9566 (O (U g4)) Uq
lemma B3:G 937168375 (B 3967) 11:=a7 (a8 (O q8)) (E (a4 3967 O3) (E Tx (E Ty (E Tz (E Ua (E Ub (E Uc (E Ud (E Ue (E Uf (E Cx (E Uj (E Uo (E Ur Z)))))))))))))) Pa
lemma H0:G 33806092255 (B 4031) 11:=N false 158 158 (U (U g4)) B3
lemma Nx:X 68719476735 (B 4030) 14 (B 4030):=b6 (a9 (U q8)) (E (c2 (T (U g4)) H0) Z) (T D4)
lemma Nw:X 68719476735 (B 4029) 14 (B 4029):=b6 (a8 (U q8)) (E (c2 (V (U g4)) H0) Z) (V D4)
lemma Us:G 99864 (B 4091) 4:=N false 203 1103133 (O (T g4)) e5
lemma Cy:G 30534533148 (B 3567) 5:=a7 (a9 (T q8)) Z (O D5)
lemma Ut:G 7456512 (B 3579) 5:=N true 54621 833446 (U (T g4)) Cy
lemma B4:G 419532825 (B 3567) 7:=a7 (a8 (T q8)) Z (U D5)
lemma Uu:G 104025 (B 3069) 7:=N false 13085 29 (T (T g4)) B4
lemma Uv:G 120669 (B 3069) 8:=a7 (a9 (V q8)) (E Uu Z) (T D5)
lemma Uw:G 120669 (B 3579) 8:=N false 139 349 (V (T g4)) Uv
lemma Ux:G 184549387 (B 3583) 4:=N true 21853 4 (O (V g4)) f1
lemma Uy:G 425984025 (B 3583) 6:=N true 17172 17237 (U (V g4)) e8
lemma M9:G 460062747 (B 3567) 8:=a7 (a8 (V q8)) (E (c2 (T (V g4)) Ux) (E (c2 (V (V g4)) Uy) Z)) (V D5)
lemma Uz:G 7720989 (B 3579) 8:=N false 21 331 (O (O f3)) M9
lemma Cz:G 30534647836 (B 3567) 8:=a7 (a9 (O q9)) (E Cy Z) Pb
lemma Va:G 7722816 (B 3579) 8:=N true 54621 14246 (U (O f3)) Cz
lemma r8:G 7722845 (B 3579) 10:=a7 (a8 (O q9)) (E (c2 (T (O f3)) M1) (E (a4 3579 M2) (E (c2 (V (O f3)) Us) (E Ut (E Uw (E Uz (E Va Z))))))) Pc
lemma Vb:G 24696157655 (B 4027) 10:=N false 10150 140 (O (U f3)) r8
lemma Nv:X 68719476735 (B 4027) 14 (B 4027):=b6 (a9 (U q9)) (E Vb Z) (O D6)
lemma Da:G 5324820 (B 3071) 4:=N true 12 1357149 (U (U f3)) d0
lemma Db:G 5592384 (B 3063) 7:=a7 (a8 (U q9)) Z (U D6)
lemma Dc:G 340787220 (B 4087) 4:=N false 17173 13149 (T (U f3)) e5
lemma Vc:G 5591061 (B 4087) 6:=N false 267 832861 (V (U f3)) i5
lemma Vd:G 357912576 (B 3063) 6:=a7 (a9 (T q9)) Z (T D6)
lemma Ve:G 357912597 (B 3063) 8:=a7 (a8 (T q9)) (E (c2 (O (T f3)) Da) (E (c2 (U (T f3)) Dc) (E (c2 (T (T f3)) Vc) (E Vd Z)))) (V D6)
lemma Vf:G 340788480 (B 4087) 4:=N false 277 13149 (V (T f3)) e5
lemma Vg:G 5506368 (B 3071) 4:=N true 148 1365341 (O (V f3)) f1
lemma Dd:G 5244180 (B 4087) 4:=N false 268 13149 (U (V f3)) o2
lemma Vh:G 357827925 (B 3063) 8:=a7 (a9 (V q9)) (E (c2 (U (T f3)) Dc) (E (c2 (T (V f3)) Vf) (E (c2 (V (V f3)) Vg) (E (c2 (O (O f6)) Dd) Z)))) (O D7)
lemma H1:G 357913941 (B 3063) 10:=a7 (a8 (V q9)) (E (c2 (O (T f3)) Da) (E Db (E Ve (E Vh Z)))) (U D7)
lemma Vi:G 22554170709 (B 4023) 10:=N false 742 5 (U (O f6)) H1
lemma Nu:X 68719476735 (B 4023) 14 (B 4023):=b6 (a9 (O p4)) (E Vi Z) (T D7)
lemma Nt:X 68719476735 (B 4015) 14 (B 4015):=b6 (a8 (O p4)) (E (c2 (T (O f6)) H0) Z) (V D7)
lemma Ns:X 68719476735 (B 3999) 14 (B 3999):=b6 (a9 (U p4)) (E (c2 (V (O f6)) H0) Z) (O D8)
lemma Nq:X 68719476735 (B 3966) 14 (B 3966):=b6 (a8 (U p4)) (E (c2 (O (U f6)) B3) Z) (U D8)
lemma Np:X 68719476735 (B 3965) 14 (B 3965):=b6 (a9 (T p4)) (E (c2 (U (U f6)) B3) Z) (T D8)
lemma Vj:G 6125015 (B 3963) 10:=N false 0 12 (T (U f6)) r8
lemma No:X 68719476735 (B 3963) 14 (B 3963):=b6 (a8 (T p4)) (E Vj Z) (V D8)
lemma Nn:X 68719476735 (B 3959) 14 (B 3959):=b6 (a9 (V p4)) (E (c2 (V (U f6)) B3) Z) (O D9)
lemma Nm:X 68719476735 (B 3951) 14 (B 3951):=b6 (a8 (V p4)) (E (c2 (O (T f6)) B3) Z) (U D9)
lemma Vk:G 23628178838 (B 3935) 10:=N false 571302 333 (U (T f6)) H1
lemma Nl:X 68719476735 (B 3935) 14 (B 3935):=b6 (a9 (O p5)) (E Vk Z) (T D9)
lemma Vl:G 5592405 (B 4094) 7:=a7 (a8 (O p5)) (E f1 (E (a4 4094 s1) (E (a4 4094 Cf) (E M8 Z)))) (V D9)
lemma N0:G 392000983 (B 4094) 11:=a7 (a9 (U p5)) (E f1 (E Cu (E r7 (E (a4 4094 x0) (E Cb (E Cc (E Ca (E L9 (E e8 (E Cv (E i5 (E Cq (E M0 (E G8 (E l9 (E Bz (E M8 (E M7 (E Ce (E Vl Z)))))))))))))))))))) Pd
lemma Nj:X 68719476735 (B 3838) 14 (B 3838):=b6 (a8 (U p5)) (E (c2 (T (T f6)) N0) Z) (O E0)
lemma Vm:G 117440967 (B 3837) 7:=N false 13149 50461 (V (T f6)) Db
lemma Vn:G 100688256 H 3:=N true 21853 3 (O (V f6)) m7
lemma Vo:G 100663686 (B 3839) 4:=N true 21853 3 (U (V f6)) d0
lemma Vp:G 455 (B 4093) 4:=N false 2 2 (T (V f6)) d0
lemma Vq:G 83906880 (B 3839) 4:=N true 21213 203 (V (V f6)) d0
lemma Vr:G 117469632 (B 3839) 6:=N true 21213 13012 (O (O g5)) i5
lemma Vs:G 83886405 (B 3839) 4:=N true 1365341 203 (U (O g5)) d0
lemma Vt:G 117440960 (B 3839) 4:=N true 1365341 13012 (T (O g5)) f1
lemma De:G 117469639 (B 3837) 9:=a7 (a9 (T p5)) (E Vm (E (a4 3837 Vn) (E (c2 (V (O g5)) Vo) (E (c2 (O (U g5)) Vp) (E (c2 (U (U g5)) Vq) (E (c2 (T (U g5)) Vr) (E (c2 (V (U g5)) Vs) (E (c2 (O (T g5)) Vt) Z)))))))) Pe
lemma Vu:G 251720655 (B 3837) 10:=a7 (a8 (T p5)) (E De Z) (U E0)
lemma Ni:X 68719476735 (B 3837) 14 (B 3837):=b6 (a9 (V p5)) (E Vu Z) (T E0)
lemma Df:G 392000983 (B 4091) 11:=N false 221 13 (U (T g5)) N0
lemma Nh:X 68719476735 (B 3835) 14 (B 3835):=b6 (a8 (V p5)) (E (c2 (T (T g5)) Df) Z) (V E0)
lemma Vv:G 25088061440 (B 3831) 10:=N false 845085 574813 (V (T g5)) r8
lemma Ng:X 68719476735 (B 3831) 14 (B 3831):=b6 (a9 (O p6)) (E Vv Z) (O E1)
lemma Vw:G 25087967255 (B 3823) 10:=N false 58726 21268 (O (V g5)) r8
lemma Nf:X 68719476735 (B 3823) 14 (B 3823):=b6 (a8 (O p6)) (E Vw Z) (U E1)
lemma Vx:G 14176800768 (B 3807) 7:=N false 53303142 17757 (U (V g5)) B4
lemma Vy:G 22900987200 (B 3807) 8:=N true 8926 21789 (T (V g5)) M9
lemma Vz:G 30064885760 (B 3839) 4:=N true 1632166 205 (V (V g5)) f1
lemma Wa:G 21474919680 (B 3839) 4:=N true 26534 13149 (O (O g6)) d0
lemma Wb:G 30064887552 (B 3807) 7:=a7 (a9 (U p6)) (E (c2 (U (O g6)) Vz) (E (c2 (T (O g6)) Wa) Z)) (T E1)
lemma Wc:G 31625172800 (B 3807) 10:=a7 (a8 (U p6)) (E Vx (E Vy (E Wb Z))) (V E1)
lemma Nd:X 68719476735 (B 3807) 14 (B 3807):=b6 (a9 (T p6)) (E Wc Z) (O E2)
lemma Wd:G 6293016 (B 4087) 4:=N false 17172 1103133 (V (O g6)) e5
lemma N1:G 7341852 (B 3063) 7:=a7 (a8 (T p6)) (E (c2 (O (O f6)) Dd) (E (c2 (O (U g6)) Wd) Z)) (U E2)
lemma Dg:G 477103900 (B 3063) 8:=a7 (a9 (V p6)) (E N1 Z) (T E2)
lemma We:G 954207800 (B 3582) 8:=N false 4 1437 (U (U g6)) Dg
lemma Wf:G 956305017 (B 3582) 8:=N true 836893 918 (T (U g6)) Dg
lemma Wg:G 698613801 (B 3582) 7:=N false 17237 571302 (V (U g6)) N1
lemma Wh:G 6555225 (B 3582) 7:=N false 4 8925 (O (T g6)) N1
lemma Wi:G 971247225 (B 3582) 10:=a7 (a8 (V p6)) (E We (E Wf (E Wg (E Wh Z)))) (V E2)
lemma Nb:X 68719476735 (B 3582) 14 (B 3582):=b6 (a9 (O p7)) (E Wi Z) (O E3)
lemma Wj:G 7722845 (B 3581) 10:=N false 11 5 (U (T g6)) r8
lemma Na:X 68719476735 (B 3581) 14 (B 3581):=b6 (a8 (O p7)) (E Wj Z) (U E3)
lemma Mz:X 68719476735 (B 3579) 14 (B 3579):=b6 (a9 (U p7)) (E r8 Z) (T E3)
lemma Wk:G 31146235712 (B 3575) 10:=N false 1619238 213 (T (T g6)) r8
lemma My:X 68719476735 (B 3575) 14 (B 3575):=b6 (a8 (U p7)) (E Wk Z) (V E3)
lemma Wl:G 14176800768 (B 3567) 7:=N false 25502 21 (V (T g6)) B4
lemma Wm:G 31625170973 (B 3567) 10:=a7 (a9 (T p7)) (E B4 (E Cz (E (c2 (O (V g6)) Cw) (E Wl Z)))) (O E4)
lemma Mx:X 68719476735 (B 3567) 14 (B 3567):=b6 (a8 (T p7)) (E Wm Z) (U E4)
lemma Wn:G 30072227612 (B 3551) 10:=N false 571302 21341 (U (V g6)) H1
lemma Mw:X 68719476735 (B 3551) 14 (B 3551):=b6 (a9 (V p7)) (E Wn Z) (T E4)
lemma Mu:X 68719476735 (B 3070) 14 (B 3070):=b6 (a8 (V p7)) (E (c2 (T (V g6)) N0) Z) (V E4)
lemma Wo:G 385971671 (B 3069) 10:=N false 13021 8989 (V (V g6)) r8
lemma Mt:X 68719476735 (B 3069) 14 (B 3069):=b6 (a9 (O p8)) (E Wo Z) (O E5)
lemma Ms:X 68719476735 (B 3067) 14 (B 3067):=b6 (a8 (O p8)) (E (c2 (O (O g7)) Df) Z) (U E5)
lemma Mr:X 68719476735 (B 3063) 14 (B 3063):=b6 (a9 (U p8)) (E H1 Z) (T E5)
lemma Wp:G 419532825 (B 3055) 7:=N false 3 29 (U (O g7)) B4
lemma Wq:G 357912597 (B 3055) 8:=N true 836893 20 (T (O g7)) M9
lemma Wr:G 477216796 (B 3071) 7:=N true 11 21269 (V (O g7)) Ci
lemma Ws:G 419532800 (B 3071) 4:=N true 1357149 1365277 (O (U g7)) e5
lemma Dh:G 494260253 (B 3055) 10:=a7 (a8 (U p8)) (E (a4 3055 Cn) (E (a4 3055 Cm) (E (a4 3055 N6) (E Wp (E Wq (E (c2 (U (U g7)) Wr) (E (c2 (T (U g7)) Ws) Z))))))) Pf
lemma Wt:G 31632654365 (B 3055) 10:=N false 22 20 (V (U g7)) Dh
lemma Wu:G 66537652285 (B 3055) 11:=a7 (a9 (T p8)) (E Wt Z) (V E5)
lemma Mq:X 68719476735 (B 3055) 14 (B 3055):=b6 (a8 (T p8)) (E Wu Z) (O E6)
lemma Wv:G 29451091968 (B 3039) 9:=N true 17238 9044 (O (T g7)) De
lemma Mp:X 68719476735 (B 3039) 14 (B 3039):=b6 (a9 (V p8)) (E Wv Z) (U E6)
lemma Ww:G 51118083 (B 3967) 4:=N true 17173 2 (U (T g7)) d0
lemma Wx:G 117440960 (B 3967) 4:=N true 9565 148 (T (T g7)) f1
lemma Wy:G 100687878 (B 3967) 4:=N true 13149 139 (V (T g7)) d0
lemma Wz:G 100663686 (B 3967) 4:=N true 578909 139 (O (V g7)) d0
lemma Xa:G 50331843 (B 3967) 4:=N true 9565 2 (U (V g7)) d0
lemma Xb:G 374957440 (B 3967) 8:=N true 17108 203 (T (V g7)) k9
lemma Xc:G 385971671 (B 3967) 9:=N false 13021 141 (V (V g7)) B8
lemma Xd:G 100687878 (B 4091) 4:=N false 13021 2 (a9 (O i8)) f1
lemma Xe:G 90134 (B 4091) 4:=N false 203 9053 (a9 (a8 (O i8))) d0
lemma Xf:G 114716 (B 4091) 4:=N false 203 269 (a8 (a8 (O i8))) d0
lemma Xg:G 486658048 (B 4091) 4:=N false 13149 733 (O (U i8)) Cs
lemma Xh:G 369188886 (B 4091) 6:=N false 13021 9053 (U (U i8)) i5
lemma Di:G 520220703 (B 4091) 9:=a7 (a8 (V p8)) (E (a4 4091 x2) (E (a4 4091 B6) (E k9 (E Xd (E Xe (E Xf (E Xg (E Xh Z)))))))) Pg
lemma Xi:G 323826899 (B 3967) 9:=N true 13077 11 (T (U i8)) Di
lemma Xj:G 374957462 (B 3967) 9:=N true 17108 203 (V (U i8)) Di
lemma Xk:G 1864135 H 6:=a7 (a9 (O p9)) (E c0 (E s0 Z)) (T E6)
lemma Xl:G 323826880 H 6:=N false 21268 21853 (O (T i8)) Xk
lemma Xm:G 392000983 (B 3967) 11:=Fv (a8 (O p9)) (E (a4 3967 N8) (E (a4 3967 Ec) (E (a4 3967 H5) (E (a4 3967 c0) (E (a4 3967 s0) (E By (E (a4 3967 x0) (E Cx (E Ww (E Wx (E Wy (E Wz (E Xa (E Xb (E Xc (E Xi (E Xj (E (a4 3967 Xl) Z)))))))))))))))))) Ph
lemma B5:G 57996438966 (B 2047) 11:=N false 1095078 54089574 (U (T i8)) Xm
lemma Mn:X 68719476735 (B 2046) 14 (B 2046):=b6 (a9 (U p9)) (E (c2 (T (T i8)) B5) Z) (V E6)
lemma Mm:X 68719476735 (B 2045) 14 (B 2045):=b6 (a8 (U p9)) (E (c2 (V (T i8)) B5) Z) (O E7)
lemma Ml:X 68719476735 (B 2043) 14 (B 2043):=b6 (a9 (T p9)) (E (c2 (O (V i8)) B5) Z) (U E7)
lemma Mk:X 68719476735 (B 2039) 14 (B 2039):=b6 (a8 (T p9)) (E (c2 (U (V i8)) B5) Z) (T E7)
lemma Xn:G 664694823 (B 2031) 10:=N true 276 836902 (T (V i8)) Dh
lemma Mj:X 68719476735 (B 2031) 14 (B 2031):=b6 (a9 (V p9)) (E Xn Z) (V E7)
lemma Mi:X 68719476735 (B 2015) 14 (B 2015):=b6 (a8 (V p9)) (E (c2 (V (V i8)) B5) Z) Ld
abbrev T3:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev T4:List F:=o9 68719476735 27980548430 [] H
abbrev J3:List (List F):=T4.sublists.filter (fun l=>f7 68719476735 [] l&&e2 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 14 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Iq:J3.all (fun l=>T3.any (fun m=>l.map F.tt==B m))=true:=Eq.refl true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gv:H.all (fun x=>(Nat.land x 68719476735==x)&&(x != 0)&&(x != 68719476735))=true:=Eq.refl true
theorem Gc {m:ℕ} (h:X 68719476735 (B m) 14 (B m)) (zs:List ℕ)
  (hk:zs.length ≤ 14) :
  ¬i7 (b2 68719476735) (c4 68719476735) 27980548430 true 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&68719476735=x/\x≠0/\x≠68719476735:=by
  have hp:=List.all_eq_true.mp Gv x (R6 H m x hx)
  simpa [Bool.and_eq_true,c9,and_assoc] using hp
 apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Je
  (every:∀ m ∈ T3,X 68719476735 (B m) 14 (B m)):C6 68719476735 14:=by
 apply P5
 apply u7
 have chkF:Y 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 14 []=true:=Eq.refl true
 have chk:n6 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 14 []=true :=
  (x6 68719476735 27980548430 40738928305 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0 0 14 []).symm ▸ chkF
 apply Gz (C2 (A:=H) chk) Z
 intro l hl zs hz hp
 have hl':l ∈ J3:=by simpa only [J3,T4,y0] using hl
 have h:=List.all_eq_true.mp Iq l hl'
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Gc (every m hm) zs hz hp
lemma Iy:C6 68719476735 14:=Je (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mi (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mj (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mk (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Ml (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mm (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mn (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mo (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mp (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mq (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mr (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Ms (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mt (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mu (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mv (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mw (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mx (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) My (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Mz (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Na (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nb (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nc (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nd (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nf (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Ng (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nh (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Ni (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nj (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nk (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nl (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nm (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nn (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) No (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Np (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nq (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nr (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Ns (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nt (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nu (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nv (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nw (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nx (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Ny (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Nz (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Oa (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Ob (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Oc (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Od (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Oe (E (P:=fun m:ℕ=>X 68719476735 (B m) 14 (B m)) Of Z)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,K5 g)
  (hnc:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11484298330:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,d1 c5 (N3 c5) (b9 n9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Kn i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:b9 n9 i=0
      . exact Or.inl hx0
      . by_cases hx1:b9 n9 i=c5
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Jb T7 (Nat.le_of_not_lt h))
 have hfin:b9 (A4 C.gates n9) C.output=d5:=by
  rw [← Km,b9,Jm,List.map_map]
  congr 1;unfold n9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hnc':(C.gates.filter k5).length ≤ (if true then 1 else 0):=by
  rw [← Fr C]
  exact hnc
 have hb:=I5 (Jo C.gates hF I3.1 I3.2.1 true 12 n9 (N3 c5) hnc' T7 Mb hinv C.output hfin) hs
 rw [← I3.2.2] at hb
 exact Iy hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Oi (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hnc:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (11484298330:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.L_meta_171519.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hnc (by omega) hr
end PEqualNP.Outside.L_meta_171519
open PEqualNP.Outside.L_meta_171519 in
theorem PEqualNP.Outside.L_meta_171519 : ¬ ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11484298330 (6 * i.val + j.val)) C)) := by
  rintro ⟨C, hb, hrb, hnc, hsz, hr⟩
  have hlb := Oi C hb hrb hnc hr
  omega
