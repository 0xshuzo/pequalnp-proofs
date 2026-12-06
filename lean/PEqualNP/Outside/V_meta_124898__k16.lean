import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124898__k16_aux
-- Contributor: bose317 (github.com/bose317), with OpenAI Codex.
-- L-meta-124898. Exact minimum of 16 gates with at most one NOT.
-- New work: 16-gate witness, 49 input sets, 15-gate exclusion and compressed certificates.
-- Based on bose317, L-meta-125027, PR #182864, and grayboywilliams, L-meta-124762, PR #181483.
-- Earlier projection banks: PRs #180777, #180062, #180044, #180024 and #180029.
-- We also prove simultaneous projection tests and validate smaller subproblems for costly rules.
-- 
--   SPDX-License-Identifier: Apache-2.0
--   Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
--   PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
--   and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
--   extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT5-Lawine).
--   Adapted from PEqualNP/Outside/V_meta_124718__k15.lean, Apache-2.0.
--   Projection veto checker adapted from bose317's V_meta_125399__k14.lean.
--   Extension proof adapted from bose317's V_meta_125399__k14.lean (Apache-2.0).
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev ac:=Bool
abbrev ad:=Finset
lemma ae:(false=true)=False:=Bool.false_eq_true
lemma af(a b:Bool):((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma ag{a b:Bool}:((a&&b)=true)↔(a=true/\b=true):=Bool.and_eq_true_iff
lemma ah(a b:Bool):((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma ai:(!true)=false:=rfl
lemma aj:(!false)=true:=rfl
lemma ak(b:Bool):(true&&b)=b:=Bool.true_and b
lemma al(b:Bool):(false&&b)=false:=Bool.false_and b
lemma an(b:Bool):(true||b)=true:=Bool.true_or b
lemma ao(b:Bool):(false||b)=b:=Bool.false_or b
lemma ap(b:Bool):(b&&true)=b:=Bool.and_true b
lemma aq{α:Type*}{l1 l2:List α}{p:α->Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma au(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aF{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aN{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->Bool}:[].any p=false:=rfl
lemma bd{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma be{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bf{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bg{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma bh{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bi{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bj{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bk(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bl(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bn(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bo(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bp{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bq(b:Bool):(b||false)=b:=Bool.or_false b
lemma br(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bs{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bt{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma bL{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bR{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma ca{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma cb{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma cc{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cd{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ce{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma cf{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cg{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ch{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ci{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cj(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cl{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cm(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cn(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma co(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cp(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
lemma cq{α:Type*}(l:List α):[]++l=l:=rfl
lemma cr{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cs(x:ℕ):x|||0=x:=Nat.or_zero x
lemma ct{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cu{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cv{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cw{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cx{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cy{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cz{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma da{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma db{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma dc{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma dd{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma de{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma df{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ad α) (uop:α->ad α) (UD:α)
def k7:ℕ->ℕ->ad α->Prop
 | 0,_,av=>UD∈av
 | k+1,nu,av=>k7 k nu av \/
   (∃ a∈av,∃ b∈av,a≠b/\∃ z∈bop a b,k7 k nu (insert z av)) \/
   (0 < nu/\∃ a∈av,∃ z∈uop a,k7 k (nu - 1) (insert z av))
def m9:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av⊆d
 | u+1,un,d,av=>m9 u un d av \/
   (∃ a∈d,∃ b∈d,a≠b/\∃ z∈bop a b,m9 u un (insert z d) av) \/
   (0 < un/\∃ a∈d,∃ z∈uop a,m9 u (un - 1) (insert z d) av)
def Fv (isU:ac) (A:ad α) (z:α):Prop:=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z∈bop a b
 | true=>∃ a,A={a}/\z∈uop a
def q4 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Fv bop uop isU A z/\z∉s/\s=A ∪ d/\s'=insert z d
def i8:ℕ->W α->ad α->Prop
 | _,[],s=>s={UD}
 | nu,z::zs,s=>∃ s',
   (q4 bop uop false s z s'/\i8 nu zs s') \/
   (0 < nu/\q4 bop uop true s z s'/\i8 (nu - 1) zs s')
variable {bop uop UD}
lemma B1 {k d nu2:ℕ} {av:ad α} (h:k7 bop uop UD k d av) (f:d<=nu2) :
  k7 bop uop UD k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih=>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma O9 {k n d nu2:ℕ} {av:ad α} (h:k7 bop uop UD k d av)
  (f:k<=n) (e:d<=nu2):k7 bop uop UD n nu2 av:=by
 have h1:k7 bop uop UD k nu2 av:=B1 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma D5 {k nu:ℕ} {av1 av2:ad α} (h:k7 bop uop UD k nu av1) (d:av1⊆av2) :
  k7 bop uop UD k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih=>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma W3 {u un:ℕ} {d av1 av2:ad α}
  (h:m9 bop uop u un d av1) (f:av2⊆av1):m9 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih=>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ev {u un m mn:ℕ} {d av:ad α}
  (hr:m9 bop uop u un d av) (hb:k7 bop uop UD m mn av) :
  k7 bop uop UD (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B1 (D5 hb hr) (Nat.le_add_left mn un)
 | succ u ih=>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Eh {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av) :
 m9 bop uop (u+1) un d av:=inl h
lemma Ej {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av)
  {a b z:α} (ha:a∈av) (hb:b∈av) (i:a≠b) (hz:z∈bop a b) :
  m9 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero=>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih=>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Ek {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av)
  {a z:α} (ha:a∈av) (hz:z∈uop a) :
  m9 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero=>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih=>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Ee {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m9 bop uop u un h s) (hs:q4 bop uop isU s z s') :
  m9 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f⊆s:=d ▸ cr
 cases isU with
 | false=>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a∈s:=d ▸ bx _ (by simp);have hb:b∈s:=d ▸ bx _ (by simp);simpa using W3 (Ej hr ha hb i hz) (ce z e)
 | true=>
  rcases g with ⟨a,rfl,hz⟩;have ha:a∈s:=d ▸ bx _ (by simp);simpa using W3 (Ek hr ha hz) (ce z e)
lemma Ef {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i8 bop uop UD d zs s) (g:d<=nu2) :
  i8 bop uop UD nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih=>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Et {k nu:ℕ} {av:ad α} (h:k7 bop uop UD k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s⊆av,i8 bop uop UD nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{UD},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih=>
  rcases h with l | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,i⟩:=ih l;exact ⟨zs,Nat.le_succ_of_le e,s,hs,i⟩
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t⊆av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,i⟩
    . have g:z∈t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z∉av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have j:d⊆av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s⊆av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inl ⟨⟨{a,b},d,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t⊆av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ef i (by omega)⟩
    . have g:z∈t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z∉av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have j:d⊆av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s⊆av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inr ⟨m,⟨{a},d,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
lemma Ea {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop UD nu zs s) :
  k7 bop uop UD zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={UD} at h;rw[h];exact dd UD
 | cons z zs ih=>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e⊆insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,D5 hb f⟩)
  . have hb:=ih g;have f:insert z e⊆insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,D5 hb f⟩)
lemma o4 {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop UD nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={UD} at h;simp[h]
 | cons z zs ih=>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z∉d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z∉d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Yj (D:α->Prop) (hd:D UD)
  (g:∀a b,∀z∈bop a b,D z->D a\/D b)
  (f:∀a,∀z∈uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop UD nu zs s):∃ w∈s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={UD} at h;exact ⟨UD,by simp[h],hd⟩
 | cons z zs ih=>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . rcases g a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . exact ⟨a,bx _ (by simp),f a w hz hD⟩
    . exact ⟨w,bw _ hw,hD⟩
lemma Yk (D:α->Prop) (hd:D UD)
  (e:∀a b,∀z∈bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i8 bop uop UD 0 zs s):∃ w∈s,D w:=by
 induction zs generalizing s with
 | nil=>change s={UD} at h;exact ⟨UD,by simp[h],hd⟩
 | cons z zs ih=>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,f⟩ | ⟨d,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih f;rcases bh.mp hw with rfl | hw
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . exact absurd d (Nat.not_lt_zero 0)
lemma W9 (D:α->Prop) (hd:D UD)
  (i:∀a b,∀z∈bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop UD nu zs s) (hc:s.card=zs.length+1) :
  ∃ w∈s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={UD} at h;exact ⟨UD,by simp[h],hd⟩
 | cons z zs ih=>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z∉d:=fun hm=>e (bw _ hm);have ht:=o4 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z∉d:=fun hm=>e (bw _ hm);have ht:=o4 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (UD:ℕ)
def H0 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Fv bop uop isU A z/\(ls=0\/ls∈A\/ls < z)/\z∉s/\s=A ∪ d/\s'=insert z d
def n4:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={UD}
 | nu,ls,z::zs,s=>∃ s',
   (H0 bop uop false ls s z s'/\n4 nu z zs s') \/
   (0 < nu/\H0 bop uop true ls s z s'/\n4 (nu - 1) z zs s')
variable {bop uop UD}
lemma n9 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n4 bop uop UD nu ls zs s) :
  i8 bop uop UD nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih=>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Yp {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n4 bop uop UD nu ls zs s) (hc:s.card=zs.length+1) :
  n4 bop uop UD 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih=>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z∉d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o4 (n9 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z∉d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o4 (n9 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Zr {k j:ac} {s0 s1 h8:ad ℕ} {z1 z2:ℕ}
  (h1:q4 bop uop k s0 z1 s1) (h2:q4 bop uop j s1 z2 h8)
  (v:¬ H0 bop uop j z1 s1 z2 h8) :
  (∃ s'⊆s0,q4 bop uop k s' z1 h8) \/
  (z2 < z1/\∃ sm,q4 bop uop j s0 z2 sm/\q4 bop uop k sm z1 h8):=by
 rcases h1 with ⟨A1,r1,t,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,g,hs1',u⟩;have y:z1≠z2:=fun he=>g (hs1 ▸ he ▸ cg _ _)
 have o:¬ (z1=0\/z1∈A2\/z1 < z2):=fun hc=>
  v ⟨A2,r2,s,hc,g,hs1',u⟩
 have f:z1∉A2:=fun hm=>o (inr (inl hm))
 have z:z2 < z1:=by
  have hle:z2<=z1:=cy (fun h=>o (inr (inr h)));omega
 have q:z1∈r2:=by
  have hm:z1∈A2 ∪ r2:=hs1' ▸ hs1 ▸ cg _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have r:z1∉Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1∉r1:=fun hm=>i (hs0 ▸ bw _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have w:x∈insert z1 r1<->x∈insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<-hs1,hs1',<-e]
   rw[this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp[n,f,r]
  . simpa[bh,hx] using w
 by_cases m:z2∈s0
 . left;have l:z2∉r1:=fun hm=>g (hs1 ▸ cv hm);have p:z2∈A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw[hs0,d];exact Finset.union_subset_union_right cr
   . intro hm;exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm)
   . ext x;simp only[Finset.mem_union,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl p
       . exact inr h
   . rw[u,e,Finset.insert_comm]
 . right
   refine ⟨z,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[Finset.mem_union];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact y he
     . exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm')
   . rw[Finset.union_insert]
   . rw[u,e,Finset.insert_comm]
def E3:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\E3 xs ys)
 | _,_=>False
lemma Yo (d:W ℕ) {xs ys:W ℕ} (h:E3 xs ys) :
  E3 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma aD:∀(t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs)->
  ∃ xs,xs.length=t/\P xs/\∀ys,ys.length=t->P ys->¬ E3 ys xs:=by
 intro t;induction t with
 | zero=>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[List.eq_nil_of_length_eq_zero h];exact id⟩
 | succ t ih=>
  intro P l
  classical
  have d:∃ a:ℕ,∃ tl:W ℕ,tl.length=t/\P (a::tl):=by
   rcases l with ⟨xs,e,hP⟩
   cases xs with
   | nil=>simp at e
   | cons a tl=>exact ⟨a,tl,succ.inj e,hP⟩
  let a0:=Nat.find d;have ha0:∃ tl:W ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec d;obtain ⟨tl0,g,i,f⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp[g],i,fun ys h k j=>?_⟩
  cases ys with
  | nil=>simp at h
  | cons b yt=>
   rcases j with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min d hlt ⟨yt,succ.inj h,k⟩
   . exact f yt (succ.inj h) k hlex'
def r0 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q4 bop uop false s0 z sm/\r0 bop uop un zs sm s) \/
   (0 < un/\q4 bop uop true s0 z sm/\r0 bop uop (un - 1) zs sm s)
lemma Zb {u1 u2:ℕ} {p q:W ℕ} {s0 s1 h8:ad ℕ}
  (h1:r0 bop uop u1 p s0 s1) (h2:r0 bop uop u2 q s1 h8) :
  r0 bop uop (u1+u2) (p++q) s0 h8:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih=>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Zs {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 h8:ad ℕ} {z:ℕ}
  (h1:r0 bop uop un p s0 s1) (h2:q4 bop uop isU s1 z h8) :
  r0 bop uop (un+isU.toNat) (p++[z]) s0 h8:=by
 apply Zb h1
 cases isU with
 | false=>exact ⟨h8,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨h8,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Yc {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r0 bop uop u1 p s0 s1) (h2:i8 bop uop UD u2 q s1) :
  i8 bop uop UD (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih=>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Yl {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0⊆e) (h:r0 bop uop un p s0 s) :
  m9 bop uop p.length un e s:=by
 have go:∀(p:W ℕ) (u un0 un1:ℕ) (s1 h8:ad ℕ),
   m9 bop uop u un0 e s1->r0 bop uop un1 p s1 h8->
   m9 bop uop (u+p.length) (un0+un1) e h8:=by
  intro p;induction p with
  | nil=>
   intro u un0 un1 s1 h8 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih=>
   intro u un0 un1 s1 h8 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Ee hr i;have d:=ih (u+1) un0 un1 sm h8 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Ee hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm h8 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Yf:∀(L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r0 bop uop un (L++[z1]) f s->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r0 bop uop d L f e/\q4 bop uop g e z1 s:=by
 intro L;induction L with
 | nil=>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp=>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Yz {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0⊆ze)
  (z0:∀zs,zs.length < t->∀s⊆ze,¬ i8 bop uop UD m zs s)
  (z:∀ys,ys.length=t->(∃ s'⊆ze,i8 bop uop UD m ys s')->¬ E3 ys g) :
  ∀(k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m->
   l++k=g->
   g.length=t->
   r0 bop uop h l s0 s->
   i8 bop uop UD f k s->
   n4 bop uop UD f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih=>
  intro l h f s hsum j v x zl
  have mk_step:∀(n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f->
    q4 bop uop n s z2 d->
    i8 bop uop UD i k d->
    H0 bop uop n (l.getLastD 0) s z2 d /\
    n4 bop uop UD i z2 k d:=by
   intro n i d hnu2 p e
   have zn:H0 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil=>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev=>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩:=
      Yf prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Zr zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:m9 bop uop prev_rev.reverse.length zf ze s':=
        W3 (Yl hs0 u) hs'sub
       have w:i8 bop uop UD (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k7 bop uop UD (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ea w
       have zi:k7 bop uop UD (prev_rev.reverse.length+(1+k.length)) m ze:=
        B1 (Ev zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Et zi
       have zp:zs'.length < t:=by
        rw[<-j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i8 bop uop UD (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i8 bop uop UD (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[Bool.toNat_true];omega,zc,by simpa using h1⟩⟩
       have zh:i8 bop uop UD m ys s0:=
        Ef (Yc u y) (by omega)
       have zd:ys.length=t:=by
        rw[<-j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:E3 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<-j,hp];simp
        rw[x2];exact Yo prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r0 bop uop (h+n.toNat) (l++[z2]) s0 d:=Zs x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Zv {k nu:ℕ} {g:ad ℕ} (h:k7 bop uop UD k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s⊆g,n4 bop uop UD nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Et h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s⊆g,i8 bop uop UD nu zs s:=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s⊆g,i8 bop uop UD nu zs s:=Nat.find_spec j
 have e:∀zs,zs.length < t->∀s⊆g,¬ i8 bop uop UD nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩:=
  aD t (fun xs=>∃ s⊆g,i8 bop uop UD nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Yz hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma a4 {α:Type} {P:α->Prop}:∀x∈([]:W α),P x:=fun _ h=>nomatch h
lemma bS {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀x∈l,P x) :
 ∀x∈a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma N4 {α:Type} {f:α->ℕ} {UD:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={UD}) :
  ∃ a,ws=[a]/\f a=UD:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws=>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Fp {α:Type} {a b:α} {ws:W α} (ha:a∈ws) (hb:b∈ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih=>
  simp only[aN] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma i0 (a b:ℕ):land a b=a&&&b:=rfl
lemma i6 (a b:ℕ):lor a b=a|||b:=rfl
lemma r3 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c8 (x l:ℕ):ℕ:=(x>>>(5*l))&&&31
lemma P4 (x l:ℕ):c8 x l=(x/32^l) % 32:=by
 unfold c8;have e:(31:ℕ)=2^5 - 1:=by decide
 have d:(32:ℕ)^l=2^(5*l):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<-Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o9 (x:ℕ):c8 x 0=x % 32:=by rw[P4];simp
lemma o8 (x l:ℕ):c8 x (l+1)=c8 (x/32) l:=by
 rw[P4,P4,Nat.div_div_eq_div_mul,cn,co]
lemma u4 (x y l:ℕ):c8 (x&&&y) l=c8 x l&&&c8 y l:=by
 unfold c8;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma p0 (x y l:ℕ):c8 (x|||y) l=c8 x l|||c8 y l:=by
 unfold c8;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma W6:∀(L x y:ℕ),x < 32^L->y < 32^L->
  (∀l < L,c8 x l+c8 y l < 32)->
  x+y < 32^L/\∀l < L,c8 (x+y) l=c8 x l+c8 y l:=by
 intro L;induction L with
 | zero=>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih=>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32+y % 32 < 32:=by simpa[o9] using d 0 (Nat.zero_lt_succ L)
  have e:∀l < L,c8 (x/32) l+c8 (y/32) l < 32:=fun l hl=>by
   simpa[o8] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/32) (y/32) hx' hy' e;have h:(x+y)/32=x/32+y/32:=by omega
  have g:(x+y) % 32=x % 32+y % 32:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:32^(L+1)=32*32^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o9,o9,o9,g]
    | succ l=>rw[o8,o8,o8,h];exact f l (dc hl)
lemma l9:∀(L x y:ℕ),x < 32^L->y < 32^L->
  (∀l < L,c8 y l<=c8 x l)->
  x - y < 32^L/\∀l < L,c8 (x - y) l=c8 x l - c8 y l:=by
 intro L;induction L with
 | zero=>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih=>
  intro x y hx hy g;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:y % 32<=x % 32:=by simpa[o9] using g 0 (Nat.zero_lt_succ L)
  have d:∀l < L,c8 (y/32) l<=c8 (x/32) l:=fun l hl=>by
   simpa[o8] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/32) (y/32) hx' hy' d
  have hge_div:y/32<=x/32:=by
   by_contra n;have o:x/32 < y/32:=Nat.lt_of_not_le n
   have:∀(k a b:ℕ),a < 32^k->b < 32^k->(∀l < k,c8 b l<=c8 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk=>
     intro a b ha hb h;have ha':a/32 < 32^k:=cl (by simpa[cn,co] using ha);have hb':b/32 < 32^k:=cl (by simpa[cn,co] using hb);have hhd:b % 32<=a % 32:=by simpa[o9] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/32) (b/32) ha' hb' (fun l hl=>by simpa[o8] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/32) (y/32) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/32=x/32 - y/32:=by omega
  have f:(x - y) % 32=x % 32 - y % 32:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o9,o9,o9,f]
  | succ l=>rw[o8,o8,o8,i];exact e l (dc hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>16+32*f8 L
def l4 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(16+K - lb)+32*l4 K rest
lemma t9:∀(L x:ℕ),x < 32^L->
  (x&&&f8 L=f8 L<->∀l < L,16<=c8 x l):=by
 intro L;induction L with
 | zero=>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f8]
 | succ L ih=>
  intro x hx;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx)
  have e:∀a b:ℕ,(a&&&b=b)<->(a % 32&&&b % 32=b % 32/\(a/32)&&&(b/32)=b/32):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(32:ℕ)=2^5:=by decide
       rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 5
       . simp only[hr,decide_true,ak];rw[<-ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(32:ℕ)=2^5:=by decide
       rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<-ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 5
     . have d:(32:ℕ)=2^5:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(32:ℕ)=2^5:=by decide
       have hr':r=(r - 5)+5:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 5)) hhi;rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw[hr',ar];exact h1
  rw[e];unfold f8;have hm:(16+32*f8 L) % 32=16:=by omega
  have hd:(16+32*f8 L)/32=f8 L:=by omega
  rw[hm,hd,ih (x/32) hx'];have f:∀v < 32,(v&&&16=16<->16<=v):=by decide
  rw[f (x % 32) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[o9];exact h0
    | succ l=>rw[o8];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o9] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o8] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma N6 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=15) (h:∀p∈d,1<=p.2/\p.2<=min 15 (1+K)) :
  l4 K d < 32^d.length /\
  ∀l < d.length,c8 (l4 K d) l=16+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l4],fun l hl=>by simp at hl⟩
 | cons p e ih=>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:16+K - p.2 < 32:=by omega
  unfold l4;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o9];simp only[List.getD_cons_zero];omega
    | succ l=>
     rw[o8];have g:((16+K - p.2)+32*l4 K e)/32=l4 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma t8 {x y L:ℕ} (hx:x < 32^L):x&&&y < 32^L:=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Z7 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma P8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma aK {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zi {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Zu {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma aL {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma aR {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma r5 {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x|||y < 32^L:=by
 have d:(32:ℕ)^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<-Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n6:ℕ->ℕ
 | 0=>0
 | n+1=>1+32*n6 n
lemma X6 (L:ℕ):n6 L < 32^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>
  unfold n6;rw[cn,co];omega
lemma G3 (L l:ℕ) (hl:l < L):c8 (n6 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih=>
  unfold n6
  cases l with
  | zero=>rw[o9];omega
  | succ l=>
   rw[o8];have d:(1+32*n6 L)/32=n6 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Ye (L:ℕ):f8 L=16*n6 L:=by
 induction L with
 | zero=>rfl
 | succ L ih=>
  unfold f8 n6;rw[ih];omega
lemma Zm (L:ℕ):shiftRight (f8 L) 4=n6 L:=by
 change (f8 L)>>>4=n6 L;rw[Nat.shiftRight_eq_div_pow,Ye];have d:(2:ℕ)^4=16:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma H6 (x y l:ℕ):c8 (x^^^y) l=c8 x l^^^c8 y l:=by
 unfold c8;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Fc {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x^^^y < 32^L:=by
 have d:32^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<-Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Ep:∀(L x y:ℕ),x < 32^L->y < 32^L->
  (∀l < L,c8 x l=c8 y l)->x=y:=by
 intro L;induction L with
 | zero=>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih=>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32=y % 32:=by simpa[o9] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/32=y/32:=ih (x/32) (y/32) hx' hy' (fun l hl=>by
   simpa[o8] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma aS {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma aZ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma X9 (a b:ℕ):a<=a|||b:=by
 have go:∀k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih=>
   intro x y hx hy;have hx':x/2 < 2^k:=cl (by simpa[cn,co] using hx);have hy':y/2 < 2^k:=cl (by simpa[cn,co] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,au]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,ar,ay,au]
   have h1:∀n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[h1,h1,h1,au,ar,ay,au]
    cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have d:max a b < 2^(max a b+1):=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) d)
  (lt_of_le_of_lt (le_max_right a b) d)
 omega
lemma X5 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact X9 (a&&&b) a
lemma Eq (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact X5 b a
end BitPacked
section MaskOps
def e8 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j9 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x∈av
lemma Fm (M a b:ℕ):e8 M a b=e8 M b a:=by
 simp[e8,bo,bl,Finset.pair_comm]
lemma q9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma r8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma H1 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma y9 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma El {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j9 M' av (a&&&M')) (hb:j9 M' av (b&&&M'))
  (hz:z∈e8 M a b) :
  j9 M' av (z&&&M') \/
  (∃ a'∈av,∃ b'∈av,a'≠b'/\(z&&&M')∈e8 M' a' b'):=by
 simp only[e8,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[q9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,q9];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[r8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,y9 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,y9 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Em {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j9 M' av (a&&&M')) (hz:z∈g2 M a) :
  j9 M' av (z&&&M')\/(∃ a'∈av,(z&&&M')∈g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[H1 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u0 (M' w:ℕ):g1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Dy {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀(zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i8 (e8 M) (g2 M) f nu zs s->
   (∀w∈s,j9 M' av (w&&&M'))->
   ∃ m,m+(s.filter (fun w=>g1 M' w=true)).card<=zs.length /\
    k7 (e8 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil=>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=false:=by
   cases h:g1 M' f
   . rfl
   . rcases (u0 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g1 M' w=true)=∅:=by
   ext x;simp only[bi,bj,Finset.notMem_empty,iff_false,not_and];rintro rfl;simp[zf]
  refine ⟨0,by simp[zg],?_⟩;rcases n f (dd _) with h0 | h1 | hm
  . exact absurd h0 zd
  . exact absurd h1 zc
  . exact hm
 | cons z zs ih=>
  intro nu s av z0 n
  rcases z0 with ⟨s',⟨⟨A,d,⟨a,b,hab,rfl,hz⟩,v,hs,rfl⟩,u⟩ |
            ⟨ze,⟨A,d,⟨a,rfl,hz⟩,v,hs,rfl⟩,u⟩⟩
  . have za:z∉d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀w∈d,j9 M' av (w&&&M'):=fun w hw=>
     n w (hs ▸ bw _ hw)
    have q:a∈s:=hs ▸ bx _ (by simp);have z1:b∈s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card +
      (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g1 M' w=true))
      (d.filter (fun w=>g1 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g1 M' w=true)).card <=
       (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
      rw[Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' z=true then 1 else 0):=by
     rw[Finset.filter_insert];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g1 M' a=true->g1 M' b=true->g1 M' z=true:=by
     intro j l;rw[u0] at j l ⊢;simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[q9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[r8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=true\/g1 M' b=true\/g1 M' z=true
    . have i:j9 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u0 M' a).mp j with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h0];left;simp
           . rw[r8,h0,Nat.zero_or];exact p
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h1,bo,bn,cm];exact p
           . rw[r8,h1,bl,y9 (by rw[bn,cm])];right;left;rfl
       . rcases (u0 M' b).mp l with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h0];left;simp
           . rw[r8,h0,cs];exact k
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h1,bn,cm];exact k
           . rw[r8,h1,y9 (by rw[bn,cm])];right;left;rfl
       . rcases (u0 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀w∈insert z d,j9 M' av (w&&&M'):=fun w hw=>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=false:=df.mpr j;have hfb':g1 M' b=false:=df.mpr l;have hfz':g1 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases El av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀w∈insert z d,j9 M' av (w&&&M'):=fun w hw=>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀w∈insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have za:z∉d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀w∈d,j9 M' av (w&&&M'):=fun w hw=>
     n w (hs ▸ bw _ hw)
    have q:a∈s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[zb,Bool.eq_iff_iff,u0,u0,H1 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<-Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<-Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g1 M' a=true then {a} else ∅)
      (d.filter (fun w=>g1 M' w=true))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[Finset.filter_insert,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g1 M' a=true
    . have i:j9 M' av (z&&&M'):=by
       rcases (u0 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀w∈insert z d,j9 M' av (w&&&M'):=fun w hw=>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B1 hb' (by omega)⟩
    . rcases Em z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀w∈insert z d,j9 M' av (w&&&M'):=fun w hw=>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B1 hb' (by omega)⟩
      . have hinv':∀w∈insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inr ⟨ze,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def w8:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w8 l
lemma Z0 (l:W ac) (i:ℕ):(w8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w8]
 | cons b l ih=>
  cases i with
  | zero=>simp only[w8,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i=>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<-ih i];congr 1;simp only[w8];cases b
   . simp
   . simp;omega
lemma Q4 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def q8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma eA (d:W (ℕ×ℕ)) (w:ℕ):q8 d w=w8 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih=>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q8 tl w))) (Nat.mul 2 (q8 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[Q4,ih,bL,w8];cases w.testBit pq.1<;>simp
lemma dZ (d:W (ℕ×ℕ)) (w:ℕ):q7 d w=w8 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih=>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q7 tl w))) (Nat.mul 2 (q7 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[Q4,ih,bL,w8];cases w.testBit pq.2<;>simp
lemma Fa {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma r7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q8 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[eA,Z0,Fa]
lemma r6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q7 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[dZ,Z0,Fa]
lemma cI (d:W (ℕ×ℕ)) (a b:ℕ):q8 d (a&&&b)=q8 d a&&&q8 d b:=by
 apply aw;intro r;rw[ar,r7,r7,r7];split_ifs<;>simp
lemma cQ (d:W (ℕ×ℕ)) (a b:ℕ):q8 d (a|||b)=q8 d a|||q8 d b:=by
 apply aw;intro r;rw[au,r7,r7,r7];split_ifs<;>simp
lemma cG (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a&&&b)=q7 d a&&&q7 d b:=by
 apply aw;intro r;rw[ar,r6,r6,r6];split_ifs<;>simp
lemma cO (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a|||b)=q7 d a|||q7 d b:=by
 apply aw;intro r;rw[au,r6,r6,r6];split_ifs<;>simp
lemma cJ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀pq∈d,M.testBit pq.1=true) (a:ℕ) :
  q8 d (M^^^a)=(2^d.length - 1)^^^q8 d a:=by
 apply aw;intro r;rw[ay,ax,r7,r7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma cH {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀pq∈d,M.testBit pq.2=true) (a:ℕ) :
  q7 d (M^^^a)=(2^d.length - 1)^^^q7 d a:=by
 apply aw;intro r;rw[ay,ax,r6,r6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def H8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Z3 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
abbrev t1 := H8
lemma X4 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq∈t1 M d cells<->pq∈H8 M d cells:=Iff.rfl
lemma Y5 (M d:ℕ) (cells:W ℕ) :
  ∀pq∈t1 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[X4] at e;simp only[H8,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure J where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a0:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 nc:ℕ
 deriving DecidableEq
structure g7 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive n8 where
 | nil:n8
 | cons:J->ℕ->n8->n8
inductive e6 where
 | nil:e6
 | cons:J->ℕ->ℕ->e6->e6
inductive d8 where
 | nil:d8
 | cons:J->ac->ℕ->d8->d8
section FastEval
def g9 (n:ℕ) (f:ℕ->ac):ac:=f n
def M7 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):g9 n f=f n:=rfl
lemma Ah {α:Type} (n:ℕ) (f:ℕ->α):M7 n f=f n:=rfl
lemma e9 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A0 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma g0 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i3 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A4 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma cK (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i3 ls a b s=true:=by
 unfold i3;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma bV (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A4 ls a s=true:=by
 unfold A4;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o5 (ls a b s:ℕ):i3 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i3;simp only[g3]
 by_cases h0:beq ls 0=true
 . simp[beq_eq.mp h0]
 . simp only[h0,ae,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp[beq_eq.mp ha]
   . simp only[ha,ae,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp[beq_eq.mp hb]
     . simp only[hb,ae,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:ble s ls
       . have e:ls < s:=by
          by_contra hge;have:ble s ls=true:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',e]
       . have hle:s<=ls:=ble_eq.mp d;simp[h0',ha',hb',show ¬ ls < s by omega]
def e7 (d:ac) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def d4 (d:ac) (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e7 d w) ih) ws
lemma z7 (d:ac):d4 d []=0:=rfl
lemma o2 (d:ac) (w:J) (ws:W J):d4 d (w::ws)=(e7 d w)|||d4 d ws:=rfl
lemma z3 (d:ac) (l1 l2:W J):d4 d (l1++l2)=d4 d l1|||d4 d l2:=by
 induction l1 with
 | nil=>simp[z7]
 | cons x xs ih=>simp[o2,ih,bk]
lemma Y2 (d:ac) (l:W J):d4 d l.reverse=d4 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z3,ih,o2,o2,z7,cs,bl]
lemma m0 (d:ac) (ws:W J) (r:ℕ) :
  (d4 d ws).testBit r=ws.any (fun w=>(e7 d w).testBit r):=by
 induction ws with
 | nil=>simp[z7]
 | cons w ws ih=>simp[o2,ih]
def b4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def E5 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl=>
  let e:=E5 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,h8::_=>lor (e7 d w2) h8::e
  | _,[]=>[0]
lemma bD (d:ac):∀ws:W J,
  E5 d ws=match ws with | []=>[] | _::tl=>d4 d tl::E5 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih=>
  cases tl with
  | nil=>rfl
  | cons w2 tl2=>
   conv_lhs=>unfold E5
   simp only[ih];rfl
lemma m3 (ws:W J):b4 ws=d4 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b4 ws)=lor w.s0 (d4 false ws);rw[ih]
lemma j6 (ws:W J):c4 ws=d4 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c4 ws)=lor w.s1 (d4 true ws);rw[ih]
def q6:W J->n8
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (q6 tl)
def f4:W J->e6
 | []=>.nil
 | w::tl=>.cons w (c4 tl) (b4 tl) (f4 tl)
def E2 (l:n8):W J:=n8.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l8 (l:e6):W J:=e6.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma X3 (ws:W J):E2 (q6 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::E2 (q6 tl)=w::tl;rw[ih]
lemma j1 (ws:W J):l8 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l8 (f4 tl)=w::tl;rw[ih]
def Ag (ws:W J) (k:ℕ->e6->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma Q0 (ws:W J) (k:ℕ->e6->ac) :
  Ag ws k=k (b4 ws) (f4 ws):=by
 have go:∀(l:W J) (k2:ℕ->ℕ->e6->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>
     ih fun d e tl=>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b4 l) (c4 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:J->ac):W J->d8
 | []=>.nil
 | w::tl=>.cons w (ck w) (c4 tl) (f5 ck tl)
def k9 (l:d8):W J:=d8.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m4 (ck:J->ac) (ws:W J):k9 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k9 (f5 ck tl)=w::tl;rw[ih]
def Ad (pz h:ℕ) (ws:W J) (k:ℕ->d8->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma P5 (pz d:ℕ) (ws:W J) (k:ℕ->d8->ac) :
  Ad pz d ws k=k (b4 ws) (f5 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀(l:W J) (k2:ℕ->ℕ->d8->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>
     ih fun f e tl=>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b4 l) (c4 l) (f5 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>
   intro k2;rw[ih];simp only[f5]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Z2 (ws:W J) (k:ℕ->d8->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Fd (ws:W J) (k:ℕ->d8->ac) :
  Z2 ws k=k (b4 ws) (f5 (fun _=>false) ws):=by
 have go:∀(l:W J) (k2:ℕ->ℕ->d8->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b4 l) (c4 l) (f5 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def Q3 (ws:W J) (k:ℕ->n8->ac):ac:=
 List.rec (motive:=fun _=>(ℕ->n8->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma P9 (ws:W J):∀k,Q3 ws k=k (b4 ws) (q6 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change Q3 tl _=_;rw[ih];rfl
def f6:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def e4:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||e4 tl
lemma H5 (l1 l2:W J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih,bk]
lemma P1 (l1 l2:W J):e4 (l1++l2)=(f6 l1&&&f6 l2)|||e4 l1|||e4 l2:=by
 induction l1 with
 | nil=>simp[f6,e4]
 | cons w tl ih=>
  simp only[ci,e4,f6,H5,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f6 tl).testBit r<;>cases (f6 l2).testBit r<;>cases (e4 tl).testBit r<;>cases (e4 l2).testBit r<;>rfl
lemma O6 (l:W J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,H5,ih];simp[f6,bl]
lemma Y7 (l:W J):e4 l.reverse=e4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>
  rw[be,P1,O6,ih];simp only[f6,e4,cs,Nat.and_zero];rw[bo,bl]
lemma Y8 (ws:W J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih]
lemma G4 (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=false->
   ∀w1∈ws,∀w2∈ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih=>
  intro h w1 e w2 d h1 h2;simp only[e4,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Y8,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Y8,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def r9 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u5 (ws:W J):∀s d k,
  r9 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||e4 ws):=by
 induction ws with
 | nil=>intro s d k;simp[r9,f6,e4]
 | cons w tl ih=>
  intro s d k;change r9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f6,i6,bk]
  . simp only[f6,e4,i6,i0];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f6 tl).testBit r<;>cases (e4 tl).testBit r<;>rfl
def Fn (ws:e6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma aU (ws:e6):∀s d k,Fn ws s d k=r9 (l8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m6 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def w9 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n7 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>w9 d w|||n7 d tl
lemma O3 (d:ℕ) (l1 l2:W J) :
  n7 d (l1++l2)=n7 d l1|||n7 d l2:=by
 induction l1 with
 | nil=>simp[n7]
 | cons w tl ih=>simp[n7,ih,bk]
lemma X2 (d:ℕ) (l:W J):n7 d l.reverse=n7 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,O3,ih];simp[n7,bl]
lemma Zy (d:ℕ) (ws:W J) (r:ℕ) :
  (n7 d ws).testBit r=ws.any (fun w=>(w9 d w).testBit r):=by
 induction ws with
 | nil=>simp[n7]
 | cons w tl ih=>simp[n7,ih]
def o3 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma P0 (d:ℕ) (ws:W J):∀e k,
  o3 d ws e k=(ws.all (m6 d)&&k (e|||n7 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o3,n7]
 | cons w tl ih=>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (o3 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (o3 d tl (lor e w.a0) k) (o3 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m6,w9,n7,i6,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def I1 (d:ℕ) (ws:e6) (e:ℕ) (k:ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma aT (d:ℕ) (ws:e6):∀e k,I1 d ws e k=o3 d (l8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih=>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (I1 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (I1 d tl (lor e w.a0) k) (I1 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l5 (f:ℕ) (ws:W J):ac:=r9 ws 0 0 fun _ d=>let e:=xor f d;o3 e ws 0 fun g=>beq g f
lemma H4 (d:ℕ) (ws:W J) :
  l5 d ws=(ws.all (m6 (d^^^e4 ws))&&beq (n7 (d^^^e4 ws) ws) d):=by
 unfold l5;rw[u5,P0];simp
def X7 (k h g f:ℕ) (i j:W J) (e:e6):ac:=
 r9 i g 0 fun s1 d1=>
 r9 j s1 d1 fun h8 d2=>
 Fn e h8 d2 fun _ d3=>
  let d:=xor k d3;
   let go (l:ℕ):ac:=
    o3 d i l fun c1=>
    o3 d j c1 fun c2=>
    I1 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A5 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e5 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma N5 (g:ℕ) (nw:J) (e f:W J) (d:e6) :
  X7 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e5 e f (l8 d)):=by
 unfold X7;rw[u5,u5,aU,u5,H4]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e4 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e4 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (l8 d))|||e4 (l8 d))) =
   e4 (nw::e5 e f (l8 d)):=by
  simp only[e5,e4,P1,H5,Y7,O6];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f6 (l8 d)).testBit r<;>cases (e4 (l8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (l8 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (l8 d))
 simp only[g3,aT,P0,e5,all_cons,all_append,all_reverse,
  m6,w9,n7,O3,X2,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Z1 (ws:d8) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d8.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ez (ws:d8):∀s d k,Z1 ws s d k=r9 (k9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z6 (d:ℕ) (ws:d8) (e:ℕ) (k:ℕ->ac):ac:=d8.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Ey (d:ℕ) (ws:d8):∀e k,z6 d ws e k=o3 d (k9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih=>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z6 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z6 d tl (lor e w.a0) k) (z6 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def N1 (j m k l:ℕ) (e:J) (h i:W J) (f:d8):ac:=
 r9 h (lor k e.s1) (land k e.s1) fun s1 d1=>
 r9 i s1 d1 fun h8 d2=>
 Z1 f h8 d2 fun _ d3=>
 let d:=xor j d3;
  let go (g:ℕ):ac:=
   Bool.rec
    (Bool.rec false
     (o3 d h (lor g e.s0) fun c1=>
      o3 d i c1 fun c2=>
      z6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (o3 d h (lor g e.a0) fun c1=>
      o3 d i c1 fun c2=>
      z6 d f c2 fun c3=>beq c3 j)
     (o3 d h (lor g e.s1) fun c1=>
      o3 d i c1 fun c2=>
      z6 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y7 (i:ℕ) (nw d:J) (f g:W J) (e:d8) :
  N1 i nw.s0 nw.s1 nw.a0 d f g e =
   l5 i (nw::d::e5 f g (k9 e)):=by
 unfold N1;rw[u5,u5,Ez,u5,H4]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f6 f)|||e4 f) |||
    ((lor nw.s1 d.s1|||f6 f)&&&f6 g)|||e4 g) |||
    (((lor nw.s1 d.s1|||f6 f)|||f6 g)&&&f6 (k9 e))|||e4 (k9 e))) =
   e4 (nw::d::e5 f g (k9 e)):=by
  simp only[e5,e4,f6,P1,H5,Y7,O6,i0,i6];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f6 f).testBit r <;>
  cases (e4 f).testBit r<;>cases (f6 g).testBit r<;>cases (e4 g).testBit r <;>
  cases (f6 (k9 e)).testBit r<;>cases (e4 (k9 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e4 (nw::d::e5 f g (k9 e)) from congrArg (i^^^·) j]
 set h:=i^^^e4 (nw::d::e5 f g (k9 e))
 simp only[g3,Ey,P0,e5,all_cons,all_append,all_reverse,
  m6,w9,n7,O3,X2,i6,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def N0 (k h g f:ℕ) (i j:W J) (e:d8):ac:=
 r9 i g 0 fun s1 d1=>
 r9 j s1 d1 fun h8 d2=>
 Z1 e h8 d2 fun _ d3=>
 let d:=xor k d3;
  let go (l:ℕ):ac:=
   o3 d i l fun c1=>
   o3 d j c1 fun c2=>
   z6 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma M8 (g:ℕ) (nw:J) (e f:W J) (d:d8) :
  N0 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e5 e f (k9 d)):=by
 unfold N0;rw[u5,u5,Ez,u5,H4]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e4 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e4 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (k9 d))|||e4 (k9 d))) =
   e4 (nw::e5 e f (k9 d)):=by
  simp only[e5,e4,P1,H5,Y7,O6];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f6 (k9 d)).testBit r<;>cases (e4 (k9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (k9 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (k9 d))
 simp only[g3,Ey,P0,e5,all_cons,all_append,all_reverse,
  m6,w9,n7,O3,X2,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Z8 (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac:=
 List.rec (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2=>
   Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2=>
   Bool.rec
    (Bool.rec
     (Bool.rec
      (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Fe (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Z8 d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀(l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt))->
   List.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>Bool.rec (Bool.rec (Bool.rec (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil=>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih=>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m6 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Z8;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def B5 (z:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma cR (z:ℕ) (ws:W J):B5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih=>
  change Bool.rec (motive:=fun _=>ac) (B5 z xs) true (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t0 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec (Bool.rec true false (B5 z ws)) false (beq z d)) false (beq z 0)
def n2 (z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (B5 z ws)) false (beq z 0)
def n3 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (B5 z ws)) false (beq z d)
lemma Fb {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z∉ws.map J.tt) :
  t0 d z ws=true:=by
 unfold t0;simp only[g3,cR]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Ym {d z:ℕ} {ws:W J} (h:t0 d z ws=true) :
  n2 z ws=true:=by
 unfold t0 at h;unfold n2;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B5 z ws<;>simp_all
lemma Yv {d z:ℕ} {ws:W J} (h:t0 d z ws=true) :
  n3 d z ws=true:=by
 unfold t0 at h;unfold n3;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B5 z ws<;>simp_all
def i5 (xs d:W J) (k:W J->ac):ac:=List.rec (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k6 (xs:W J):∀d k,i5 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i5 xs (x::d) k=_;rw[ih];simp
def u8 (d:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Fk (d:ℕ) (ws:W J):u8 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t=>
  cases t with
  | nil=>simp[u8];rfl
  | cons _ _=>simp[u8]
def v0 (nb:ac) (d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x9 (nb:ac) (f d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g6 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w6 (ws:W J):g6 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g6 _+1=_+1;rw[ih]
def i9 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j0 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Z9 (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac:=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (b4 l) (b4 j)) a.a0;
      Nat.rec (motive:=fun _=>ac) false (fun tt _=>
      Nat.rec (motive:=fun _=>ac) false (fun m _=>
      Nat.rec (motive:=fun _=>ac) false (fun n _=>
       i5 l j fun r=>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        Bool.rec (Bool.rec false
          (let h:=sub f a.c;
           Bool.rec false
            (Bool.rec false
             (Nat.rec (motive:=fun _=>ac) false (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) true
         (Bool.rec false
          (Nat.rec (motive:=fun _=>ac) false (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (t0 k tt ws))
    (beq (land f d) d))
  (A4 ls a.tt tt)
def B4 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>List.rec (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (Z9 k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def G9 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:n8) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;i9 d tt i j h g o a b fun nw=>i5 s (E2 l) fun m=>i5 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n2 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def H2 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:n8) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;j0 d tt i j h g p a b fun nw=>i5 t (E2 l) fun m=>i5 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n3 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def H3 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:n8) (f:W J) (e:ℕ):ac:=
 n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e=>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k=>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (H2 o n g d pz j ws a b k h f l i tt) (i3 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (G9 n g d pz j ws a b k h f l i tt) (i3 ls a.tt b.tt tt)))
     m [] e))
  p f e
def E0 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:n8) (tt i o v:ℕ):ac:=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac:=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (i9 e tt o v n l x a b fun nw=>
       i5 z0 (E2 t) fun m=>i5 z m fun r=>k nw r)
      (j0 e tt o v n l x a b fun nw=>
       i5 z0 (E2 t) fun m=>i5 z m fun r=>k nw r)
      u)
    (Bool.rec (n2 tt ws) (n3 z1 tt ws) u)
  Bool.rec (Bool.rec (Bool.rec (Bool.rec false
    (let g:=sub (sub i a.c) b.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>h nw.tt g (nw::a::b::r)) (add g 1)) (beq (land g d) d))
    (ble (succ sz) j)) true (Bool.rec false
    (let p:=sub i b.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun p _=>h nw.tt p (nw::b::r)) (add p 1)) (beq (land p d) d))
    (beq (lor f b.s0) w))) true (Bool.rec false
    (let q:=sub i a.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun q _=>h nw.tt q (nw::a::r)) (add q 1)) (beq (land q d) d))
    (beq (lor f a.s0) w))) true (Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def P2 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:n8) (i:W J) (g:ℕ):ac:=n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;E0 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i3 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;E0 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i3 ls a.tt b.tt tt))) r [] g)) t i g
def z8 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (l2:e6):ac:=
 let q (a:J) (f:W J) (p:e6) (d e:ℕ):ac:=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k=>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e6) (d e:ℕ):ac:=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k=>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e6) (d e:ℕ):ac:=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k=>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e6) (d e:ℕ):ac:=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k=>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e6) (d e:ℕ):ac:=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k=>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 Bool.rec
  (e6.rec (motive:=fun _=>ac) false
   (fun a _ _ m _=>
    Bool.rec
     (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e=>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e=>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e=>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def w4 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac)
  (l1:d8):ac:=
 let n (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac:=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h=>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac:=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h=>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac:=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h=>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac:=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h=>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac:=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h=>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (d8.rec (motive:=fun _=>ac) false
   (fun a ka _ j _=>
    Bool.rec
     (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d=>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d=>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d=>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def H7 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d8) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;i9 d tt f i h e l a b fun nw=>i5 o (k9 j) fun m=>i5 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n2 tt ws)
def I0 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d8) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j0 d tt f i h e n a b fun nw=>i5 p (k9 j) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n3 l tt ws)
def B2 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d8) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (i9 e tt n t h g l a b fun nw=>i5 q (k9 k) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n2 tt ws)) (N1 s h g l d o q k)) (A5 s j h l d.s0 d.a0)) (beq (land i f) f)
def B3 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d8) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j0 e tt n u h g l a b fun nw=>i5 q (k9 k) fun m=>i5 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n3 t tt ws)) (N1 s h g l d o q k)) (A5 s j h l d.s0 d.a0)) (beq (land i f) f)
def Y6 (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d8) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;i9 e tt i n h g o a b fun nw=>i5 s (k9 j) fun m=>i5 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n2 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Y9 (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d8) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;j0 e tt i o h g p a b fun nw=>i5 t (k9 j) fun m=>i5 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n3 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def D1 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d8) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (H7 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def D4 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d8) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (I0 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def O0 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d8) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (B2 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (H7 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def O1 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d8) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (B3 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (I0 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o6 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d8) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Y6 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (B2 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (B2 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (H7 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o7 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d8) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Y9 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (B3 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (B3 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (I0 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Ab (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d8) (tt:ℕ):ac:=
 Bool.rec
  (Bool.rec (D1 l e d pz h ws a b j f i k g tt)
       (O0 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (O0 l e d pz h ws a b a j f i k g tt)
       (o6 l e d pz false h ws a true b true j f i k g tt) kb) ka
def Af (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d8) (tt:ℕ):ac:=
 Bool.rec
  (Bool.rec (D4 i m e d pz h ws a b k f j l g tt)
       (O1 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (O1 i m e d pz h ws a b a k f j l g tt)
       (o7 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Y0 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d8):ac:=
 let dA:=D1 s o k pz r ws
 let dO:=D4 v s o k pz r ws
 let m (a:J) (e:W J) (l:d8) (d:ℕ):ac:=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h=>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d8) (d:ℕ):ac:=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h=>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d8) (d:ℕ):ac:=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h=>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d8) (d:ℕ):ac:=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h=>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d8) (d:ℕ):ac:=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h=>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (d8.rec (motive:=fun _=>ac) false
   (fun a _ _ j _=>
    Bool.rec
     (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d=>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d=>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d=>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def E6 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d8):ac:=
 Bool.rec
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=D1 m h e pz l ws
   let drO:=D4 n m h e pz l ws
   let doA:=Ab m h e pz l ws
   let doO:=Af n m h e pz l ws
   r9 ws 0 0 fun _ d=>
   Z8 (xor m d) ws
    (Ad pz h ws fun _ p=>w4 ls doA doO p)
    (fun v1=>
     w4 ls
      (fun a _ b _ j f i k g tt=>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt=>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2=>
     w4 ls
      (fun a _ b _ j f i k g tt=>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt=>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Y0 n m h e ls pz l ws l1d))
  (Ad pz h ws fun _ p=>
   w4 ls (o6 m h e pz true l ws) (o7 n m h e pz true l ws) p)
  (beq o m)
def G6 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d8) (tt:ℕ):ac:=
 let l:=land a.lo b.lo
 let o:=land a.hi b.hi
 let f:=xor l o
 let d:=lor u p
 Bool.rec false
  (let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   Bool.rec false
    (let h:=land l f
    let n:=xor f h
    Bool.rec false
     (Bool.rec false
      (Bool.rec false
       (i9 e tt l o h f n a b fun nw=>
        i5 t (k9 k) fun m=>i5 q m fun r=>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n2 tt ws))
      (N0 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def G8 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d8) (tt:ℕ):ac:=
 let l:=lor a.lo b.lo
 let o:=lor a.hi b.hi
 let f:=xor l o
 let d:=lor v p
 Bool.rec false
  (let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   Bool.rec false
    (let h:=land l f
    let n:=xor f h
    Bool.rec false
     (Bool.rec false
      (Bool.rec false
       (j0 e tt l o h f n a b fun nw=>
        i5 t (k9 k) fun m=>i5 q m fun r=>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n3 u tt ws))
      (N0 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Z6 (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac:=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt e x z1:ℕ):ac:=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac:=
   Bool.rec false
    (Bool.rec
     (i9 g tt x z1 j i q a b fun nw=>i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
     (j0 g tt x z1 j i q a b fun nw=>i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
     z0)
    (Bool.rec (n2 tt ws) (n3 zc tt ws) z0)
  Bool.rec
   (Bool.rec
    (Bool.rec false
     (let y:=sub e b.c
      Bool.rec false (z2 (xor i j) fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun y _=>v nw.tt y (nw::b::r)) (add y 1)) (beq (land y d) d))
     (beq (lor w b.s0) s))
    true
    (Bool.rec false
     (let z:=sub e a.c
      Bool.rec false (z2 (xor i j) fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun z _=>v nw.tt z (nw::a::r)) (add z 1)) (beq (land z d) d))
     (beq (lor w a.s0) s)))
   true
   (let h:=lor t l
    Bool.rec false
     (let q:=xor i j
     Bool.rec false
      (Bool.rec false
       (z2 q fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun e _=>v nw.tt e (nw::r)) (add e 1))
       (X7 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac:=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac:=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 z8 ls za zb l2
def I5 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d8):ac:=
 Bool.rec
  (w4 ls (fun a _ b _=>G6 h e d pz f ws a b)
          (fun a _ b _=>G8 i h e d pz f ws a b) j)
  (Ag ws fun _ l2=>Z6 i h e d ls pz f ws l2)
  (beq g h)
def I6 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac:=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e6) (tt e h l:ℕ):ac:=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac:=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (i9 g tt h l x q z0 a b fun nw=>
         i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
        (j0 g tt h l x q z0 a b fun nw=>
         i5 p (l8 f) fun m=>i5 o m fun r=>k nw r)
        w)
     (Bool.rec (n2 tt ws) (n3 zb tt ws) w)
   Bool.rec (Bool.rec (Bool.rec (let s:=sub (sub e a.c) b.c;
     Bool.rec false
      (u fun nw r=>
       Bool.rec
        (j tt s (nw::a::b::r))
        (Bool.rec false (j tt s (nw::a::b::r)) (l5 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (Bool.rec false
     (let z1:=sub e b.c;
      Bool.rec false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (Bool.rec false
     (let z2:=sub e a.c;
      Bool.rec false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (Bool.rec false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac:=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac:=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 z8 ls y za l2
def P6 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g6 ws;let d:=succ nk;Bool.rec (Bool.rec false (Q3 ws fun h l0=>Bool.rec false (Bool.rec (P2 j k g e d sz ls pz f ws l0 [] 0) (H3 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (u8 i ws)
def Q1 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g6 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Ag ws fun d l2=>Bool.rec (B4 h j g d ls pz true i ws ws []) true (I6 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Z2 ws fun d l1d=>Bool.rec (B4 h j g d ls pz true i ws ws []) true (E6 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Z2 ws fun d m=>Bool.rec (B4 h j g d ls pz false i ws ws []) true (I5 h j g f d ls pz k ws m)) (beq sz e)) (Q3 ws fun d l0=>Bool.rec false (H3 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (u8 l ws)
def w3 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 4;Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>u8 d ws,fun _ _ ws=>u8 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v0 false d f ws,fun _ _ ws=>v0 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x9 false h d f ws,fun _ _ ws=>x9 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(P6 h d i g e (succ (succ k2)) ih0,Q1 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k8 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (w3 g d e h f k).2 ls pz ws else (w3 g d e h f k).1 ls pz ws
lemma N8 (f e g h d k:ℕ) :
  w3 f e g h d (k+3) =
   (P6 f e h d (shiftRight d 4) (k+2)
    (w3 f e g h d (k+2)).1,
    Q1 f e h d (shiftRight d 4) (k+2)
    (w3 f e g h d (k+2)).1
    (w3 f e g h d (k+2)).2):=by
 rfl
def A3 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W g7:=if chkT then (if beq (d4 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k4 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W g7:=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n3 v tt ws else n2 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=shiftRight f 4
 let znc:=xor k zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor p q
 let j:=land p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (d4 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A3 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n a.s0 a.a0)
  then A3 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A5 g other j n b.s0 b.a0)
  then A3 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A3 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g7
 | [],_,_=>[]
 | b::g,k,pmCut=>
  let sb:=e7 d b
  let r:=e5 j k g
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  k5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i4 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::rest,h,preCut=>
  let sa:=e7 d a
  k5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def D9 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g7:=
 let tt:=xor h a.tt
 if !A4 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t0 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (d4 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v3 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::post,h,d=>
  D9 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v3 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def u9 (f g e nk:ℕ) (p:ac×g7):W (ac×g7):=
 let sz:=g6 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (d4 false p.2.ws) g then
   (i4 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i4 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (v3 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m1 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m2 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:g7->ac) :
  (A3 d chkT chkS ls pz c).any f =
   if chkT then (beq (d4 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A3;cases chkT<;>cases chkS<;>cases beq (d4 false c) d<;>cases l5 d c<;>simp
lemma N2 (nw a b:J) (e f d:W J) :
  d4 false (nw::a::b::e5 e f d) =
   lor (b4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e5,m3,o2,z3,Y2,e7,i6];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d4 false e).testBit r<;>cases (d4 false f).testBit r<;>cases (d4 false d).testBit r<;>rfl
lemma y8 (nw a:J) (e f d:W J) :
  d4 false (nw::a::e5 e f d) =
   lor (lor (lor (lor (b4 e) (b4 f)) (b4 d)) nw.s0) a.s0:=by
 simp only[e5,m3,o2,z3,Y2,e7,i6];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d4 false e).testBit r<;>cases (d4 false f).testBit r<;>cases (d4 false d).testBit r<;>rfl
lemma Zt (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (Bool.rec false
   (G9 l e (shiftRight e 4) pz j ws a b k (b4 f) m n (q6 f) (land a.tt b.tt))
   (i3 ls a.tt b.tt (land a.tt b.tt))) =
  (k4 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e5 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold G9 i9 k4 e5;simp only[g3,k6,X3,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i3 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (d4 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n2 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 (land a.tt b.tt) ws<;>simp[i,g,m2]
lemma aA (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (Bool.rec false
   (H2 g m e (shiftRight e 4) pz k ws a b l (b4 f) n o (q6 f) (lor a.tt b.tt))
   (i3 ls a.tt b.tt (lor a.tt b.tt))) =
  (k4 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e5 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold H2 j0 k4 e5;simp only[g3,k6,X3,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i3 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (d4 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n3 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n3 g (lor a.tt b.tt) ws<;>simp[j,i,m2]
lemma O2 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀m g n,
   H3 i l d (shiftRight d 4) ls pz f ws (q6 m) g n =
    (i4 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀a g m k j,
   n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j=>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (H2 i l d (shiftRight d 4) pz f ws a b j p g k h tt) (i3 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (G9 l d (shiftRight d 4) pz f ws a b j p g k h tt) (i3 ls a.tt b.tt tt)))
    (q6 m) k j =
   (k5 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih=>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (H2 i l d (shiftRight d 4) pz f ws a b j (b4 h) g k (q6 h) tt) (i3 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (G9 l d (shiftRight d 4) pz f ws a b j (b4 h) g k (q6 h) tt) (i3 ls a.tt b.tt tt))=_;rw[e9,e9,ih];simp only[k5,e7,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e5,bd] using Zt i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e5,bd] using aA i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih=>
  intro g n
  conv_lhs=>unfold H3
  change Bool.rec (motive:=fun _=>ac) (H3 i l d (shiftRight d 4) ls pz f ws (q6 q) (a::g) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;exact o a g q [] n
lemma Ex (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀r i n,
   P2 h o d (shiftRight d 4) e sz ls pz l ws (q6 r) i n =
    (i4 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀(g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (Bool.rec false
    (g9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m=>
     Bool.rec false
      (g9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p=>
       g9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q=>
        E0 h o d (shiftRight d 4) e sz pz l ws g a b j (b4 f) i k (q6 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i3 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k4 h o d false e sz ls pz ws a b a.s0 b.s0 j (e5 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold E0 i9 j0 k4 e5
  simp only[f3,g3,A0,k6,X3,m3,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i3 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n2 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m1,m2,Bool.or_assoc];have hd:∀(b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases i3 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n3 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m1,m2,Bool.or_assoc];have hd:∀(b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih=>
  intro i n
  conv_lhs=>unfold P2
  change Bool.rec (motive:=fun _=>ac) (P2 h o d (shiftRight d 4) e sz ls pz l ws (q6 u) (a::i) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;clear ih
  have z:∀rem2 k j,
    n8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j=>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt=>
        Bool.rec false
         (g9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m=>
          Bool.rec false
           (g9 (lor a.lo b.lo) fun p=>g9 (lor a.hi b.hi) fun q=>
            E0 h o d (shiftRight d 4) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i3 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>
        Bool.rec false
         (g9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m=>
          Bool.rec false
           (g9 (land a.lo b.lo) fun p=>g9 (land a.hi b.hi) fun q=>
            E0 h o d (shiftRight d 4) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i3 ls a.tt b.tt tt)))
     (q6 rem2) k j =
    (k5 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2=>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) _)) true (g9 (land a.tt b.tt) _)=_;rw[e9,e9,ih2];simp only[k5,e7,aq,bd];congr 1
    . rw[f3];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e5] at hF;exact hF
    . congr 1;rw[f3];have hT:=v true a b j i k f;simp only[↓reduceIte,e5] at hT;exact hT
  exact z u [] n
abbrev F9 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac:=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0=>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev L8 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac:=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0=>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev L7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac:=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0=>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev I8 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac:=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0=>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev I7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac:=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0=>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev Q5 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac:=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (F9 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev Q6 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac:=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (L7 ls doAnd doOr a pre rest [] pre1 pre0) (L8 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (F9 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev Q7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac:=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0=>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (I7 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (I8 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma N7 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (zf:∀a b d e f,
   ws=d.reverse++a::(e.reverse++b::f)->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e5 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true->
   i3 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true)
  (zr:∀a b d e f,
   ws=d.reverse++a::(e.reverse++b::f)->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c4 d) (c4 e)) (e5 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true->
   i3 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true) :
  (i4 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true->
   z8 ls q w (f4 ws)=true:=by
 have n:∀(x:J) (xs:W J),lor (c4 xs) x.s1=c4 (x::xs):=fun x xs=>by
  change c4 xs|||x.s1=x.s1|||c4 xs;exact bl _ _
 have v:∀(x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀(d e:W J) (b:J),lor (lor (c4 d) (c4 e)) b.s1=lor (c4 d) (c4 (b::e)):=fun d e b=>by
  change (c4 d|||c4 e)|||b.s1=c4 d|||(b.s1|||c4 e);rw[bk,bl (c4 e) b.s1]
 have r:∀(d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold z8;dsimp only
 have zk:∀a d g e,
   ws=d.reverse++a::(e.reverse++g)->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true->
   F9 q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih=>
   intro e m h;simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>w a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>q a b (lor (c4 d) (c4 e)) (c4 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true;rw[e9,e9,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀a d g e,
   ws=d.reverse++a::(e.reverse++g)->
   ls≠0->a.tt≠ls->a.tt<=ls->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true->
   L8 ls q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih=>
   intro e m k o ze h;simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3,A0];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o5 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (X5 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g3,A0];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀a d g e,
   ws=d.reverse++a::(e.reverse++g)->
   ls≠0->a.tt≠ls->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true->
   L7 ls q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih=>
   intro e m k o h;simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Eq a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀a d g e,
   ws=d.reverse++a::(e.reverse++g)->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀b∈g,b.tt≠ls)->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true->
   I8 ls w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih=>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o5 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (X5 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀a d g e,
   ws=d.reverse++a::(e.reverse++g)->
   ls≠0->a.tt≠ls->(∀b∈g,b.tt≠ls)->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c4 d) (c4 e))).any (fun s=>u s.ls s.pz s.ws)=true->
   I7 ls q w a d (f4 g) e (lor (c4 d) (c4 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih=>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Eq a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀g d,
   ws=d.reverse++g->
   (i4 z z2 p true l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=true->
   Q5 q w (f4 g) d (c4 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih=>
   intro d m h;simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀g d,
   ws=d.reverse++g->
   ls≠0->
   (i4 z z2 p true l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=true->
   Q6 ls q w (f4 g) d (c4 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih=>
   intro d m k h;simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g3]
     by_cases zj:beq a.tt ls=true
     . simp only[zj,↓reduceIte];exact zk a d t [] (by simpa using m) h1
     . simp only[zj,ae,↓reduceIte];have o:a.tt≠ls:=fun he=>zj (beq_eq.mpr he)
       cases zo:ble a.tt ls
       .
        exact x2 a d t [] (by simpa using m) k o h1
       .
        exact x1 a d t [] (by simpa using m) k o (ble_eq.mp zo) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) k h2
 have zt:∀g d,
   ws=d.reverse++g->
   ls≠0->(∀x∈g,x.tt≠ls)->
   (i4 z z2 p true l sz ls pz ws g d (c4 d)).any (fun s=>u s.ls s.pz s.ws)=true->
   Q7 ls q w (f4 g) d (c4 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih=>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀x∈zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i4,e7,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g3]
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t=>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true;rw[g3]
    by_cases zj:beq a.tt ls=true
    . simp only[zj,↓reduceIte];rw[e9,af];simp only[i4,e7,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c4 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c4 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt∉t.map J.tt:=(bf.mp zy).1
        have zc:∀x∈t,x.tt≠ls:=fun x hx he=>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<-xa,<-xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma N9 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (hA:∀a b f d e h tt,
   n a (ck a) b (ck b) f (c4 h) d e (f5 ck h) tt =
   fAnd a b f (c4 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (hO:∀a b f d e h tt,
   o a (ck a) b (ck b) f (c4 h) d e (f5 ck h) tt =
   fOr a b f (c4 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (ws:W J) :
  w4 ls n o (f5 ck ws)=z8 ls fAnd fOr (f4 ws):=by
 have m:∀(x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have k:∀(d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have w:∀d:W J,b4 d=lor (b4 d) (b4 []):=fun d=>by change b4 d=b4 d|||0;simp
 have z0:∀a:J,a.s0=b4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀a d g e f,iF a (ck a) d (f5 ck g) e f=F9 fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,F9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀a d g e f,iL a (ck a) d (f5 ck g) e f=L8 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,L8] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀a d g e f,iG a (ck a) d (f5 ck g) e f=L7 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,L7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀a d g e f,iLN a (ck a) d (f5 ck g) e f=I8 ls fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,I8] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀a d g e f,iGN a (ck a) d (f5 ck g) e f=I7 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,I7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f5 ck g) d i=Q5 fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,Q5];rw[q,m,<-w d,ih (a::d) (lor i a.s1)]
 have s:∀g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f5 ck g) d i=Q6 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,Q6];rw[z,y,q,m,<-w d,ih (a::d) (lor i a.s1)]
 have r:∀g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f5 ck g) d i=Q7 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,Q7];rw[v,u,m,<-w d,ih (a2::d) (lor i a2.s1)]
 unfold w4 z8;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<-z0 a];rfl
 . exact t ws [] 0
lemma A8 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d8) (tt:ℕ) :
  D1 j e d pz h ws a b i f k l g tt =
  o6 j e d pz false h ws a false b false i f k l g tt:=by
 unfold D1 o6;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma A9 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d8) (tt:ℕ) :
  D4 i k e d pz h ws a b j f l m g tt =
  o7 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold D4 o7;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma D6 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d8) (tt:ℕ) :
  Ab l e d pz h ws a ka b kb j f i k g tt =
  o6 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold Ab
 cases ka<;>cases kb
 . exact A8 ..
 . simp[O0,o6,g3]
 . simp[O0,o6,g3]
 . rfl
lemma D8 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d8) (tt:ℕ) :
  Af i m e d pz h ws a ka b kb k f j l g tt =
  o7 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold Af
 cases ka<;>cases kb
 . exact A9 ..
 . simp[O1,o7,g3]
 . simp[O1,o7,g3]
 . rfl
lemma En (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d8) :
  Y0 g h e d ls pz f ws l1 =
  w4 ls (fun a _ b _=>D1 h e d pz f ws a b)
         (fun a _ b _=>D4 g h e d pz f ws a b) l1:=by
 unfold Y0 w4;rfl
abbrev e0 (UB:ℕ) (isOr:ac) (a b:J):J:=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight UB 4) zc⟩
abbrev z5 (cell m60 UB maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac:=
 g9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0=>
  Bool.rec false
   (g9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo=>
    g9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi=>
    g9 (xor zlo zhi) fun zs1=>
    g9 (lor (lor (lor (c4 pre) (c4 mid)) (c4 post)) zs1) fun baseZ=>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac:=
      Bool.rec false (g9 (land zlo zs1) fun zs0=>g9 (xor zs1 zs0) fun za0=>Bool.rec (i9 (shiftRight UB 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (l8 (f4 post)) fun m=>i5 pre m fun r=>k nw r) (j0 (shiftRight UB 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (l8 (f4 post)) fun m=>i5 pre m fun r=>k nw r) isOr) (Bool.rec (n2 tt ws) (n3 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (g9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (l5 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab UB) UB)) true (Bool.rec false (g9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb UB) UB)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (g9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza UB) UB)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 UB) UB)
def f7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def x0 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (d4 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else true)
end FastEval
section Soundness
def I2 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 32^L/\∀l < L,c8 x l<=1/\(c8 x l=1->P l)
structure d9 (M:ℕ) (UF:W (ℕ×ℕ)) (UA:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q8 UF w.tt
 hhi:w.hi=q7 UF w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:I2 w.a UA.length (fun l=>w.tt&&&(UA.getD l (0,0)).1=0)
 hb:I2 w.b UA.length (fun l=>w.tt&&&(UA.getD l (0,0)).1=(UA.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n6 UA.length^^^w.c
lemma n1 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d9 M e d w) :
  I2 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p0];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Z7 i g;refine ⟨h1,fun he=>(u0 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n0 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v8 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma aQ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma cM {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[q9,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,cI]
 . rw[ha.hhi,hb.hhi,cG]
 . refine ⟨r5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Z7 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q9];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨t8 ha.hb.1,fun l hl=>?_⟩;rw[u4];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=P8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q9,uP (h2 he).1,vP (h2 he).2,cm]
lemma cS {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r8,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,cQ]
 . rw[ha.hhi,hb.hhi,cO]
 . refine ⟨t8 ha.ha.1,fun l hl=>?_⟩;rw[u4];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=P8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Z7 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8];rcases h2 he with h | h
   . rw[uP h,bl,y9 (by rw[bn,cm])]
   . rw[vP h,y9 (by rw[bn,cm])]
lemma cN {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀pq∈d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀p∈e,p.1&&&M=p.1)
  (ha:d9 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d9 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,cJ (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,cH (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,r7,r6]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0)∈e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[H1 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0)∈e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[H1 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma bB {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀p∈e,p.1≠0)
  (ha:d9 M o e a) (hb:d9 M o e b)
  (m:pz < 32^e.length)
  (g:∀l < e.length,16<=c8 pz l)
  (v:∀l < e.length,c8 pz l<=30)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀(w:J),d9 M o e w->∀l < e.length,¬(c8 w.a l=1/\c8 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0)∈e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 32^e.length:=ha.hnc ▸ Fc (X6 _) (n1 ha).1;have hnc_lt_b:b.nc < 32^e.length:=hb.hnc ▸ Fc (X6 _) (n1 hb).1;have x:a.c < 32^e.length:=(n1 ha).1;have hbc_lt:b.c < 32^e.length:=(n1 hb).1
 have j:=W6 e.length pz (a.c&&&b.c) m (t8 x) (fun l hl=>by
  rw[u4];have:=v l hl;have:=((n1 ha).2 l hl).1;have:=((n1 hb).2 l hl).1;have:=(P8 (by omega:c8 a.c l<=1) (by omega:c8 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i0,i6]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 32^e.length:=r5 (t8 ha.ha.1) (t8 hb.ha.1);have k:zc < 32^e.length:=r5 (r5 ha.ha.1 hb.ha.1) (t8 ha.hb.1)
   have f:∀l < e.length,c8 d l<=1/\c8 d l+c8 (a.c&&&b.c) l=c8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=aS h1 h2 h3 h4 h5 h6
    have t:c8 a.nc l=1^^^(c8 a.a l|||c8 a.b l):=by
     rw[ha.hnc,ha.hc,H6,G3 _ _ hl,p0]
    have s:c8 b.nc l=1^^^(c8 b.a l|||c8 b.b l):=by
     rw[hb.hnc,hb.hc,H6,G3 _ _ hl,p0]
    have z:c8 a.c l=c8 a.a l|||c8 a.b l:=by rw[ha.hc,p0]
    have y:c8 b.c l=c8 b.a l|||c8 b.b l:=by rw[hb.hc,p0]
    simpa[d,zc,p0,u4,t,s,z,y] using u
   have i:=l9 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l9 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ep e.length _ _ i.1 h.1 (fun l hl=>by
    change c8 (pz - d) l=c8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 32^e.length:=r5 (t8 ha.hb.1) (t8 hb.hb.1);have k:zc < 32^e.length:=r5 (t8 ha.ha.1) (r5 ha.hb.1 hb.hb.1)
   have f:∀l < e.length,c8 d l<=1/\c8 d l+c8 (a.c&&&b.c) l=c8 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=aZ h1 h2 h3 h4 h5 h6
    have t:c8 a.nc l=1^^^(c8 a.a l|||c8 a.b l):=by
     rw[ha.hnc,ha.hc,H6,G3 _ _ hl,p0]
    have s:c8 b.nc l=1^^^(c8 b.a l|||c8 b.b l):=by
     rw[hb.hnc,hb.hc,H6,G3 _ _ hl,p0]
    have z:c8 a.c l=c8 a.a l|||c8 a.b l:=by rw[ha.hc,p0]
    have y:c8 b.c l=c8 b.a l|||c8 b.b l:=by rw[hb.hc,p0]
    simpa[d,zc,p0,u4,t,s,z,y] using u
   have i:=l9 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l9 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ep e.length _ _ i.1 h.1 (fun l hl=>by
    change c8 (pz - d) l=c8 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Yt {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) (f:ac) :
  ∀l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c8 (a.c&&&b.c) l<=c8 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u4,p0]
 . exact Zi h1 h2 h3 h4
 . exact Zu h1 h2 h3 h4
lemma cC (M p q a b z:ℕ) (hz:z∈e8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma cL (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z∈g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma E1 (M p q a b z:ℕ) (hz:z∈e8 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bT (M p q a b z:ℕ) (hz:z∈e8 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma D0 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀pq∈e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀w∈ws,d9 M e i w)
  (h:i8 (e8 M) (g2 M) f nu zs (ws.map J.tt).toFinset) :
  d4 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Yj (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (cC M e[r].1 e[r].2) (cL M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m7 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m7 (k w hw)] at j;simp[hr] at j
lemma X0 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀pq∈d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀w∈ws,d9 M d f w)
  (h:i8 (e8 M) (g2 M) e 0 zs (ws.map J.tt).toFinset) :
  d4 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Yk (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (E1 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n0 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[n0 (i w hw)] at g;simp[hr] at g
lemma B0 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀pq∈d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀w∈ws,d9 M d g w)
  (h:i8 (e8 M) (g2 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  d4 false ws=2^d.length - 1:=by
 have f:=o4 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=W9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (E1 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n0 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[n0 (l w hw)] at i;simp[hr] at i
lemma W1 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀pq∈d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀(zs:W ℕ) (nu:ℕ) (s:ad ℕ),i8 (e8 M) (g2 M) j nu zs s->s.card=zs.length->
  ∃ R S:ad ℕ,R⊆s/\S⊆s/\Disjoint R S /\
   ∀r (hr:r < d.length),
    (∃ w∈R,w.testBit d[r].1=true/\w.testBit d[r].2=false) \/
    (∃ w∈S,w.testBit d[r].1=false/\w.testBit d[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={j} at h;simp[h] at hc
 | cons z zs ih=>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z∉e:=fun hm=>y (hs ▸ bw _ hm);have l:=o4 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a∈e\/b∈e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=W9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (E1 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases E1 M d[r].1 d[r].2 a b w hz hd with h1 | h2
        . exact inl ⟨a,hs' ▸ by simp,h1⟩
        . exact inl ⟨b,hs' ▸ by simp,h2⟩
      . exact inl ⟨w,hs' ▸ by simp[hw'],hd⟩
    . push Not at m;obtain ⟨i,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw[hs',bv (by simp[zl,i]),bv p]
      have k:(insert z e).card=zs.length:=by
       rw[bv q];simp only[bg] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z⊆e:=fun u hu=>
       (bh.mp (hR' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      have zg:S'.erase z⊆e:=fun u hu=>
       (bh.mp (hS' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      by_cases zb:z∈R'
      . have za:z∉S':=cz.mp n zb;have f:S'⊆e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ ce a (ce b zh),
         f.trans (fun u hu=>hs' ▸ by simp[hu]),?_,fun r hr=>?_⟩
        . rw[cz];intro u hu zc;rcases bh.mp hu with rfl | zf
          . exact i (f zc)
          . rcases bh.mp zf with rfl | ze
            . exact p (f zc)
            . exact cz.mp n (cu.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases E1 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
              . exact inl ⟨a,by simp,h1⟩
              . exact inl ⟨b,by simp,h2⟩
            . exact inl ⟨w,by simp[v,hw],z2⟩
          . exact inr ⟨w,hw,z1⟩
      . by_cases za:z∈S'
        . have g:R'⊆e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           g.trans (fun u hu=>hs' ▸ by simp[hu]),
           hs' ▸ ce a (ce b zg),?_,fun r hr=>?_⟩
          . rw[Finset.disjoint_right];intro u hu zd;rcases bh.mp hu with rfl | zf
            . exact i (g zd)
            . rcases bh.mp zf with rfl | ze
              . exact p (g zd)
              . exact Finset.disjoint_right.mp n (cu.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact inl ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases bT M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R'⊆e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S'⊆e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z∉e:=fun hm=>y (hs ▸ bw _ hm);have l:=o4 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a∉e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=W9 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (E1 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Ei {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀w∈ws,d9 M e z1 w)
  (R S:ad ℕ)
  (hR:R⊆(ws.map J.tt).toFinset) (hS:S⊆(ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀r (hr:r < e.length),
   (∃ u∈R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u∈S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  l5 (2^e.length - 1) ws=true:=by
 rw[H4,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e4 ws
 have y:∀w∈ws,land d w.s0≠0->w.tt∈R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n0 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m7 (h w hw)];simp[hr,l.1,l.2]
  have k:(e4 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;rw[<-p,l.1] at g;cases g
 have x:∀w∈ws,land d w.a0≠0->w.tt∈S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v8 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m7 (h w hw)];simp[hr,m.1,m.2]
  have k:(e4 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;rw[<-p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=G4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m6;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Zy,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold w9;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n0 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w9;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v8 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(w9 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold w9 at n;split_ifs at n
       . rw[m7 (h w hw)] at n;simp[hr] at n
       . rw[v8 (h w hw)] at n;simp[hr] at n
       . rw[n0 (h w hw)] at n;simp[hr] at n
lemma W7 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀pq∈f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀w∈ws,d9 M f l w)
  (h:i8 (e8 M) (g2 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l5 (2^f.length - 1) ws=true:=by
 have g:=o4 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B0 hp m j h (Nat.le_refl _) (by omega);refine Ei ws j (ws.map J.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m0,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[n0 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩:=
    W1 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Ei ws j R S hR hS n q
lemma Zz {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀pq∈d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀w∈nw::r,d9 M d p w)
  (h:i8 (e8 M) (g2 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (d4 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (d4 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o4 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R⊆((nw::r).map J.tt).toFinset/\S⊆((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀i (hi:i < d.length),
    (∃ u∈R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u∈S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B0 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m0,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[n0 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact W1 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀w∈r,d9 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀i,d.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw[m0];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m7 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt∈R
 . left;apply aw;intro i;rw[i6,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n0 e];simp[hi,m,l]
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n0 e];simp[hi]
 . right;apply aw;intro i;rw[i6,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v8 e];simp[hi,m,l]
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v8 e];simp[hi]
lemma Ew {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀pq∈d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀w∈nw::kw::r,d9 M d s w)
  (h:i8 (e8 M) (g2 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A5 (2^d.length - 1) (d4 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o4 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R⊆((nw::kw::r).map J.tt).toFinset/\S⊆((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀i (hi:i < d.length),
    (∃ u∈R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u∈S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B0 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m0,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[n0 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact W1 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀w∈r,d9 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀i,d.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw[m0];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m7 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀(b1 b2:ac),
   (b1=true->nw.tt∉S)->(b1=false->nw.tt∉R)->
   (b2=true->kw.tt∉S)->(b2=false->kw.tt∉R)->
   lor (lor (d4 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i6,i6,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n0 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n0 f];simp[hi,p,o]
        . left;left;rw[m0,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m7 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v8 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v8 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m0,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m7 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v8 e,v8 f];simp[hi]
    . rw[v8 e,n0 f];simp[hi]
    . rw[n0 e,v8 f];simp[hi]
    . rw[n0 e,n0 f];simp[hi]
 unfold A5;simp only[e9,af,beq_eq]
 by_cases z0:nw.tt∈R<;>by_cases z1:kw.tt∈R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma X1 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i8 (e8 M) (g2 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  v0 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil=>
  obtain ⟨a,rfl,ha⟩:=N4 j h;simp[v0,ha]
 | cons z zs=>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z∉e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<-cb J.tt,<-bR j,hs',Finset.card_pair u]
    match ws,o,hs' with
    | [x,y],_,hs'=>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt∈({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt∈({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[e8,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v0,e9,h1,h2,<-he]
     . rcases hz.1 with he | he
       . simp only[v0,e9,af,beq_eq,i0];left;rw[h1,h2,bo,<-he]
       . simp only[v0,e9,af,beq_eq,i6];right;rw[h1,h2,bl,<-he]
  . cases nb with
    | false=>simp at n
    | true=>
     change insert z e={d} at f;have k:z∉e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=N4 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<-Nat.xor_assoc] using this.symm
     simp[v0,e9,hx,t]
lemma Er {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀w∈ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:i8 (e8 M) (g2 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  x9 nb M e (M^^^e) ws=true:=by
 have j:∀a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=X1 xd h h1
   cases ws with
   | nil=>simp[v0] at zw
   | cons a t=>
    cases t with
    | nil=>simpa[x9,v0] using zw
    | cons b t2=>
     cases t2 with
     | nil=>
      simp only[v0,e9,af,beq_eq] at zw;simp only[x9,e9,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v0] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o4 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_=>
    have xv:∃ za o s1 h8,
      za.toNat+o.toNat<=nb.toNat /\
      q4 (e8 M) (g2 M) za (ws.map J.tt).toFinset z1 s1 /\
      q4 (e8 M) (g2 M) o s1 z2 h8/\h8={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨h8,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨h8,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,h8,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,h8,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,h8,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,h8,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,h8,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2∉zr:=fun hm=>xj (hs1 ▸ bw _ hm)
    have xt:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv xr,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=e:=Finset.singleton_injective (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1∉d:=fun hm=>xk (hs0 ▸ bw _ hm)
    have x2:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a∈(∅:ad ℕ)) (Finset.notMem_empty a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a∈(∅:ad ℕ)) (Finset.notMem_empty a)
    match ws,ze,x2 with
    | [x],_,_=>
     have zo:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     cases za with
     | false=>
      exfalso;rcases z with ⟨a,b,x1,rfl,_⟩;have ha:a∈({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);have hb:b∈({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);simp only[bj] at ha hb;exact x1 (ha.trans hb.symm)
     | true=>
      rcases z with ⟨a,rfl,zc⟩;have xs:x.tt=a:=(bj.mp (zo ▸ bx _ (by simp))).symm;have f:z1=M^^^a:=bj.mp (bi.mp zc).1
      have zv:d⊆{a}:=fun u hu=>by
       have:u∈({x.tt}:ad ℕ):=zo ▸ bw _ hu;simpa[xs] using this
      cases o with
      | false=>
       exfalso;rcases s with ⟨u,v,z0,rfl,l⟩;have zt:({u,v}:ad ℕ)⊆{z1,a}:=hs1' ▸ ce z1 zv;have hu:u=z1\/u=a:=by simpa using zt (by simp)
       have hv:v=z1\/v=a:=by simpa using zt (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zb:=j a (xs ▸ zu x (by simp));simp only[e8,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xb (h.trans (f ▸ zb.1))
         . exact xa (h.trans (f ▸ zb.2))
       . rcases l.1 with h | h
         . exact xb (h.trans (bo _ _ ▸ f ▸ zb.1))
         . exact xa (h.trans (bl _ _ ▸ f ▸ zb.2))
      | true=>
       cases nb<;>simp at zh
    | [x,y],_,_=>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp xd).1
     have xh:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have i:∀u,u∈A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<-xh] at hu;simpa only[bh,bj] using hu
     cases za with
     | false=>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
       rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
        first | exact absurd rfl x1 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
      have zn:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only[e8,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact zc.1
       . rcases zc.1 with h | h
         . left;rw[h,bo]
         . right;rw[h,bl]
      cases o with
      | false=>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zf:z1=u\/z1=v:=by
        have:z1∈({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
       have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zf with rfl | rfl
        . have hv:v∈d:=(bh.mp (hs1'.symm ▸ (by simp:v∈({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
        . have hu:u∈d:=(bh.mp (hs1'.symm ▸ (by simp:u∈({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zk⟩:=zg;simp only[e8,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[x9,e9,af,beq_eq,i0,i6];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
       . right;right;left;rw[h,(g x.tt y.tt).1]
       . left;rw[h,(g x.tt y.tt).2.1]
       . right;right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).1,bo]
       . right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).2.1]
       . left;rw[h,(g x.tt y.tt).2.2.1]
       . right;right;right;left;rw[h,(g x.tt y.tt).2.2.2]
       . right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.1]
       . right;right;right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.2,bl]
      | true=>
       cases nb with
       | false=>simp at zh
       | true=>
        rcases s with ⟨u,rfl,l⟩;have xi:z1=u:=bj.mp (hs1' ▸ cg z1 d)
        have zm:z1=M^^^e:=by
         have h1:=bj.mp (bi.mp l).1;rw[<-xi] at h1;have:=congrArg (M^^^·) h1;simpa[<-Nat.xor_assoc] using this.symm
        simp only[x9,e9,af,beq_eq,i0,i6,r3];rcases zn with he | he
        . right;right;right;right;left;exact he.symm.trans zm
        . right;right;right;right;right;left;exact he.symm.trans zm
     | true=>
      cases nb with
      | false=>simp at zh
      | true=>
       cases o with
       | true=>simp at zh
       | false=>
        rcases z with ⟨a,rfl,zc⟩;rcases s with ⟨u,v,z0,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bj.mp (bi.mp zc).1
        have zf:z1=u\/z1=v:=by
         have:z1∈({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
        have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zf with rfl | rfl
         . have hv:v∈d:=(bh.mp (hs1'.symm ▸ (by simp:v∈({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
         . have hu:u∈d:=(bh.mp (hs1'.symm ▸ (by simp:u∈({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zk⟩:=zg;simp only[e8,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[x9,e9,af,beq_eq,i0,i6,r3];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have zb:=j x.tt (zu x (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
        . rcases zi with h | h
          . right;right;right;right;right;right;left;exact (f ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
        . rcases zi with h | h
          . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw[bl];exact (f ▸ h).symm
        . exfalso;have zb:=j y.tt (zu y (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
    | [x,y,w],_,_=>
     have zx:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp xd;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have xg:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zq:(A1 ∪ d).card=3:=by
      rw[<-xg,bv (by simp[zx.1,zx.2.1]),
        bv (by simp[zx.2.2]),cd]
     cases za with
     | true=>
      exfalso;rcases z with ⟨a,rfl,_⟩
      have zp:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,z0,rfl,_⟩;have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
         rw[bv zl] at xm;omega
       . rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
         rw[bv zl] at xn;omega
      have hu:=cf ({a}:ad ℕ) d;rw[cd] at hu;omega
     | false=>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      cases o with
      | true=>
       exfalso;rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
       rw[bv zl] at xn;have hr0:d.card=0:=by omega
       have hu:=cf ({a,b}:ad ℕ) d;have h2:=ct a {b};simp at h2;omega
      | false=>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zp:d.card=1:=by
        have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
        rw[bv zl] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zp;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u∈({z1,c}:ad ℕ):=hs1' ▸ by simp
        have h2:v∈({z1,c}:ad ℕ):=hs1' ▸ by simp
        simp only[bh,bj] at h1 h2
        rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zz:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
        rw[xg];ext q;simp only[Finset.mem_union,bh,bj];tauto
       have xq:a≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xo:b≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a∈({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hb:b∈({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hc':c∈({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        simp only[bh,bj] at ha hb hc'
        rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl x1
         | exact absurd rfl xq
         | exact absurd rfl xo
         | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
         | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
         | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
       simp only[e8,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[x9,e9,af,beq_eq,i0,i6]
       have xe:∀p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aw;intro k;simp only[ar,au];
          cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       rcases xc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases zc.1 with rfl | rfl<;>rcases zi with h | h
       all_goals
        try (rw[bo y.tt x.tt] at h)
        try (rw[bl y.tt x.tt] at h)
        try (rw[bo w.tt x.tt] at h)
        try (rw[bl w.tt x.tt] at h)
        try (rw[bo w.tt y.tt] at h)
        try (rw[bl w.tt y.tt] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp[<-h]
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
def g8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c8 w.c l).sum
lemma Za {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀w∈ws,d9 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g8]
 | cons w f ih=>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀x∈f,d9 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n1 g).2 l hl;simp only[g8,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt∉(f.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true):=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g8 at iht;omega
  . have n:c8 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q5 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop:=
 pz < 32^d.length /\
 ∀l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c8 pz l<=30 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m9 (e8 e) (g2 e) u un (f e) av /\
   (∀w∈ws,j9 e av (w.tt&&&e)) /\
   c8 pz l+lb_l+g8 ws l=16+u+k
lemma Zl {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q5 d e k nu2 pz ws) (hle:f<=nu2) :
  q5 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma D2 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀p∈d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀w∈ws,d9 M n d w)
  (j:q5 avM_fn d k nu pz ws)
  (z0:i8 (e8 M) (g2 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[t9 d.length pz j.1];intro l hl
 have v:d.getD l (0,0)∈d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀t∈(ws.map J.tt).toFinset,j9 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Dy f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Ev r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (O9 g (by omega) z)
 have hfc:=Za z2 y hl;omega
lemma Yw {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀(l1 j:W J) (e:ℕ) (f:W J) (c:g7),
   (c∈k4 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (d4 d l1)) (e5 l (l1.reverse++j) f) f false \/
    c∈k4 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (d4 d l1)) (e5 l (l1.reverse++j) f) f true)->
   c∈k5 k m i d g sz ls pz ws a (e7 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil=>
  intro j e f c hc;simp only[cq,k5,bp,List.reverse_nil,z7,i6,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih=>
  intro j e f c hc;simp only[ci,k5,bp];right;apply ih (y::j) (lor e (e7 d y)) f c;simpa[be,bd,o2,i6,bk] using hc
lemma Yx {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀(l0 i:W J) (e:ℕ) (l1 f:W J) (c:g7),
   (c∈k4 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (d4 d l0)) (d4 d l1)) (e5 (l0.reverse++i) l1.reverse f) f false \/
    c∈k4 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (d4 d l0)) (d4 d l1)) (e5 (l0.reverse++i) l1.reverse f) f true)->
   c∈i4 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil=>
  intro i e l1 f c hc;simp only[cq,i4,bp,List.reverse_nil,z7,i6,cs] at hc ⊢;left;exact Yw l1 [] e f c (by simpa using hc)
 | cons y ys ih=>
  intro i e l1 f c hc;simp only[ci,i4,bp];right;apply ih (y::i) (lor e (e7 d y)) l1 f c;simpa[be,bd,o2,i6,bk] using hc
lemma aE {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀(l0 h:W J) (d:ℕ) (e:W J) (c:g7),
   c∈D9 i j g f sz ls pz ws a (lor d (d4 false l0)) ((l0.reverse++h).reverse++e) e->
   c∈v3 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil=>
  intro h d e c hc;simp only[cq,v3,bp,List.reverse_nil,z7,i6,cs] at hc ⊢;left;exact hc
 | cons y ys ih=>
  intro h d e c hc;simp only[ci,v3,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o2,e7,i6,bk] using hc
lemma Ff {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):g8 l1 l=g8 l2 l:=
 (hp.map _).sum_eq
lemma Yi {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d9 M zh e a) (n:d9 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt∈e8 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q5 y e (k+1) nu pz ws)
  (zl:∀l < e.length,16<=c8 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let xb:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  q5 y e k nu pz' xb /\
  (z0 < 32^e.length/\∀l < e.length,c8 z0 l<=30 /\
   c8 z0 l+c8 nw.c l=c8 pz l+c8 (a.c&&&b.c) l):=by
 have g:=n1 j;have h:=n1 n;have zn:a.c&&&b.c < 32^e.length:=t8 g.1
 have zp:nw.c < 32^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact r5 (r5 j.ha.1 n.ha.1) (t8 j.hb.1)
  . exact r5 (t8 j.ha.1) (r5 j.hb.1 n.hb.1)
 have z:∀l < e.length,c8 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u4,p0]
  . exact aL h1 h2 h3 h4
  . exact aR h1 h2 h3 h4
 have zg:∀l < e.length,c8 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u4];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (P8 h1 h2).1
 have zm:=W6 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l9 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Yt j n m
 have d:∀l < e.length,c8 ((pz+(a.c&&&b.c)) - nw.c) l<=30 /\
   15<=c8 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c8 ((pz+(a.c&&&b.c)) - nw.c) l+c8 nw.c l=c8 pz l+c8 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c8 (a.c&&&b.c) l<=c8 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m9 (e8 zo) (g2 zo) u' un' (y zo) av' /\
    (∀w∈(nw::a::b::r),j9 zo av' (w.tt&&&zo)) /\
    c8 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g8 (nw::r) l=16+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a∈ws:=v.mem_iff.mpr (by simp);have p:b∈ws:=v.mem_iff.mpr (by simp);have zb:∀x∈r,x∈ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c8 a.c l+c8 b.c l+g8 r l:=by
   rw[Ff v l];simp only[g8,bL,da];omega
  have hsum_nwr:g8 (nw::r) l=c8 nw.c l+g8 r l:=by
   simp only[g8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c8 a.c l=0/\c8 b.c l=0
  . rcases El av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Eh zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c8 (a.c&&&b.c) l=0:=by rw[u4,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Ej zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact inr (inr (cg _ _))
        . rw[hwa];rcases f a q with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rw[hwb];rcases f b p with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rcases f w (zb w zj) with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
      . have x1:c8 (a.c&&&b.c) l=0:=by rw[u4,t.1,t.2];rfl
        omega
  . have zs:c8 a.c l=1\/c8 b.c l=1:=by omega
    have za:j9 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u0 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h0];left;simp
         . rw[r8,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h1,bo,bn,cm];exact f b p
         . rw[r8,h1,bl,y9 (by rw[bn,cm])];right;left;rfl
     . rcases (u0 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h0];left;simp
         . rw[r8,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h1,bn,cm];exact f a q
         . rw[r8,h1,y9 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(aK zz zy).2 zs;rw[u4] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::b::r) l=c8 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::a::r) l=c8 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l9 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g8 (nw::a::b::r) l=c8 a.c l+c8 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Yn {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀p∈d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d9 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt∈g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q5 m d (k+1) 1 pz ws)
  (i:∀l < d.length,16<=c8 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q5 m d k 0 pz' zh /\
  (z < 32^d.length/\∀l < d.length,c8 z l<=30/\c8 z l=c8 pz l - c8 a.c l):=by
 have g:=n1 zd
 have e:=l9 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m9 (e8 z1) (g2 z1) u' un' (m z1) av' /\
    (∀w∈(nw::a::r),j9 z1 av' (w.tt&&&z1)) /\
    c8 (pz - a.c) l+lb_l+g8 (nw::r) l=16+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0)∈d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a∈ws:=v.mem_iff.mpr (by simp);have s:∀x∈r,x∈ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c8 a.c l+g8 r l:=by
   rw[Ff v l];simp only[g8,bL,da]
  have hsum_nwr:g8 (nw::r) l=c8 a.c l+g8 r l:=by
   simp only[g8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c8 a.c l=0
  . rcases Em (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Eh t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Ek t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c8 a.c l=1:=by omega
    have q:j9 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,H1 (y _ zb)];rcases (u0 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
     . right;left;rw[h0,Nat.xor_zero]
     . left;rw[h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw[hwa];exact f a j
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o<;>simp only[↓reduceIte,ae]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl
   exact ⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zf:=l9 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g8 (nw::a::r) l=c8 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma W8 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀w∈ws,d9 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀n f,
   ws=f.reverse++n->
   (v3 M (2^d.length - 1) i g sz ls pz ws n f (b4 f)).any (fun s=>l s.ls s.pz s.ws)=true->
    B4 M (2^d.length - 1) i (b4 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih=>
  intro f y h;simp only[v3,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (B4 M (2^d.length - 1) i (b4 ws) ls pz e l ws m (a::f)) true _=true;rw[e9,af];rcases h with h1 | h2
  . left;unfold D9 at h1
    cases hp':A4 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t0 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m1,List.any_cons,bc,bq,z,ak,<-ze,m3,af] at h1;simp only[Z9,g3,A0,k6,m3]
    have p:beq (lor (d4 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a∈ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀r,d.length<=r->(d4 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,m0,m7 o]
      have h1:ws.any (fun w=>(e7 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[n0 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀(x:ℕ),lor (lor (d4 false f) (d4 false m)) a.a0=x->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1)->
       lor (d4 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i6,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<-i6,v,ax];simp[hr]
        rw[<-hx] at t
        have q:d4 false ws|||a.s1=((d4 false f|||d4 false m)|||a.a0)|||a.s0:=by
         rw[y,z3,Y2,o2,<-aQ o];apply aw;intro j;simp only[au,e7]
         cases (d4 false f).testBit j<;>cases (d4 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:b4 (a::f)=lor (b4 f) a.s0:=by
     change a.s0|||b4 f=b4 f|||a.s0;exact bl _ _
    rw[<-za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma M9 {L pz δ c:ℕ}
  (n:pz < 32^L) (j:∀l < L,16<=c8 pz l)
  (hδ_lt:δ < 32^L) (hδ_le:∀l < L,c8 δ l<=1)
  (k:c < 32^L) (m:∀l < L,c8 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=true) :
  beq (land (sub pz c) (f8 L)) (f8 L)=true:=by
 have d:=l9 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀l < L,16<=c8 (pz - δ) l:=
  (t9 L (pz - δ) d.1).mp (by simpa[i0,beq_eq] using h1)
 have f:=l9 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀l < L,16<=c8 (pz - δ - c) l:=
  (t9 L (pz - δ - c) f.1).mp (by simpa[i0,beq_eq] using h2)
 have e:=l9 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((t9 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Eo {L x1 y1 x2 y2:ℕ}
  (h:x1 < 32^L/\∀l < L,c8 x1 l<=1)
  (f:y1 < 32^L/\∀l < L,c8 y1 l<=1)
  (g:x2 < 32^L/\∀l < L,c8 x2 l<=1)
  (e:y2 < 32^L/\∀l < L,c8 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 32^L /\
  ∀l < L,c8 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀a b:ℕ,a < 32^L->b < 32^L->(a&&&b) < 32^L/\(a|||b) < 32^L:=by
  intro a b ha hb;have i:(32:ℕ)^L=2^(5*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i6,i0,p0,u4];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma P7 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d9 M e d w) :
  w.nc < 32^d.length/\∀l < d.length,c8 w.nc l<=1:=by
 have hc:=n1 hw;have h1:n6 d.length < 32^d.length:=X6 d.length;have f:(32:ℕ)^d.length=2^(5*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[H6,G3 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c8 w.c l<;>decide
lemma Ed {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀w∈ws,d9 M e j w) (ha:a∈ws) (hb:b∈ws)
  (h:lor (b4 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i6,i0,r3,au,ar,ay] at g;rw[<-g]
 cases d:(b4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,m0,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,m0,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i0,i6,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma aI {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i0,i6,r3,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma aJ {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i0,i6,r3,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma O4 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w∈e5 e f d):w∈ws:=by
 rw[g];unfold e5 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma N3 {M:ℕ} {d f:W (ℕ×ℕ)} {UB:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀w∈ws,d9 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:d4 false (e0 UB isOr a b::k::e5 i j h)=2^d.length - 1) :
  b4 ws=2^d.length - 1:=by
 rw[m3];have ha:d9 M d f a:=l a (g ▸ by simp)
 have hb:d9 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m0]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(d4 false (e0 UB isOr a b::k::e5 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[m0,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases aI ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,O4 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[n0 (l w hw)];simp[hr]
lemma Yd (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=true<->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil=>
  simp only[e4,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih=>
  simp only[e4,au,ar,af,ah,Y8,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil=>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1'=>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma C9 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀u∈ws,d9 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w∈e5 k l d)
  (v:m6 ((2^e.length - 1)^^^e4 ws) w=false) :
  l5 (2^e.length - 1) (e0 n p a b::i::e5 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d9 M e q a:=zh a (z ▸ by simp)
 have hb:d9 M e q b:=zh b (z ▸ by simp)
 have zc:w∈ws:=O4 z t;have s:d9 M e q w:=zh w zc
 have j:(a::b::e5 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e5 k l d) ws:=by
   rw[z];unfold e5;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<-bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e5 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e0 n p a b::i::e5 k l d
 have za:∀r,w.s1.testBit r=true->(e4 ws).testBit r=false->(e4 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(e4 g).testBit r=true:=by cases h:(e4 g).testBit r<;>simp_all
  rw[Yd] at ht;have x:∀u∈ws,u.s1.testBit r=true->u=w:=fun u hu zq=>G4 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e0 n p a b).s1.testBit r=false:=by
   cases h:(e0 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases aJ ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e0 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<-(List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a=>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<-(List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e5 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (O4 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (O4 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m6 (o^^^e4 g) w=false:=by
  unfold m6 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀f:ℕ,(∀r,f.testBit r=true->w.s1.testBit r=true)->
    beq (land (o^^^e4 ws) f) 0=false->beq (land (o^^^e4 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^e4 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e4 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e4 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i0,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m7 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^e4 g)&&&f).testBit r=false:=by rw[<-i0,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e4 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[H4]
 have zf:g.all (m6 (o^^^e4 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma D3 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w∈ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w∈e5 e f d:=by
 rw[g] at hw;unfold e5;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Dz {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x∈ws) (hy:y∈ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih=>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Zk {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w∈e5 l n j,P w=true:=by
 have e:u1∈ws.filter P:=by rw[hf];simp
 have d:u2∈ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D3 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D3 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<-Dz g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<-Dz g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Zj {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w∈e5 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1∈ws.filter P:=by rw[hf];simp
 have f:u2∈ws.filter P:=by rw[hf];simp
 have e:u3∈ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,D3 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,D3 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,D3 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma aO {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀w∈ws,d9 M zd n w)
  (z0:pz < 32^n.length) (zf:∀l < n.length,16<=c8 pz l)
  (xk:succ sz=j) :
  (i4 M (2^zd.length - 1) (f8 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true->
   E6 M (2^zd.length - 1) (f8 n.length) (shiftRight (f8 n.length) 4) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true:=by
 let e:=f8 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀(ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d)->
   ((l5 k (e0 e m a b::a::e5 g i d)=true \/
    l5 k (e0 e m a b::b::e5 g i d)=true)->f a b=true)->
   (k4 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (c4 g) (c4 i)) (e5 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o7 M k e (shiftRight e 4) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c4 g) (c4 i)) (c4 d) g i (f5 ck' d) (lor a.tt b.tt)
    else o6 k e (shiftRight e 4) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c4 g) (c4 i)) (c4 d) g i (f5 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a∈ws:=o ▸ by simp
  have zm:b∈ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 32^n.length/\∀l < n.length,c8 a.c l<=1:=⟨(n1 q).1,fun l hl=>((n1 q).2 l hl).1⟩;have z1:b.c < 32^n.length/\∀l < n.length,c8 b.c l<=1:=⟨(n1 p).1,fun l hl=>((n1 p).2 l hl).1⟩;have hδ_and:=Eo ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (P7 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (P7 q);have hδ_or:=Eo ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (P7 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (P7 q)
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases u:i3 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n2 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   | (
    cases u:i3 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n3 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   refine ⟨u,?_⟩;simp only[o6,o7,ae,↓reduceIte];apply g0 z;rw[e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<-j6] at hb;apply g0 hb
     first | unfold H7 | unfold I0
     apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[e0] using zg))
     have xm:ck a=true:=by
      first
      | exact M9 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact M9 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g0 (by simp[xg,xm]);simp only[<-j6] at hb;apply g0 hb
     first | unfold B2 | unfold B3
     apply g0 zx;simp only[<-j6] at zq;apply g0 zq
     first
     | (have hd:=y7 k (e0 e false a b) a g i (f5 ck' d);simp only[e0,ae,↓reduceIte,m4] at hd;rw[<-hd] at zg)
     | (have hd:=y7 k (e0 e true a b) a g i (f5 ck' d);simp only[e0,↓reduceIte,m4] at hd;rw[<-hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[e0] using zg))
     have xl:ck b=true:=by
      first
      | exact M9 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact M9 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g0 (by simp[xg,xl]);simp only[<-j6] at hb;apply g0 hb
     first | unfold B2 | unfold B3
     apply g0 zv;simp only[<-j6] at zq;apply g0 zq
     first
     | (have hd:=y7 k (e0 e false a b) b g i (f5 ck' d);simp only[e0,ae,↓reduceIte,m4] at hd;rw[<-hd] at zg)
     | (have hd:=y7 k (e0 e true a b) b g i (f5 ck' d);simp only[e0,↓reduceIte,m4] at hd;rw[<-hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(N2 (e0 e false a b) a b g i d).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<-o] at hc;rw[<-hc] at zl;have y:=Ed false za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Y6;apply g0 zw;rw[y] at zl;apply g0 zl)
     | (have hc:=(N2 (e0 e true a b) a b g i d).symm;simp only[e0,↓reduceIte] at hc;rw[<-o] at hc;rw[<-hc] at zl;have y:=Ed true za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Y9;apply g0 zw;rw[y] at zl;apply g0 zl)
     apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn)
 have r:∀(ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac),
   (∀m a b g i d,ws=g.reverse++a::(i.reverse++b::d)->
    (l5 k (e0 e m a b::a::e5 g i d)=true \/
     l5 k (e0 e m a b::b::e5 g i d)=true)->f a b=true)->
   (∀a b zc x g i d tt,o6 k e (shiftRight e 4) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true)->
   (∀a b zc x g i d tt,o7 M k e (shiftRight e 4) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true)->
   (i4 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true->
   w4 ls fA fO (f5 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[N9 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l8 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l8 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j1])
   (fun _ _ _ _ _ _ _=>by simp only[j1]) ws]
  exact N7 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j1,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j1,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change E6 M k e (shiftRight e 4) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true;unfold E6
 cases zb:beq (b4 ws) k
 . rw[u5];simp only[Nat.zero_or,Nat.zero_and,r3];rw[Fe]
   cases hf:ws.filter (fun w=>!m6 (k^^^e4 ws) w) with
   | nil=>
    rw[P5];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D8];exact id) v
   | cons u1 xj=>
    cases xj with
    | nil=>
     have xf:∀m a b g i d,ws=g.reverse++a::(i.reverse++b::d)->
       (l5 k (e0 e m a b::a::e5 g i d)=true \/
        l5 k (e0 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1∈ws.filter (fun w=>!m6 (k^^^e4 ws) w):=by rw[hf];simp
      have zs:=D3 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m6 (k^^^e4 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[C9 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[C9 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D6,A8];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D8,A9];all_goals exact id) v
    | cons u2 xi=>
     cases xi with
     | nil=>
      have xe:∀m a b g i d,ws=g.reverse++a::(i.reverse++b::d)->
        (l5 k (e0 e m a b::a::e5 g i d)=true \/
         l5 k (e0 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Zk ze o (fun w=>!m6 (k^^^e4 ws) w) hf xh;have zh:m6 (k^^^e4 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[C9 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[C9 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D6,A8];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D8,A9];all_goals exact id) v
     | cons u3 tl3=>
      have xd:∀m a b g i d,ws=g.reverse++a::(i.reverse++b::d)->
        (l5 k (e0 e m a b::a::e5 g i d)=true \/
         l5 k (e0 e m a b::b::e5 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Zj ze o (fun w=>!m6 (k^^^e4 ws) w) hf;have zh:m6 (k^^^e4 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[C9 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[C9 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[En];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,A8];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,A9];exact id) v
 . rw[P5];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma aM {M:ℕ} {n za:W (ℕ×ℕ)} (UB d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀w∈ws,d9 M n za w) :
  (i4 M (2^n.length - 1) UB true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true->
   I5 M (2^n.length - 1) UB (shiftRight UB 4) (b4 ws) ls pz m ws (f5 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold I5
 cases z1:beq (b4 ws) l
 . rw[N9 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>G6 l UB (shiftRight UB 4) pz m ws a b z2 q i j (f5 (fun _=>false) (l8 f)) tt)
    (fun a b z2 q _ _ i j f tt=>G8 M l UB (shiftRight UB 4) pz m ws a b z2 q i j (f5 (fun _=>false) (l8 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j1])
    (fun _ _ _ _ _ _ _=>by simp only[j1]) ws]
   refine N7 M l UB d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i3 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) UB) UB
     . rw[e,g] at h;simp at h
     cases hf:n2 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    | (
     cases e:i3 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) UB) UB
     . rw[e,g] at h;simp at h
     cases hf:n3 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold G6 | unfold G8
    simp only[j1];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<-j6] at hb;apply g0 hb;apply g0 g;simp only[<-j6] at o;rw[<-e9] at o;apply g0 o
      first
      | (have hd:=M8 l (e0 UB false a b) i j (f5 (fun _=>false) f);simp only[e0,ae,↓reduceIte,m4] at hd;rw[<-hd] at p)
      | (have hd:=M8 l (e0 UB true a b) i j (f5 (fun _=>false) f);simp only[e0,↓reduceIte,m4] at hd;rw[<-hd] at p)
      apply g0 p;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,m4];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b4 ws=l:=by
       first
       | exact N3 z0 z (inl rfl) (isOr:=false) (UB:=UB) (beq_eq.mp (by simpa[e0] using k))
       | exact N3 z0 z (inl rfl) (isOr:=true) (UB:=UB) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b4 ws=l:=by
       first
       | exact N3 z0 z (inr rfl) (isOr:=false) (UB:=UB) (beq_eq.mp (by simpa[e0] using k))
       | exact N3 z0 z (inr rfl) (isOr:=true) (UB:=UB) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[Q0];unfold Z6;refine N7 M l UB d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i3 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) UB) UB
     . rw[e,g] at h;simp at h
     cases hf:n2 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    | (
     cases e:i3 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) UB) UB
     . rw[e,g] at h;simp at h
     cases hf:n3 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g0 g;rw[e9,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<-j6] at hb;apply g0 hb;simp only[<-j6] at o;rw[<-e9] at o;apply g0 o
      first
      | (have hd:=N5 l (e0 UB false a b) i j (f4 f);simp only[e0,ae,↓reduceIte,j1] at hd;rw[<-hd] at p)
      | (have hd:=N5 l (e0 UB true a b) i j (f4 f);simp only[e0,↓reduceIte,j1] at hd;rw[<-hd] at p)
      apply g0 p;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
    . right;rw[e9,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y8 (e0 UB false a b) a i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<-hc] at k)
      | (have hc:=(y8 (e0 UB true a b) a i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<-hc] at k)
      apply g0 k;apply g0 zd;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
    . right;rw[e9,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y8 (e0 UB false a b) b i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<-hc] at k)
      | (have hc:=(y8 (e0 UB true a b) b i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<-hc] at k)
      apply g0 k;apply g0 zc;apply g0 hf;(first | unfold i9 | unfold j0);simp only[k6,j1];exact hn)
lemma aP (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i4 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true->
   I6 i o e (shiftRight e 4) ls pz (beq (succ (succ sz)) d) l ws (f4 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀(m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g)->
   (k4 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (c4 j) (c4 k)) (e5 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z5 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases f:i3 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n2 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   | (
    cases f:i3 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n3 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   refine ⟨f,?_⟩;simp only[z5,ae,↓reduceIte];rw[f3];apply g0 n;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<-j6] at hb;apply g0 hb;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<-j6] at hb;apply g0 hb;rw[f3];apply g0 z;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<-j6] at hb;apply g0 hb;rw[f3];apply g0 y;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g0 r;apply g0 hf;rw[f3,f3]
     (first | unfold i9 | unfold j0);simp only[k6,j1]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g0 z1 hn)
 unfold I6
 exact N7 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z5,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z5,f3,↓reduceIte] using hd⟩)
lemma aH {M UC:ℕ} {UF UA:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:g7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀w∈st0.ws,d9 M UF UA w)
  (n:st0.pz < 32^UA.length) (r:∀l < UA.length,16<=c8 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (u8 UC st0.ws||(u9 M (2^UF.length - 1) (f8 UA.length) (k+2) (nb,st0)).any
   (fun q=>k8 M UC f (2^UF.length - 1) (f8 UA.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true->
   k8 M UC f (2^UF.length - 1) (f8 UA.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g6 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w6];exact ble_eq.mpr t
 cases nb
 . unfold k8 u9;simp only[ae,↓reduceIte,aj,an,N8];unfold P6;simp only[g3,A0,P9,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (d4 false st0.ws) (2^UF.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g6 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g6 st0.ws<=succ (k+2):=by
          rw[w6] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Ex M (2^UF.length - 1) (f8 UA.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[O2 M (2^UF.length - 1) (f8 UA.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold k8 u9;simp only[↓reduceIte,ai,ao,N8];unfold Q1;simp only[g3,A0,P9,Q0,Fd,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g6 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g6 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w6] at s
       cases j:beq (g6 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w6,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g6 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w6,beq_eq.mpr he] at i;cases i
           have x:succ (g6 st0.ws) < succ (k+2):=by rw[w6];omega
           rcases d with hb | hu
           . left;exact aP M (2^UF.length - 1) (f8 UA.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<-m3];exact W8 (f8 UA.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w6];omega) (ble_eq.mpr (by rw[w6];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g6 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<-m3];exact aO (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<-m3];exact W8 (f8 UA.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w6];omega) (ble_eq.mpr (by rw[w6];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g6 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<-m3];exact aM (f8 UA.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g6 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g6 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<-m3];exact W8 (f8 UA.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (d4 false st0.ws) (2^UF.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[O2 M (2^UF.length - 1) (f8 UA.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma bE {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀pq∈n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀p∈f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀w∈ws,d9 M n f w)
  (xx:q5 xh f (k+3) nb.toNat pz ws)
  (ue:n4 (e8 M) (g2 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:g7) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     d4 false ws=2^n.length - 1/\nb'=false /\
     c∈i4 M (2^n.length - 1) (f8 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c∈i4 M (2^n.length - 1) (f8 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c∈v3 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀w∈c.ws,d9 M n f w) /\
    q5 xh f (k+2) nb'.toNat c.pz c.ws /\
    n4 (e8 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=n9 ue
 cases zs with
 | nil=>
  obtain ⟨x,rfl,hx⟩:=N4 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs'=>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xv:∀l < f.length,16<=c8 pz l:=
   (t9 f.length pz xx.1).mp (D2 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀(nu_c:ℕ) (g:ad ℕ) (zx:i8 (e8 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀w∈m,d9 M n f w)->
    (m.map J.tt).toFinset=insert z g->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2)->
    ⟨cls,zi,m⟩∈A3 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A3;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=W7 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B0 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=n9 zl;have xr:z∉g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o4 zx;rw[bv xr] at xj;have ya:a_tt∈ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt∈ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀{d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat->
      ws=l0++(a::(l1++(b::t)))->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g->
      z∈e8 M a.tt b.tt->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->
      n4 (e8 M) (g2 M) y nu_out z zs' (insert z g)->
      (∀m:W J,(m.map J.tt).Nodup->(∀w∈m,d9 M n f w)->
       (m.map J.tt).toFinset=insert z g->d4 d m=z0)->
      ∃ c∈i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀w∈c.ws,d9 M n f w) /\
        q5 xh f (k+2) nu_out c.pz c.ws /\
        n4 (e8 M) (g2 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=n9 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt∉r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt∉r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d9 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀w∈r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t0 M z ws=true:=
      Fb z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i3 ls a.tt b.tt z=true:=cK ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n6 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d9 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact cM zg xc
      . subst zw;exact cS zg xc
     have zy:∀v,v∈r.map J.tt<->v∈g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v∈insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v∈({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<-yk,<-ua]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xm (h ▸ hv);have h2:v≠b.tt:=fun h=>yl (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt∈g);let zu:ac:=decide (b.tt∈g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Yi (nw:=nw) e zg xc zw rfl hz' ze (Zl xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀w∈m,d9 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have xa:z∉r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (ua ▸ by simp[he])
      have u1:z≠b.tt:=fun he=>xo (ua ▸ by simp[he])
      cases x1:o<;>cases yu:zu
      . have ha':a.tt∉g:=by simpa[o] using x1
        have hb':b.tt∉g:=by simpa[zu] using yu
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨xa,xd⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<-cb J.tt,<-bR z1,zp,bv xr];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw,zp,s⟩
      . have ha':a.tt∉g:=by simpa[o] using x1
        have hb':b.tt∈g:=by simpa[zu] using yu
        have z1:((nw::b::r).map J.tt).Nodup:=
         bf.mpr ⟨by simp[nw,u1,xa],bf.mpr ⟨yl,xd⟩⟩
        have zp:((nw::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<-cb J.tt,<-bR z1,zp,bv xr];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
      . have ha':a.tt∈g:=by simpa[o] using x1
        have hb':b.tt∉g:=by simpa[zu] using yu
        have z1:((nw::a::r).map J.tt).Nodup:=
         bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
        have zp:((nw::a::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<-cb J.tt,<-bR z1,zp,bv xr];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw,zp,s⟩
      . have ha':a.tt∈g:=by simpa[o] using x1
        have hb':b.tt∈g:=by simpa[zu] using yu
        have z1:((nw::a::b::r).map J.tt).Nodup:=
         bf.mpr ⟨by simp[nw,xy,u1,xa],bf.mpr ⟨by simp[hab',xm],bf.mpr ⟨yl,xd⟩⟩⟩
        have zp:((nw::a::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<-cb J.tt,<-bR z1,zp,bv xr];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q5 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=D2 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[t9 f.length zd zn];intro l hl;have yq:=(t9 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c8 zi l<=c8 zd l:=by
       rw[zq];have zt:=n1 zg;have xq:=n1 xc
       have uu:∀j < f.length,15<=c8 zd j:=by
        intro j hj;have hq:c8 zd j+c8 nw.c j=c8 pz j+c8 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n1 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l9 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(l9 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=l9 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=l9 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:d4 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t)=d4 d r:=by
      simp[r,z3,bk]
     have uw:⟨z,zi,m⟩∈k4 M z0 gd d (k+3) ws.length ls pz ws a b (e7 d a) (e7 d b)
       (lor (lor 0 (d4 d l0)) (d4 d l1)) r t e:=by
      unfold k4
      have hpor':i3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i0,i6,<-zw] using un
      have hfr':(if e then n3 M z ws else n2 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Ym uq
       . exact Yv uq
      have vc:∀p∈f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=bB vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t)) (if d then ye else yr) =
        e7 d nw|||d4 d r:=by
       rw[zz,i6,bl];cases d<;>rfl
      have y2:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 4) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>4=n6 f.length:=Zm f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e7 d nw|||d4 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i0,i6,r3] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e7 d nw|||d4 d r) z0=true:=by simpa[beq_eq,o2] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (d4 d r) nw.s0) z0||beq (lor (d4 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Zz hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||d4 d r) (e7 d b)) z0=true:=by
         rw[beq_eq,i6,<-uh,o2,o2];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e7 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A5 z0 (d4 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Ew hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||d4 d r) (e7 d a)) z0=true:=by
         rw[beq_eq,i6,<-uh,o2,o2];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e7 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A5 z0 (d4 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Ew hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,xe,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩∈i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩∈i4 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Yx l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e5 (l0.reverse++[]) l1.reverse t=r:=by simp[e5,r]
       rw[vh]
       cases e
       . exact inl uw
       . exact inr uw
      rwa [<-xi] at u3
     exact ⟨⟨z,zi,m⟩,yt,zs',hle',hnc,u,hstep_inv',zh ▸ xf⟩
    have xu:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases y1 with h0 | hm | v1
     . exact inl h0
     . simp only[bh,bj] at hm;rcases hm with h | h
       . exact inr (inl h)
       . exact inr (inr (inl h))
     . exact inr (inr (inr v1))
    by_cases xk:(!nb||beq ws.length (k+4))=true
    . have yd:d4 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact X0 hp yb uz
         | true=>simp at hnb0
       . exact B0 hp yf yb uz va (beq_eq.mp xz)
      have zk:n4 (e8 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<-cb J.tt,<-bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Yp zl vb
      have xp:∀(m:W J),(m.map J.tt).Nodup->(∀w∈m,d9 M n f w)->
        (m.map J.tt).toFinset=insert z g->d4 false m=z0:=fun m _ u zh=>
       X0 hp u (zh ▸ n9 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Fp yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Fm M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Fp yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>D0 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Fm M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>D0 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true=>
     have zk:n4 (e8 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=n9 zk;have xr:z∉g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o4 xs;rw[bv xr] at xj;have ya:a_tt∈ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<-cb J.tt,<-bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t0 M z ws=true:=
      Fb z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:A4 ls a.tt z=true:=bV ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=List.append_of_mem uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact List.perm_middle
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt∉r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a uj;have xb:∀w∈r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d9 M n f nw:=by
      subst xw;exact cN (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
     have zy:∀v,v∈r.map J.tt<->v∈g/\v≠a.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v∈insert a.tt (r.map J.tt).toFinset<->v∈({a.tt}:ad ℕ) ∪ g:=by rw[<-yk,<-hs]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have up:v≠a.tt:=fun h=>xm (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact ⟨hr,up⟩
      . rintro ⟨hv,up⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact hr
     let o:ac:=decide (a.tt∈g);have yg:=Yn (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z∉r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀w∈m,d9 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw
     have zh:(m.map J.tt).toFinset=insert z g:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . have ha':a.tt∉g:=by simpa[o] using x1
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt∈g:=by simpa[o] using x1
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<-cb J.tt,<-bR z1,zh,bv xr];omega
     have zf:zi&&&gd=gd:=D2 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[t9 f.length (pz - a.c) zn];intro l hl;have yq:=(t9 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n1 zg
        have ub:=l9 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:d4 false m=z0:=X0 hp u (zh ▸ xs)
     have zz:lor (lor 0 (d4 false l0)) (d4 false t)=d4 false r:=by
      simp[r,z3]
     have vk:⟨z,zi,m⟩∈D9 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (d4 false l0)) r t:=by
      unfold D9;have hpor':A4 ls a.tt (xor M a.tt)=true:=by simpa[r3,<-xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':t0 M (xor M a.tt) ws=true:=by simpa[r3,<-xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (d4 false l0)) (d4 false t)) a.a0 =
        e7 false nw|||d4 false r:=by
       rw[zz,i6,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e7 false nw|||d4 false r) z0=true:=by simpa[beq_eq,o2] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 false nw|||d4 false r) a.s0) z0=true:=by
         rw[beq_eq,i6,<-yi,o2,o2];apply aw;intro i;simp only[au]
         change ((e7 false nw).testBit i||(d4 false r).testBit i||(e7 false a).testBit i) =
             ((e7 false nw).testBit i||((e7 false a).testBit i||(d4 false r).testBit i))
         cases (e7 false nw).testBit i<;>cases (d4 false r).testBit i<;>cases (e7 false a).testBit i<;>rfl
        simp only[zo,xe,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ug:⟨z,zi,m⟩∈v3 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩∈v3 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply aE l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<-xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Eu {M UC:ℕ} {avM_fn:ℕ->ad ℕ} {UF:W (ℕ×ℕ)} {UA:W (ℕ×ℕ)}
  (z:UC≠0) (y:UC≠M)
  (hp:∀pq∈UF,M.testBit pq.1=true/\UC.testBit pq.1=true /\
            M.testBit pq.2=true/\UC.testBit pq.2=false)
  (t:∀p∈UA,p.1&&&M=p.1/\UC&&&p.1≠0/\UC&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (UC&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀(k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀w∈ws,d9 M UF UA w)->
   q5 avM_fn UA k nb.toNat pz ws->
   n4 (e8 M) (g2 M) UC nb.toNat ls zs (ws.map J.tt).toFinset->
   zs.length<=k->
   k8 M UC (M^^^UC) (2^UF.length - 1) (f8 UA.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero=>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=N4 e d
  cases nb<;>simp[k8,w3,Fk,hx]
 | succ k ih=>
  cases k with
  | zero=>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k8 w3;simp only[ae,↓reduceIte];exact X1 e (n9 d) f
   . unfold k8 w3;simp only[↓reduceIte];exact X1 e (n9 d) f
  | succ k=>
   cases k with
   | zero=>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k8 w3;simp only[ae,↓reduceIte];exact Er e (fun w hw=>(m w hw).sub) z y (n9 d) f
    . unfold k8 w3;simp only[↓reduceIte];exact Er e (fun w hw=>(m w hw).sub) z y (n9 d) f
   | succ k=>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o4 (n9 d);rw[bR e,cb] at hc;omega
    have n:∀l < UA.length,16<=c8 pz l:=
     (t9 UA.length pz j.1).mp (D2 t e m j (n9 d) f)
    apply aH (M:=M) (UC:=UC) (UF:=UF) (UA:=UA) (M^^^UC) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[UC]
    . left;simp[Fk,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=bE hp t e m j d f hg;unfold u9;simp only[w6]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (d4 false ws) (2^UF.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+32*x6 tt rest
def x7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+32*x7 tt rest
lemma Zd (tt:ℕ) (d:W (ℕ×ℕ)) :
  I2 (x6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x6],fun l hl=>by simp at hl⟩
 | cons p e ih=>
  unfold x6;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero=>
     rw[o9];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+32*x6 tt e) % 32 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l=>
     rw[o8]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+32*x6 tt e)/32 =
       x6 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Ze (tt:ℕ) (d:W (ℕ×ℕ)) :
  I2 (x7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x7],fun l hl=>by simp at hl⟩
 | cons p e ih=>
  unfold x7;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero=>
     rw[o9];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+32*x7 tt e) % 32 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l=>
     rw[o8]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+32*x7 tt e)/32 =
       x7 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma H9 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀w∈ws,d9 M h d w) (i:ws.length<=31) :
  f7 ws < 32^d.length /\
  ∀l < d.length,c8 (f7 ws) l=g8 ws l/\g8 ws l<=ws.length:=by
 induction ws with
 | nil=>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,g8,P4],by simp[g8]⟩⟩
 | cons w e ih=>
  have k:=o w (by simp);have m:∀x∈e,d9 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n1 k
  have j:=W6 d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c8 (w.c+f7 e) l=c8 w.c l+g8 e l /\
   c8 w.c l+g8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i7:ℕ:=36
def c9:ℕ:=68719476735
def g4:ℕ:=11708219482
lemma bU:c9=2^i7 - 1:=by decide +kernel
lemma z4 (r:ℕ):c9.testBit r=decide (r < i7):=by
 rw[bU,ax]
def Fq:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def dI (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def y0:W (W ac):=Fq.map dI
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Dg (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c5 (M k:ℕ):Prop:=¬ k7 (e8 M) (g2 M) (g4&&&M) k 1 (Dg M)
def E4 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (q8 e w.tt)&&beq w.hi (q7 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x6 w.tt d)&&beq w.b (x7 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n6 d.length) w.c)
def F8 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J:=
 let lo:=q8 e w
 let hi:=q7 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x6 w d
 let b:=x7 w d
 let c:=lor a b
 let nc:=xor (n6 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def u6:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then u6 xs d else u6 xs (x::d)
lemma P3 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:E4 M e d w=true):d9 M e d w:=by
 unfold E4 at h;simp only[ah,cj,beq_eq,i0,i6,r3] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Zd w.tt d
 . rw[hb];exact Ze w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g5 (J:W (W ac)) (i:ℕ):ℕ:=w8 (J.map fun w=>w.getD i false)
lemma aV (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma v9 (J:W (W ac)) (i r:ℕ) :
  (g5 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g5,Z0,aV]
lemma Z5 {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r []∈J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Z4 {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma aX {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma aW {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Fi (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Aa {J:W (W ac)} {L:ℕ} (hl:∀w∈J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (J.map (fun w=>step w g)) i=g5 J i:=by
 apply aw;intro r;rw[v9,v9,Fi]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[aX (by rw[hl _ (Z5 h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Z4 (cy h)]
lemma bG {J:W (W ac)} {L:ℕ} (hl:∀w∈J,w.length=L) {i:ℕ}
  (hi:L<=i):g5 J i=0:=by
 apply aw;intro r;rw[v9,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Z5 h)];exact hi)
 . rw[Z4 (cy h)];rfl
lemma cB {J:W (W ac)} (hN:J.length=i7) (i r:ℕ) (hr:i7<=r) :
  (g5 J i).testBit r=false:=by
 rw[v9,Z4 (by omega)];rfl
lemma Fo {x:ℕ} (hx:∀r,i7<=r->x.testBit r=false):x&&&c9=x:=by
 apply aw;intro r;rw[ar,z4]
 by_cases h:r < i7<;>simp[h];exact hx r (cy h)
lemma Fr {x:ℕ} (hx:∀r,i7<=r->x.testBit r=false):x|||c9=c9:=by
 apply aw;intro r;rw[au,z4]
 by_cases h:r < i7<;>simp[h];exact hx r (cy h)
def Ac (g:Gate):Prop:=g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x8 {J:W (W ac)} {L:ℕ} (hl:∀w∈J,w.length=L)
  (hN:J.length=i7) (g:Gate) (z:ℕ)
  (hz:∀r,(r < i7->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i7<=r->z.testBit r=false)) :
  g5 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v9,Fi]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=aW (w:=J.getD r []) (g:=g);rw[hl _ (Z5 h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Ft:GateOp->ac
 | GateOp.not=>true
 | _=>false
def w5 (gs:W Gate):ℕ:=(gs.filter fun g=>Ft g.op).length
lemma Yg (C:Circuit):w5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma bI {J:W (W ac)} {L:ℕ} (hl:∀w∈J,w.length=L)
  (hN:J.length=i7) (av:ad ℕ) (d:∀i,j9 c9 av (g5 J i))
  (g:Gate) (hg:Ac g) :
  ∃ z,(j9 c9 av z\/(∃ a∈av,∃ b∈av,a≠b/\z∈e8 c9 a b) \/
    (g.op=GateOp.not/\∃ a∈av,z∈g2 c9 a)) /\
   g5 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=cB hN;have m:∀r,i7<=r->c9.testBit r=false:=fun r hr=>by rw[z4];simp;omega
 have hmk':∀r,r < i7->c9.testBit r=true:=fun r hr=>by rw[z4];simp;omega
 match inputs,n with
 | [],_=>
  rcases l with rfl | rfl | rfl
  . refine ⟨c9,inl (inr (inl rfl)),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c9,inl (inr (inl rfl)),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_=>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i,inl (d i),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],hi i r⟩
  . refine ⟨g5 J i,inl (d i),x8 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],hi i r⟩
  . refine ⟨c9^^^g5 J i,?_,x8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c9^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c9^^^g5 J i=c9
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v9,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_=>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i&&&g5 J j,?_,x8 hl hN _ _ ?_⟩
    . by_cases f:g5 J i&&&g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i&&&g5 J j=c9
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Fo (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Fo (hi i)];exact d i
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 J i|||g5 J j,?_,x8 hl hN _ _ ?_⟩
    . by_cases f:g5 J i|||g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i|||g5 J j=c9
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Fr (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Fr (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v9,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c9^^^g5 J i,?_,x8 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c9^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c9^^^g5 J i=c9
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v9,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def I3 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma bM (gs:W Gate) :
  ∀J,I3 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[I3]
 | cons g gs ih=>intro J;show I3 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma bN (gs:W Gate) (hg:∀g∈gs,Ac g)
  (m:g4≠0) (l:g4≠c9) :
  ∀(L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀w∈J,w.length=L)->J.length=i7->
   (∀i,j9 c9 av (g5 J i))->∀o,g5 (I3 gs J) o=g4->
   k7 (e8 c9) (g2 c9) g4 gs.length (w5 gs) av:=by
 induction gs with
 | nil=>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih=>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=bI hl hN av d g (hg g (by simp))
  have hl':∀w∈J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i7:=by simp[hN]
  have e:w5 gs<=w5 (g::gs):=by
   unfold w5;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀i,j9 c9 av (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Aa hl g hi];exact d i
    exact inl (B1 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀i,j9 c9 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Aa hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B1 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀i,j9 c9 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Aa hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w5 (g::gs)=w5 gs+1:=by
     unfold w5;rw[List.filter_cons,ite_eq_left (by simp[Ft,j])];simp
    have h:w5 (g::gs) - 1=w5 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma cT:y0.length=i7:=by decide +kernel
lemma Fs:∀w∈y0,w.length=12:=by decide +kernel
lemma G7:g4≠0/\g4≠c9/\g4&&&c9=g4:=by decide +kernel
lemma cF:(List.range 12).all (fun i=>
 let x:=g5 y0 i
 beq x 0||beq x c9||(a3.map (fun u=>land u c9)).contains x)=true:=by decide +kernel
lemma cE:w8 (Fq.map (fun p=>(11708219482:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
def O8 (i j w:Nat):Nat:=M7 (Nat.pow 2 i) fun pi=>M7 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q22 (i j w:Nat):O8 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold O8;rw[Ah,Ah,Q4,Q4];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Zq (i j w k:Nat) :
  (O8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q22]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only[Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,ay,au,Nat.testBit_two_pow_self,an]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 . subst k;simp only[Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,ay,au,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def m8:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>O8 i j (m8 xs w)
def Y3:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Y3 xs)
lemma G5 (xs:W (Nat×Nat)) (w k:Nat) :
  (m8 xs w).testBit k=w.testBit (Y3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih=>
  rcases p with ⟨i,j⟩;exact (Zq i j _ k).trans (ih _)
lemma Zo (xs:W (Nat×Nat)):Function.Injective (m8 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Y3 xs).surjective k;simpa only[G5] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Zn (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a&&&b)=m8 xs a&&&m8 xs b:=by
 apply aw;intro j;simp only[G5,ar]
lemma Zw (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a|||b)=m8 xs a|||m8 xs b:=by
 apply aw;intro j;simp only[G5,au]
lemma Zp (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a^^^b)=m8 xs a^^^m8 xs b:=by
 apply aw;intro j;simp only[G5,ay]
lemma Zf (xs:W (Nat×Nat)):m8 xs 0=0:=by
 apply aw;intro j;simp[G5]
lemma Yr (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k7 (e8 m) (g2 m) g k nu s->
  k7 (e8 (m8 xs m)) (g2 (m8 xs m))
   (m8 xs g) k nu (s.image (m8 xs)):=by
 let f:=m8 xs;have fi:Function.Injective f:=Zo xs;have z0:f 0=0:=Zf xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m:=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero=>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih=>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨j,a,ha,z,hz,d⟩)
  . exact inl (ih nu s i)
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,bi.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (Zn xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Zw xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Zp xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l7 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e8 M) (g2 M) (g4&&&M) k 1 (l7 M A)
def z9:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::z9 xs (am/2) else z9 xs (am/2)
def B (am:ℕ):W ℕ:=z9 a3 am
lemma Es {M k:ℕ} (h:V M a3 k):c5 M k:=h
lemma O7 (L:W ℕ):∀(am a:ℕ),a∈z9 L am->a∈L:=by
 induction L with
 | nil=>intro am a ha;simp[z9] at ha
 | cons x xs ih=>
  intro am a ha;simp only[z9] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀(zs:W ℕ) (S:ad ℕ),zs.length<=K->S⊆l7 M A->(∀r∈d,r&&&M∈S)->¬ n4 (e8 M) (g2 M) (g4&&&M) 1 0 zs S
lemma W0 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Zv hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
def I4 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
namespace Tensor
abbrev xc (A B:List Nat):=A.flatMap fun p=>B.map fun q=>(p,q)
def bk (n:Nat) (L:List Nat) (f:Nat→Nat):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ a=>Nat.add (f x) (Nat.mul n a)) L
lemma wa (L R:List Bool): w8 (L++R)=w8 L+2^L.length*w8 R:=by
 induction L with
 | nil=>simp[w8]
 | cons x l ih=>simp only[List.cons_append,w8,ih,List.length_cons,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc];ac_rfl
lemma xp (A B:List Nat)(f:Nat×Nat→Bool):
 w8 ((xc A B).map f)=bk (2^B.length) A (fun p=>w8 (B.map fun q=>f (p,q))):=by
 induction A with
 | nil=>rfl
 | cons p a ih=>
   change w8 (((B.map fun q=>(p,q)) ++ xc a B).map f)=_
   rw[List.map_append,wa,ih,List.map_map,List.length_map];rfl
lemma zBit (b:Bool)(B:List Nat):
 w8 (B.map fun _=>b)=(if b then 2^B.length-1 else 0):=by
 induction B with
 | nil=>cases b <;>rfl
 | cons x l ih=>
   have h:=Nat.pow_pos (n:=l.length) (by decide:0<2)
   simp only[List.map_cons,w8,ih,List.length_cons,Nat.pow_succ];cases b <;>simp <;>omega
abbrev xx1 (A B:List Nat)(w:Nat):=bk (2^B.length) A (fun p=>if w.testBit p then 2^B.length-1 else 0)
abbrev xx2 (A B:List Nat)(w:Nat):=bk (2^B.length) A (fun _=>w8 (B.map w.testBit))
lemma bx1 (A B:List Nat)(w:Nat):q8 (xc A B) w=xx1 A B w:=by
 rw[eA,xp];simp only[zBit]
lemma bx2 (A B:List Nat)(w:Nat):q7 (xc A B) w=xx2 A B w:=by rw[dZ,xp]
def inpFast (A B:List Nat) (d:W (ℕ×ℕ)) (w:ℕ):J:=
 let lo:=xx1 A B w
 let hi:=xx2 A B w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x6 w d
 let b:=x7 w d
 let c:=lor a b
 let nc:=xor (n6 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
lemma inpE (A B:List Nat) (d:List (Nat×Nat)) (w:Nat):
 inpFast A B d w=F8 (xc A B) d w:=by simp only[F8,inpFast,bx1,bx2]
abbrev initF (M t:Nat)(d:List (Nat×Nat))(w:Nat):=
 inpFast ((List.range i7).filter fun b=>M.testBit b&&t.testBit b)
  ((List.range i7).filter fun b=>M.testBit b&&!t.testBit b) d w
lemma initE (M t:Nat)(d:List (Nat×Nat))(w:Nat):
 initF M t d w=F8 (t1 M t (List.range i7)) d w:=inpE _ _ _ _
end Tensor
def l6 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J:=
 let e:=t1 M d (List.range i7)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (u6 raw []).map (Tensor.initF M d f)
def x5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac:=
 let g:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (min 15 (1+K))) &&
 decide (f.map J.tt).Nodup &&
 f.all (E4 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d6 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac:=
 let f:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (min 15 (1+K)))
lemma aB (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  x5 M d g j h i K f e A =
   (d6 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (E4 M (t1 M d (List.range i7)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Fh:∀(xs d:W ℕ) (y:ℕ),y∈u6 xs d<->y∈xs\/y∈d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[u6]
 | cons x xs ih=>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x∈d:=bu.mp hc;rw[u6,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[u6,ite_eq_right hc,ih,aN,aN];tauto
lemma aC:∀(xs d:W ℕ),d.Nodup->(u6 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[u6];exact List.nodup_reverse.mpr h
 | cons x xs ih=>
  intro d h
  by_cases hc:d.contains x=true
  . rw[u6,ite_eq_left hc];exact ih d h
  . rw[u6,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma dH (d e:W (ℕ×ℕ)) (w:ℕ):(F8 d e w).tt=w:=rfl
lemma bJ (d e:W (ℕ×ℕ)) :
  ∀L:W ℕ,(L.map (F8 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,dH]
lemma Fl (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (l6 M d e A).map J.tt =
   u6 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) []:=by
 have h:=funext (Tensor.initE M d e);unfold l6;rw[h];exact bJ _ _ _
lemma bH {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  E4 M d e (F8 d e y)=true:=by
 unfold E4 F8;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Fj {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w∈l6 M d e A) :
  ∃ x∈A,w=F8 (t1 M d (List.range i7)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[l6,az,Tensor.initE] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Fh _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Y1 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d6 M d f j g i K e=true) :
  x5 M d f j g i K e (l6 M d e A) A=true:=by
 rw[aB,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Fl];exact aC _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Fj hw;exact bH (by rw[i0,i0,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l6 M d e A).map J.tt).contains (land x M))=true
   rw[Fl]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Fh _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Fj hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀x∈l,P x) :
 ∀x∈a::l,P x:=bS ha hl
lemma Fg {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:x5 M d xe zv m o K e z A=true)
  (hL:∀p∈e,V p.1 A (p.2 - 1))
  (xb:∀l∈z.sublists.filter (fun l=>I4 M zu l&&x0 zv m o K l),
   ∀zs:W ℕ,zs.length<=K->¬ n4 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold x5 at zr
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t1 M d (List.range i7)
 have v:∀pq∈i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Y5 M d (List.range i7)
 have z1:∀p∈e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g4&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀p∈e,1<=p.2/\p.2<=min 15 (1+K):=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<-k] at xc;let l:=z.filter (fun w=>decide (w.tt∈S));have zy:l∈z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xj
 have j:∀w∈l,d9 M i e w:=fun w hw=>
  P3 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l7,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n4 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=n9 hpor'
 have zt:l.length<=K+1:=by
  have:=o4 htr';rw[bR za,cb] at this;omega
 have xn:=N6 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=H9 j (by omega)
 have zb:=l9 e.length (l4 K e) (f7 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0)∈e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q5 (fun M'=>l7 M' A) e K 1 (o - f7 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0)∈e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l7 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w∈z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<-xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f7 l)&&&m=m:=by
  rw[x1];exact D2 (avM_fn:=fun M'=>l7 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=D0 v j htr';rw[hl,z7] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i7,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i7,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=true
        . have y1:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q)∈i:=by
      simp only[i,X4,H8,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:x0 zv m o K l=true:=by
  unfold x0;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact D0 v j htr'
    . simp only[ai];exact B0 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact W7 v za j htr' t h
    . rfl
 have zw:I4 M zu l=true:=by
  simp only[I4,bt,i0,bu];intro r hr;have xs:=xr r hr;rw[<-zq] at xs;exact aF.mp xs
 have zp:l∈z.sublists.filter (fun l=>I4 M zu l&&x0 zv m o K l):=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma Yu {K m:ℕ}
  (d:a3.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=true)
  (h:U c9 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n4 (e8 c9) (g2 c9) g4 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x∈B m):x&&&c9=x/\x≠0/\x≠c9:=by
  have hp:=bt.mp d x (O7 a3 m x hx);simpa[ah,i0,and_assoc] using hp
 have ht:g4&&&c9=g4:=G7.2.2;rw[<-ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def Q2 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Dx {M:ℕ} {A:W ℕ} {x:ℕ} :
  x∈Q2 M A<->x∈l7 M A:=by
 simp only[Q2,l7,ca,az,bi,aF,
  ah,cj,i0]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
lemma X8:∀(xs:W ℕ) (m:ℕ),xs.Nodup->(z9 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold z9
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (O7 xs (m/2) x e),X8 xs (m/2) d.2⟩
  . exact X8 xs (m/2) d.2
def D7 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g7
 | [],_,len,pz,cut1,f=>
   Bool.rec (motive:=fun _=>W g7) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W g7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (l5 e l) (beq len K))
       (beq (d4 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f=>
   List.rec (motive:=fun _=>W g7) []
    (fun h sufsTl _=>
     let om:=
      Bool.rec (motive:=fun _=>W g7)
       (Bool.rec (motive:=fun _=>W g7) []
        (D7 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl:=
      Bool.rec (motive:=fun _=>W g7) []
       (M7 (sub pz w.c) fun pz'=>
        Bool.rec (motive:=fun _=>W g7) []
         (M7 (lor cut1 w.s1) fun cut1'=>
          Bool.rec (motive:=fun _=>W g7) []
           (D7 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def u7 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g7:=D7 h e K g M d (E5 true d) 0 f 0 []
lemma bF (l1 l2:W J):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma bO {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma W2 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀w∈ws,d9 M e f w) (r:ℕ) (hr:e.length<=r) :
  (d4 d ws).testBit r=false:=by
 rw[m0];simp only[List.any_eq_false];intro w hw;have h1:=bO (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Eb {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀w∈ws,d9 M d f w) (h:d4 false ws=2^d.length - 1) :
  d4 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m0,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m0,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[W2 g r i,ax];simp[hr]
lemma Dv {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀w∈l1,d9 M d e w) (g:∀w∈ws,d9 M d e w)
  (f:d4 true (l1++l2)=2^d.length - 1) :
  lor (d4 true l1) (d4 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((d4 true l1)|||(d4 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z3,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m0,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d4 true ws).testBit r=true:=by
      rw[m0,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[W2 h r j,W2 g r j,ax];simp[hr]
lemma Zc {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀p∈d,1<=p.2/\p.2<=min 15 (1+K))
  {p q:W J} (m:∀w∈p,d9 M l d w) (o:∀w∈q,d9 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l4 K d - f7 (p++q))&&&f8 d.length=f8 d.length) :
  (l4 K d - f7 p)&&&f8 d.length=f8 d.length:=by
 have u:=N6 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀w∈p++q,d9 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=H9 n (by omega);have j:=H9 m (by simp at t;omega)
 have i:=l9 d.length (l4 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0)∈d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l9 d.length (l4 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0)∈d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[t9 d.length _ i.1] at hg;rw[t9 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g8 p f<=g8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g8]
  | cons w ws ih=>simp only[ci,g8];exact Nat.add_le_add_left ih _
 omega
lemma Dw {M K:ℕ} {e:W (ℕ×ℕ)} {UA:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀p∈UA,1<=p.2/\p.2<=min 15 (1+K)) :
  ∀(ws d l2:W J),
   l2.Sublist ws->
   ((d.reverse++ws).map J.tt).Nodup->
   (∀w∈d.reverse++ws,d9 M e UA w)->
   I4 M zb (d.reverse++l2)=true->
   x0 (2^e.length - 1) (f8 UA.length) (l4 K UA) K (d.reverse++l2)=true->
   (⟨0,l4 K UA - f7 (d.reverse++l2),d.reverse++l2⟩:g7)∈
    D7 (2^e.length - 1) (f8 UA.length) K zb M ws (E5 true ws)
     d.length (l4 K UA - f7 d.reverse) (d4 true d.reverse) d:=by
 intro ws;induction ws with
 | nil=>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold x0 at q;simp only[ah,cj,ble_eq,beq_eq,i0] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:d4 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Eb o hnc
  unfold D7
  have zi:(!d.isEmpty&&beq (d4 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (d4 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l4 K UA - f7 d.reverse,d.reverse⟩:g7)∈
   Bool.rec (motive:=fun _=>W g7) [] [⟨0,l4 K UA - f7 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (d4 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih=>
  intro d l2 t zg o z1 q;have h:∀x∈d.reverse,d9 M e UA x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d9 M e UA w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀x∈ws,d9 M e UA x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀x∈d.reverse++l2,d9 M e UA x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold x0 at i;simp only[ah,cj,ble_eq,beq_eq,i0] at i
  have l:d4 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Eb zm hnc
  rw[bD true (w::ws)];unfold D7;simp only[bp]
  cases t with
  | cons _ hsub'=>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (d4 true d.reverse) (d4 true ws)=2^e.length - 1:=
    Dv hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)):=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀x∈d.reverse++ws,d9 M e UA x:=fun x hx=>by
    rcases bp.mp hx with ha | zv
    . exact h x ha
    . exact j x zv
   exact ih d l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub'=>
   rename_i l2'
   right
   have s:ble (succ d.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only[length_append,List.length_reverse,bg] at hl;omega
   have n:(w::d).reverse++l2'=d.reverse++(w::l2'):=by simp
   have zd:f7 (w::d).reverse=f7 d.reverse+w.c:=by
    rw[be,bF];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (l4 K UA - f7 d.reverse) w.c =
     l4 K UA - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀x∈(w::d).reverse,d9 M e UA x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀x∈l2',d9 M e UA x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l4 K UA - f7 (w::d).reverse)&&&f8 UA.length =
     f8 UA.length:=by
    apply Zc zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (d4 true d.reverse) w.s1=d4 true (w::d).reverse:=by
    rw[be,z3];change (d4 true d.reverse)|||w.s1=(d4 true d.reverse)|||(w.s1|||0);simp
   have k:lor (d4 true (w::d).reverse) (d4 true ws)=2^e.length - 1:=by
    apply Dv hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Ah,zf,i0,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀x∈(w::d).reverse++ws,d9 M e UA x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
abbrev w7 (cell UC ngoal m60 UB k:ℕ) (s:g7):ac:=
 !k8 cell UC ngoal m60 UB k true s.ls s.pz s.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac:=
 (u7 M60 GD BI K req M (l6 M T L A)).all (w7 M T NG M60 GD K)
lemma bA {K u t:ℕ} {masks:W ℕ}
  (z1:d6 c9 g4 t u 0 0 K []=true)
  (v:a3.all (fun x=>(land x c9==x)&&(x != 0)&&(x != c9))=true)
  (z0:(u7 u 0 0 K [] c9 (l6 c9 g4 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀m∈masks,U c9 (B m) K (B m)) :
  c5 c9 K:=by
 have d:=Y1 (A:=a3) z1;have z:=d;unfold x5 at d
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t1 c9 g4 (List.range i7)
 have k:∀w∈l6 c9 g4 [] a3,d9 c9 r [] w:=
  fun w hw=>P3 (g w hw)
 apply Es;apply W0;apply Fg z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (l6 c9 g4 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f7 l,l⟩:g7)∈
   u7 u 0 0 K [] c9 (l6 c9 g4 [] a3):=by
  unfold u7
  have h1:=Dw (UA:=[]) z2 (fun _ h=>by cases h)
   (l6 c9 g4 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f8,l4] using y)
  rw[q];simpa[f7,d4,f8,l4] using h1
 have h:=bt.mp z0 ⟨0,0 - f7 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Yu v (every m hm) zs hz hp
lemma vr : a3.all (fun x=>(Nat.land x c9 == x) && (x != 0) && (x != c9)) = true:=by decide +kernel
abbrev vgT (M : ℕ) : ℕ:=g4 &&& M
abbrev vjp (M : ℕ) : ℕ:=2 ^ (t1 M (vgT M) (List.range i7)).length - 1
abbrev vbq:=Nat×Nat×List Nat
def ve3 (b : vbq) : Bool:=
  let m:=b.1
  let t:=vgT m
  let UE:=vjp m
  let k:=b.2.1
  (m &&& c9 == m) && (t != 0) && (t != m) &&
    d6 m t (m ^^^ t) UE 0 0 k [] &&
    a5 m t (m ^^^ t) UE 0 0 k [] [] b.2.2
def vb4 (m : Nat) (pool : List Nat) (ws : List J) : Nat→Bool:=
  List.rec (motive:=fun _=>Nat→Bool) (fun k=>Nat.beq k 0)
    (fun w _ ih k=>
      let x:=Nat.land w.tt m
      if x == 0 || x == m then ih (k-1)
      else if pool.contains x then ih k else false) ws
lemma vhz (m : Nat) (a : List Nat) (ws : List J) :
    ∀k, vb4 m a ws k = true →
      k≤((ws.map J.tt).filter (g1 m)).length ∧
      (ws.map J.tt).all (fun x=>g1 m x || a.contains (x &&& m)) = true:=by
  induction ws with
  | nil=>
    intro k h
    change Nat.beq k 0 = true at h
    simp [Nat.eq_of_beq_eq_true h]
  | cons w tail ih=>
    intro k h
    change (if (Nat.land w.tt m == 0 || Nat.land w.tt m == m) then
      vb4 m a tail (k-1) else
      if a.contains (Nat.land w.tt m) then vb4 m a tail k else false) = true at h
    have same : ((Nat.land w.tt m == 0 || Nat.land w.tt m == m) : Bool) = g1 m w.tt:=by
      apply Bool.eq_iff_iff.mpr
      simp [u0, Bool.or_eq_true, beq_iff_eq]
    rw [same] at h
    cases hz : g1 m w.tt with
    | true=>
      rw [hz] at h
      obtain ⟨len,all⟩:=ih _ h
      simp only [List.map_cons,List.filter_cons,hz,↓reduceIte,List.length_cons,
        List.all_cons,Bool.true_or,Bool.true_and,all,and_true]
      omega
    | false=>
      rw [hz] at h
      rw [i0] at h
      cases good : a.contains (w.tt &&& m) with
      | false=>simp only [good,Bool.false_eq_true,↓reduceIte] at h
      | true=>
        have ht : vb4 m a tail k = true:=by
          simpa only [good,Bool.false_eq_true,↓reduceIte] using h
        obtain ⟨hle,all⟩:=ih _ ht
        simp only [List.map_cons,List.filter_cons,hz,↓reduceIte,
          List.all_cons,Bool.false_or,good,Bool.true_and,all,and_true]
        exact hle
inductive vah where
| leaf : vbq→vah
| branch : Nat→vah→vah→vah
def vfr : vah→Bool
| .leaf b=>ve3 b
| .branch _ l r=>vfr l && vfr r
def vcn (x : Nat) : vah→vbq
| .leaf b=>b
| .branch n l r=>if x < Nat.shiftLeft 1 n then vcn x l else vcn x r
def vcp : vah→List vbq
| .leaf a=>[a]
| .branch _ l r=>vcp l ++ vcp r
def v6 (tree : vah) (key : Nat→List J→Nat) (k : Nat) (ws : List J) : Bool:=
  M7 (key k ws) fun x=>
    if x == 0 then false
    else let b:=vcn x tree
         vb4 b.1 b.2.2 ws (k-b.2.1)
def vgq (f : Nat→List J→Bool) (M UC ng UE UB : Nat) :
    Nat→Bool→Nat→Nat→List J→Bool
| 0, nb, ls, z, ws=>k8 M UC ng UE UB 0 nb ls z ws
| 1, nb, ls, z, ws=>k8 M UC ng UE UB 1 nb ls z ws
| 2, nb, ls, z, ws=>k8 M UC ng UE UB 2 nb ls z ws
| k+3, nb, ls, z, ws=>
  if f (k+3) ws then false else
    u8 UC ws || (u9 M UE UB (k+2) (nb,⟨ls,z,ws⟩)).any
      (fun q=>vgq f M UC ng UE UB (k+2) q.1 q.2.ls q.2.pz q.2.ws)
def Ae (Q : ℕ) (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e8 M) (g2 M) (Q&&&M) k 1 (l7 M A)
def vgUQ (Q : ℕ) (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀(zs:W ℕ) (S:ad ℕ),zs.length<=K->S⊆l7 M A->(∀r∈d,r&&&M∈S)->¬ n4 (e8 M) (g2 M) (Q&&&M) 1 0 zs S
lemma vja {Q : ℕ} {M K:ℕ} {A:W ℕ} (h:vgUQ Q M A K []) :
  Ae Q M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Zv hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
def vgXQ (Q : ℕ) (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac:=
 let g:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land Q M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land Q p.1) 0&&!beq (land Q p.1) p.1 &&
  ble 1 p.2&&ble p.2 (min 15 (1+K))) &&
 decide (f.map J.tt).Nodup &&
 f.all (E4 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def vbp (Q : ℕ) (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac:=
 let f:=t1 M d (List.range i7)
 beq (land M c9) M &&
 beq d (land Q M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land Q p.1) 0&&!beq (land Q p.1) p.1 &&
  ble 1 p.2&&ble p.2 (min 15 (1+K)))
lemma vgk {Q : ℕ} (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  vgXQ Q M d g j h i K f e A =
   (vbp Q M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (E4 M (t1 M d (List.range i7)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma ve9 {Q : ℕ} {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:vbp Q M d f j g i K e=true) :
  vgXQ Q M d f j g i K e (l6 M d e A) A=true:=by
 rw[vgk,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Fl];exact aC _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Fj hw;exact bH (by rw[i0,i0,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l6 M d e A).map J.tt).contains (land x M))=true
   rw[Fl]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Fh _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Fj hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma vhg {Q : ℕ} {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:vgXQ Q M d xe zv m o K e z A=true)
  (hL:∀p∈e,Ae Q p.1 A (p.2 - 1))
  (xb:∀l∈z.sublists.filter (fun l=>I4 M zu l&&x0 zv m o K l),
   ∀zs:W ℕ,zs.length<=K->¬ n4 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  vgUQ Q M A K zu:=by
 unfold vgXQ at zr
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t1 M d (List.range i7)
 have v:∀pq∈i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Y5 M d (List.range i7)
 have z1:∀p∈e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=Q&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀p∈e,1<=p.2/\p.2<=min 15 (1+K):=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<-k] at xc;let l:=z.filter (fun w=>decide (w.tt∈S));have zy:l∈z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xj
 have j:∀w∈l,d9 M i e w:=fun w hw=>
  P3 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l7,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n4 (e8 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=n9 hpor'
 have zt:l.length<=K+1:=by
  have:=o4 htr';rw[bR za,cb] at this;omega
 have xn:=N6 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=H9 j (by omega)
 have zb:=l9 e.length (l4 K e) (f7 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0)∈e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q5 (fun M'=>l7 M' A) e K 1 (o - f7 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0)∈e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l7 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w∈z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<-xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f7 l)&&&m=m:=by
  rw[x1];exact D2 (avM_fn:=fun M'=>l7 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=D0 v j htr';rw[hl,z7] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i7,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i7,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=true
        . have y1:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z4] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q)∈i:=by
      simp only[i,X4,H8,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:x0 zv m o K l=true:=by
  unfold x0;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact D0 v j htr'
    . simp only[ai];exact B0 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact W7 v za j htr' t h
    . rfl
 have zw:I4 M zu l=true:=by
  simp only[I4,bt,i0,bu];intro r hr;have xs:=xr r hr;rw[<-zq] at xs;exact aF.mp xs
 have zp:l∈z.sublists.filter (fun l=>I4 M zu l&&x0 zv m o K l):=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma vfq {Q : ℕ} {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:vgXQ Q M e z1 zf k g K d m A=true)
  (hL:∀p∈d,Ae Q p.1 A (p.2 - 1))
  (ev : ℕ→ℕ→ℕ→ℕ→ℕ→W J→ac)
  (yes : e≠0→e≠M →
    (∀p∈d, p.1 &&& M = p.1∧e &&& p.1≠0∧e &&& p.1≠p.1 ∧
      1≤p.2∧¬ k7 (e8 p.1) (g2 p.1) (e &&& p.1) (p.2 - 1) 1 (l7 p.1 A)) →
    ∀(ls z : ℕ) (zs : W ℕ) (ws : W J), (ws.map J.tt).Nodup →
      (∀w∈ws,d9 M (t1 M e (List.range i7)) d w) →
      q5 (fun m=>l7 m A) d K 1 z ws →
      n4 (e8 M) (g2 M) e 1 ls zs (ws.map J.tt).toFinset→zs.length≤K →
      ev (M ^^^ e) (2^(t1 M e (List.range i7)).length - 1) (f8 d.length) ls z ws = true)
  (zq:(u7 zf k g K zr M m).all
   (fun s=>!ev z1 zf k s.ls s.pz s.ws)=true) :
  vgUQ Q M A K zr:=by
 have zz:=zc;unfold vgXQ at zc
 simp only[ah,cj,beq_eq,ble_eq,i0,r3,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=t1 M e (List.range i7)
 have zn:∀pq∈z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Y5 M e (List.range i7)
 have o:∀p∈d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l7 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=Q&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀p∈d,1<=p.2/\p.2<=min 15 (1+K):=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀w∈m,d9 M z0 d w:=fun w hw=>P3 (zd w hw);apply vhg zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:g7)∈u7 zf k g K zr M m:=by
  unfold u7;rw[zi,r,t]
  have h1:=Dw xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,d4] using h1
 have zg:∀w∈l,d9 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=n9 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o4 htr';rw[bR zj,cb] at this;omega
 have x1:=N6 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=H9 zg (by omega)
 have y:=l9 d.length (l4 K d) (f7 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0)∈d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q5 (fun M'=>l7 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0)∈d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l7 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<-zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=yes xe xd o 0 (g - f7 l) zs l zj zg zp hpor' zl
 rw[<-zo,<-zi,<-r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !ev z1 zf k 0 (g - f7 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma vfa {Q : ℕ} {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J} {A zr:W ℕ}
  (zc:vgXQ Q M e z1 zf k g K d m A=true)
  (hL:∀p∈d,Ae Q p.1 A (p.2 - 1))
  (zq:(u7 zf k g K zr M m).all
    (fun s=>!k8 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  vgUQ Q M A K zr:=
  vfq zc hL (fun ng UE UB=>k8 M e ng UE UB K true)
    (fun hn hf hl ls z zs ws nd wd q tr le=>
      Eu hn hf (Y5 M e (List.range i7)) hl K true ls z zs ws nd wd q tr le) zq
lemma vjq {Q : ℕ} {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:vbp Q M d g j f h K e=true)
  (hL:∀p∈e,Ae Q p.1 A (p.2 - 1))
  (i:(u7 j f h K k M (l6 M d e A)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  vgUQ Q M A K k:=
 vfa (ve9 l) hL i
lemma vi9 {Q : ℕ} {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:vbp Q M d g j f h K e=true)
  (hL:∀p∈e,Ae Q p.1 A (p.2 - 1))
  (i:(u7 j f h K [] M (l6 M d e A)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  Ae Q M A K:=
 vja (vjq k hL i)
def ver : Nat→Nat→List (Nat×Nat)
| 0, _=>[]
| n+1, p=>
  let d:=p % 4096
  if d == 0 then [] else ((d-1)/64,(d-1)%64) :: ver n (p/4096)
def vhv (code M M' T T' : Nat) (A A' : List Nat) : Bool:=
  let f:=m8 (ver 80 code)
  f M == M' && f (T &&& M) == (T' &&& M') &&
    (Q2 M A).all (fun w=>(Q2 M' A').contains (f w))
lemma vgTr (code : Nat) {M M' T T' k : Nat} {A A' : List Nat}
    (ok : vhv code M M' T T' A A' = true)
    (h : Ae T' M' A' k) : Ae T M A k:=by
  unfold vhv at ok
  dsimp only at ok
  simp only [ah,beq_iff_eq,bt,bu] at ok
  obtain ⟨⟨hm,ht⟩,coverage⟩:=ok
  intro b
  have on:=Yr (ver 80 code) M (T&&&M) k 1 (l7 M A) b
  rw [hm,ht] at on
  apply h
  apply D5 on
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
  exact Dx.mp (coverage x (Dx.mpr hx))
lemma vm (code : Nat) {M M' T T' k : Nat} {A A' : List Nat}
    (h : Ae T' M' A' k) (ok : vhv code M M' T T' A A' = true) :
    Ae T M A k:=
  vgTr code ok h
lemma vgo {M E z : Nat} {A : ad Nat}
    (sub : M &&& E = M) (b : Bool)
    (h : Fv (e8 M) (g2 M) b A z) (f : Nat→Nat)
    (agree :∀x∈A, f x &&& M = x) :
    ∃ w, w &&& M = z∧Fv (e8 E) (g2 E) b (A.image f) w:=by
  have nonflat (w : Nat) (hw : w&&&M=z) (hz : z≠0∧z≠M) : w≠0∧w≠E:=by
    constructor
    · rintro rfl
      simp at hw
      exact hz.1 hw.symm
    · rintro rfl
      rw [Nat.and_comm,sub] at hw
      exact hz.2 hw.symm
  cases b with
  | false=>
    obtain ⟨x,y,hne,rfl,hxy⟩:=h
    have hfx:=agree x (by simp)
    have hfy:=agree y (by simp)
    have ne : f x≠f y:=by intro eq; rw [eq,hfy] at hfx; exact hne hfx.symm
    have hp:=Finset.mem_filter.mp hxy
    rcases Finset.mem_insert.mp hp.1 with h0 | h1
    · have eq : (f x&&&f y)&&&M=z:=by rw [q9,hfx,hfy,h0]
      exact ⟨_,eq,f x,f y,ne,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
    · have eq : (f x|||f y)&&&M=z:=by rw [r8,hfx,hfy,Finset.mem_singleton.mp h1]
      exact ⟨_,eq,f x,f y,ne,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
  | true=>
    obtain ⟨x,rfl,hx⟩:=h
    have hz:=Finset.mem_filter.mp hx
    have eq : (E^^^f x)&&&M=z:=by rw [H1 sub,agree x (by simp),Finset.mem_singleton.mp hz.1]
    exact ⟨_,eq,f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ eq hz.2⟩⟩
lemma vco {M E z : Nat} {S S' : ad Nat} {b : Bool}
    (sub : M &&& E = M) (h : q4 (e8 M) (g2 M) b S z S')
    (f : Nat→Nat) (agree :∀x∈S, f x &&& M=x) :
    ∃ (w : Nat) (g : Nat→Nat), (∀x∈S', g x &&& M=x) ∧
      q4 (e8 E) (g2 E) b (S.image f) w (S'.image g):=by
  obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h
  have ra : r⊆S:=by rw [eq]; exact Finset.subset_union_right
  obtain ⟨w,split,hw⟩:=vgo sub b hg f (fun x hx=>agree x (eq ▸ Finset.mem_union_left _ hx))
  have hn : w∉S.image f:=by
    intro h
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp h
    have old:=agree x hx
    rw [he,split] at old
    exact fresh (old.symm ▸ hx)
  let g:=fun x=>if x=z then w else f x
  have gz : g z=w:=by simp [g]
  have gr :∀x∈r, g x=f x:=by
    intro x hx
    have ne : x≠z:=fun h=>fresh (h ▸ ra hx)
    simp [g,ne]
  refine ⟨w,g,?_,a.image f,r.image f,hw,hn,?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | old
    · rw [gz,split]
    · rw [gr _ old,agree _ (ra old)]
  · rw [eq,Finset.image_union]
  · rw [Finset.image_insert,gz,Finset.image_congr gr]
lemma vff {M E UC : Nat} (sub : M &&& E=M) (zs : List Nat) :
    ∀nu (S : ad Nat) (f : Nat→Nat),
      i8 (e8 M) (g2 M) UC nu zs S →
      (∀x∈S, f x &&& M=x) →
      ∃ y vs, y&&&M=UC∧vs.length=zs.length∧i8 (e8 E) (g2 E) y nu vs (S.image f):=by
  induction zs with
  | nil=>
    intro nu S f tr ok
    change S={UC} at tr
    subst S
    exact ⟨f UC,[],ok UC (by simp),rfl,by simp [i8]⟩
  | cons z zs ih=>
    intro nu S f tr ok
    obtain ⟨S',hb | ⟨hn,hu,rest⟩⟩:=tr
    · obtain ⟨w,g,agree,step⟩:=vco sub hb.1 f ok
      obtain ⟨y,vs,hy,hlen,out⟩:=ih nu S' g hb.2 agree
      exact ⟨y,w::vs,hy,by simp [hlen],S'.image g,Or.inl ⟨step,out⟩⟩
    · obtain ⟨w,g,agree,step⟩:=vco sub hu f ok
      obtain ⟨y,vs,hy,hlen,out⟩:=ih (nu-1) S' g rest agree
      exact ⟨y,w::vs,hy,by simp [hlen],S'.image g,Or.inr ⟨hn,step,out⟩⟩
def vep (d : Nat) : Nat:=2^(36+d)-1
def vgY (j : Nat) : Nat:=g4+68719476736*j
lemma vgm (d y : Nat) (hy : y &&& c9=g4) :
    ∃ j<2^d, y&&&vep d=vgY j:=by
  change y &&& (2^36-1)=g4 at hy
  rw [Nat.and_two_pow_sub_one_eq_mod] at hy
  change y % 68719476736 = g4 at hy
  unfold vep vgY
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=g4+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb : y%(68719476736*2^d)<68719476736*2^d:=
    Nat.mod_lt y (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
def vbs (d j K : Nat) (U' : List Nat) : Prop:=
  ∀y zs, y&&&vep d=vgY j→zs.length≤K →
    ¬i8 (e8 (vep d)) (g2 (vep d)) y 1 zs U'.toFinset
def vb0 (d j K m k : Nat) (U' : List Nat) : Bool:=
  (m &&& vep d == m) && (vgY j &&& m != 0) && (vgY j &&& m != m) &&
  decide (K≤k+(U'.toFinset.filter (fun w=>g1 m w=true)).card)
lemma vcc {d j K m k : Nat} {U' : List Nat}
    (ok : vb0 d j K m k U' = true) (h : Ae (vgY j) m U' k) :
    vbs d j K U':=by
  simp only [vb0,ah,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨sub,hn⟩,hf⟩,cost⟩:=ok
  intro y zs hy hl tr
  have hp : y&&&m=vgY j&&&m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (vep d),sub]
  have inv :∀x∈U'.toFinset, j9 m (l7 m U') (x&&&m):=by
    intro x hx
    by_cases h0 : x&&&m=0
    · exact Or.inl h0
    by_cases h1 : x&&&m=m
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩),h0,h1⟩))
  obtain ⟨n,len,proof⟩:=Dy sub (by rw [hp];exact hn) (by rw [hp];exact hf) zs 1 _ _ tr inv
  rw [hp] at proof
  exact h (O9 proof (by omega) (le_refl 1))
abbrev va0:=Nat×Nat×Nat
def vbb (d K : Nat) (U' : List Nat) (b : va0) : Bool:=
  (b.1 &&& vep d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
  decide (K≤b.2.2 + (U'.toFinset.filter (fun w=>g1 b.1 w = true)).card)
def vcm (d K : Nat) (U' : List Nat) (L : List va0) : Bool:=
  L.all (vbb d K U') &&
    (List.range (2^d)).all (fun j=>L.any (fun b=>vgY j &&& b.1 == b.2.1))
lemma vbo {d K : Nat} {U' : List Nat} {L : List va0}
    (shape : L.all (vbb d K U') = true)
    (covers :∀j∈List.range (2^d), L.any (fun b=>vgY j &&& b.1 == b.2.1) = true)
    (UO :∀b∈L, Ae b.2.1 b.1 U' b.2.2) :
    ∀j∈List.range (2^d), vbs d j K U':=by
  have checked:=List.all_eq_true.mp shape
  intro j hj
  obtain ⟨b,hb,eq⟩:=List.any_eq_true.mp (covers j hj)
  have same:=beq_iff_eq.mp eq
  apply vcc (m:=b.1) (k:=b.2.2)
  · unfold vb0
    rw [same]
    exact checked b hb
  · have UN : b.2.1 &&& b.1 = vgY j &&& b.1:=by rw [← same, Nat.and_assoc, Nat.and_self]
    simpa only [Ae, UN] using UO b hb
lemma vx {d K : Nat} {U' : List Nat} {L : List va0}
    (ok : vcm d K U' L = true)
    (UO :∀b∈L, Ae b.2.1 b.1 U' b.2.2) :
    ∀j∈List.range (2^d), vbs d j K U':=by
  simp only [vcm, ah, List.all_eq_true] at ok
  exact vbo (List.all_eq_true.mpr ok.1) ok.2 UO
def vp (start length : Nat) (L : List va0) : Bool:=
  (List.range length).all (fun i=>L.any (fun b=>vgY (start+i) &&& b.1 == b.2.1))
lemma vby {d K UG : Nat} {U' : List Nat} {L : List va0}
    (pos : 0 < UG) (sh : L.all (vbb d K U') = true)
    (blocks :∀q∈List.range ((2^d+UG-1)/UG),
      vp (q*UG) UG L = true)
    (UO :∀b∈L, Ae b.2.1 b.1 U' b.2.2) :
    ∀j∈List.range (2^d), vbs d j K U':=by
  apply vbo sh ?_ UO
  intro j hj
  have below:=List.mem_range.mp hj
  have lt : (j / UG + 1) * UG≤2^d+UG-1:=by
    rw [Nat.add_mul, Nat.one_mul]
    have h:=Nat.div_mul_le_self j UG
    omega
  have b : j / UG < (2^d+UG-1)/UG:=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le pos).mpr lt)
  have rem : j % UG < UG:=Nat.mod_lt j pos
  have h:=List.all_eq_true.mp (blocks (j / UG) (List.mem_range.mpr b))
    (j % UG) (List.mem_range.mpr rem)
  change L.any (fun b=>vgY (j / UG * UG + j % UG) &&& b.1 == b.2.1) = true at h
  rw [Nat.mul_comm (j / UG) UG, Nat.div_add_mod] at h
  exact h
lemma vy (a d K : Nat) (U' : List Nat) (f : Nat→Nat)
    (sub : c9&&&vep d=c9)
    (ok : (B a).all (fun w=>f (w&&&c9)&&&c9==w&&&c9)=true)
    (eq : (l7 c9 (B a)).image f = U'.toFinset)
    (all :∀j∈List.range (2^d),vbs d j K U') : U c9 (B a) K (B a):=by
  intro zs S hl hs req tr
  have es : S=l7 c9 (B a):=by
    apply Finset.Subset.antisymm hs
    intro x hx
    simp only [l7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
    obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
    exact req w hw
  have agree :∀x∈S,f x&&&c9=x:=by
    intro x hx
    have vv:=hs hx
    simp only [l7,Finset.mem_filter,List.mem_toFinset,List.mem_map] at vv
    obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=vv
    exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
  have h:=n9 tr
  rw [G7.2.2] at h
  obtain ⟨y,vs,hy,hv,tr'⟩:=vff sub zs 1 S f h agree
  obtain ⟨j,hj,out⟩:=vgm d y hy
  rw [es,eq] at tr'
  exact all j (List.mem_range.mpr hj) y vs out (by omega) tr'
abbrev vb3 (M T : Nat):=2^(t1 M T (List.range i7)).length - 1
theorem vn {M T K : Nat} {A : List Nat} (UA : List (Nat×Nat))
    (data : vbp T M T (M^^^T) (vb3 M T) (f8 UA.length) (l4 K UA) K UA = true)
    (deps :∀p∈UA, Ae T p.1 A (p.2 - 1))
    (check : (u7 (vb3 M T) (f8 UA.length) (l4 K UA) K [] M (l6 M T UA A)).all
      (fun s=>!k8 M T (M^^^T) (vb3 M T) (f8 UA.length) K true s.ls s.pz s.ws) = true) :
    Ae T M A K:=
  vi9 data deps check
def microV (M T : Nat) (b : vbq) : Bool:=
  let m:=b.1
  let t:=T &&& m
  let UE:=2^(t1 m t (List.range i7)).length-1
  let k:=b.2.1
  (m &&& M == m) && (t != 0) && (t != m) &&
    vbp T m t (m ^^^ t) UE 0 0 k [] &&
    a5 m t (m ^^^ t) UE 0 0 k [] [] b.2.2
lemma microG {M T : Nat} {b : vbq} (h : microV M T b = true) :
    b.1 &&& M = b.1∧T &&& b.1≠0∧T &&& b.1≠b.1∧Ae T b.1 b.2.2 b.2.1:=by
  unfold microV at h
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨s,h0⟩,h1⟩,data⟩,checked⟩:=h
  exact ⟨s,h0,h1,vi9 data a4 checked⟩
def microO : Nat := 0x380021000c0001000f000700000009001a00010007000200060001005200e5001c000b000f000a0000001b0006000000070029014b00000003000a00110041000a0012002f00190005003b0000000500190093000100120015000a000e000c0001002c0003002a0000000000060051000e00060006000400080000000d002b0000002700000037000b000e005a00260006000e000f001c003e000c000f000000040000001f007f00070006000c00960038000000010000002c00190036000300020002000200db0001000000000008000700030005000100040021004800070044007900020002000f004400030000000500110057000a003700260002004800040010004a0002001c00540009004f002c0000002600030046001f000500080021001200000019000400040001000d001600850004001400100008004300bb0014001a00060001006600000015000b006600010013001500060026000b000100020016000c00230003000000e900120028000a000a00160004002300000003006200030013000100000001000c0028001d004300000000001100210074000c0000002300000008000b0028007d00550003000c000d0007000400390009009f00010042001f00170021001a00020004000e005c000200040005001000250009002d000000020003001400030028001b001f0016000000000005006c000800a9007e00210050000e0000001e0000000200430002001300250030001e00a100000006003200020000003d000300030001000000150008003100140003008b0004001d00030085002d00630005000f00000006000300010047000900020027006d002200140004000d000000160001001a0002000300020002000600600005003300030000000200070000001a00190000000400000007001a0003000100040033001b0004003e007f00230001001d0037000e0017005c0011009d00070014001e00070000000200000016000b00000004004b0030000b0000000c000d0023002a000000110022006b0017000100000009000a002100000000001f0007000e000100030022005b000d000c0005002200500001000a005000000001000100100006000a0005000500000015000f000b000f00550002000a000000000000007f001b00130113003d0001000b000a0002000b0005000d0001001200a200000000000e0025000100010019001d0002000100ac0028000c0013000600330003001b0010000700000060000100030006000200310000003800410026000800000002000000000052001a000c0002000800000012000f000000150041002300160001000700030007001d00020009001100020027000900020109000b000300110061006f000b000600040000002d00020000001a0001008b000b000a000000000002000d000400110006000200080003000b00040000
def microP : Nat := 0x4402880000000000a80000000000000000000000000000000000001300000000000000000000000000000000000000000000000000000000123800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000002e00000000000000000000001c8000000000001c80000000000000000000000000000000000427a0000000000000000000013c000000000000a40000000000000000000000000000000000003600000000000a0000000000000000560000000000009000000000000000000223400400000000000000000000000000000000000000000000000000000a00000000000000000014000000000000000000000000000000000000000000000000000000000318000000660000000017c000000000000032000018000000005d0000000000003bb8000570000000000000000000000000000001c00000000000000000000320000000000000000000000000000000000000000000000000001a000000000000000003200000000001b8000000000000000000000000000000000053000002f000000000000670000000000000b000000000006000000000000000000000000000000000000000980000000000000000000000000000000000000096000000000000000000000cc00096000000001c00160000000000000000023000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000e000034000000000000000000000000000001400000000000000000000000000000000000000000000000000001700000300000000000000000000000000000000000000016400000000000000000000000000000000000000000000000000000000000009c000005c00000000000000000000004c0000000006c00001b800000000000000000000000000000000000000d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000dca000000000000001800000000000000000018c000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000000000000000000000000000000000000368000000009c000000000000000218000000000000000000000050000000000065000000000000000000000000080000000000000000000001000000000000000000000000500000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000150000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098c00000000098000000000000000000090000000000000000000000000000000000000000000f000002200000000000000000000000ac000000000000000000000000000000000000000000000000000000003400000000000000000000000e00000000001f00000000000024800000000016c00000000000000000000000000000000000000000004700000000000f80000000000000000000000000000000000000000000000004d1c000000000000000108000000000000000000320000000000a00000000000000000000000000000000000000008c88000000000000000000000000400000000000000000000000018001aa98000000000000000000000000000000070000000000000000000000780000003000000000800000000000000000000000000000000000020800000000000000000000000000000a00000000033610000000000000000000000000000d600000000000000000000000000000000000000000000017000000000000000000000000068000580000000000000000000000000000000000000000000004a0000000000001c0000000000003200000000000000000000000000000005a004800000000000000000000340000000000000000000208000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000002a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f800000000000000000a80000000012018800000000000000000000000000000009400000000000000000000000000000000000000004600000660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e00013930000000000000000c4000000000000000000000000000000000000000000000010000000000000000000000003c000000000000000000000000000000000000000000000000000e800000000000000000aa0000000b000000000000000000000000000000000000000000000000000000028e80000000000000000000000000000000015000001a0000000000000000000000000000000000000000000000000000002700000000000000000008000011405800000000000000000002800000000000000000000000000000000000000000000000000000000000000000016800000000000000000000000000000000150000000660000000000000001b0000000000000000000000000000000000000001a0000000280000148000000000000000000164000000000000000000000000000000000000000000d00000000100000000000000000000000000000000000000000022000000a000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005300000000000a800001a80000000000000000000000000000000000000000000
def microB : Nat := 0x5410407041e0a8203002f005101405528a020e02300029040150001282020e0009014154000480a0238002144845000108288a80008410054000308828a0001444101c000a0a2288000505045400028282038001414041c000a0a008c0005050017000250822a0001214101800090a002e0004610406000222828a0001114101c00088a080c000445010700022280238001114005c000882880e000441404700020a828a000105410180008228a280004114407000208a0838001045005c00080a008a000401c514000200e083800100700580008030c280004018584000200c28a0001006111000080302a80004018144000200c08a000094424500002a2002e0001451a040000a282228000514041c00028a008c0001114017000080a0a2800040404140000a20228000041c048000020e023800010601140000005208000000224400000010a200000008450000000420a0000002045000000100a00000006810000000310800000018140000000c02800000060100000002888000000141400000008c20000000451000000022280000001094000000082a00000004110000000202a00000010140000000422800000020500000000c080000000584000000028a0000000111400000008880000000414000000020380000001018000000080a0000000404000000010a8000000061400000002880000000114000000008380000000418000000020a0000000104000000002a0000000011c000000008c000000004500000000220000000005c000000002c0000000000
def microM (ws:List Nat) : Nat→Nat→Nat :=
 List.rec (motive:=fun _=>Nat→Nat→Nat) (fun m _=>m)
  (fun w _ recM m x=>recM (if x%4==1 then m ^^^ (w&&&m) else if x%4==2 then w&&&m else m) (x>>>2)) ws
def microD (a:vbq) : Nat → Nat → List (Nat×Nat)
 | 0,_=>[]
 | h+1,x=>if x==0 then [] else
   (microM a.2.2 a.1 (x>>>4),x%16)::microD a h (x>>>14)
def microC (T:Nat) (b:vbq) : Nat :=
 let v := b.2.2.foldl (fun x u=>x*3571+u) ((T*371+b.1)*11+b.2.1)
 let y := v*4194319 % 4294967291
 let a := (microO >>> (16*(y%521)))%65536
 let i := (y/521+a+a*(y%29))%2539
 let j := (microP >>> (7*i)) % 128
 (microB >>> (41*j)) % 2199023255552
def vaf (M T : Nat) (b:vbq) : Bool:=
 let m:=b.1
 let t:=T &&& m
 let g:=m^^^t
 let j:=2^(t1 m t (List.range i7)).length-1
 let k:=b.2.1
 let c:=microC T b
 let L:=microD b 4 c
 let f:=f8 L.length
 let h:=l4 k L
 (m &&& M == m) && (t != 0) && (t != m) &&
 vbp T m t g j f h k L &&
 L.all (fun z=>microV m T (z.1,z.2-1,b.2.2)) &&
 a5 m t g j f h k [] L b.2.2
lemma vgl {M T : Nat} {b : vbq} (h : vaf M T b = true) :
    b.1 &&& M = b.1∧T &&& b.1≠0∧T &&& b.1≠b.1∧Ae T b.1 b.2.2 b.2.1:=by
 unfold vaf at h
 simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨⟨s,h0⟩,h1⟩,data⟩,ds⟩,checked⟩:=h
 refine ⟨s,h0,h1,vi9 data ?_ checked⟩
 intro p hp
 exact (microG (List.all_eq_true.mp ds p hp)).2.2.2
def vab (M T : Nat) : vah→Bool
  | .leaf b=>vaf M T b
  | .branch _ l r=>vab M T l && vab M T r
lemma vht (M T : Nat) (tree : vah) (x : Nat) (h : vab M T tree = true) :
    vaf M T (vcn x tree) = true:=by
  induction tree with
  | leaf b=>exact h
  | branch n l r il ir=>
    simp only [vab,Bool.and_eq_true] at h
    simp only [vcn]
    split
    · exact il h.1
    · exact ir h.2
def vhu (M T : Nat) (f : Nat→List J→Bool) : Prop:=
  ∀k nu ws zs, nu≤1→(ws.map J.tt).Nodup →
    i8 (e8 M) (g2 M) T nu zs (ws.map J.tt).toFinset →
    zs.length≤k→f k ws = false
lemma vfi {M T : Nat} {tree : vah} (key : Nat→List J→Nat) (valid : vab M T tree = true) :
    vhu M T (v6 tree key):=by
  intro k nu ws zs hun nd tr hl
  unfold v6
  rw [Ah]
  split
  · rfl
  · let b:=vcn (key k ws) tree
    change vb4 b.1 b.2.2 ws (k-b.2.1) = false
    cases e : vb4 b.1 b.2.2 ws (k-b.2.1) with
    | false=>rfl
    | true=>
      exfalso
      have vb : vaf M T b = true:=vht M T tree (key k ws) valid
      obtain ⟨sub,h0,h1,refute⟩:=vgl vb
      obtain ⟨count,ok⟩:=vhz _ _ _ _ e
      let xs:=ws.map J.tt
      have avail :∀x∈xs.toFinset, j9 b.1 (l7 b.1 b.2.2) (x &&& b.1):=by
        intro x hx
        have found:=List.all_eq_true.mp ok x (List.mem_toFinset.mp hx)
        rcases (af _ _) ▸ found with flat | good
        · rcases (u0 _ _).mp flat with e0 | e1
          · exact Or.inl e0
          · exact Or.inr (Or.inl e1)
        · by_cases e0 : x &&& b.1 = 0
          · exact Or.inl e0
          by_cases e1 : x &&& b.1 = b.1
          · exact Or.inr (Or.inl e1)
          exact Or.inr (Or.inr (Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_map.mpr
               ⟨_,List.contains_iff_mem.mp good,by rw [Nat.and_assoc,Nat.and_self]⟩),e0,e1⟩))
      have eq : (xs.filter (g1 b.1)).toFinset =
          xs.toFinset.filter (fun w=>g1 b.1 w = true):=by ext x; simp
      have card:=List.toFinset_card_of_nodup (nd.filter (g1 b.1))
      change (xs.filter (g1 b.1)).toFinset.card = _ at card
      rw [eq] at card
      obtain ⟨n,hlen,build⟩:=Dy sub h0 h1 zs nu xs.toFinset _ tr avail
      exact refute (O9 build (by omega) hun)
abbrev v5:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat
def vai {α : Type} (f : Nat→Nat→Nat→Nat→Nat→Nat→Nat→Nat→α)
    (d : v5) : α:=
  match d with
  | (a,b,c,e,g,h,i,j)=>f a b c e g h i j
def ve2 (UH i : Nat) (d : v5) : vbq:=
  vai (fun _ m a b c e g k=>
    let read:=fun x=>(Nat.shiftRight x (UH*i)) &&& (Nat.shiftLeft 1 UH - 1)
    (read m, read k, [read a, read b, read c, read e, read g].filter (· != 0))) d
def va1 (UH : Nat) (d : v5) : Nat→Nat→Nat→vah
  | 0, l, _=>.leaf (ve2 UH l d)
  | k+1, l, r=>
    if r≤l+1 then .leaf (ve2 UH l d)
    else
      let mid:=(l+r)/2
      .branch (UH*mid) (va1 UH d k l mid) (va1 UH d k mid r)
abbrev vbc:=Nat→Nat→List J→Bool
def vz (on0 on1 : vbc) (nb : Bool) : vbc:=
  if nb then on1 else on0
def vak (M T UE UB k : Nat) (on0 on1 : vbc) (nb : Bool) : vbc:=
  if nb then Q1 M T UE UB (Nat.shiftRight UB 4) (k+2) on0 on1
  else P6 M T UE UB (Nat.shiftRight UB 4) (k+2) on0
lemma vfb {M UC:ℕ} {UF UA:W (ℕ×ℕ)} (f k:ℕ) (on0 on1 : vbc) (nb:ac) (st0:g7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀w∈st0.ws,d9 M UF UA w)
  (n:st0.pz < 32^UA.length) (r:∀l < UA.length,16<=c8 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (u8 UC st0.ws||(u9 M (2^UF.length - 1) (f8 UA.length) (k+2) (nb,st0)).any
   (fun q=>vz on0 on1 q.1 q.2.ls q.2.pz q.2.ws))=true->
   vak M UC (2^UF.length - 1) (f8 UA.length) k on0 on1 nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g6 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w6];exact ble_eq.mpr t
 cases nb
 . unfold vak u9;simp only[ae,↓reduceIte,aj,an];unfold P6;simp only[g3,A0,P9,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (d4 false st0.ws) (2^UF.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,vz,ae] at d ⊢
       cases m:beq (g6 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g6 st0.ws<=succ (k+2):=by
          rw[w6] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Ex M (2^UF.length - 1) (f8 UA.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[O2 M (2^UF.length - 1) (f8 UA.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold vak u9;simp only[↓reduceIte,ai,ao];unfold Q1;simp only[g3,A0,P9,Q0,Fd,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g6 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,vz,af] at d ⊢;have s:g6 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w6] at s
       cases j:beq (g6 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w6,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g6 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w6,beq_eq.mpr he] at i;cases i
           have x:succ (g6 st0.ws) < succ (k+2):=by rw[w6];omega
           rcases d with hb | hu
           . left;exact aP M (2^UF.length - 1) (f8 UA.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<-m3];exact W8 (f8 UA.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w6];omega) (ble_eq.mpr (by rw[w6];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g6 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<-m3];exact aO (succ (k+2)) (g6 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<-m3];exact W8 (f8 UA.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w6];omega) (ble_eq.mpr (by rw[w6];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g6 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<-m3];exact aM (f8 UA.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g6 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g6 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<-m3];exact W8 (f8 UA.length) (succ (k+2)) (g6 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (d4 false st0.ws) (2^UF.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,vz,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[O2 M (2^UF.length - 1) (f8 UA.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
def va2 (key : Nat→List J→Bool) (M UC ng UE UB : Nat) :
    Nat→vbc×vbc:=
  Nat.rec (w3 M UC ng UE UB 0) fun k ih=>
    match k with
    | 0=>w3 M UC ng UE UB 1
    | 1=>w3 M UC ng UE UB 2
    | j+2=>
      let step:=vak M UC UE UB j ih.1 ih.2
      (fun ls pz ws=>if key (j+3) ws then false else step false ls pz ws,
       fun ls pz ws=>if key (j+3) ws then false else step true ls pz ws)
abbrev vq (key : Nat→List J→Bool) (M UC ng UE UB k : Nat) (nb : Bool) : vbc:=
  vz (va2 key M UC ng UE UB k).1 (va2 key M UC ng UE UB k).2 nb
lemma vbt (key : Nat→List J→Bool) (M T ng UE UB k : Nat)
    (nb : Bool) (ls pz : Nat) (ws : List J) :
    vq key M T ng UE UB (k+3) nb ls pz ws =
    (if key (k+3) ws then false else
      vak M T UE UB k (vq key M T ng UE UB (k+2) false)
        (vq key M T ng UE UB (k+2) true) nb ls pz ws):=by
  cases nb <;> rfl
lemma vb6 {key : Nat→List J→Bool} {M UC:ℕ} {avM_fn:ℕ->ad ℕ} {UF:W (ℕ×ℕ)} {UA:W (ℕ×ℕ)}
  (safe : vhu M UC key)
  (z:UC≠0) (y:UC≠M)
  (hp:∀pq∈UF,M.testBit pq.1=true/\UC.testBit pq.1=true /\
            M.testBit pq.2=true/\UC.testBit pq.2=false)
  (t:∀p∈UA,p.1&&&M=p.1/\UC&&&p.1≠0/\UC&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (UC&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀(k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀w∈ws,d9 M UF UA w)->
   q5 avM_fn UA k nb.toNat pz ws->
   n4 (e8 M) (g2 M) UC nb.toNat ls zs (ws.map J.tt).toFinset->
   zs.length<=k->
   vq key M UC (M^^^UC) (2^UF.length - 1) (f8 UA.length) k nb ls pz ws=true:=by
 intro k
 induction k with
 | zero=>
   intro nb ls pz zs ws nd wd q tr le
   have old:=Eu z y hp t 0 nb ls pz zs ws nd wd q tr le
   cases nb <;> simpa [vq,vz,va2,k8] using old
 | succ k ih=>
  cases k with
  | zero=>
   intro nb ls pz zs ws nd wd q tr le
   have old:=Eu z y hp t 1 nb ls pz zs ws nd wd q tr le
   cases nb <;> simpa [vq,vz,va2,k8] using old
  | succ k=>
   cases k with
   | zero=>
    intro nb ls pz zs ws nd wd q tr le
    have old:=Eu z y hp t 2 nb ls pz zs ws nd wd q tr le
    cases nb <;> simpa [vq,vz,va2,k8] using old
   | succ k=>
    intro nb ls pz zs ws e m j d f
    have hs:=safe (k+3) nb.toNat ws zs (by cases nb <;> decide) e (n9 d) f
    rw [vbt,hs]
    simp only [Bool.false_eq_true,↓reduceIte]
    have o:ws.length<=k+4:=by
     have hc:=o4 (n9 d);rw[bR e,cb] at hc;omega
    have n:∀l < UA.length,16<=c8 pz l:=
     (t9 UA.length pz j.1).mp (D2 t e m j (n9 d) f)
    apply vfb (M:=M) (UC:=UC) (UF:=UF) (UA:=UA) (M^^^UC) k
      (vq key M UC (M^^^UC) (2^UF.length-1) (f8 UA.length) (k+2) false)
      (vq key M UC (M^^^UC) (2^UF.length-1) (f8 UA.length) (k+2) true)
      nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[UC]
    . left;simp[Fk,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=bE hp t e m j d f hg;unfold u9;simp only[w6]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (d4 false ws) (2^UF.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,vz,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,vz,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
namespace Vec
noncomputable section
variable {α : Type}
def pack (p : Nat) (xs : List α) (f : α→Nat) : Nat:=
 xs.foldr (fun a z=>f a + 2^p*z) 0
theorem ev (p : Nat) (a : α) (xs : List α) (f : α→Nat) :
 pack p (a::xs) f = f a + 2^p*pack p xs f:=rfl
theorem dot (p : Nat) (xs : List α) (f : α→Nat) (k : Nat) :
 k*pack p xs f = pack p xs (fun a=>k*f a):=by
 induction xs with
 | nil=>simp [pack]
 | cons a xs ih=>rw[ev,ev,Nat.mul_add,Nat.mul_left_comm,ih]
theorem plus (p : Nat) (xs : List α) (f g : α→Nat) :
 pack p xs f + pack p xs g = pack p xs (fun a=>f a+g a):=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>rw[ev,ev,ev,←ih,Nat.mul_add];ac_rfl
theorem point {p : Nat} {xs : List α} {f g : α→Nat} (h:∀a∈xs,f a=g a):
 pack p xs f = pack p xs g:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>rw[ev,ev,h a (by simp),ih (fun x hx=>h x (List.mem_cons_of_mem a hx))]
theorem minus {p : Nat} (xs : List α) {f g : α→Nat} (h:∀a∈xs,g a≤f a):
 pack p xs f - pack p xs g = pack p xs (fun a=>f a-g a):=by
 have x:pack p xs (fun a=>f a-g a)+pack p xs g=pack p xs f:=by
  rw[plus];apply point;intro a ha;exact Nat.sub_add_cancel (h a ha)
 omega
theorem plane {p : Nat} (xs : List α) {f g : α→Nat}
 (hf:∀a∈xs,f a<2^p) (hg:∀a∈xs,g a<2^p)
 (op:Nat→Nat→Nat) (z:op 0 0=0)
 (div:∀a b,op a b/2^p=op (a/2^p) (b/2^p))
 (md:∀a b,op a b%2^p=op (a%2^p) (b%2^p)):
 op (pack p xs f) (pack p xs g)=pack p xs (fun a=>op (f a) (g a)):=by
 induction xs with
 | nil=>exact z
 | cons a xs ih=>
  have h:=hf a (by simp);have i:=hg a (by simp)
  have t:=ih (fun x hx=>hf x (List.mem_cons_of_mem a hx)) (fun x hx=>hg x (List.mem_cons_of_mem a hx))
  rw[ev,ev,ev,←t]
  rw[←Nat.mod_add_div (op (f a+2^p*pack p xs f) (g a+2^p*pack p xs g)) (2^p),md,div]
  simp [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt i,Nat.div_eq_of_lt h,Nat.div_eq_of_lt i]
theorem hi0 (p x:Nat) (h:x<2^p): (2^p &&& x)=0:=by
 rw [←Nat.mod_add_div (2^p &&& x) (2^p), Nat.and_div_two_pow,Nat.and_mod_two_pow,Nat.div_eq_of_lt h]
 simp
theorem sameHi (p x y:Nat): 2^p &&& (2^p-(x^^^y))=if x=y then 2^p else 0:=by
 split <;> rename_i h
 · subst y;simp
 · apply hi0
   have ht:x^^^y≠0:=by
    intro z;have t:=congrArg (fun n=>n^^^y) z
    simp [Nat.xor_assoc] at t
    exact h t
   have:=Nat.pow_pos (n:=p) (by decide : 0<2)
   omega
variable {p:Nat} {xs:List α}
abbrev UP (p:Nat) (xs:List α):=pack (p+1) xs
abbrev low (p:Nat) (xs:List α) (f:α→Nat):=∀a∈xs,f a<2^p
theorem up {f:α→Nat} (h:low p xs f):low (p+1) xs f:=by
 intro a ha;have:=h a ha;rw[Nat.pow_succ];omega
theorem av {f g:α→Nat} (hf:low (p+1) xs f) (hg:low (p+1) xs g):
 UP p xs f &&& UP p xs g=UP p xs (fun a=>f a&&&g a):=
 plane xs hf hg (·&&&·) rfl (fun _ _=>Nat.and_div_two_pow) (fun _ _=>Nat.and_mod_two_pow)
theorem ov {f g:α→Nat} (hf:low (p+1) xs f) (hg:low (p+1) xs g):
 UP p xs f ||| UP p xs g=UP p xs (fun a=>f a|||g a):=
 plane xs hf hg (·|||·) rfl (fun _ _=>Nat.or_div_two_pow) (fun _ _=>Nat.or_mod_two_pow)
theorem xv {f g:α→Nat} (hf:low (p+1) xs f) (hg:low (p+1) xs g):
 UP p xs f ^^^ UP p xs g=UP p xs (fun a=>f a^^^g a):=
 plane xs hf hg (·^^^·) rfl (fun _ _=>Nat.xor_div_two_pow) (fun _ _=>Nat.xor_mod_two_pow)
def bit (p:Nat) (b:Bool):Nat:=if b then 2^p else 0
theorem UM (f:α→Bool):low (p+1) xs (fun x=>bit p (f x)):=by
 intro a ha;have:=Nat.pow_pos (n:=p) (by decide : 0<2)
 simp only[bit,Nat.pow_succ];split<;>omega
abbrev high (p:Nat)(xs:List α):=UP p xs (fun _=>2^p)
abbrev mask (p:Nat)(xs:List α)(b:α→Bool):=UP p xs (fun a=>bit p (b a))
theorem UL {f g:α→Nat} (hf:low p xs f)(hg:low p xs g):
 high p xs &&& (high p xs - (UP p xs f ^^^ UP p xs g))=mask p xs (fun a=>f a == g a):=by
 have h:low p xs (fun a=>f a^^^g a):=fun a ha=>Nat.xor_lt_two_pow (hf a ha) (hg a ha)
 have h0:low (p+1) xs (fun _=>2^p):=UM (fun _=>true)
 have h1:low (p+1) xs (fun a=>2^p-(f a^^^g a)):=fun a ha=>Nat.lt_of_le_of_lt (Nat.sub_le _ _) (h0 a ha)
 have xx:high p xs - UP p xs (fun a=>f a^^^g a)=UP p xs (fun a=>2^p-(f a^^^g a)):=minus xs (fun a ha=>Nat.le_of_lt (h a ha))
 rw[xv (up hf) (up hg),xx]
 unfold high
 rw[av h0 h1]
 apply point;intro a _
 simp [sameHi,bit]
theorem unionB (f g:α→Bool):
 mask p xs f ||| mask p xs g=mask p xs (fun a=>f a || g a):=by
 unfold mask
 rw[ov (UM f) (UM g)];apply point;intro a _
 cases u:f a<;>cases v:g a<;>simp[bit,u,v]
theorem shrinkBit (f:α→Bool):mask p xs f >>> p=UP p xs (fun a=>(f a).toNat):=by
 have h:mask p xs f=2^p*UP p xs (fun a=>(f a).toNat):=by
   unfold mask UP;rw[dot];apply point;intro a _;cases f a<;>simp[bit]
 rw[h,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
theorem zeros (p:Nat) (xs:List α):UP p xs (fun _=>0)=0:=by
 induction xs with
 |nil=>rfl
 |cons a l ih=>unfold UP at *;rw[ev,ih];simp
theorem repeatV (p:Nat) (xs:List α)(x:Nat):
 x * UP p xs (fun _=>1)=UP p xs (fun _=>x):=by
 unfold UP;rw[dot];simp
abbrev Row:=Nat×Nat×List Nat
def part (n:Nat) (b:Row):=(b.2.2[n]?).getD 0
def fits (p:Nat) (b:Row) : Bool:=
 (b.1 < 2^p) && (b.2.1≤15) && b.2.2.all (fun x=>x<2^p)
def hit (a:Nat)(b:Row) : Bool:=a == 0 || a == b.1
def good (a:Nat)(b:Row) : Bool:=
 ((a == part 0 b || a == part 1 b) || (a == part 2 b || a == part 3 b)) || a == part 4 b
def val (x:Nat)(b:Row) : Nat:=
 let y:=x&&&b.1
 (hit y b).toNat + 32*(hit y b || good y b).toNat
theorem alt (i:Nat)(b:Row): part i b=0∨part i b∈b.2.2:=by
 unfold part
 cases h:b.2.2[i]? with
 | none=>left;rfl
 | some z=>right;exact List.mem_of_getElem? h
variable {R:List Row}
theorem fit (h: R.all (fits p)=true):
 low p R Prod.fst∧(∀b∈R,b.2.1≤15)∧∀n,low p R (part n):=by
 have hh (b:Row) (hb:b∈R): b.1<2^p∧b.2.1≤15∧∀x∈b.2.2,x<2^p:=by
  have z:=List.all_eq_true.mp h b hb
  simpa [fits,Bool.and_eq_true,List.all_eq_true,and_assoc] using z
 refine ⟨fun b hb=>(hh b hb).1,fun b hb=>(hh b hb).2.1,?_⟩
 intro n b hb
 cases alt n b with
 | inl e=>rw[e];exact Nat.pow_pos (by decide)
 | inr e=>exact (hh b hb).2.2 _ e
def tally (p rep m a b c d e hi x:Nat) : Nat:=
 let v:=m &&& (x*rep)
 let flat:=(hi-v) ||| (hi-(v^^^m))
 let z:=fun y=>hi-(v^^^y)
 let ok:=((z a ||| z b) ||| (z c ||| z d)) ||| z e
 ((hi&&&flat)>>>p)+32*((hi&&&(flat|||ok))>>>p)
abbrev UK (p:Nat) (R:List Row):=tally p (UP p R (fun _=>1)) (UP p R Prod.fst)
 (UP p R (part 0)) (UP p R (part 1)) (UP p R (part 2)) (UP p R (part 3)) (UP p R (part 4)) (high p R)
theorem tally_eq (hh:R.all (fits p)=true)(x:Nat)(hx:x<2^p):
 UK p R x=UP p R (val x):=by
 obtain ⟨hm,_,hn⟩:=fit hh
 have hx':low p R (fun _=>x):=fun _ _=>hx
 let v:=fun b:Row=>b.1&&&x
 have hv:low p R v:=fun b hb=>Nat.lt_of_le_of_lt Nat.and_le_left (hm b hb)
 have hx0:low p R (fun _=>0):=fun _ _=>Nat.pow_pos (by decide)
 have hz:high p R &&& (high p R-UP p R v)=mask p R (fun a=>v a==0):=by
  simpa only[zeros,Nat.xor_zero] using UL hv hx0
 unfold UK tally
 dsimp only
 rw[repeatV,av (up hm) (up hx')]
 have vz : (fun a:Row=>a.fst&&&x)=v:=rfl
 rw[vz]
 simp only [Nat.and_or_distrib_left,hz,UL hv hm, UL hv (hn 0),UL hv (hn 1),UL hv (hn 2),UL hv (hn 3),UL hv (hn 4),unionB,shrinkBit]
 unfold UP; rw[dot,plus]
 apply point;intro u _
 simp only[val,hit,good,v,Nat.and_comm]
def UI (ws:List J)(b:Row):Nat:=ws.foldr (fun w r=>val w.tt b+r) 0
theorem viable (b:Row) (a:Nat) (hx:hit a b=false) (h:good a b=true): b.2.2.contains a=true:=by
 have z:a≠0:=by intro he;subst a;simp[hit] at hx
 have t (i:Nat) (e:a=part i b):b.2.2.contains a=true:=by
  apply List.contains_iff_mem.mpr
  rcases alt i b with u|u
  · exact False.elim (z (e.trans u))
  · rwa[e]
 simp only[good,Bool.or_eq_true,beq_iff_eq] at h
 rcases h with (((a|a)|(a|a))|a) <;> exact t _ a
theorem scalar (ws:List J)(b:Row):
 UI ws b≤33*ws.length ∧
 (UI ws b+32≤33*ws.length ∨
  (32*ws.length≤UI ws b ∧
   ∀k,32*ws.length+k≤UI ws b→vb4 b.1 b.2.2 ws k=true)):=by
 induction ws with
 | nil=>
   refine ⟨by simp[UI],Or.inr ⟨by simp,?_⟩⟩
   intro k h
   have : k=0:=by simpa [UI] using h
   subst k;rfl
 | cons w tail ih=>
   let x:=w.tt&&&b.1
   have z:UI (w::tail) b=(hit x b).toNat+32*(hit x b||good x b).toNat+UI tail b:=rfl
   have a (k:Nat):vb4 b.1 b.2.2 (w::tail) k = if hit x b then vb4 b.1 b.2.2 tail (k-1) else if b.2.2.contains x then vb4 b.1 b.2.2 tail k else false:=rfl
   rw [z,List.length_cons]
   rcases ih with ⟨hi,ih⟩
   cases h:hit x b
   · cases f:good x b
     · simp only[Bool.false_or,Bool.toNat_false];constructor
       · omega
       · left;omega
     · simp only[Bool.false_or,Bool.toNat_true,Bool.toNat_false]
       refine ⟨by omega,?_⟩
       rcases ih with u|⟨u,v⟩
       · left;omega
       · right;refine ⟨by omega,?_⟩
         intro k e;rw[a,h,viable b x h f];exact v k (by omega)
   · simp only[Bool.true_or,Bool.toNat_true]
     refine ⟨by omega,?_⟩
     rcases ih with u|⟨u,v⟩
     · left;omega
     · right;refine ⟨by omega,?_⟩
       intro k e;rw[a,h];exact v (k-1) (by omega)
def stack (p rep m a b c d e hi:Nat) (ws:List J):Nat:=
 List.rec (motive:=fun _=>Nat) 0
 (fun w _ z=>tally p rep m a b c d e hi (w.tt % (2^p)) + z) ws
abbrev UJ (p:Nat)(R:List Row):=stack p (UP p R (fun _=>1)) (UP p R Prod.fst)
 (UP p R (part 0)) (UP p R (part 1)) (UP p R (part 2)) (UP p R (part 3)) (UP p R (part 4)) (high p R)
theorem stack_ok (hh:R.all (fits p)=true) (ws:List J):
 UJ p R ws = UP p R (UI ws):=by
 induction ws with
 |nil=>exact (zeros p R).symm
 |cons w zs ih=>
  change UK p R (w.tt % 2^p)+UJ p R zs=_
  rw[tally_eq hh _ (Nat.mod_lt _ (Nat.pow_pos (by decide))),ih]
  unfold UP;rw[plus];apply point;intro b hb
  have hm: b.1<2^p:=(fit hh).1 b hb
  have eq : w.tt % 2^p&&&b.1=w.tt&&&b.1:=by
   rw[←Nat.and_two_pow_sub_one_eq_mod,Nat.and_assoc,Nat.and_comm (2^p-1) b.1,Nat.and_two_pow_sub_one_of_lt_two_pow hm]
  change val (w.tt % 2^p) b+_=val w.tt b+UI zs b
  simp only[val,eq]
def choose (p:Nat)(R:List Row)(k:Nat)(ws:List J):Bool:=
 let n:=ws.length
 (Nat.ble n 16 && Nat.ble k 15) &&
 !(Nat.beq (Nat.land (UP p R (fun _=>1024))
    ((1024-k-32*n) * UP p R (fun _=>1) + UP p R (fun b=>b.2.1) + UJ p R ws)) 0)
theorem choose_ok (hp:12≤p)(hh:R.all (fits p)=true) (k:Nat)(ws:List J)
 (yes:choose p R k ws=true): ∃ b∈R, vb4 b.1 b.2.2 ws (k-b.2.1)=true:=by
 unfold choose at yes;dsimp only at yes
 simp only[Bool.and_eq_true,Nat.ble_eq,Bool.not_eq_true'] at yes
 obtain ⟨⟨len,hk⟩,nz⟩:=yes
 let f (b:Row):=1024-k-32*ws.length+b.2.1+UI ws b
 have le (b:Row)(hb:b∈R): f b < 2048:=by
  have:=(scalar ws b).1;have:=(fit hh).2.1 b hb;unfold f;omega
 have hi:2048≤2^(p+1):=by
  have:=Nat.pow_le_pow_right (by decide : 0<2) (show 11≤p+1 by omega)
  exact this
 have hu:low (p+1) R (fun _=>1024):=by intro a ha;exact Nat.lt_of_lt_of_le (show 1024<2048 by decide) hi
 have hv:low (p+1) R f:=fun b hb=>Nat.lt_of_lt_of_le (le b hb) hi
 have ez:(1024-k-32*ws.length)*UP p R (fun _=>1)+UP p R (fun b=>b.2.1)+UJ p R ws=UP p R f:=by
  rw[stack_ok hh,repeatV];unfold UP;rw[plus,plus]
 rw[ez] at nz
 have exist : ∃ b∈R, 1024≤f b:=by
  apply Classical.byContradiction;intro no
  have neq : Nat.land (UP p R (fun _=>1024)) (UP p R f)≠0:=by intro g;rw[g] at nz;cases nz
  apply neq
  change UP p R (fun _=>1024) &&& UP p R f=0
  rw[av hu hv,←zeros p R];apply point
  intro b hb
  have h : ¬1024≤f b:=fun z=>no ⟨b,hb,z⟩
  exact hi0 10 _ (Nat.lt_of_not_ge h)
 obtain ⟨b,hb,s⟩:=exist
 have:=(fit hh).2.1 b hb
 rcases scalar ws b with ⟨_,h|⟨h,a⟩⟩
 · unfold f at s;omega
 · refine ⟨b,hb,a _ ?_⟩
   unfold f at s;omega
end
end Vec
lemma batchOk {M T p:Nat} {R:List vbq} (hp:12≤p) (hf:R.all (Vec.fits p)=true)
 (vr:R.all (vaf M T)=true) : vhu M T (Vec.choose p R):=by
 intro k nu ws zs hn nd tr hz
 cases d:Vec.choose p R k ws
 · rfl
 · obtain ⟨b,hb,ok⟩:=Vec.choose_ok hp hf k ws d
   have cert : vab M T (.leaf b)=true:=List.all_eq_true.mp vr b hb
   have old:=vfi (fun _ _=>1) cert k nu ws zs hn nd tr hz
   change vb4 b.1 b.2.2 ws (k-b.2.1)=false at old
   rw[old] at ok;cases ok
def popTiny (t:Nat) : Nat→Nat:=
 Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0)
  (fun _ f x=>if x == 0 then 0 else Nat.succ (f (x &&& (x-1)))) t
def cellUnpack (R : Nat) (m : Nat) : Nat→Nat→Nat:=
  Nat.rec (motive:=fun _=>Nat→Nat→Nat) (fun _ _=>0)
   (fun _ f a x=>if a == 0 then 0 else
      M7 (Nat.land a (Nat.sub a 1)) fun z=>
      Nat.add (Nat.mul (Nat.sub a z) (Nat.land R x)) (f z (Nat.shiftRight x 1))) m
def flatLane (UG R blocks : Nat) (count : Nat) : Nat→Nat:=
  Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0)
   (fun _ f word=>
      M7 (word % 4+2) fun u=>
      M7 ((word >>> 2)%8+2) fun k=>
      M7 ((word >>> 5) % (1 <<< (UG-1))) fun a=>
      M7 (popTiny 36 a) fun l=>
      M7 (word >>> (4+UG)) fun UE=>
      M7 (UE % (1 <<< (l*u))) fun data=>
      M7 (cellUnpack R l a
        (Nat.rec (motive:=fun _=>Nat) 0
         (fun i y=>Nat.lor y (((data >>> (l*i)) % (1 <<< l)) <<< (blocks*i))) u))
       fun q=>
        (1 + (a <<< blocks) + (q <<< (blocks*2)) + (k <<< (blocks*7))) +
          (f (UE >>> (l*u)) <<< UG)) count
def tiles (p n x : Nat) : v5:=
  let b:=p*n
  let t:=1 <<< b
  let z:=flatLane p (1 + t + t^2 + t^3 + t^4) b n x
  let h:=fun i=>(z >>> (b*i)) % t
  (h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7)
def moveList (n : Nat) : Nat→Nat→Nat→Nat
| 0,_,c=>c
| l+1,c,acc=>
  if c == 0 then acc else
  let j:=n-(l+1)
  let i:=j+c%(l+1)
  moveList n l (c/(l+1)) (if i == j then acc else acc*4096+i*64+j+1)
def prepMove (M code:Nat) : Nat→Nat→Nat→Nat
| 0,j,acc=>moveList j j code acc
| l+1,j,acc=>
 let i:=48-l
 if M.testBit i then prepMove M code l (j+1) (if i == j then acc else acc*4096+i*64+j+1)
 else prepMove M code l j acc
def UU (M c:Nat):=prepMove M c 49 0 0
lemma era (c : Nat) {M M' T T' k : Nat} {A A' : List Nat}
    (h : Ae T' M' A' k)
    (e : vhv (UU M c) M M' T T' A A' = true:=by decide +kernel) :
    Ae T M A k:=vm _ h e
def Ux (F w : Nat) : Nat:=
 if (B F).contains w then w ||| (1 <<< (36+(B F).idxOf w)) else w
abbrev Uw (a F : Nat):=(B a).map (Ux F)
abbrev Uv (a : Nat):=U c9 (B a) 15 (B a)
lemma Uu (a F d : Nat) (L:List va0)
 (hs:∀b∈L, Ae b.2.1 b.1 (Uw a F) b.2.2)
 (st:c9&&&vep d=c9:=by decide +kernel)
 (eq:(B a).all (fun w=>Ux F (w&&&c9)&&&c9==w&&&c9)=true:=by decide +kernel)
 (im:(l7 c9 (B a)).image (Ux F)=(Uw a F).toFinset:=by decide +kernel)
 (cover:vcm d 15 (Uw a F) L=true:=by decide +kernel) : Uv a:=
 vy a d 15 _ _ st eq im (vx cover hs)
abbrev US {α : Type} (xs : List α) (p : α→Bool) (i:Nat):=
 (xs.drop i).all p=true
lemma UT {α:Type} {xs:List α} {p:α→Bool} {i:Nat} (n:Nat)
 (e:US xs p (i+n))
 (c:((xs.drop i).take n).all p=true:=by decide +kernel) : US xs p i:=by
 unfold US at *
 rw [←List.take_append_drop n (xs.drop i),List.all_append,c,List.drop_drop,e];rfl
def hy : Nat→(Nat→List J→Bool)→Nat→Nat→Nat→Nat→Nat→Nat→Bool→Nat→Nat→List J→Bool
| 0,key,M,T,ng,b,g,k,nb,ls,z,ws=>vq key M T ng b g k nb ls z ws
| d+1,key,M,T,ng,b,g,k,nb,ls,z,ws=>
  if k < 3 then vq key M T ng b g k nb ls z ws
  else u8 T ws || (u9 M b g (k-1) (nb,⟨ls,z,ws⟩)).any
    (fun p=>hy d key M T ng b g (k-1) p.1 p.2.ls p.2.pz p.2.ws)
lemma soundZ (depth : Nat) {key : Nat→List J→Bool} {M UC:ℕ} {avM_fn:ℕ->ad ℕ} {UF:W (ℕ×ℕ)} {UA:W (ℕ×ℕ)}
  (safe : vhu M UC key)
  (z:UC≠0) (y:UC≠M)
  (hp:∀pq∈UF,M.testBit pq.1=true/\UC.testBit pq.1=true /\
            M.testBit pq.2=true/\UC.testBit pq.2=false)
  (t:∀p∈UA,p.1&&&M=p.1/\UC&&&p.1≠0/\UC&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (UC&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀(k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀w∈ws,d9 M UF UA w)->
   q5 avM_fn UA k nb.toNat pz ws->
   n4 (e8 M) (g2 M) UC nb.toNat ls zs (ws.map J.tt).toFinset->
   zs.length<=k->
   hy depth key M UC (M^^^UC) (2^UF.length - 1) (f8 UA.length) k nb ls pz ws=true:=by
 induction depth with
 | zero=>exact vb6 safe z y hp t
 | succ dep ih=>
  intro k nb ls pz zs ws e m j d f
  by_cases high : k < 3
  · rw [hy, if_pos high]
    exact vb6 safe z y hp t k nb ls pz zs ws e m j d f
  obtain ⟨l,rfl⟩ : ∃l, k=l+3:=⟨k-3,by omega⟩
  have ih2:=ih (l+2)
  rw [hy, if_neg high]
  change (u8 UC ws || (u9 M (2^UF.length-1) (f8 UA.length) (l+2) (nb,⟨ls,pz,ws⟩)).any
     (fun w=>hy dep key M UC (M^^^UC) (2^UF.length-1) (f8 UA.length) (l+2) w.1 w.2.ls w.2.pz w.2.ws)) = true
  rw[af]
  by_cases hg:ws.map J.tt=[UC]
  . left;simp[Fk,hg]
  . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=bE hp t e m j d f hg;unfold u9;simp only[w6]
    by_cases r:(!nb||beq ws.length (l+4))=true
    . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (d4 false ws) (2^UF.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,vz,bz];exact ⟨c,v,ih2 false c.ls c.pz zs' c.ws hnc q h g hle'⟩
    . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,vz,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
      . left;exact ⟨c,v,ih2 true c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . right;exact ⟨c,z1,ih2 false c.ls c.pz zs' c.ws hnc q h g hle'⟩
lemma nextZ (dep : Nat) (key : Nat→List J→Bool) (M T ng UE UB k : Nat) (L : List (Bool×g7))
    (nr : L.all (fun p=>!u8 T p.2.ws) = true)
    (nc : (L.flatMap (u9 M UE UB (k+2))).all
      (fun p=>!hy dep key M T ng UE UB (k+2) p.1 p.2.ls p.2.pz p.2.ws) = true) :
    L.all (fun p=>!hy (dep+1) key M T ng UE UB (k+3) p.1 p.2.ls p.2.pz p.2.ws) = true:=by
  apply List.all_eq_true.mpr
  intro p hp
  rw [hy, if_neg (by omega)]
  have zz:=List.all_eq_true.mp nr p hp
  simp only [Bool.not_eq_true'] at zz ⊢
  rw [zz, Bool.false_or]
  cases hh : (u9 M UE UB (k+2) p).any
    (fun q=>hy dep key M T ng UE UB (k+2) q.1 q.2.ls q.2.pz q.2.ws)
  · exact hh
  · obtain ⟨q,hq,v⟩:=List.any_eq_true.mp hh
    have t:=List.all_eq_true.mp nc q (List.mem_flatMap.mpr ⟨p,hp,hq⟩)
    simp [v] at t
lemma beginZ (dep : Nat) (key : Nat→List J→Bool) (M T ng UE UB k : Nat) (L : List g7)
    (nr : L.all (fun s=>!u8 T s.ws) = true)
    (nc : (L.flatMap (fun s=>u9 M UE UB (k+2) (true,s))).all
      (fun p=>!hy dep key M T ng UE UB (k+2) p.1 p.2.ls p.2.pz p.2.ws) = true) :
    L.all (fun s=>!hy (dep+1) key M T ng UE UB (k+3) true s.ls s.pz s.ws) = true:=by
  have h:=nextZ dep key M T ng UE UB k (L.map (fun s=>(true,s)))
    (by simpa only [List.all_map,Function.comp_def] using nr)
    (by simpa only [List.flatMap_map,Function.comp_def] using nc)
  simpa only [List.all_map,Function.comp_def] using h
abbrev UQ (p n c:Nat):=(List.range n).map (fun i=>ve2 p i (tiles p n c))
abbrev UR (p n c:Nat):=Vec.choose (p-1) (UQ p n c)
abbrev ruleQ (M T p n c:Nat):Prop:=
  12≤p-1∧(UQ p n c).all (Vec.fits (p-1))=true∧(UQ p n c).all (vaf M T)=true
theorem bigZ (dep:Nat) {Q M d g j f h K : Nat} {e : List (Nat×Nat)} {A : List Nat}
    (p n c:Nat)
    (ok : ruleQ M d p n c) (data : vbp Q M d g j f h K e = true)
    (deps :∀p∈e, Ae Q p.1 A (p.2 - 1))
    (test : (u7 j f h K [] M (l6 M d e A)).all
      (fun s=>!hy dep (UR p n c) M d g j f K true s.ls s.pz s.ws) = true) :
    Ae Q M A K:=by
  apply vja
  apply vfq (ve9 (A:=A) data) deps
    (fun ng UE UB=>hy dep (UR p n c) M d ng UE UB K true) ?_ test
  intro hn hf hL ls pz zs ws nd wd q tr le
  exact soundZ dep (batchOk ok.1 ok.2.1 ok.2.2) hn hf (Y5 M d (List.range i7))
    hL K true ls pz zs ws nd wd q tr le
lemma Us {M T K : Nat} {A : List Nat} (L : List (Nat×Nat))
    (deps :∀l∈L, Ae T l.1 A (l.2-1))
    (ok : vbp T M T (M^^^T) (vb3 M T) (f8 L.length) (l4 K L) K L = true:=by decide +kernel)
    (test : (u7 (vb3 M T) (f8 L.length) (l4 K L) K [] M (l6 M T L A)).all
      (fun s=>!k8 M T (M^^^T) (vb3 M T) (f8 L.length) K true s.ls s.pz s.ws) = true:=by decide +kernel) :
    Ae T M A K:=vn L ok deps test
lemma Ut {M T K : Nat} {A : List Nat} (L : List (Nat×Nat))
    (deps :∀l∈L, Ae T l.1 A (l.2-1))
    (p n c : Nat)
    (ok : vbp T M T (M^^^T) (vb3 M T) (f8 L.length) (l4 K L) K L = true:=by decide +kernel)
    (rule : ruleQ M T p n c:=by decide +kernel)
    (test : (u7 (vb3 M T) (f8 L.length) (l4 K L) K [] M (l6 M T L A)).all
      (fun s=>!vq (UR p n c) M T (M^^^T) (vb3 M T)
              (f8 L.length) K true s.ls s.pz s.ws) = true:=by decide +kernel) :
    Ae T M A K:=bigZ 0 p n c rule ok deps test
abbrev Aj:List Nat:=[519,1080,2496,4169,8338,16676]
abbrev Al:List Nat:=[4103,8248,16832,36352,66121,132242,264484]
abbrev An:List Nat:=[67,140,304,533,1066]
abbrev Ao:List Nat:=[4111,8432,20224,33041,66082,132164,264328]
abbrev Ar:List Nat:=[71,184,265,530,1060]
abbrev As:List Nat:=[65551,131312,265984,585728,1052945,2105890,4211780,8423560]
abbrev Au:List Nat:=[259,524,1072,2240,4181,8362]
abbrev Ax:List Nat:=[19,44,69,138]
abbrev AO:List Nat:=[32775,65592,131520,265728,552960,1053257,2106514,4213028]
abbrev AR:List Nat:=[271,752,1041,2082,4164,8328]
abbrev Cf:List Nat:=[1048591,2097392,4198144,8450048,17760256,33624337,67248674,134497348,268994696]
abbrev Cz:List Nat:=[9,18,36,71]
abbrev C3:List Nat:=[15,17,34,68]
abbrev DR:List Nat:=[1027,2060,4144,8384,17152,33109,66218]
abbrev DS:List Nat:=[1048607,2098144,4226048,9404416,16811041,33622082,67244164,134488328,268976656]
abbrev EQ:List Nat:=[31,33,66,132,264]
abbrev ER:List Nat:=[33554463,67109856,134249472,269451264,569376768,1074824225,2149648450,4299296900,8598593800,17197187600]
abbrev Gp:List Nat:=[32799,66528,162816,263201,526402,1052804,2105608,4211216]
abbrev Ai:Nat:=1048575
abbrev Am:Nat:=33554431
abbrev At:Nat:=1040327
abbrev Av:Nat:=1012223
abbrev Ay:Nat:=1031743
abbrev AE:Nat:=1044472
abbrev AI:Nat:=0x144db4
abbrev AJ:Nat:=16777215
abbrev AK:Nat:=0x7b16344
abbrev AL:Nat:=0x5979190
abbrev AP:Nat:=0x51418c
abbrev AQ:Nat:=68719476735
abbrev AY:Nat:=1015534
abbrev AZ:Nat:=32968703
abbrev Bd:Nat:=0x471ab2
abbrev Bj:Nat:=0x77ecfd8
abbrev Bk:Nat:=33423119
abbrev Bo:Nat:=0x72d9a75
abbrev Bp:Nat:=0xd53838
abbrev Bq:Nat:=0x303b10d
abbrev Br:Nat:=0x2ef630b
abbrev Bw:Nat:=0x33643d6
abbrev Bx:Nat:=0x1fbca50
abbrev By:Nat:=0x2bc72ed
abbrev Bz:Nat:=0x32becaeb3b0
abbrev BA:Nat:=1073741823
abbrev BG:Nat:=0x564cb4e
abbrev BH:Nat:=0xcafaa797a1
abbrev BJ:Nat:=31448541
abbrev BK:Nat:=29342651
abbrev BQ:Nat:=0x38f7afd70d5
abbrev BR:Nat:=25130871
abbrev BS:Nat:=33488880
abbrev BT:Nat:=32501486
abbrev BZ:Nat:=0x6bdc777
abbrev B6:Nat:=0xd53835
abbrev B7:Nat:=31183069
abbrev Cg:Nat:=0x5f2e81d
abbrev Ch:Nat:=0x4d6782d
abbrev Ci:Nat:=0x51399e9
abbrev Cj:Nat:=0x4c258ed
abbrev Ck:Nat:=0x3cf3d8
abbrev Cl:Nat:=0x658669a
abbrev Cm:Nat:=33288447
abbrev Co:Nat:=0x1308fa9
abbrev Cp:Nat:=0x19618e5
abbrev Cq:Nat:=0x7f89b4e
abbrev Cr:Nat:=11569713210
abbrev Cs:Nat:=0x4b2d61870170
abbrev CA:Nat:=0x72377c6
abbrev CB:Nat:=0xcbf2181574
abbrev CC:Nat:=0x4ca90dd0b88
abbrev CD:Nat:=0x2611f52
abbrev CE:Nat:=0x1d3028f
abbrev CF:Nat:=0x205ebf4
abbrev CQ:Nat:=0x4c3d086fd68
abbrev CR:Nat:=0x4c1e1fde2f2
abbrev CS:Nat:=0x53108f3b2e3
abbrev CT:Nat:=0x5256f9ed282
abbrev C4:Nat:=0x15629fc1c01
abbrev C5:Nat:=0x195f54f2f42
abbrev C6:Nat:=0x43e6addf781
abbrev C7:Nat:=0x3f6e7564b51
abbrev C8:Nat:=0x503982bbe42
abbrev Da:Nat:=0x4389e34a155
abbrev Db:Nat:=0x3349fbcfbe6
abbrev Dp:Nat:=0x487e2f756c3
abbrev Dq:Nat:=0x552da868f86
abbrev Dr:Nat:=0x3f7dec6e194
abbrev ES:Nat:=0x666d3ca49061cc81374c0
abbrev Gq:Nat:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
lemma Uq {T M' T':Nat} {A A': List Nat} {x:Nat×Nat} {l:List (Nat×Nat)}
 (c:Nat) (h:Ae T' M' A' (x.2-1)) (r:∀p∈l, Ae T p.1 A (p.2-1))
 (ok: vhv (UU x.1 c) x.1 M' T T' A A'=true:=by decide +kernel) :
 ∀p∈x::l, Ae T p.1 A (p.2-1):=I (era c h ok) r
lemma Ur {M' T':Nat} {A A': List Nat} {x:va0} {l:List va0}
 (c:Nat) (h:Ae T' M' A' x.2.2) (r:∀p∈l, Ae p.2.1 p.1 A p.2.2)
 (ok:vhv (UU x.1 c) x.1 M' x.2.1 T' A A'=true:=by decide +kernel) :
 ∀p∈x::l, Ae p.2.1 p.1 A p.2.2:=I (era c h ok) r
abbrev DN(x:Nat):=Ae x 63 [5,10,19]
abbrev Fz(x:Nat):=Ae x 511 Ax
abbrev FY(x:Nat):=Ae x 4095 Ar
abbrev GA(x:Nat):=Ae x 255 Cz
abbrev GS(x:Nat):=Ae x 4095 An
abbrev GT(x:Nat):=Ae x 65535 Aj
abbrev GU(x:Nat):=Ae x 1023 [17,34,68,136,271]
abbrev GV(x:Nat):=Ae x 32767 AR
abbrev Hb(x:Nat):=Ae x 32767 Au
abbrev Hi(x:Nat):=Ae x Ai Ao
abbrev Hk(x:Nat):=Ae x Ai Al
abbrev HD(x:Nat):=Ae x Am As
abbrev HE(x:Nat):=Ae x AJ AO
abbrev HJ(x:Nat):=Ae x BA Cf
-- Adapted from grayboywilliams PR 181483 and bose317 PR 182864.
lemma Bl:Ae 6 15 [3,5] 3:=Us [] a4
lemma BB:DN 49 3:=Us [] a4
lemma CU:Ae 6 15 [3,5,10] 3:=Us [] a4
lemma Ap:Fz 7 3:=Us [] a4
lemma A6:Ae 9 15 [3,5] 3:=Us [] a4
lemma B8:Ae 28 63 [7,9,18] 4:=Us [] a4
lemma Bs:DN 20 4:=Us [] a4
lemma CG:DN 35 4:=Us [] a4
lemma BL:DN 33 4:=Us [] a4
lemma CH:Ae 43 63 [7,9,18] 4:=Us [] a4
lemma Gr:Fz 193 4:=Us [] a4
lemma Gs:Ae 24 63 [5,10,19,44] 4:=Us [] a4
lemma BU:DN 29 4:=Us [] a4
lemma Aq:DN 57 4:=Us [] a4
lemma Gt:FY 543 4:=Us [] a4
lemma B9:FY 15 4:=Us [] a4
lemma Gu:Fz 321 4:=Us [] a4
lemma Bb:Fz 504 4:=Us [] a4
lemma Ij:GA 194 4:=Us [] a4
lemma Gv:GA 195 4:=Us [] a4
lemma CV:Fz 462 4:=Us [] a4
lemma Be:FY 53 4:=Us [] a4
lemma Dc:GS 47 4:=Us [] a4
lemma ET:GA 129 5:=Us [] a4
lemma EU:Fz 327 5:=Us [] a4
lemma Bt:Fz 201 5:=Us [] a4
lemma EV:Ae 123 255 C3 5:=Us [] a4
lemma BV:Fz 102 5:=Us [] a4
lemma EW:Fz 113 5:=Us [] a4
lemma Dd:Fz 118 5:=Us [] a4
lemma Ds:Fz 433 5:=Us [] a4
lemma Gw:Fz 404 5:=Us [] a4
lemma EX:Fz 281 5:=Us [] a4
lemma De:Fz 401 5:=Us [(467,5)] (Uq 150 Aq a4)
lemma Df:Ae 201 255 C3 5:=Us [] a4
lemma Gx:Ae 133 255 C3 5:=Us [] a4
lemma EY:Fz 437 5:=Us [] a4
lemma AU:Fz 313 5:=Us [(492,4)] (Uq 61 BB a4)
lemma EZ:GS 4068 5:=Us [(3791,5)] (Uq 60553 Bb a4)
lemma Ik:GA 88 5:=Us [] a4
lemma Gy:GA 90 5:=Us [] a4
lemma DT:GA 175 5:=Us [] a4
lemma Il:Fz 94 5:=Us [] a4
lemma Dt:GA 147 5:=Us [] a4
lemma Gz:GA 213 5:=Us [(219,5)] (Uq 0 Aq a4)
lemma CI:Fz 491 5:=Us [] a4
lemma Im:Fz 249 5:=Us [] a4
lemma Du:Fz 298 5:=Us [] a4
lemma Io:Fz 265 5:=Us [] a4
lemma Ct:GT 282 5:=Us [(46619,4)] (Uq 63516 Ap a4)
lemma AG:Fz 90 6:=Us [(337,4)] (Uq 0 Bl a4)
lemma AF:GS 117 6:=Us [] a4
lemma AV:Fz 212 6:=Us [(467,5)] (Uq 0 B8 a4)
lemma A7:Fz 391 6:=Us [(373,5)] (Uq 0 CG a4)
lemma DU:Ae 92 511 [21,42,67,140,304] 6:=Us [(202,4),(337,4)] (Uq 0 CU (Uq 0 CU a4))
lemma DA:GS 116 6:=Us [] a4
lemma CJ:GS 100 6:=Us [] a4
lemma Az:Fz 355 6:=Us [] a4
lemma CW:GS 390 6:=Us [] a4
lemma GB:GS 325 6:=Us [] a4
lemma AB:FY 555 6:=Us [] a4
lemma Cn:GS 1179 6:=Us [] a4
lemma AS:GT 335 6:=Us [(46619,4),(54829,4),(60294,4)] (Uq 0 Ap (Uq 0 Ap (Uq 60553 Ap a4)))
lemma Bu:Fz 361 6:=Us [] a4
lemma Ir:Ae 786 1023 EQ 6:=Us [(891,6)] (Uq 1681 Df a4)
lemma E8:GS 2456 6:=Us [(4028,6)] (Uq 3044 AU a4)
lemma Is:FY 2250 6:=Us [(3496,4),(3654,4),(2883,4)] (Uq 150 BB (Uq 150 BB (Uq 61 BB a4)))
lemma It:GS 1242 6:=Us [] a4
lemma GC:FY 1108 6:=Us [] a4
lemma Iu:GS 2213 6:=Us [] a4
lemma Iv:GS 2221 6:=Us [] a4
lemma CX:GS 3926 6:=Us [(2757,5)] (Uq 31 Aq a4)
lemma E9:GU 850 6:=Us [] a4
lemma Iw:FY 226 6:=Us [(3830,6)] (Uq 36297 Bt a4)
lemma Fu:GS 3598 6:=Us [(3029,5),(3562,5),(3791,5)] (Uq 0 Ij (Uq 0 Gv (Uq 0 CV a4)))
lemma Ix:GS 3886 6:=Us [] a4
lemma Iy:GS 3723 6:=Us [(3029,6)] (Uq 4376 Df a4)
lemma GE:FY 1269 6:=Us [(3035,6)] (Uq 36297 Bt a4)
lemma IC:FY 1820 6:=Us [(3565,6)] (Uq 60553 Bt a4)
lemma AA:GT 428 6:=Us [(65016,5),(54829,4),(60294,4)] (Uq 0 Be (Uq 63516 Ap (Uq 63516 Ap a4)))
lemma Cu:GT 431 6:=Us [] a4
lemma DB:GT 245 6:=Us [] a4
lemma AW:GT 236 6:=Us [(54829,4),(48344,4)] (Uq 63516 Ap (Uq 3044 Ap a4))
lemma ID:FY 739 6:=Us [] a4
lemma DV:GS 2278 6:=Us [] a4
lemma GF:GS 3268 6:=Us [(3791,6)] (Uq 3044 Ds a4)
lemma IE:FY 3349 6:=Us [] a4
lemma IF:GS 3411 6:=Us [(3955,6)] (Uq 96851 CI a4)
lemma IG:GU 537 6:=Us [] a4
lemma IH:FY 3882 6:=Us [(3035,6)] (Uq 84763 AU a4)
lemma II:Ae 909 1023 EQ 6:=Us [] a4
lemma IJ:GS 3230 6:=Us [] a4
lemma IK:GS 3215 6:=Us [] a4
lemma Aw:Fz 88 7:=Us [(337,4)] (Uq 0 Bl a4)
lemma GG:GS 1604 7:=Us [(3791,7)] (Uq 0 AV a4)
lemma GH:FY 344 7:=Us [(3035,7)] (Uq 36297 AG a4)
lemma Bf:Fz 263 7:=Us [(373,5),(442,5)] (Uq 0 CG (Uq 0 BL a4))
lemma Ca:GS 2567 7:=Us [(3562,6),(3791,6),(2964,4)] (Uq 0 ET (Uq 0 EU (Uq 0 BB a4)))
lemma CK:FY 1809 7:=Us [(3035,6),(3565,5)] (Uq 0 Bt (Uq 0 Gr a4))
lemma Bg:Fz 241 7:=Us [(373,5),(442,5)] (Uq 0 BU (Uq 180 B8 a4))
lemma AH:GS 333 7:=Us [] a4
lemma IM:GS 847 7:=Us [(4028,7)] (Uq 96851 AG a4)
lemma DC:GS 845 7:=Us [(4028,7)] (Uq 96851 AG a4)
lemma GI:FY 391 7:=Us [(3035,7)] (Uq 96851 AG a4)
lemma IN:GV 3559 7:=Us [] a4
lemma CY:FY 810 7:=Us [(3035,6)] (Uq 60553 Bt a4)
lemma AT:FY 3013 7:=Us [(3654,5)] (Uq 61 Aq a4)
lemma DD:GS 3281 7:=Us [(3955,7)] (Uq 36297 Az a4)
lemma CL:FY 3153 7:=Us [(3035,6),(3565,6),(3830,6),(3911,6)] (Uq 0 EX (Uq 0 De (Uq 0 Gw (Uq 0 Df a4))))
lemma AC:Fz 413 7:=Us [] a4
lemma BC:GS 3828 7:=Us [(3496,5),(2897,5)] (Uq 31 Aq (Uq 31 Aq a4))
lemma BW:FY 2291 7:=Us [(2968,4),(3654,4),(3565,6)] (Uq 61 BB (Uq 150 BB (Uq 0 AU a4)))
lemma CZ:FY 2517 7:=Us [(2968,5),(3830,6)] (Uq 61 Aq (Uq 3044 AU a4))
lemma GJ:GT 20507 7:=Us [(64455,7)] (Uq AK GB a4)
lemma IP:GV 9271 7:=Us [] a4
lemma GK:GV 10339 7:=Us [] a4
lemma Fw:GT 65160 7:=Us [] a4
lemma Fx:GT 939 7:=Us [(57197,7)] (Uq Bw AB a4)
lemma CM:FY 3819 7:=Us [(3397,5),(2968,5)] (Uq 150 Aq (Uq 150 Aq a4))
lemma Cb:GS 2934 7:=Us [(3791,7)] (Uq 3044 Bu a4)
lemma DW:FY 2892 7:=Us [(3565,7)] (Uq 3044 Bu a4)
lemma GM:GS 2798 7:=Us [(3955,7)] (Uq 84763 Az a4)
lemma IQ:FY 2916 7:=Us [(3565,7)] (Uq 84763 Az a4)
lemma BM:GS 3940 7:=Us [(2757,5),(2964,5)] (Uq 31 Aq (Uq 0 Aq a4))
lemma GN:GT 65122 7:=Us [] a4
lemma IR:Hb 30233 7:=Us [(30527,7)] (Uq 665306 CX a4)
lemma C0:GS 3739 7:=Us [(3029,6),(3791,6),(3426,4)] (Uq 0 Gz (Uq 0 CI (Uq 0 BB a4)))
lemma DE:FY 3510 7:=Us [(3035,7)] (Uq 24195 Az a4)
lemma GO:GS 2339 7:=Us [(3955,7)] (Uq 84763 A7 a4)
lemma Dh:GS 1447 7:=Us [(3791,6),(4028,6)] (Uq 63516 Il (Uq 60553 Dd a4))
lemma Fy:GS 811 7:=Us [(4028,7)] (Uq 3044 AG a4)
lemma CN:GS 2712 7:=Us [(4028,7)] (Uq 3044 Bu a4)
lemma IT:Hb 6258 7:=Us [] a4
lemma IU:Hb 2235 7:=Us [(31695,7)] (Uq Ch AF a4)
lemma GP:GV 1214 7:=Us [(24439,7)] (Uq 0x13ab2e8 AB a4)
lemma IV:GV 1131 7:=Us [(24439,7)] (Uq Co AB a4)
lemma IW:GT 4268 7:=Us [] a4
lemma GQ:GT 4520 7:=Us [(65016,7)] (Uq CA AB a4)
lemma IX:GV 10305 7:=Us [(24439,7)] (Uq By CJ a4)
lemma IY:FY 3154 7:=Us [(3830,7)] (Uq 36297 Az a4)
lemma GR:GT 65352 7:=Us [(46619,5),(54829,5),(60294,5)] (Uq 60553 Bb (Uq 60553 Bb (Uq 0 Bb a4)))
lemma IZ:FY 1908 7:=Us [(3035,7)] (Uq 60553 AV a4)
lemma I9:FY 1921 7:=Us [(3035,7)] (Uq 3044 AV a4)
lemma Ja:FY 1926 7:=Us [(3035,7)] (Uq 63516 AV a4)
lemma DF:Hi 3350 7:=Us [(784247,7)] (Uq 0x19db0dd9725 AW a4)
lemma GW:Hk 994 7:=Us [(Av,7)] (Uq 0x90fbffb2e0 AA a4)
lemma DX:Hk 2772 7:=Us [(At,7)] (Uq 0x6c42dddc0 AW a4)
lemma GX:Hk 1390 7:=Us [(Ay,7)] (Uq CC AW a4)
lemma GY:Hk 1516 7:=Us [(Av,7)] (Uq 0x19ea85e06e8 AS a4)
lemma Jd:Hi 3512 7:=Us [(916411,7)] (Uq 0x196ecbf9e25 AS a4)
lemma DY:FY 2575 8:=Us [(3565,8)] (Uq 0 Bf a4)
lemma GZ:GS 2103 8:=Us [(3791,8)] (Uq 0 Bf a4)
lemma BX:GS 2599 8:=Us [(3955,7),(3274,5),(3496,5)] (Uq 60553 A7 (Uq 0 BL (Uq 31 BL a4)))
lemma Je:FY 2591 8:=Us [(3565,8)] (Uq 0 Bf a4)
lemma G0:GS 2071 8:=Us [(3791,8)] (Uq 0 Bf a4)
lemma DZ:GS 2083 8:=Us [(3955,8)] (Uq 60553 Bf a4)
lemma Bv:GS 1636 8:=Us [(3791,7),(3955,7),(4028,6)] (Uq 0 AV (Uq 60553 AV (Uq 0 Bt a4)))
lemma Jf:Ae 412 4095 [85,170,259,524,1072,2240] 8:=Us [(2434,4),(773,4),(778,4),(1297,4),(1855,7),(3023,7)] (Uq 0 CU (Uq 0 CU (Uq 0 CU (Uq 0 CU (Uq 0 DU (Uq 3097 DU a4))))))
lemma Jg:Hb 412 8:=Us [(4095,9)] (Uq 0 Jf a4)
lemma Jh:Ae 920 4095 [73,146,292,519,1080,2496] 8:=Us [(1554,4),(2885,5),(1581,5),(3803,7),(4022,7)] (Uq 0 CU (Uq 0 Gs (Uq 31 Gs (Uq 3097 DU (Uq 182592 DU a4)))))
lemma Cv:GT 920 8:=Us [(4095,9)] (Uq 0 Jh a4)
lemma Ji:GS 1925 8:=Us [(4028,8)] (Uq 0 Bg a4)
lemma G1:GS 1924 8:=Us [(4028,8)] (Uq 0 Bg a4)
lemma FA:FY 1987 8:=Us [(3565,8)] (Uq 0 Bg a4)
lemma BN:FY 910 8:=Us [(3830,7),(2968,5)] (Uq 96851 AG (Uq 150 BU a4))
lemma Bc:GS 3853 8:=Us [(2897,5),(2964,5),(3496,5)] (Uq 0 Aq (Uq 0 Aq (Uq 0 Aq a4)))
lemma Cw:GS 2829 8:=Us [(4028,7),(3274,5),(2897,5)] (Uq 0 Az (Uq 31 BL (Uq 0 Aq a4)))
lemma G2:Hb 2582 8:=Us [(32243,7),(31695,7),(32508,7)] (Uq AI CJ (Uq 0 CW (Uq 0 GB a4)))
lemma DG:FY 1683 8:=Us [(3565,8)] (Uq 63516 Aw a4)
lemma Ec:GT 20619 8:=Us [(64455,8)] (Uq AK AH a4)
lemma FB:GV 10323 8:=Us [(28603,8)] (Uq By AH a4)
lemma DH:GT 9555 8:=Us [(48859,7),(57197,7),(60848,6)] (Uq 0 Cn (Uq 665306 DA (Uq 3044 BV a4)))
lemma BD:GT 2207 8:=Us [(61366,7)] (Uq AI AF a4)
lemma DI:GT 9335 8:=Us [(64455,7),(48344,6)] (Uq B6 AF (Uq 63516 BV a4))
lemma Di:GS 996 8:=Us [(2757,5),(2897,5),(3651,5),(2964,5)] (Uq 31 BU (Uq 180 B8 (Uq 150 Bs (Uq 0 BU a4))))
lemma Bm:FY 2516 8:=Us [(2968,5),(3397,5)] (Uq 61 Aq (Uq 61 Aq a4))
lemma FC:GS 902 8:=Us [(3955,8)] (Uq 3044 Aw a4)
lemma BO:FY 2467 8:=Us [(2626,4),(3035,7),(3565,7)] (Uq 0 A6 (Uq 0 Az (Uq 0 Bu a4)))
lemma FD:GV 9287 8:=Us [(30685,8)] (Uq AK AH a4)
lemma AM:GS 423 8:=Us [] a4
lemma Jj:GS 1413 8:=Us [(3955,8)] (Uq 63516 Aw a4)
lemma FE:FY 1163 8:=Us [(3830,8)] (Uq 63516 Aw a4)
lemma Jk:GS 1281 8:=Us [(3955,8)] (Uq 63516 Aw a4)
lemma BE:GS 2471 8:=Us [(3791,7),(3955,7),(4028,6)] (Uq 36297 A7 (Uq 84763 A7 (Uq 0 AU a4)))
lemma FF:GT 3333 8:=Us [(57197,8)] (Uq Ci AH a4)
lemma Ha:GS 1862 8:=Us [(3955,8)] (Uq 60553 Bg a4)
lemma FG:FY 1986 8:=Us [(3035,8)] (Uq 60553 Bg a4)
lemma CO:GT 8673 8:=Us [(64455,7),(65016,7)] (Uq 0x5979208 AF (Uq Bj AF a4))
lemma Hc:GT 18092 8:=Us [(48859,7),(61366,7),(64455,7)] (Uq AI CW (Uq 0 It (Uq 0 GC a4)))
lemma FH:GT 17084 8:=Us [(48859,7),(61366,7)] (Uq 0x4ff1935 DA (Uq 665306 Cn a4))
lemma Jl:GT 17141 8:=Us [(48859,7),(61366,7),(64455,7)] (Uq Bp AB (Uq 665306 Cn (Uq BZ Cn a4)))
lemma Jm:Hk 275836 8:=Us [(784091,8)] (Uq 0x4e0cf6708d GK a4)
lemma Jn:GT 20760 8:=Us [(65016,8)] (Uq 0x4cc51fb CY a4)
lemma Hd:Hb 28369 8:=Us [(30527,8)] (Uq AI DD a4)
lemma Jo:Hb 29972 8:=Us [(30527,8)] (Uq Bp AT a4)
lemma Eg:Hb 32100 8:=Us [(30527,8)] (Uq 0 BM a4)
lemma Jp:GT 64266 8:=Us [(48859,8)] (Uq AI BM a4)
lemma He:GT 64074 8:=Us [(57197,8)] (Uq Bp AT a4)
lemma Hf:Hb 29742 8:=Us [(24405,7),(30527,7),(31695,7),(32508,7)] (Uq 413370 Ir (Uq 0 Ix (Uq 0 Fu (Uq 0 Iy a4))))
lemma Hg:GT 62565 8:=Us [(57197,8)] (Uq 0 C0 a4)
lemma Jq:GT 24842 8:=Us [(63039,7),(65016,7),(60294,6)] (Uq AK CW (Uq BZ CW (Uq 0 Bt a4)))
lemma Jt:Hb 25662 8:=Us [(31695,8)] (Uq 0x4cc7f37 Ca a4)
lemma FI:GT 10663 8:=Us [(57197,7)] (Uq Ch AF a4)
lemma Ju:Hb 22088 8:=Us [(31695,8)] (Uq 0 CN a4)
lemma Jv:Hb 22136 8:=Us [(31695,8)] (Uq 0 CN a4)
lemma Jw:GT 56528 8:=Us [(65016,8)] (Uq Cp BC a4)
lemma Jx:Hb 30436 8:=Us [(32508,8)] (Uq Bp CM a4)
lemma DJ:GT 29940 8:=Us [(64455,7),(61366,7),(46619,6),(56680,6)] (Uq 0 IC (Uq Bp GE (Uq 24195 EW (Uq 36297 Dd a4))))
lemma Hh:GT 21630 8:=Us [(64455,8)] (Uq Bo CY a4)
lemma FJ:GT 30453 8:=Us [(60294,6),(56680,6),(46619,6)] (Uq 36297 Dd (Uq 36297 Dd (Uq 0 Im a4)))
lemma Jy:GT 26293 8:=Us [(41474,4)] (Uq 0 Bl a4)
lemma Jz:Ae 8635 262143 DR 8:=Us [(244991,8)] (Uq 0 IU a4)
lemma AX:Hk 3431 8:=Us [(Av,7),(Ay,7),(At,7),(AE,7),(899629,5),(965686,5),(775875,5),(908101,5)] (Uq C5 AS (Uq CR AS (Uq 0 Cu (Uq 0 AA (Uq Bq B9 (Uq Ck Dc (Uq Cq Be (Uq 0 Dc a4))))))))
lemma JA:Hk 68958 8:=Us [(Av,8)] (Uq Dp Fx a4)
lemma JB:Hk 1967 8:=Us [(Av,7),(Ay,7),(At,7),(AE,7),(965686,5),(908101,5)] (Uq 0 Cu (Uq C5 Cu (Uq CR Cu (Uq 0 DB (Uq AL Be (Uq AL Be a4))))))
lemma Bh:Hk 1895 8:=Us [(Av,7),(At,7),(AE,7),(741571,4),(891397,4),(957446,4)] (Uq C5 AS (Uq C5 Cu (Uq 0 AW (Uq 0 Ap (Uq 0 Ap (Uq 36297 Ap a4))))))
lemma JC:Hb 3987 8:=Us [(32508,8)] (Uq Cq CK a4)
lemma JD:GT 8030 8:=Us [(54829,6),(47811,6),(60848,6)] (Uq 0 Dd (Uq 0 Dd (Uq 36297 Bt a4)))
lemma Hj:GS 2744 8:=Us [(4028,8)] (Uq 60553 AC a4)
lemma JF:GT 61770 8:=Us [(57197,7),(61366,7),(64455,7),(46619,6),(56680,5)] (Uq 0x5096e6b Fu (Uq Bp Is (Uq 0 IH (Uq 84763 AU (Uq 60553 CV a4)))))
lemma JG:GT 55306 8:=Us [(48859,8)] (Uq Bw CL a4)
lemma JK:GT 14967 9:=Us [(65016,9)] (Uq 0 BN a4)
lemma JL:GT 14963 9:=Us [(65016,9)] (Uq 0 BN a4)
lemma FK:GT 6771 9:=Ut [(61366,8),(48344,6),(56680,6)] (Uq 0 AH (Uq 0 BV (Uq 0 BV a4))) 17 7 0x2153782302182aafb6ba660c1cc4c3914451f8b2f362490379302a0a8eb6bd1a814114c3240884863642417008fec7f7
lemma JM:GT 6715 9:=Us [(48859,8),(57197,8),(61366,8),(65016,8)] (Uq 0 IM (Uq 0 DC (Uq 0 AH (Uq 0 GI a4))))
lemma JN:GV 3614 9:=Us [(24439,9)] (Uq 0 BN a4)
lemma JO:Hi 67903 9:=Us [(1007118,7),(775943,7),(831641,4),(912304,7)] (Uq AK AF (Uq B6 AF (Uq 0 Ap (Uq 0 AB a4))))
lemma Hl:GT 9843 9:=Ut [(48344,6),(54829,6),(57197,8)] (Uq 63516 BV (Uq 36297 Bt (Uq Bq CY a4))) 17 17 0x4d442316d62992346e92a26047acdb354f2c2a286922a480de260153cdb767d1522c5809af3666945a58260b8c5af4f452c130a962d7a87963074990f4c4c486036990f451147e13bcd892848c1d26439a2c50eb1214a1638b0c1aab0a1418b5299428316a562450a18b14a661804
lemma FL:GT 50769 9:=Us [(63039,9)] (Uq CD Bm a4)
lemma JP:GT 50827 9:=Us [(63039,9)] (Uq By Bc a4)
lemma EA:GT 63304 9:=Us [(52512,5),(51972,5),(57197,8),(48859,8)] (Uq 31 Aq (Uq 31 Aq (Uq 0 BC (Uq Bw AT a4))))
lemma EB:GT 46920 9:=Us [(51456,4),(56133,7),(48859,8)] (Uq 0 A6 (Uq 3044 Az (Uq Bw AT a4)))
lemma Hm:GT 34419 9:=Us [(38976,4),(46104,4),(57862,4),(54312,4),(64455,8),(63039,8)] (Uq 0 A6 (Uq 61 BB (Uq 150 BB (Uq 61 BB (Uq AK Ca (Uq 0 BW a4))))))
lemma Dj:GT 6173 9:=Us [(38976,4),(61366,7),(56133,7),(48344,7)] (Uq 0 Bl (Uq AI CJ (Uq 96851 AG (Uq 96851 AG a4))))
lemma AN:GS 2855 9:=Ut [(3138,4),(2964,5),(4028,7),(3955,8)] (Uq 0 A6 (Uq 0 Aq (Uq 0 Bu (Uq 63516 AC a4)))) 13 4 0x6d3285b94539944a45cc70c1ae650a31
lemma Ba:FY 3723 9:=Ut [(2369,4),(2770,5),(3496,5),(3565,7),(3035,8)] (Uq 0 A6 (Uq 0 Aq (Uq 150 Aq (Uq 96851 Az (Uq 3044 AC a4))))) 13 7 0x8c4228177a727329186a99069152247b984a9a8291cca149aa66304
lemma JQ:GT 46194 9:=Ut [(48859,8),(56680,7),(60294,5),(64455,7)] (Uq CE CZ (Uq 3044 Bu (Uq 0 Gu (Uq Cl E8 a4)))) 17 7 0x1ccb0481a9588689808808efb2eeea30c10d48f247d4285398c101b5cca0a09ae631090d
lemma DK:GT 9705 9:=Us [(42000,4),(46619,7),(64455,7)] (Uq 4 Bl (Uq 63516 AG (Uq 0x5979208 AF a4)))
lemma Hn:Hk 25958 9:=Us [(749787,7),(965686,7),(974214,7),(779992,7)] (Uq Ck CW (Uq Bq AB (Uq Bq AB (Uq AI CW a4))))
lemma JT:Hk 9702 9:=Us [(Av,9)] (Uq 0x3ff96943217 BD a4)
lemma Ho:Hk 9710 9:=Us [(749787,7),(872773,4),(965686,7),(978352,7)] (Uq AL AB (Uq 63516 Ap (Uq Bq AB (Uq 0x6955ac7 AB a4))))
lemma JU:Hk 28007 9:=Us [(784091,9)] (Uq 0x13b1cbf303 FB a4)
lemma FM:Hk 9574 9:=Us [(Av,9)] (Uq 0x226f14efc66 CO a4)
lemma JV:Hk 14252 9:=Us [(784091,9)] (Uq 0x50964d6c47 FB a4)
lemma Hp:Hb 18148 9:=Us [(32508,9)] (Uq AP BE a4)
lemma Hq:GT 36185 9:=Us [(63039,8),(64455,8),(65016,8),(61366,7),(40521,6)] (Uq Br Ca (Uq BZ Ca (Uq Co BW (Uq Ck E8 (Uq 337 DT a4)))))
lemma FN:GT 34201 9:=Us [(65016,9)] (Uq By BX a4)
lemma JW:GT 34731 9:=Us [(61366,9)] (Uq AP BE a4)
lemma EC:GT 60761 9:=Us [(37377,4),(47811,7),(54829,7),(65016,8)] (Uq 4 A6 (Uq 96851 Az (Uq 96851 Az (Uq 0 CM a4))))
lemma Cx:GT 61272 9:=Us [(63039,8),(64455,8),(65016,8)] (Uq 0x5fd14b0 AT (Uq 0x26b3c6d AT (Uq 0 CM a4)))
lemma ED:Hb 21942 9:=Us [(31695,9)] (Uq 0x7c5b605 BO a4)
lemma C1:GT 47948 9:=Us [(48859,8),(57197,8),(63039,8),(64455,8),(60848,6),(57862,5)] (Uq Bp AT (Uq 0 Cb (Uq 0 DW (Uq Bj BC (Uq 63516 De (Uq 61 Aq a4))))))
lemma JX:GT 45836 9:=Us [(57197,9)] (Uq 0x7c5b605 BO a4)
lemma JY:GT 46892 9:=Us [(57197,8),(63039,8),(64455,8),(60848,7)] (Uq 0 GM (Uq Bj BC (Uq 0 IQ (Uq 84763 Az a4))))
lemma Dk:Hb 30353 9:=Us [(31695,9)] (Uq Cq Bm a4)
lemma Hr:Hb 30102 9:=Ut [(31695,8),(32508,8),(21253,5),(27808,5)] (Uq Bq CZ (Uq Cq CZ (Uq 31 Aq (Uq 31 Aq a4)))) 16 4 0x7328488da3194047319110da3060a4
lemma CP:Hb 29803 9:=Us [(31695,8),(32243,8),(32508,8),(21777,5),(23632,5)] (Uq Bp BW (Uq 0 C0 (Uq CE CZ (Uq 0 Aq (Uq 31 Aq a4)))))
lemma FO:GT 63797 9:=Us [(48859,9)] (Uq AL Bm a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma C2:GT 61557 9:=Ut [(38409,4),(46619,6),(48344,6),(51972,4),(52512,4),(56680,6),(57197,8),(61366,7)] (Uq 0 BB (Uq 36297 AU (Uq 84763 AU (Uq 0 BB (Uq 0 BB (Uq 84763 AU (Uq Bp BW (Uq 0 Fu a4)))))))) 17 4 0x73285206b99418235cc62121ae650412d
lemma Hs:GT 26698 9:=Us [(60294,7),(48344,7),(56680,7),(63039,7)] (Uq 3044 AV (Uq 63516 AG (Uq 63516 AG (Uq AK CW a4))))
lemma JZ:GT 54454 9:=Us [(63039,8),(60294,7),(48344,7)] (Uq 0 DE (Uq 0 A7 (Uq 84763 Az a4)))
lemma FP:GT 54453 9:=Us [(48859,9)] (Uq CE BO a4)
lemma J0:Hb 25750 9:=Us [(30527,9)] (Uq AL BO a4)
lemma J1:GT 59758 9:=Us [(48859,9)] (Uq AL BO a4)
lemma FQ:GT 58542 9:=Ut [(61366,8),(63039,8),(48344,7),(56133,5)] (Uq 0 C0 (Uq Bj Cb (Uq 63516 Bu (Uq 60553 Gu a4)))) 17 4 0x1cca4061ae631120d4ca16b2412e650424d
lemma FR:GT 58541 9:=Us [(48859,9)] (Uq Bw BO a4)
lemma J2:GT 44521 9:=Us [(63039,9)] (Uq Cp Cw a4)
lemma J3:GV 21169 9:=Us [(24439,9)] (Uq Bj Cw a4)
lemma J4:GV 19089 9:=Us [(28603,9)] (Uq Cp Cw a4)
lemma EE:GV 27543 9:=Ut [(28603,8),(30685,8),(24176,6),(28940,5)] (Uq 0 CM (Uq Bx C0 (Uq 6728 Df (Uq 150 Aq a4)))) 16 4 0x9498e9c62d7328812d732a018d5318604
lemma J5:GT 25945 9:=Us [(57197,8),(63039,8),(64455,8),(65016,8)] (Uq Ci Fy (Uq Bj DC (Uq Cp AH (Uq BZ Dh a4))))
lemma FT:Hb 26257 9:=Us [(32243,9)] (Uq Bw BO a4)
lemma DL:GT 42145 9:=Us [(37377,4),(48859,8),(61366,8),(63039,8),(65016,8)] (Uq 0 A6 (Uq 0x564ca19 CL (Uq 0 CN (Uq Bo CL (Uq AK CN a4)))))
lemma J6:GT 42121 9:=Us [(48859,9)] (Uq Bw BO a4)
lemma J7:GT 50457 9:=Us [(57197,9)] (Uq Bw BO a4)
lemma J8:GT 50970 9:=Us [(63039,9)] (Uq Br Bc a4)
lemma EF:GT 53082 9:=Us [(63039,9)] (Uq Br Bc a4)
lemma J9:GV 27508 9:=Us [(30685,9)] (Uq Br Bc a4)
lemma FU:Hb 30692 9:=Us [(31695,8),(32243,8),(32508,8),(22849,5),(27010,5)] (Uq 0 BC (Uq Cj BC (Uq Bp CM (Uq 31 Aq (Uq 31 Aq a4)))))
lemma Ka:GT 21606 9:=Us [(63039,9)] (Uq Cg DG a4)
lemma FV:Hi 36286 9:=Us [(1011424,5),(784247,8),(908043,7),(962781,7)] (Uq 0 Be (Uq Dp Fx (Uq Bo AB (Uq Bo AB a4))))
lemma Ht:Hi 36280 9:=Ut [(AY,7),(879264,4),(897211,7),(945344,4),(974093,7)] (Uq 0 AA (Uq 60553 Ap (Uq Br AF (Uq 63516 Ap (Uq Br AF a4))))) 21 4 0x4ca96a51405a9c14344cc034a99cc99005a89cc0b0285544f
lemma Hu:Hk 66942 9:=Us [(Ay,9)] (Uq C6 BD a4)
lemma Hv:Hi 34494 9:=Us [(916411,9)] (Uq C6 BD a4)
lemma Hw:Hi 34523 9:=Us [(AY,7),(780144,7),(908043,7),(978384,7),(995566,5)] (Uq 0 DB (Uq CA AB (Uq Bx AF (Uq Bx AF (Uq 0 Be a4)))))
lemma FW:Hk 66940 9:=Us [(Ay,9)] (Uq 0x4c8a5ca7172 CO a4)
lemma Kb:Hk 66918 9:=Us [(Ay,9)] (Uq CS Cv a4)
lemma Kc:Hi 42686 9:=Us [(982493,9)] (Uq CT DH a4)
lemma Kd:GT 8024 9:=Ut [(37377,4),(61366,8),(65016,7)] (Uq 4 Bl (Uq Cq CK (Uq Cg GE a4))) 17 4 0x194470ad0c1ca7240246921c1d98075850a1b609
lemma Ke:GT 42851 9:=Us [(57197,9)] (Uq AP BE a4)
lemma Kf:Hk 133452 9:=Us [(Av,9)] (Uq 0x11281319461 Cv a4)
lemma Kg:Hk 393548 9:=Us [(Av,9)] (Uq CC Ec a4)
lemma Hx:Hb 18407 9:=Us [(32508,9)] (Uq AP BE a4)
lemma Hy:GT 42845 9:=Us [(48859,8),(56680,7),(60294,7),(63039,8)] (Uq Cj GM (Uq 96851 A7 (Uq 84763 Az (Uq AK C0 a4))))
lemma Kh:GT 42853 9:=Us [(63039,9)] (Uq Bx Bc a4)
lemma Ki:GT 36702 9:=Us [(47811,6),(54829,6),(60848,6),(63039,8),(64455,8),(65016,8)] (Uq 3044 AU (Uq 3044 AU (Uq 0 AU (Uq CD BW (Uq Cg BW (Uq Co BW a4))))))
lemma Hz:GV 21402 9:=Us [(24439,9)] (Uq CA Bm a4)
lemma HA:GT 34734 9:=Us [(65016,9)] (Uq Cl BX a4)
lemma FX:GT 47630 9:=Us [(40008,5),(48859,8),(54829,7),(64455,8)] (Uq 0 Aq (Uq AI BM (Uq 3044 Bu (Uq Co AT a4))))
lemma HB:GT 48449 9:=Ut [(48859,8),(65016,8),(38409,5),(59776,5)] (Uq AL AT (Uq 665715 AT (Uq 0 Aq (Uq 61 Aq a4)))) 17 4 0x1cc70601aea31500d731d0086cca9669309
lemma Kk:GT 54516 9:=Us [(48859,9)] (Uq 0 Hj a4)
lemma Kl:Hb 31030 9:=Us [(32508,9)] (Uq 0 Bc a4)
lemma Km:GT 54246 9:=Us [(48859,9)] (Uq 665306 Hj a4)
lemma HC:GT 55950 9:=Us [(57197,8),(64455,8),(46619,7),(48344,7),(61366,7)] (Uq AI BM (Uq Bx BC (Uq 3044 Bu (Uq 0 Bu (Uq 0 IF a4)))))
lemma Kn:GT 55457 9:=Us [(57197,9)] (Uq AL Bm a4)
lemma Ko:Hb 29766 9:=Us [(30527,9)] (Uq Bp Bm a4)
lemma Kp:GT 63498 9:=Us [(48859,9)] (Uq Bp Bm a4)
lemma Kq:GT 46982 9:=Us [(48859,8),(57197,8),(61366,8),(63039,8),(64455,8),(65016,8)] (Uq Bq AT (Uq Cj DD (Uq CE DE (Uq Co AT (Uq 0x4cc51fb DE (Uq Bj DD a4))))))
lemma Kr:GT 46933 9:=Us [(60294,7),(56680,7),(48859,7),(63039,7)] (Uq 84763 Az (Uq 3044 Az (Uq Bd CX (Uq B6 CX a4))))
lemma Ks:Hb 25723 9:=Us [(31695,9)] (Uq Cj BX a4)
lemma EG:GT 10606 9:=Us [(63039,7),(48344,7),(60848,7)] (Uq CD AB (Uq 63516 AG (Uq 3044 AG a4)))
lemma DM:GT 24745 9:=Us [(63039,8),(65016,8),(61366,7)] (Uq Cp AH (Uq 0x26b3c6d CY (Uq CF Iw a4)))
lemma Ku:Hk 10156 9:=Ut [(946614,7),(779992,7),(At,7)] (Uq 0x4cc7f37 AF (Uq Bp AB (Uq BH AW a4))) 21 8 0x5532a5b22c0191513011815c0ae38db4e626362c39641c8a88e8b0086032e9b626a60c1204530a4102455565810818e9b42753828650d806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HF:HD 39962 9:=Ut [(26906768,4),(27593226,4),(29077691,7),(29211403,7),(29690892,4),(31317261,7),(31382992,7),(32370190,7)] (Uq 3044 Ap (Uq 60553 Ap (Uq 0x19db0dd9725 AW (Uq CB AA (Uq 63516 Ap (Uq BH AA (Uq 0x19cb8bd1902 AW (Uq 0x8b30ef3c6 AA a4)))))))) 26 6 0x2654b62460016c9533988181069952d4300145a933054266001a4a23920e38025246e82e72490e1271c01250bba193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma FZ:Hi 3518 9:=Ut [(784247,7),(916411,7),(982493,7),(AY,7),(1011424,5),(634931,4),(831641,4),(733286,4),(929996,4),(709893,4),(841993,4),(742918,4),(647984,4)] (Uq CR DB (Uq CB Cu (Uq 0xd3adb67e37 Cu (Uq 0 Cu (Uq 0 Be (Uq 63516 Ap (Uq 63516 Ap (Uq 0 Ap (Uq 60553 Ap (Uq 63516 Ap (Uq 63516 Ap (Uq 60553 Ap (Uq 0 Ap a4))))))))))))) 21 18 0x99544b6108c354e0a1a26601aa4cc1506828d32a8966280c69644ce2c51034ab16492a821a65542c95018d2a691c3406469562c91303234ab285898131a358d2439440d2aca161c260695c2830c55034a99c9921059952d4a280b2ac5a364016654b4580a2cab16861305
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Kx:HD 19884 9:=Us [(BS,8),(28773307,7),(30871005,7),(32235758,7),(31317261,7),(29556940,4),(22349061,4),(26544393,4),(29999116,4)] (Uq 0x632576d3a3abf4e DF (Uq BH AA (Uq CQ AS (Uq CC AW (Uq 0xd2b64555b4 AS (Uq 60553 Ap (Uq 63516 Ap (Uq 63516 Ap (Uq 0 Ap a4)))))))))
lemma Ky:HD 19900 9:=Us [(BJ,9)] (Uq 0x874b65ad4a1c1b0 Bh a4)
lemma Kz:HD 19898 9:=Us [(AZ,9)] (Uq 0x764e4172e1f213b Bh a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HG:HD 43380 9:=Us [(BT,8),(AZ,8),(24866935,7),(25065328,7),(29277104,7),(31382992,7),(31919854,6),(B7,6),(29012144,5),(29145856,5)] (Uq 0x224c99e9c06b6 DX (Uq 0x3627c0ecece3cea DF (Uq Dq AA (Uq 0x638e480db5 AA (Uq C7 DB (Uq 0x1eee11606 AW (Uq 0 Ct (Uq 0 Ct (Uq 0x4c25874 Be (Uq 0 Be a4))))))))))
lemma KA:HD 10748 9:=Us [(AZ,9)] (Uq 0x2fababd2cf7ac8f AX a4)
lemma HH:HD 28088 9:=Us [(31919854,7),(29077691,7),(31317261,7),(25065328,7),(B7,6),(24512368,5)] (Uq 0 AA (Uq Dq AA (Uq Dq AA (Uq C7 DB (Uq Bz Ct (Uq Cg Be a4))))))
lemma KB:Ae 26356 AJ Gp 9:=Us [(14671607,9)] (Uq 0x2fababd2cf7ac8f AX a4)
lemma AD:GT 5018 10:=Ut [(37377,4),(47811,7),(61366,7),(56133,8)] (Uq 0 Bl (Uq 0 AG (Uq 0 AF (Uq 0 Aw a4)))) 17 21 0x18a02d044621140bdb059229f96054da2da154c08c10c2a2fb69c5584c50da2b95544c8a1143cf9d89d1a8a011368a228b027b68b7848c6c848b808efbf178494272e011c0923dfebb450a1cd82390908484243fc11fef1f7152604e8860a976dde2445c8f2247879c7bb6a29f89854da2ce12634a72105c7df09a468c2c9a239146d228b027b68b7530609251885821512441e0480773e13
lemma EH:GT 5016 10:=Ut [(47811,8),(56133,8),(63039,8)] (Uq 0 Aw (Uq 0 Aw (Uq 0 GH a4))) 17 10 0x229f96054da2d90b14d21226011df69ed0a9732602301557db5d4c18488852e140461aab369a2c468f62c047d72d3848c6c848b808efbf17454b010c2a032aeda6a615044a5a848848b808efbf17
lemma Bi:GT 41055 10:=Us [(64455,9),(54829,8),(61366,8),(47811,7),(48344,7),(38409,5),(50724,5)] (Uq 0 DY (Uq 0 Bf (Uq 0 Ca (Uq 0 A7 (Uq 0 A7 (Uq 0 CG (Uq 0 BL a4)))))))
lemma KC:GT 33103 10:=Us [(48859,9),(57197,9),(61366,9),(63039,9),(64455,9),(65016,9)] (Uq 0 G0 (Uq 0 GZ (Uq 0 DZ (Uq AK G0 (Uq AK GZ (Uq AK DZ a4))))))
lemma Cc:GT 29320 10:=Ut [(37377,4),(46619,7),(47811,7),(48859,9),(50724,5),(54829,7),(57862,5),(60294,7),(65016,8)] (Uq 0 Bl (Uq 0 AV (Uq 60553 AV (Uq 0 Bv (Uq 0 Bs (Uq 0 AV (Uq 121 B8 (Uq 0 AV (Uq 0 CK a4))))))))) 17 7 0x1b93121b48a64e628052d4635210beb0692288a3f1604fae1a68a2b9145813eb869b98a0c13514451f8b027ac5b3
lemma BY:GT 31769 10:=Us [(57197,9),(61366,9),(65016,9),(47811,7),(62520,6),(43650,5),(51972,5),(40008,5)] (Uq 0 Ji (Uq 0 G1 (Uq 0 FA (Uq 3044 AV (Uq 0 EV (Uq 31 Bs (Uq 31 Bs (Uq 0 BU a4))))))))
lemma Dl:GT 47161 10:=Ut [(48859,9),(57197,9),(56680,7),(60848,7),(50724,5),(44176,5)] (Uq 0 Bc (Uq 0 Cw (Uq 0 Az (Uq 0 Az (Uq 31 BL (Uq 0 Aq a4)))))) 17 7 0x530c9022a190219508fc94502f71a26cf4610c54150edb9b98e82045cca11222e6504831
lemma EI:Hk 41164 10:=Ut [(946614,7),(974214,7),(779992,8),(916333,9)] (Uq Bd CJ (Uq AI CJ (Uq 0 AH (Uq 0 G2 a4)))) 21 13 0x23da1497008384e4d77c5d3033c8c0a8158e6d8ba1510a8b98980466dd16dd151732602300ae38db5e152153784c021b6ec35d4c3120090a90a93019e2319c6daea6130084504c6868a268922a4c08c158159745934544d44604302b5cdb1742a6f0460430553cdb177147040689
lemma BP:GT 25683 10:=Ut [(63039,9),(56680,8),(64455,8)] (Uq 0 DG (Uq 60553 Aw (Uq By AH a4))) 17 9 0x4042191300aa047decfbb7242436ab0591457228b027bad1752d4242120b8047fbc7ba084909213831e58f349110780bd9f094dc523961d64c914451f84ef362c85442a26019e1197db77
lemma DO:GT 14348 10:=Ut [(38976,4),(43650,5),(48344,7),(56133,8),(60294,8)] (Uq 0 Bl (Uq 31 Bs (Uq 3044 AV (Uq 3044 Aw (Uq 3044 Aw a4))))) 17 3 0x56584859b44b2288a3f1604ef36269cf9c15328b2
lemma KD:Hi 295991 10:=Us [(982493,9),(AY,9),(1040143,9),(1044464,9),(916411,8),(1028351,8)] (Uq 0 Ec (Uq BQ Cv (Uq 0 FD (Uq 0x1c92efbf67 G2 (Uq 0 GJ (Uq 0 IP a4))))))
lemma KE:Hi 327991 10:=Ut [(908043,8),(912304,8),(962781,7)] (Uq By AH (Uq By AH (Uq BG DA a4))) 21 8 0x421ec521803ec185dd0912b2102142e6ed84dd244d2208c39921b934908911c3a04b243766ab48908908e0e366c2ee84863642417008fbb61774084484487f0b1daa1b7a5b091090b808ed61bb7
lemma EJ:GT 18507 10:=Ut [(61366,9),(64455,9),(56133,7),(56680,7)] (Uq 0 Jk (Uq 0 FE (Uq 63516 AG (Uq 63516 AG a4)))) 17 12 0x10908484243fc2e3ef1f68a369145813eb86ba0a48098118353d373421244e1809690fcd142688212427f22f9aa50a1e5413a9cd8018a88a8c07d10ce53c900229b003128d40a08a615044
lemma F0:GT 52363 10:=Us [(37377,4),(41474,4),(48859,9),(54829,7),(60294,7),(65016,9)] (Uq 4 A6 (Uq 4 A6 (Uq 0 BE (Uq 96851 Az (Uq 96851 Az (Uq CD Bm a4))))))
lemma BF:Hb 6034 10:=Us [(30527,9),(31695,9),(32243,9),(32508,9),(23365,6),(23889,6)] (Uq Bd Di (Uq Ci Jj (Uq 0x6955ac7 BN (Uq AI FC (Uq 0 Ik (Uq 0 Gy a4))))))
lemma Cd:Hb 25187 10:=Ut [(22592,4),(25354,5),(26152,5),(30527,9),(32243,9),(32508,8)] (Uq 4 A6 (Uq 0 Aq (Uq 31 Aq (Uq Ci Cw (Uq Cj BX (Uq CE CL a4)))))) 16 11 0x398c4308a9d84023a8e1088a288a2c09f9c3939941118ba8f0088a2a2602302b815ddf979810c54150e7f2731a0a1173188511a30c504
lemma Dm:GT 39867 10:=Us [(42000,4),(48344,8),(50208,4),(56680,8),(58934,7),(64455,8)] (Uq 4 A6 (Uq 63516 AC (Uq 4 A6 (Uq 63516 AC (Uq 96851 A7 (Uq Bj C0 a4))))))
lemma KF:GT 31242 10:=Us [(48859,9),(61366,9),(63039,9),(64455,9),(56680,7)] (Uq 0 Ha (Uq 665306 G1 (Uq BG Di (Uq 0 FG (Uq 3044 AV a4)))))
lemma F1:Hk 26471 10:=Ut [(749787,8),(779992,8),(899629,7),(965686,7),(974214,7)] (Uq AP AH (Uq Bd AH (Uq Bq AB (Uq Bq AB (Uq Bq AB a4))))) 21 4 0x530a20825182841114c31200946060124
lemma Cy:Hi 11662 10:=Us [(784247,9),(916411,9),(982493,9),(AY,9)] (Uq 0x333a8451c03 Cv (Uq 0x226f14efc66 CO (Uq 0x3ff96943217 BD (Uq 0x3fdabcc2491 BD a4))))
lemma F2:Hk 15704 10:=Us [(At,9),(881005,8),(965686,8),(784091,8),(AE,8)] (Uq Bz Cv (Uq Bd AH (Uq Bd AH (Uq 0x4e0cf6708d GK (Uq 0 Fx a4)))))
lemma KG:Hk 275948 10:=Ut [(Ay,9),(At,9),(AE,9),(749787,8)] (Uq 0 Hc (Uq 0 FH (Uq Dr DI (Uq Bd AH a4)))) 21 4 0x50b183c2c10729b060011216120f2b041d32a590689806
lemma F3:Hi 267992 10:=Ut [(AY,9),(784247,9),(875018,6),(982493,9)] (Uq Dr DH (Uq Bz Cv (Uq 63516 BV (Uq 0 FH a4)))) 21 7 0x4490892170020701e797bbb68a8b99301180569d99ae854de1300860aa3cccef0a90a93019e10cdd99aea6c18004a30520222148429099211c020f76cefb
lemma EK:Hk 1037066 10:=Ut [(916333,9),(Av,9),(Ay,9),(779992,8),(At,8),(767515,7),(974214,6)] (Uq 0 Eg (Uq 0 Jp (Uq 0 He (Uq AL AT (Uq 0 GN (Uq 0 CX (Uq AP EZ a4))))))) 21 4 0x1d4648005b2a6734640253285960484ca99cd18089
lemma KH:Hk 1008737 10:=Us [(784091,10)] (Uq 0 Dk a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev TN:List Nat:=Aj
abbrev TO:List (Nat×Nat):=[(47811,6),(48859,8),(56680,6),(57197,8),(58934,6),(61366,8)]
def TZ:Nat:=0x4544c04605702b9edb74346544804c047be5b7452b2216dd60925168982e31b4914ac885aeb0a48a5836154c6d2452e130a9d689229709854d61c91513019e10c0ae7db5d151bc26010c0ae7b6dd0a93019e2301557db5d151732602300ad76ddd0a9bc11810c154fb6dda5c70730c24cae385540d26971c1a603936a9614e6049c3c50e25a24fd793181708da68b1764c0ce04d769cd0a9bc26033c154fb6ce63054541826dbd793182a55a24bc98c15258725e70283a8c392f38281d21b49368a2b914597586f4a2c171305cd687ada5160982e31b3d28b4b04c1718d9edc9458260b5586f4a2c171305aac37a2971609854eb43d3d28b04c1735a1e9e9458260b8c6cf4f452c130a9ac37d827a6150b86db3e608c218a82a1f6cf58b1038cc872c58c0c6983963450a18b1d296130a9ad0a94b0985463654a584c29561aa2ac262898d9515613143ad0a8ab098a1ac3558b94286b42ae4ca1435a1562e50a1586ab932850ac3558d942831b2ad4ca1418d95b51443602aba8a14d1056d45123062aea284aa115751424c22aba4c414c8529801b131405a094602d0473108c16bb20160b562440e2d054e64110cd76405486b988209b5d8808d1b4601864
abbrev Uj:=UR 17 70 TZ
abbrev Uk:=vb3 65535 3682
abbrev Ul:=f8 TO.length
abbrev Um:=u7 Uk Ul (l4 10 TO) 10 [] 65535 (l6 65535 3682 TO TN)
abbrev Un:=Um.flatMap (fun s=>u9 65535 Uk Ul 9 (true,s))
abbrev Uo (l:Nat) (s:Bool×g7):=!hy (l-9) Uj 65535 3682 61853 Uk Ul l s.1 s.2.ls s.2.pz s.2.ws
abbrev Up:=US (UQ 17 70 TZ) (vaf 65535 3682)
lemma TP:Up 96:=by decide +kernel
lemma TQ:Up 64:=UT 32 TP
lemma TR:Up 32:=UT 32 TQ
lemma TS:Up 0:=UT 32 TR
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TT:ruleQ 65535 3682 17 70 TZ:=⟨by decide,by decide +kernel,TS⟩
abbrev TU:=US Un (Uo 9)
lemma TV:TU 84:=by decide +kernel
lemma TW:TU 77:=UT 7 TV
lemma TX:TU 70:=UT 7 TW
lemma TY:TU 63:=UT 7 TX
lemma Ua:TU 56:=UT 7 TY
lemma Ub:TU 49:=UT 7 Ua
lemma Uc:TU 42:=UT 7 Ub
lemma Ud:TU 35:=UT 7 Uc
lemma Ue:TU 28:=UT 7 Ud
lemma Uf:TU 21:=UT 7 Ue
lemma Ug:TU 14:=UT 7 Uf
lemma Uh:TU 7:=UT 7 Ug
lemma Ui:TU 0:=UT 7 Uh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ce:Ae 3682 65535 TN 10:=bigZ 1 17 70 TZ TT (d:=3682) (g:=61853) (j:=Uk) (f:=Ul) (h:=l4 10 TO) (e:=TO) (by decide +kernel) (Uq 96851 Bt (Uq Bp CK (Uq 96851 Bt (Uq AL CK (Uq 36297 Bt (Uq 0x6c7e87c CK a4)))))) (beginZ 0 Uj 65535 3682 61853 Uk Ul 7 Um (by decide +kernel) Ui)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Dn:GT 18165 10:=Ut [(48859,9),(56680,6),(60294,6)] (Uq AP AM (Uq 36297 BV (Uq 36297 BV a4))) 17 45 0x27a5160982d30dbd0a88544c033c10efb6f6a9e705885525e70503941b9242624371c1394c006c88a9302304205576d5d9e8a1604f75a2c894411c5812dd499d185411142c60f0e09ccf450b027d70d69823054150edb92858c1e2a43914451f84fae1acbc98c0b44372434981102304a7b2ee90b09079a90e6c7c585cc68929a8a012570a0c630cc945a260b4c3724344144804c0477d37754b142860b72c48c1e2a439aa7422c34b09bd1488238b023d7253589183c3827363e2c2e54349d880869a858b790913008efb4ee9942830da50a9301de230154f6ddd61b1e282c30dbd14451f84f75a2cb123878a90a536180221510a8980678465f6ded0a88545cc4c0232fb6f685442a3782600877db7b452c1b0a961b95186241163cb07083a48288a89009808ef96eee640816d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F4:GT 23902 10:=Ut [(47811,6),(50208,4),(61366,8),(63039,8)] (Uq 0 BV (Uq 0 Bl (Uq 0 Dh (Uq B6 Dh a4)))) 17 46 0x467c78a0bac493453f2c0a962db27a7148a01ea92cd11f1e2c2e6584d0a9301181ac1557db5d345011834035537367a30962608f3594d344c18398837a51f9602e6d8599e451604eeb0ecad2c0d00c039ce59b7a50f8e01f4d84db6490921e00fe9f89b74e98603d4259a2a67918218752edb36f4e251803b8939a2a4c08c15e7da4932850db04c52fa29609b31b3d33c5c6248a3094210b823ca1e746600644cf142c6247222a3c585ccb09a1282c30496257a2148f8b85665c4d11f2e443fa184d4c2a0890a878c4c4ce91724662327238450b22084fe70f3451147e2cbac3b3b6688887ec309b74e8c505ce249b648fc86114515c8a3f166b16cd14ac582758b2d5181a816a51c45208a02775273a7360302a09f960b854d43cdbc94700f50b6d4e60c48544e1839883723968d8904e7924d18421f8a42fcc4f3
lemma KI:Hk 813401 10:=Us [(916333,10)] (Uq 0x33a6c50432 ED a4)
lemma KJ:Hi 862833 10:=Us [(916411,10)] (Uq CQ FP a4)
lemma KK:Hi 862865 10:=Us [(784247,10)] (Uq 0 J6 a4)
lemma KL:Hi 866967 10:=Us [(982493,10)] (Uq 0x13a22378fe6 FQ a4)
lemma KM:Hk 681441 10:=Us [(Ay,10)] (Uq 0 DL a4)
lemma KN:Hk 813393 10:=Us [(Ay,10)] (Uq Bz DL a4)
lemma KO:Hi 435642 10:=Us [(916411,9),(982493,9),(766071,8),(1007118,8),(958672,6)] (Uq 0 Hh (Uq BH DJ (Uq Br DC (Uq 0x26b3c6d CY (Uq 6728 EV a4)))))
lemma KP:Hk 485292 10:=Us [(Ay,9),(At,9),(AE,9),(957446,6),(667666,5),(610369,5),(737472,5)] (Uq BH DJ (Uq 0 DJ (Uq 0 FJ (Uq 60553 Bt (Uq 31 Bs (Uq 31 Bs (Uq 61 BU a4)))))))
lemma HI:Hk 101350 10:=Ut [(Av,9),(Ay,9),(AE,9),(775875,7),(965686,7)] (Uq C8 BD (Uq CS FH (Uq CB FI (Uq 0x5096e6b Cn (Uq Ch AF a4))))) 21 4 0x84a0b0d32806e53500052268a02d0280eb130e746600064
lemma KQ:Hk 83326 10:=Ut [(Ay,9),(At,9),(AE,9),(749787,7),(982454,8)] (Uq C6 BD (Uq CT DH (Uq BH DI (Uq 0x5096e6b Cn (Uq 0xe9ebda8ff GP a4))))) 21 4 0x53500052519800191094161a5420dd46189004
lemma EL:Hk 83324 10:=Ut [(Av,9),(Ay,9),(AE,9),(775875,7)] (Uq CB FI (Uq 0x4c8a5ca7172 CO (Uq BH DI (Uq CF GC a4)))) 21 9 0x42a2151300cf043be6d8ba089a371669906c94d400148890cd91208e0e3cb8e2ea60c1204454981182bc71b492249fc11c09204bc971fdd1c889057420c12759fc2f4660c004
lemma F5:GT 36271 10:=Ut [(48859,9),(51972,5),(53765,5),(56133,7),(57862,5),(58934,7),(65016,8)] (Uq 0 BE (Uq 61 CH (Uq 150 CG (Uq 84763 A7 (Uq 150 CG (Uq 84763 A7 (Uq 0x4c25874 BW a4))))))) 17 4 0x731c0308b98d04845cc705022e6520911
lemma DP:GT 11549 10:=Us [(48859,9),(57197,9),(61366,9),(64455,9),(63039,7),(65016,7)] (Uq 0x6c7e87c DG (Uq 0 AM (Uq CE BN (Uq CA FE (Uq AK Cn (Uq 0 ID a4))))))
lemma KR:Hi 328913 10:=Us [(784247,9),(916411,9),(982493,9),(AY,9),(1028351,9),(1044464,9),(1040143,8)] (Uq C4 Cv (Uq 0x3bce8afe080 FF (Uq 0x332ad64c8f0 CO (Uq 0x22124a5bda7 FF (Uq 0x471a7da852 FD (Uq 0x20fbeca059 FD (Uq 0 IX a4)))))))
lemma KS:Hi 337341 10:=Us [(AY,10)] (Uq Da FK a4)
lemma F6:GT 47381 10:=Us [(64455,10)] (Uq CA Ba a4)
lemma KT:GT 46437 10:=Us [(63039,10)] (Uq CA Ba a4)
lemma KV:Hi 901142 10:=Us [(784247,10)] (Uq C4 FL a4)
lemma HK:GT 31284 10:=Us [(39489,5),(46619,7),(48344,7),(56133,8),(60294,8)] (Uq 61 B8 (Uq 60553 AV (Uq 63516 AV (Uq 60553 Bg (Uq 60553 Bg a4)))))
lemma HL:Hb 26579 10:=Us [(32508,10)] (Uq AL Ba a4)
lemma HM:Hb 26320 10:=Us [(32508,10)] (Uq AL Ba a4)
lemma F7:GT 51413 10:=Ut [(64455,10)] (Uq Br AN a4) 17 4 0x1cca86022e65228114891fa6012e6506091
lemma HN:Hi 345921 10:=Us [(982493,10)] (Uq 0x226f14efc66 Dj a4)
lemma HO:Hk 166670 10:=Us [(AE,10)] (Uq 0x4660b7bd226 Dj a4)
lemma EM:Hi 36810 10:=Ut [(1028351,9),(784247,9),(912304,7),(916411,9),(974093,7),(982493,9)] (Uq 0x1109568537 Jg (Uq BH CO (Uq Br AF (Uq C8 BD (Uq Br AF (Uq 0x10cb4a5b675 BD a4)))))) 21 7 0x224428b815e75c84a1231b2122e023b586ede570a0c51818c8911622879d9a1324244244207f047d61b97531800324a99cc98105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K0:Hk 1046657 10:=Ut [(Av,8),(Ay,8),(At,8),(AE,8),(1036224,6),(733211,5),(864301,5),(872773,5),(938374,5),(759299,5),(957446,5),(745688,5),(942512,5),(895528,5)] (Uq 0xf7708b03 Fw (Uq 0x32ce41e9323 Fw (Uq CR GN (Uq C7 Fw (Uq AK EZ (Uq 63516 Bb (Uq 63516 Bb (Uq 63516 Bb (Uq 60553 Bb (Uq 63516 Bb (Uq 0 Bb (Uq 0 Bb (Uq 60553 Bb (Uq 0 Bb a4)))))))))))))) 21 33 0x42a42a4c0678433d6c3bc2a42a5cc9808c5db45bc2a42a4c06788c3d6c3bcc60a8a8302a2d7c548a99e46060cdb6138a91533c430c14e8b671522a7e16001ad516ce2a454f32c00c6adb09d6a98198061aab54c0d83601553a606c1b00aad530350a0554d12a5b12182aa4cc154061951ac69238c80a99550b4510654ab16494b012a54d23950511532a896c4260a9a254b6140654caa25b08832a68952d50d015344a96a4450a95348e5202c54ab164a28a22a591338e190152a691c70c04a9562c92301a54a9985116182a570a0c61b0152aca162c0b0a95330a14b4054ab16e02885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ga:HD 40906 10:=Ut [(BK,9),(BJ,9),(BT,9),(AZ,9),(Bk,9),(BS,9),(BR,8),(Cm,8),(27459754,4),(29556940,4),(20251395,4),(23397894,4),(26841097,4),(27893770,4),(22414672,4),(26906768,4),(30064832,4)] (Uq 0xc6efba0254ce6 AX (Uq 0xe2603524dda36 AX (Uq 0x3dbd150c49406 AX (Uq 0x37d11a0b285a2d7 AX (Uq 0x891024f433fb567 AX (Uq 0x2fababd2cf7ac8f AX (Uq 0 GW (Uq 0x1e4b18c895544ce GW (Uq 60553 Ap (Uq 63516 Ap (Uq 63516 Ap (Uq 3044 Ap (Uq 63516 Ap (Uq 60553 Ap (Uq 63516 Ap (Uq 63516 Ap (Uq 60553 Ap a4))))))))))))))))) 26 7 0x2a44e0c9148074160774ea441cd21243840d0774e54cc2828aa00695339840190595338680604595338c80c80595338a80a805
lemma K2:HD 56206 10:=Us [(Bk,10)] (Uq 0 FZ a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K3:HD 23469 10:=Ut [(BK,9),(BJ,9),(AZ,9),(Bk,9),(24577911,7),(30871005,7),(29077691,7),(32235758,7),(29211403,7),(32370190,7),(25065328,7),(31382992,7),(22349061,4),(27593226,4),(29690892,4),(26841097,4)] (Uq 0x2d42471061aff80 Bh (Uq 0 Bh (Uq 0x5c2de13c59cbf7 Bh (Uq 0x7ce92aaf4baae34 Bh (Uq 0x333a8451c03 AW (Uq C5 AS (Uq 0x19ea85e06e8 AW (Uq CC AW (Uq 0x7bb9e68c3 AS (Uq CC AW (Uq Bz AW (Uq 0 AW (Uq 0 Ap (Uq 63516 Ap (Uq 60553 Ap (Uq 0 Ap a4)))))))))))))))) 26 29 0x431b6922889da2031af8b375185811a542631f4782a70d6320ac584bf69145d11c5285019d7c99969d218e1221b18f8a3351c79118564e21f166eabcb0234a84c4ae68952d8280186ae654b4a0c801a54d23928130069a254b4888049a66d52d22011269562c94285041aa7050d08132069562c94180541a54d23868064068d63490e28801a55942c382600695650b0a80829a54cc28220a0a69952d82101859952d8201185b1b4474826801ae9191d20005669952c6826005a5a5070848059a66d1340b14106ba854b0280989ac6950c0914146
lemma K4:HD 23741 10:=Us [(BJ,10)] (Uq 0x3e01affddfcd0f2 FZ a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HP:Hi 119271 11:=Ut [(AY,10),(1044464,10),(747104,7),(784247,10),(846224,6),(870912,5),(916411,10),(982493,10)] (Uq 0 JM (Uq 0 JN (Uq 96851 AG (Uq 0 JK (Uq 0 BV (Uq 150 Bs (Uq 0 JL (Uq 0 FK a4)))))))) 21 7 0x45221609d6a8092678b2c4411467c5059e22095ce608c150541f3326944e3e39386612448bf22c450f3682e668a228fc595caa16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Bn:GT 23065 11:=Ut [(49668,4),(38976,4),(51456,4),(48344,7),(56133,8),(60848,8),(58934,8)] (Uq 0 Bl (Uq 0 Bl (Uq 0 Bl (Uq 96851 AG (Uq 0 Bg (Uq 63516 Aw (Uq 60553 Aw a4))))))) 17 35 0x8a369145813edb0bab914451604f98dae8a2b9145813e636bab447ca05ccb09d7c5ac130a8e6d4dbc94700fa6c2cde4a2619c46d64a3f2c05c636b374a6c906e2349cc11843150543b6e6cf228b02775872b9cc1182a0a876dcf7ca380da6c25be51318c46d254f0c2984393fa5128986711b4dfd2894700fa6c26e7e84842417008fec7f75fa288a2c09eda2cd0894502f985a4842c9204c0bce699b6b942e58239062246c16c24be539a2910451704798ea776615161da4e73208684bb2011947645c0122e64c1211a3603024ab1696889b3230908d18624114c18488ea8040f1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HQ:GT 18113 11:=Ut [(49668,4),(50208,4),(54829,7),(56680,8),(60848,8),(60294,8),(48859,8)] (Uq 0 Bl (Uq 0 Bl (Uq 84763 AV (Uq 60553 Aw (Uq 60553 Aw (Uq 60553 Aw (Uq Ck AH a4))))))) 17 38 0x8c6a4217ac4b6732040d8a985411128fcb0172e1ac844a2817d50d2db491243803b8e3cdb928fc4c1735a2688238b02612dd499cc19e43150543b6e6de4a2619c70d64a3f2c05cd68b21221229c3f85cfbc6bbb202c845bd2894700f50b6688238f85813dd499b1b296a1205c023fefc5e60cf460a82a1db7342a21513008c043bedbba54599602782b59b73572288a2c09eeb45d4b50908482e011fef1f694d920dcb416572288a2c09f5c35d4c3120946c300476403828cc11843150543b6e69510e26067be932572288a2c09eb16ceee6048343b2e4fe9458260b9ad134225140bdc68956f092122e046f78d74a6c906e384b21510a8980678466fb6edb1f282c2e5434d090c6c4242e011fd8feeea8040f1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K5:Hk 24394 11:=Ut [(775875,9),(974214,9),(767515,7),(899629,7)] (Uq AI AM (Uq AP AM (Uq 0x564ca19 AB (Uq 0 DA a4)))) 21 34 0x3b200860b50a88544c023010edc36ee8688289009808f6e0b669590910d13008edc32ef14d0693814c10cef836e8b11a3d8b011ecd06ce1521526033c21add16df7930218a82a1745b3454981182102b37612e854de1300860aa79b62ecf450b027660376854854b988c086b745b75bd092602305ab741afba848c2a1132854854b98cf086b745b7414dc2cc9006a6e0b668508589808c086f5b06ea60601249aa2cb021031cb0ccd592d08942ed410e6cf460a82a1db61242a2151300cf08cedd86da152e64c04602a9ba2dba984900913285050c34a986240117ad4a4c6508c34d16581a8842d32c3334324120d09970899ba8828423615b930cc2879a226ec402308d42a2151300cf043edd86da28478b01080d72d837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma K6:HE 208742 11:=Ut [(11994840,8),(13994541,7),(15625600,7),(16511487,10),(16645695,10),(16711623,10)] (Uq Bd AH (Uq 0x4cc7f37 AF (Uq 0x6955ac7 AB (Uq 0 Hn (Uq 0 JT (Uq 0 Ho a4)))))) 25 4 0x2ac8f9301181b4e0cb134591842180a5336404d08a494844f9c3001f296170a8c1b00a
lemma K7:HE 212327 11:=Us [(16511487,11)] (Uq 0 F1 a4)
lemma K8:HD 420750 11:=Us [(BT,11)] (Uq 0 F1 a4)
lemma Gb:HD 159118 11:=Us [(AZ,11)] (Uq 0 Cy a4)
lemma K9:HD 224696 11:=Us [(BR,11)] (Uq 0 F2 a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gc:Hi 330097 11:=Ut [(912304,9),(AY,9),(897211,8),(908043,8)] (Uq AK AM (Uq 0 Jn (Uq Bj AH (Uq Cp AH a4)))) 21 50 0x10a18b2b422413ed84ddd242247805c07ca0dd9a285d1042487fb92173d133ce920623210943f1485fc8b826a981a8550250910810a17011eed84de96c244242e023b586edd122ac450fc1cd90b99c9124491c01d602ee6a1638da0144a4b251c03d4aa09278490921f80fb017734635140bd68a092544a8e007819a955535eb498f0da5440f441147c220fed0594d08842710904241f1f41f7bcaa8e03c490952142b42242c027f6ae0baa3a5c783d0aa07d18c0019114441e8843fb94133a3600c0229a40049163cb074808a48a228fc59cd981684a9c88e08b0a41f3b3742431b2120b8047ddb0bbe368484245c0476b0ddba48448f00900f941bb34cf387d48085428851023f8b0760cf3e15286d0a0832a7143e85042963cb1f480894ec481410da3480092576288213861cab82e8484242121fe08fbd761b4a1247e270d695704d1210917411c096585dddd4442a01aa6300064751500826a122122f0238249db0bba28410921c00f740af39236c923803b406ecf254f3b12420d9551c0724066a
lemma La:Ae 48754 262143 DR 11:=Us [(257999,11)] (Uq 0 BF a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gd:Hk 552281 11:=Ut [(Av,10),(Ay,10),(At,10),(AE,10),(635401,6),(643649,6),(821248,4),(946614,7),(982454,10)] (Uq 0 Hq (Uq 0 FN (Uq Bz FN (Uq 0 JW (Uq 0 Dt (Uq 0 Dt (Uq 4 A6 (Uq Ck E8 (Uq 0 Hp a4))))))))) 21 12 0x731a00148a5148b825521c49cc70040a2a8a8c07c0360e53910012398e00c045cc700412351c8a0ea1b80a732900c08b995001845cc68004a2e65200511
lemma EN:Hk 977601 11:=Ut [(Av,10),(Ay,10),(At,10),(AE,10),(593921,4),(784091,9),(916333,9)] (Uq 0x41b9e454c8 EB (Uq 0x37373364757 EB (Uq 0 EC (Uq 0 Cx (Uq 4 A6 (Uq 0x289936440 Hd (Uq 0 Hd a4))))))) 21 4 0x732901408a9980019114451604ee580e4ca040b04
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ge:Hk 743756 11:=Ut [(Av,10),(Ay,10),(At,10),(602121,5),(784091,9),(829472,5),(916333,10),(957446,7),(970112,7)] (Uq 0 C1 (Uq 0 JX (Uq 0 JY (Uq 31 Aq (Uq 0 Jo (Uq 31 BL (Uq 0 ED (Uq 84763 Az (Uq 84763 Az a4))))))))) 21 4 0x751920018b98c4800c5cc700016346c18004
lemma DQ:Hk 1000245 11:=Ut [(Av,10),(Ay,10),(At,9),(779992,9),(916333,10),(982454,9)] (Uq 0 FO (Uq 0 C2 (Uq 0 Hg (Uq Bw Bm (Uq 0 CP (Uq 0 Hf a4)))))) 21 4 0x731882088b98c100c45d47042022e65020131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HR:Hk 426762 11:=Ut [(Ay,10),(AE,10),(974214,9),(Av,9),(965686,8),(978352,8),(763416,7),(895528,7)] (Uq 0 Hs (Uq 0x32ce41e9323 Hs (Uq AP Bv (Uq 0 Jq (Uq AP GG (Uq Ch GG (Uq 63516 AG (Uq 63516 AG a4)))))))) 21 27 0x4548b16026daa2cb21218d90905c023fb0fc5d4b50908482e011fcc0fee8b1b85d8139784d642cde2e414aed90b25c4284286c827fac38baa3e302e08c34914fc4c2a9461a48a369145813e9c069ab914451604fb360268a6c562dd38092564d2316ecc809251f9602e4e03497d108c5bb320249a88462dd99012452b2216e9c04925128986708c33a5d4a9000bce81a0a152d0ef940d050a41b73b2104c035d5101019b46a00504764409206baa10209368c32400946128044
lemma Gf:Hk 869806 11:=Us [(At,10),(AE,10),(749787,9),(965686,9),(916333,9),(763416,6)] (Uq 0 JZ (Uq 0 FP (Uq 0x564ca19 BO (Uq Cj BX (Uq 0 Hf (Uq 36297 EX a4))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lb:Hk 575701 11:=Ut [(1003975,9),(1008120,8),(593921,4),(663568,4),(825348,5),(904000,6),(908101,9),(938374,6),(970112,6)] (Uq Br BX (Uq Bj Ca (Uq 4 A6 (Uq 4 A6 (Uq 61 CH (Uq 0 AU (Uq 0 BE (Uq 3044 EX (Uq 0 AU a4))))))))) 21 21 0xff521247017d01c79a145b90a2e0676c3b1344154461107788e0cd28dc944c3346816690f89079340327e9498eb01c1725118a8662ec039cca044122e63814011731c09008b98e041045cc7020222e65403011731a00828b98d000c45cc68004a2e65202811731900608b98c802445d46184022a6124024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gg:Hi 200126 11:=Ut [(780144,9),(1011424,9),(962781,7),(908043,7)] (Uq AK AM (Uq Cl AM (Uq CD AB (Uq CD AB a4)))) 21 53 0xb3160a006e50002a9212d74aa105cd61b174484485c04f013c61bb35350a0026500181931a4ad082145c5db099c56caca02658487cadac328d042a24ab441700ac61b334484247f8b80255cee1bb95681a180a8ccf86d968453288729b00601224ab441700aab61335eb498f0d64c40f451147e13ab055921235e2142e023f6ea0bae99c30368880f5d3387b444055e58150a8602b333e1231b4242e023aed85deb9562516420c850ed90a0b009fdb382e92240f00a03e20d99ed9247f3c02552c2e6c6c848840b808fdbb02e98f9d1e0ed1181f82525380d9330178233516ad140a751106406c6c849702b824961bb3a318300254e0a1a24849a99562d16420d785040240a064eb3a9c1434209935e1209048202ba1cd14451f84e74c0e4ec460480d42431b2120b8047f6ee0da1218d88485c023fb7706eb956250c260d0918da1217011dac376f46500a044244247f8470493cee1b93ca4222605210428bc118253cea179113c62a0707224448b813f18764a96424841702376ec0bed9247f3c025883767822ab2ccd900a
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gh:Hk 935278 11:=Ut [(Av,10),(Ay,10),(At,10),(AE,10),(631304,5),(784091,10),(916333,9),(978352,8),(982454,10)] (Uq 0 J1 (Uq Da Hm (Uq 0 FQ (Uq 0 FR (Uq 0 BL (Uq 0 J0 (Uq 0 Jt (Uq CE CZ (Uq 0 CP a4))))))))) 21 4 0x751a80808b994806045d47082022e65030091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HS:Hi 208305 11:=Ut [(784247,10),(982493,10),(766071,8),(775943,8),(780144,8),(1011424,8),(908043,7)] (Uq 0 J5 (Uq 0 DK (Uq Bj DC (Uq Cp AH (Uq BZ Dh (Uq 0xa27241 Dh (Uq 0x5979208 DA a4))))))) 21 46 0x8c6a28176c8c16453f130a96660b2208e2d1604b9b112e8c359282f7208f64244204287f047bb6137467c78a0b6c88134244204285c0477ae0b74244245385c0477cec176e9d2890d64c8134284286c85804f760cf74cf3849206294246368485c0475db0bba24be451107bd381269710211211209ef4c1ee8e6c5a254e889244866c4487800fb9617752d4242120b8047bd707ba208a3f1704f9b90268c6a3e176c8c1244914441e00de3a04f1b2122122e023aed85dd2a4317064233b6033889174508d1ed72c666891123c04e03ce585cd2884601da033648b2109c3803f4a609a244588a1f807b961336d21f883022d923d50284533caa64408c58889602500e9d31734a90c5c199d7019256428b8118253b61338972450e54074b249d9c03a64c4bea303306604a28aa411c01e7282e68ca8c0738206ab53064402a9d1020114d80300946a140045350a002519400291cc844015ae640600ad
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EO:GT 43385 11:=Ut [(64455,9),(54829,8),(48344,8),(60848,8),(46619,7),(47811,7),(38409,5),(39489,5),(53765,5),(54312,5),(58416,5)] (Uq Cp Cw (Uq 3044 Bf (Uq 3044 AC (Uq 63516 AC (Uq 3044 A7 (Uq 96851 Az (Uq 0 CG (Uq 61 CH (Uq 150 BL (Uq 150 CG (Uq 0 CH a4))))))))))) 17 27 0x85442a37826019f7db77451b48a2c09dd61cd28fcb04c1736c272449124700771c79c9b7928e38e1cada92248e00ee38f342c534848980cf7da776f251c03b41b936b9236a10b9b44f1b5025cfd2931da852e5d23c9d42872448fd30094ca16b2412e63c0055731c880ab98e08255cc66202aa7240247329005ab994801d5d462a02ae65092157318412ad1b0c0114cc00c8a619204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EP:Hk 681057 11:=Ut [(1008120,9),(Ay,10),(593921,4),(697360,5),(705664,5),(749787,8),(775875,9),(779992,8),(942512,6),(982454,9)] (Uq Co Bm (Uq 0 DL (Uq 4 A6 (Uq 31 Aq (Uq 31 Aq (Uq AI DD (Uq Bw BO (Uq 0x6955ac7 DW (Uq 60553 Ds (Uq 0 Ju a4)))))))))) 21 4 0x732900038b98c430045cc7000a22e63108051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lc:Hk 813265 11:=Ut [(Av,10),(Ay,10),(At,10),(AE,10),(593921,4),(881005,8),(912232,8),(916333,10),(938374,6),(942512,6),(974214,8)] (Uq 0xcce930b317 JP (Uq Bz DL (Uq 0 J7 (Uq 0 J8 (Uq 4 A6 (Uq AI DD (Uq 0x6955ac7 DW (Uq 0 FT (Uq 3044 De (Uq 0 EY (Uq Cj CN a4))))))))))) 21 4 0x731a00188a9c880091cca800c22e63110091
lemma Gi:Hk 945345 11:=Ut [(916333,10),(Av,10),(At,10),(AE,10),(767515,8),(899629,8),(697360,5),(829472,5)] (Uq 0 FT (Uq 0x41b9e454c8 EB (Uq CQ FP (Uq BQ C1 (Uq 0x564ca19 CL (Uq 0x564ca19 CL (Uq 31 Aq (Uq 31 Aq a4)))))))) 21 4 0x731889008b98c430045cc6228022ea30a2011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gj:Hi 883060 11:=Us [(1007118,8),(1040143,10),(1044464,10),(733286,6),(784247,10),(916411,10),(921612,5),(925888,5),(962781,9),(974093,8)] (Uq AK BM (Uq 0x1543b83c89 Dk (Uq 0 EE (Uq 84763 CI (Uq 0x13a22378fe6 FO (Uq 0 Cx (Uq 150 Aq (Uq 150 Aq (Uq Br Bc (Uq 0x26b3c6d CZ a4))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HT:Hi 435658 11:=Ut [(916411,10),(AY,10),(766071,9),(982493,9)] (Uq 0 Ka (Uq 0x1d7af435422 Hl (Uq 0x5979208 FC (Uq 0 DJ a4)))) 21 16 0x2b936451604e6c0ce6921123c02e03e66e84d289c700f3242649ce0a071406764a3f1305c6990b229f898545819d928fc4c171642649b451147e2c9b0339a29f96098545819cdbd28700e680cec8a228fc59660cd6572288a2c09cd819dd122245c16027ab05d9a9c5008112894700f32425c944e3807c98192
lemma HU:HE 1059814 11:=Us [(16511487,11)] (Uq 0x7e43b415645fa0 Cy a4)
lemma Ld:HD 1104782 11:=Ut [(Bk,10),(BS,10),(28773307,9),(B7,9),(BT,9)] (Uq 0 FV (Uq 0 Ht (Uq C8 BD (Uq C8 BD (Uq 0 AX a4))))) 26 4 0x14d2000124532800029124224470e012c8806ecd4c6000064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HV:HD 1076670 11:=Us [(BK,10),(BJ,10),(AZ,10),(Cm,10),(Bk,10),(BS,10),(BR,9),(BT,9)] (Uq 0 Hu (Uq 0x1b707b2288d50 Hu (Uq 0 FV (Uq 0 Hv (Uq 0x168245e0bc0c794 Hv (Uq 0 Hw (Uq 0 JA (Uq 0 JB a4))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HW:HD 1076664 11:=Ut [(BK,10),(BJ,10),(AZ,10),(Cm,10),(Bk,10),(BS,10),(B7,8),(24999687,8)] (Uq 0 FW (Uq 0x1b707b2288d50 FW (Uq 0 Ht (Uq 0x664ee50c2164345 FM (Uq 0x7854230317b4b2e FM (Uq 0 Hw (Uq 0 IW (Uq 0 GQ a4)))))))) 26 13 0x8911223878044cac2c270918d90917011db3a01b7848c6c848b808eb9b00bba384909213f517402484b2128b802380929d383add0925c011c049c1251c7707ba244488811839d4dc009c5aba2961715006516ae8a583a3021934c3880804a68d200012453282800114c6060004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Le:Hk 129734 11:=Ut [(At,9),(AE,10),(593921,4),(767515,9),(881005,9),(970112,6),(982454,9)] (Uq 0 JD (Uq 0 Kd (Uq 4 Bl (Uq Bd Di (Uq Bd Di (Uq 36297 Bt (Uq 0 JC a4))))))) 21 4 0x2c2850cd804b98843043528b04c1733601ce6208290d
lemma Lf:Hk 97478 11:=Us [(916333,11)] (Uq 0 BF a4)
lemma Lg:Hk 97630 11:=Us [(AE,11)] (Uq C7 Dn a4)
lemma Lh:Hk 97624 11:=Us [(Ay,11)] (Uq 0x54d0deb52b7 BP a4)
lemma Li:Hi 603595 11:=Us [(1044464,11)] (Uq 0x54d10b3257 Cd a4)
lemma Lj:Hi 659222 11:=Us [(1019919,7),(705792,5),(718165,9),(738816,5),(775943,9),(780144,9),(804864,4),(883370,9),(893104,6)] (Uq 0xf7546 IG (Uq 121 CH (Uq Ci BX (Uq 121 CH (Uq 0x5fd14b0 Je (Uq 0x4cc51fb DY (Uq 0 A6 (Uq Ch DZ (Uq 8736 ET a4)))))))))
lemma Lk:Hk 686428 11:=Us [(At,11)] (Uq CS Dl a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ll:Hk 686877 11:=Us [(Av,10),(Ay,10),(At,10),(AE,10),(627201,5),(759299,7),(841988,6),(916333,10),(957446,7)] (Uq Db EF (Uq 0 Hy (Uq 0 Kh (Uq 0 Ke (Uq 180 CH (Uq 36297 Az (Uq 1688 DT (Uq 0 Hx (Uq 84763 Az a4)))))))))
lemma HX:Hi 686458 11:=Us [(784247,10),(916411,10),(982493,10),(AY,10),(1028351,10),(1040143,10),(1044464,10)] (Uq Dq FO (Uq 0 Ki (Uq 0x332ad64c8f0 EF (Uq Db EF (Uq 0x51cb9901fd CP (Uq 0 Hz (Uq 0x52289531d1 CP a4)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lm:Hi 670330 11:=Ut [(AY,10),(1028351,10),(643843,6),(733286,6),(775943,8),(841993,6),(912304,9),(921612,5),(941068,7)] (Uq 0 Hy (Uq 0x51cb9901fd CP (Uq 3044 Du (Uq 36297 CI (Uq 0 IY (Uq 3044 Du (Uq By BX (Uq 61 Aq (Uq 84763 Az a4))))))))) 21 4 0x732880908d1b000611cca402822a66000c4
lemma Ln:Hi 670362 11:=Us [(982493,11)] (Uq CS Dl a4)
lemma Lo:Hk 158493 11:=Us [(Av,11)] (Uq 0 DP a4)
lemma Lp:Hk 418621 11:=Us [(At,11)] (Uq Bz BP a4)
lemma Lq:Hi 355517 11:=Us [(784247,11)] (Uq 0 DP a4)
lemma Lr:Hi 337357 11:=Us [(916411,11)] (Uq Bz BP a4)
lemma Ls:Hi 341451 11:=Us [(784247,11)] (Uq 0x8b30ef3c6 DP a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gk:Hk 776718 11:=Ut [(Av,10),(At,10),(AE,10),(602121,5),(614472,5),(749787,8),(899629,8),(957446,6)] (Uq 0 FX (Uq 0x4c9997337e5 Cx (Uq 0 HB (Uq 31 Aq (Uq 0 Aq (Uq AI BM (Uq 0 Cb (Uq 24195 CI a4)))))))) 21 15 0x67a288a2c09e9816cd9e8c25898236c99138ab79344e118b836cdba62a2f44035c98d9517a300aeba25435404572448fa200a9731c09008b996008245ccb000522e638000b1732820488b994101445cca08062346c18004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY:Hi 916756 11:=Ut [(1011424,8),(AY,10),(692229,5),(724998,5),(738816,5),(766071,8),(775943,8),(916411,8),(929996,6),(941068,6),(962781,8)] (Uq Bo AT (Uq 0x4660b7bd226 EA (Uq 61 Aq (Uq 61 Aq (Uq 61 Aq (Uq B6 BM (Uq Bj BC (Uq 0 GR (Uq 0 Ds (Uq 36297 CI (Uq BG BM a4))))))))))) 21 43 0x228450b22c04fc619b74244245e0470496ddc17575142285909ee581ef0a2b48111213b584ede5c81112224273b037be36a5b0905c0473d707be364244245c0476b0ddbc488da245c08ec61bb7b3c848e340503c66cd18421f8a42fc611b3c6d090848b808e7ae0f7442b221f11b1e089ca92a731803064cce694339087e09b15079a28450fe2c84f6ac0f38911d3cc831284eea674b61221217011cf5c1ef19aab422d8c231edd31517c2818e5e98a8ba9405754729cc0b113317b699428182aa923c91f840314ba448f68c00a949498c326607287921d0a80ab6c923f91c12c21bb3a31306002ca9985095502a54ce304aa814e6480160d732a00448b98d030045cc6811022e65400191731a00066a9b0006128ca0014932a58a901a6654b130234ba88250435d440a221b46000aa4
lemma Lt:Hk 740117 11:=Us [(Av,11)] (Uq 0 F6 a4)
lemma HZ:Hk 870311 11:=Us [(At,11)] (Uq Da Dm a4)
lemma Lu:Hi 904365 11:=Us [(784247,11)] (Uq 0 F6 a4)
lemma Lv:Hi 894413 11:=Us [(784247,11)] (Uq 0 KT a4)
lemma Lw:Hi 894410 11:=Ut [(784247,11)] (Uq 0x8b30ef3c6 F6 a4) 21 1 0x1460c2204
lemma Do:Ae 247014 262143 DR 11:=Ut [(244991,10),(253759,10),(257999,10),(260083,10),(261116,10),(182532,5),(217632,5)] (Uq 0x32439d098 CP (Uq 0x33b604904a Dk (Uq 0 Kl (Uq 0x48f9b6bd4b J9 (Uq 0x163b58c23b Hz (Uq 0 Aq (Uq 0 Aq a4))))))) 19 4 0x751c48022ea34400c5d4722008b98c40831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Lx:Hk 859918 11:=Ut [] a4 21 1 0x85442a26011808776c37f
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gl:Hk 890126 11:=Us [(916333,10),(Av,10),(Ay,10),(At,10),(AE,10),(899629,8),(908101,8),(974214,8),(763416,7),(651849,7)] (Uq 0x33b604904a Dk (Uq Db JQ (Uq 0 HC (Uq CQ C1 (Uq 0 Kn (Uq AI BM (Uq 0x7c5b605 AT (Uq Ch Cb (Uq 0 Bu (Uq 151290 E9 a4))))))))))
lemma Ly:Hk 739854 11:=Us [(At,11)] (Uq C8 F0 a4)
lemma Lz:Hk 1001994 11:=Us [(784091,10),(Av,10),(974214,9),(912232,9),(Ay,9)] (Uq 0 Ko (Uq 0 Kp (Uq Cq Bm (Uq Ck Bc (Uq 0 JF a4)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LA:Hk 744462 11:=Us [(Av,10),(Ay,10),(At,10),(AE,10),(614472,5),(705664,5),(784091,10),(912232,8),(916333,10),(974214,8)] (Uq 0 FX (Uq CC FR (Uq 0 Kq (Uq 0x22124a5bda7 FL (Uq 0 Aq (Uq 31 Aq (Uq 0x35e2cdaab2 Dk (Uq CF CL (Uq 0x35e2cdaab2 FT (Uq CE DE a4))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ia:Hk 744782 11:=Ut [(Ay,10),(705664,5),(784091,10),(829472,5),(864301,7),(916333,10),(942512,6),(970112,8)] (Uq CC FR (Uq 31 Aq (Uq 0 Hr (Uq 31 BL (Uq 84763 Bu (Uq 0 ED (Uq 63516 De (Uq 60553 AC a4)))))))) 21 4 0x732822088b2900c811cc700602346189004
lemma LD:Hk 883910 11:=Us [(982454,11)] (Uq 0 HL a4)
lemma LE:Hk 805589 11:=Us [(Av,11)] (Uq 0 F7 a4)
lemma LF:Hi 936877 11:=Us [(784247,11)] (Uq 0 F7 a4)
lemma LG:Hi 927165 11:=Us [(982493,11)] (Uq BQ Dm a4)
lemma LH:Hi 927162 11:=Us [(784247,11)] (Uq 0x8b30ef3c6 F7 a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gm:Hk 183662 11:=Ut [(705664,5),(942512,7),(899629,7),(Ay,9),(779992,9),(Av,10)] (Uq 31 BU (Uq 3044 AG (Uq Ci AF (Uq 0x10cb4a5b675 DI (Uq AL BN (Uq 0 EG a4)))))) 21 52 0x85442a26019e0877cdb1b4635210bbc4c0b21510a8de0b9846738db5d1513011815c0ae5d16cdbd28700ee1b02d1489a447029e0929747f74546f04604302b9745b78594d2604408d9c69ae8508589808c086f9b22e88f8f1616b0b02688c970f7818128552b428981199c6d2ec7e42a260118087ce36d76362121090b8047fae38bc524484707586953a3ebc837a60d028384dce1499a122c470095ae8f6f15378679180aa5d16cdbe8c25898236c59136e8c505ac28292b3a301d806c490894502f982c2485120260460ae5916cd24481e014079407b36c91ed030235ae914ca108e552189217ba23893091a48080fba7c89238e824a5c713ad228565084744a1e2a28433a24ab469700ac607b38f482d24134b20d7c27e94f94660b07cca966858094ca1431b013c6a80830d331ab054041b6ea73300182a22a301dc10c3a9cc88820bf281a0a0c136e53202c0229b00181254ce5202c2a9a04c012e44a0841aec440920d754200928b990480935cc820b01b460a1044
lemma Ib:Hk 100741 11:=Us [(At,11)] (Uq Db AD a4)
lemma LI:Hi 183469 11:=Us [(916411,11)] (Uq Db AD a4)
lemma LJ:HE 2907918 11:=Us [(16511487,11)] (Uq 0 HO a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LK:HE 146791 11:=Ut [(16224255,10),(16711623,10),(16744440,10),(16645695,9),(15458742,8),(12498627,8),(14274605,5),(14340421,5),(14473733,5)] (Uq 0x26aacb41f3184fa JO (Uq 0x61ed58fde38d27c FV (Uq 0 Ku (Uq 0x168245e0d4e5339 Bh (Uq 0x4daff4b71f IV (Uq 0x2004b241f9 GP (Uq AL Be (Uq 0x6c7e87c Gt (Uq AL Be a4))))))))) 25 46 0x25332a406204116be8c0a02088cf450b027d4c30129a254b509005346629508b6280267c292a4c19840ca0b0e68b1b85d88804d34341ce2ab4460b3306802d1a4289513023e2a1869fb692b738039803f82684a21a89c0218093bab2c3bc7a2960982a1c01b3d0b14d21226011f1c0d34f654b150a02195aac58c250106a866d4813094380a67cd3026118aa316c03e6a49708c350a0715f166691046183286839cf492e91842840e2beba3924904cca120df0a90a93019e10db9b602ea6144100499544b50802534ca9643050031a52d4a4c6a1401b3e1521526033c461b4361de530584c2a140c32e7294a4d42209555646910461862e0869c2d6e4c11044f8d202732a5b040131668952d90b000c8e248902765090724546f09804302b8e1b617c7e1a6544c08d8e04da75a12516650086a8a6d4d241362a0867c5578431503063681668d2208c3012a2e0869ca99c41c1a001b52c404c2b04016be54cc2891b000c962208c3009a286839cfe2a8c218e88b8619f32a896a1100a6
lemma LM:HJ 171978 11:=Us [(1055981567,11)] (Uq 0 Ga a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LN:HJ 318380 11:=Ut [(1009778926,5),(1029574158,7),(1039068896,8),(1054932976,9),(1069543679,10),(1071644431,10),(717247744,4),(779093879,6),(787511159,8),(795281264,6),(886090250,5),(917549243,7),(919649035,7),(921746363,9),(962333708,5),(980422109,7),(987815376,7),(988863965,9),(997002704,6)] (Uq Co Be (Uq 0x6f278fc3c0 AW (Uq 0x224c99e9c06b6 GX (Uq 0x764e4172e1f213b Bh (Uq 0 Kx (Uq 0 Ky (Uq 96851 Ap (Uq Dp Ct (Uq 0 DX (Uq 0 Ct (Uq 0x6955ac7 B9 (Uq BH AA (Uq Da AS (Uq 0xe2603524dda36 AX (Uq AL Be (Uq CB AA (Uq 0x36da6930b08 AS (Uq 0xa4a2e2ad3619 AX (Uq Bz Ct a4))))))))))))))))))) 31 38 0x42642a52c840b86a43603272497011c0960950600bb99d28f00b41480e82006ceceaa65d0443d000070f7c492129700af825a581bb21388b3d14461e3501a300fbc4a11c730ab101320afba4b5347003b101821af851e251cba1a50c0119d7dbabaf017865080d1d05cd545c0b020101ae9226c8e3804b0201a1b39226c8e3804a841616138a9734c08c0544e033309d7a2cd94688d890c08c5eb5e239c05b1013220bad35c0741000c2d549e271a4428802ab5343a1c805010d55a68b438098041caf49e7a29074200674175d3af4e00e84028e82ec95338a80510035ab1619108a020a9a254b60500030d53828684048049aa7050d0400990354e0a1a0400154699544b2a114000d53828622001981a654b19004c00b2a6731019000595339880c0802cca96c08040616654b50820280b2a672840015059562d08190082e4e162a0001b206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LO:Ae 354036 BA DS 11:=Ut [(1006497659,10),(1022260096,7),(1040119741,10),(1047559134,8),(1054832670,8),(1064337407,10),(715456832,4),(766935469,6),(779106766,6),(786905536,7),(795885039,8),(804765167,10),(920344598,6),(921393856,7),(939253495,10),(961569817,5),(985465690,7),(997224315,8)] (Uq 0 HH (Uq CQ AW (Uq 0 Kz (Uq 0x7ce92aaf4baae34 GY (Uq 0xc5ddb7987e4c18 DX (Uq 0 KB (Uq 3044 Ap (Uq 0 Ct (Uq 0 Ct (Uq 0x7bb9e68c3 AW (Uq 0x3627c0ecece3cea DF (Uq 0 HG (Uq Dr Ct (Uq 0x54d0deb52b7 AA (Uq 0 KA (Uq Bo B9 (Uq 0 AW (Uq 0 Jd a4)))))))))))))))))) 31 37 0x144f8ae701a81034293e8899380a81e906802d3e31c9acc05c064a4217cc565c0a4420484e952c09e1501918a5281395254863c06064318c13952549833018a40294b395230e6300a8860294b396a48f00903950b02c139226c8e3804a820a82b39226cf00903950b5801394f1697418101495324aa2e91080702a4a7386812014e05554e6050140414055f2a9e60540611180633e630545418040294abb254ce2a148000d52e69242238002a58162d060620034ab164a0a0c020699550b41410050d52660a81029401a68152c944240034ab164918a40006a9c1432214a000d53828621000529a68152c3210060346b1a4854a008068d634905809080d2a661409006301a654b61118000b32a5a442048059533922002502cca9631080601654ce18800310b32a5864008c05
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Tk:List Nat:=As
abbrev Tl:List (Nat×Nat):=[(BR,11),(BJ,11),(Bk,11),(32235758,10),(24577911,9),(B7,9),(24999687,9),(32435936,9),(BK,9)]
def Tw:Nat:=0x34c3c050012562460f034004e4404685a84f087b1a033ba3c882a088222e222338a9153cc4f10caa0aab367a304c11044d48c066869302b0660945c1456688238b02611d4d0114e4247059011250a10b13011810d5c1546e984e262219a1a0229a1510a8b9846021d5c1556f149a6e26352103943a61d888ae8089cea20204446b992400141ae6280c0048a26468b013eaa80aa4909890da1a002733d142c09ea6802a50a90a93019e10c7a660775d62c4c0c004c9c6d20c200ec0e5810c7e250f6062c0deca01040622d118e0ac8401ce48c240982203a382314d4c0c088046491c2c90028399402800a4b133ca04d0053916581085a5341452468b72544c08ec608cd3484c486e160203928b05c1f13540128d4a26112b22a0394d818000453028080910a88545cc4c0232bcaaa1789042531f1030ea2983b9ddd900200c4d7c5c603e060304acc80d1000d434dc2ec2304a3a620734244344c0440473d31039d1824800894605010124a99c7064002c0cac01a787900386aac6ee85211a42248470083dcc15df69590910d13008eae0a2b7c500600611cc94000c0d6721140b0382a8c90a9bc26010c15474cc0ee8911a3d8b013ea680aa7bdca472038019a19d8278a00c0c0247586cc8a68089c8a228fc27a9a00a946d2129700c980e0d41dd6f940050502316608602825d900200a2da3052020113b4689513023aaa282cf3666d1211c386a6e804d162347b16023d4d4054d30ec68560608cd26e26130d0ce262804d744b0a2600a0e
abbrev TG:=UR 26 71 Tw
abbrev TH:=vb3 Am 8613304
abbrev TI:=f8 Tl.length
abbrev TJ:=u7 TH TI (l4 12 Tl) 12 [] Am (l6 Am 8613304 Tl Tk)
abbrev TK:=TJ.flatMap (fun s=>u9 Am TH TI 11 (true,s))
abbrev TL (l:Nat) (s:Bool×g7):=!hy (l-11) TG Am 8613304 24941127 TH TI l s.1 s.2.ls s.2.pz s.2.ws
abbrev TM:=US (UQ 26 71 Tw) (vaf Am 8613304)
lemma Tm:TM 96:=by decide +kernel
lemma Tn:TM 64:=UT 32 Tm
lemma To:TM 32:=UT 32 Tn
lemma Tp:TM 0:=UT 32 To
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Tq:ruleQ Am 8613304 26 71 Tw:=⟨by decide,by decide +kernel,Tp⟩
abbrev Tr:=US TK (TL 11)
lemma Ts:Tr 84:=by decide +kernel
lemma Tt:Tr 77:=UT 7 Ts
lemma Tu:Tr 70:=UT 7 Tt
lemma Tv:Tr 63:=UT 7 Tu
lemma Tx:Tr 56:=UT 7 Tv
lemma Ty:Tr 49:=UT 7 Tx
lemma Tz:Tr 42:=UT 7 Ty
lemma TA:Tr 35:=UT 7 Tz
lemma TB:Tr 28:=UT 7 TA
lemma TC:Tr 21:=UT 7 TB
lemma TD:Tr 14:=UT 7 TC
lemma TE:Tr 7:=UT 7 TD
lemma TF:Tr 0:=UT 7 TE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LP:Ae 8613304 Am Tk 12:=bigZ 1 26 71 Tw Tq (d:=8613304) (g:=24941127) (j:=TH) (f:=TI) (h:=l4 12 Tl) (e:=Tl) (by decide +kernel) (Uq 0 F2 (Uq 0 KG (Uq 0 F3 (Uq 0x4c9997337e5 FK (Uq Dp Ec (Uq 0 Hc (Uq Bz Cv (Uq 0 Jl (Uq 0 Jm a4))))))))) (beginZ 0 TG Am 8613304 24941127 TH TI 9 TJ (by decide +kernel) TF)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Id:HE 16163594 12:=Ut [(16224255,11),(16711623,11),(16744440,11),(12300507,10),(12432923,10),(14125933,9),(15526918,8),(14637928,8),(10195017,7),(15393158,7),(11478160,7)] (Uq 0 EK (Uq 0x178015adf3c3bf3 EK (Uq 0 KH (Uq 0x35e2cdaab2 Dk (Uq 0 Hr (Uq 0 Eg (Uq 0x6c7e87c AT (Uq 0 IR (Uq 0 E9 (Uq Bd CX (Uq 65541 E9 a4))))))))))) 25 3 0x9942c9802425d464400062ea35008011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LQ:Ae 11232993 AJ Gp 12:=Us [(11480416,8),(12533216,10),(12877841,5),(14078997,8),(14605335,10),(15008544,6),(15198009,10),(16090045,10),(16481216,10),(8815617,5),(9374816,6),(9732101,5)] (Uq 0x4cc51fb CM (Uq 0 EE (Uq 150 BL (Uq BZ Ca (Uq 0 J4 (Uq 8736 Gz (Uq 0 J2 (Uq 0 J3 (Uq 0x53bab781bb EE (Uq 61 CH (Uq 96851 CI (Uq 150 BL a4))))))))))))
lemma LR:HE 10953697 12:=Us [(16645695,12)] (Uq 0 EP a4)
lemma LS:HE 13060817 12:=Us [(16511487,12)] (Uq 0 Lc a4)
lemma LT:HD 27699009 12:=Us [(BK,12)] (Uq 0 Gi a4)
lemma LU:HD 27699521 12:=Us [(BR,12)] (Uq 0 EP a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LV:HD 27699569 12:=Ut [(18419713,5),(19735042,6),(20853552,8),(20919091,10),(27171216,8),(28224160,8),(28773307,10),(29012144,8),(30130380,8),(BJ,11),(31854304,7),(Cm,11),(Bk,11),(BS,11)] (Uq 0 BL (Uq 9418 Df (Uq 0x5096e6b Cb (Uq 0x363f97f48a ED (Uq 0x4ff1935 Cb (Uq Bp CM (Uq 0 EC (Uq Cl Cb (Uq Cj CN (Uq 0 KI (Uq BG CX (Uq 0 KJ (Uq 0 KK (Uq 0 KL a4)))))))))))))) 26 4 0x1cca8001811732880880453285c5404025cc61101011
lemma LW:HD 27765108 12:=Us [(AZ,12)] (Uq 0 Gj a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ie:HE 1321958 12:=Ut [(16224255,11),(16511487,11),(16645695,11),(16711623,11),(16744440,11),(15723958,9),(12027611,8)] (Uq 0 HI (Uq 0x7e43b415645fa0 Cy (Uq 0x976620660c8097f F3 (Uq 0 KQ (Uq 0 EL (Uq 0 Jz (Uq 0 IT a4))))))) 25 25 0x23646d092e84751803f9ac9121da0001ba4892248e00ee0007f34d2208a230e587802cd14268470840ac182379a7217d883849024e25f03dd0a2404c08c15c584369d1a80002914cc0000c91cda922610650907367a285813ec6c00922a26027421815c58c369a2a23221c38044b0f407ba2422622423038f27188bc488911227870cce381347154822801db0241cee44580021acda242387812587803de39b5244d4c44a24a6a0000a47fa50b42903f80017ce8cc0000c9744282800d66d1211c38092c3c01ee9888c07680806e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LX:Hk 576871 12:=Ut [(Av,11),(Ay,11),(At,11),(784091,10),(AE,10),(946614,9),(899629,9),(1008120,8),(1027640,8),(1036224,8),(938374,7),(891397,7),(618569,6),(701458,6),(841988,6),(846112,6),(876904,6),(942512,6),(895528,6),(961584,6),(771776,6)] (Uq 0x1f983973fc2 Bi (Uq C8 Bi (Uq 0 F5 (Uq 0x3054bbf58 Hp (Uq CR Hq (Uq 0x7c5b605 DY (Uq 0x7c5b605 DY (Uq Cp Ca (Uq 0xa27241 Ca (Uq 0x4c25874 BW (Uq 84763 A7 (Uq 84763 A7 (Uq 1688 Dt (Uq 1688 Dt (Uq 337 DT (Uq 337 DT (Uq 24195 EU (Uq 0 Du (Uq 0 Du (Uq 24195 EU (Uq 0 AU a4))))))))))))))))))))) 21 48 0x67a28da2c09e9816cdbd18d4ac2f8c09a6de8c6a5617a604b34346548286f047ce26d74346548286f047b705b74da288a2c09ecd02cd9b22417013c04f30fc4d18d4ac2f9441a48c6a5617b300b246352b0bb940392b259285da821c91a2cc6f0173661acdd7a62a2f44095edd7a62a2f84099edd31f2a2f84099edd31f2a2f44095e924a241de1c4124924130ef01e0937d14451604f8c0da6df451145813d302d9a51f8982e4d02c928fc4c171461a4947e260b52c072453f130a950c393f4c5488be10267bf4c5488bd10257ae91e4f080339748f2744015ca8a8c0760d80ec8e09090e81f80ba9330521603329e101011cc700602ae63800611731c00288b98d030055cc6812022e63408215731a0408ab994812045cca40302ae63200a1573190048aba8c510045d46182022a61240245305082246d2a020765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LY:HD 10505500 12:=Ut [(AZ,11),(Cm,11),(Bk,11),(BS,11),(BR,10),(BK,10),(BJ,10),(32304640,8),(31919854,8)] (Uq 0x7e2f0dd8ea9a10f KD (Uq 0x75436a73362e8c EI (Uq 0x3608e25c27fdee6 KE (Uq 0 KR (Uq 0 Kf (Uq 0 Kg (Uq 0x87f37799fc78293 FW (Uq BG AH (Uq 0x19cb8bd1902 GJ a4))))))))) 26 32 0x224844908701038393667770da124425884a1700239eceea0da148429099211c020faeabb0da12442489c010e024fa70bbada2936e4545904eba33905d242ec9211c39d25d804d2426c891e017d207704d19a102142142e7a7801ae9710211211209f6c076174244245c0670496cee00bc9124491c01dc1dc01392248923803ac02ec2724491247007383b804d1219b1121e003dd01dc2ecd9120890f001ee80e0f7a54c6d098850f8f40f90ba2433644823838f277005d1219b1121e003ed02ec2e890cd91208e0e3a5a1a1742431b2120b8047db05d85e1231b4242e0239d41c1ef8d90910917011cec0ee1742431b1090b8047f677005d3b42885170339b03984d564488911c3cba03834d362b48911c389905d84d36448ad1e007b477004ee45480100da3606000114d8180004a348004811d90410014d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma LZ:Hk 496012 12:=Ut [(Ay,11),(At,11),(749787,9),(899629,9),(995391,9),(779992,9),(912232,9),(957446,8),(1003975,8),(1027640,8),(1036224,8),(667666,5),(610369,5),(627201,5),(697360,5),(829472,5),(639552,5),(755200,5)] (Uq Bz KF (Uq 0 HK (Uq 0 Bv (Uq 0 Ha (Uq B6 Di (Uq AP Bv (Uq AP Bv (Uq 60553 Bg (Uq 0 IZ (Uq 0 I9 (Uq 0 Ja (Uq 0 Bs (Uq 0 Bs (Uq 180 B8 (Uq 31 Bs (Uq 31 Bs (Uq 31 Bs (Uq 0 B8 a4)))))))))))))))))) 21 35 0x6fc9510c30032c436f6dfa5421860065886ded0a8ddc8546f05cf76d16ec58890890b009fd431eede7a4a3807b1451346352b210bb30139b5cc31042482fea08f767e4547e0b0007b96d175f452c0bacc069228ae451604ed430e685442a3782e7bd6d1694fd6052a6189457e4c50a861c99e8a228b027d380d36e74603b821895ce6043150543761a68a6c562db544124a3f2c05caa2892288a2c09dd30c49748f2762801d2492704e6007ee46211f0be9806925128e01ea0b43aecc321c37209cfd2931db1402ed91458008bb208104c54e4400492a673460125d51008a22ea8404311764104c08baa08124568c324008a60a1044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L0:Hi 442390 12:=Ut [(916411,11),(982493,11),(718165,9),(643843,8),(875018,8),(766071,8),(709893,7),(742918,7),(941068,7),(714064,7),(705792,5),(837888,5),(738816,5),(936960,5)] (Uq Bz DO (Uq 0xd3adb67e37 Cc (Uq AI Bv (Uq 3044 Aw (Uq 63516 Aw (Uq Bo CY (Uq 63516 AV (Uq 24195 AG (Uq 3044 AV (Uq 3044 AV (Uq 0 B8 (Uq 0 B8 (Uq 61 Bs (Uq 0 B8 a4)))))))))))))) 21 34 0x21218d88485c023faf076d146d228b027ab4157450ff2684909ee415ee891163e88a1e5e3a85d287f2d89c13a213774d231609ae510b2a3e5c985a10559a1510a8de0b98986bd555d1219b1121e003de3b85dbc94700f5282aca5a63617008f7cee166f3d251c03cc9909aba4109213831720af74a3f2c1305a65509a5928f8e01d62a84d14ac7c5826b54126964a3e3807c98193451147e2c09f2e064db9d180eb11424c592e0890b009fd683ae8a369145813ae5509a29b158b572a04914ac885ab9502524248e00eb01772bd2918075809b92678b1c221194b098545c0c73b204088b5d50811122a7488004754401908baa100a8454c6000c9460a8084
lemma L1:HE 14075532 12:=Us [(16744440,12)] (Uq 0x2d42471061aff80 Gl a4)
lemma L2:HE 2911046 12:=Us [(16711623,12)] (Uq 0 Gm a4)
lemma If:HE 1855365 12:=Us [(16511487,12)] (Uq 0 Ib a4)
lemma L3:HD 5818893 12:=Us [(BK,12)] (Uq 0 Ib a4)
lemma L4:HD 6081453 12:=Us [(Cm,12)] (Uq 0 LI a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Gn:HD 11310913 12:=Ut [(19735042,6),(20525059,7),(23748704,8),(24313975,7),(27828224,5),(30330048,9),(AZ,11)] (Uq 674 Gy (Uq 63516 AG (Uq 3044 Aw (Uq By CJ (Uq 61 BU (Uq AL BN (Uq 0 HN a4))))))) 26 11 0x3648fc40c008a30d6290bf882382cad461282fb1200bb223e242ca98102c9ce0a07286060b230d64a0bec4202ecac844a176a2060b29e1020008e28f00818094688911c34a3627049ba2180ed040c16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L5:HJ 6740878 13:=Ut [(1006493149,12),(1040117486,12),(1065291775,12),(1069543679,12),(1072693232,12),(787511159,11),(1022422766,10),(998051293,10),(935047355,10),(1004395789,10),(1039068896,10)] (Uq 0 K6 (Uq 0 K7 (Uq 0 K8 (Uq 0 Gb (Uq 0 K9 (Uq 0xdef225c141d83 F2 (Uq 0 JU (Uq 0 Hn (Uq 0 FM (Uq 0 Ho (Uq 0 JV a4))))))))))) 31 42 0x57269209a86100556854854980cf118a9d00555e14a3031c2082ba1e13231744911244381e707270ba1a1978d254de4c30c1019ad15459f84c550282a5a15215378230218d6060677854854b988c0863d198185d2a230430d7030a0aa92fa593088644c80a2136cbc5850343200284d1515f2262c002e541215574546f498843029858484d5e2b44895130235a8a40c2ebfa54460861ad0c0ccc1385642d26011c0835342a8aaf1db1b22c10112285442a2e61180876b303305db7a4a1c007001b81dcc017b7b2507001800e7003a83df6dc921c0070019c0eec017cb66db1070c00387041b83ae891302204606e161405538a930230430550b090999a5888230c02685064069ef230a85027801912b9f101150830ea63381985d9c84502c1660620933908a0581c0aa212dc44120d01c0189a4e75f11c7409a081c1c26cf460a82a0581819cb788c150540b03033929804000a84b3208801401aec4010007036cc842006006b9900a00044d751011011022ea2020222035940240050232804080c04
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Ic:List Nat:=As
abbrev In:List (Nat×Nat):=[(20251395,8),(23265382,7),(23529062,9),(29077691,9),(B7,9),(31382992,9),(BJ,11),(32104462,8),(32370190,10),(32435936,9),(Cm,11),(Bk,12)]
def Js:Nat:=0x84863642417008f730077fa288a3f09e72640348544ae260118087cbc0ccda1510a898067821f2f033368d48589808c086ce0cc5b42a2151300cf0439b8199ed8d88484242e011f6a1617b5b4a3f2c05a283035d0a88545cc23010f978199b42431b1090b8047b9803bed14451f8b2ac0aa1a67a285813ab02a8699e451604eac0aa1a425084a10e42e0041fb3a19bb450cb2285909fc3801d74484485c847013c9e00eba242122e823812ccd805dd1432c9a12427d8c805dd1457228b027350303bab914451604e6a060774548b1f858ae2aa0695488443fc401c164a2d1305a30330590a210a21322103c13c7d33f8368b72250b80238025e66ea86d7e9c2489c25510307ba1c8469089211c020fe30aeedabd21426423830e8c826edbed7228ac3994d900ba9d10a898056021d9c299b6854958980ce08797819174fd132287d117a81aa17453f2b1609e4e0044d142285909f93801d667c46844847061e1c20edab8448fe13825550307ba1210908485c023ee6c02ee970890d911209fac0ba17547c985c16060593b46895130239a8981dd374588d160239a8191dd1436caf16427b88033dd142bc8b16427b18033dd1a2144c0cc23e1c0665d0a92b17219f978191642a2151730cf043e5e0665dbd39284c338581817451147e2cb4b00359b6491387385a18166f4a1c03b2033059bd7918b40e680247744c33b119087070d8d845dd0a92b1722602372f0322e944e3807989009925a1150dc88c823dd40c9ee850c595a11209fd3401d742862c850d904fb9a00bba24de471604b39230134288517033ab06a85911f12162a060564a8bd2c04307715998136d5152c0430ba959981366d0b260460d63d322134d261b110aa323204d20fc94780f91a081357453f2c0a8a8181cdbd7894700e68060736f4a130cca4c8059bc944c32a40aa164a3f2c05a303305aba822489c30b1900bbca3da51c839c0019e7bcc588a48a0092a7964e0640224bf551245817aa8086ce942004a0e407446866ddbd38944c332932013482723150eca68804d1457228fc599c99009a679c244801464bac589c0880492eb16264202064b1e583848a0092c7960e0a03024de6e4a2619c2c0c09a29f9609854540c0e6ba4687070202936c490fe3c01fa40bb09ca7e4c2a27003252449124700738003bcd54cc883fc401c126f4a271c039a0181cd5a23e242c540c0a69d11f12162a06053a953cc30030349122247f11c3cec68604d48ac74341709b20134da28ae45164d40c0e6ae4d91458139a8181cd123348919c1ce968604d0863210d417da80509aa2a3c603c84804bd58bcb4600f099018f4a27110ce162204930885c278501c125e4a3d25039a0181cdb55cb04c2a2a0607352271d19a0802ec91c451404e6a044726fa288a2c09cd40c0e69b451147e2c9a8181cd0894502e6a0207267a6c8a2c09cd40c0e6cf572285813b283034d596182628260326c91ec400c114cf2a948081194946032c02a83a525380c680606e8ab098a0a8181b923050e88040cea730281011590c040406553a10020114e280200475160400245cc50122011731200003c54c6000064731020088c54c000c0c4
abbrev KU:=UR 26 131 Js
abbrev Pt:=vb3 Am 14048442
abbrev PD:=f8 In.length
abbrev PE:=u7 Pt PD (l4 13 In) 13 [] Am (l6 Am 14048442 In Ic)
abbrev PF:=PE.flatMap (fun s=>u9 Am Pt PD 12 (true,s))
abbrev PG (l:Nat) (s:Bool×g7):=!hy (l-12) KU Am 14048442 19505989 Pt PD l s.1 s.2.ls s.2.pz s.2.ws
abbrev PH:=US (UQ 26 131 Js) (vaf Am 14048442)
lemma Ip:PH 160:=by decide +kernel
lemma Iq:PH 128:=UT 32 Ip
lemma Iz:PH 96:=UT 32 Iq
lemma IA:PH 64:=UT 32 Iz
lemma IB:PH 32:=UT 32 IA
lemma IL:PH 0:=UT 32 IB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma IS:ruleQ Am 14048442 26 131 Js:=⟨by decide,by decide +kernel,IL⟩
abbrev Jb:=US PF (PG 12)
lemma Jc:Jb 60:=by decide +kernel
lemma Jr:Jb 58:=UT 2 Jc
lemma JE:Jb 56:=UT 2 Jr
lemma JH:Jb 54:=UT 2 JE
lemma JI:Jb 52:=UT 2 JH
lemma JJ:Jb 50:=UT 2 JI
lemma JR:Jb 48:=UT 2 JJ
lemma JS:Jb 46:=UT 2 JR
lemma Kj:Jb 44:=UT 2 JS
lemma Kt:Jb 42:=UT 2 Kj
lemma Kv:Jb 40:=UT 2 Kt
lemma Kw:Jb 38:=UT 2 Kv
lemma KW:Jb 36:=UT 2 Kw
lemma KX:Jb 34:=UT 2 KW
lemma KY:Jb 32:=UT 2 KX
lemma KZ:Jb 30:=UT 2 KY
lemma LB:Jb 28:=UT 2 KZ
lemma LC:Jb 26:=UT 2 LB
lemma LL:Jb 24:=UT 2 LC
lemma Pq:Jb 22:=UT 2 LL
lemma Pr:Jb 20:=UT 2 Pq
lemma Ps:Jb 18:=UT 2 Pr
lemma Pu:Jb 16:=UT 2 Ps
lemma Pv:Jb 14:=UT 2 Pu
lemma Pw:Jb 12:=UT 2 Pv
lemma Px:Jb 10:=UT 2 Pw
lemma Py:Jb 8:=UT 2 Px
lemma Pz:Jb 6:=UT 2 Py
lemma PA:Jb 4:=UT 2 Pz
lemma PB:Jb 2:=UT 2 PA
lemma PC:Jb 0:=UT 2 PB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L6:Ae 14048442 Am Ic 13:=bigZ 1 26 131 Js IS (d:=14048442) (g:=19505989) (j:=Pt) (f:=PD) (h:=l4 13 In) (e:=In) (by decide +kernel) (Uq 3044 Aw (Uq 63516 AG (Uq AL BN (Uq 0 Hh (Uq BH DJ (Uq CB FJ (Uq 0 KP (Uq 0x26b3c6d CY (Uq 0x1d7af435422 Hl (Uq 0 Jy (Uq 0 KO (Uq 0 HT a4)))))))))))) (beginZ 0 KU Am 14048442 19505989 Pt PD 10 PE (by decide +kernel) PC)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L9:HJ 34003854 13:=Ut [(1000198157,9),(1006493149,12),(1031671534,9),(1035919598,9),(1038020110,10),(1055981567,12),(1065291775,12),(1069543679,12),(1071644431,12),(1072693232,12),(779093879,8),(915451915,7),(928713483,9),(935047355,10),(939244475,12),(993853661,9)] (Uq C6 BD (Uq 0x6ac6c414bd567ecc0 HU (Uq 0 Bh (Uq 0x168245e0d4e5339 Bh (Uq 0x3e01affddfcd0f2 FZ (Uq 0 Ld (Uq 0x9a17f5dc1b4ddd6391f9 Gb (Uq 0xcae648ac3785fb903b3 Gb (Uq 0 HV (Uq 0 HW (Uq 0x333a8451c03 GQ (Uq Bo AB (Uq C6 BD (Uq 0 Kb (Uq 0 HU (Uq CS Cv a4)))))))))))))))) 31 36 0x228db4589c12c280486de24af469700a6c3a8005e1510e8da482421da90c09dda286d9342484fb084805cd5d4709212427b8400c1e68a1b6448b413d520a00f3a5a848848b808e7a383805e1231b2122e0239d20e00f76364241090b8047ec740036ec6c84821217008fb8d8005df5de283019c0a0c013659b4260cba0d8002d6f244a3806d068004ce1231b2122e023b63a001b7848c6c848b808eb8d8005dd1248dc5c0238096b877040bc444545e4438193241c05ee8492e0081c2780928a41c1dee8492e0081c2480ba89401ddef4b50910917011db1d000dbd2d4244245c0475c6c002eeaea384909213f42a001b3ef8e6d49134944202669b2244488e1e4c36001735b493807281dc0024a49fc7106803c50024af367228421c01dc800c0b3cd2288a3c019d00e0073b69247007582c02c250b5ba55084c2f15100270b5ba99084c1f0c880268911223870124c3600173945a290768000275d2892740e910004dba8d200000925989400c000d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ma:HD 1469326 13:=Ut [(24577911,11),(29077691,11),(B7,11),(25065328,11),(BT,11),(Bk,10),(28025002,7),(30130380,7),(30264332,7),(24446727,7)] (Uq 0x482165ba401 BP (Uq CS EH (Uq CS EH (Uq 0x54d0deb52b7 BP (Uq 0 F1 (Uq 0 Kc (Uq Bq AB (Uq Bq AB (Uq Bq AB (Uq By Cn a4)))))))))) 26 27 0x679145813aa8282eabc952e08c18a920aabd2d6364245c0475cd805df7918542817819168a9152f08c10d8781997469286e26a3822a590a88544c023010ece0ccd742a2151bc0cf08cab82aade1231b2122e023ae6c02ee84863621217008f7c7700bc57e4c50694142515fac14130055921510a89806784659c199af4b50910917011db3a01b784e21088522f808fb943abae8d2208c3012a2e2064edc8d360dd4e04552491704e0d02d31d40270a2165c8ce109b998827244f9e01e09343b804dcc42022211762080088d6cc41c0021173202801145cc4080a211a301801111d440401611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mb:HE 1567430 13:=Us [(12564187,12),(14405997,11),(15425968,8),(15559728,8),(15625600,9),(16224255,12),(16645695,12),(16711623,12),(16744440,12)] (Uq 0 La (Uq 0 BF (Uq Bd AH (Uq 0x5096e6b AH (Uq AP AM (Uq 0 Le (Uq 0x5a091db9be7314c Lf (Uq 0 Lg (Uq 0 Lh a4)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev PI:List Nat:=As
abbrev PJ:List (Nat×Nat):=[(BT,12),(25065328,11),(24577911,11),(29211403,9),(B7,9)]
def PV:Nat:=0x451147e13ad28286914451f84e786601a451147e2ca9802ae914451f8b26a0607a42a21513208c043b733306d0a88544d023010edcccc1b4ee8508589808d6e6620da162de4244c023b732306d0a88546f023010ece0ccdb95d42a27011908756d905ed8db18db0870081c0e06d6ec2f687211242248470083ed4ec2f6cf450b027cac0c0b33d142c09eb2a802cdd7262a0e68004734a210a42107f54003669429108420fd98005cd368b230b0235a54409c2a42a4c04604765e0665e1521526023023ab6a82af0a90a93411810d97819978548549a08c086adaa0aba1221a26022023b731305d0a90a13011810db99902e8588489808808ece0c8d74144544804c047670266bc389514223830d104cdbc688d11223860b10a2bbeeb1621180d0257aa58426025092262262243c006bc3b105dbd7894700ea400ab3848c6c848b808ed9d00dbc246364245c0475cd805df7ca380cc80cc12de9498c310330493722423a20c385474326ecf459185811ad2a204d9e8b228b0253c32209a2433644823838e8e806dd1219b22411c1c6c6c02ef3e5e90c280c288332de7cbd218c050310663bc4e44a4704187068e8665d1511910e1c0225474136e8a88c8870e011263641778ac8b48e0830c0c5ce0cba542342042c027da8115df6c92248e00ed0d00d9ed924491c01d61601738b462c131d19104a64a753170165c72209a2511c88387004e4c6e82ef4b50910917011db3a01b7a5a848848b808eb9b00bbe3d31688e04183038f03aaf5646910461861e0264eac8d2208c30a5a20a9a386d9242484fd1500d9a3488230c04a878099346910461809496882a69e259044e18c88066cd16451604eb8a88126d21da0001b16d21d60001718a452c133303303964890ea4a000e9511a21c790e4c20aaf3d983c3202a283b560f18406640eb0a140c0cc094ca140c0cc094a48486a928203912224470e024a8e806cd12224470e02498d805cd1161216386400eb3148050046cc52001811a328000292cc86000c11a318000191d44282401175109082045cc80804c117620103204728000cc04
abbrev Qg:=UR 26 86 PV
abbrev Qr:=vb3 Am 1469886
abbrev QC:=f8 PJ.length
abbrev QF:=u7 Qr QC (l4 13 PJ) 13 [] Am (l6 Am 1469886 PJ PI)
abbrev QG:=QF.flatMap (fun s=>u9 Am Qr QC 12 (true,s))
abbrev QH (l:Nat) (s:Bool×g7):=!hy (l-12) Qg Am 1469886 32084545 Qr QC l s.1 s.2.ls s.2.pz s.2.ws
abbrev QI:=US (UQ 26 86 PV) (vaf Am 1469886)
lemma PK:QI 96:=by decide +kernel
lemma PL:QI 64:=UT 32 PK
lemma PM:QI 32:=UT 32 PL
lemma PN:QI 0:=UT 32 PM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PO:ruleQ Am 1469886 26 86 PV:=⟨by decide,by decide +kernel,PN⟩
abbrev PP:=US QG (QH 12)
lemma PQ:PP 105:=by decide +kernel
lemma PS:PP 102:=UT 3 PQ
lemma PT:PP 99:=UT 3 PS
lemma PU:PP 96:=UT 3 PT
lemma PW:PP 93:=UT 3 PU
lemma PX:PP 90:=UT 3 PW
lemma PY:PP 87:=UT 3 PX
lemma PZ:PP 84:=UT 3 PY
lemma Qa:PP 81:=UT 3 PZ
lemma Qb:PP 78:=UT 3 Qa
lemma Qc:PP 75:=UT 3 Qb
lemma Qd:PP 72:=UT 3 Qc
lemma Qe:PP 69:=UT 3 Qd
lemma Qf:PP 66:=UT 3 Qe
lemma Qh:PP 63:=UT 3 Qf
lemma Qi:PP 60:=UT 3 Qh
lemma Qj:PP 57:=UT 3 Qi
lemma Qk:PP 54:=UT 3 Qj
lemma Ql:PP 51:=UT 3 Qk
lemma Qm:PP 48:=UT 3 Ql
lemma Qn:PP 45:=UT 3 Qm
lemma Qo:PP 42:=UT 3 Qn
lemma Qp:PP 39:=UT 3 Qo
lemma Qq:PP 36:=UT 3 Qp
lemma Qs:PP 33:=UT 3 Qq
lemma Qt:PP 30:=UT 3 Qs
lemma Qu:PP 27:=UT 3 Qt
lemma Qv:PP 24:=UT 3 Qu
lemma Qw:PP 21:=UT 3 Qv
lemma Qx:PP 18:=UT 3 Qw
lemma Qy:PP 15:=UT 3 Qx
lemma Qz:PP 12:=UT 3 Qy
lemma QA:PP 9:=UT 3 Qz
lemma QB:PP 6:=UT 3 QA
lemma QD:PP 3:=UT 3 QB
lemma QE:PP 0:=UT 3 QD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mc:Ae 1469886 Am PI 13:=bigZ 1 26 86 PV PO (d:=1469886) (g:=32084545) (j:=Qr) (f:=QC) (h:=l4 13 PJ) (e:=PJ) (by decide +kernel) (Uq 0x2a729d45215673 Gg (Uq C7 Dn (Uq 0x3fe9f1cefb4 Dn (Uq CT DH (Uq CT DH a4))))) (beginZ 0 Qg Am 1469886 32084545 Qr QC 10 QF (by decide +kernel) QE)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev QJ:List Nat:=As
abbrev QK:List (Nat×Nat):=[(20316976,8),(22414672,7),(22480213,9),(22893829,8),(23881216,7),(24735751,8),(24999687,11),(26610064,8),(27724458,9),(28092928,8),(29822156,8),(32370190,11),(AZ,12)]
def QV:Nat:=0xe63c00040aafd3a5a1302729524135330300011cca028009542a5bc8509808daeaa80bb6b942c580441cda478b0541047398c040016a9e9183b8860960f02566aea2a458b0136582646ee6501000caa3b0924239083832386a1bd773190101045753088542e1cc880f468851bc5c132aa8a0b3450de1bc4602f1d544134d231f16cb0488494e42000444a88c1dc430d68aaa0b36ea5498230d455141668b1ba4c09a11d2d811a6fd31517a42a0072122562143f85ceb06c85d1457228b0276c66009bf4c545cd08c01c85442a37819e1199e9990bb9944000c2a85442a3782e6119970999ba39b120de3a2201c85442a3781180875d5505ba122562142e023eb06c86db5ca16584400e42488251bf021c052f3d7721b4a88c10c35a1a82ac90a88546f04c010f8e19997751b0002055cca2020215448bf22c450f36817217751a2200055243fc921e00fd20585dd142287f16427da55805d4e504000456f21610d0b8043f287235d09321284250ff02e0eb06eaedcca088800d6f25130cb0b00349966d1605f2c1521276221f0905d8b0023d748f27481400e5fa7496260c692aa0268d2d898274d4504929e1020008e63800808aa9c4800408e650100448a148429099219f8471b6abb0db994400242a824841243ffe249e08717d7707da384909213ec8c2c2c8d3f9286e26d315404dfab46586c511411ecf461dc6a2a82aa82bd4e4804004459145812d65440592e5b13027158129273288002855cc620002354a3725130cb0b0034d09421684290f9c2e0da85cded4b4c6c4242e011fd9dc017
abbrev Rf:=UR 26 70 QV
abbrev Rg:=vb3 Am 20983574
abbrev Rh:=f8 QK.length
abbrev Ri:=u7 Rg Rh (l4 13 QK) 13 [] Am (l6 Am 20983574 QK QJ)
abbrev Rj:=Ri.flatMap (fun s=>u9 Am Rg Rh 12 (true,s))
abbrev Rk (l:Nat) (s:Bool×g7):=!hy (l-12) Rf Am 20983574 12570857 Rg Rh l s.1 s.2.ls s.2.pz s.2.ws
abbrev Rl:=US (UQ 26 70 QV) (vaf Am 20983574)
lemma QL:Rl 96:=by decide +kernel
lemma QM:Rl 64:=UT 32 QL
lemma QN:Rl 32:=UT 32 QM
lemma QO:Rl 0:=UT 32 QN
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma QP:ruleQ Am 20983574 26 70 QV:=⟨by decide,by decide +kernel,QO⟩
abbrev QQ:=US Rj (Rk 12)
lemma QR:QQ 84:=by decide +kernel
lemma QS:QQ 77:=UT 7 QR
lemma QT:QQ 70:=UT 7 QS
lemma QU:QQ 63:=UT 7 QT
lemma QW:QQ 56:=UT 7 QU
lemma QX:QQ 49:=UT 7 QW
lemma QY:QQ 42:=UT 7 QX
lemma QZ:QQ 35:=UT 7 QY
lemma Ra:QQ 28:=UT 7 QZ
lemma Rb:QQ 21:=UT 7 Ra
lemma Rc:QQ 14:=UT 7 Rb
lemma Rd:QQ 7:=UT 7 Rc
lemma Re:QQ 0:=UT 7 Rd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Md:Ae 20983574 Am QJ 13:=bigZ 1 26 70 QV QP (d:=20983574) (g:=12570857) (j:=Rg) (f:=Rh) (h:=l4 13 QK) (e:=QK) (by decide +kernel) (Uq 3044 Bf (Uq 3044 A7 (Uq Ci BX (Uq 0x4cc7f37 Ca (Uq 0 A7 (Uq Bj GO (Uq Dr Bi (Uq 3044 Bf (Uq Ch DZ (Uq 0 Bf (Uq AP Ca (Uq 0xf7708b03 Bi (Uq 0 Lj a4))))))))))))) (beginZ 0 Rf Am 20983574 12570857 Rg Rh 10 Ri (by decide +kernel) Re)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Me:HD 21473658 13:=Ut [(BJ,12),(BT,12),(AZ,12),(Cm,12),(Bk,12),(BS,12),(28289706,10),(31919854,10),(24999687,10),(29211403,10),(31854304,8),(23683078,7),(28092928,7),(20787971,7),(22893829,7)] (Uq 0 Lk (Uq 0 Ll (Uq 0 HX (Uq 0 Lm (Uq 0 Ln (Uq 0x750bd7dec86c2c9 Li (Uq 0 Hx (Uq Db EF (Uq BH FL (Uq 0 HA (Uq Cg CZ (Uq 36297 Az (Uq 24195 A7 (Uq 0 DV (Uq 0 GF a4))))))))))))))) 26 4 0x73290005045cca40000d1731c0600055cca2080211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mf:HD 10902717 13:=Ut [(BR,12),(BK,12),(BT,12),(AZ,12),(Bk,12),(BS,12),(Cm,11),(22959440,9),(24934144,9),(23946758,8),(28946443,8),(30395596,8),(24801392,7),(31117520,7),(23265382,6)] (Uq 0 Lo (Uq 0 Lp (Uq 0x650c7b63fcdf451 HP (Uq 0 Lq (Uq 0 Lr (Uq 0 Ls (Uq 0 KS (Uq AP AM (Uq Bo FE (Uq 0x6955ac7 GI (Uq Cl AH (Uq 0x4613962de5 IN (Uq Br Cn (Uq BZ Cn (Uq 0 BV a4))))))))))))))) 26 20 0x1cc5800c011449548c44175a9c102696268e00e06cc4884cd213121b858080eab89451e6c68204a12d74aa105c7a70409a1510a8980678465795543715581bc5c0c0ccc84cd0a88544c033c2333b321374ad21a130089047e5e0275dcc80602031451147e13ce4c80599e8a1604f9581816515482a1464270021fd7c09db679145813b5303059d88040c811a3028080928c600006473140450045d456004011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ig:HD 28597421 13:=Ut [(BR,12),(BK,12),(BJ,12),(BT,12),(AZ,12),(Bk,12),(BS,12),(29077691,10),(29211403,9),(24801392,7),(31117520,7),(32170208,7),(21708868,6),(20119603,6)] (Uq 0 Lt (Uq 0 DQ (Uq 0 HZ (Uq 0 Gf (Uq 0 Lu (Uq 0 Lv (Uq 0 Lw (Uq 0 C2 (Uq 0 Hg (Uq AK DV (Uq Bx DV (Uq 0 IE (Uq 11088 Gx (Uq 36297 AU a4)))))))))))))) 26 3 0x1d460a0201573281011045cc61022011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ih:HE 14200590 13:=Ut [(12400152,10),(14670701,12),(15625600,10),(16224255,12),(16511487,12)] (Uq 665306 AN (Uq 0 Do (Uq 0x4cc7f37 AN (Uq 0 Lx (Uq 0 Gl a4))))) 25 4 0x7318402408b98c1009045d471100022e650200911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mg:HD 28626966 13:=Ut [(20787971,9),(24735751,9),(BR,12),(BK,12),(30871005,9),(31382992,11),(32370190,11),(AZ,11)] (Uq Bw Bm (Uq BG BE (Uq 0 Ly (Uq 0 Lz (Uq 0 JG (Uq 0x332ad64c8f0 Dl (Uq 0x482165ba401 F0 (Uq 0 KV a4)))))))) 26 9 0x1d460a020156f4a130cb0b00349d460c0801553a0800211cc68088015451145813b2830349cca024005573184500047f2c0ac5418aaa12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ii:HD 29645741 13:=Ut [(BR,12),(BJ,12),(BT,12),(AZ,12),(Bk,12),(BS,12),(27236761,10),(30871005,10),(29077691,10),(B7,10),(32235758,10),(32370190,10),(31382992,10),(32571407,7),(20853552,7),(27171216,7),(28224160,7),(24801392,7),(31117520,7),(18284817,6),(18550801,6),(19603490,6),(20119603,6),(22216789,6)] (Uq 0 LE (Uq 0x168245e0d4e5339 HZ (Uq 0 Gh (Uq 0 LF (Uq 0 LG (Uq 0 LH (Uq 0 Ks (Uq 0xcce930b317 Km (Uq 0x1dd7bf08254 FN (Uq 0x50964cf7354 HA (Uq Da Hm (Uq 0 FQ (Uq BH Kk (Uq 0 II (Uq AI Iv (Uq 0 IJ (Uq 0 IK (Uq BZ Iu (Uq B6 DV (Uq 1688 Dt (Uq 11088 Gx (Uq 337 ET (Uq 0 Io (Uq 96851 Du a4)))))))))))))))))))))))) 26 19 0x1152bc8b16026ae2aa05edf2549938707007649a18fe6d2086ed98c0136e44603ac22804914885826b8a8012451145813ccc804c92247aa028026654b6802a025cca030011573180800555cc6040181575183020055cc6480801573184220055cca020809573288028055cca4000c15538c0800118c800a804
lemma Mh:HJ 160283164 13:=Us [(1040117486,13)] (Uq 0 L2 a4)
lemma Mi:Ae 177000506 BA DS 13:=Us [(1056930782,13)] (Uq 0 L3 a4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev SG:List Nat:=ER
abbrev SH:List (Nat×Nat):=[(42312375303,7),(50178570702,8),(50969689583,10),(57345233941,7),(59492785175,9),(59986641655,10),(60120882935,12),(61934167065,7),(62203421721,9),(62646977370,7),(62781221722,9),(63854997371,11),(64083749915,9),(64218824731,9),(64252380000,8),(64386625376,10),(66569828285,12),(67009214494,9),(67042769856,8),(67375234014,11),(67476849600,8),(67577542686,11),(68685922272,12)]
def ST:Nat:=0x9690111511908ed4548003539249bc8e0e004ea08150563789246f2e011c04b4540a82b1bc948fa267804a29000398d79b624700ba01d040120ce6739ce0a5138128c400ce01de7384d252704a148019c03bd489c1922900e8081405ad39268948e0e0094290073807399b111139920f0b004005e739cd1114890f0f090457002d396f249259e0038c435a90017949e75902907108ca6004a737232438e026064384e004feaaa65d03d020005075f67c86950e00a9445806304e4a5c0af08c15230b481209fe702493890000016733ef65181681d0000608cdfd784e02e18800150168ff6c46918074000a00d67dbc930258e200014158bf3f21c49068803802381fa508927e700000559c0f9dc490a5c11a54d024004e25e0d8481c14016b0027ada925c0c8038c20200e74edb41cc9290381049681a09ca4fc9925200e2080c039d3949ce812a0a6000074a92a700783094012902672a599302a0323094a4009ca9788c2185482814a02a7155e230862a0932900129c9136471c048942d60002770672b44a1b0180684a17c54de2602182a84e4004a538b624448b811caa2c0b002756c48890f003b50d680004e36891092e04725805ac009c6d092125c08e2b00d68013855215486030f16612d4a5204dfcfe0491244e0100039ccf8a9bc33c1521a06300c9454b999e0a91c6318004af270a0944802804e029faae400a0d882940001fb6c486007003a2001415acfb6c91c00e0074000b02d69f6d923801c00e80015056b3db7247003801d0002609ce7c09325c8638001ae28407d927148a814a02a082aad30cc540c842529001f64a99c5414800006aa654b28204000a34ccaa5941000405197e491c090240240158173fe23090260880c02d401ce54ce21840300800db4ca96c040080246b6c68760000021c34d12a5a411000091aa7050d040220880d52660a8081405006a9c14340400029434caa259284240001aa4cc14842520000d5382864200900126a9330520205000a372b8d15832018000b45d732a58c4100c001aa7050c420006300d4bce0e2100030846a9c1431080014a034caa058640046001a358d242a2802000d2b8506141405000695330a083200012346b1a482c0242001a54cc28120063000d2a6722804400816654b6020040182cca96a1010a000595339420014040b32a5a440424001654ce488004a002cca969041000245b6468748000801334a99c4a00900105
abbrev Td:=UR 37 90 ST
abbrev Te:=vb3 AQ 11329178
abbrev Tf:=f8 SH.length
abbrev Tg:=u7 Te Tf (l4 13 SH) 13 [] AQ (l6 AQ 11329178 SH SG)
abbrev Th:=Tg.flatMap (fun s=>u9 AQ Te Tf 12 (true,s))
abbrev Ti (l:Nat) (s:Bool×g7):=!hy (l-12) Td AQ 11329178 68708147557 Te Tf l s.1 s.2.ls s.2.pz s.2.ws
abbrev Tj:=US (UQ 37 90 ST) (vaf AQ 11329178)
lemma SI:Tj 96:=by decide +kernel
lemma SJ:Tj 64:=UT 32 SI
lemma SK:Tj 32:=UT 32 SJ
lemma SM:Tj 0:=UT 32 SK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma SN:ruleQ AQ 11329178 37 90 ST:=⟨by decide,by decide +kernel,SM⟩
abbrev SO:=US Th (Ti 12)
lemma SP:SO 84:=by decide +kernel
lemma SQ:SO 77:=UT 7 SP
lemma SR:SO 70:=UT 7 SQ
lemma SS:SO 63:=UT 7 SR
lemma SU:SO 56:=UT 7 SS
lemma SV:SO 49:=UT 7 SU
lemma SW:SO 42:=UT 7 SV
lemma SX:SO 35:=UT 7 SW
lemma SY:SO 28:=UT 7 SX
lemma SZ:SO 21:=UT 7 SY
lemma Ta:SO 14:=UT 7 SZ
lemma Tb:SO 7:=UT 7 Ta
lemma Tc:SO 0:=UT 7 Tb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mj:Ae 11329178 AQ SG 13:=bigZ 1 37 90 ST SN (d:=11329178) (g:=68708147557) (j:=Te) (f:=Tf) (h:=l4 13 SH) (e:=SH) (by decide +kernel) (Uq 0x45a723756c8 AA (Uq 0x2d42471061aff80 GX (Uq 0xbe029b2ee04d2e6be8 HG (Uq 0x196ecbf9e25 AS (Uq 0x891024f433fb567 AX (Uq 0xa4673eed30a7fb94fdf2 HF (Uq 0 LM (Uq CC AW (Uq 0x874b65ad4a1c1b0 Bh (Uq CR AS (Uq 0 AX (Uq 0 K2 (Uq 0x664ee50c2164345 Bh (Uq 0x7854230317b4b2e Bh (Uq 0xda3a971203f003 DF (Uq 0 HH (Uq 0 LN (Uq 0x372c6ba12d7658f Bh (Uq 0x7ce92aaf4baae34 GY (Uq 0 K3 (Uq 0x3d0ac49ca327ea1 DX (Uq 0 K4 (Uq 0 LO a4))))))))))))))))))))))) (beginZ 0 Td AQ 11329178 68708147557 Te Tf 10 Tg (by decide +kernel) Tc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mk:HJ 887789377 14:=Ut [(1002295517,11),(1006493149,13),(1013976814,9),(1065291775,13),(1069543679,13),(1071644431,13),(1072693232,13),(762709606,9),(796329847,11),(804747127,13),(903522826,9),(904571552,10),(921746363,12),(929762224,10),(960233676,8)] (Uq 0 KN (Uq 0 LS (Uq 0 Jw (Uq 0 LT (Uq 0 LU (Uq 0 LV (Uq 0 LW (Uq 0 Jv (Uq 0 KM (Uq 0 LR (Uq 0 Jx (Uq 0 FU (Uq 0 EN (Uq BQ C1 (Uq Cj CN a4))))))))))))))) 31 9 0x398c2400101173284180002ae63081800055cca8040040ab98d00000a1573184240002ae63084040055cca2000900ab98d80040015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ml:HJ 786076698 14:=Ut [(1002295517,12),(1029574158,10),(668152579,9),(798453767,9),(802649863,11),(804747127,13),(902474240,10),(921746363,12),(930810811,12),(935047355,12)] (Uq 0 Ge (Uq 0 Kr (Uq 0x33a6c50432 Eg (Uq 0xd2b64555b4 He (Uq 0x178015adf3c3bf3 EK (Uq 0 Id (Uq 0xa271c9 Ba (Uq 0 Gk (Uq 0 LA (Uq 0 Ia a4)))))))))) 31 4 0x1d465000001aedc9138e2c1740012731c0028002a9942cb0440009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mm:HJ 853177370 14:=Ut [(1003347200,10),(1006493149,13),(1028525568,9),(719344976,8),(795281264,10),(796329847,12),(904571552,11),(921746363,12),(935047355,12),(937147147,12),(965525504,7)] (Uq 0x19db0dd9725 HC (Uq 0 L1 (Uq Bo BO (Uq 665306 Cb (Uq 0xcce930b317 DL (Uq 0x1768134234d6b56 EP (Uq 0 HM (Uq 0x5a091db9be7314c Gk (Uq 0x5a091db9be7314c Ia (Uq 0 LD (Uq 36297 Bu a4))))))))))) 31 4 0x731a00018022e63400028045d5282000108b98c80600015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev Rm:List Nat:=ER
abbrev Rn:List (Nat×Nat):=[(41748207616,9),(46506803552,8),(48197152768,9),(48788583840,10),(51488734688,13),(54410627090,8),(55821586035,12),(59046058710,13),(60533006336,7),(61707446073,11),(63821442912,11),(64861663260,10),(65158541340,9),(66569828285,14),(67577542686,13),(68450025471,14)]
def Ry:Nat:=0x21514e8b989855a5280a06914451f8b2ca300c00348d48589808c086ce31840036c6c42421217008fd301ad001b52d4242120b8047ad4058160dc252b61cf98e01aa1da1280a6d090c6c8482e011ed501a068368a420908342700c7adc058460da3424426427808ac4300560da2426426427808ac4048560da1510a8b989804655a5280a06d090c6c8482e011eb50160583684863642417008f698006b41b451147e2cab0a50000d232d09041513804ba5d1ca018368942ad11085c002fb1406812dda11084421108783e3b4037a003684421388482120f8bd0078160da12884a21c0b8020eea398c003684e10a421485c0083f51d000ad6d09c21484290b80107e920d015ada39089233f11c024a93140d68369648a0d305ff1008f001a44908491700238025eac39c0703682b092c8ac80c74041e5f14a43836848885c88570be008339503314e36ae4511458139a8601800ba388a1342485f588400ac174433220fb90070000b22c5791a2c047350c4300174a2d1305a30c60000b2fd38491384aa2180e002e826125428c84e0043d6e02d0b06d9ea3824a24c275c83380205d09321284250b8011ceb1ad0140daf8de4b138520e1806102ebf5696048178a86010c0ba1510b8fe8a68265cc0318a06e48df4c0c812058802b417661fc6e1105d1c2308005dbf4689513023b18463000ba0aa20aa230031e030fcbb294812da286d95e2c84f7100c7001742a6f0980cf0550d8a0294175fab494290bf440234005d187f358a42f710087001756584858a8601000b2242744c84c84fac4048560bb3c8e16e2484f710c070017de4c0541500e004631b2288a3f09d850018065914451f84e9180004a6ccf228b0272d0a0280164fd1c2dc92126e2180e002e9a15e2985302c0501c96451fca63d02d546208005e2522d2f825d848394062cb6a58821140bd721000b05d0c3acaa20817ad4040160bd1a215910b3890300085e1225227033c24b0520380e5e1225b27021c24a85012c0b5e608c150540a980601aca2a584502f5c84002c16430c32a817ad4040160b2f28281d0c02088059151bc11810c0ae15a0280a5d0c364480dc12c8a20401abad5285207d660000b0590c751a06e970100482c848868dc0cf4b8090a4164588d16023a5404a120b42a42a6f04604361a0c6018bb3c450b213f44063400590a88446f05dc233a28312062eae8a7e5815150c0300134949c1c00b888a038c0b452df2ea47024c1680e0217c6c848848b808ec9800ce417490921e00fe0800701c92442f221c3802ac82005856ba29f8985454300c005b7918502c0a980600acbd3a636168611040026bd39c162a28188010268489409c08609782901c052e848be8a70c007380b01c062e850850d90b009eb92800582e850850d90b009eb50140582f0c8cb68a427010ec9a00ce4175943c3a80060040922937c3c40900ee23407010ba34448ee2386931184700138a93023057055068318062e8a09a08109e04f86501e002e8288a8b3120133a28118062eba468707080200126d8589002001816933d142c09d58528000599e451604eac2940002d38a4520e5806002c129a3ed5459039c0311c004f727442828153008014e092252d64a04e29520380a5d046c1b8901bc14802029342431b2120b8047ae4b00160ba1488d222408e038fc2d01c062e8742250984230087b4c5031a0bc024724d046053646102138bef291c83b401434004b7650e81c94012058250c8cb641227010ee1600e0397dd3138a02a60100294072799e4092838003681ad25d1266118883de1000e02134292041be130053e0e004730baf24382d509000804921f1c0ea4018010249a218c01b21186300128a4bbd3211c05291418d03175f2c15039306018009456c585a0d0028083a6d9911c1482908a06380c9aba8e1242484f5886002c13450db2684909eb1012058269d290fc4e19e080568009a50b63f13866c2014e002688230843e0cac44200609a48903c0280f82001c05268a228b0274a809024124511458138e43000609238902d09d621800904b650720a0041108d8b960904201c0039b2478e03000008b690f94240000116d21f8403000022d923d8803000045b247a500480008eca0e1140080a11989d10a02a60100296e260d8300d0218844923450ea21004001d292d2438c00e32000319c4e196d09018c0e48a00c2709c08a818e3d0129040401eb38953c424400052072284d0b213d620240b04902481304c190e88400c13ce4a29177084070009258ac230f812b30011082682228fc58088cc0044609ee98a839600200b03b82a3e0c0818c6001c840850850b808f9300194826848840850b808ed3000d48271ab0462c150c43000e9aa8b840540080e0775744c6020004431ba42470384210004ca5a4c62410024092a1820525427021a2e0426304dcc48100000922e64400c00011153a10040000229c50100000118d004a0000091536e58098089260018964e8c9000004808e6241000900117312080018008b9910200021045d888050004023461800000c047310880060008b9904400180035cc82100010822e621004210011762080010840ad181420080011cc40a00060022e6404800084117510216000008b9880c00300045cc80500010822ca00440001446500204000a229800630000114c00300c00098a00000300c4
abbrev RJ:=UR 37 190 Ry
abbrev RU:=vb3 AQ Cr
abbrev Sf:=f8 Rn.length
abbrev Sq:=u7 RU Sf (l4 15 Rn) 15 [] AQ (l6 AQ Cr Rn Rm)
abbrev SB:=Sq.flatMap (fun s=>u9 AQ RU Sf 14 (true,s))
abbrev SE (l:Nat) (s:Bool×g7):=!hy (l-13) RJ AQ Cr 57149763525 RU Sf l s.1 s.2.ls s.2.pz s.2.ws
abbrev SF:=US (UQ 37 190 Ry) (vaf AQ Cr)
lemma Ro:SF 192:=by decide +kernel
lemma Rp:SF 160:=UT 32 Ro
lemma Rq:SF 128:=UT 32 Rp
lemma Rr:SF 96:=UT 32 Rq
lemma Rs:SF 64:=UT 32 Rr
lemma Rt:SF 32:=UT 32 Rs
lemma Ru:SF 0:=UT 32 Rt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rv:ruleQ AQ Cr 37 190 Ry:=⟨by decide,by decide +kernel,Ru⟩
abbrev Rw:=(SB.drop 20).take 1
abbrev Rx:=Rw.flatMap (u9 AQ RU Sf 13)
abbrev Rz:=US Rx (SE 13)
lemma RA:Rz 80:=by decide +kernel
lemma RB:Rz 75:=UT 5 RA
lemma RC:Rz 70:=UT 5 RB
lemma RD:Rz 65:=UT 5 RC
lemma RE:Rz 60:=UT 5 RD
lemma RF:Rz 55:=UT 5 RE
lemma RG:Rz 50:=UT 5 RF
lemma RH:Rz 45:=UT 5 RG
lemma RI:Rz 40:=UT 5 RH
lemma RK:Rz 35:=UT 5 RI
lemma RL:Rz 30:=UT 5 RK
lemma RM:Rz 25:=UT 5 RL
lemma RN:Rz 20:=UT 5 RM
lemma RO:Rz 15:=UT 5 RN
lemma RP:Rz 10:=UT 5 RO
lemma RQ:Rz 5:=UT 5 RP
lemma RR:Rz 0:=UT 5 RQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma RS:Rw.all (SE 14) = true:=nextZ 0 RJ AQ Cr 57149763525 RU Sf 11 Rw (by decide +kernel) RR
abbrev RT:=US SB (SE 14)
lemma RV:RT 31:=by decide +kernel
lemma RW:RT 30:=UT 1 RV
lemma RX:RT 29:=UT 1 RW
lemma RY:RT 28:=UT 1 RX
lemma RZ:RT 27:=UT 1 RY
lemma Sa:RT 26:=UT 1 RZ
lemma Sb:RT 25:=UT 1 Sa
lemma Sc:RT 24:=UT 1 Sb
lemma Sd:RT 23:=UT 1 Sc
lemma Se:RT 22:=UT 1 Sd
lemma Sg:RT 21:=UT 1 Se
lemma Sh:RT 20:=UT 1 Sg RS
lemma Si:RT 19:=UT 1 Sh
lemma Sj:RT 18:=UT 1 Si
lemma Sk:RT 17:=UT 1 Sj
lemma Sl:RT 16:=UT 1 Sk
lemma Sm:RT 15:=UT 1 Sl
lemma Sn:RT 14:=UT 1 Sm
lemma So:RT 13:=UT 1 Sn
lemma Sp:RT 12:=UT 1 So
lemma Sr:RT 11:=UT 1 Sp
lemma Ss:RT 10:=UT 1 Sr
lemma St:RT 9:=UT 1 Ss
lemma Su:RT 8:=UT 1 St
lemma Sv:RT 7:=UT 1 Su
lemma Sw:RT 6:=UT 1 Sv
lemma Sx:RT 5:=UT 1 Sw
lemma Sy:RT 4:=UT 1 Sx
lemma Sz:RT 3:=UT 1 Sy
lemma SA:RT 2:=UT 1 Sz
lemma SC:RT 1:=UT 1 SA
lemma SD:RT 0:=UT 1 SC
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mn:Ae Cr AQ Rm 15:=bigZ 2 37 190 Ry Rv (d:=Cr) (g:=57149763525) (j:=RU) (f:=Sf) (h:=l4 15 Rn) (e:=Rn) (by decide +kernel) (Uq Bq DG (Uq Bj DC (Uq AL BN (Uq 0x22124a5bda7 Dj (Uq 0 Gn (Uq 0 Fy (Uq 0 LJ (Uq 0 If (Uq 3044 AG (Uq 0 HO (Uq 0x5a091db8645a1fc HN (Uq 0 EG (Uq 0x10cb4a5b675 DI (Uq 0 Mh (Uq 0 L4 (Uq 0 Mi a4)))))))))))))))) (beginZ 1 RJ AQ Cr 57149763525 RU Sf 12 Sq (by decide +kernel) SD)
abbrev Mo:List va0:=[(2838218407955,2270175428626,9),(2542623523531,2473901949002,9),(2611561681728,275030229056,10),(2611561628493,137591259208,10),(3050500626009,2757369069656,10),(3092829548571,2199442751514,10),(3710851930989,1511828504648,10),(2680311313344,68870488128,10),(2838218486995,2819931308114,11),(2680063587264,481038188608,10),(2680311251919,412467855434,11),(3121820468928,560912662592,10),(3121827545115,11161829402,11)]
lemma Mp:Uv 4031:=Uu 4031 3968 6 Mo (Ur 672553 AN (Ur 0x33702d9 Ba (Ur 0x335279d01a BF (Ur 0x29a2372c8 BF (Ur 0x10f911ce8 Cd (Ur 0x503fd2f6293 Bi (Ur 0xcb5f6a2216 Cc (Ur 0x43e90ffc8ba DO (Ur 0x1a9680726e4 Do (Ur 0xcb46768376 BY (Ur 0x4c9e210722b Bn (Ur 0x112aebe6aba BP (Ur 0x10287cf1164c55b Gg a4)))))))))))))
abbrev Mq:List va0:=[(2542805189323,2267893727306,9),(2838218486976,2751211831360,10),(2909840433174,2338609774610,9),(2955323469847,137724248082,10),(2955323469847,69004771346,10),(3121820468928,560912662592,10),(3504693475815,1305670074434,10),(2979633655831,620622856210,11),(3161607110656,2474309582848,9),(2838218486995,2819931308114,11),(4044617678902,690147557394,11),(3986635841590,138244341778,10),(3986635841590,1100317016082,10),(3092829548571,2199442751514,10),(3971771219136,1651414990912,10),(3972626648256,552725381184,10),(3121827655680,11161894912,11),(3161607233566,275286409242,11)]
lemma Mr:Uv 3967:=Uu 3967 3904 6 Mq (Ur 691902 AN (Ur 0x309214665 Cd (Ur 0xa61471 Ba (Ur 0x3feae434462 AD (Ur 0x334fae20920 AD (Ur 0x1d80f96e0fb AD (Ur 0x256bbf560 Cc (Ur 0x19dbc3429c3 Bn (Ur 0x65a43a7 AN (Ur 0x448a92c7bdc4 Do (Ur 0x3fecd215752 Bn (Ur 0x15fa37501 AD (Ur 0x19ec6fe5a53 AD (Ur 0x1d819c6ec1b Bi (Ur 0x3feae434462 DO (Ur 0x4664c990a34 EJ (Ur 0x2de3df858a2bd2b K5 (Ur 0xdd3f8d52980bd Gm a4))))))))))))))))))
abbrev Ms:List va0:=[(2542842150925,2474053468168,9),(2817850955072,2268028026944,9),(2955323469847,137724248082,10),(2955323469847,69004771346,10),(3124001505309,2757788434456,10),(3092870596416,2199448191040,10),(3504693475815,1305670074434,10),(2955323471296,687480062016,10),(2979633655831,620622856210,10),(2542838797133,2267893743688,10),(2542842205005,2542772961352,11),(3986635841590,138244341778,10),(3986635841590,1100317016082,10),(4043711930422,1651415007250,10),(3642887428928,275565789248,10),(3711623684142,138110058506,10),(2680063587264,481038188608,10),(3263629750303,11162959898,13),(3263629750272,560918773760,12)]
lemma Mt:Uv 3839:=Uu 3839 3776 6 Ms (Ur 0x4d0f2f4 AN (Ur 0x477df2 AN (Ur 0x3fdb66ad225 AD (Ur 0x32ddd6beab4 AD (Ur 0x3feae392ce6 Bi (Ur 0x6f336ec8b8 Bi (Ur 0xd2dc6d0629 Cc (Ur 0x334023ebc38 BP (Ur 0x3ffa55bc5b1 BP (Ur 0x33be340e6d Cd (Ur 0x3de3599b7d0fb Do (Ur 0x8235fd404 AD (Ur 0x197360f72f7 AD (Ur 0x256bbf560 BP (Ur 0x39b5ddb9cb8 EJ (Ur 0x8235fd404 EH (Ur 0x25aa5eb30 BY (Ur 0x2f5abd72048ed9b966b320d6 L5 (Ur 0xbcb5b47a0507beb2e0 LP a4)))))))))))))))))))
abbrev Mu:List va0:=[(2542842204160,2474053484544,9),(2405184570059,2267743518794,9),(2680315244544,137591799808,10),(2680063525839,274879742026,10),(2680063586319,68721328138,10),(3092870596416,2199448191040,10),(3642132454253,1443109027912,10),(2817505101401,2267747188824,9),(2844348749376,2757373526080,10),(2680315184079,152830026,11),(2844348749401,2826093002840,11),(4188599746620,834163179544,10),(3978228633600,77322321920,10),(3092384057181,274883412056,10),(3123515084829,627065307160,11),(3124001505309,833643085848,10),(3124001624064,77728923648,10)]
lemma Mv:Uv 3583:=Uu 3583 3520 6 Mu (Ur 0x4c42e40 AN (Ur 0x1796ca AN (Ur 0x54d37e778b9 AD (Ur 0x10cd6953f52 AD (Ur 0x3bd0f76e490 AD (Ur 0x39b1817c4b4 Bi (Ur 0x7287e29b0 Cc (Ur 691902 AN (Ur 0x309214665 Cd (Ur 0x7c349d179f5a186 Gc (Ur 0x448a92c7bdc4 Do (Ur 0x10cb6186c57 BY (Ur 0x373704fc376 EJ (Ur 0x373d11c2831 AD (Ur 0x19cc14b2e93 Bn (Ur 0x13a42b4d4b4 BY (Ur 0x45a94a263d3 BP a4)))))))))))))))))
abbrev Mw:List va0:=[(2914142232576,2759521271808,9),(2914571624448,2347602345984,9),(2405500531923,137724231762,10),(2425901625363,71152238610,10),(3559454358720,1307817607232,10),(3504693525747,1099511693394,10),(2984388593344,2210185084992,11),(2955397674688,2886642499648,11),(2954944689856,755919290432,10),(2542973048149,275163201616,10),(2844348747801,77313933336,10),(3124001507165,2551630004312,11),(2705141626327,2682492371026,12),(2680445562903,285294610,10),(3229823660063,2267748843546,11),(3123522688832,2826094067776,11)]
lemma Mx:Uv 3071:=Uu 3071 3008 6 Mw (Ur 0x59a550e Ba (Ur 0xa5bffb Ba (Ur 0x3653a3b40a BF (Ur 0x8235e79c BF (Ur 0x9174f3eb4 Cc (Ur 0x91672c9510 DO (Ur Cs Gd (Ur Cs EN (Ur 0x6ee84a7c0 BY (Ur 0x357c8b52b6 BF (Ur 0x8235e79c BF (Ur Cs Ge (Ur 0x6e64f3be040cf5fe0 Id (Ur 0x13ce4e840 Ce (Ur 0xebdaf3324787a9 DQ (Ur 0x2d3fb0b014990f2 Gl a4))))))))))))))))
abbrev My:List va0:=[(3490499788850,2339414999058,9),(3711757934646,138244341778,10),(3711757934646,275683295250,10),(3986702966842,2199962845210,10),(4188615475260,1383932624920,11),(2954948771883,2748788244490,9),(4048979755066,3447650779162,10),(3978213695040,1726576918592,10),(2680714066407,412870524994,11),(4187609088060,3856894345240,11),(4048021880832,2759529594880,9),(2955670194923,2199720296522,11),(2680059754983,481036353602,10),(3769739993142,3713804615698,11),(4048994959418,11690049562,11),(4048994959360,1111201677312,10),(4048994959360,1248640630784,10),(4048994959360,1660957491200,10),(4124191211580,550709051416,11),(4048021880890,3859041222682,10),(4188599992380,3582942330904,11),(3161879928878,2199704322058,11),(4328219992064,1798383419392,11)]
lemma Mz:Uv 2047:=Uu 2047 1984 6 My (Ur 0x4070e8 AN (Ur 0x32e1e0e8ee8 AD (Ur 0x3ffba49d139 AD (Ur 0x10cd6953f52 Bi (Ur 0x92116507e7e61da HP (Ur 0x780772d AN (Ur 0x438a9455496 Dm (Ur 0x438a5d243d2 Ce (Ur Cs HR (Ur Cs Gh (Ur 0x1fba11c AN (Ur 0xc3e37807e7374 Gd (Ur 0x39b3a325e30 Ce (Ur Cs DQ (Ur 0x192a3e99fb0169a Gg (Ur 0x13ce4e840 Dn (Ur 0x19eed00692a F4 (Ur 0x4ca9b3dd70a F4 (Ur Cs Gm (Ur 0x38fa18bc176 Dm (Ur Cs Gf (Ur Cs Lb (Ur 0xd8909151338 HT a4)))))))))))))))))))))))
abbrev MA:List va0:=[(3023878488077,2474053468168,9),(2542623523531,2267743518794,9),(3092597965645,68871782472,10),(3161215234055,549774442498,10),(2680061456839,137440804930,10),(3092734281045,2199313973328,10),(3093006911845,2749342416960,10),(2955575191974,756451131394,10),(2680066516634,343602167834,10),(2680062522059,412317646922,11),(3093177306095,3024355065930,12),(2680074505784,481048985624,10),(3970445610097,1100333711440,10),(2955323471319,2817783840850,11),(3161351581711,3161248776202,11),(3230071059407,824786567242,12),(3092632044495,152830026,11),(3093109148395,275574947914,11)]
lemma MB:Uv 4094:=Uu 4094 62 6 MA (Ur 967887 AN (Ur 0x3038466 Ba (Ur 0x39b1516d3a5 AD (Ur 0x19618d682ca AD (Ur 0x3fea5f69077 AD (Ur 0x43ed2639946 Bi (Ur 0x3ff068885f6 Bi (Ur 0x3f82775c636 Cc (Ur 0x47b4c02fa8 BY (Ur 0x4c1ed6010ca Bn (Ur 0x238cb3d108d841142565 LQ (Ur 0x1963a75218b BY (Ur 0xd3f9688876 EJ (Ur 0x716b2762a645ac6 Gi (Ur 0x788945ec893b204 Gj (Ur 0x15388730989dc862ebe8 Gn (Ur 0x788945ec893b204 Gc (Ur 0x788945ec893b204 HS a4))))))))))))))))))
abbrev MC:List va0:=[(385971671,285294674,11)]
lemma MD:Uv 4030:=Uu 4030 0 0 MC (Ur 0x392659d56f Bn a4)
abbrev ME:List va0:=[(732695275,697040970,11)]
lemma MF:Uv 3966:=Uu 3966 0 0 ME (Ur 0x252d7775b64 EO a4)
abbrev MG:List va0:=[(3994575,1851466,11)]
lemma MH:Uv 3838:=Uu 3838 0 0 MG (Ur 0x11b0b66364fd Bn a4)
abbrev MI:List va0:=[(732695275,697040970,11)]
lemma MJ:Uv 3582:=Uu 3582 0 0 MI (Ur 0xd2d44122cb4 EO a4)
abbrev MK:List va0:=[(33814345695,11162959962,14)]
lemma ML:Uv 3070:=Uu 3070 0 0 MK (Ur 0x993b2fcf30b914cc23cb2a8f171 Mk a4)
abbrev MM:List va0:=[(67628687422,11691180058,13)]
lemma MN:Uv 2046:=Uu 2046 0 0 MM (Ur 0x666d179153694c17a0e82 L6 a4)
abbrev MO:List va0:=[(2542623523531,2267743518794,9),(2405181781463,2336462291026,10),(2680066250329,137443475544,10),(2955289908565,69004771408,10),(3525094487251,1101659177042,10),(2955373815450,2749181788186,10),(3162050366976,2474853335040,10),(2680062522059,412317646922,10),(2955575191974,756451131394,10),(2680063587279,2680061444170,11),(2955591973351,206712094786,11),(2680061456839,68721328194,10),(3092734281045,2199313973328,10),(2405181781463,2267742814290,10),(4135167197888,835522920512,10),(4008630637888,1649552736320,10),(4350051955923,552193556562,12),(4356596667993,283891794008,12),(4358778238683,11161895002,13)]
lemma MP:Uv 4093:=Uu 4093 61 6 MO (Ur 802633 AN (Ur 0x29e0cd355 Cd (Ur 0x43e6a421bc6 AD (Ur 0x39b146817b0 AD (Ur 0x4c2e4d8a4c9 EH (Ur 0x32bf0e23502 Bi (Ur 0x19d1d67a24a Bi (Ur 0x32bf7611441 BP (Ur 0x43e6a497186 Ce (Ur 0xc883579f39575 DQ (Ur 0x8711ef38de5e479 HR (Ur 0x32bf711b5c0 AD (Ur 0x50968583428 Bi (Ur 0x354b09f47d Cd (Ur 0x4880d957eb4 Dn (Ur 0x8f0f24625 BP (Ur 0x1f4b0b1c60ae049b42e0 Ie (Ur 0x19a98fc436c4d5323fa0 Ie (Ur 0x3ae51ca01eae84a62a29387ec60 L9 a4)))))))))))))))))))
abbrev MQ:List va0:=[(460175067,424476762,12)]
lemma MR:Uv 4029:=Uu 4029 0 0 MQ (Ur 0x20cc04a8dcf961b1 LX a4)
abbrev MS:List va0:=[(24696157655,2147565650,11)]
lemma MT:Uv 3965:=Uu 3965 0 0 MS (Ur 0x7df53ca2cc3 HQ a4)
abbrev MU:List va0:=[(33294251999,10743529562,13)]
lemma MV:Uv 3837:=Uu 3837 0 0 MU (Ur 0xaf7317db59c4c77264000 Ma a4)
abbrev MW:List va0:=[(31138633565,8590016600,11)]
lemma MX:Uv 3581:=Uu 3581 0 0 MW (Ur 0x12d72c510113 HQ a4)
abbrev MY:List va0:=[(29451204315,11161895002,13)]
lemma MZ:Uv 3069:=Uu 3069 0 0 MY (Ur 0x6cb7016ecb8285d68e60 Mb a4)
abbrev M0:List va0:=[(64356093691,11707088986,13)]
lemma M1:Uv 2045:=Uu 2045 0 0 M0 (Ur ES Mc a4)
abbrev M2:List va0:=[(2542624366606,2267744321546,9),(3390876770326,3300682448914,9),(3864648544256,2759667499008,10),(3161317495616,137591275584,10),(3092495757319,549774442498,10),(2680061456839,68721328194,10),(3944273252377,2208032686104,10),(2955575191974,756451131394,10),(2680063320974,412318449674,10),(2817750265871,2267893743626,10),(3092598018061,343749705736,10),(3527241979221,1099511709776,10),(4151529021440,835778576384,10),(4086074300253,9009447000,12),(3092632104975,3092529299466,11),(3939911159829,1718272213008,10)]
lemma M3:Uv 4091:=Uu 4091 59 6 M2 (Ur 0x17aad4 AN (Ur 0x6cb91e4 Ba (Ur 0x35c67a098b Cd (Ur 0x15c5b627741 AD (Ur 0x19ea925737b AD (Ur 0x335016920b2 AD (Ur 0x3b746a97917 Bi (Ur 0x334e901ee71 Cc (Ur 0x332fa217af0 BP (Ur 0x33cdc3415f Cd (Ur 0x1d816beec49 DP (Ur 0x156549161a5 DO (Ur 0x91642b5643 Dn (Ur 0x15388730989b66c41400 LY (Ur 0x788945ec89340e0 HX (Ur 0xd2f43b8726 BY a4))))))))))))))))
abbrev M4:List va0:=[(385971671,285294674,11)]
lemma M5:Uv 4027:=Uu 4027 0 0 M4 (Ur 0xac573f406af Bn a4)
abbrev M6:List va0:=[(25082032151,2432778258,11)]
lemma Na:Uv 3963:=Uu 3963 0 0 M6 (Ur 0xd0a56e09aa3 Bn a4)
abbrev Nb:List va0:=[(66521915261,9546317912,13)]
lemma Nc:Uv 3835:=Uu 3835 0 0 Nb (Ur 0x215b0376768989b32ab29 Md a4)
abbrev Nd:List va0:=[(31625172800,9009446976,11)]
lemma Nf:Uv 3579:=Uu 3579 0 0 Nd (Ur 0x68bac23aa5b Bn a4)
abbrev Ng:List va0:=[(33814343711,11162959898,13)]
lemma Nh:Uv 3067:=Uu 3067 0 0 Ng (Ur ES Me a4)
abbrev Ni:List va0:=[(67628687422,11691180058,13)]
lemma Nj:Uv 2043:=Uu 2043 0 0 Ni (Ur ES Mf a4)
abbrev Nk:List va0:=[(2817737097230,2748914860042,9),(2817720057869,2267895037960,9),(2405185618895,137440788554,10),(3023912628224,275030753280,10),(2680069445989,68729192512,10),(3161692453056,825196544064,10),(2680072907954,206171602962,10),(2955653155498,2337142210570,10),(3863561633792,2759652278272,9),(2680061456839,1851458,10),(3161283408576,962224455744,10),(3161794714176,2474597679168,10),(2955704273773,2955635064904,11),(3995546681920,3307276075072,9),(3945370484762,2210168045594,10),(3230002885323,3092528234570,11),(4214794571797,3917300973584,11)]
lemma Nl:Uv 4087:=Uu 4087 55 6 Nk (Ur 0x7fbc9e6 Ba (Ur 0x305c558 Ba (Ur 0x333a8347db BF (Ur 0x74bf78e9 BF (Ur 0x90fbefb000 Cc (Ur 0x6f8fdb8c30 BY (Ur 0x38f77f71e37 BY (Ur 0x334e901ee71 F0 (Ur 0x1d33210 Ba (Ur 0x6c79c5560 Ce (Ur 0x4c431ed190b BY (Ur 0x6f8fdb8c30 Dl (Ur 0x788945e644ccc00 HY (Ur 0x2bfc09c AN (Ur 0x3f8f8697497 F5 (Ur 0x972d14e0db6a000 Gk (Ur 0x900fc337ac3803a HY a4)))))))))))))))))
abbrev Nm:List va0:=[(33814343711,11162959898,13)]
lemma Nn:Uv 4023:=Uu 4023 0 0 Nm (Ur 0x87b3039fb0bfe76bb9a Ig a4)
abbrev No:List va0:=[(29451204315,11161895002,13)]
lemma Np:Uv 3959:=Uu 3959 0 0 No (Ur 0x6fb63177f387d34b2f10 Ih a4)
abbrev Nq:List va0:=[(801045487,698105930,13)]
lemma Nr:Uv 3831:=Uu 3831 0 0 Nq (Ur 0xb2e3569cb793783b492e0 Mg a4)
abbrev Ns:List va0:=[(31146235741,8595521624,12)]
lemma Nt:Uv 3575:=Uu 3575 0 0 Ns (Ur 0xc48970fb13df96c LZ a4)
abbrev Nu:List va0:=[(33814345695,11162959962,14)]
lemma Nv:Uv 3063:=Uu 3063 0 0 Nu (Ur 0xd0ffa1834b520db238082d71898 Ml a4)
abbrev Nw:List va0:=[(67628687422,11691180058,13)]
lemma Nx:Uv 2039:=Uu 2039 0 0 Nw (Ur 0xa927778d94874595380a0 Ig a4)
abbrev Ny:List va0:=[(2817737097230,2748914860042,9),(3023878541312,2474053484544,9),(2405903108843,138126819402,10),(3605037961216,1108521074688,10),(3602856914944,286034821120,10),(3665033252885,1443394306064,10),(3161948105856,2337280688128,10),(3863561633792,2759652278272,9),(3738114823744,9009430592,10),(3735933777344,3300967661632,11),(2680747629161,275565772872,10),(3771921042944,146968477696,10),(3092632104975,3092529299466,11),(3941007360022,2201444941842,10),(2955567958373,2268306079808,10),(3667214299159,3369687138322,11)]
lemma Nz:Uv 4079:=Uu 4079 47 6 Ny (Ur 0x4c2598b AN (Ur 0x6952228 Ba (Ur 0x33b609efd7 BF (Ur 0x3361ae8c1d BF (Ur 0x900c348b BF (Ur 0xcc1ce98704 BY (Ur 0x509646f8fb4 Dl (Ur 980028 AN (Ur 0x2b1d70f2 Ce (Ur 0x70900ea2199a582 EP (Ur 0x38f77f71e37 Cc (Ur 0x9160f96c21 Cc (Ur 0x261e211f25b33a9 Gj (Ur 0x156763f47a3 Bi (Ur 0x11284597c03 Dl (Ur 0x178102c47784712 Gi a4))))))))))))))))
abbrev NA:List va0:=[(33814343711,11162959898,13)]
lemma NB:Uv 4015:=Uu 4015 0 0 NA (Ur 0x59aec2d01c2ca503029a Ii a4)
abbrev NC:List va0:=[(25082032151,2432778258,11)]
lemma ND:Uv 3951:=Uu 3951 0 0 NC (Ur 0x111ef9f0cbc3 Bn a4)
abbrev NE:List va0:=[(788724719,687882314,12)]
lemma NF:Uv 3823:=Uu 3823 0 0 NE (Ur 0x168447248eefdeec L0 a4)
abbrev NH:List va0:=[(29451204315,11161895002,13)]
lemma NI:Uv 3567:=Uu 3567 0 0 NH (Ur 0x45105db288ec2ac1048 Ih a4)
abbrev NJ:List va0:=[(33814345695,11162959962,14)]
lemma NK:Uv 3055:=Uu 3055 0 0 NJ (Ur 0xde3ec6c06567b67ba6d4519c98 Mm a4)
abbrev NL:List va0:=[(67628687422,11691180058,13)]
lemma NM:Uv 2031:=Uu 2031 0 0 NL (Ur 0x3a10f1e6bd0245c63c7a0 Ii a4)
abbrev NN:List va0:=[(2566243049494,2476048728082,9),(3598494822400,3300967661568,10),(3862470852608,2757521309696,9),(3666123776022,1101927628818,10),(3119226654745,283472363544,10),(3738114823744,146448384064,10),(3172910019264,835371925568,11),(2898032067264,2347200413760,9),(3929008766987,1179120304138,10),(3172910019264,972810879040,10),(4008636056896,2199313973312,10),(4002091369408,10890248256,11),(3607219007488,3584569720832,11),(4015180744384,560917643328,11),(3999909806912,146181193792,10),(3176132043648,697933774848,11),(4276969337792,1660157706304,12)]
lemma NO:Uv 4063:=Uu 4063 31 6 NN (Ur 0x4d67dc1 AN (Ur 0x2b82414d3 Cd (Ur 1476 AN (Ur 0x1f9866fcbe6 AD (Ur 0x3b71c534994 AD (Ur 0x32ce4301c01 AD (Ur 0x4c2d60805a7 Bn (Ur 0x30382b3 Ba (Ur 0x478698e7e5 F4 (Ur 0xcbf1c81c34 HK (Ur 0x156299c1303 KC (Ur 0x788794c8445e000 Gc (Ur 0x3a335f1f80e1 Do (Ur 0x788794c8445e000 HS (Ur 0x13a25b60172 AD (Ur 0x195f55f4c66 Bn (Ur 0x15378264357c76a40000 Gn a4)))))))))))))))))
abbrev NP:List va0:=[(16110121920,10739269696,11)]
lemma NQ:Uv 3999:=Uu 3999 0 0 NP (Ur 0x123312565ab9 Bn a4)
abbrev NR:List va0:=[(29451202560,11161894912,11)]
lemma NS:Uv 3935:=Uu 3935 0 0 NR (Ur 0xf19852cfcc3 EO a4)
abbrev NT:List va0:=[(16110121920,10739269696,11)]
lemma NU:Uv 3807:=Uu 3807 0 0 NT (Ur 0xa3788c8d519 Bn a4)
abbrev NV:List va0:=[(29451202560,11161894912,11)]
lemma NW:Uv 3551:=Uu 3551 0 0 NV (Ur 0xbeb77557e93 EO a4)
abbrev NX:List va0:=[(29444126400,11156914240,11)]
lemma NY:Uv 3039:=Uu 3039 0 0 NX (Ur 0x12ece862e3a Bn a4)
abbrev NZ:List va0:=[(AQ,11708219482,15)]
lemma Oa:Uv 2015:=Uu 2015 0 0 NZ (Ur 0xc7df5473bccbdec3c5ab0909756c00 Mn a4)
abbrev Go:=Uw 4095 4095
abbrev Ak:List va0:=[(308069414207878,17729624997890,7),(303671367696709,17660905521216,7),(303808806670341,4466766004224,7),(369779504398356,281474976792592,7),(303671367696709,22196390985792,7),(360983411367954,290545947705362,7),(362926883995666,354044891627538,7),(369779504398356,299135882313744,7),(321400992731145,4672924418056,7),(334938732757760,35321812090880,7),(328214960930816,281485714653184,7),(326280078204928,44805099356160,7),(328214960930816,317219842555904,7),(322225777410057,285941893693448,7),(295356311797952,290408509472832,7),(358596483220544,72567767433280,7),(326692560175744,8933666193408,7),(328764881895424,291381452996608,7),(322294496887360,281475127705664,7),(494900491583536,142936511610896,7),(433518966611968,141014513745920,7),(388402885263360,316934629425152,7),(309237745999872,9895604666368,7),(458221481525248,35459258384384,7),(431627042291746,422281193455618,7),(303946245624133,22058952048704,8),(441454531969024,300167220690944,7),(357479003194432,351981445054528,7),(329314640330752,283135116312576,8),(312467460719047,17798344474690,8),(309306465476614,27487790710786,8),(304289844318208,286147902455808,7),(431352155611170,149877178761218,7),(440629294415872,281474986164224,7),(404963876519964,334251534925848,8),(312604899700743,4741643911170,8),(459046786170880,317209784090624,7),(440216968120576,140874927325184,7),(389321605513240,354051334078488,7),(363201761976338,283951025422354,8),(358665202697297,76965813944400,8),(387371690459160,281474976776216,7),(295081433116864,9070970929216,7),(303808806670341,22333829955584,7),(308069414207878,26594437496834,7),(304152405344576,281474978021440,7),(309031587545094,18691697672194,7),(331777821159424,327379738951680,9),(426816670009441,140806207832128,7),(387715294037504,106240315228160,7),(368425834643475,365040293117970,9),(339474218536960,317209105940480,8),(407467849678876,284301070434328,9),(358871361197120,358440790720576,8),(344422252339200,10170616791040,8),(378575597428758,26388279148562,8),(476639040372736,334252215369728,8),(328764881895424,281485848346624,7),(314880158626240,2613487616064,10),(530643224100920,527774183850008,9),(409636808425501,321675876106264,9),(405513639673884,35734133227544,9),(339818030563341,300235544854536,8),(367463443203283,74768938172498,9),(308275572662656,26800595943424,7),(358527763742737,6597069766672,7),(379744197633408,379469219053568,9),(329314640330752,1660139601920,8),(463582288677440,35734824419392,9),(376399122747413,306007829987344,9),(399151074377728,79175977271296,8),(329589518278656,327390459330560,9),(398738328127104,389925053136896,9),(459115505647656,619154767880,8),(379744197633408,361877033009152,9),(367600882233363,367513909133330,9),(459390383718440,458290869829640,9),(427366434474081,426679239704640,8),(296387154280451,1168248668162,8),(378713036383638,70506183213074,9),(331502943207424,43980616892416,8),(368150643027987,4400199041042,10),(340436509262656,335900954591296,9),(416197371232256,354603243143168,9),(496206967144448,494781037871104,8),(322363216364105,281681286135880,8),(321538431685193,39857296506952,8),(508235291299059,211108380016722,10),(460463454453760,457680313384960,8),(401665794617371,275297402906,10),(531468782895160,140747017879576,10),(335144891236364,35802848444424,8),(327379757604864,37108652179456,8),(472378415778496,138135994432,10),(331296781938699,296112376250378,9),(399425952391168,395835326136320,9),(339474218536960,317483983847424,8),(304427283272000,281887294898240,8),(393488149878336,35184796041280,10),(313704528769031,30786342371330,10),(380225239736342,1099785912338,10),(389871367618584,2757373198360,8),(344216093851662,300235528077322,8),(493199697117232,422281197125648,7),(403825089425408,70654778998784,10),(349095197409280,291920490004480,9),(520894554005504,8796912566272,10),(400044434497562,560900669466,11),(311443211706368,308964914905088,8),(305389439832064,1374407639040,8),(476432870588460,344268488712,9),(296318434803712,291370598924288,7),(337288079917056,317217695612928,8),(398600889171968,105563858403328,8),(330746844459019,321950749294602,9),(468117791350784,327380267171840,9),(367669601711296,83565031260224,10),(508441449938112,508388836442176,10),(322363216364105,316659499794504,8),(505142680169600,415269715968,10),(404963876519964,52776558215192,8),(404237413254848,70379906007104,11),(375002536869909,300235679072272,8),(376536561702229,2267742814288,10),(339611657491264,35734129229888,9),(366206410293267,13194424746002,8),(375689737143637,17592476762192,10),(395439138670144,70927513813056,10),(367394723726528,72707353870400,8),(432933282914304,431283981778944,8),(339611657491264,321882030358592,9),(313841967722951,313704428093506,10),(450044490833958,167126304309250,10),(313704528769031,1443125805058,10),(397817493954586,9346256273434,10),(369044314916032,71470693482560,10),(404168693776411,2210185084954,11),(374314989868373,206158512208,9),(375827176181781,69010276368,10),(422040120979487,11162959898,13)]
lemma Ob:vp 0 128 Ak = true:=by decide +kernel
lemma Oc:vp 128 128 Ak = true:=by decide +kernel
lemma Od:vp 256 128 Ak = true:=by decide +kernel
lemma Oe:vp 384 128 Ak = true:=by decide +kernel
lemma Of:vp 512 128 Ak = true:=by decide +kernel
lemma Og:vp 640 128 Ak = true:=by decide +kernel
lemma Oh:vp 768 128 Ak = true:=by decide +kernel
lemma Oi:vp 896 128 Ak = true:=by decide +kernel
lemma Oj:vp 1024 128 Ak = true:=by decide +kernel
lemma Ok:vp 1152 128 Ak = true:=by decide +kernel
lemma Ol:vp 1280 128 Ak = true:=by decide +kernel
lemma Om:vp 1408 128 Ak = true:=by decide +kernel
lemma On:vp 1536 128 Ak = true:=by decide +kernel
lemma Oo:vp 1664 128 Ak = true:=by decide +kernel
lemma Op:vp 1792 128 Ak = true:=by decide +kernel
lemma Oq:vp 1920 128 Ak = true:=by decide +kernel
lemma Os:vp 2048 128 Ak = true:=by decide +kernel
lemma Ot:vp 2176 128 Ak = true:=by decide +kernel
lemma Ou:vp 2304 128 Ak = true:=by decide +kernel
lemma Ov:vp 2432 128 Ak = true:=by decide +kernel
lemma Ow:vp 2560 128 Ak = true:=by decide +kernel
lemma Ox:vp 2688 128 Ak = true:=by decide +kernel
lemma Oy:vp 2816 128 Ak = true:=by decide +kernel
lemma Oz:vp 2944 128 Ak = true:=by decide +kernel
lemma OA:vp 3072 128 Ak = true:=by decide +kernel
lemma OB:vp 3200 128 Ak = true:=by decide +kernel
lemma OC:vp 3328 128 Ak = true:=by decide +kernel
lemma OD:vp 3456 128 Ak = true:=by decide +kernel
lemma OE:vp 3584 128 Ak = true:=by decide +kernel
lemma OF:vp 3712 128 Ak = true:=by decide +kernel
lemma OG:vp 3840 128 Ak = true:=by decide +kernel
lemma OH:vp 3968 128 Ak = true:=by decide +kernel
lemma OI:vp 4096 128 Ak = true:=by decide +kernel
lemma OJ:vp 4224 128 Ak = true:=by decide +kernel
lemma OK:vp 4352 128 Ak = true:=by decide +kernel
lemma OL:vp 4480 128 Ak = true:=by decide +kernel
lemma OM:vp 4608 128 Ak = true:=by decide +kernel
lemma ON:vp 4736 128 Ak = true:=by decide +kernel
lemma OO:vp 4864 128 Ak = true:=by decide +kernel
lemma OP:vp 4992 128 Ak = true:=by decide +kernel
lemma OQ:vp 5120 128 Ak = true:=by decide +kernel
lemma OR:vp 5248 128 Ak = true:=by decide +kernel
lemma OS:vp 5376 128 Ak = true:=by decide +kernel
lemma OT:vp 5504 128 Ak = true:=by decide +kernel
lemma OU:vp 5632 128 Ak = true:=by decide +kernel
lemma OV:vp 5760 128 Ak = true:=by decide +kernel
lemma OW:vp 5888 128 Ak = true:=by decide +kernel
lemma OX:vp 6016 128 Ak = true:=by decide +kernel
lemma OY:vp 6144 128 Ak = true:=by decide +kernel
lemma OZ:vp 6272 128 Ak = true:=by decide +kernel
lemma Pa:vp 6400 128 Ak = true:=by decide +kernel
lemma Pb:vp 6528 128 Ak = true:=by decide +kernel
lemma Pc:vp 6656 128 Ak = true:=by decide +kernel
lemma Pd:vp 6784 128 Ak = true:=by decide +kernel
lemma Pe:vp 6912 128 Ak = true:=by decide +kernel
lemma Pf:vp 7040 128 Ak = true:=by decide +kernel
lemma Pg:vp 7168 128 Ak = true:=by decide +kernel
lemma Ph:vp 7296 128 Ak = true:=by decide +kernel
lemma Pi:vp 7424 128 Ak = true:=by decide +kernel
lemma Pj:vp 7552 128 Ak = true:=by decide +kernel
lemma Pk:vp 7680 128 Ak = true:=by decide +kernel
lemma Pl:vp 7808 128 Ak = true:=by decide +kernel
lemma Pm:vp 7936 128 Ak = true:=by decide +kernel
lemma Pn:vp 8064 128 Ak = true:=by decide +kernel
lemma Po:Ak.all (vbb 13 15 Go) = true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Pp:U c9 (B 4095) 15 (B 4095):=vy 4095 13 15 Go (Ux 4095) (by decide +kernel) (by decide +kernel) (by decide +kernel) (vby (by decide:0 < 128) Po (I Ob (I Oc (I Od (I Oe (I Of (I Og (I Oh (I Oi (I Oj (I Ok (I Ol (I Om (I On (I Oo (I Op (I Oq (I Os (I Ot (I Ou (I Ov (I Ow (I Ox (I Oy (I Oz (I OA (I OB (I OC (I OD (I OE (I OF (I OG (I OH (I OI (I OJ (I OK (I OL (I OM (I ON (I OO (I OP (I OQ (I OR (I OS (I OT (I OU (I OV (I OW (I OX (I OY (I OZ (I Pa (I Pb (I Pc (I Pd (I Pe (I Pf (I Pg (I Ph (I Pi (I Pj (I Pk (I Pl (I Pm (I Pn a4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Ur 63516 Aw (Ur 60553 Aw (Ur 0 Aw (Ur 63516 Bf (Ur 3044 Bg (Ur 63516 AC (Ur 3044 AC (Ur 60553 AC (Ur 3044 Aw (Ur 60553 Aw (Ur 3044 Bf (Ur 3044 Bg (Ur 0 AC (Ur 60553 AC (Ur 0 AC (Ur 63516 Aw (Ur 0 Aw (Ur 60553 AC (Ur 3044 Bf (Ur 63516 Aw (Ur 60553 Aw (Ur 60553 AC (Ur 3044 Aw (Ur 0 Aw (Ur 0 AC (Ur 0 Bv (Ur 63516 AC (Ur 0 AC (Ur AP BE (Ur BG Bv (Ur AP Bv (Ur 60553 AC (Ur 0 Bg (Ur 3044 Bf (Ur BG BE (Ur AK Bv (Ur 60553 AC (Ur 60553 Aw (Ur 3044 AC (Ur Ck BE (Ur AI Bv (Ur 60553 Bf (Ur 63516 Aw (Ur 63516 Bg (Ur 0 Bg (Ur 3044 Bf (Ur 63516 Aw (Ur 0 Cx (Ur 60553 Aw (Ur 63516 Bg (Ur BH C2 (Ur Br Cw (Ur 0x10cb4a5b675 C2 (Ur AL Bm (Ur AK Bv (Ur Cl AM (Ur Cl BE (Ur 63516 Bf (Ur 0x1eee11606 Ce (Ur Bz C2 (Ur 0x53c9f72f68 EE (Ur 0 EG (Ur BZ Bc (Ur 0xd3adb67e37 DM (Ur 63516 Bg (Ur 3044 Aw (Ur 0x4c8a5ca7172 EA (Ur AP AM (Ur 0 DK (Ur Dp EA (Ur B6 AM (Ur 0 FU (Ur 0x6c42dddc0 Cx (Ur AP AM (Ur 0x4c8a5ca7172 EB (Ur 0x39b1453f560 Cx (Ur 0xf7708a0 FU (Ur Bd Bc (Ur Bd AM (Ur 0x19cb8bd1902 Dj (Ur AK AM (Ur 0x7e43b415645fa0 Cy (Ur 0 EC (Ur 0x1543b83c89 CP (Ur 0 Bc (Ur AI BE (Ur AI Bv (Ur 0x9687380837ee60c EI (Ur 0x6c7e87c Bm (Ur 0 Cy (Ur 0x976620660c8097f Cy (Ur CF BN (Ur 0x4ff1935 Di (Ur 0x630d7453181f3a2 Cy (Ur 0x4c9997337e5 Cx (Ur 0x4c9997337e5 C2 (Ur Br Bc (Ur AP BE (Ur 0x6685c4f7cd2bceb Cy (Ur CT Ce (Ur 0x37bc8bd6d6d49d EM (Ur Ck AM (Ur Bx Bc (Ur 0 AC (Ur 0 F3 (Ur 0x1d4cbaba7f CP (Ur 0x5a248476b926bdc EM (Ur 0 LK (Ur Bw Bm (Ur Bd AM (Ur 0x41b9e454c8 DM (Ur 3044 AC (Ur Bw BO (Ur Bx AM (Ur 0xd2b64555b4 Cx (Ur CR Cx (Ur 0x1d7af435422 Ce (Ur 0x615d49a4b93f6cc K0 (Ur Ci BX (Ur 0x7095aeabcbf9ba6 EI (Ur BG AM (Ur 0x521d9c24f10e5c103153 HW (Ur BZ Bc (Ur 0x2d07f9d10d62abd EI (Ur 0x226f14efc66 Dj (Ur BG AM (Ur 0x1e7e8b899073fa4 Cy (Ur 0x2d1ffc3c938c3c2 EL (Ur Cl Bv (Ur Ch Bc (Ur 0x32ce41e9323 C1 (Ur 0 EK (Ur C6 Ce (Ur 0 Ce (Ur 0xca5dc965f0999 HI (Ur 0x2d048bc1a9ca672 EL (Ur 0x78edbfde8ea8cbb076d HV (Ur 0x37373364757 DM (Ur 0x7fc3dad46bdb5c EM (Ur 0 Mj a4)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev mym:W Nat:=[4031,3967,3839,3583,3071,2047,4094,4030,3966,3838,3582,3070,2046,4093,4029,3965,3837,3581,3069,2045,4091,4027,3963,3835,3579,3067,2043,4087,4023,3959,3831,3575,3063,2039,4079,4015,3951,3823,3567,3055,2031,4063,3999,3935,3807,3551,3039,2015,4095]
lemma vjr:d6 c9 g4 57011257253 Gq 0 0 15 [] = true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vfe:(u7 Gq 0 0 15 [] c9 (l6 c9 g4 [] a3)).all (fun s=>mym.any (fun m=>s.ws.map J.tt == B m)) = true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bC:c5 c9 15:=bA vjr vr vfe (I Mp (I Mr (I Mt (I Mv (I Mx (I Mz (I MB (I MD (I MF (I MH (I MJ (I ML (I MN (I MP (I MR (I MT (I MV (I MX (I MZ (I M1 (I M3 (I M5 (I Na (I Nc (I Nf (I Nh (I Nj (I Nl (I Nn (I Np (I Nr (I Nt (I Nv (I Nx (I Nz (I NB (I ND (I NF (I NI (I NK (I NM (I NO (I NQ (I NS (I NU (I NW (I NY (I Oa (I Pp a4)))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vfd (C:Circuit) (hF:∀g∈C.gates,Ac g)
  (hN:PEqualNP.NotBracket.notCount C≤1) (hs:C.size≤15)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11708219482:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀i,j9 c9 (Dg c9) (g5 y0 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp cF i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 y0 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 y0 i=c9
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (bG Fs (Nat.le_of_not_lt h))
 have hfin:g5 (I3 C.gates y0) C.output=g4:=by
  rw [← cE,g5,bM,List.map_map]
  congr 1;unfold y0;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=O9 (nu2:=1) (bN C.gates hF G7.1 G7.2.1 12 y0 (Dg c9) Fs cT hinv C.output hfin) hs (by rw [Yg];exact hN)
 rw [← G7.2.2] at hb
 exact bC hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem dK (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C≤1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6)=>
   (11708219482:ℕ).testBit (6*u.val+v.val)) C):16≤C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124898__k16_aux.vfd C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
end
end PEqualNP.Outside.V_meta_124898__k16_aux
namespace PEqualNP.Outside.V_meta_124898__k16_aux.w
def wit : PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[1, 8]⟩,⟨.or,[10, 12]⟩,⟨.or,[2, 6]⟩,⟨.and,[13, 14]⟩,⟨.or,[3, 7]⟩,⟨.or,[4, 9]⟩,⟨.or,[16, 17]⟩,⟨.or,[12, 16]⟩,⟨.or,[1, 17]⟩,⟨.and,[19, 20]⟩,⟨.or,[2, 21]⟩,⟨.not,[22]⟩,⟨.and,[18, 23]⟩,⟨.or,[15, 24]⟩,⟨.and,[0, 10]⟩,⟨.or,[25, 26]⟩],27⟩
end PEqualNP.Outside.V_meta_124898__k16_aux.w
namespace PEqualNP.Outside.V_meta_124898__k16_aux
open PEqualNP.Outside.V_meta_124898__k16_aux.w in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C≤1 ∧
  C.size≤16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6)=>Nat.testBit 11708219482 (6 * i.val + j.val)) C):=by
 refine ⟨wit, ?_, by decide, by decide +kernel, by decide, by decide +kernel⟩
 simp [PEqualNP.MetaComplexity.FanInTwo,wit]
end PEqualNP.Outside.V_meta_124898__k16_aux
theorem PEqualNP.Outside.V_meta_124898__k16 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C≤1 ∧
  C.size≤16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6)=>Nat.testBit 11708219482 (6 * i.val + j.val)) C) ∧
(∀C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C≤1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6)=>Nat.testBit 11708219482 (6 * i.val + j.val)) C →
  16≤C.size)):=⟨PEqualNP.Outside.V_meta_124898__k16_aux.upper, PEqualNP.Outside.V_meta_124898__k16_aux.dK⟩
