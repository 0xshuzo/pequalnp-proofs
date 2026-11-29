import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_166.ExitThree
abbrev V := Fin 16
abbrev C := PEqualNP.ProofComplexity.Clause V
def value (w : Nat) (i : V) := w.testBit i.val
def bad (w : Nat) (c : C) := ∀ l∈c,value w l.1≠l.2
def hull (a b w : Nat) := ∀ i : V, value w i=value a i ∨ value w i=value b i
instance (a b w : Nat) : Decidable (hull a b w) := by unfold hull; infer_instance
def pilots : List Nat := [328, 388, 577, 2066, 4168, 4616, 4672, 5252, 8484, 8584, 10258, 17426, 18456, 32801, 32833]
def perms : List Nat := [33825, 18465, 33345, 10305, 17025, 9345, 33810, 18450, 33090, 6210, 16770, 5250, 33300, 10260, 33060, 6180, 8580, 4740, 16920, 9240, 16680, 5160, 8520, 4680]
theorem apart (F : Fin 3 → C) (color : Nat → Fin 3)
    (cover : ∀ n∈pilots,bad n (F (color n))) (safe : ∀ n∈perms,∀ i,¬bad n (F i))
    {a b w : Nat} (ha : a∈pilots) (hb : b∈pilots) (hw : w∈perms) (mix : hull a b w) :
    color a≠color b := by
  intro eq
  apply safe w hw (color a)
  intro l mem
  rcases mix l.1 with e|e
  · rw [e]; exact cover a ha _ mem
  · rw [e]; exact cover b hb _ (by simpa only [←eq] using mem)
theorem triangle : ∀ a b c d : Fin 3, a≠b → b≠c → a≠c → d≠b → d≠c → d=a := by decide
def column (k : Nat) : C := Finset.univ.filter (fun l=>l.1.val%4=k ∧ l.2=true)
def banks (k : Nat) : List Nat :=
  if k=1 then [328, 388, 4168, 5252, 18456, 32833] else
  if k=2 then [4616, 2066, 8584, 10258, 32801] else
  if k=3 then [4672, 577, 8484, 17426] else
  []

theorem bankSubset (k : Nat) (C₀ : C) (hs : ∀ w∈banks k,bad w C₀)
    (fixed : ∀ l : V×Bool,l∉column k → ∃ w∈banks k,value w l.1=l.2) : C₀ ⊆ column k := by
  intro l m
  by_contra n
  obtain ⟨w,mw,e⟩ := fixed l n
  exact hs w mw l m e
theorem forced (k : Nat) (C₀ : C) (sub : C₀⊆column k) (ok : ∀ w∈perms,¬bad w C₀)
    (sole : ∀ l∈column k, ∃ w∈perms, ∀ u∈column k, value w u.1=u.2 → u=l) : C₀=column k := by
  apply Finset.Subset.antisymm sub
  intro l lm
  obtain ⟨w,mw,uniq⟩ := sole l lm
  by_contra no
  apply ok w mw
  intro u um e
  exact no (uniq u (sub um) e ▸ um)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem classify (F : Fin 3 → C) (color : Nat → Fin 3)
    (cover : ∀ n∈pilots,bad n (F (color n))) (safe : ∀ n∈perms,∀ i,¬bad n (F i)) :
F (color 328)=column 1 ∧ F (color 4616)=column 2 ∧ F (color 4672)=column 3 := by
  have d328_4616 := apart F color cover safe (a:=328) (b:=4616) (w:=4680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d328_4672 := apart F color cover safe (a:=328) (b:=4672) (w:=4680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d4616_328 := apart F color cover safe (a:=4616) (b:=328) (w:=4680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d4616_4672 := apart F color cover safe (a:=4616) (b:=4672) (w:=4680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d4672_328 := apart F color cover safe (a:=4672) (b:=328) (w:=4680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d4672_4616 := apart F color cover safe (a:=4672) (b:=4616) (w:=4680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c328 : color 328 = color 328 := rfl
  have c4616 : color 4616 = color 4616 := rfl
  have c4672 : color 4672 = color 4672 := rfl
  have c388 : color 388=color 328 := triangle _ _ _ _ d328_4616 d4616_4672 d328_4672 (by simpa only [c4616] using apart F color cover safe (a:=388) (b:=4616) (w:=4740) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4672] using apart F color cover safe (a:=388) (b:=4672) (w:=4740) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c4168 : color 4168=color 328 := triangle _ _ _ _ d328_4616 d4616_4672 d328_4672 (by simpa only [c4616] using apart F color cover safe (a:=4168) (b:=4616) (w:=4680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4672] using apart F color cover safe (a:=4168) (b:=4672) (w:=4680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c5252 : color 5252=color 328 := triangle _ _ _ _ d328_4616 d4616_4672 d328_4672 (by simpa only [c4616] using apart F color cover safe (a:=5252) (b:=4616) (w:=4740) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4672] using apart F color cover safe (a:=5252) (b:=4672) (w:=4740) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c18456 : color 18456=color 328 := triangle _ _ _ _ d328_4616 d4616_4672 d328_4672 (by simpa only [c4616] using apart F color cover safe (a:=18456) (b:=4616) (w:=16920) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4672] using apart F color cover safe (a:=18456) (b:=4672) (w:=16920) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c32833 : color 32833=color 328 := triangle _ _ _ _ d328_4616 d4616_4672 d328_4672 (by simpa only [c4616] using apart F color cover safe (a:=32833) (b:=4616) (w:=33345) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4672] using apart F color cover safe (a:=32833) (b:=4672) (w:=33345) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c2066 : color 2066=color 4616 := triangle _ _ _ _ d4616_328 d328_4672 d4616_4672 (by simpa only [c4168] using apart F color cover safe (a:=2066) (b:=4168) (w:=6210) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4672] using apart F color cover safe (a:=2066) (b:=4672) (w:=6210) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c8584 : color 8584=color 4616 := triangle _ _ _ _ d4616_328 d328_4672 d4616_4672 (by simpa only [c328] using apart F color cover safe (a:=8584) (b:=328) (w:=8520) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4672] using apart F color cover safe (a:=8584) (b:=4672) (w:=8520) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c10258 : color 10258=color 4616 := triangle _ _ _ _ d4616_328 d328_4672 d4616_4672 (by simpa only [c328] using apart F color cover safe (a:=10258) (b:=328) (w:=8520) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4672] using apart F color cover safe (a:=10258) (b:=4672) (w:=6210) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c32801 : color 32801=color 4616 := triangle _ _ _ _ d4616_328 d328_4672 d4616_4672 (by simpa only [c388] using apart F color cover safe (a:=32801) (b:=388) (w:=33060) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4672] using apart F color cover safe (a:=32801) (b:=4672) (w:=33345) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c577 : color 577=color 4672 := triangle _ _ _ _ d4672_328 d328_4616 d4672_4616 (by simpa only [c4168] using apart F color cover safe (a:=577) (b:=4168) (w:=4680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4616] using apart F color cover safe (a:=577) (b:=4616) (w:=4680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c8484 : color 8484=color 4672 := triangle _ _ _ _ d4672_328 d328_4616 d4672_4616 (by simpa only [c328] using apart F color cover safe (a:=8484) (b:=328) (w:=8520) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c2066] using apart F color cover safe (a:=8484) (b:=2066) (w:=10260) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have c17426 : color 17426=color 4672 := triangle _ _ _ _ d4672_328 d328_4616 d4672_4616 (by simpa only [c388] using apart F color cover safe (a:=17426) (b:=388) (w:=16770) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simpa only [c4616] using apart F color cover safe (a:=17426) (b:=4616) (w:=16920) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  refine ⟨?_,?_,?_⟩
  · apply forced 1 (F (color 328))
    · apply bankSubset 1
      · intro w hw
        simp only [banks,if_pos,if_neg,Nat.reduceEq,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
        · simpa only [c328] using cover 328 (by decide +kernel)
        · simpa only [c388] using cover 388 (by decide +kernel)
        · simpa only [c4168] using cover 4168 (by decide +kernel)
        · simpa only [c5252] using cover 5252 (by decide +kernel)
        · simpa only [c18456] using cover 18456 (by decide +kernel)
        · simpa only [c32833] using cover 32833 (by decide +kernel)
      · decide +kernel
    · exact fun w hw=>safe w hw _
    · decide +kernel
  · apply forced 2 (F (color 4616))
    · apply bankSubset 2
      · intro w hw
        simp only [banks,if_pos,if_neg,Nat.reduceEq,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl|rfl
        · simpa only [c4616] using cover 4616 (by decide +kernel)
        · simpa only [c2066] using cover 2066 (by decide +kernel)
        · simpa only [c8584] using cover 8584 (by decide +kernel)
        · simpa only [c10258] using cover 10258 (by decide +kernel)
        · simpa only [c32801] using cover 32801 (by decide +kernel)
      · decide +kernel
    · exact fun w hw=>safe w hw _
    · decide +kernel
  · apply forced 3 (F (color 4672))
    · apply bankSubset 3
      · intro w hw
        simp only [banks,if_pos,if_neg,Nat.reduceEq,List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl|rfl|rfl
        · simpa only [c4672] using cover 4672 (by decide +kernel)
        · simpa only [c577] using cover 577 (by decide +kernel)
        · simpa only [c8484] using cover 8484 (by decide +kernel)
        · simpa only [c17426] using cover 17426 (by decide +kernel)
      · decide +kernel
    · exact fun w hw=>safe w hw _
    · decide +kernel
end PEqualNP.Outside.L_pcx_166.ExitThree
