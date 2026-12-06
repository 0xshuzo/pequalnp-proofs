import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26988_aux

theorem key : ∀ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : Bool,
    s0 = true →
    t1 = true →
    (s0 = true → t0 = true → False) →
    (s1 = true → t1 = true → False) →
    (s2 = true → t2 = true → False) →
    (s3 = true → t3 = true → False) →
    (s4 = true → t4 = true → False) →
    (s5 = true → t5 = true → False) →
    (s6 = true → t6 = true → False) →
    (s7 = true → t7 = true → False) →
    (s8 = true → t8 = true → False) →
    (s9 = true → t9 = true → False) →
    (s10 = true → t10 = true → False) →
    (s0 = true → s2 = true ∨ s5 = true) →
    (s1 = true → s2 = true ∨ s3 = true ∨ s4 = true) →
    (s2 = true → s3 = true ∨ s5 = true ∨ s6 = true) →
    (s3 = true → s4 = true ∨ s6 = true ∨ s7 = true) →
    (s4 = true → s0 = true ∨ s7 = true) →
    (s5 = true → s6 = true ∨ s8 = true ∨ s9 = true) →
    (s6 = true → s7 = true ∨ s9 = true ∨ s10 = true) →
    (s7 = true → s0 = true ∨ s10 = true) →
    (s8 = true → s1 = true ∨ s9 = true) →
    (s9 = true → s1 = true ∨ s10 = true) →
    (s10 = true → s0 = true ∨ s1 = true) →
    (t0 = true → t2 = true ∨ t5 = true) →
    (t1 = true → t2 = true ∨ t3 = true ∨ t4 = true) →
    (t2 = true → t3 = true ∨ t5 = true ∨ t6 = true) →
    (t3 = true → t4 = true ∨ t6 = true ∨ t7 = true) →
    (t4 = true → t0 = true ∨ t7 = true) →
    (t5 = true → t6 = true ∨ t8 = true ∨ t9 = true) →
    (t6 = true → t7 = true ∨ t9 = true ∨ t10 = true) →
    (t7 = true → t0 = true ∨ t10 = true) →
    (t8 = true → t1 = true ∨ t9 = true) →
    (t9 = true → t1 = true ∨ t10 = true) →
    (t10 = true → t0 = true ∨ t1 = true) → False := by
  intro s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 ha hb hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hS0 hS1 hS2 hS3 hS4 hS5 hS6 hS7 hS8 hS9 hS10 hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 hT8 hT9 hT10
  cases s0 <;> cases t0
  exact absurd ha (by decide)
  exact absurd ha (by decide)
  cases s1 <;> cases t1
  exact absurd hb (by decide)
  cases s2 <;> cases t2
  cases s5 <;> cases t5
  exact absurd (hS0 rfl) (by decide)
  exact absurd (hS0 rfl) (by decide)
  cases s3 <;> cases t3
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s6 <;> cases t6
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd6 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  cases s6 <;> cases t6
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s10 <;> cases t10
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact absurd (hT6 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd9 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd10 rfl rfl
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd6 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s6 <;> cases t6
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd6 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  cases s6 <;> cases t6
  exact absurd (hT3 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s10 <;> cases t10
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact absurd (hT6 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd9 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd6 rfl rfl
  cases s6 <;> cases t6
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd6 rfl rfl
  cases s6 <;> cases t6
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd6 rfl rfl
  exact hd7 rfl rfl
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s6 <;> cases t6
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hS3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd6 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  exact hd3 rfl rfl
  exact hd5 rfl rfl
  cases s5 <;> cases t5
  exact absurd (hS0 rfl) (by decide)
  exact absurd (hS0 rfl) (by decide)
  cases s3 <;> cases t3
  cases s6 <;> cases t6
  exact absurd (hT2 rfl) (by decide)
  cases s4 <;> cases t4
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s10 <;> cases t10
  cases s7 <;> cases t7
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd7 rfl rfl
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hS9 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT6 rfl) (by decide)
  exact absurd (hT7 rfl) (by decide)
  exact absurd (hT6 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd10 rfl rfl
  exact hd9 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s10 <;> cases t10
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact absurd (hT6 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd9 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd10 rfl rfl
  exact hd7 rfl rfl
  exact hd4 rfl rfl
  exact absurd (hT2 rfl) (by decide)
  exact hd6 rfl rfl
  cases s6 <;> cases t6
  cases s4 <;> cases t4
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  cases s7 <;> cases t7
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s10 <;> cases t10
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact absurd (hT6 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd9 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd10 rfl rfl
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s10 <;> cases t10
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact absurd (hT6 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd9 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd10 rfl rfl
  exact hd7 rfl rfl
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd4 rfl rfl
  exact hd6 rfl rfl
  cases s6 <;> cases t6
  exact absurd (hT2 rfl) (by decide)
  cases s4 <;> cases t4
  cases s7 <;> cases t7
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hS3 rfl) (by decide)
  cases s10 <;> cases t10
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd10 rfl rfl
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s10 <;> cases t10
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact absurd (hT6 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd9 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd10 rfl rfl
  exact hd7 rfl rfl
  exact hd4 rfl rfl
  exact absurd (hT2 rfl) (by decide)
  exact hd6 rfl rfl
  exact hd3 rfl rfl
  exact hd5 rfl rfl
  cases s5 <;> cases t5
  cases s3 <;> cases t3
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s6 <;> cases t6
  exact absurd (hS2 rfl) (by decide)
  exact absurd (hS2 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd6 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  cases s6 <;> cases t6
  exact absurd (hS2 rfl) (by decide)
  exact absurd (hS2 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd6 rfl rfl
  cases s6 <;> cases t6
  exact absurd (hS2 rfl) (by decide)
  exact absurd (hS2 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd6 rfl rfl
  cases s6 <;> cases t6
  exact absurd (hS2 rfl) (by decide)
  exact absurd (hS2 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd6 rfl rfl
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s6 <;> cases t6
  cases s7 <;> cases t7
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd6 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  exact hd3 rfl rfl
  cases s3 <;> cases t3
  cases s6 <;> cases t6
  exact absurd (hS2 rfl) (by decide)
  exact absurd (hS2 rfl) (by decide)
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  exact hd6 rfl rfl
  cases s6 <;> cases t6
  exact absurd (hS2 rfl) (by decide)
  exact absurd (hS2 rfl) (by decide)
  cases s4 <;> cases t4
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd4 rfl rfl
  exact hd6 rfl rfl
  cases s6 <;> cases t6
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  exact hd6 rfl rfl
  exact hd3 rfl rfl
  cases s3 <;> cases t3
  cases s6 <;> cases t6
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  exact hd6 rfl rfl
  cases s6 <;> cases t6
  cases s4 <;> cases t4
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s8 <;> cases t8
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd8 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  cases s7 <;> cases t7
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s10 <;> cases t10
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact absurd (hT6 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd9 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd10 rfl rfl
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s10 <;> cases t10
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact absurd (hT6 rfl) (by decide)
  exact hd10 rfl rfl
  exact hd9 rfl rfl
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  cases s10 <;> cases t10
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  cases s9 <;> cases t9
  exact absurd (hT6 rfl) (by decide)
  cases s8 <;> cases t8
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS5 rfl) (by decide)
  exact absurd (hS8 rfl) (by decide)
  exact hd8 rfl rfl
  exact absurd (hT6 rfl) (by decide)
  exact hd9 rfl rfl
  exact hd10 rfl rfl
  exact hd7 rfl rfl
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  cases s7 <;> cases t7
  exact absurd (hT3 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT3 rfl) (by decide)
  exact hd7 rfl rfl
  exact hd4 rfl rfl
  exact hd6 rfl rfl
  cases s6 <;> cases t6
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hS3 rfl) (by decide)
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  cases s4 <;> cases t4
  exact absurd (hT1 rfl) (by decide)
  cases s7 <;> cases t7
  exact absurd (hT4 rfl) (by decide)
  cases s10 <;> cases t10
  exact absurd (hT7 rfl) (by decide)
  cases s9 <;> cases t9
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS6 rfl) (by decide)
  exact absurd (hS9 rfl) (by decide)
  exact hd9 rfl rfl
  exact absurd (hT7 rfl) (by decide)
  exact hd10 rfl rfl
  exact absurd (hT4 rfl) (by decide)
  exact hd7 rfl rfl
  exact absurd (hT1 rfl) (by decide)
  exact hd4 rfl rfl
  exact hd6 rfl rfl
  exact hd3 rfl rfl
  exact hd5 rfl rfl
  exact hd2 rfl rfl
  exact absurd hb (by decide)
  exact hd1 rfl rfl
  exact hd0 rfl rfl

end PEqualNP.Outside.L_lib_26988_aux

theorem PEqualNP.Outside.L_lib_26988 : (let N : List (List ℕ) := [[2, 5], [2, 3, 4], [3, 5, 6], [4, 6, 7], [0, 7], [6, 8, 9], [7, 9, 10], [0, 10], [1, 9], [1, 10], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hd⟩
  classical
  have hp : ∀ i, p (i + 1) ∈ N.getD (p i) [] := fun i => (hstep i).1
  have hq : ∀ i, q (i + 1) ∈ N.getD (q i) [] := fun i => (hstep i).2
  refine PEqualNP.Outside.L_lib_26988_aux.key (decide (∃ i, p i = 0)) (decide (∃ i, p i = 1)) (decide (∃ i, p i = 2)) (decide (∃ i, p i = 3)) (decide (∃ i, p i = 4)) (decide (∃ i, p i = 5)) (decide (∃ i, p i = 6)) (decide (∃ i, p i = 7)) (decide (∃ i, p i = 8)) (decide (∃ i, p i = 9)) (decide (∃ i, p i = 10)) (decide (∃ j, q j = 0)) (decide (∃ j, q j = 1)) (decide (∃ j, q j = 2)) (decide (∃ j, q j = 3)) (decide (∃ j, q j = 4)) (decide (∃ j, q j = 5)) (decide (∃ j, q j = 6)) (decide (∃ j, q j = 7)) (decide (∃ j, q j = 8)) (decide (∃ j, q j = 9)) (decide (∃ j, q j = 10)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [decide_eq_true_eq]; exact ⟨0, hp0⟩
  · simp only [decide_eq_true_eq]; exact ⟨0, hq0⟩
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩ ⟨j, hj⟩; exact hd i j (hi.trans hj.symm)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([2, 5] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([2, 3, 4] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([3, 5, 6] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([4, 6, 7] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([0, 7] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([6, 8, 9] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([7, 9, 10] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([0, 10] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([1, 9] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([1, 10] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : p (i + 1) ∈ ([0, 1] : List ℕ) := by have h0 := hp i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([2, 5] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([2, 3, 4] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([3, 5, 6] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([4, 6, 7] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([0, 7] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([6, 8, 9] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([7, 9, 10] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl ⟨_, h⟩)
    · exact Or.inr (Or.inr (⟨_, h⟩))
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([0, 10] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([1, 9] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([1, 10] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
  · simp only [decide_eq_true_eq]; rintro ⟨i, hi⟩; have h : q (i + 1) ∈ ([0, 1] : List ℕ) := by have h0 := hq i; rw [hi] at h0; exact h0
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (⟨_, h⟩)
