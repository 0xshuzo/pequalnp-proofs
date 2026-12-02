import PEqualNP.Defs
import Std.Tactic.BVDecide
namespace PEqualNP.Outside.L_meta_8526_aux.LocalFour
abbrev I := Fin 6
def hi (z : Fin 3) : I := ⟨z.val+3,by omega⟩
def lo (z : Fin 3) : I := ⟨z.val,by omega⟩
def picks (E : I → I → Bool) : Prop :=
  ∃a b c d : Fin 3, E (lo a) (lo c)=false ∧ E (lo a) (hi d)=false ∧
    E (hi b) (lo c)=false ∧ E (hi b) (hi d)=false
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
set_option linter.unusedVariables false in
theorem matrix (E X Y : I → I → Bool)
    (dx : ∀ i j : I, i≠j → i.val/3=j.val/3 → X i j=false)
    (dy : ∀ i j : I, i≠j → i.val/3=j.val/3 → Y i j=false)
    (cx : ∀ i j k : I, X i j=true → E i k=E j k)
    (cy : ∀ i j k : I, Y i j=true → E k i=E k j)
    (ux : ∀ i j k : I, X i j=true → X i k=true → X j k=true)
    (vx : ∀ i j k : I, X j i=true → X k i=true → X j k=true)
    (uy : ∀ i j k : I, Y i j=true → Y i k=true → Y j k=true)
    (vy : ∀ i j k : I, Y j i=true → Y k i=true → Y j k=true)
    (sq : ∀i k j l : I, X i k=true ∨ Y j l=true ∨ E i j=false ∨ E k j=false ∨ E i l=false ∨ E k l=false) :
    picks E := by
  by_contra no
  have fail (i k j l : Fin 3) :
      E (lo i) (lo j)=true ∨ E (lo i) (hi l)=true ∨ E (hi k) (lo j)=true ∨ E (hi k) (hi l)=true := by
    by_contra! h
    apply no
    exact ⟨i,k,j,l,by simpa using h.1,by simpa using h.2.1,by simpa using h.2.2.1,by simpa using h.2.2.2⟩
  have q0 := dx 0 1 (by decide) (by decide)
  have q1 := dy 0 1 (by decide) (by decide)
  have q2 := sq 0 1 0 1
  have q3 := sq 0 1 0 2
  have q4 := sq 0 1 0 3
  have q5 := sq 0 1 0 4
  have q6 := sq 0 1 0 5
  have q7 := sq 0 1 1 2
  have q8 := sq 0 1 1 3
  have q9 := sq 0 1 1 4
  have q10 := sq 0 1 1 5
  have q11 := sq 0 1 2 3
  have q12 := sq 0 1 2 4
  have q13 := sq 0 1 2 5
  have q14 := sq 0 1 3 4
  have q15 := sq 0 1 3 5
  have q16 := sq 0 1 4 5
  have q17 := dx 0 2 (by decide) (by decide)
  have q18 := dy 0 2 (by decide) (by decide)
  have q19 := sq 0 2 0 1
  have q20 := sq 0 2 0 2
  have q21 := sq 0 2 0 3
  have q22 := sq 0 2 0 4
  have q23 := sq 0 2 0 5
  have q24 := sq 0 2 1 2
  have q25 := sq 0 2 1 3
  have q26 := sq 0 2 1 4
  have q27 := sq 0 2 1 5
  have q28 := sq 0 2 2 3
  have q29 := sq 0 2 2 4
  have q30 := sq 0 2 2 5
  have q31 := sq 0 2 3 4
  have q32 := sq 0 2 3 5
  have q33 := sq 0 2 4 5
  have q34 := sq 0 3 0 1
  have q35 := sq 0 3 0 2
  have q36 := sq 0 3 0 3
  have q37 := sq 0 3 0 4
  have q38 := sq 0 3 0 5
  have q39 := sq 0 3 1 2
  have q40 := sq 0 3 1 3
  have q41 := sq 0 3 1 4
  have q42 := sq 0 3 1 5
  have q43 := sq 0 3 2 3
  have q44 := sq 0 3 2 4
  have q45 := sq 0 3 2 5
  have q46 := sq 0 3 3 4
  have q47 := sq 0 3 3 5
  have q48 := sq 0 3 4 5
  have q49 := sq 0 4 0 1
  have q50 := sq 0 4 0 2
  have q51 := sq 0 4 0 3
  have q52 := sq 0 4 0 4
  have q53 := sq 0 4 0 5
  have q54 := sq 0 4 1 2
  have q55 := sq 0 4 1 3
  have q56 := sq 0 4 1 4
  have q57 := sq 0 4 1 5
  have q58 := sq 0 4 2 3
  have q59 := sq 0 4 2 4
  have q60 := sq 0 4 2 5
  have q61 := sq 0 4 3 4
  have q62 := sq 0 4 3 5
  have q63 := sq 0 4 4 5
  have q64 := sq 0 5 0 1
  have q65 := sq 0 5 0 2
  have q66 := sq 0 5 0 3
  have q67 := sq 0 5 0 4
  have q68 := sq 0 5 0 5
  have q69 := sq 0 5 1 2
  have q70 := sq 0 5 1 3
  have q71 := sq 0 5 1 4
  have q72 := sq 0 5 1 5
  have q73 := sq 0 5 2 3
  have q74 := sq 0 5 2 4
  have q75 := sq 0 5 2 5
  have q76 := sq 0 5 3 4
  have q77 := sq 0 5 3 5
  have q78 := sq 0 5 4 5
  have q79 := dx 1 2 (by decide) (by decide)
  have q80 := dy 1 2 (by decide) (by decide)
  have q81 := sq 1 2 0 1
  have q82 := sq 1 2 0 2
  have q83 := sq 1 2 0 3
  have q84 := sq 1 2 0 4
  have q85 := sq 1 2 0 5
  have q86 := sq 1 2 1 2
  have q87 := sq 1 2 1 3
  have q88 := sq 1 2 1 4
  have q89 := sq 1 2 1 5
  have q90 := sq 1 2 2 3
  have q91 := sq 1 2 2 4
  have q92 := sq 1 2 2 5
  have q93 := sq 1 2 3 4
  have q94 := sq 1 2 3 5
  have q95 := sq 1 2 4 5
  have q96 := sq 1 3 0 1
  have q97 := sq 1 3 0 2
  have q98 := sq 1 3 0 3
  have q99 := sq 1 3 0 4
  have q100 := sq 1 3 0 5
  have q101 := sq 1 3 1 2
  have q102 := sq 1 3 1 3
  have q103 := sq 1 3 1 4
  have q104 := sq 1 3 1 5
  have q105 := sq 1 3 2 3
  have q106 := sq 1 3 2 4
  have q107 := sq 1 3 2 5
  have q108 := sq 1 3 3 4
  have q109 := sq 1 3 3 5
  have q110 := sq 1 3 4 5
  have q111 := sq 1 4 0 1
  have q112 := sq 1 4 0 2
  have q113 := sq 1 4 0 3
  have q114 := sq 1 4 0 4
  have q115 := sq 1 4 0 5
  have q116 := sq 1 4 1 2
  have q117 := sq 1 4 1 3
  have q118 := sq 1 4 1 4
  have q119 := sq 1 4 1 5
  have q120 := sq 1 4 2 3
  have q121 := sq 1 4 2 4
  have q122 := sq 1 4 2 5
  have q123 := sq 1 4 3 4
  have q124 := sq 1 4 3 5
  have q125 := sq 1 4 4 5
  have q126 := sq 1 5 0 1
  have q127 := sq 1 5 0 2
  have q128 := sq 1 5 0 3
  have q129 := sq 1 5 0 4
  have q130 := sq 1 5 0 5
  have q131 := sq 1 5 1 2
  have q132 := sq 1 5 1 3
  have q133 := sq 1 5 1 4
  have q134 := sq 1 5 1 5
  have q135 := sq 1 5 2 3
  have q136 := sq 1 5 2 4
  have q137 := sq 1 5 2 5
  have q138 := sq 1 5 3 4
  have q139 := sq 1 5 3 5
  have q140 := sq 1 5 4 5
  have q141 := sq 2 3 0 1
  have q142 := sq 2 3 0 2
  have q143 := sq 2 3 0 3
  have q144 := sq 2 3 0 4
  have q145 := sq 2 3 0 5
  have q146 := sq 2 3 1 2
  have q147 := sq 2 3 1 3
  have q148 := sq 2 3 1 4
  have q149 := sq 2 3 1 5
  have q150 := sq 2 3 2 3
  have q151 := sq 2 3 2 4
  have q152 := sq 2 3 2 5
  have q153 := sq 2 3 3 4
  have q154 := sq 2 3 3 5
  have q155 := sq 2 3 4 5
  have q156 := sq 2 4 0 1
  have q157 := sq 2 4 0 2
  have q158 := sq 2 4 0 3
  have q159 := sq 2 4 0 4
  have q160 := sq 2 4 0 5
  have q161 := sq 2 4 1 2
  have q162 := sq 2 4 1 3
  have q163 := sq 2 4 1 4
  have q164 := sq 2 4 1 5
  have q165 := sq 2 4 2 3
  have q166 := sq 2 4 2 4
  have q167 := sq 2 4 2 5
  have q168 := sq 2 4 3 4
  have q169 := sq 2 4 3 5
  have q170 := sq 2 4 4 5
  have q171 := sq 2 5 0 1
  have q172 := sq 2 5 0 2
  have q173 := sq 2 5 0 3
  have q174 := sq 2 5 0 4
  have q175 := sq 2 5 0 5
  have q176 := sq 2 5 1 2
  have q177 := sq 2 5 1 3
  have q178 := sq 2 5 1 4
  have q179 := sq 2 5 1 5
  have q180 := sq 2 5 2 3
  have q181 := sq 2 5 2 4
  have q182 := sq 2 5 2 5
  have q183 := sq 2 5 3 4
  have q184 := sq 2 5 3 5
  have q185 := sq 2 5 4 5
  have q186 := dx 3 4 (by decide) (by decide)
  have q187 := dy 3 4 (by decide) (by decide)
  have q188 := sq 3 4 0 1
  have q189 := sq 3 4 0 2
  have q190 := sq 3 4 0 3
  have q191 := sq 3 4 0 4
  have q192 := sq 3 4 0 5
  have q193 := sq 3 4 1 2
  have q194 := sq 3 4 1 3
  have q195 := sq 3 4 1 4
  have q196 := sq 3 4 1 5
  have q197 := sq 3 4 2 3
  have q198 := sq 3 4 2 4
  have q199 := sq 3 4 2 5
  have q200 := sq 3 4 3 4
  have q201 := sq 3 4 3 5
  have q202 := sq 3 4 4 5
  have q203 := dx 3 5 (by decide) (by decide)
  have q204 := dy 3 5 (by decide) (by decide)
  have q205 := sq 3 5 0 1
  have q206 := sq 3 5 0 2
  have q207 := sq 3 5 0 3
  have q208 := sq 3 5 0 4
  have q209 := sq 3 5 0 5
  have q210 := sq 3 5 1 2
  have q211 := sq 3 5 1 3
  have q212 := sq 3 5 1 4
  have q213 := sq 3 5 1 5
  have q214 := sq 3 5 2 3
  have q215 := sq 3 5 2 4
  have q216 := sq 3 5 2 5
  have q217 := sq 3 5 3 4
  have q218 := sq 3 5 3 5
  have q219 := sq 3 5 4 5
  have q220 := dx 4 5 (by decide) (by decide)
  have q221 := dy 4 5 (by decide) (by decide)
  have q222 := sq 4 5 0 1
  have q223 := sq 4 5 0 2
  have q224 := sq 4 5 0 3
  have q225 := sq 4 5 0 4
  have q226 := sq 4 5 0 5
  have q227 := sq 4 5 1 2
  have q228 := sq 4 5 1 3
  have q229 := sq 4 5 1 4
  have q230 := sq 4 5 1 5
  have q231 := sq 4 5 2 3
  have q232 := sq 4 5 2 4
  have q233 := sq 4 5 2 5
  have q234 := sq 4 5 3 4
  have q235 := sq 4 5 3 5
  have q236 := sq 4 5 4 5
  have q237 := cx 0 3 0
  have q238 := cy 0 3 0
  have q239 := cx 0 3 1
  have q240 := cy 0 3 1
  have q241 := cx 0 3 2
  have q242 := cy 0 3 2
  have q243 := cx 0 3 3
  have q244 := cy 0 3 3
  have q245 := cx 0 3 4
  have q246 := cy 0 3 4
  have q247 := cx 0 3 5
  have q248 := cy 0 3 5
  have q249 := ux 0 3 4
  have q250 := uy 0 3 4
  have q251 := ux 0 3 5
  have q252 := uy 0 3 5
  have q253 := vx 3 0 1
  have q254 := vy 3 0 1
  have q255 := vx 3 0 2
  have q256 := vy 3 0 2
  have q257 := cx 0 4 0
  have q258 := cy 0 4 0
  have q259 := cx 0 4 1
  have q260 := cy 0 4 1
  have q261 := cx 0 4 2
  have q262 := cy 0 4 2
  have q263 := cx 0 4 3
  have q264 := cy 0 4 3
  have q265 := cx 0 4 4
  have q266 := cy 0 4 4
  have q267 := cx 0 4 5
  have q268 := cy 0 4 5
  have q269 := ux 0 4 5
  have q270 := uy 0 4 5
  have q271 := vx 4 0 1
  have q272 := vy 4 0 1
  have q273 := vx 4 0 2
  have q274 := vy 4 0 2
  have q275 := cx 0 5 0
  have q276 := cy 0 5 0
  have q277 := cx 0 5 1
  have q278 := cy 0 5 1
  have q279 := cx 0 5 2
  have q280 := cy 0 5 2
  have q281 := cx 0 5 3
  have q282 := cy 0 5 3
  have q283 := cx 0 5 4
  have q284 := cy 0 5 4
  have q285 := cx 0 5 5
  have q286 := cy 0 5 5
  have q287 := vx 5 0 1
  have q288 := vy 5 0 1
  have q289 := vx 5 0 2
  have q290 := vy 5 0 2
  have q291 := cx 1 3 0
  have q292 := cy 1 3 0
  have q293 := cx 1 3 1
  have q294 := cy 1 3 1
  have q295 := cx 1 3 2
  have q296 := cy 1 3 2
  have q297 := cx 1 3 3
  have q298 := cy 1 3 3
  have q299 := cx 1 3 4
  have q300 := cy 1 3 4
  have q301 := cx 1 3 5
  have q302 := cy 1 3 5
  have q303 := ux 1 3 4
  have q304 := uy 1 3 4
  have q305 := ux 1 3 5
  have q306 := uy 1 3 5
  have q307 := vx 3 1 2
  have q308 := vy 3 1 2
  have q309 := cx 1 4 0
  have q310 := cy 1 4 0
  have q311 := cx 1 4 1
  have q312 := cy 1 4 1
  have q313 := cx 1 4 2
  have q314 := cy 1 4 2
  have q315 := cx 1 4 3
  have q316 := cy 1 4 3
  have q317 := cx 1 4 4
  have q318 := cy 1 4 4
  have q319 := cx 1 4 5
  have q320 := cy 1 4 5
  have q321 := ux 1 4 5
  have q322 := uy 1 4 5
  have q323 := vx 4 1 2
  have q324 := vy 4 1 2
  have q325 := cx 1 5 0
  have q326 := cy 1 5 0
  have q327 := cx 1 5 1
  have q328 := cy 1 5 1
  have q329 := cx 1 5 2
  have q330 := cy 1 5 2
  have q331 := cx 1 5 3
  have q332 := cy 1 5 3
  have q333 := cx 1 5 4
  have q334 := cy 1 5 4
  have q335 := cx 1 5 5
  have q336 := cy 1 5 5
  have q337 := vx 5 1 2
  have q338 := vy 5 1 2
  have q339 := cx 2 3 0
  have q340 := cy 2 3 0
  have q341 := cx 2 3 1
  have q342 := cy 2 3 1
  have q343 := cx 2 3 2
  have q344 := cy 2 3 2
  have q345 := cx 2 3 3
  have q346 := cy 2 3 3
  have q347 := cx 2 3 4
  have q348 := cy 2 3 4
  have q349 := cx 2 3 5
  have q350 := cy 2 3 5
  have q351 := ux 2 3 4
  have q352 := uy 2 3 4
  have q353 := ux 2 3 5
  have q354 := uy 2 3 5
  have q355 := cx 2 4 0
  have q356 := cy 2 4 0
  have q357 := cx 2 4 1
  have q358 := cy 2 4 1
  have q359 := cx 2 4 2
  have q360 := cy 2 4 2
  have q361 := cx 2 4 3
  have q362 := cy 2 4 3
  have q363 := cx 2 4 4
  have q364 := cy 2 4 4
  have q365 := cx 2 4 5
  have q366 := cy 2 4 5
  have q367 := ux 2 4 5
  have q368 := uy 2 4 5
  have q369 := cx 2 5 0
  have q370 := cy 2 5 0
  have q371 := cx 2 5 1
  have q372 := cy 2 5 1
  have q373 := cx 2 5 2
  have q374 := cy 2 5 2
  have q375 := cx 2 5 3
  have q376 := cy 2 5 3
  have q377 := cx 2 5 4
  have q378 := cy 2 5 4
  have q379 := cx 2 5 5
  have q380 := cy 2 5 5
  have q381 : E 0 0=true ∨ E 0 3=true ∨ E 3 0=true ∨ E 3 3=true := fail 0 0 0 0
  have q382 : E 0 0=true ∨ E 0 4=true ∨ E 3 0=true ∨ E 3 4=true := fail 0 0 0 1
  have q383 : E 0 0=true ∨ E 0 5=true ∨ E 3 0=true ∨ E 3 5=true := fail 0 0 0 2
  have q384 : E 0 1=true ∨ E 0 3=true ∨ E 3 1=true ∨ E 3 3=true := fail 0 0 1 0
  have q385 : E 0 1=true ∨ E 0 4=true ∨ E 3 1=true ∨ E 3 4=true := fail 0 0 1 1
  have q386 : E 0 1=true ∨ E 0 5=true ∨ E 3 1=true ∨ E 3 5=true := fail 0 0 1 2
  have q387 : E 0 2=true ∨ E 0 3=true ∨ E 3 2=true ∨ E 3 3=true := fail 0 0 2 0
  have q388 : E 0 2=true ∨ E 0 4=true ∨ E 3 2=true ∨ E 3 4=true := fail 0 0 2 1
  have q389 : E 0 2=true ∨ E 0 5=true ∨ E 3 2=true ∨ E 3 5=true := fail 0 0 2 2
  have q390 : E 0 0=true ∨ E 0 3=true ∨ E 4 0=true ∨ E 4 3=true := fail 0 1 0 0
  have q391 : E 0 0=true ∨ E 0 4=true ∨ E 4 0=true ∨ E 4 4=true := fail 0 1 0 1
  have q392 : E 0 0=true ∨ E 0 5=true ∨ E 4 0=true ∨ E 4 5=true := fail 0 1 0 2
  have q393 : E 0 1=true ∨ E 0 3=true ∨ E 4 1=true ∨ E 4 3=true := fail 0 1 1 0
  have q394 : E 0 1=true ∨ E 0 4=true ∨ E 4 1=true ∨ E 4 4=true := fail 0 1 1 1
  have q395 : E 0 1=true ∨ E 0 5=true ∨ E 4 1=true ∨ E 4 5=true := fail 0 1 1 2
  have q396 : E 0 2=true ∨ E 0 3=true ∨ E 4 2=true ∨ E 4 3=true := fail 0 1 2 0
  have q397 : E 0 2=true ∨ E 0 4=true ∨ E 4 2=true ∨ E 4 4=true := fail 0 1 2 1
  have q398 : E 0 2=true ∨ E 0 5=true ∨ E 4 2=true ∨ E 4 5=true := fail 0 1 2 2
  have q399 : E 0 0=true ∨ E 0 3=true ∨ E 5 0=true ∨ E 5 3=true := fail 0 2 0 0
  have q400 : E 0 0=true ∨ E 0 4=true ∨ E 5 0=true ∨ E 5 4=true := fail 0 2 0 1
  have q401 : E 0 0=true ∨ E 0 5=true ∨ E 5 0=true ∨ E 5 5=true := fail 0 2 0 2
  have q402 : E 0 1=true ∨ E 0 3=true ∨ E 5 1=true ∨ E 5 3=true := fail 0 2 1 0
  have q403 : E 0 1=true ∨ E 0 4=true ∨ E 5 1=true ∨ E 5 4=true := fail 0 2 1 1
  have q404 : E 0 1=true ∨ E 0 5=true ∨ E 5 1=true ∨ E 5 5=true := fail 0 2 1 2
  have q405 : E 0 2=true ∨ E 0 3=true ∨ E 5 2=true ∨ E 5 3=true := fail 0 2 2 0
  have q406 : E 0 2=true ∨ E 0 4=true ∨ E 5 2=true ∨ E 5 4=true := fail 0 2 2 1
  have q407 : E 0 2=true ∨ E 0 5=true ∨ E 5 2=true ∨ E 5 5=true := fail 0 2 2 2
  have q408 : E 1 0=true ∨ E 1 3=true ∨ E 3 0=true ∨ E 3 3=true := fail 1 0 0 0
  have q409 : E 1 0=true ∨ E 1 4=true ∨ E 3 0=true ∨ E 3 4=true := fail 1 0 0 1
  have q410 : E 1 0=true ∨ E 1 5=true ∨ E 3 0=true ∨ E 3 5=true := fail 1 0 0 2
  have q411 : E 1 1=true ∨ E 1 3=true ∨ E 3 1=true ∨ E 3 3=true := fail 1 0 1 0
  have q412 : E 1 1=true ∨ E 1 4=true ∨ E 3 1=true ∨ E 3 4=true := fail 1 0 1 1
  have q413 : E 1 1=true ∨ E 1 5=true ∨ E 3 1=true ∨ E 3 5=true := fail 1 0 1 2
  have q414 : E 1 2=true ∨ E 1 3=true ∨ E 3 2=true ∨ E 3 3=true := fail 1 0 2 0
  have q415 : E 1 2=true ∨ E 1 4=true ∨ E 3 2=true ∨ E 3 4=true := fail 1 0 2 1
  have q416 : E 1 2=true ∨ E 1 5=true ∨ E 3 2=true ∨ E 3 5=true := fail 1 0 2 2
  have q417 : E 1 0=true ∨ E 1 3=true ∨ E 4 0=true ∨ E 4 3=true := fail 1 1 0 0
  have q418 : E 1 0=true ∨ E 1 4=true ∨ E 4 0=true ∨ E 4 4=true := fail 1 1 0 1
  have q419 : E 1 0=true ∨ E 1 5=true ∨ E 4 0=true ∨ E 4 5=true := fail 1 1 0 2
  have q420 : E 1 1=true ∨ E 1 3=true ∨ E 4 1=true ∨ E 4 3=true := fail 1 1 1 0
  have q421 : E 1 1=true ∨ E 1 4=true ∨ E 4 1=true ∨ E 4 4=true := fail 1 1 1 1
  have q422 : E 1 1=true ∨ E 1 5=true ∨ E 4 1=true ∨ E 4 5=true := fail 1 1 1 2
  have q423 : E 1 2=true ∨ E 1 3=true ∨ E 4 2=true ∨ E 4 3=true := fail 1 1 2 0
  have q424 : E 1 2=true ∨ E 1 4=true ∨ E 4 2=true ∨ E 4 4=true := fail 1 1 2 1
  have q425 : E 1 2=true ∨ E 1 5=true ∨ E 4 2=true ∨ E 4 5=true := fail 1 1 2 2
  have q426 : E 1 0=true ∨ E 1 3=true ∨ E 5 0=true ∨ E 5 3=true := fail 1 2 0 0
  have q427 : E 1 0=true ∨ E 1 4=true ∨ E 5 0=true ∨ E 5 4=true := fail 1 2 0 1
  have q428 : E 1 0=true ∨ E 1 5=true ∨ E 5 0=true ∨ E 5 5=true := fail 1 2 0 2
  have q429 : E 1 1=true ∨ E 1 3=true ∨ E 5 1=true ∨ E 5 3=true := fail 1 2 1 0
  have q430 : E 1 1=true ∨ E 1 4=true ∨ E 5 1=true ∨ E 5 4=true := fail 1 2 1 1
  have q431 : E 1 1=true ∨ E 1 5=true ∨ E 5 1=true ∨ E 5 5=true := fail 1 2 1 2
  have q432 : E 1 2=true ∨ E 1 3=true ∨ E 5 2=true ∨ E 5 3=true := fail 1 2 2 0
  have q433 : E 1 2=true ∨ E 1 4=true ∨ E 5 2=true ∨ E 5 4=true := fail 1 2 2 1
  have q434 : E 1 2=true ∨ E 1 5=true ∨ E 5 2=true ∨ E 5 5=true := fail 1 2 2 2
  have q435 : E 2 0=true ∨ E 2 3=true ∨ E 3 0=true ∨ E 3 3=true := fail 2 0 0 0
  have q436 : E 2 0=true ∨ E 2 4=true ∨ E 3 0=true ∨ E 3 4=true := fail 2 0 0 1
  have q437 : E 2 0=true ∨ E 2 5=true ∨ E 3 0=true ∨ E 3 5=true := fail 2 0 0 2
  have q438 : E 2 1=true ∨ E 2 3=true ∨ E 3 1=true ∨ E 3 3=true := fail 2 0 1 0
  have q439 : E 2 1=true ∨ E 2 4=true ∨ E 3 1=true ∨ E 3 4=true := fail 2 0 1 1
  have q440 : E 2 1=true ∨ E 2 5=true ∨ E 3 1=true ∨ E 3 5=true := fail 2 0 1 2
  have q441 : E 2 2=true ∨ E 2 3=true ∨ E 3 2=true ∨ E 3 3=true := fail 2 0 2 0
  have q442 : E 2 2=true ∨ E 2 4=true ∨ E 3 2=true ∨ E 3 4=true := fail 2 0 2 1
  have q443 : E 2 2=true ∨ E 2 5=true ∨ E 3 2=true ∨ E 3 5=true := fail 2 0 2 2
  have q444 : E 2 0=true ∨ E 2 3=true ∨ E 4 0=true ∨ E 4 3=true := fail 2 1 0 0
  have q445 : E 2 0=true ∨ E 2 4=true ∨ E 4 0=true ∨ E 4 4=true := fail 2 1 0 1
  have q446 : E 2 0=true ∨ E 2 5=true ∨ E 4 0=true ∨ E 4 5=true := fail 2 1 0 2
  have q447 : E 2 1=true ∨ E 2 3=true ∨ E 4 1=true ∨ E 4 3=true := fail 2 1 1 0
  have q448 : E 2 1=true ∨ E 2 4=true ∨ E 4 1=true ∨ E 4 4=true := fail 2 1 1 1
  have q449 : E 2 1=true ∨ E 2 5=true ∨ E 4 1=true ∨ E 4 5=true := fail 2 1 1 2
  have q450 : E 2 2=true ∨ E 2 3=true ∨ E 4 2=true ∨ E 4 3=true := fail 2 1 2 0
  have q451 : E 2 2=true ∨ E 2 4=true ∨ E 4 2=true ∨ E 4 4=true := fail 2 1 2 1
  have q452 : E 2 2=true ∨ E 2 5=true ∨ E 4 2=true ∨ E 4 5=true := fail 2 1 2 2
  have q453 : E 2 0=true ∨ E 2 3=true ∨ E 5 0=true ∨ E 5 3=true := fail 2 2 0 0
  have q454 : E 2 0=true ∨ E 2 4=true ∨ E 5 0=true ∨ E 5 4=true := fail 2 2 0 1
  have q455 : E 2 0=true ∨ E 2 5=true ∨ E 5 0=true ∨ E 5 5=true := fail 2 2 0 2
  have q456 : E 2 1=true ∨ E 2 3=true ∨ E 5 1=true ∨ E 5 3=true := fail 2 2 1 0
  have q457 : E 2 1=true ∨ E 2 4=true ∨ E 5 1=true ∨ E 5 4=true := fail 2 2 1 1
  have q458 : E 2 1=true ∨ E 2 5=true ∨ E 5 1=true ∨ E 5 5=true := fail 2 2 1 2
  have q459 : E 2 2=true ∨ E 2 3=true ∨ E 5 2=true ∨ E 5 3=true := fail 2 2 2 0
  have q460 : E 2 2=true ∨ E 2 4=true ∨ E 5 2=true ∨ E 5 4=true := fail 2 2 2 1
  have q461 : E 2 2=true ∨ E 2 5=true ∨ E 5 2=true ∨ E 5 5=true := fail 2 2 2 2
  clear no fail dx dy cx cy ux vx uy vy sq
  bv_decide
theorem graphPicks {α : Type} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (square : ∀a b c d : α, a≠b → c≠d → G.Adj a c → G.Adj b c → G.Adj a d → ¬G.Adj b d)
    (p l : I → α)
    (pd : ∀i j : I, i≠j → i.val/3=j.val/3 → p i≠p j)
    (ld : ∀i j : I, i≠j → i.val/3=j.val/3 → l i≠l j) :
    ∃a b c d : Fin 3, ¬G.Adj (p (lo a)) (l (lo c)) ∧ ¬G.Adj (p (lo a)) (l (hi d)) ∧
      ¬G.Adj (p (hi b)) (l (lo c)) ∧ ¬G.Adj (p (hi b)) (l (hi d)) := by
  let E := fun i j : I => decide (G.Adj (p i) (l j))
  let X := fun i j : I => decide (p i = p j)
  let Y := fun i j : I => decide (l i = l j)
  suffices h : picks E by simpa [picks,E] using h
  apply matrix E X Y
  · intro i j ij e
    simpa [X] using pd i j ij e
  · intro i j ij e
    simpa [Y] using ld i j ij e
  · intro i j k h
    simp only [X, decide_eq_true_eq] at h
    simp [E,h]
  · intro i j k h
    simp only [Y, decide_eq_true_eq] at h
    simp [E,h]
  · intro i j k a b
    simpa [X] using ((of_decide_eq_true a).symm.trans (of_decide_eq_true b))
  · intro i j k a b
    simpa [X] using ((of_decide_eq_true a).trans (of_decide_eq_true b).symm)
  · intro i j k a b
    simpa [Y] using ((of_decide_eq_true a).symm.trans (of_decide_eq_true b))
  · intro i j k a b
    simpa [Y] using ((of_decide_eq_true a).trans (of_decide_eq_true b).symm)
  · intro i k j m
    simp only [X,Y,E,decide_eq_true_eq,decide_eq_false_iff_not]
    by_contra! h
    exact square _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
end PEqualNP.Outside.L_meta_8526_aux.LocalFour
namespace PEqualNP.Outside.L_meta_8526_aux.Raw

open PEqualNP.AndCount

abbrev V := Fin 42

abbrev rel (a b : V) : Prop :=
  a.val < 21 ∧ 21 ≤ b.val ∧ (b.val + 21 - a.val) % 21 ∈ ([0, 5, 7, 17, 20] : List ℕ)

abbrev adj (a b : V) : Prop := rel a b ∨ rel b a

def graph : SimpleGraph V := SimpleGraph.fromRel rel

def color (v : V) : Bool := decide (v.val < 21)

lemma edge_iff (a b : V) : graph.Adj a b ↔ adj a b := by
  rw [graph, SimpleGraph.fromRel_adj]
  refine and_iff_right_of_imp ?_
  rintro (h | h) rfl <;> omega

lemma adj_symm {a b : V} : adj a b → adj b a := Or.symm

lemma adj_color {a b : V} (h : adj a b) : color a ≠ color b := by
  rcases h with h | h
  · simp [color, h.1, not_lt_of_ge h.2.1]
  · simp [color, h.1, not_lt_of_ge h.2.1]

def raw (C : AndCountCircuit 42) (i : Fin C.size) (s : Bool) : Finset V :=
  if s then C.leftVars i else C.rightVars i

def part (C : AndCountCircuit 42) (i : Fin C.size) (s t : Bool) : Finset V :=
  (raw C i s).filter fun v => color v = t

lemma hit_transfer (C : AndCountCircuit 42) (U W : Finset V)
    (h : ∀ i s v, v ∈ raw C i s → v ∈ U → ∃ w ∈ raw C i s, w ∈ W) :
    ∀ d i, C.gateValFuel U d i = true → C.gateValFuel W d i = true := by
  intro d
  induction d with
  | zero => simp [AndCountCircuit.gateValFuel]
  | succ d ih =>
    intro i hi
    have transfer (s : Bool) (F : Finset (Fin C.size))
        (hs : AndCountCircuit.sideTrue U (raw C i s) F i (C.gateValFuel U d) = true) :
        AndCountCircuit.sideTrue W (raw C i s) F i (C.gateValFuel W d) = true := by
      unfold AndCountCircuit.sideTrue at hs ⊢
      rw [decide_eq_true_eq] at hs ⊢
      rcases hs with ⟨v, hv, hvU⟩ | ⟨j, hj, hji, hjU⟩
      · exact Or.inl (h i s v hv hvU)
      · exact Or.inr ⟨j, hj, hji, ih j hjU⟩
    simp only [AndCountCircuit.gateValFuel, Bool.and_eq_true] at hi ⊢
    exact ⟨transfer true _ hi.1, transfer false _ hi.2⟩


instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def hood (v : V) : Finset V := Finset.univ.filter (fun b => graph.Adj v b)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem deg : ∀ v:V, (hood v).card = 5 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma commonBound : ∀v w:V, v≠w → (hood v ∩ hood w).card ≤ 1 := by decide +kernel
lemma neighbor (v : V) (W : Finset V) (away : v∉W) (few : W.card≤4) :
    ∃b, graph.Adj v b ∧ ∀w∈W, ¬graph.Adj w b := by
  classical
  by_contra! all
  let U := W.biUnion fun w => hood v ∩ hood w
  have cap : U.card≤W.card*1 := by
    apply Finset.card_biUnion_le_card_mul
    intro w hw
    apply commonBound
    rintro rfl
    exact away hw
  have subset : hood v ⊆ U := by
    intro b hb
    obtain ⟨w,hw,edge⟩ := all b (Finset.mem_filter.mp hb).2
    exact Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_inter.mpr ⟨hb,Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩⟩⟩
  have h := Finset.card_le_card subset
  rw [deg] at h
  omega
def readers (C:AndCountCircuit 42) (v:V) : Finset (Fin C.size) :=
  Finset.univ.filter fun i => v∈C.leftVars i ∨ v∈C.rightVars i
def independent (I:Finset V) := ∀a∈I,∀b∈I,¬graph.Adj a b

theorem separates_all (C : AndCountCircuit 42) (correct : C.Computes graph)
    (dis : ∀i,Disjoint (C.leftVars i) (C.rightVars i))
    (v:V) (few : (readers C v).card ≤ 4) (I:Finset V) (indep: independent I) (hv:v∉I) :
    ∃i s, v∈raw C i s ∧ Disjoint (raw C i s) I := by
  classical
  by_contra! fail
  have alt (i:Fin C.size) (s:Bool) (a:v∈raw C i s) : ∃w∈I,w∈raw C i s := by
    by_contra! empty
    apply fail i s a
    exact Finset.disjoint_left.mpr (fun w hw hi => empty w hi hw)
  let R := readers C v
  have chooseOne (j:R) : ∃w∈I,∀s,v∈raw C j.val s → w∈raw C j.val s := by
    obtain hl|hr := (Finset.mem_filter.mp j.property).2
    · obtain ⟨w,wi,wl⟩ := alt j.val true hl
      refine ⟨w,wi,?_⟩
      intro s hs
      cases s
      · exact False.elim (Finset.disjoint_left.mp (dis j.val) hl hs)
      · exact wl
    · obtain ⟨w,wi,wr⟩ := alt j.val false hr
      refine ⟨w,wi,?_⟩
      intro s hs
      cases s
      · exact wr
      · exact False.elim (Finset.disjoint_left.mp (dis j.val) hs hr)
  choose f hi same using chooseOne
  let W := Finset.univ.image f
  have sub : W ⊆ I := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    exact hi j
  have bound : W.card ≤ 4 := by
    calc
      W.card ≤ (Finset.univ : Finset R).card := Finset.card_image_le
      _ = R.card := by simp
      _ ≤ 4 := few
  obtain ⟨b,vb,none⟩ := neighbor v W (fun h => hv (sub h)) bound
  let J := insert b W
  have neg : independent J := by
    intro x hx y hy e
    rcases Finset.mem_insert.mp hx with rfl|xw <;> rcases Finset.mem_insert.mp hy with rfl|yw
    · exact graph.loopless.irrefl _ e
    · exact none _ yw e.symm
    · exact none _ xw e
    · exact indep _ (sub xw) _ (sub yw) e
  have pos := (correct {v,b}).mpr ⟨v,by simp,b,by simp,vb⟩
  have push (i:Fin C.size) (s:Bool) (u:V) (hr:u∈raw C i s) (hu:u∈({v,b}:Finset V)) :
      ∃w∈raw C i s,w∈J := by
    rcases Finset.mem_insert.mp hu with rfl|single
    · have mem : i∈R := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        cases s
        · exact Or.inr hr
        · exact Or.inl hr
      let j : R := ⟨i,mem⟩
      exact ⟨f j,same j s hr,Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
    · have ub := Finset.mem_singleton.mp single
      exact ⟨u,hr,Finset.mem_insert.mpr (Or.inl ub)⟩
  have outEmpty : C.outVars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have ev : C.eval {a} = true := by
      rw [AndCountCircuit.eval,decide_eq_true_eq]
      exact Or.inl ⟨a,ha,by simp⟩
    obtain ⟨x,hx,y,hy,e⟩ := (correct _).mp ev
    simp only [Finset.mem_singleton] at hx hy
    rw [hx,hy] at e
    exact graph.loopless.irrefl a e
  have ev : C.eval J = true := by
    simp only [AndCountCircuit.eval,decide_eq_true_eq,outEmpty,Finset.notMem_empty,false_and,
      exists_false,false_or] at pos ⊢
    obtain ⟨i,hi0,vpos⟩ := pos
    exact ⟨i,hi0,hit_transfer C {v,b} J push C.size i vpos⟩
  obtain ⟨x,hx,y,hy,e⟩ := (correct _).mp ev
  exact neg _ hx _ hy e
end PEqualNP.Outside.L_meta_8526_aux.Raw
namespace PEqualNP.Outside.L_meta_8526_aux.Raw
def choice (A B D : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ d ∈ D, ¬graph.Adj a b ∧ ¬graph.Adj a d ∧ ¬graph.Adj b d

theorem rot {A B D : Finset V} (h : choice B D A) : choice A B D := by
  obtain ⟨b,hb,d,hd,a,ha,n1,n2,n3⟩ := h
  exact ⟨a,ha,b,hb,d,hd,fun j=>n2 j.symm,fun j=>n3 j.symm,n1⟩

def wing (A : Finset V) (t : Bool) := A.filter (fun v=>color v=t)

lemma majority (A : Finset V) (big : 3≤A.card) : ∃t:Bool,2≤(wing A t).card := by
  have sum := Finset.card_filter_add_card_filter_not (s:=A) (fun v=>color v=true)
  have eq : A.filter (fun v=>¬color v=true) = wing A false := by
    ext v
    cases h : color v <;> simp [wing,h]
  rw [eq] at sum
  change (wing A true).card + (wing A false).card = A.card at sum
  by_cases yes : 2≤(wing A true).card
  · exact ⟨true,yes⟩
  · exact ⟨false,by omega⟩

lemma sameColour {a b:V} (h:color a=color b) : ¬graph.Adj a b :=
  fun j=>(adj_color (edge_iff _ _ |>.mp j)) h

theorem twoMajor (A B D : Finset V) (t:Bool) (a2:2≤(wing A t).card)
    (b2:2≤(wing B t).card) (d3:3≤D.card) : choice A B D := by
  classical
  obtain ⟨a,ha,x,hx,ax⟩ := Finset.one_lt_card.mp (show 1<(wing A t).card by omega)
  obtain ⟨b,hb,y,hy,b_y⟩ := Finset.one_lt_card.mp (show 1<(wing B t).card by omega)
  have few : ((hood a ∩ hood x) ∪ (hood b ∩ hood y)).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (commonBound a x ax) (commonBound b y b_y))
  have out : ∃d∈D,d∉((hood a ∩ hood x) ∪ (hood b ∩ hood y)) := by
    by_contra! no
    have le := Finset.card_le_card (show D ⊆ _ from fun d hd=>no d hd)
    omega
  obtain ⟨d,hd,out⟩ := out
  have selectTwo (p q:V) (out: d∉hood p ∩ hood q) :
      ∃ r:V, (r=p ∨ r=q) ∧ ¬graph.Adj r d := by
    by_cases yes : graph.Adj p d
    · refine ⟨q,Or.inr rfl,?_⟩
      intro qd
      exact out (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,qd⟩⟩)
    · exact ⟨p,Or.inl rfl,yes⟩
  obtain ⟨v,vchoice,vd⟩ := selectTwo a x (fun h=>out (Finset.mem_union_left _ h))
  obtain ⟨w,wchoice,wd⟩ := selectTwo b y (fun h=>out (Finset.mem_union_right _ h))
  have av : v∈wing A t := vchoice.elim (fun e=> e.symm ▸ ha) (fun e=> e.symm ▸ hx)
  have bw : w∈wing B t := wchoice.elim (fun e=> e.symm ▸ hb) (fun e=> e.symm ▸ hy)
  obtain ⟨av,vt⟩ := Finset.mem_filter.mp av
  obtain ⟨bw,wt⟩ := Finset.mem_filter.mp bw
  exact ⟨v,av,w,bw,d,hd,sameColour (vt.trans wt.symm),vd,wd⟩

theorem triple (A B D : Finset V) (a:3≤A.card) (b:3≤B.card) (d:3≤D.card) :
    choice A B D := by
  obtain ⟨x,hx⟩ := majority A a
  obtain ⟨y,hy⟩ := majority B b
  obtain ⟨z,hz⟩ := majority D d
  by_cases e:x=y
  · subst y; exact twoMajor A B D x hx hy d
  by_cases f:y=z
  · subst z; exact rot (twoMajor B D A y hy hz a)
  have g:z=x := by cases x <;> cases y <;> cases z <;> simp_all
  subst z
  exact rot (rot (twoMajor D A B x hz hx b))

end PEqualNP.Outside.L_meta_8526_aux.Raw
namespace PEqualNP.Outside.L_meta_8526_aux.Raw
open PEqualNP.AndCount
def pick (C:AndCountCircuit 42) (v:V) (j:Fin C.size) : Bool := decide (v∈C.leftVars j)
lemma readIndex (C:AndCountCircuit 42) {v:V} {j:Fin C.size} {s:Bool}
    (contains : v∈raw C j s) : j∈readers C v := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  cases s
  · exact Or.inr contains
  · exact Or.inl contains
lemma readAt (C:AndCountCircuit 42) {v:V} {j:Fin C.size} (hj:j∈readers C v) :
    v∈raw C j (pick C v j) := by
  obtain h|h := (Finset.mem_filter.mp hj).2
  · simpa [pick,h,raw] using h
  · by_cases z:v∈C.leftVars j
    · simpa [pick,z,raw] using z
    · simpa [pick,z,raw] using h
lemma readSide (C:AndCountCircuit 42) (dis:∀i,Disjoint (C.leftVars i) (C.rightVars i))
    {v:V} {j:Fin C.size} {s:Bool} (mem:v∈raw C j s) : s=pick C v j := by
  cases s
  · have no : v∉C.leftVars j := fun h=>Finset.disjoint_left.mp (dis j) h mem
    simp [pick,no]
  · change v∈C.leftVars j at mem
    simp [pick,mem]

lemma isolated (w:V) : independent {w} := by
  intro x hx y hy
  have h : x=w := Finset.mem_singleton.mp hx
  have g : y=w := Finset.mem_singleton.mp hy
  rw [h,g]
  exact graph.loopless.irrefl _
lemma joinInd {s:Finset V} {x:V} (hs:independent s) (ok:∀a∈s,¬graph.Adj x a) :
    independent (insert x s) := by
  intro a ha b hb e
  rcases Finset.mem_insert.mp ha with rfl|ah <;> rcases Finset.mem_insert.mp hb with rfl|bh
  · exact graph.loopless.irrefl _ e
  · exact ok _ bh e
  · exact ok _ ah e.symm
  · exact hs _ ah _ bh e
end PEqualNP.Outside.L_meta_8526_aux.Raw
namespace PEqualNP.Outside.L_meta_8526_aux.Raw
open PEqualNP.AndCount
def every4 (i j k l : Fin 4) := ∀ n : Fin 4, n=i ∨ n=j ∨ n=k ∨ n=l
instance {i j k l : Fin 4} : Decidable (every4 i j k l) := by unfold every4; infer_instance

def pat3 (g : Fin 4 → Bool → Bool) := ∃i j k l : Fin 4, every4 i j k l ∧
  ∃t : Bool, g i t=true ∧ g j t=true ∧ g k t=true
def pat2 (g : Fin 4 → Bool → Bool) := ∃i j k l : Fin 4, every4 i j k l ∧
  g i false=false ∧ g j false=false ∧ g k true=false ∧ g l true=false
instance {g : Fin 4 → Bool → Bool} : Decidable (pat3 g) := by unfold pat3; infer_instance
instance {g : Fin 4 → Bool → Bool} : Decidable (pat2 g) := by unfold pat2; infer_instance
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem classify : ∀ g : Fin 4 → Bool → Bool, (∀i, g i false=true ∨ g i true=true) →
    pat3 g ∨ pat2 g := by decide +kernel

def hits (I A : Finset V) := ∃x∈I,x∈A
def joint (A B D E : Finset V) := ∃ I : Finset V, independent I ∧
  hits I A ∧ hits I B ∧ hits I D ∧ hits I E
lemma buildJoint {A B D E : Finset V} {a b d e : V} (aa:a∈A) (bb:b∈B) (dd:d∈D) (ee:e∈E)
    (ab:¬graph.Adj a b) (ad:¬graph.Adj a d) (ae:¬graph.Adj a e)
    (bd:¬graph.Adj b d) (be:¬graph.Adj b e) (de:¬graph.Adj d e) : joint A B D E := by
  have ide : independent {d,e} := joinInd (isolated e) (by simpa using de)
  have ibe : independent {b,d,e} := joinInd ide (by simpa using ⟨bd,be⟩)
  have iae : independent {a,b,d,e} := joinInd ibe (by simpa using ⟨ab,ad,ae⟩)
  exact ⟨_,iae,⟨a,by simp,aa⟩,⟨b,by simp,bb⟩,⟨d,by simp,dd⟩,⟨e,by simp,ee⟩⟩
lemma threeMajor (A B D E : Finset V) (t:Bool) (ha:2≤(wing A t).card)
    (hb:2≤(wing B t).card) (hd:2≤(wing D t).card) (he:4≤E.card) : joint A B D E := by
  classical
  obtain ⟨a,aa,a',aa',da⟩ := Finset.one_lt_card.mp (show 1<(wing A t).card by omega)
  obtain ⟨b,bb,b',bb',db⟩ := Finset.one_lt_card.mp (show 1<(wing B t).card by omega)
  obtain ⟨d,dd,d',dd',ds⟩ := Finset.one_lt_card.mp (show 1<(wing D t).card by omega)
  let H := ((hood a ∩ hood a') ∪ (hood b ∩ hood b')) ∪ (hood d ∩ hood d')
  have bound : H.card≤3 := by
    have h1 := Finset.card_union_le (hood a∩hood a') (hood b∩hood b')
    have h2 := Finset.card_union_le ((hood a∩hood a')∪(hood b∩hood b')) (hood d∩hood d')
    have h3 := commonBound a a' da
    have h4 := commonBound b b' db
    have h5 := commonBound d d' ds
    dsimp [H]
    omega
  have outside : ∃e∈E,e∉H := by
    by_contra! h
    have h' := Finset.card_le_card (show E⊆H from h)
    omega
  obtain ⟨e,ee,out⟩ := outside
  have choose {S : Finset V} {x y : V} (xx:x∈wing S t) (yy:y∈wing S t) (away:e∉hood x∩hood y) :
      ∃u∈S,color u=t ∧ ¬graph.Adj u e := by
    obtain ⟨dx,cx⟩:=Finset.mem_filter.mp xx
    obtain ⟨dy,cy⟩:=Finset.mem_filter.mp yy
    by_cases h : graph.Adj x e
    · refine ⟨y,dy,cy,fun he => away (Finset.mem_inter.mpr ⟨?_,?_⟩)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    · exact ⟨x,dx,cx,h⟩
  have outs : (e∉hood a∩hood a' ∧ e∉hood b∩hood b') ∧ e∉hood d∩hood d' := by
    simpa [H,not_or,and_assoc] using out
  obtain ⟨x,xs,xc,xe⟩:=choose aa aa' outs.1.1
  obtain ⟨y,ys,yc,ye⟩:=choose bb bb' outs.1.2
  obtain ⟨z,zs,zc,ze⟩:=choose dd dd' outs.2
  exact buildJoint xs ys zs ee (sameColour (xc.trans yc.symm)) (sameColour (xc.trans zc.symm)) xe
    (sameColour (yc.trans zc.symm)) ye ze

lemma wingSum (A:Finset V) : (wing A true).card+(wing A false).card=A.card := by
  have h := Finset.card_filter_add_card_filter_not (s:=A) (fun v=>color v=true)
  have eq : A.filter (fun v=>¬color v=true) = wing A false := by
    ext v
    cases e : color v <;> simp [wing,e]
  rw [eq] at h
  exact h
def twoThree := ∀ A B D E : Finset V,
  3≤(wing A true).card → 3≤(wing B true).card →
  3≤(wing D false).card → 3≤(wing E false).card → joint A B D E
theorem fourth (geo : twoThree) (S : Fin 4→Finset V) (big : ∀i,4≤(S i).card) :
    ∃I : Finset V, independent I ∧ ∀i,hits I (S i) := by
  let g := fun i t => decide (2≤(wing (S i) t).card)
  have any (i : Fin 4) : g i false=true ∨ g i true=true := by
    have z := wingSum (S i)
    have h := big i
    simp [g]
    omega
  have finish (i j k l:Fin 4) (scope:every4 i j k l) (h:joint (S i) (S j) (S k) (S l)) :
      ∃I : Finset V, independent I ∧ ∀i,hits I (S i) := by
    obtain ⟨I,ind,h1,h2,h3,h4⟩:=h
    refine ⟨I,ind,fun a => ?_⟩
    rcases scope a with rfl|rfl|rfl|rfl <;> assumption
  rcases classify g any with case1|case2
  · obtain ⟨i,j,k,l,scope,t,m1,m2,m3⟩:=case1
    exact finish i j k l scope (threeMajor _ _ _ _ t (of_decide_eq_true m1)
      (of_decide_eq_true m2) (of_decide_eq_true m3) (big l))
  · obtain ⟨i,j,k,l,scope,m1,m2,m3,m4⟩:=case2
    have pos (i:Fin 4) (h:g i false=false) : 3≤(wing (S i) true).card := by
      have hw := wingSum (S i)
      have hd := big i
      simp [g] at h
      omega
    have neg (i:Fin 4) (h:g i true=false) : 3≤(wing (S i) false).card := by
      have hw := wingSum (S i)
      have hd := big i
      simp [g] at h
      omega
    exact finish i j k l scope (geo _ _ _ _ (pos i m1) (pos j m2) (neg k m3) (neg l m4))

theorem narrowArm (geo : twoThree) (C : AndCountCircuit 42) (correct : C.Computes graph)
    (dis : ∀j,Disjoint (C.leftVars j) (C.rightVars j)) (v:V) (cap:(readers C v).card≤4) :
    ∃j s, v∈raw C j s ∧ (raw C j s).card≤4 := by
  classical
  by_contra! fail
  let R := readers C v
  obtain ⟨j,s,hj,_⟩ := separates_all C correct dis v cap ∅ (by intro a ha; simp at ha) (by simp)
  have rj : j∈R := readIndex C hj
  letI : Nonempty R := ⟨⟨j,rj⟩⟩
  let e := Fintype.equivFin R
  have pos : 0<Fintype.card R := Fintype.card_pos
  have lim : Fintype.card R≤4 := by simpa [R] using cap
  let idx (i:Fin 4) : R := e.symm ⟨i.val%Fintype.card R,Nat.mod_lt _ pos⟩
  have sur : Function.Surjective idx := by
    intro k
    refine ⟨⟨(e k).val,Nat.lt_of_lt_of_le (e k).isLt lim⟩,?_⟩
    apply e.injective
    change e (e.symm _) = e k
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    exact Nat.mod_eq_of_lt (e k).isLt
  let S (i:Fin 4) := (raw C (idx i).val (pick C v (idx i).val)).erase v
  have big (i:Fin 4) : 4≤(S i).card := by
    have a:=readAt C (idx i).property
    have b:=fail _ _ a
    simp only [S,Finset.card_erase_of_mem a]
    omega
  obtain ⟨I,ind,hit⟩ := fourth geo S big
  let W := I.erase v
  obtain ⟨q,t,qm,miss⟩:=separates_all C correct dis v cap W
    (fun a ha b hb=>ind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)) (by simp [W])
  let k : R := ⟨q,readIndex C qm⟩
  obtain ⟨i,ei⟩ := sur k
  obtain ⟨a,ai,as'⟩:=hit i
  have qeq : (idx i).val=q := congrArg Subtype.val ei
  have am : a∈(raw C q (pick C v q)).erase v := by simpa [S,qeq] using as'
  obtain ⟨av,inc⟩:=Finset.mem_erase.mp am
  exact Finset.disjoint_left.mp miss ((readSide C dis qm).symm ▸ inc) (Finset.mem_erase.mpr ⟨av,ai⟩)
end PEqualNP.Outside.L_meta_8526_aux.Raw
namespace PEqualNP.Outside.L_meta_8526_aux.Raw
open PEqualNP.Outside.L_meta_8526_aux.LocalFour
theorem sixItems (A B : Finset V) (t : Bool) (ha : 3≤(wing A t).card)
    (hb : 3≤(wing B t).card) : ∃f : PEqualNP.Outside.L_meta_8526_aux.LocalFour.I → V,
    (∀i : Fin 3, f (lo i) ∈ wing A t) ∧ (∀i : Fin 3, f (hi i) ∈ wing B t) ∧
    ∀i j : PEqualNP.Outside.L_meta_8526_aux.LocalFour.I, i≠j → i.val/3=j.val/3 → f i≠f j := by
  obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc⟩:=Finset.two_lt_card.mp (show 2<(wing A t).card by omega)
  obtain ⟨d,md,e,me,h,mh,de,dh,eh⟩:=Finset.two_lt_card.mp (show 2<(wing B t).card by omega)
  refine ⟨![a,b,c,d,e,h],?_,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact ma | exact mb | exact mc
  · intro i
    fin_cases i <;> first | exact md | exact me | exact mh
  · intro i j ij eq
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm ab,Ne.symm ac,Ne.symm bc,
      Ne.symm de,Ne.symm dh,Ne.symm eh]
theorem twoThreeGeometry : twoThree := by
  intro A B D E ha hb hd he
  obtain ⟨x,xa,xb,xd⟩:=sixItems A B true ha hb
  obtain ⟨y,yd,ye,ydis⟩:=sixItems D E false hd he
  have sq : ∀a b c d:V,a≠b → c≠d → graph.Adj a c → graph.Adj b c → graph.Adj a d → ¬graph.Adj b d := by
    intro a b c d ab cd ac bc ad bd
    apply cd
    apply Finset.card_le_one.mp (commonBound a b ab)
    · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ac⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bc⟩⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ad⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bd⟩⟩
  obtain ⟨a,b,c,d,ac,ad,bc,bd⟩:=graphPicks graph sq x y xd ydis
  obtain ⟨ma,ca⟩:=Finset.mem_filter.mp (xa a)
  obtain ⟨mb,cb⟩:=Finset.mem_filter.mp (xb b)
  obtain ⟨mc,cc⟩:=Finset.mem_filter.mp (yd c)
  obtain ⟨md,cd⟩:=Finset.mem_filter.mp (ye d)
  exact buildJoint ma mb mc md (sameColour (ca.trans cb.symm)) ac ad bc bd (sameColour (cc.trans cd.symm))
theorem uniformWidth (C : PEqualNP.AndCount.AndCountCircuit 42) (correct : C.Computes graph)
    (dis : ∀j,Disjoint (C.leftVars j) (C.rightVars j)) (v:V) (cap:(readers C v).card≤4) :
    ∃j s, v∈raw C j s ∧ (raw C j s).card≤4 := narrowArm twoThreeGeometry C correct dis v cap
end PEqualNP.Outside.L_meta_8526_aux.Raw
