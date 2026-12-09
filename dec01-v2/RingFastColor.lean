import Mathlib

namespace RingPacked

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 48000000

def cellWeight : ℕ → ℕ
  | 24 => 1
  | 34 => 1
  | 42 => 7
  | 46 => 7
  | 52 => 7
  | 56 => 7
  | 67 => 2
  | 77 => 2
  | 84 => 7
  | 87 => 5
  | 88 => 5
  | 94 => 7
  | 97 => 5
  | 98 => 5
  | 104 => 5
  | 114 => 5
  | 121 => 2
  | 122 => 5
  | 124 => 5
  | 131 => 2
  | 132 => 5
  | 134 => 5
  | 141 => 5
  | 144 => 3
  | 148 => 2
  | 151 => 5
  | 154 => 3
  | 158 => 2
  | _ => 0


def repeatBlock (span base : Nat) : Nat → Nat
  | 0 => base
  | k+1 => let v := repeatBlock span base k
           v ||| (v <<< (span*2^k))

def flag (r : Nat) (pos : Bool) : Nat :=
  let d := 2048 * 2^r
  let ones := 2^d - 1
  repeatBlock (2*d) (if pos then ones <<< d else ones) (8-r)

def valid := repeatBlock 2048 (2^1152-1) 9

def neighbor (j r : Nat) := if j%2=0 then r-1 else min 8 (r+1)

def extra (j r : Nat) (o a b : Bool) : Nat :=
  if b then 0 else if (j=0 ∨ j=10) ∧ r=0 then 1
  else if o then 1 else if (j%2=0 ∧ r=0) ∨ (j%2=1 ∧ r=8) then 0
  else if a then 1 else 0

def row (p j r : Nat) : Nat :=
  let d := 2048 * 2^r
  let lo := p &&& flag r false
  let hi := p &&& flag r true
  let c := hi >>> d
  let even := j%2=0
  let zero := if (j=0 ∨ j=10) ∧ r=0 then (lo ||| c) <<< 128
    else if (even ∧ r=0) ∨ (¬even ∧ r=8) then lo ||| (c <<< 128)
    else let v := if even then r-1 else r+1
         (lo &&& flag v false) ||| (((lo &&& flag v true) ||| c) <<< 128)
  let one := (hi ||| (lo <<< d)) <<< cellWeight (20*r+j)
  (zero ||| one) &&& valid

def listPack (L : List Nat) (v : Nat) := L.foldr (fun s z => (v <<< (2048*s)) ||| z) 0
def badMask := (List.range 9).foldr (fun k z => ((2^31-1) <<< (32+128*k)) ||| z) 0
def flow (P : Nat) := (List.range 180).foldl (fun p z =>
    let j := z/9
    let r := if j%2=0 then z%9 else 8-z%9
    row p j r) P

def safe (L : List Nat) := (flow (listPack L 1) &&& listPack L badMask)=0
def group (i : Nat) : List Nat := (if i < 6 then (if i < 3 then (if i < 1 then [510,511] else (if i < 2 then [0,1,2,4,8] else [254,255,382,383,446,447,478,479,494,495,502,503,506,507,508,509])) else (if i < 4 then [3,5,6,9,10,12,16,17,18,20,24,32,33,34,36,40,48,64,65,66,68,72,80,128,129,130,132,136,144,256,257,258,260,264,272] else (if i < 5 then [126,127,190,191,222,223,238,239,246,247,250,251,252,253,318,319,350,351,366,367,374,375,378,379,380,381,414,415,430,431,438,439,442,443,444,445,462,463,470,471,474,475,476,477,486,487,490,491,492,493,498,499,500,501,504,505] else [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,96,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,160,161,162,164,168,176,192,193,194,196,200,208,259,261,262,265,266,268,273,274,276,280,288,289,290,292,296,304,320,321,322,324,328,336,384,385,386,388,392,400]))) else (if i < 9 then (if i < 7 then [62,63,94,95,110,111,118,119,122,123,124,125,158,159,174,175,182,183,186,187,188,189,206,207,214,215,218,219,220,221,230,231,234,235,236,237,242,243,244,245,248,249,286,287,302,303,310,311,314,315,316,317,334,335,342,343,346,347,348,349,358,359,362,363,364,365,370,371,372,373,376,377,398,399,406,407,410,411,412,413,422,423,426,427,428,429,434,435,436,437,440,441,454,458,459,460,461,466,467,468,469,472,473,482,483,484,485,488,489] else (if i < 8 then [455,496,497] else [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,224,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,352,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,416,417,418,420,424,432,450,452,456,464])) else (if i < 10 then [448,449] else (if i < 11 then [31,47,55,59,61,79,87,91,93,103,107,109,115,117,121,143,151,155,157,167,171,173,179,181,185,199,203,205,211,213,217,227,229,233,271,279,283,285,295,299,301,307,309,313,327,331,333,339,341,345,355,357,361,391,395,397,403,405,409,419,421,425,451,453,457] else [241,369,433,465,480,481]))))
def pick (i : Nat) : Nat := (if i < 256 then (if i < 128 then (if i < 64 then (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then 1 else (if i < 3 then 1 else 3)) else (if i < 6 then (if i < 5 then 1 else 3) else (if i < 7 then 3 else 5))) else (if i < 12 then (if i < 10 then (if i < 9 then 1 else 3) else (if i < 11 then 3 else 5)) else (if i < 14 then (if i < 13 then 3 else 5) else (if i < 15 then 5 else 8)))) else (if i < 24 then (if i < 20 then (if i < 18 then 3 else (if i < 19 then 3 else 5)) else (if i < 22 then (if i < 21 then 3 else 5) else (if i < 23 then 5 else 8))) else (if i < 28 then (if i < 26 then (if i < 25 then 3 else 5) else (if i < 27 then 5 else 8)) else (if i < 30 then (if i < 29 then 5 else 8) else (if i < 31 then 8 else 10))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then 3 else (if i < 35 then 3 else 5)) else (if i < 38 then (if i < 37 then 3 else 5) else (if i < 39 then 5 else 8))) else (if i < 44 then (if i < 42 then (if i < 41 then 3 else 5) else (if i < 43 then 5 else 8)) else (if i < 46 then (if i < 45 then 5 else 8) else (if i < 47 then 8 else 10)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 3 else 5) else (if i < 51 then 5 else 8)) else (if i < 54 then (if i < 53 then 5 else 8) else (if i < 55 then 8 else 10))) else (if i < 60 then (if i < 58 then (if i < 57 then 5 else 8) else (if i < 59 then 8 else 10)) else (if i < 62 then (if i < 61 then 8 else 10) else 6))))) else (if i < 96 then (if i < 80 then (if i < 72 then (if i < 68 then (if i < 66 then 3 else (if i < 67 then 3 else 5)) else (if i < 70 then (if i < 69 then 3 else 5) else (if i < 71 then 5 else 8))) else (if i < 76 then (if i < 74 then (if i < 73 then 3 else 5) else (if i < 75 then 5 else 8)) else (if i < 78 then (if i < 77 then 5 else 8) else (if i < 79 then 8 else 10)))) else (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then 3 else 5) else (if i < 83 then 5 else 8)) else (if i < 86 then (if i < 85 then 5 else 8) else (if i < 87 then 8 else 10))) else (if i < 92 then (if i < 90 then (if i < 89 then 5 else 8) else (if i < 91 then 8 else 10)) else (if i < 94 then (if i < 93 then 8 else 10) else 6)))) else (if i < 112 then (if i < 104 then (if i < 100 then (if i < 98 then 5 else (if i < 99 then 5 else 8)) else (if i < 102 then (if i < 101 then 5 else 8) else (if i < 103 then 8 else 10))) else (if i < 108 then (if i < 106 then (if i < 105 then 5 else 8) else (if i < 107 then 8 else 10)) else (if i < 110 then (if i < 109 then 8 else 10) else 6))) else (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then 5 else 8) else (if i < 115 then 8 else 10)) else (if i < 118 then (if i < 117 then 8 else 10) else 6)) else (if i < 124 then (if i < 122 then (if i < 121 then 8 else 10) else 6) else (if i < 126 then 6 else 4)))))) else (if i < 192 then (if i < 160 then (if i < 144 then (if i < 136 then (if i < 132 then (if i < 130 then 3 else (if i < 131 then 3 else 5)) else (if i < 134 then (if i < 133 then 3 else 5) else (if i < 135 then 5 else 8))) else (if i < 140 then (if i < 138 then (if i < 137 then 3 else 5) else (if i < 139 then 5 else 8)) else (if i < 142 then (if i < 141 then 5 else 8) else (if i < 143 then 8 else 10)))) else (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then 3 else 5) else (if i < 147 then 5 else 8)) else (if i < 150 then (if i < 149 then 5 else 8) else (if i < 151 then 8 else 10))) else (if i < 156 then (if i < 154 then (if i < 153 then 5 else 8) else (if i < 155 then 8 else 10)) else (if i < 158 then (if i < 157 then 8 else 10) else 6)))) else (if i < 176 then (if i < 168 then (if i < 164 then (if i < 162 then 5 else (if i < 163 then 5 else 8)) else (if i < 166 then (if i < 165 then 5 else 8) else (if i < 167 then 8 else 10))) else (if i < 172 then (if i < 170 then (if i < 169 then 5 else 8) else (if i < 171 then 8 else 10)) else (if i < 174 then (if i < 173 then 8 else 10) else 6))) else (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then 5 else 8) else (if i < 179 then 8 else 10)) else (if i < 182 then (if i < 181 then 8 else 10) else 6)) else (if i < 188 then (if i < 186 then (if i < 185 then 8 else 10) else 6) else (if i < 190 then 6 else 4))))) else (if i < 224 then (if i < 208 then (if i < 200 then (if i < 196 then (if i < 194 then 5 else (if i < 195 then 5 else 8)) else (if i < 198 then (if i < 197 then 5 else 8) else (if i < 199 then 8 else 10))) else (if i < 204 then (if i < 202 then (if i < 201 then 5 else 8) else (if i < 203 then 8 else 10)) else (if i < 206 then (if i < 205 then 8 else 10) else 6))) else (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then 5 else 8) else (if i < 211 then 8 else 10)) else (if i < 214 then (if i < 213 then 8 else 10) else 6)) else (if i < 220 then (if i < 218 then (if i < 217 then 8 else 10) else 6) else (if i < 222 then 6 else 4)))) else (if i < 240 then (if i < 232 then (if i < 228 then (if i < 226 then 8 else (if i < 227 then 8 else 10)) else (if i < 230 then (if i < 229 then 8 else 10) else 6)) else (if i < 236 then (if i < 234 then (if i < 233 then 8 else 10) else 6) else (if i < 238 then 6 else 4))) else (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then 8 else 11) else 6) else (if i < 246 then 6 else 4)) else (if i < 252 then (if i < 250 then 6 else 4) else (if i < 254 then 4 else 2))))))) else (if i < 384 then (if i < 320 then (if i < 288 then (if i < 272 then (if i < 264 then (if i < 260 then (if i < 258 then 3 else (if i < 259 then 3 else 5)) else (if i < 262 then (if i < 261 then 3 else 5) else (if i < 263 then 5 else 8))) else (if i < 268 then (if i < 266 then (if i < 265 then 3 else 5) else (if i < 267 then 5 else 8)) else (if i < 270 then (if i < 269 then 5 else 8) else (if i < 271 then 8 else 10)))) else (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then 3 else 5) else (if i < 275 then 5 else 8)) else (if i < 278 then (if i < 277 then 5 else 8) else (if i < 279 then 8 else 10))) else (if i < 284 then (if i < 282 then (if i < 281 then 5 else 8) else (if i < 283 then 8 else 10)) else (if i < 286 then (if i < 285 then 8 else 10) else 6)))) else (if i < 304 then (if i < 296 then (if i < 292 then (if i < 290 then 5 else (if i < 291 then 5 else 8)) else (if i < 294 then (if i < 293 then 5 else 8) else (if i < 295 then 8 else 10))) else (if i < 300 then (if i < 298 then (if i < 297 then 5 else 8) else (if i < 299 then 8 else 10)) else (if i < 302 then (if i < 301 then 8 else 10) else 6))) else (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then 5 else 8) else (if i < 307 then 8 else 10)) else (if i < 310 then (if i < 309 then 8 else 10) else 6)) else (if i < 316 then (if i < 314 then (if i < 313 then 8 else 10) else 6) else (if i < 318 then 6 else 4))))) else (if i < 352 then (if i < 336 then (if i < 328 then (if i < 324 then (if i < 322 then 5 else (if i < 323 then 5 else 8)) else (if i < 326 then (if i < 325 then 5 else 8) else (if i < 327 then 8 else 10))) else (if i < 332 then (if i < 330 then (if i < 329 then 5 else 8) else (if i < 331 then 8 else 10)) else (if i < 334 then (if i < 333 then 8 else 10) else 6))) else (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then 5 else 8) else (if i < 339 then 8 else 10)) else (if i < 342 then (if i < 341 then 8 else 10) else 6)) else (if i < 348 then (if i < 346 then (if i < 345 then 8 else 10) else 6) else (if i < 350 then 6 else 4)))) else (if i < 368 then (if i < 360 then (if i < 356 then (if i < 354 then 8 else (if i < 355 then 8 else 10)) else (if i < 358 then (if i < 357 then 8 else 10) else 6)) else (if i < 364 then (if i < 362 then (if i < 361 then 8 else 10) else 6) else (if i < 366 then 6 else 4))) else (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then 8 else 11) else 6) else (if i < 374 then 6 else 4)) else (if i < 380 then (if i < 378 then 6 else 4) else (if i < 382 then 4 else 2)))))) else (if i < 448 then (if i < 416 then (if i < 400 then (if i < 392 then (if i < 388 then (if i < 386 then 5 else (if i < 387 then 5 else 8)) else (if i < 390 then (if i < 389 then 5 else 8) else (if i < 391 then 8 else 10))) else (if i < 396 then (if i < 394 then (if i < 393 then 5 else 8) else (if i < 395 then 8 else 10)) else (if i < 398 then (if i < 397 then 8 else 10) else 6))) else (if i < 408 then (if i < 404 then (if i < 402 then (if i < 401 then 5 else 8) else (if i < 403 then 8 else 10)) else (if i < 406 then (if i < 405 then 8 else 10) else 6)) else (if i < 412 then (if i < 410 then (if i < 409 then 8 else 10) else 6) else (if i < 414 then 6 else 4)))) else (if i < 432 then (if i < 424 then (if i < 420 then (if i < 418 then 8 else (if i < 419 then 8 else 10)) else (if i < 422 then (if i < 421 then 8 else 10) else 6)) else (if i < 428 then (if i < 426 then (if i < 425 then 8 else 10) else 6) else (if i < 430 then 6 else 4))) else (if i < 440 then (if i < 436 then (if i < 434 then (if i < 433 then 8 else 11) else 6) else (if i < 438 then 6 else 4)) else (if i < 444 then (if i < 442 then 6 else 4) else (if i < 446 then 4 else 2))))) else (if i < 480 then (if i < 464 then (if i < 456 then (if i < 452 then (if i < 450 then 9 else (if i < 451 then 8 else 10)) else (if i < 454 then (if i < 453 then 8 else 10) else (if i < 455 then 6 else 7))) else (if i < 460 then (if i < 458 then (if i < 457 then 8 else 10) else 6) else (if i < 462 then 6 else 4))) else (if i < 472 then (if i < 468 then (if i < 466 then (if i < 465 then 8 else 11) else 6) else (if i < 470 then 6 else 4)) else (if i < 476 then (if i < 474 then 6 else 4) else (if i < 478 then 4 else 2)))) else (if i < 496 then (if i < 488 then (if i < 484 then (if i < 482 then 11 else 6) else (if i < 486 then 6 else 4)) else (if i < 492 then (if i < 490 then 6 else 4) else (if i < 494 then 4 else 2))) else (if i < 504 then (if i < 500 then (if i < 498 then 7 else 4) else (if i < 502 then 4 else 2)) else (if i < 508 then (if i < 506 then 4 else 2) else (if i < 510 then 2 else 0))))))))
private theorem found : ∀ i : Fin 512, pick i.val < 12 ∧ i.val ∈ group (pick i.val) := by decide +kernel
theorem covers (i : Fin 512) : ∃ k : Fin 12, i.val ∈ group k.val :=
 ⟨⟨_,(found i).1⟩,(found i).2⟩
instance (L : List Nat) : Decidable (safe L) := inferInstanceAs (Decidable (_ = _))
private theorem safe0 : safe (group 0) := by decide +kernel
private theorem safe1 : safe (group 1) := by decide +kernel
private theorem safe2 : safe (group 2) := by decide +kernel
private theorem safe3 : safe (group 3) := by decide +kernel
private theorem safe4 : safe (group 4) := by decide +kernel
private theorem safe5 : safe (group 5) := by decide +kernel
private theorem safe6 : safe (group 6) := by decide +kernel
private theorem safe7 : safe (group 7) := by decide +kernel
private theorem safe8 : safe (group 8) := by decide +kernel
private theorem safe9 : safe (group 9) := by decide +kernel
private theorem safe10 : safe (group 10) := by decide +kernel
private theorem safe11 : safe (group 11) := by decide +kernel
theorem all_safe (k : Fin 12) : safe (group k.val) := by
  fin_cases k
  · exact safe0
  · exact safe1
  · exact safe2
  · exact safe3
  · exact safe4
  · exact safe5
  · exact safe6
  · exact safe7
  · exact safe8
  · exact safe9
  · exact safe10
  · exact safe11

end RingPacked
