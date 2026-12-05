module

public import Mathlib

/-!
# The identity a((2n-1) 2^(k-1)) + 2 = 3^k a(n) in OEIS A055246

OEIS A055246 (https://oeis.org/A055246, by Wolfdieter Lang, May 23 2000; offset 1) has the name

> At step number k >= 1 the 2^(k-1) open intervals that are erased from [0,1] in the Cantor
> middle-third set construction are I(k,n) = (a(n)/3^k, (1+a(n))/3^k), n=1..2^(k-1).

The sequence begins 1, 7, 19, 25, 55, 61, 73, 79. A formula line of the entry reads:

> Conjecture: a(n) = 2*A191107(n) - 1 = 6*A003278(n) - 5 = (a((2*n-1)*2^(k-1))+2)/3^k, k>0.
> - L. Edson Jeffery, Nov 25 2015

This file states only the last equality of that line, a(n) = (a((2n-1) 2^(k-1)) + 2)/3^k for
n >= 1 and k > 0, in the form without division: a((2n-1) 2^(k-1)) + 2 = 3^k a(n). The first
two equalities of the line, and the other conjecture of L. Edson Jeffery in the entry (the
generating rule 1, x -> 3x-2, x -> 3x+4), are not stated here.

The sequence is defined below by carrying out the Cantor construction of the name line on
integer numerators.
-/

@[expose] public section

namespace OeisA055246

/-- Cantor middle-third construction on integer numerators: after `j` steps the closed intervals
that remain are `[c/3^j, (c+1)/3^j]` for `c` in `cantorKept j` (in increasing order).  One step
replaces `[c/3^j, (c+1)/3^j]` by its two outer thirds, whose left numerators over `3^(j+1)` are
`3c` and `3c+2`. -/
def cantorKept : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => (cantorKept j).flatMap (fun c => [3 * c, 3 * c + 2])

/-- The open intervals erased at step `k ≥ 1` are the middle thirds `((3c+1)/3^k, (3c+2)/3^k)` of
the intervals kept after `k-1` steps; `cantorErased k` lists their left numerators in increasing
order. For example `cantorErased 3 = [1, 7, 19, 25]`. -/
def cantorErased (k : ℕ) : List ℕ := (cantorKept (k - 1)).map (fun c => 3 * c + 1)

/-- A055246 (offset 1).  The name line is "At step number k >= 1 the 2^(k-1) open intervals that
are erased from [0,1] in the Cantor middle-third set construction are I(k,n) = (a(n)/3^k,
(1+a(n))/3^k), n=1..2^(k-1)."  Here a(n) is the n-th numerator in the list `cantorErased n` (step
k = n of the construction carried out on integer numerators; the list has 2^(n-1) >= n entries).
The value at n = 0 is not used. `Verify.lean` of this repository proves that this a(n) satisfies
the name line for every step k, with Mathlib's `preCantorSet`. -/
def a055246 (n : ℕ) : ℕ := (cantorErased n).getD (n - 1) 0

/-- **Last part of the conjecture of L. Edson Jeffery in OEIS A055246** (formula line,
Nov 25 2015): "a(n) = ... = (a((2*n-1)*2^(k-1))+2)/3^k, k>0", for n >= 1, stated without
division: a((2n-1) 2^(k-1)) + 2 = 3^k a(n) for all n >= 1 and k > 0. `2 * n - 1` and `k - 1`
are subtractions of natural numbers, used only for n >= 1 and k >= 1. -/
theorem jeffery_pow (n k : ℕ) (hn : 1 ≤ n) (hk : 0 < k) :
    a055246 ((2 * n - 1) * 2 ^ (k - 1)) + 2 = 3 ^ k * a055246 n := by
  sorry

end OeisA055246
