module

public import Mathlib

/-!
# Statements

The claim of this repository, isolated from its proof. This file imports only Mathlib and contains
no proofs. `Verify.lean` proves `Statements.A055246.Pow` and `Statements.A055246.Name` from the
proof modules, and `Statements.A055246.Pow` from `Solution.lean`, and prints the axioms used.

`Pow` is the claim of this repository. `Name` is a check of the definition: it says that the
sequence defined here satisfies the name line of the entry.

"Entry" means the page https://oeis.org/A055246 as read on 2026-12-05.
-/

@[expose] public section

namespace Statements

namespace A055246

/-- Cantor middle-third construction on integer numerators: after `j` steps the closed intervals
that remain are `[c/3^j, (c+1)/3^j]` for `c` in `cantorKept j` (in increasing order).  One step
replaces `[c/3^j, (c+1)/3^j]` by its two outer thirds, whose left numerators over `3^(j+1)` are
`3c` and `3c+2`. -/
def cantorKept : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => (cantorKept j).flatMap (fun c => [3 * c, 3 * c + 2])

/-- The open intervals erased at step `k ≥ 1` are the middle thirds `((3c+1)/3^k, (3c+2)/3^k)` of
the intervals kept after `k-1` steps; `cantorErased k` lists their left numerators in increasing
order. -/
def cantorErased (k : ℕ) : List ℕ := (cantorKept (k - 1)).map (fun c => 3 * c + 1)

/-- A055246 (offset 1).  The name line is "At step number k >= 1 the 2^(k-1) open intervals that
are erased from [0,1] in the Cantor middle-third set construction are I(k,n) = (a(n)/3^k,
(1+a(n))/3^k), n=1..2^(k-1)."  Here a(n) is the n-th numerator in the list `cantorErased n` (step
k = n of the construction carried out on integer numerators).  `Name` states that this
a(n) satisfies the name line for every step k, with Mathlib's `preCantorSet`. -/
def a055246 (n : ℕ) : ℕ := (cantorErased n).getD (n - 1) 0

/-- `a055246` satisfies the name line of A055246: for every step k >= 1, the set erased
from [0,1] at step k (Mathlib's `preCantorSet (k-1)` minus `preCantorSet k`) is the union of the
open intervals (a(n)/3^k, (1+a(n))/3^k), n = 1..2^(k-1). Source: https://oeis.org/A055246, name
line. -/
def Name : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    preCantorSet (k - 1) \ preCantorSet k =
      ⋃ n ∈ Finset.Icc 1 (2 ^ (k - 1)),
        Set.Ioo ((a055246 n : ℝ) / 3 ^ k) ((1 + (a055246 n : ℝ)) / 3 ^ k)

/-- The last identity of the conjecture of L. Edson Jeffery in A055246 (formula line,
Nov 25 2015: "a(n) = 2*A191107(n) - 1 = 6*A003278(n) - 5 = (a((2*n-1)*2^(k-1))+2)/3^k, k>0"),
without division: a((2n-1)*2^(k-1)) + 2 = 3^k * a(n) for n >= 1 and k > 0. Source:
https://oeis.org/A055246, formula section. -/
def Pow : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 0 < k → a055246 ((2 * n - 1) * 2 ^ (k - 1)) + 2 = 3 ^ k * a055246 n

end A055246

end Statements
