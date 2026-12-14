import Mathlib

/-- Weakly decreasing row lengths with all ambient zero rows retained. -/
abbrev KumarRows (h w : ℕ) := {r : Fin h → Fin (w + 1) // Antitone r}

def kumarArea {h w : ℕ} (D : KumarRows h w) : ℕ :=
  Finset.univ.sum (fun i : Fin h => (D.val i).val)

/-- Partitions of n + 1 into positive parts, with first part k + 1. -/
abbrev KumarPartition (n k : ℕ) :=
  {parts : List ℕ // parts.head? = some (k + 1) ∧ parts.sum = n + 1 ∧
    parts.SortedGE ∧ ∀ d ∈ parts, 0 < d}

/-- The last part is paired with zero and has a rectangle of height c. -/
def KumarDecorations (s : ℕ) : ℕ → List ℕ → Type
  | c, [] => KumarRows c (s - c)
  | c, d :: tail => KumarRows (c - d) (s - c) × KumarDecorations s d tail

abbrev KumarDecorated (n k : ℕ) :=
  Σ part : KumarPartition n k, KumarDecorations (k + 1) (k + 1) part.val.tail

/-- Sum the areas and the offsets. The offset is zero at the terminal pair. -/
def kumarDecorationWeight (s : ℕ) :
    (c : ℕ) → (tail : List ℕ) → KumarDecorations s c tail → ℕ
  | _, [], D => kumarArea D
  | c, d :: tail, D => (s - c) * d + kumarArea D.1 + kumarDecorationWeight s d tail D.2

/-- The Gaussian quotient of Definition 1.6. -/
def kumarGaussian (q : ℚ) (a b : ℕ) : ℚ :=
  if b ≤ a then
    (Finset.prod (Finset.range b) (fun i => q ^ (a - i) - 1)) /
      (Finset.prod (Finset.range b) (fun i => q ^ (i + 1) - 1))
  else 0

/-- A weight-preserving bijection for Kumar's equation and its evaluation at primes. -/
def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, k ≤ n →
    ∃ e : KumarRows (n - k) k ≃ KumarDecorated n k,
      (∀ D, kumarArea D = kumarDecorationWeight (k + 1) (k + 1)
        (e D).1.val.tail (e D).2) ∧
      (∀ p : ℕ, Nat.Prime p →
        kumarGaussian (p : ℚ) n k =
          finsum (fun part : KumarPartition n k =>
            (part.val.zipWith (fun c d =>
              (p : ℚ) ^ ((k + 1 - c) * d) *
                kumarGaussian (p : ℚ) (k + 1 - d) (k + 1 - c))
              (part.val.tail ++ [0])).prod))
