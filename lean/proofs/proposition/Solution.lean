-- trureturing-ref: b9a59c6d370463c093311ed728d204bb0adb42a5
import Target
import D5.S3.Combinatorics.Partitions.KumarEquationOneFive

open D5.S3.Combinatorics.Partitions.KumarEquationOneFive
  (Shape CutIndex Decoration PrintedDecorated area paperBinomial printedPartition printedWeight
    printedFintype result)

-- The recursive equations underlying the printed projections.
def B22E.shapeTail : {c r : ℕ} → Shape c r → List ℕ
  | _, _, .last _ => []
  | _, _, .next d tail => d.val :: B22E.shapeTail tail

def B22E.shapeWeight {s : ℕ} : {c r : ℕ} → (shape : Shape c r) → Decoration s shape → ℕ
  | _, _, .last _, A => area A
  | c, _, .next d tail, D =>
    (s - c) * d.val + area D.1 + B22E.shapeWeight tail D.2

def B22E.shapeFibre (s : ℕ) : {c r : ℕ} → (shape : Shape c r) →
    Decoration s shape ≃ KumarDecorations s c (B22E.shapeTail shape)
  | _, _, .last c => Equiv.refl (KumarRows c (s - c))
  | c, _, .next d tail =>
    (Equiv.refl (KumarRows (c - d.val) (s - c))).prodCongr (B22E.shapeFibre s tail)

theorem B22E.shapeFibre_weight (s : ℕ) {c r : ℕ} (shape : Shape c r) :
    ∀ D : Decoration s shape, B22E.shapeWeight (s := s) shape D =
      kumarDecorationWeight s c (B22E.shapeTail shape) (B22E.shapeFibre s shape D) := by
  induction shape with
  | last c =>
    intro A
    rfl
  | @next c r d tail ih =>
    rintro ⟨A, D⟩
    change (s - c) * d.val + kumarArea A + B22E.shapeWeight (s := s) tail D =
      (s - c) * d.val + kumarArea A +
        kumarDecorationWeight s d.val (B22E.shapeTail tail) (B22E.shapeFibre s tail D)
    exact congrArg (fun w => (s - c) * d.val + kumarArea A + w) (ih D)

theorem B22E.shapeTail_eq_of_equations {c r : ℕ} (shape : Shape c r)
    (parts : {c r : ℕ} → Shape c r → List ℕ)
    (last_eq : ∀ c, parts (.last c) = [])
    (next_eq : ∀ {c r : ℕ} (d : CutIndex c r) (tail : Shape d.val (r - d.val)),
      parts (.next d tail) = d.val :: parts tail) :
    B22E.shapeTail shape = parts shape := by
  induction shape with
  | last c =>
    rw [B22E.shapeTail, last_eq]
  | next d tail ih =>
    rw [B22E.shapeTail, next_eq, ih]

theorem B22E.printedTail {n k : ℕ} (hk : k ≤ n) (part : KumarPartition n k) :
    B22E.shapeTail ((printedPartition hk).symm part) = part.val.tail := by
  let shape := (printedPartition hk).symm part
  calc
    B22E.shapeTail shape = ((printedPartition hk) shape).val.tail := by
      -- Reduce the forward equivalence and the tail of its leading cons.
      conv =>
        rhs
        whnf
      apply B22E.shapeTail_eq_of_equations shape
      · intro c
        rfl
      · intro c r d tail
        rfl
    _ = part.val.tail :=
      congrArg (fun q : KumarPartition n k => q.val.tail)
        ((printedPartition hk).apply_symm_apply part)

theorem B22E.weight_cast {s c : ℕ} {xs ys : List ℕ} (h : xs = ys)
    (D : KumarDecorations s c xs) :
    kumarDecorationWeight s c ys (Equiv.cast (congrArg (KumarDecorations s c) h) D) =
      kumarDecorationWeight s c xs D := by
  subst ys
  rfl

def B22E.printedFibre {n k : ℕ} (hk : k ≤ n) (part : KumarPartition n k) :
    Decoration (k + 1) ((printedPartition hk).symm part) ≃
      KumarDecorations (k + 1) (k + 1) part.val.tail :=
  (B22E.shapeFibre (k + 1) ((printedPartition hk).symm part)).trans
    (Equiv.cast (congrArg (KumarDecorations (k + 1) (k + 1)) (B22E.printedTail hk part)))

theorem B22E.shapeWeight_eq_of_equations (s : ℕ) {c r : ℕ}
    (shape : Shape c r) (D : Decoration s shape)
    (weight : {c r : ℕ} → (shape : Shape c r) → Decoration s shape → ℕ)
    (last_eq : ∀ c (A : Decoration s (.last c)), weight (.last c) A = area A)
    (next_eq : ∀ {c r : ℕ} (d : CutIndex c r) (tail : Shape d.val (r - d.val))
      (E : Decoration s (.next d tail)),
      weight (.next d tail) E = (s - c) * d.val + area E.1 + weight tail E.2) :
    weight shape D = B22E.shapeWeight (s := s) shape D := by
  revert D
  induction shape with
  | last c =>
    intro A
    rw [last_eq, B22E.shapeWeight]
  | next d tail ih =>
    intro E
    rw [next_eq, B22E.shapeWeight, ih]

theorem B22E.printedFibre_weight {n k : ℕ} (hk : k ≤ n) (part : KumarPartition n k)
    (D : Decoration (k + 1) ((printedPartition hk).symm part)) :
    printedWeight (⟨part, D⟩ : PrintedDecorated hk) =
      kumarDecorationWeight (k + 1) (k + 1) part.val.tail (B22E.printedFibre hk part D) := by
  let shape := (printedPartition hk).symm part
  calc
    printedWeight (⟨part, D⟩ : PrintedDecorated hk) =
        B22E.shapeWeight (s := k + 1) shape D := by
      -- Expose the weight function at the shape indexed by this pair.
      conv =>
        lhs
        unfold printedWeight
        dsimp only
      apply B22E.shapeWeight_eq_of_equations (k + 1) shape D
      · intro c A
        rfl
      · intro c r d tail E
        rfl
    _ = kumarDecorationWeight (k + 1) (k + 1) (B22E.shapeTail shape)
          (B22E.shapeFibre (k + 1) shape D) := B22E.shapeFibre_weight (k + 1) shape D
    _ = _ := (B22E.weight_cast (B22E.printedTail hk part)
      (B22E.shapeFibre (k + 1) shape D)).symm

def B22E.decoratedEquiv {n k : ℕ} (hk : k ≤ n) : PrintedDecorated hk ≃ KumarDecorated n k :=
  Equiv.sigmaCongrRight (B22E.printedFibre hk)

theorem B22E.decoratedEquiv_weight {n k : ℕ} (hk : k ≤ n) (C : PrintedDecorated hk) :
    printedWeight C = kumarDecorationWeight (k + 1) (k + 1)
      (B22E.decoratedEquiv hk C).1.val.tail (B22E.decoratedEquiv hk C).2 := by
  rcases C with ⟨part, D⟩
  exact B22E.printedFibre_weight hk part D

theorem B22E.gaussian_identity {n k p : ℕ} (hk : k ≤ n) (hp : Nat.Prime p) :
    kumarGaussian (p : ℚ) n k =
      finsum (fun part : KumarPartition n k =>
        (part.val.zipWith (fun c d =>
          (p : ℚ) ^ ((k + 1 - c) * d) *
            kumarGaussian (p : ℚ) (k + 1 - d) (k + 1 - c))
          (part.val.tail ++ [0])).prod) := by
  letI : Fintype (KumarPartition n k) := printedFintype hk
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨_, _, hEquation⟩ := result hk hp
  simpa only [kumarGaussian, paperBinomial] using hEquation

theorem wishpool_solution : wishpool_target_prop := by
  intro n k hk
  obtain ⟨e, hWeight, _⟩ := result hk Nat.prime_two
  refine ⟨e.trans (B22E.decoratedEquiv hk), ?_, ?_⟩
  · intro D
    exact (hWeight D).trans (B22E.decoratedEquiv_weight hk (e D))
  · intro p hp
    exact B22E.gaussian_identity hk hp
