import Mathlib

/-- A signed rooted tree on `Fin n`, with each edge sign stored at its child. -/
structure ChoSignedRootedTree (n : ℕ) where
  parent : Fin n → Fin n
  root : Fin n
  fixed_root : parent root = root
  reaches : ∀ v, ∃ k : ℕ, (parent^[k]) v = root
  sign : Fin n → Bool
  sign_root : sign root = false

/-- Switch the signs of all edges from `p` to its children. -/
def choFlipChildSigns {n : ℕ} (T : ChoSignedRootedTree n) (p : Fin n) :
    ChoSignedRootedTree n where
  parent := T.parent
  root := T.root
  fixed_root := T.fixed_root
  reaches := T.reaches
  sign v := if v = T.root then false else T.sign v ^^ decide (T.parent v = p)
  sign_root := by simp

/-- Generating moves for the equivalence in Section Three of the paper. -/
inductive ChoSignedTreeMove {n : ℕ} : ChoSignedRootedTree n → ChoSignedRootedTree n → Prop
  | iso {T S : ChoSignedRootedTree n} (e : Fin n ≃ Fin n)
      (root_eq : e T.root = S.root)
      (parent_eq : ∀ v, e (T.parent v) = S.parent (e v))
      (sign_eq : ∀ v, S.sign (e v) = T.sign v) : ChoSignedTreeMove T S
  | flip (T : ChoSignedRootedTree n) (p : Fin n) :
      ChoSignedTreeMove T (choFlipChildSigns T p)

/-- The number of connected signed rooted trees modulo the generating moves. -/
noncomputable def choSignedTreeCount (n : ℕ) : ℕ :=
  Nat.card (Quot (@ChoSignedTreeMove n))

/-- The ratio at index `i` has numerator size `i + 2` and denominator size `i + 1`. -/
noncomputable def choSignedTreeRatio (i : ℕ) : ℚ :=
  (choSignedTreeCount (i + 2) : ℚ) / (choSignedTreeCount (i + 1) : ℚ)

/-- The global weak monotonicity clause for the tree ratios in Question Four dot Five. -/
def wishpool_target_prop : Prop := Monotone choSignedTreeRatio
