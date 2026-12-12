-- trureturing-ref: af385edb96cd8ed2ec2002737cbf1562bb2920b4
import Target
import D5.S3.Combinatorics.UnorderedTrees.SignedTreeRatioRefutation

open D5.S3.Combinatorics.UnorderedTrees

private def toPaperTree {n : ℕ} (T : ChoSignedRootedTree n) :
    SignedTreeClasses.EdgeSigned (Fin n) :=
  ⟨⟨T.parent, T.root, T.fixed_root, T.reaches⟩, T.sign, T.sign_root⟩

private def fromPaperTree {n : ℕ} (T : SignedTreeClasses.EdgeSigned (Fin n)) :
    ChoSignedRootedTree n :=
  ⟨T.tree.parent, T.tree.root, T.tree.fixed_root, T.tree.reaches, T.sign, T.sign_root⟩

private theorem moveToPaper {n : ℕ} {T S : ChoSignedRootedTree n}
    (h : ChoSignedTreeMove T S) :
    SignedTreeRatioRefutation.EdgeSigned.Move (toPaperTree T) (toPaperTree S) := by
  cases h with
  | iso e root_eq parent_eq sign_eq =>
    exact SignedTreeRatioRefutation.EdgeSigned.Move.iso ⟨e, root_eq, parent_eq⟩ sign_eq
  | flip p => exact SignedTreeRatioRefutation.EdgeSigned.Move.flip _ p

private theorem moveFromPaper {n : ℕ} {T S : SignedTreeClasses.EdgeSigned (Fin n)}
    (h : SignedTreeRatioRefutation.EdgeSigned.Move T S) :
    ChoSignedTreeMove (fromPaperTree T) (fromPaperTree S) := by
  cases h with
  | iso e sign_eq => exact ChoSignedTreeMove.iso e.equiv e.root_eq e.parent_eq sign_eq
  | flip p => exact ChoSignedTreeMove.flip _ p

private def paperTreeQuotientEquiv (n : ℕ) :
    Quot (@ChoSignedTreeMove n) ≃ SignedTreeRatioRefutation.EdgeSigned.PaperTrees n where
  toFun := Quot.lift
    (fun T => Quotient.mk (SignedTreeRatioRefutation.EdgeSigned.orbitSetoid n) (toPaperTree T))
    (fun _ _ h => Quotient.sound (Relation.ReflTransGen.single (moveToPaper h)))
  invFun := Quotient.lift (fun T => Quot.mk _ (fromPaperTree T)) (fun T S h => by
    change Relation.ReflTransGen SignedTreeRatioRefutation.EdgeSigned.Move T S at h
    induction h with
    | refl => rfl
    | tail _ step ih => exact ih.trans (Quot.sound (moveFromPaper step)))
  left_inv q := Quot.inductionOn q (fun T => by
    cases T
    rfl)
  right_inv q := Quotient.inductionOn q (fun T => by
    rcases T with ⟨⟨parent, root, fixed_root, reaches⟩, sign, sign_root⟩
    rfl)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  have count_eq (n : ℕ) : choSignedTreeCount n = SignedTreeRatioRefutation.t n :=
    Nat.card_congr (paperTreeQuotientEquiv n)
  have ratio_eq : choSignedTreeRatio = SignedTreeRatioRefutation.ratio := by
    funext i
    simp only [choSignedTreeRatio, SignedTreeRatioRefutation.ratio, count_eq]
  simpa only [wishpool_target_prop, SignedTreeRatioRefutation.claim, ratio_eq] using
    SignedTreeRatioRefutation.result
