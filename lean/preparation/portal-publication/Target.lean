import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain

/-- A loopless orientation with exactly one arc between each pair of distinct vertices. -/
def LeiLiuMagnantShi20Ordinary.IsTournament {V : Type} (arc : V → V → Prop) : Prop :=
  (∀ u, ¬ arc u u) ∧
    ∀ u v, u ≠ v → ((arc u v ∧ ¬ arc v u) ∨ (arc v u ∧ ¬ arc u v))

/-- A palette of at most `m` colors suffices if each ordered pair has a directed
path on which the arcs and internal vertices have pairwise distinct colors. -/
def LeiLiuMagnantShi20Ordinary.Colorable {V : Type}
    (arc : V → V → Prop) (m : ℕ) : Prop :=
  ∃ (vertexColor : V → Fin m) (arcColor : V → V → Fin m),
    ∀ u v : V, ∃ path : List V,
      path.head? = some u ∧ path.getLast? = some v ∧
      path.Nodup ∧ path.IsChain arc ∧
      ((path.zipWith arcColor path.tail) ++ (path.tail.dropLast.map vertexColor)).Nodup

/-- Lei, Liu, Magnant and Shi, Problem 20, first question.
The ordinary total rainbow connection number is the least sufficient palette size. -/
def wishpool_target_prop : Prop :=
  ∃ n k : ℕ, 4 ≤ k ∧ k ≤ 2 * n - 4 ∧ k % 2 = 0 ∧
    ∃ (V : Type) (vertices : Fintype V), @Fintype.card V vertices = n ∧
      ∃ arc : V → V → Prop,
        LeiLiuMagnantShi20Ordinary.IsTournament arc ∧
        LeiLiuMagnantShi20Ordinary.Colorable arc k ∧
        ∀ m : ℕ, m < k → ¬ LeiLiuMagnantShi20Ordinary.Colorable arc m
