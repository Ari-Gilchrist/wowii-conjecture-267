module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Written on the Wall II, Conjecture 267

**Verbatim statement (WOWII #267, status O, Feb. 23, 2007):**
> If G is a simple connected graph such that girth(G) ≥ 5, then γ_t(G) ≥ CEIL[dist_avg(A,V)],
> where A is the set of minimum degree vertices.

**Source:** E. DeLaViña, *Written on the Wall II (Conjectures of Graffiti.pc)*,
http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html (conjecture 267).

Definitions, following the WOWII glossary:
* `γ_t(G)`, the *total domination number*: the least size of a set `D` of vertices such that every
  vertex of `G` is adjacent to a vertex of `D`.
* `dist_avg(S,V)`: the average of all `dist_G(s,v) > 0` with `s ∈ S` and `v ∈ V`.
* `A`: the set of vertices of minimum degree.
* `girth(G)`: Mathlib's `SimpleGraph.girth`, the length of a shortest cycle, with the junk value `0`
  for acyclic graphs (so `girth(G) ≥ 5` forces `G` to contain a cycle). The counterexample used in
  `Solution.lean` has girth exactly `5`, so it also refutes the reading in which acyclic graphs have
  infinite girth.

The statement below asserts that the conjecture is **false**.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture267

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The total domination number `γ_t(G)`: the least size of a set `D` such that every vertex is
adjacent to some vertex of `D` (and `0` if no such set exists, i.e. if `G` has an isolated vertex). -/
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, D.card = k ∧ ∀ v, ∃ u ∈ D, G.Adj v u}

/-- The set `A` of vertices of minimum degree. -/
def minDegreeVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => G.degree v = G.minDegree

/-- `dist_avg(S,V)`: the average of `dist_G(s,v)` over all pairs `(s,v)` with `s ∈ S`, `v ∈ V`
and `dist_G(s,v) > 0`. -/
noncomputable def distAvg (G : SimpleGraph V) (S : Finset V) : ℝ :=
  let P := (S ×ˢ (univ : Finset V)).filter fun p => 0 < G.dist p.1 p.2
  (∑ p ∈ P, (G.dist p.1 p.2 : ℝ)) / P.card

/-- **WOWII Conjecture 267 is false.** The conjecture states that every simple connected graph
`G` with `girth(G) ≥ 5` satisfies `γ_t(G) ≥ ⌈dist_avg(A,V)⌉`, where `A` is the set of minimum-degree
vertices; this theorem is its negation, written out in full. -/
theorem conjecture267_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → 5 ≤ G.girth →
          ⌈distAvg G (minDegreeVertices G)⌉ ≤ (totalDominationNumber G : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture267
