module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Written on the Wall II, Conjecture 267 is false

The statement and definitions are identical to `Challenge.lean`.

**Counterexample.** The graph `G267` on `Fin 14` with the 16 edges
`0-7, 0-12, 1-8, 1-12, 2-9, 2-12, 3-10, 3-11, 4-10, 4-13, 5-11, 6-12, 6-13, 7-13, 8-13, 9-13`
(graph6 `M???C@?G?oA_w_A{?`). It is connected and has girth `5`. Vertex `5` is its only vertex of
minimum degree (degree `1`), and the distances from `5` to the other thirteen vertices sum to `67`, so
`dist_avg(A,V) = 67/13 > 5` and `⌈dist_avg(A,V)⌉ = 6`. But `{3, 6, 11, 12, 13}` is a total dominating
set, so `γ_t(G) ≤ 5`. (In fact `γ_t(G) = 5`, and by exhaustive search no connected graph of girth at
least `5` on at most `13` vertices is a counterexample.)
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

/-! ### The counterexample -/

/-- Neighbourhoods of the counterexample graph. -/
def nbrs : Fin 14 → Finset (Fin 14)
  | 0 => {7, 12}
  | 1 => {8, 12}
  | 2 => {9, 12}
  | 3 => {10, 11}
  | 4 => {10, 13}
  | 5 => {11}
  | 6 => {12, 13}
  | 7 => {0, 13}
  | 8 => {1, 13}
  | 9 => {2, 13}
  | 10 => {3, 4}
  | 11 => {3, 5}
  | 12 => {0, 1, 2, 6}
  | 13 => {4, 6, 7, 8, 9}

/-- The counterexample graph `G267`. -/
lemma nbrs_symm : ∀ a b : Fin 14, b ∈ nbrs a → a ∈ nbrs b := by decide

lemma nbrs_irrefl : ∀ a : Fin 14, a ∉ nbrs a := by decide

def G267 : SimpleGraph (Fin 14) :=
  { Adj := fun a b => b ∈ nbrs a
    symm := ⟨fun a b h => nbrs_symm a b h⟩
    loopless := ⟨fun a h => nbrs_irrefl a h⟩ }

instance : DecidableRel G267.Adj := fun a b => inferInstanceAs (Decidable (b ∈ nbrs a))

/-- Distances from vertex `5` (computed by breadth-first search). -/
def f : Fin 14 → ℕ
  | 0 => 7 | 1 => 7 | 2 => 7 | 3 => 2 | 4 => 4 | 5 => 0 | 6 => 6
  | 7 => 6 | 8 => 6 | 9 => 6 | 10 => 3 | 11 => 1 | 12 => 7 | 13 => 5

/-- A breadth-first-search parent of each vertex other than `5`. -/
def par : Fin 14 → Fin 14
  | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 11 | 4 => 10 | 5 => 5 | 6 => 13
  | 7 => 13 | 8 => 13 | 9 => 13 | 10 => 3 | 11 => 5 | 12 => 6 | 13 => 4

lemma f_lip : ∀ a b : Fin 14, G267.Adj a b → f b ≤ f a + 1 := by decide

lemma par_adj : ∀ v : Fin 14, v ≠ 5 → G267.Adj v (par v) ∧ f (par v) + 1 = f v := by decide

/-- Every vertex is reachable from `5`, by following parents. -/
lemma reach5 : ∀ n, ∀ v : Fin 14, f v = n → G267.Reachable 5 v := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have : v = 5 := by revert v; decide
    subst this; exact Reachable.refl _
  | succ n ih =>
    intro v hv
    have hv5 : v ≠ 5 := by rintro rfl; simp [f] at hv
    obtain ⟨hadj, hf⟩ := par_adj v hv5
    exact (ih (par v) (by omega)).trans hadj.symm.reachable

lemma connected : G267.Connected := by
  rw [connected_iff_exists_forall_reachable]
  exact ⟨5, fun v => reach5 _ v rfl⟩

/-- A potential that changes by at most one along edges bounds walk lengths from below. -/
lemma f_le_walk {u v : Fin 14} (p : G267.Walk u v) : f v ≤ f u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := f_lip _ _ h
    simp only [Walk.length_cons]
    omega

lemma f_le_dist (v : Fin 14) : f v ≤ G267.dist 5 v := by
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist 5 v
  have := f_le_walk p
  have h5 : f 5 = 0 := rfl
  rw [h5, hp] at this
  omega

/-! #### Girth -/

lemma no_triangle : ∀ a b c : Fin 14, G267.Adj a b → G267.Adj b c → G267.Adj c a → False := by
  decide

lemma no_square : ∀ a c : Fin 14, a ≠ c → (nbrs a ∩ nbrs c).card ≤ 1 := by decide

lemma cycle_length_ge_five {a : Fin 14} (w : G267.Walk a a) (hw : w.IsCycle) : 5 ≤ w.length := by
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hnd := hw.support_nodup
  rcases w with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3', _ | ⟨h4, _ | ⟨h5, w⟩⟩⟩⟩⟩
  · simp at h3
  · simp at h3
  · simp at h3
  · exact (no_triangle _ _ _ h1 h2 h3').elim
  · rename_i b c d
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons] at hnd
    have hbd : b ≠ d := by rintro rfl; simp at hnd
    have hac : a ≠ c := by rintro rfl; simp at hnd
    have hmem1 : b ∈ nbrs a ∩ nbrs c := by
      simp only [Finset.mem_inter]
      exact ⟨h1, h2.symm⟩
    have hmem2 : d ∈ nbrs a ∩ nbrs c := by
      simp only [Finset.mem_inter]
      exact ⟨h4.symm, h3'⟩
    have := Finset.card_le_one.mp (no_square a c hac) b hmem1 d hmem2
    exact (hbd this).elim
  · simp

lemma egirth_eq : G267.egirth = 5 := by
  apply le_antisymm
  · -- the 5-cycle 12 - 0 - 7 - 13 - 6 - 12
    have h1 : G267.Adj 12 0 := by decide
    have h2 : G267.Adj 0 7 := by decide
    have h3 : G267.Adj 7 13 := by decide
    have h4 : G267.Adj 13 6 := by decide
    have h5 : G267.Adj 6 12 := by decide
    let c : G267.Walk 12 12 :=
      Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 (Walk.cons h5 Walk.nil))))
    have hc : c.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨?_, ?_, ?_⟩
      · simp only [c, Walk.isTrail_def, Walk.edges_cons, Walk.edges_nil]
        decide
      · simp [c]
      · simp only [c, Walk.support_cons, Walk.support_nil, List.tail_cons]
        decide
    have := hc.egirth_le_length
    simpa [c] using this
  · rw [le_egirth]
    intro a w hw
    exact_mod_cast cycle_length_ge_five w hw

lemma girth_eq : G267.girth = 5 := by
  simp [girth, egirth_eq]

/-! #### Total domination number -/

lemma tdom_le : totalDominationNumber G267 ≤ 5 := by
  apply Nat.sInf_le
  refine ⟨{3, 6, 11, 12, 13}, by decide, ?_⟩
  decide

/-! #### Minimum degree vertices and the average distance -/

lemma degree_eq (v : Fin 14) : G267.degree v = (nbrs v).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext u
  rw [mem_neighborFinset]
  rfl

lemma minDegree_eq : G267.minDegree = 1 := by
  apply le_antisymm
  · have := G267.minDegree_le_degree 5
    rw [degree_eq] at this
    simpa [nbrs] using this
  · apply le_minDegree_of_forall_le_degree
    intro v
    rw [degree_eq]
    revert v
    decide

lemma minDegreeVertices_eq : minDegreeVertices G267 = {5} := by
  ext v
  simp only [minDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, degree_eq, minDegree_eq]
  revert v
  decide

lemma dist_pos_iff (v : Fin 14) : 0 < G267.dist 5 v ↔ v ≠ 5 := by
  constructor
  · rintro h rfl
    simp at h
  · intro hv
    have h1 : 1 ≤ f v := by revert v; decide
    exact lt_of_lt_of_le h1 (f_le_dist v)

lemma distAvg_gt : (5 : ℝ) < distAvg G267 (minDegreeVertices G267) := by
  rw [minDegreeVertices_eq]
  unfold distAvg
  simp only
  set P := (({5} : Finset (Fin 14)) ×ˢ (univ : Finset (Fin 14))).filter
    (fun p => 0 < G267.dist p.1 p.2) with hP
  have hPeq : P = ({5} : Finset (Fin 14)) ×ˢ (univ.erase (5 : Fin 14)) := by
    ext ⟨a, v⟩
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true, Finset.mem_erase]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, (dist_pos_iff v).mp h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, (dist_pos_iff v).mpr h⟩
  have hcard : P.card = 13 := by rw [hPeq]; decide
  have hsum : (67 : ℝ) ≤ ∑ p ∈ P, (G267.dist p.1 p.2 : ℝ) := by
    have h : ∑ p ∈ P, (f p.2 : ℝ) ≤ ∑ p ∈ P, (G267.dist p.1 p.2 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [hPeq, Finset.mem_product, Finset.mem_singleton] at hp
      obtain ⟨a, v⟩ := p
      simp only at hp ⊢
      rw [hp.1]
      exact_mod_cast f_le_dist v
    have h67 : ∑ p ∈ P, (f p.2 : ℝ) = 67 := by
      rw [hPeq]
      rw [Finset.sum_product, Finset.sum_singleton]
      have : ∑ v ∈ (univ.erase (5 : Fin 14)), f v = 67 := by decide
      exact_mod_cast this
    linarith
  rw [hcard]
  push_cast
  rw [lt_div_iff₀ (by norm_num)]
  linarith

/-- **WOWII Conjecture 267 is false.** The conjecture states that every simple connected graph
`G` with `girth(G) ≥ 5` satisfies `γ_t(G) ≥ ⌈dist_avg(A,V)⌉`, where `A` is the set of minimum-degree
vertices; this theorem is its negation, written out in full. -/
theorem conjecture267_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected → 5 ≤ G.girth →
          ⌈distAvg G (minDegreeVertices G)⌉ ≤ (totalDominationNumber G : ℤ) := by
  intro h
  have := h (Fin 14) G267 connected (by rw [girth_eq])
  have h6 : (6 : ℤ) ≤ ⌈distAvg G267 (minDegreeVertices G267)⌉ := by
    rw [Int.le_ceil_iff]
    have := distAvg_gt
    push_cast
    linarith
  have h5 := tdom_le
  omega

end WrittenOnTheWallII.GraphConjecture267
