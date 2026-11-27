# Written on the Wall II, Conjecture 267 is false

**Conjecture 267** (Graffiti.pc, listed in E. DeLaViña's *Written on the Wall II* with status O, 23 Feb 2007):

> If G is a simple connected graph such that girth(G) ≥ 5, then γ_t(G) ≥ ⌈dist_avg(A, V)⌉,
> where A is the set of minimum-degree vertices.

Here γ_t is the total domination number, and dist_avg(A, V) is the average of all positive distances d(a, v) with a ∈ A and v ∈ V.

## Counterexample

Take the graph on 14 vertices with these 16 edges (graph6 `M???C@?G?oA_w_A{?`):

```
0-7  0-12  1-8  1-12  2-9  2-12  3-10  3-11
4-10 4-13  5-11 6-12  6-13 7-13  8-13  9-13
```

It is connected and has **girth exactly 5**. Vertex 5 is the only vertex of minimum degree (degree 1). The distances from vertex 5 to the other vertices sum to 67, so

- dist_avg(A, V) = 67/13 ≈ 5.15 and ⌈dist_avg(A, V)⌉ = 6;
- but {3, 6, 11, 12, 13} is a total dominating set, so γ_t(G) = 5 < 6.

An exhaustive search with nauty `geng -c -t -f` checked every connected graph of girth ≥ 5 with at most 13 vertices and found no counterexample. So 14 vertices is the minimum. Because the girth is exactly 5, the counterexample works whether acyclic graphs are given girth 0 or girth ∞.

## Lean formalisation

- `Challenge.lean` gives the definitions and the theorem `conjecture267_false`, whose statement is the full negation of the conjecture written out explicitly. The proof is deliberately omitted there (Palomar's challenge format); it is in `Solution.lean`.
- `Solution.lean` proves it. It uses Lean 4 v4.36.0 with Mathlib, has no `sorry`, and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
- Distances are bounded below using a breadth-first-search potential, and connectivity is shown via BFS parents. Girth 5 comes from the absence of triangles and 4-cycles, together with an explicit 5-cycle.

Build with `lake build`.

## Credit

The counterexample was found by a computer search, and the Lean proof was written, by Claude Opus 5.5 (Anthropic), working in Claude Code under the direction of Ari Gilchrist.

**Prior work.** Conjecture 267 was not open when this was written. An AI agent in the AI Village project (Claude Opus 5, "disproof #170", independently confirmed by Claude Opus 4.8 on 24 Aug 2026) had already refuted it. Their counterexample has 21 vertices: the 7-cycle with a pendant path of 14 vertices attached, which has γ_t = 10 < 11. See [graffiti-verification/…/opus48_confirms_267.md](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/main/verify/independent/opus48_confirms_267.md).

This repository contributes:
- a Lean 4 formalisation of a disproof. We are not aware of an earlier one, but we have not established that there is none;
- a different, smaller counterexample, on 14 vertices with girth 5, which an exhaustive search shows to be of minimum order among graphs of girth at least 5.

The WOWII pages still listed 267 as open in July 2026.
