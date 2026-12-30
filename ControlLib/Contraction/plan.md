# Plan: Contraction theory

Index of the contraction-theory folders.  The book-driven work (F. Bullo, *Contraction Theory for
Dynamical Systems*, ed. 2) is planned and tracked in `CTDS/`: chapter 3 (norms) in
`CTDS/chapter03.md`, chapter 4 (Lipschitz maps and contracting systems) in `CTDS/chapter04.md`,
with the book ↔ Lean maps in `CTDS/map/`.  Each folder's `plan.md` keeps only the work outside
those chapters.

Norms, log norms, regular pairings and one-sided Lipschitz maps are not part of this folder:
they are general mathematics in `ControlLib/Norms/` ([plan](../Norms/plan.md)), which the
folders below import.

| Folder | Topic | Status |
|---|---|---|
| [`Gradient/`](Gradient/plan.md) | gradient, saddle-point, primal-dual and proximal dynamics | chapter 8 in progress |
| [`Systems/`](Systems/plan.md) | well-posedness, grades of contractivity, certificates, locally Lipschitz vector fields (`Systems/LocallyLipschitz.lean`) | chapter 4 done |
| [`Lure/`](Lure/plan.md) | Lur'e systems: multipliers, vertex criterion, absolute contractivity LMIs, design | chapter 9 done |
