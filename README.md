# UR Matching Full Bridge Bound

This Lean project formalizes the proof that every finite connected subcubic
graph other than `K₃,₃` satisfies

\[
  |E(G)| + b(G) \le 6\,\nu_{\mathrm{ur}}(G).
\]

Here `b(G)` is the number of bridges and `νᵤᵣ(G)` is the maximum size of a
uniquely restricted matching.

## Build

The project is pinned to Lean 4.24.0 and mathlib v4.24.0.

```text
lake update
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

The final theorem is:

```lean
URBridge.full_bridge_bound
```

## Source order

1. `URMatchingBridgeFormalCore.lean` — graph, matching, rooted-state, pendant
   extension, and arithmetic foundations.
2. `URMatchingBridgeConcrete.lean` — concrete compression, gluing, and lifting
   maps for uniquely restricted matchings.
3. `URMatchingBridgeCase1.lean` — singleton root-block case.
4. `URMatchingBridgeCase2.lean` — nontrivial root-block case.
5. `URMatchingBridgeAccounting.lean` — exact edge and bridge accounting for
   canonical star assemblies.
6. `URMatchingBridgeRootedInduction.lean` — complete rooted-branch induction.
7. `URMatchingBridgeGlobalAssembly.lean` — abstract central assembly theorem.
8. `URMatchingBridgeFinal.lean` — low-degree/cubic split and final theorem.
9. `URMatchingBridge.lean` — umbrella import.

The accompanying mathematical proof is in
`docs/complete_proof_ur_matching_bridge_conjecture.md`.

## Trusted boundary

The matching constructions, state identities, lifting arguments, accounting,
and arithmetic are proved in Lean. The three public decomposition operations

```text
URBridge.rootedBranch_decomposition
URBridge.centralDecomposition_of_lowDegree
URBridge.centralDecomposition_of_cubic
```

are now implemented definitions/theorems rather than axioms. They construct
the flexible set, prove its attachment-fibre capacity bound, establish the
low-degree and cubic `K₃,₃` exclusions, and populate the exact abstract
decomposition certificates.

As stipulated, Theorem A and the graph-only bridge-block/isomorphism layer
remain imported results. Running `AxiomAudit.lean` reports the following
nonstandard axioms:

```text
URBridge.fhr_good_bridge_bound
URBridge.bridgeCount_iso
URBridge.standard_rootBlockCut
URBridge.standardCentralCut_of_lowDegree
URBridge.standardCentralCut_of_cubic
```

The last three statements contain no matching-state conclusions and are the
explicit trusted standard bridge-block-tree interface: they return raw root
or central cuts with all-branch degree capacities. The matching-dependent
certificates are derived from them in Lean.

In addition, Lean reports its ordinary classical axioms (`propext`,
`Classical.choice`, and `Quot.sound`).
