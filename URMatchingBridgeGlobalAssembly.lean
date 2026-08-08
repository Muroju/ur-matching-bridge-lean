import URMatchingBridgeRootedInduction

/-!
# Abstract global assembly

This module proves the final full-bridge inequality from an abstract central
decomposition certificate.  Constructing that certificate from the
bridge-block tree is deliberately left to a later module.

The matching lift is the concrete `StarAssembly.starURLift`; the rooted
branch estimates come from `rootedBranch_bound_sharp`; and the central
estimate is the imported Fürst--Henning--Rautenbach theorem applied to the
pendant extension of the central graph.
-/

open scoped symmDiff

namespace URBridge

open SimpleGraph

universe u

variable {V : Type u}

/--
All data needed by the final assembly calculation.

`F` is the set of flexible branches.  The graph obtained by attaching one
new leaf for every member of `F` is the auxiliary central graph `B*`.
The two count fields make the exact decomposition boundary explicit, while
`central_bridges_good` records the amount of bridge credit available to
Theorem A.
-/
structure ValidCentralDecomposition
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) where
  C : Type u
  I : Type u
  X : I → Type u
  [fintypeC : Fintype C]
  [decidableEqC : DecidableEq C]
  [fintypeI : Fintype I]
  [decidableEqI : DecidableEq I]
  [fintypeX : ∀ i, Fintype (X i)]
  [decidableEqX : ∀ i, DecidableEq (X i)]
  B : SimpleGraph C
  child : ∀ i, RootedBranch (V := X i)
  attach : I → C
  F : Set I
  [fintypeF : Fintype F]
  [decidableEqF : DecidableEq F]
  flexible_children :
    ∀ i, i ∈ F ↔
      IsFlexible (child i).graph (child i).root
  iso :
    StarAssembly.graph B
        (fun i ↦ (child i).graph)
        (fun i ↦ (child i).root)
        attach ≃g
      G
  edge_decomposition :
    edgeCount G =
      edgeCount B +
        (∑ i, edgeCount (child i).graph) +
        Nat.card I
  bridge_decomposition :
    bridgeCount G =
      bridgeCount B +
        (∑ i, bridgeCount (child i).graph) +
        Nat.card I
  central_connected : B.Connected
  central_capacity :
    ∀ x, vertexDegree B x +
      {i : F | attach i.1 = x}.ncard ≤ 3
  central_not_k33 :
    ¬ IsK33
      (pendantExtension B
        (fun i : F ↦ attach i.1))
  central_bridges_good :
    bridgeCount B ≤
      goodBridgeCount
        (pendantExtension B
          (fun i : F ↦ attach i.1))

namespace ValidCentralDecomposition

variable
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}

instance instFintypeC
    (d : ValidCentralDecomposition G) :
    Fintype d.C :=
  d.fintypeC

instance instDecidableEqC
    (d : ValidCentralDecomposition G) :
    DecidableEq d.C :=
  d.decidableEqC

instance instFintypeI
    (d : ValidCentralDecomposition G) :
    Fintype d.I :=
  d.fintypeI

instance instDecidableEqI
    (d : ValidCentralDecomposition G) :
    DecidableEq d.I :=
  d.decidableEqI

instance instFintypeX
    (d : ValidCentralDecomposition G)
    (i : d.I) :
    Fintype (d.X i) :=
  d.fintypeX i

instance instDecidableEqX
    (d : ValidCentralDecomposition G)
    (i : d.I) :
    DecidableEq (d.X i) :=
  d.decidableEqX i

instance instFintypeF
    (d : ValidCentralDecomposition G) :
    Fintype d.F :=
  d.fintypeF

instance instDecidableEqF
    (d : ValidCentralDecomposition G) :
    DecidableEq d.F :=
  d.decidableEqF

/-- The auxiliary central graph `B*`. -/
def centralExtension
    (d : ValidCentralDecomposition G) :
    SimpleGraph (d.C ⊕ d.F) :=
  pendantExtension d.B
    (fun i : d.F ↦ d.attach i.1)

/--
Smart constructor deriving both numerical decompositions from a canonical
assembly isomorphism.
-/
def ofIso
    {C I : Type u} {X : I → Type u}
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (G : SimpleGraph V)
    (B : SimpleGraph C)
    (child : ∀ i, RootedBranch (V := X i))
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (hflex :
      ∀ i, i ∈ F ↔
        IsFlexible (child i).graph (child i).root)
    (e :
      StarAssembly.graph B
          (fun i ↦ (child i).graph)
          (fun i ↦ (child i).root)
          attach ≃g
        G)
    (hconnected : B.Connected)
    (hcapacity :
      ∀ x, vertexDegree B x +
        {i : F | attach i.1 = x}.ncard ≤ 3)
    (hne :
      ¬ IsK33
        (pendantExtension B
          (fun i : F ↦ attach i.1)))
    (hgood :
      bridgeCount B ≤
        goodBridgeCount
          (pendantExtension B
            (fun i : F ↦ attach i.1))) :
    ValidCentralDecomposition G where
  C := C
  I := I
  X := X
  B := B
  child := child
  attach := attach
  F := F
  flexible_children := hflex
  iso := e
  edge_decomposition := by
    calc
      edgeCount G =
          edgeCount
            (StarAssembly.graph B
              (fun i ↦ (child i).graph)
              (fun i ↦ (child i).root)
              attach) :=
        edgeCount_iso e
      _ =
          edgeCount B +
            (∑ i, edgeCount (child i).graph) +
            Nat.card I :=
        StarAssembly.edgeCount_graph
          B (fun i ↦ (child i).graph)
          (fun i ↦ (child i).root) attach
  bridge_decomposition := by
    calc
      bridgeCount G =
          bridgeCount
            (StarAssembly.graph B
              (fun i ↦ (child i).graph)
              (fun i ↦ (child i).root)
              attach) :=
        bridgeCount_iso e
      _ =
          bridgeCount B +
            (∑ i, bridgeCount (child i).graph) +
            Nat.card I :=
        StarAssembly.bridgeCount_graph
          B (fun i ↦ (child i).graph)
          (fun i ↦ (child i).root) attach
  central_connected := hconnected
  central_capacity := hcapacity
  central_not_k33 := hne
  central_bridges_good := hgood

/-- Expanding the sum of branch weights into edge and bridge counts. -/
theorem sum_weight_eq
    {I : Type u} {X : I → Type u}
    [Fintype I]
    [∀ i, Fintype (X i)]
    (child : ∀ i, RootedBranch (V := X i)) :
    (∑ i, (child i).weight) =
      (∑ i, edgeCount (child i).graph) +
        (∑ i, bridgeCount (child i).graph) +
        2 * Nat.card I := by
  classical
  simp [RootedBranch.weight,
    Finset.sum_add_distrib,
    Nat.card_eq_fintype_card,
    Nat.mul_comm, Nat.add_assoc]

/--
Theorem A supplies all central edges, every central bridge, and one further
unit for each flexible branch.
-/
theorem central_fhr_bound
    (d : ValidCentralDecomposition G) :
    edgeCount d.B + bridgeCount d.B +
        Nat.card d.F ≤
      6 * nuUR d.centralExtension := by
  classical
  have hconnected :
      d.centralExtension.Connected := by
    exact pendantExtension_connected d.central_connected
  have hsubcubic :
      IsSubcubic d.centralExtension := by
    exact
      pendantExtension_isSubcubic
        d.B (fun i : d.F ↦ d.attach i.1)
        d.central_capacity
  have hfhr :=
    fhr_good_bridge_bound d.centralExtension
      hconnected hsubcubic d.central_not_k33
  have hedge :
      edgeCount d.centralExtension =
        edgeCount d.B + Nat.card d.F := by
    exact
      edgeCount_pendantExtension
        d.B (fun i : d.F ↦ d.attach i.1)
  have hgood :
      bridgeCount d.B ≤
        goodBridgeCount d.centralExtension := by
    exact d.central_bridges_good
  rw [hedge] at hfhr
  omega

/--
Summing Lemma 3.1 over all branches.  Every branch outside `F` is rigid and
therefore contributes the sharp slack of three.
-/
theorem sum_branch_bounds
    (d : ValidCentralDecomposition G) :
    (∑ i, (d.child i).weight) +
        3 *
          (Finset.univ.filter
            fun i : d.I ↦ i ∉ d.F.toFinset).card ≤
      6 * ∑ i, (d.child i).a := by
  classical
  have h :=
    sum_child_state_bounds
      d.F.toFinset
      (fun i ↦ (d.child i).weight)
      (fun i ↦ (d.child i).a)
      (fun i hi ↦
        (rootedBranch_bound_sharp
          (d.child i)).1
          ((d.flexible_children i).1
            (by simpa using hi)))
      (fun i hi ↦ by
        have hiF : i ∉ d.F := by
          simpa using hi
        have hnflex :
            ¬ IsFlexible
              (d.child i).graph
              (d.child i).root := by
          intro hflex
          exact hiF
            ((d.flexible_children i).2 hflex)
        rcases (d.child i).flexible_or_rigid with
          hflex | hrigid
        · exact (hnflex hflex).elim
        · exact
            (rootedBranch_bound_sharp
              (d.child i)).2 hrigid)
  simpa using h

end ValidCentralDecomposition

/--
The full bridge bound under an abstract central decomposition certificate.

This theorem contains the complete global matching lift and numerical
accounting.  No bridge-block-tree construction is used in its proof.
-/
theorem fullBridgeBound_of_decomposition
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (d : ValidCentralDecomposition G) :
    edgeCount G + bridgeCount G ≤
      6 * nuUR G := by
  classical
  let sumA := ∑ i, (d.child i).a
  let sumWeight := ∑ i, (d.child i).weight
  let rigid :=
    (Finset.univ.filter
      fun i : d.I ↦ i ∉ d.F.toFinset).card
  have hcentral :
      edgeCount d.B + bridgeCount d.B +
          Nat.card d.F ≤
        6 * nuUR d.centralExtension :=
    d.central_fhr_bound
  have hliftCanonical :=
    (StarAssembly.starURLift
      d.B
      (fun i ↦ (d.child i).graph)
      (fun i ↦ (d.child i).root)
      d.attach d.F d.flexible_children).nuUR_lower_bound
  change
    (∑ i, nuUR (d.child i).graph) +
        nuUR d.centralExtension ≤
      nuUR
        (StarAssembly.graph d.B
          (fun i ↦ (d.child i).graph)
          (fun i ↦ (d.child i).root)
          d.attach) at hliftCanonical
  have hlift :
      sumA + nuUR d.centralExtension ≤
        nuUR G := by
    rw [nuUR_iso d.iso]
    simpa [sumA, RootedBranch.a] using
      hliftCanonical
  have hliftCredit :
      6 * sumA +
          edgeCount d.B + bridgeCount d.B +
          Nat.card d.F ≤
        6 * nuUR G := by
    omega
  have hbranches :
      sumWeight + 3 * rigid ≤
        6 * sumA := by
    simpa [sumWeight, rigid, sumA] using
      d.sum_branch_bounds
  have hweightExpansion :
      sumWeight =
        (∑ i, edgeCount (d.child i).graph) +
          (∑ i, bridgeCount (d.child i).graph) +
          2 * Nat.card d.I := by
    simpa [sumWeight] using
      ValidCentralDecomposition.sum_weight_eq
        d.child
  have htotal :
      edgeCount G + bridgeCount G =
        edgeCount d.B + bridgeCount d.B +
          sumWeight := by
    rw [d.edge_decomposition,
      d.bridge_decomposition]
    omega
  have hcount :
      edgeCount G + bridgeCount G ≤
        edgeCount d.B + bridgeCount d.B +
          6 * sumA - 3 * rigid := by
    omega
  exact
    Arithmetic.final_assembly
      hliftCredit hcount

end URBridge
