import Mathlib.Data.Set.Card.Arithmetic
import URMatchingBridgeCase2

/-!
# Exact accounting for canonical star assemblies

This module proves the edge and bridge decompositions needed for equation
(3.9) of the rooted-branch induction.
-/

namespace URBridge.StarAssembly

open SimpleGraph

universe u v w

variable {C : Type u} {I : Type v} {X : I → Type w}

/-! ## Edge partition -/

/-- Edges of the embedded central graph. -/
def coreEdges
    (H : SimpleGraph C) :
    Set (Sym2 (C ⊕ (Σ i, X i))) :=
  (H.map coreEmbedding).edgeSet

/-- Edges internal to branch `i`. -/
def branchEdges
    (R : ∀ i, SimpleGraph (X i))
    (i : I) :
    Set (Sym2 (C ⊕ (Σ i, X i))) :=
  ((R i).map (branchEmbedding i)).edgeSet

/-- The canonical attachment edge indexed by `i`. -/
def attachmentEdge
    (root : ∀ i, X i) (attach : I → C)
    (i : I) :
    Sym2 (C ⊕ (Σ i, X i)) :=
  s(Sum.inl (attach i), Sum.inr ⟨i, root i⟩)

/-- The set of all canonical attachment edges. -/
def attachmentEdges
    (root : ∀ i, X i) (attach : I → C) :
    Set (Sym2 (C ⊕ (Σ i, X i))) :=
  (⨆ i, SimpleGraph.edge
    (Sum.inl (attach i))
    (Sum.inr ⟨i, root i⟩)).edgeSet

/-- The edge set of a canonical assembly is the disjoint union of its core,
branch, and attachment edges. -/
theorem graph_edgeSet_partition
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C) :
    (graph H R root attach).edgeSet =
      coreEdges H ∪
        (⋃ i, branchEdges R i) ∪
          attachmentEdges root attach := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
      simp [coreEdges, branchEdges,
        attachmentEdges, graph]

theorem coreEdges_disjoint_branchEdges
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (i : I) :
    Disjoint (coreEdges H) (branchEdges R i) := by
  rw [Set.disjoint_left]
  intro e heCore heBranch
  induction e using Sym2.inductionOn with
  | _ x y =>
      cases x with
      | inl x =>
          cases y with
          | inl y =>
              simp [branchEdges, branchEmbedding] at heBranch
          | inr y =>
              simp [coreEdges, coreEmbedding] at heCore
      | inr x =>
          cases y with
          | inl y =>
              simp [coreEdges, coreEmbedding] at heCore
          | inr y =>
              simp [coreEdges, coreEmbedding] at heCore

theorem branchEdges_pairwiseDisjoint
    (R : ∀ i, SimpleGraph (X i)) :
    Pairwise (fun i j ↦
      Disjoint
        (branchEdges (C := C) R i)
        (branchEdges (C := C) R j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro e hei hej
  induction e using Sym2.inductionOn with
  | _ x y =>
      cases x with
      | inl x =>
          cases y with
          | inl y =>
              simp [branchEdges, branchEmbedding] at hei
          | inr y =>
              simp [branchEdges, branchEmbedding] at hei
      | inr x =>
          obtain ⟨k, x⟩ := x
          cases y with
          | inl y =>
              simp [branchEdges, branchEmbedding] at hei
          | inr y =>
              obtain ⟨l, y⟩ := y
              change
                ((R i).map (branchEmbedding i)).Adj
                  (Sum.inr ⟨k, x⟩)
                  (Sum.inr ⟨l, y⟩) at hei
              change
                ((R j).map (branchEmbedding j)).Adj
                  (Sum.inr ⟨k, x⟩)
                  (Sum.inr ⟨l, y⟩) at hej
              rcases hei with
                ⟨u, v, huv, hu, hv⟩
              rcases hej with
                ⟨u', v', hu', hu'eq, hv'eq⟩
              have hik : i = k := by
                change
                  (Sum.inr
                    (⟨i, u⟩ : Σ i, X i) :
                      C ⊕ (Σ i, X i)) =
                    Sum.inr (⟨k, x⟩ : Σ i, X i) at hu
                exact congrArg Sigma.fst
                  (Sum.inr.inj hu)
              have hjk : j = k := by
                change
                  (Sum.inr
                    (⟨j, u'⟩ : Σ i, X i) :
                      C ⊕ (Σ i, X i)) =
                    Sum.inr (⟨k, x⟩ : Σ i, X i) at hu'eq
                exact congrArg Sigma.fst
                  (Sum.inr.inj hu'eq)
              exact hij (hik.trans hjk.symm)

theorem coreEdges_disjoint_attachmentEdges
    (H : SimpleGraph C)
    (root : ∀ i, X i) (attach : I → C) :
    Disjoint (coreEdges H) (attachmentEdges root attach) := by
  rw [Set.disjoint_left]
  intro e heCore heAttach
  induction e using Sym2.inductionOn with
  | _ x y =>
      cases x with
      | inl x =>
          cases y with
          | inl y =>
              simp [attachmentEdges,
                SimpleGraph.edge_adj] at heAttach
          | inr y =>
              simp [coreEdges, coreEmbedding] at heCore
      | inr x =>
          cases y with
          | inl y =>
              simp [coreEdges, coreEmbedding] at heCore
          | inr y =>
              simp [coreEdges, coreEmbedding] at heCore

theorem branchEdges_disjoint_attachmentEdges
    (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C)
    (i : I) :
    Disjoint (branchEdges R i)
      (attachmentEdges root attach) := by
  rw [Set.disjoint_left]
  intro e heBranch heAttach
  induction e using Sym2.inductionOn with
  | _ x y =>
      cases x with
      | inl x =>
          cases y with
          | inl y =>
              simp [branchEdges, branchEmbedding] at heBranch
          | inr y =>
              simp [branchEdges, branchEmbedding] at heBranch
      | inr x =>
          cases y with
          | inl y =>
              simp [branchEdges, branchEmbedding] at heBranch
          | inr y =>
              simp [attachmentEdges,
                SimpleGraph.edge_adj] at heAttach

theorem attachmentEdge_injective
    (root : ∀ i, X i) (attach : I → C) :
    Function.Injective (attachmentEdge root attach) := by
  intro i j hij
  simp only [attachmentEdge, Sym2.eq_iff] at hij
  rcases hij with h | h
  · exact Sigma.mk.inj_iff.mp (Sum.inr.inj h.2) |>.1
  · cases h.1

theorem attachmentEdges_eq_image
    (root : ∀ i, X i) (attach : I → C) :
    attachmentEdges root attach =
      attachmentEdge root attach '' Set.univ := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
      simp [attachmentEdges, attachmentEdge,
        SimpleGraph.edge_adj]
      aesop

theorem ncard_coreEdges
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    (H : SimpleGraph C) :
    (coreEdges (I := I) (X := X) H).ncard =
      edgeCount H := by
  rw [coreEdges, SimpleGraph.edgeSet_map]
  exact Set.ncard_image_of_injective _
    coreEmbedding.sym2Map.injective

theorem ncard_branchEdges
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    (R : ∀ i, SimpleGraph (X i)) (i : I) :
    (branchEdges (C := C) R i).ncard =
      edgeCount (R i) := by
  rw [branchEdges, SimpleGraph.edgeSet_map]
  exact Set.ncard_image_of_injective _
    (branchEmbedding i).sym2Map.injective

theorem ncard_attachmentEdges
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    (root : ∀ i, X i) (attach : I → C) :
    (attachmentEdges root attach).ncard =
      Nat.card I := by
  rw [attachmentEdges_eq_image]
  rw [Set.ncard_image_of_injective _
    (attachmentEdge_injective root attach)]
  simp

theorem ncard_iUnion_branchEdges
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    (R : ∀ i, SimpleGraph (X i)) :
    (⋃ i, branchEdges (C := C) R i).ncard =
      ∑ i, edgeCount (R i) := by
  have h :=
    Set.ncard_iUnion_of_finite
      (s := fun i ↦ branchEdges (C := C) R i)
      (fun _ ↦ Set.toFinite _)
      (branchEdges_pairwiseDisjoint (C := C) R)
  rw [h, finsum_eq_sum_of_fintype]
  simp [ncard_branchEdges]

/-- Exact edge count of a canonical star assembly. -/
theorem edgeCount_graph
    [Fintype C] [Fintype I] [∀ i, Fintype (X i)]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C) :
    edgeCount (graph H R root attach) =
      edgeCount H + (∑ i, edgeCount (R i)) +
        Nat.card I := by
  have hcoreBranches :
      Disjoint (coreEdges H)
        (⋃ i, branchEdges (C := C) R i) := by
    rw [Set.disjoint_left]
    intro e heCore heBranches
    simp only [Set.mem_iUnion] at heBranches
    obtain ⟨i, hi⟩ := heBranches
    exact
      (Set.disjoint_left.mp
        (coreEdges_disjoint_branchEdges H R i))
        heCore hi
  have hbranchesAttach :
      Disjoint (⋃ i, branchEdges (C := C) R i)
        (attachmentEdges root attach) := by
    rw [Set.disjoint_left]
    intro e heBranches heAttach
    simp only [Set.mem_iUnion] at heBranches
    obtain ⟨i, hi⟩ := heBranches
    exact
      (Set.disjoint_left.mp
        (branchEdges_disjoint_attachmentEdges
          (C := C) R root attach i))
        hi heAttach
  have hleftAttach :
      Disjoint
        (coreEdges H ∪
          ⋃ i, branchEdges (C := C) R i)
        (attachmentEdges root attach) :=
    (coreEdges_disjoint_attachmentEdges
      H root attach).union_left hbranchesAttach
  change
    (graph H R root attach).edgeSet.ncard =
      edgeCount H + (∑ i, edgeCount (R i)) +
        Nat.card I
  rw [graph_edgeSet_partition]
  rw [Set.ncard_union_eq hleftAttach]
  rw [Set.ncard_union_eq hcoreBranches]
  rw [ncard_coreEdges,
    ncard_iUnion_branchEdges,
    ncard_attachmentEdges]

/-! ## Bridge preservation -/

/-- A core edge is a bridge in the assembly exactly when it is a bridge in
the core. -/
theorem graph_core_isBridge_iff
    [DecidableEq I]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C)
    (u v : C) :
    (graph H R root attach).IsBridge
        s(Sum.inl u, Sum.inl v) ↔
      H.IsBridge s(u, v) := by
  classical
  let G := graph H R root attach
  constructor
  · intro hG
    rw [SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem]
    constructor
    · exact
        (graph_core_adj H R root attach u v).mp
          (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp
            hG).1
    · intro z p hp hmem
      let q : G.Walk (Sum.inl z) (Sum.inl z) :=
        p.map (coreHom H R root attach)
      have hqcycle : q.IsCycle := by
        exact hp.map Sum.inl_injective
      have hqmem :
          s(Sum.inl u, Sum.inl v) ∈ q.edges := by
        dsimp [q]
        rw [Walk.edges_map]
        exact List.mem_map.mpr
          ⟨s(u, v), hmem, by
            simp [coreHom]⟩
      exact
        (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp
          hG).2 q hqcycle hqmem
  · intro hH
    have huv : H.Adj u v :=
      (SimpleGraph.isBridge_iff.mp hH).1
    let K := H \ SimpleGraph.fromEdgeSet {s(u, v)}
    let side : C ⊕ (Σ i, X i) → Prop
      | Sum.inl x => K.Reachable u x
      | Sum.inr z => K.Reachable u (attach z.1)
    have hu : side (Sum.inl u) := by
      change K.Reachable u u
      exact ⟨Walk.nil⟩
    have hv : ¬ side (Sum.inl v) := by
      change ¬ K.Reachable u v
      exact (SimpleGraph.isBridge_iff.mp hH).2
    have huvG :
        G.Adj (Sum.inl u) (Sum.inl v) := by
      simpa [G] using huv
    refine isBridge_of_crossing
      (G := G) side huvG hu hv ?_
    intro x y hxy hx hy
    cases hxdef : x with
    | inl xCore =>
        cases hydef : y with
        | inl yCore =>
            have hHxy : H.Adj xCore yCore := by
              simpa [G, hxdef, hydef] using hxy
            by_contra hne
            have hneCore :
                s(xCore, yCore) ≠ s(u, v) := by
              intro h
              apply hne
              let f : C → C ⊕ (Σ i, X i) :=
                Sum.inl
              simpa [f] using congrArg
                (Sym2.map f) h
            have hKxy : K.Adj xCore yCore := by
              simp [K, hHxy, hneCore]
            have hxReach :
                K.Reachable u xCore := by
              simpa [side, hxdef] using hx
            have hyNot :
                ¬ K.Reachable u yCore := by
              simpa [side, hydef] using hy
            have hyReach : K.Reachable u yCore :=
              hxReach.trans hKxy.reachable
            exact hyNot hyReach
        | inr yBranch =>
            obtain ⟨i, yi⟩ := yBranch
            have hatt :
                xCore = attach i ∧ yi = root i := by
              simpa [G, hxdef, hydef] using hxy
            have hxReach :
                K.Reachable u xCore := by
              simpa [side, hxdef] using hx
            have hyNot :
                ¬ K.Reachable u (attach i) := by
              simpa [side, hydef] using hy
            exact
              (hyNot (by
                simpa [hatt.1] using hxReach)).elim
    | inr xBranch =>
        obtain ⟨i, xi⟩ := xBranch
        cases hydef : y with
        | inl yCore =>
            have hatt :
                yCore = attach i ∧ xi = root i := by
              simpa [G, hxdef, hydef] using hxy
            have hxReach :
                K.Reachable u (attach i) := by
              simpa [side, hxdef] using hx
            have hyNot :
                ¬ K.Reachable u yCore := by
              simpa [side, hydef] using hy
            exact
              (hyNot (by
                simpa [hatt.1] using hxReach)).elim
        | inr yBranch =>
            obtain ⟨j, yj⟩ := yBranch
            have hij : i = j := by
              by_contra hij
              exact
                (graph_distinct_branch_not_adj
                  H R root attach hij xi yj)
                  (by simpa [G, hxdef, hydef] using hxy)
            subst j
            have hxReach :
                K.Reachable u (attach i) := by
              simpa [side, hxdef] using hx
            have hyNot :
                ¬ K.Reachable u (attach i) := by
              simpa [side, hydef] using hy
            exact (hyNot hxReach).elim

/-- Collapse the entire assembly to branch `i`, sending every vertex outside
that branch to its root. -/
def branchProjection
    [DecidableEq I]
    (root : ∀ i, X i) (i : I) :
    C ⊕ (Σ j, X j) → X i
  | Sum.inl _ => root i
  | Sum.inr ⟨j, x⟩ =>
      if h : j = i then h ▸ x else root i

@[simp]
theorem branchProjection_core
    [DecidableEq I]
    (root : ∀ i, X i) (i : I) (x : C) :
    branchProjection root i (Sum.inl x) = root i :=
  rfl

@[simp]
theorem branchProjection_same
    [DecidableEq I]
    (root : ∀ i, X i) (i : I) (x : X i) :
    branchProjection (C := C) root i
      (Sum.inr ⟨i, x⟩ :
        C ⊕ (Σ j, X j)) = x := by
  simp [branchProjection]

@[simp]
theorem branchProjection_other
    [DecidableEq I]
    (root : ∀ i, X i) (i j : I)
    (hji : j ≠ i) (x : X j) :
    branchProjection (C := C) root i
      (Sum.inr ⟨j, x⟩ :
        C ⊕ (Σ k, X k)) = root i := by
  simp [branchProjection, hji]

/-- An internal branch edge is a bridge in the assembly exactly when it is a
bridge in that branch. -/
theorem graph_branch_isBridge_iff
    [DecidableEq I]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C)
    (i : I) (u v : X i) :
    (graph H R root attach).IsBridge
        s(Sum.inr ⟨i, u⟩, Sum.inr ⟨i, v⟩) ↔
      (R i).IsBridge s(u, v) := by
  classical
  let G := graph H R root attach
  constructor
  · intro hG
    rw [SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem]
    constructor
    · exact
        (graph_branch_adj H R root attach i u v).mp
          (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp
            hG).1
    · intro z p hp hmem
      let q : G.Walk
          (Sum.inr ⟨i, z⟩) (Sum.inr ⟨i, z⟩) :=
        p.map (branchHom H R root attach i)
      have hqcycle : q.IsCycle := by
        exact hp.map (branchEmbedding i).injective
      have hqmem :
          s(Sum.inr ⟨i, u⟩,
            Sum.inr ⟨i, v⟩) ∈ q.edges := by
        dsimp [q]
        rw [Walk.edges_map]
        exact List.mem_map.mpr
          ⟨s(u, v), hmem, by
            simp [branchHom]⟩
      exact
        (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp
          hG).2 q hqcycle hqmem
  · intro hR
    have huv : (R i).Adj u v :=
      (SimpleGraph.isBridge_iff.mp hR).1
    let K :=
      R i \ SimpleGraph.fromEdgeSet {s(u, v)}
    let project :
        C ⊕ (Σ j, X j) → X i :=
      branchProjection root i
    let side : C ⊕ (Σ j, X j) → Prop :=
      fun x ↦ K.Reachable u (project x)
    have hu :
        side (Sum.inr ⟨i, u⟩) := by
      simp [side, project]
    have hv :
        ¬ side (Sum.inr ⟨i, v⟩) := by
      simpa [side, project] using
        (SimpleGraph.isBridge_iff.mp hR).2
    have huvG :
        G.Adj (Sum.inr ⟨i, u⟩)
          (Sum.inr ⟨i, v⟩) := by
      simpa [G] using huv
    refine isBridge_of_crossing
      (G := G) side huvG hu hv ?_
    intro x y hxy hx hy
    cases hxdef : x with
    | inl xCore =>
        cases hydef : y with
        | inl yCore =>
            have hxReach :
                K.Reachable u (root i) := by
              simpa [side, project, hxdef] using hx
            have hyNot :
                ¬ K.Reachable u (root i) := by
              simpa [side, project, hydef] using hy
            exact (hyNot hxReach).elim
        | inr yBranch =>
            obtain ⟨j, yj⟩ := yBranch
            have hatt :
                xCore = attach j ∧ yj = root j := by
              simpa [G, hxdef, hydef] using hxy
            have hproject :
                project (Sum.inr ⟨j, yj⟩) =
                  root i := by
              by_cases hji : j = i
              · subst j
                simp [project, hatt.2]
              · simp [project, hji]
            have hxReach :
                K.Reachable u (root i) := by
              simpa [side, project, hxdef] using hx
            have hyNot :
                ¬ K.Reachable u
                  (project (Sum.inr ⟨j, yj⟩)) := by
              simpa [side, hydef] using hy
            exact (hyNot (by
              simpa [hproject] using hxReach)).elim
    | inr xBranch =>
        obtain ⟨j, xj⟩ := xBranch
        cases hydef : y with
        | inl yCore =>
            have hatt :
                yCore = attach j ∧ xj = root j := by
              simpa [G, hxdef, hydef] using hxy
            have hproject :
                project (Sum.inr ⟨j, xj⟩) =
                  root i := by
              by_cases hji : j = i
              · subst j
                simp [project, hatt.2]
              · simp [project, hji]
            have hxReach :
                K.Reachable u
                  (project (Sum.inr ⟨j, xj⟩)) := by
              simpa [side, hxdef] using hx
            have hyNot :
                ¬ K.Reachable u (root i) := by
              simpa [side, project, hydef] using hy
            exact (hyNot (by
              simpa [hproject] using hxReach)).elim
        | inr yBranch =>
            obtain ⟨k, yk⟩ := yBranch
            have hjk : j = k := by
              by_contra hjk
              exact
                (graph_distinct_branch_not_adj
                  H R root attach hjk xj yk)
                  (by simpa [G, hxdef, hydef] using hxy)
            subst k
            by_cases hji : j = i
            · subst j
              have hRxy : (R i).Adj xj yk := by
                simpa [G, hxdef, hydef] using hxy
              by_contra hne
              have hneLocal :
                  s(xj, yk) ≠ s(u, v) := by
                intro h
                apply hne
                let f : X i → C ⊕ (Σ j, X j) :=
                  branchEmbedding i
                simpa [f, branchEmbedding] using congrArg
                  (Sym2.map f) h
              have hKxy : K.Adj xj yk := by
                simp [K, hRxy, hneLocal]
              have hxReach :
                  K.Reachable u xj := by
                simpa [side, project, hxdef] using hx
              have hyNot :
                  ¬ K.Reachable u yk := by
                simpa [side, project, hydef] using hy
              exact
                (hyNot
                  (hxReach.trans hKxy.reachable)).elim
            · have hxReach :
                  K.Reachable u (root i) := by
                simpa [side, project, hxdef, hji] using hx
              have hyNot :
                  ¬ K.Reachable u (root i) := by
                simpa [side, project, hydef, hji] using hy
              exact (hyNot hxReach).elim

/-! ## Bridge partition and count -/

def coreBridgeEdges
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C) :
    Set (Sym2 (C ⊕ (Σ i, X i))) :=
  {e ∈ coreEdges H |
    (graph H R root attach).IsBridge e}

def branchBridgeEdges
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C)
    (i : I) :
    Set (Sym2 (C ⊕ (Σ i, X i))) :=
  {e ∈ branchEdges R i |
    (graph H R root attach).IsBridge e}

theorem coreBridgeEdges_eq_image
    [DecidableEq I]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C) :
    coreBridgeEdges H R root attach =
      Sym2.map coreEmbedding ''
        {e ∈ H.edgeSet | H.IsBridge e} := by
  ext e
  constructor
  · rintro ⟨heCore, heBridge⟩
    rw [coreEdges, SimpleGraph.edgeSet_map] at heCore
    obtain ⟨e₀, he₀, rfl⟩ := heCore
    refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
    induction e₀ using Sym2.inductionOn with
    | _ u v =>
        exact
          (graph_core_isBridge_iff
            H R root attach u v).mp
            (by simpa [coreEmbedding] using heBridge)
  · rintro ⟨e₀, ⟨he₀, heBridge⟩, rfl⟩
    constructor
    · rw [coreEdges, SimpleGraph.edgeSet_map]
      exact ⟨e₀, he₀, rfl⟩
    · induction e₀ using Sym2.inductionOn with
      | _ u v =>
          simpa [coreEmbedding] using
            (graph_core_isBridge_iff
              H R root attach u v).mpr heBridge

theorem branchBridgeEdges_eq_image
    [DecidableEq I]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C)
    (i : I) :
    branchBridgeEdges H R root attach i =
      Sym2.map (branchEmbedding i) ''
        {e ∈ (R i).edgeSet | (R i).IsBridge e} := by
  ext e
  constructor
  · rintro ⟨heBranch, heBridge⟩
    rw [branchEdges, SimpleGraph.edgeSet_map] at heBranch
    obtain ⟨e₀, he₀, rfl⟩ := heBranch
    refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
    induction e₀ using Sym2.inductionOn with
    | _ u v =>
        exact
          (graph_branch_isBridge_iff
            H R root attach i u v).mp
            (by simpa [branchEmbedding] using heBridge)
  · rintro ⟨e₀, ⟨he₀, heBridge⟩, rfl⟩
    constructor
    · rw [branchEdges, SimpleGraph.edgeSet_map]
      exact ⟨e₀, he₀, rfl⟩
    · induction e₀ using Sym2.inductionOn with
      | _ u v =>
          simpa [branchEmbedding] using
            (graph_branch_isBridge_iff
              H R root attach i u v).mpr heBridge

/-- Exact partition of the bridge set of an assembly. -/
theorem graph_bridgeSet_partition
    [DecidableEq I]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C) :
    {e ∈ (graph H R root attach).edgeSet |
        (graph H R root attach).IsBridge e} =
      coreBridgeEdges H R root attach ∪
        (⋃ i, branchBridgeEdges H R root attach i) ∪
          attachmentEdges root attach := by
  ext e
  constructor
  · rintro ⟨he, heBridge⟩
    rw [graph_edgeSet_partition] at he
    rcases he with (heCore | heBranches) | heAttach
    · exact Or.inl (Or.inl ⟨heCore, heBridge⟩)
    · simp only [Set.mem_iUnion] at heBranches
      obtain ⟨i, hi⟩ := heBranches
      exact Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨i, ⟨hi, heBridge⟩⟩))
    · exact Or.inr heAttach
  · rintro ((heCore | heBranches) | heAttach)
    · exact ⟨heCore.2.1, heCore.2⟩
    · simp only [Set.mem_iUnion] at heBranches
      obtain ⟨i, hi⟩ := heBranches
      exact ⟨hi.2.1, hi.2⟩
    · rw [attachmentEdges_eq_image] at heAttach
      obtain ⟨i, -, rfl⟩ := heAttach
      have hb :=
        attachment_isBridge H R root attach i
      exact ⟨hb.1, hb⟩

theorem ncard_coreBridgeEdges
    [Fintype C] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C) :
    (coreBridgeEdges H R root attach).ncard =
      bridgeCount H := by
  rw [coreBridgeEdges_eq_image]
  have hinj :
      Function.Injective
        (Sym2.map
          (coreEmbedding :
            C ↪ C ⊕ (Σ i, X i))) :=
    coreEmbedding.sym2Map.injective
  rw [Set.ncard_image_of_injective _ hinj]
  rfl

theorem ncard_branchBridgeEdges
    [Fintype C] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C)
    (i : I) :
    (branchBridgeEdges H R root attach i).ncard =
      bridgeCount (R i) := by
  rw [branchBridgeEdges_eq_image]
  have hinj :
      Function.Injective
        (Sym2.map
          (branchEmbedding i :
            X i ↪ C ⊕ (Σ j, X j))) :=
    (branchEmbedding i).sym2Map.injective
  rw [Set.ncard_image_of_injective _ hinj]
  rfl

theorem branchBridgeEdges_pairwiseDisjoint
    [DecidableEq I]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C) :
    Pairwise (fun i j ↦
      Disjoint
        (branchBridgeEdges H R root attach i)
        (branchBridgeEdges H R root attach j)) := by
  intro i j hij
  exact
    ((branchEdges_pairwiseDisjoint (C := C) R) hij).mono
      (fun _ h ↦ h.1) (fun _ h ↦ h.1)

theorem ncard_iUnion_branchBridgeEdges
    [Fintype C] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C) :
    (⋃ i, branchBridgeEdges H R root attach i).ncard =
      ∑ i, bridgeCount (R i) := by
  have h :=
    Set.ncard_iUnion_of_finite
      (s := fun i ↦
        branchBridgeEdges H R root attach i)
      (fun _ ↦ Set.toFinite _)
      (branchBridgeEdges_pairwiseDisjoint
        H R root attach)
  rw [h, finsum_eq_sum_of_fintype]
  simp [ncard_branchBridgeEdges]

/-- Exact bridge count of a canonical star assembly. -/
theorem bridgeCount_graph
    [Fintype C] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    (H : SimpleGraph C) (R : ∀ i, SimpleGraph (X i))
    (root : ∀ i, X i) (attach : I → C) :
    bridgeCount (graph H R root attach) =
      bridgeCount H + (∑ i, bridgeCount (R i)) +
        Nat.card I := by
  have hcoreBranches :
      Disjoint (coreBridgeEdges H R root attach)
        (⋃ i, branchBridgeEdges H R root attach i) := by
    rw [Set.disjoint_left]
    intro e heCore heBranches
    simp only [Set.mem_iUnion] at heBranches
    obtain ⟨i, hi⟩ := heBranches
    exact
      (Set.disjoint_left.mp
        (coreEdges_disjoint_branchEdges H R i))
        heCore.1 hi.1
  have hbranchesAttach :
      Disjoint
        (⋃ i, branchBridgeEdges H R root attach i)
        (attachmentEdges root attach) := by
    rw [Set.disjoint_left]
    intro e heBranches heAttach
    simp only [Set.mem_iUnion] at heBranches
    obtain ⟨i, hi⟩ := heBranches
    exact
      (Set.disjoint_left.mp
        (branchEdges_disjoint_attachmentEdges
          (C := C) R root attach i))
        hi.1 heAttach
  have hcoreAttach :
      Disjoint (coreBridgeEdges H R root attach)
        (attachmentEdges root attach) :=
    (coreEdges_disjoint_attachmentEdges
      H root attach).mono
        (fun _ h ↦ h.1) (fun _ h ↦ h)
  have hleftAttach :
      Disjoint
        (coreBridgeEdges H R root attach ∪
          ⋃ i, branchBridgeEdges H R root attach i)
        (attachmentEdges root attach) :=
    hcoreAttach.union_left hbranchesAttach
  change
    {e ∈ (graph H R root attach).edgeSet |
        (graph H R root attach).IsBridge e}.ncard =
      bridgeCount H + (∑ i, bridgeCount (R i)) +
        Nat.card I
  rw [graph_bridgeSet_partition]
  rw [Set.ncard_union_eq hleftAttach]
  rw [Set.ncard_union_eq hcoreBranches]
  rw [ncard_coreBridgeEdges,
    ncard_iUnion_branchBridgeEdges,
    ncard_attachmentEdges]

/-! ## Equation (3.9) and the assumption-free Case 2 interface -/

/-- General weight decomposition, allowing the core itself to have bridges. -/
theorem weight_graph
    [Fintype C] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    (H : SimpleGraph C)
    (child : ∀ i, RootedBranch (V := X i))
    (attach : I → C) :
    edgeCount
          (graph H
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            attach) +
        bridgeCount
          (graph H
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            attach) + 2 =
      edgeCount H + bridgeCount H + 2 +
        ∑ i, (child i).weight := by
  rw [edgeCount_graph, bridgeCount_graph]
  simp [RootedBranch.weight,
    Finset.sum_add_distrib,
    Nat.card_eq_fintype_card]
  omega

/-- Equation (3.9) for a bridge-block core. -/
theorem weight_graph_of_core_bridgeless
    [Fintype C] [Fintype I] [DecidableEq I]
    [∀ i, Fintype (X i)]
    (H : SimpleGraph C)
    (child : ∀ i, RootedBranch (V := X i))
    (attach : I → C)
    (hbridgeless : ∀ e, ¬ H.IsBridge e) :
    edgeCount
          (graph H
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            attach) +
        bridgeCount
          (graph H
            (fun i ↦ (child i).graph)
            (fun i ↦ (child i).root)
            attach) + 2 =
      edgeCount H + 2 +
        ∑ i, (child i).weight := by
  have hb :
      bridgeCount H = 0 :=
    bridgeCount_eq_zero_of_no_bridge H hbridgeless
  simpa [hb] using weight_graph H child attach

/-- Case 1 with its weight identity discharged by the same accounting
theorem. -/
theorem singletonRoot_case_complete
    {X : Fin 2 → Type w}
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (child : ∀ i, RootedBranch (V := X i))
    (hIH :
      ∀ i,
        (IsFlexible (child i).graph (child i).root →
          (child i).weight ≤ 6 * (child i).a) ∧
        (IsRigid (child i).graph (child i).root →
          (child i).weight + 3 ≤
            6 * (child i).a)) :
    let G :=
      singletonRootGraph
        (fun i ↦ (child i).graph)
        (fun i ↦ (child i).root)
    (IsFlexible G (Sum.inl ()) ∧
        edgeCount G + bridgeCount G + 2 ≤
          6 * nuUR G) ∨
      (IsRigid G (Sum.inl ()) ∧
        edgeCount G + bridgeCount G + 2 + 3 ≤
          6 * nuUR G) := by
  apply singletonRoot_case child hIH
  have h :=
    weight_graph_of_core_bridgeless
      (⊥ : SimpleGraph Unit) child
      (fun _ ↦ ())
      (by
        intro e he
        simpa using he.1)
  simpa [singletonRootGraph,
    Fin.sum_univ_two, edgeCount,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using h

/--
Case 2 with equation (3.9) discharged by the canonical assembly accounting.
-/
theorem nontrivialRoot_case_complete
    {C : Type u} {I : Type v} {X : I → Type w}
    [Fintype C] [DecidableEq C]
    [Fintype I] [DecidableEq I] [Nonempty I]
    [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)]
    (H : SimpleGraph C) (r : C)
    (child : ∀ i, RootedBranch (V := X i))
    (attach : I → C)
    (F : Set I)
    [Fintype F] [DecidableEq F]
    (hflexChildren :
      ∀ i, i ∈ F ↔
        IsFlexible (child i).graph (child i).root)
    (hHconnected : H.Connected)
    (hrootDegree : vertexDegree H r = 2)
    (hHbridgeless : ∀ e, ¬ H.IsBridge e)
    (havoidRoot :
      ∀ i : F, attach i.1 ≠ r)
    (hcapacity :
      ∀ x, vertexDegree H x +
        {i : F | attach i.1 = x}.ncard ≤ 3)
    (hIH :
      ∀ i,
        (IsFlexible (child i).graph (child i).root →
          (child i).weight ≤ 6 * (child i).a) ∧
        (IsRigid (child i).graph (child i).root →
          (child i).weight + 3 ≤
            6 * (child i).a)) :
    let G :=
      graph H
        (fun i ↦ (child i).graph)
        (fun i ↦ (child i).root)
        attach
    (IsFlexible G (Sum.inl r) →
        edgeCount G + bridgeCount G + 2 ≤
          6 * nuUR G) ∧
      (IsRigid G (Sum.inl r) →
        edgeCount G + bridgeCount G + 2 + 3 ≤
          6 * nuUR G) := by
  exact nontrivialRoot_case
    H r child attach F hflexChildren
    hHconnected hrootDegree hHbridgeless
    havoidRoot hcapacity hIH
    (weight_graph_of_core_bridgeless
      H child attach hHbridgeless)

end URBridge.StarAssembly
