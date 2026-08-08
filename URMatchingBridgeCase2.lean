import Mathlib.Algebra.BigOperators.Fin
import URMatchingBridgeCase1

/-!
# Rooted-branch induction: nontrivial root block

This module develops the remaining local graph theory and arithmetic for
Case 2 of the rooted-branch induction.  Its main new structural ingredient is
the sharp Theorem A estimate for the root-deleted auxiliary pendant extension.

As in the preceding modules, the matching equations are obtained from the
concrete `StarAssembly` compression maps.  The only imported mathematical
black box used here is `fhr_good_bridge_bound`.
-/

open scoped symmDiff

namespace URBridge

open SimpleGraph

universe u v w

/-! ## Isomorphism invariance and deletion of a pendant extension -/

/-- The uniquely restricted matching number is invariant under graph
isomorphism. -/
theorem nuUR_iso
    {A : Type u} {B : Type v}
    [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    {G : SimpleGraph A} {H : SimpleGraph B}
    (e : G ≃g H) :
    nuUR H = nuUR G := by
  apply Nat.le_antisymm
  · obtain ⟨M, hM⟩ :=
      exists_URMatching_card_eq_nuUR H
    let N : URMatching G :=
      ⟨M.1.map e.symm.toHom,
        M.2.map_embedding e.symm.toEmbedding⟩
    have hcard : N.card = M.card := by
      exact M.card_map_embedding e.symm.toEmbedding
    calc
      nuUR H = M.card := hM.symm
      _ = N.card := hcard.symm
      _ ≤ nuUR G := N.card_le_nuUR
  · obtain ⟨M, hM⟩ :=
      exists_URMatching_card_eq_nuUR G
    let N : URMatching H :=
      ⟨M.1.map e.toHom,
        M.2.map_embedding e.toEmbedding⟩
    have hcard : N.card = M.card := by
      exact M.card_map_embedding e.toEmbedding
    calc
      nuUR G = M.card := hM.symm
      _ = N.card := hcard.symm
      _ ≤ nuUR H := N.card_le_nuUR

/-- Deleting a vertex cannot increase the degree of any surviving vertex. -/
theorem vertexDegree_deleteVertex_le
    {A : Type u} [Finite A]
    (G : SimpleGraph A) (r : A)
    (v : AwayFrom r) :
    vertexDegree (deleteVertexGraph G r) v ≤
      vertexDegree G v.1 := by
  unfold vertexDegree
  apply Set.ncard_le_ncard_of_injOn
      (fun w : AwayFrom r ↦ w.1)
  · intro w hw
    change G.Adj v.1 w.1
    exact hw
  · exact Set.injOn_of_injective
      Subtype.val_injective

/-- The vertex equivalence identifying deletion after a pendant extension
with a pendant extension after deletion. -/
def deletePendantVertexEquiv
    {A : Type u} {L : Type v}
    (r : A) :
    (AwayFrom r ⊕ L) ≃
      AwayFrom (Sum.inl r : A ⊕ L) where
  toFun z :=
    match z with
    | Sum.inl x =>
        ⟨Sum.inl x.1, by
          intro h
          exact x.2 (Sum.inl.inj h)⟩
    | Sum.inr l =>
        ⟨Sum.inr l, by simp⟩
  invFun z :=
    match h : z.1 with
    | Sum.inl x =>
        Sum.inl
          ⟨x, by
            intro hxr
            apply z.2
            simp [h, hxr]⟩
    | Sum.inr l => Sum.inr l
  left_inv z := by
    cases z with
    | inl x => rfl
    | inr l => rfl
  right_inv z := by
    rcases z with ⟨z, hz⟩
    cases z with
    | inl x => rfl
    | inr l => rfl

/--
If no new leaf is attached at `r`, then deleting `r` from a pendant
extension is isomorphic to first deleting `r` from the core and then adding
the same leaves.
-/
def deletePendantIso
    {A : Type u} {L : Type v}
    (G : SimpleGraph A) (r : A)
    (a : L → A) (havoid : ∀ l, a l ≠ r) :
    pendantExtension
        (deleteVertexGraph G r)
        (fun l ↦ (⟨a l, havoid l⟩ : AwayFrom r)) ≃g
      deleteVertexGraph
        (pendantExtension G a)
        (Sum.inl r) where
  toEquiv := deletePendantVertexEquiv (L := L) r
  map_rel_iff' := by
    intro x y
    cases x with
    | inl x =>
        cases y with
        | inl y => rfl
        | inr l =>
            change x.1 = a l ↔
              x = (⟨a l, havoid l⟩ : AwayFrom r)
            constructor
            · intro h
              exact Subtype.ext h
            · intro h
              exact congrArg Subtype.val h
    | inr l =>
        cases y with
        | inl y =>
            change y.1 = a l ↔
              y = (⟨a l, havoid l⟩ : AwayFrom r)
            constructor
            · intro h
              exact Subtype.ext h
            · intro h
              exact congrArg Subtype.val h
        | inr k => rfl

/-! ## The sharp deleted-auxiliary estimate -/

/--
Theorem A applied to `J-r`.

Here `J` is obtained from the connected bridgeless core `H` by adding the
leaves indexed by `L`.  The capacity hypothesis is the subcubic constraint,
and `havoid` says that no leaf is attached at the distinguished degree-two
root.  The conclusion is equation (3.12) in subtraction-free form.
-/
theorem fhr_deleteRoot_pendantExtension_bound
    {A : Type u} {L : Type v}
    [Fintype A] [DecidableEq A]
    [Fintype L] [DecidableEq L]
    (H : SimpleGraph A) (a : L → A) (r : A)
    (hconn : H.Connected)
    (hr : vertexDegree H r = 2)
    (hnobridge : ∀ e, ¬ H.IsBridge e)
    (havoid : ∀ l, a l ≠ r)
    (hcapacity :
      ∀ x, vertexDegree H x +
        {l | a l = x}.ncard ≤ 3) :
    edgeCount H + 2 * Nat.card L ≤
      6 * nuUR
        (deleteVertexGraph
          (pendantExtension H a)
          (Sum.inl r)) + 2 := by
  classical
  let HD := deleteVertexGraph H r
  let aD : L → AwayFrom r :=
    fun l ↦ ⟨a l, havoid l⟩
  let P := pendantExtension HD aD
  have hHDconn : HD.Connected := by
    exact connected_deleteVertex_of_degree_two_of_no_bridge
      H r hconn hr hnobridge
  have hcapacityD :
      ∀ x, vertexDegree HD x +
        {l | aD l = x}.ncard ≤ 3 := by
    intro x
    have hdeg :
        vertexDegree HD x ≤ vertexDegree H x.1 := by
      simpa [HD] using
        vertexDegree_deleteVertex_le H r x
    have hfiber :
        {l | aD l = x}.ncard =
          {l | a l = x.1}.ncard := by
      congr 1
      ext l
      change
        (⟨a l, havoid l⟩ : AwayFrom r) = x ↔
          a l = x.1
      exact Subtype.ext_iff
    rw [hfiber]
    exact (Nat.add_le_add_right hdeg _).trans
      (hcapacity x.1)
  obtain ⟨x, y, hxy, hneighbors⟩ :=
    Set.ncard_eq_two.mp hr
  have hrx : H.Adj r x := by
    rw [← SimpleGraph.mem_neighborSet, hneighbors]
    simp
  let xs : AwayFrom r := ⟨x, hrx.ne.symm⟩
  have hrootNeighborLow :
      vertexDegree P (Sum.inl xs) ≤ 2 := by
    rw [vertexDegree_pendantCore]
    have hdeg :
        vertexDegree HD xs + 1 =
          vertexDegree H x := by
      simpa [HD, xs] using
        vertexDegree_deleteVertex_add_one_of_adj hrx
    have hfiber :
        {l | aD l = xs}.ncard =
          {l | a l = x}.ncard := by
      congr 1
      ext l
      simp [aD, xs]
    rw [hfiber]
    have hcap := hcapacity x
    omega
  have hPne : ¬ IsK33 P :=
    not_isK33_of_vertexDegree_le_two
      hrootNeighborLow
  have hfhr :
      edgeCount HD + 2 * Nat.card L ≤
        6 * nuUR P := by
    exact fhr_pendantExtension_bound
      HD aD hHDconn hcapacityD xs
      hrootNeighborLow hPne
  let D :=
    deleteVertexGraph
      (pendantExtension H a)
      (Sum.inl r)
  have hiso : P ≃g D := by
    simpa [P, HD, aD, D] using
      deletePendantIso H r a havoid
  have hnu : nuUR D = nuUR P :=
    nuUR_iso hiso
  have hedgeDelete :
      edgeCount HD = edgeCount H - 2 := by
    simpa [HD, hr] using edgeCount_deleteVertex H r
  have hedgeRoot :
      2 ≤ edgeCount H := by
    letI : DecidableRel H.Adj := Classical.decRel _
    have hle := H.degree_le_card_edgeFinset (v := r)
    have hrDegree : H.degree r = 2 := by
      simpa [vertexDegree_eq_degree] using hr
    rw [hrDegree] at hle
    simpa [edgeCount_eq_card_edgeFinset] using hle
  rw [hedgeDelete, ← hnu] at hfhr
  simpa [D] using (show
    edgeCount H + 2 * Nat.card L ≤
      6 * nuUR D + 2 by omega)

/-! ## Aggregating the child induction hypotheses -/

/--
Summing the flexible child bound and the rigid child bound.  Each index
outside `F` contributes the rigid-state slack of three.
-/
theorem sum_child_state_bounds
    {I : Type v} [Fintype I] [DecidableEq I]
    (F : Finset I) (weight optimum : I → ℕ)
    (hflex :
      ∀ i, i ∈ F → weight i ≤ 6 * optimum i)
    (hrigid :
      ∀ i, i ∉ F → weight i + 3 ≤ 6 * optimum i) :
    (∑ i, weight i) +
        3 * (Finset.univ.filter fun i ↦ i ∉ F).card ≤
      6 * ∑ i, optimum i := by
  classical
  have hpoint :
      ∀ i,
        weight i + (if i ∈ F then 0 else 3) ≤
          6 * optimum i := by
    intro i
    by_cases hi : i ∈ F
    · simpa [hi] using hflex i hi
    · simpa [hi] using hrigid i hi
  have hsum :
      (∑ i, (weight i +
        if i ∈ F then 0 else 3)) ≤
          ∑ i, 6 * optimum i := by
    exact Finset.sum_le_sum fun i _ ↦ hpoint i
  have hindicator :
      (∑ i, if i ∈ F then 0 else 3) =
        3 * (Finset.univ.filter fun i ↦ i ∉ F).card := by
    calc
      (∑ i, if i ∈ F then 0 else 3) =
          Finset.sum
            (Finset.univ.filter (fun i ↦ i ∉ F))
            (fun _ ↦ 3) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ F <;> simp [hi]
      _ = 3 *
          (Finset.univ.filter fun i ↦ i ∉ F).card := by
        simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib, hindicator] at hsum
  rw [Finset.mul_sum]
  exact hsum

/-! ## The complete numerical Case 2 step -/

namespace StarAssembly

/--
Case 2 of the rooted-branch induction for a nontrivial bridgeless root block.

The hypothesis `hweight` is the standard edge/bridge accounting identity
(3.9).  All matching identities and both applications of Theorem A are
proved inside this theorem.  In particular, the rigid conclusion uses the
root-deleted estimate proved above rather than assuming equation (3.12).
-/
theorem nontrivialRoot_case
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
            6 * (child i).a))
    (hweight :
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
          ∑ i, (child i).weight) :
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
  classical
  dsimp only
  let R : ∀ i, SimpleGraph (X i) :=
    fun i ↦ (child i).graph
  let root : ∀ i, X i :=
    fun i ↦ (child i).root
  let aF : F → C :=
    fun i ↦ attach i.1
  let G := graph H R root attach
  let J := pendantExtension H aF
  let D := deleteVertexGraph J (Sum.inl r)
  let A := ∑ i, (child i).a
  let x := nuUR J
  let y := nuUR D
  let childWeight := ∑ i, (child i).weight
  let rigidCount :=
    (Finset.univ.filter fun i : I ↦ i ∉ F).card
  have ha :
      nuUR G = A + x := by
    have h :=
      nuUR_starAssembly_eq
        H R root attach F hflexChildren
    simpa [G, J, A, x, R, root, aF,
      RootedBranch.a] using h
  have hc :
      cUR G (Sum.inl r) = A + y := by
    have h :=
      cUR_starAssembly_eq_nuUR_deleteVertex
        H R root attach F hflexChildren r
    simpa [G, J, D, A, y, R, root, aF,
      RootedBranch.a] using h
  have hrootJ :
      vertexDegree J (Sum.inl r) = 2 := by
    change
      vertexDegree (pendantExtension H aF)
          (Sum.inl r) = 2
    rw [vertexDegree_pendantCore]
    have hfiber :
        {i : F | aF i = r} = ∅ := by
      ext i
      simp [aF, havoidRoot i]
    rw [hfiber]
    simp [hrootDegree]
  have hJne : ¬ IsK33 J :=
    not_isK33_of_vertexDegree_le_two
      (show vertexDegree J (Sum.inl r) ≤ 2 by
        rw [hrootJ])
  have haux :
      edgeCount H + 2 * Nat.card F ≤
        6 * x := by
    have h :=
      fhr_pendantExtension_bound
        H aF hHconnected hcapacity r
        (show
          vertexDegree (pendantExtension H aF)
              (Sum.inl r) ≤ 2 by
            simpa [J] using
              (show
                vertexDegree J (Sum.inl r) ≤ 2 by
                  rw [hrootJ]))
        (by simpa [J] using hJne)
    simpa [J, x] using h
  have hauxDeleted :
      edgeCount H + 2 * Nat.card F ≤
        6 * y + 2 := by
    have h :=
      fhr_deleteRoot_pendantExtension_bound
        H aF r hHconnected hrootDegree
        hHbridgeless havoidRoot hcapacity
    simpa [J, D, y, aF] using h
  have hchildren :
      childWeight + 3 * rigidCount ≤ 6 * A := by
    have hsum :=
      sum_child_state_bounds
        F.toFinset
        (fun i ↦ (child i).weight)
        (fun i ↦ (child i).a)
        (fun i hi ↦
          (hIH i).1
            ((hflexChildren i).1
              (by simpa using hi)))
        (fun i hi ↦ by
          have hnflex :
              ¬ IsFlexible
                (child i).graph (child i).root := by
            intro hflex
            apply hi
            simpa using (hflexChildren i).2 hflex
          rcases (child i).flexible_or_rigid with
              hflex | hrigid
          · exact (hnflex hflex).elim
          · exact (hIH i).2 hrigid)
    simpa [childWeight, rigidCount, A] using hsum
  have hnonempty :
      1 ≤ rigidCount + Nat.card F := by
    obtain ⟨i⟩ := ‹Nonempty I›
    by_cases hi : i ∈ F
    · letI : Nonempty F := ⟨⟨i, hi⟩⟩
      have ht : 0 < Nat.card F := Nat.card_pos
      omega
    · have hs : 0 < rigidCount := by
        apply Finset.card_pos.mpr
        refine ⟨i, ?_⟩
        simp [hi]
      omega
  have hweight' :
      edgeCount G + bridgeCount G + 2 =
        edgeCount H + 2 + childWeight := by
    simpa [G, R, root, childWeight] using hweight
  constructor
  · intro _hflexParent
    exact Arithmetic.nontrivial_flexible
      ha hweight' hchildren haux hnonempty
  · intro hrigidParent
    have hrigidEq :
        nuUR G = cUR G (Sum.inl r) + 1 := by
      simpa [IsRigid] using hrigidParent
    have haRigid :
        nuUR G = A + (y + 1) := by
      omega
    exact Arithmetic.nontrivial_rigid
      haRigid hweight' hchildren
      hauxDeleted hnonempty

end StarAssembly

end URBridge
