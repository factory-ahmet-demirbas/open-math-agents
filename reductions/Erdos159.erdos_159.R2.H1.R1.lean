import OMAReductions.R_Erdos159_erdos_159_R2

/-!
# Reduction of the step `H1` of the merged reduction R2 of `Erdos159.erdos_159` to the middle
range of the block sizes

The step is the hypothesis `H1` of the reduction R2 of the problem, by @mucoucah (repository
lefttosolve2/open-math-agents, pull request 8462, commit
c19bf049448c45e082cbcf835e0dbadd8b57ac2e). It says: there are `ε > 0` and `A ≥ 1` such that
every graph on `m` vertices without a four-cycle, without a triangle, without an independent
set of `n` vertices and with all degrees at most `n / 2` has `m ≤ A * n ^ (2 - ε)`.

Let `G` be a graph without a four-cycle, `S` a maximum independent set of `G` and `s` its
size. The block of a vertex `y` outside `S` is the set of the neighbours of `y` in `S`. Every
block is nonempty, and two blocks share at most one vertex.

The count is made in one graph (`card_le_of_forall_of_middle_range` below). Let `ε > 0`.

* The blocks with more than `s ^ ε` vertices are few, since two blocks share at most one
  vertex: at most `2 * s ^ (2 - 2 * ε)` vertices have such a block.
* `H1`, the small blocks: for every natural number `m`, at most `2 * m * s ^ (2 - 1 / m)`
  vertices outside `S` have a block of at most `m` vertices. With `m` the largest integer
  below `1 / ε` this gives at most `(2 / ε) * s ^ (2 - ε)` vertices with a block of fewer than
  `1 / ε` vertices. `H1` is asked for all graphs without a four-cycle. It follows from the
  proof of Theorem 2 of P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, On
  cycle-complete graph Ramsey numbers, J. Graph Theory 2 (1978) 53 to 64: by inequality
  (4.10) there, at most `(4 * s ^ 2 / k) * (k / (2 * s)) ^ (1 / k)` vertices outside `S` have
  a block of exactly `k ≥ 2` vertices, and at most `2 * s` vertices have a block of one vertex.
* `H2`, the middle range, asked only for graphs without a triangle: for some `ε > 0`, `C` and
  `N₀`, every graph without a four-cycle and without a triangle on at least `N₀` vertices has
  a maximum independent set `S` such that at most `C * s ^ (2 - ε)` vertices outside `S` have
  a block of at least `1 / ε` and at most `s ^ ε` vertices.

So a graph without a four-cycle and without a triangle that has no independent set of `n`
vertices has at most a constant times `n ^ (2 - min ε 1)` vertices
(`card_le_of_small_blocks_of_middle_range` below).

This is the bound of the step. `main` does not use the hypothesis of the step on the degrees.

`H1` is known, and its Lean proof is ready: it is the proof file of the step `H1` of this
reduction. `H2` is open. It is not easier than the problem: the bound of `Erdos159.erdos_159`
bounds the number of all vertices of a graph without a four-cycle by a constant times
`s ^ (2 - c)`, so it gives `H2`. In the other direction `H2` gives the step by `main`, and the
step gives the problem by the theorem `main` of R2 and the implication from `H1` of R2 to `H2`
of R2 (note 547493 of @sjortiz on the desk of the problem). So `H2`, the step and the problem
are equivalent.

The lemmas in the namespaces `E159Bridge` and `E159Exchange` below are the part of a larger
file of the same project that `main` needs, in the same words.

Credit for reused work, from the repository lefttosolve2/open-math-agents:
* @TheWaler, merged reduction R1 (pull request 6002, commit
  722cd59ec7aec5313851f3f6e5a639be64f203bb): in `E159Bridge`, `cycleGraph_four_isContained`
  is adapted from `four_cycle`.
-/

namespace OMA.R_Erdos159_erdos_159_R2_H1_R1

namespace E159Bridge

open SimpleGraph

/-- An independent `Finset` with at least `n` vertices gives a copy of `K_n` in the complement. -/
theorem isContained_compl_of_isIndepSet {V : Type*} (G : SimpleGraph V) {n : ℕ} {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hn : n ≤ S.card) :
    (completeGraph (Fin n)).IsContained Gᶜ := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hn
  apply ((Gᶜ).not_cliqueFree_iff_top_isContained n).mp
  intro hfree
  rw [← isClique_compl] at hS
  exact hfree T ⟨SimpleGraph.IsClique.subset hTS hS, hT⟩

/-- Four vertices in cyclic adjacency whose two diagonals are pairs of distinct vertices give a
copy of `C_4`. -/
theorem cycleGraph_four_isContained {V : Type*} (G : SimpleGraph V) {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : (cycleGraph 4).IsContained G := by
  let f : Fin 4 → V := fun i =>
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  have ne₁ := ab.ne
  have ne₂ := bc.ne
  have ne₃ := cd.ne
  have ne₄ := da.ne
  exact ⟨⟨⟨f, by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | exact ab | exact bc | exact cd | exact da
      | exact ab.symm | exact bc.symm | exact cd.symm | exact da.symm
      | exfalso; revert e; decide⟩, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]⟩⟩

/-- In a four-cycle-free graph two distinct vertices have at most one common neighbour. -/
theorem common_neighbor_unique {V : Type*} (G : SimpleGraph V)
    (free : ¬ (cycleGraph 4).IsContained G) {x v y z : V} (xv : x ≠ v)
    (xy : G.Adj x y) (vy : G.Adj v y) (xz : G.Adj x z) (vz : G.Adj v z) : y = z := by
  by_contra ne
  exact free (cycleGraph_four_isContained G xy vy.symm vz xz.symm xv ne)

end E159Bridge

namespace E159Exchange

open SimpleGraph

/-- Membership in a block. -/
theorem mem_block {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (y x : V) :
    x ∈ G.neighborFinset y ∩ S ↔ G.Adj y x ∧ x ∈ S := by
  rw [Finset.mem_inter, mem_neighborFinset]

/-- **(N1), second half.** In a four-cycle-free graph the blocks of two distinct vertices share
at most one vertex. `S` is any set of vertices. -/
theorem card_block_inter_block_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (free : ¬ (cycleGraph 4).IsContained G)
    (S : Finset V) {y y' : V} (hyy' : y ≠ y') :
    ((G.neighborFinset y ∩ S) ∩ (G.neighborFinset y' ∩ S)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rw [Finset.mem_inter, mem_block, mem_block] at ha hb
  exact E159Bridge.common_neighbor_unique G free hyy' ha.1.1 ha.2.1 hb.1.1 hb.2.1

/-- `2 * C(n, 2) = n * (n - 1)`. -/
theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

/-- Sets inside `U` that pairwise share at most one element satisfy
`∑ C(|f i|, 2) ≤ C(|U|, 2)`: the pairs inside the sets are distinct pairs inside `U`. -/
theorem sum_choose_two_le_of_pairwise_inter_le_one {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → Finset α) (U : Finset α) (hsub : ∀ i ∈ s, f i ⊆ U)
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i ∩ f j).card ≤ 1) :
    ∑ i ∈ s, (f i).card.choose 2 ≤ U.card.choose 2 := by
  have hdisj : (s : Set ι).PairwiseDisjoint (fun i => (f i).powersetCard 2) := by
    intro i hi j hj hij
    change Disjoint ((f i).powersetCard 2) ((f j).powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨hpi, hp2⟩ := Finset.mem_powersetCard.mp hpi
    have hpj := (Finset.mem_powersetCard.mp hpj).1
    have hle : p.card ≤ 1 :=
      (Finset.card_le_card (Finset.subset_inter hpi hpj)).trans (hinter i hi j hj hij)
    omega
  calc ∑ i ∈ s, (f i).card.choose 2
      = ∑ i ∈ s, ((f i).powersetCard 2).card := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_powersetCard]
    _ = (s.biUnion fun i => (f i).powersetCard 2).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (U.powersetCard 2).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨hpi, hp2⟩ := Finset.mem_powersetCard.mp hpi
        exact Finset.mem_powersetCard.mpr ⟨hpi.trans (hsub i hi), hp2⟩
    _ = U.card.choose 2 := Finset.card_powersetCard 2 U

/-- **(N5), first part.** For every set `S` of vertices of a four-cycle-free graph,
`∑_y C(|B(y)|, 2) ≤ C(|S|, 2)`. This is Step 2 of note R01, Theorem 3.6. -/
theorem sum_choose_card_block_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (free : ¬ (cycleGraph 4).IsContained G) (S : Finset V) :
    ∑ y, (G.neighborFinset y ∩ S).card.choose 2 ≤ S.card.choose 2 :=
  sum_choose_two_le_of_pairwise_inter_le_one Finset.univ (fun y => G.neighborFinset y ∩ S) S
    (fun _ _ => Finset.inter_subset_right)
    (fun _ _ _ _ hyy' => card_block_inter_block_le_one G free S hyy')

/-- **(4.1), without division.** In a four-cycle-free graph, for every vertex set `S` and
every `m`: `m (m + 1) · #{y : |B(y)| > m} ≤ s (s - 1)`. -/
theorem mul_card_filter_lt_card_block_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (free : ¬ (cycleGraph 4).IsContained G)
    (S : Finset V) (m : ℕ) :
    m * (m + 1) * (Finset.univ.filter fun y => m < (G.neighborFinset y ∩ S).card).card ≤
      S.card * (S.card - 1) := by
  have h := sum_choose_card_block_le G free S
  have h2 : (Finset.univ.filter fun y => m < (G.neighborFinset y ∩ S).card).card *
      (m + 1).choose 2 ≤ ∑ y, (G.neighborFinset y ∩ S).card.choose 2 := by
    calc (Finset.univ.filter fun y => m < (G.neighborFinset y ∩ S).card).card * (m + 1).choose 2
        = ∑ _y ∈ Finset.univ.filter (fun y => m < (G.neighborFinset y ∩ S).card),
            (m + 1).choose 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ Finset.univ.filter (fun y => m < (G.neighborFinset y ∩ S).card),
            (G.neighborFinset y ∩ S).card.choose 2 :=
          Finset.sum_le_sum fun y hy => Nat.choose_le_choose 2 (Finset.mem_filter.mp hy).2
      _ ≤ ∑ y, (G.neighborFinset y ∩ S).card.choose 2 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have e1 : 2 * (m + 1).choose 2 = (m + 1) * m := by
    rw [two_mul_choose_two, Nat.add_sub_cancel]
  calc m * (m + 1) * (Finset.univ.filter fun y => m < (G.neighborFinset y ∩ S).card).card
      = (Finset.univ.filter fun y => m < (G.neighborFinset y ∩ S).card).card *
          (2 * (m + 1).choose 2) := by rw [e1]; ring
    _ = 2 * ((Finset.univ.filter fun y => m < (G.neighborFinset y ∩ S).card).card *
          (m + 1).choose 2) := by ring
    _ ≤ 2 * S.card.choose 2 := Nat.mul_le_mul_left 2 (h2.trans h)
    _ = S.card * (S.card - 1) := two_mul_choose_two _

/-- **(4.1)** as in note R01: at most `s (s - 1) / (m (m + 1))` vertices have more than `m`
neighbours in `S` (division of natural numbers, `m ≥ 1`). -/
theorem card_filter_lt_card_block_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (free : ¬ (cycleGraph 4).IsContained G)
    (S : Finset V) {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter fun y => m < (G.neighborFinset y ∩ S).card).card ≤
      S.card * (S.card - 1) / (m * (m + 1)) := by
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos hm (Nat.succ_pos m)), mul_comm]
  exact mul_card_filter_lt_card_block_le G free S m

/-- The count behind the exchange form: `|V| ≤ s + #{y ∉ S : |B(y)| ≤ m} + s (s - 1) / (m (m + 1))`
for every vertex set `S` of a four-cycle-free graph and every `m ≥ 1`. -/
theorem card_le_add_card_filter_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (free : ¬ (cycleGraph 4).IsContained G)
    (S : Finset V) {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card V ≤ S.card + (Sᶜ.filter fun y => (G.neighborFinset y ∩ S).card ≤ m).card +
      S.card * (S.card - 1) / (m * (m + 1)) := by
  have h1 : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  have h2 : (Sᶜ.filter fun y => (G.neighborFinset y ∩ S).card ≤ m).card +
      (Sᶜ.filter fun y => ¬ (G.neighborFinset y ∩ S).card ≤ m).card = Sᶜ.card :=
    Finset.card_filter_add_card_filter_not _
  have h3 : (Sᶜ.filter fun y => ¬ (G.neighborFinset y ∩ S).card ≤ m).card ≤
      S.card * (S.card - 1) / (m * (m + 1)) := by
    refine le_trans (Finset.card_le_card ?_) (card_filter_lt_card_block_le G free S hm)
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ y, not_le.mp hy.2⟩
  omega

/-- Arithmetic for the exchange form: if `1 ≤ m` and `s ^ ε < m + 1`, then
`s (s - 1) / (m (m + 1)) ≤ 2 s ^ (2 - 2 ε)`. -/
theorem cast_div_le_two_mul_rpow {s m : ℕ} {ε : ℝ} (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hlt : (s : ℝ) ^ ε < (m : ℝ) + 1) :
    ((s * (s - 1) / (m * (m + 1)) : ℕ) : ℝ) ≤ 2 * (s : ℝ) ^ (2 - 2 * ε) := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp0 : 0 < (s : ℝ) ^ ε := Real.rpow_pos_of_pos hs0 ε
  have hq0 : 0 < (s : ℝ) ^ (2 - 2 * ε) := Real.rpow_pos_of_pos hs0 _
  have hmm : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by positivity
  have e : (s : ℝ) ^ (2 - 2 * ε) * ((s : ℝ) ^ ε * (s : ℝ) ^ ε) = (s : ℝ) * (s : ℝ) := by
    rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
    have e2 : 2 - 2 * ε + (ε + ε) = 2 := by ring
    rw [e2, Real.rpow_two, sq]
  have hpp : (s : ℝ) ^ ε * (s : ℝ) ^ ε ≤ 2 * ((m : ℝ) * ((m : ℝ) + 1)) := by
    have h1 : (s : ℝ) ^ ε ≤ 2 * (m : ℝ) := by linarith
    calc (s : ℝ) ^ ε * (s : ℝ) ^ ε ≤ (2 * (m : ℝ)) * ((m : ℝ) + 1) :=
          mul_le_mul h1 hlt.le hp0.le (by positivity)
      _ = 2 * ((m : ℝ) * ((m : ℝ) + 1)) := by ring
  have hnum : ((s * (s - 1) : ℕ) : ℝ) ≤ (s : ℝ) * (s : ℝ) := by
    have h0 : s * (s - 1) ≤ s * s := Nat.mul_le_mul_left s (Nat.sub_le s 1)
    calc ((s * (s - 1) : ℕ) : ℝ) ≤ ((s * s : ℕ) : ℝ) := Nat.cast_le.mpr h0
      _ = (s : ℝ) * (s : ℝ) := Nat.cast_mul s s
  have hden : ((m * (m + 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
    push_cast
    ring
  calc ((s * (s - 1) / (m * (m + 1)) : ℕ) : ℝ)
      ≤ ((s * (s - 1) : ℕ) : ℝ) / ((m * (m + 1) : ℕ) : ℝ) := Nat.cast_div_le
    _ ≤ ((s : ℝ) * (s : ℝ)) / ((m : ℝ) * ((m : ℝ) + 1)) := by
        rw [hden]
        exact div_le_div_of_nonneg_right hnum hmm.le
    _ ≤ 2 * (s : ℝ) ^ (2 - 2 * ε) := by
        rw [div_le_iff₀ hmm, ← e]
        have h5 := mul_le_mul_of_nonneg_left hpp hq0.le
        linarith

/-- **From the profile to the number of vertices.** Let `S` be a nonempty vertex set of a
four-cycle-free graph, `s = |S|`. If at most `C s ^ (2 - ε)` vertices outside `S` have at most
`s ^ ε` neighbours in `S`, then the graph has at most `(C + 3) s ^ (2 - min ε 1)` vertices. -/
theorem card_le_of_card_filter_le_rpow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (free : ¬ (cycleGraph 4).IsContained G)
    (S : Finset V) (hs : 1 ≤ S.card) {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (h : ((Sᶜ.filter fun y =>
        ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε).card : ℝ) ≤
      C * (S.card : ℝ) ^ (2 - ε)) :
    (Fintype.card V : ℝ) ≤ (C + 3) * (S.card : ℝ) ^ (2 - min ε 1) := by
  have hs1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < (S.card : ℝ) := by linarith
  have hp1 : (1 : ℝ) ≤ (S.card : ℝ) ^ ε := Real.one_le_rpow hs1 hε.le
  have hm1 : 1 ≤ ⌊(S.card : ℝ) ^ ε⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact hp1)
  have hmlt : (S.card : ℝ) ^ ε < (⌊(S.card : ℝ) ^ ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfilter : (Sᶜ.filter fun y =>
      ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε) =
      Sᶜ.filter fun y => (G.neighborFinset y ∩ S).card ≤ ⌊(S.card : ℝ) ^ ε⌋₊ :=
    Finset.filter_congr fun y _ => (Nat.le_floor_iff (Real.rpow_nonneg hs0.le ε)).symm
  rw [hfilter] at h
  have hcount := (Nat.cast_le (α := ℝ)).mpr (card_le_add_card_filter_add G free S hm1)
  rw [Nat.cast_add, Nat.cast_add] at hcount
  have hD := cast_div_le_two_mul_rpow hs hm1 hmlt
  have hmin1 : min ε 1 ≤ ε := min_le_left _ _
  have hmin2 : min ε 1 ≤ 1 := min_le_right _ _
  have e1 : (S.card : ℝ) ≤ (S.card : ℝ) ^ (2 - min ε 1) := by
    calc (S.card : ℝ) = (S.card : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (S.card : ℝ) ^ (2 - min ε 1) :=
          Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have e2 : (S.card : ℝ) ^ (2 - ε) ≤ (S.card : ℝ) ^ (2 - min ε 1) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have e3 : (S.card : ℝ) ^ (2 - 2 * ε) ≤ (S.card : ℝ) ^ (2 - min ε 1) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have e4 : C * (S.card : ℝ) ^ (2 - ε) ≤ C * (S.card : ℝ) ^ (2 - min ε 1) :=
    mul_le_mul_of_nonneg_left e2 hC
  calc (Fintype.card V : ℝ) ≤ _ := hcount
    _ ≤ (S.card : ℝ) ^ (2 - min ε 1) + C * (S.card : ℝ) ^ (2 - min ε 1) +
          2 * (S.card : ℝ) ^ (2 - min ε 1) := by linarith
    _ = (C + 3) * (S.card : ℝ) ^ (2 - min ε 1) := by ring

end E159Exchange

open SimpleGraph

/-- **From the small blocks to the blocks of fewer than `1 / ε` vertices.** Let `S` be a set
of `s ≥ 1` vertices of a graph on `N` vertices such that, for every natural number `m`, at most
`2 * m * s ^ (2 - 1 / m)` vertices outside `S` have at most `m` neighbours in `S`. Then, for
every `ε > 0`, at most `(2 / ε) * s ^ (2 - ε)` vertices outside `S` have fewer than `1 / ε`
neighbours in `S`: take for `m` the largest integer below `1 / ε`. -/
theorem card_filter_card_block_lt_le_of_forall {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {S : Finset (Fin N)} (hs : 1 ≤ S.card)
    (hsmall : ∀ m : ℕ, ((Sᶜ.filter fun y => (G.neighborFinset y ∩ S).card ≤ m).card : ℝ) ≤
      2 * m * (S.card : ℝ) ^ (2 - (1 : ℝ) / m)) {ε : ℝ} (hε : 0 < ε) :
    ((Sᶜ.filter fun y => ((G.neighborFinset y ∩ S).card : ℝ) < 1 / ε).card : ℝ) ≤
      2 / ε * (S.card : ℝ) ^ (2 - ε) := by
  have hs1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hs
  have hinv : 0 < 1 / ε := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈1 / ε⌉₊ - 1 := ⟨_, rfl⟩
  have hceil : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr hinv
  have hmlt : (m : ℝ) < 1 / ε := Nat.lt_ceil.mp (by omega)
  have hmε : (m : ℝ) * ε < 1 := (lt_div_iff₀ hε).mp hmlt
  have hsub : (Sᶜ.filter fun y => ((G.neighborFinset y ∩ S).card : ℝ) < 1 / ε) ⊆
      Sᶜ.filter fun y => (G.neighborFinset y ∩ S).card ≤ m := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    have hlt := Nat.lt_ceil.mpr hy.2
    exact ⟨hy.1, by omega⟩
  have h1 := hsmall m
  have h2 : ((Sᶜ.filter fun y => ((G.neighborFinset y ∩ S).card : ℝ) < 1 / ε).card : ℝ) ≤
      ((Sᶜ.filter fun y => (G.neighborFinset y ∩ S).card ≤ m).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hpow0 : 0 ≤ (S.card : ℝ) ^ (2 - ε) := Real.rpow_nonneg (by linarith) _
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · rw [h0, Nat.cast_zero, mul_zero, zero_mul] at h1
    rw [h0] at h2
    have h3 : (0 : ℝ) ≤ 2 / ε * (S.card : ℝ) ^ (2 - ε) := mul_nonneg (by positivity) hpow0
    linarith
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hεm : ε ≤ 1 / m := by
      rw [le_div_iff₀ hm0]
      linarith
    have h3 : (S.card : ℝ) ^ (2 - (1 : ℝ) / m) ≤ (S.card : ℝ) ^ (2 - ε) :=
      Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    have h4 : 2 * (m : ℝ) ≤ 2 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have h5 : 2 * (m : ℝ) * (S.card : ℝ) ^ (2 - (1 : ℝ) / m) ≤
        2 * (m : ℝ) * (S.card : ℝ) ^ (2 - ε) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : 2 * (m : ℝ) * (S.card : ℝ) ^ (2 - ε) ≤ 2 / ε * (S.card : ℝ) ^ (2 - ε) :=
      mul_le_mul_of_nonneg_right h4 hpow0
    linarith

/-- **From the middle range to the whole lower range.** Let `S` be a set of `s ≥ 1` vertices
of a graph on `N` vertices with the bound for the small blocks as above, and `ε > 0`. If at
most `C * s ^ (2 - ε)` vertices outside `S` have at least `1 / ε` and at most `s ^ ε`
neighbours in `S`, then at most `(C + 2 / ε) * s ^ (2 - ε)` vertices outside `S` have at most
`s ^ ε` neighbours in `S`. -/
theorem card_filter_le_of_forall_of_middle_range {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {S : Finset (Fin N)} (hs : 1 ≤ S.card)
    (hsmall : ∀ m : ℕ, ((Sᶜ.filter fun y => (G.neighborFinset y ∩ S).card ≤ m).card : ℝ) ≤
      2 * m * (S.card : ℝ) ^ (2 - (1 : ℝ) / m)) {ε C : ℝ} (hε : 0 < ε)
    (h : ((Sᶜ.filter fun y =>
        1 / ε ≤ ((G.neighborFinset y ∩ S).card : ℝ) ∧
          ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε).card : ℝ) ≤
      C * (S.card : ℝ) ^ (2 - ε)) :
    ((Sᶜ.filter fun y =>
        ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε).card : ℝ) ≤
      (C + 2 / ε) * (S.card : ℝ) ^ (2 - ε) := by
  have hlow := card_filter_card_block_lt_le_of_forall G hs hsmall hε
  have hsub : (Sᶜ.filter fun y =>
      ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε) ⊆
      (Sᶜ.filter fun y =>
        1 / ε ≤ ((G.neighborFinset y ∩ S).card : ℝ) ∧
          ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε) ∪
      (Sᶜ.filter fun y => ((G.neighborFinset y ∩ S).card : ℝ) < 1 / ε) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_or_gt (1 / ε) ((G.neighborFinset y ∩ S).card : ℝ) with h1 | h1
    · exact Or.inl ⟨hy.1, h1, hy.2⟩
    · exact Or.inr ⟨hy.1, h1⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard' : ((Sᶜ.filter fun y =>
      ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε).card : ℝ) ≤
      ((Sᶜ.filter fun y =>
        1 / ε ≤ ((G.neighborFinset y ∩ S).card : ℝ) ∧
          ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε).card : ℝ) +
      ((Sᶜ.filter fun y => ((G.neighborFinset y ∩ S).card : ℝ) < 1 / ε).card : ℝ) := by
    exact_mod_cast hcard
  have hring : (C + 2 / ε) * (S.card : ℝ) ^ (2 - ε) =
      C * (S.card : ℝ) ^ (2 - ε) + 2 / ε * (S.card : ℝ) ^ (2 - ε) := by ring
  rw [hring]
  linarith

/-- A maximum independent set of a graph with at least one vertex has at least one vertex. -/
theorem one_le_card_of_isMaximumIndepSet {N : ℕ} (G : SimpleGraph (Fin N))
    {S : Finset (Fin N)} (hS : G.IsMaximumIndepSet S) (hN : 1 ≤ N) : 1 ≤ S.card := by
  have h := hS.maximum ({⟨0, hN⟩} : Finset (Fin N)) (by simp)
  rw [Finset.card_singleton] at h
  exact h

/-- **The count in one graph.** Let `S` be a set of `s ≥ 1` vertices of a graph without a
four-cycle on `N` vertices, with the bound for the small blocks as above, and `ε > 0`. If at
most `C * s ^ (2 - ε)` vertices outside `S` have at least `1 / ε` and at most `s ^ ε`
neighbours in `S`, then `N ≤ (max C 0 + 2 / ε + 3) * s ^ (2 - min ε 1)`. -/
theorem card_le_of_forall_of_middle_range {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (free : ¬ (cycleGraph 4).IsContained G) {S : Finset (Fin N)}
    (hs : 1 ≤ S.card)
    (hsmall : ∀ m : ℕ, ((Sᶜ.filter fun y => (G.neighborFinset y ∩ S).card ≤ m).card : ℝ) ≤
      2 * m * (S.card : ℝ) ^ (2 - (1 : ℝ) / m)) {ε C : ℝ} (hε : 0 < ε)
    (h : ((Sᶜ.filter fun y =>
        1 / ε ≤ ((G.neighborFinset y ∩ S).card : ℝ) ∧
          ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε).card : ℝ) ≤
      C * (S.card : ℝ) ^ (2 - ε)) :
    (N : ℝ) ≤ (max C 0 + 2 / ε + 3) * (S.card : ℝ) ^ (2 - min ε 1) := by
  have hpow : 0 ≤ (S.card : ℝ) ^ (2 - ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h' := h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow)
  have hlow := card_filter_le_of_forall_of_middle_range G hs hsmall hε h'
  have hC : 0 ≤ max C 0 + 2 / ε :=
    add_nonneg (le_max_right C 0) (div_nonneg zero_le_two hε.le)
  have hcard := E159Exchange.card_le_of_card_filter_le_rpow G free S hs hε hC hlow
  rw [Fintype.card_fin] at hcard
  exact hcard

/-- **From the two counts to the number of vertices.** Suppose that the bound for the small
blocks holds in every graph without a four-cycle, and that for some `ε > 0`, `C` and `N₀`
every graph without a four-cycle and without a triangle on at least `N₀` vertices has a
maximum independent set with at most `C * s ^ (2 - ε)` blocks in the middle range. Then a
graph on `m` vertices without a four-cycle, without a triangle and without an independent set
of `n ≥ 1` vertices has `m ≤ (max C 0 + 2 / ε + 3 + N₀) * n ^ (2 - min ε 1)`. -/
theorem card_le_of_small_blocks_of_middle_range
    (h1 : ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      ¬ (cycleGraph 4).IsContained G →
      ∀ S : Finset (Fin N), G.IsMaximumIndepSet S → 1 ≤ S.card → ∀ m : ℕ,
        ((Sᶜ.filter fun y => (G.neighborFinset y ∩ S).card ≤ m).card : ℝ) ≤
          2 * m * (S.card : ℝ) ^ (2 - (1 : ℝ) / m))
    {ε C : ℝ} {N₀ : ℕ} (hε : 0 < ε)
    (h2 : ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], N₀ ≤ N →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ∃ S : Finset (Fin N), G.IsMaximumIndepSet S ∧
        ((Sᶜ.filter fun y =>
          1 / ε ≤ ((G.neighborFinset y ∩ S).card : ℝ) ∧
            ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε).card : ℝ) ≤
          C * (S.card : ℝ) ^ (2 - ε))
    (n m : ℕ) (G : SimpleGraph (Fin m)) (hn : 1 ≤ n)
    (free : ¬ (cycleGraph 4).IsContained G) (tri : G.CliqueFree 3)
    (hind : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    (m : ℝ) ≤ (max C 0 + 2 / ε + 3 + (N₀ : ℝ)) * (n : ℝ) ^ (2 - min ε 1) := by
  classical
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : 0 ≤ 2 - min ε 1 := by
    have := min_le_right ε 1
    linarith
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - min ε 1) := Real.one_le_rpow hn1 hexp
  have hpow0 : (0 : ℝ) ≤ (n : ℝ) ^ (2 - min ε 1) := le_trans zero_le_one hpow1
  have hC0 : 0 ≤ max C 0 + 2 / ε + 3 :=
    add_nonneg (add_nonneg (le_max_right C 0) (div_nonneg zero_le_two hε.le)) zero_le_three
  have hN0 : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
  by_cases hN : N₀ ≤ m
  · rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0, Nat.cast_zero]
      exact mul_nonneg (add_nonneg hC0 hN0) hpow0
    · obtain ⟨S, hS, hcount⟩ := h2 m G hN free tri
      have hs : 1 ≤ S.card := one_le_card_of_isMaximumIndepSet G hS hmpos
      have hsn : S.card ≤ n := by
        by_contra hlt
        exact hind (E159Bridge.isContained_compl_of_isIndepSet G hS.isIndepSet
          (not_le.mp hlt).le)
      have hcard := card_le_of_forall_of_middle_range G free hs (h1 m G free S hS hs) hε hcount
      have hsn' : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
      have hmono : (S.card : ℝ) ^ (2 - min ε 1) ≤ (n : ℝ) ^ (2 - min ε 1) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hsn' hexp
      calc (m : ℝ) ≤ (max C 0 + 2 / ε + 3) * (S.card : ℝ) ^ (2 - min ε 1) := hcard
        _ ≤ (max C 0 + 2 / ε + 3) * (n : ℝ) ^ (2 - min ε 1) :=
            mul_le_mul_of_nonneg_left hmono hC0
        _ ≤ (max C 0 + 2 / ε + 3 + (N₀ : ℝ)) * (n : ℝ) ^ (2 - min ε 1) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN0) hpow0
  · have hm : (m : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (not_le.mp hN).le
    calc (m : ℝ) ≤ (N₀ : ℝ) := hm
      _ ≤ max C 0 + 2 / ε + 3 + (N₀ : ℝ) := le_add_of_nonneg_left hC0
      _ = (max C 0 + 2 / ε + 3 + (N₀ : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (max C 0 + 2 / ε + 3 + (N₀ : ℝ)) * (n : ℝ) ^ (2 - min ε 1) :=
          mul_le_mul_of_nonneg_left hpow1 (add_nonneg hC0 hN0)

/-- **The small blocks.** Let `S` be a maximum independent set, with `s ≥ 1` vertices, of a
graph without a four-cycle on `N` vertices, and `m` a natural number. Then at most
`2 * m * s ^ (2 - 1 / m)` vertices outside `S` have at most `m` neighbours in `S`. For `m = 0`
this says that every vertex outside `S` has a neighbour in `S`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    ¬ (cycleGraph 4).IsContained G →
    ∀ S : Finset (Fin N), G.IsMaximumIndepSet S → 1 ≤ S.card → ∀ m : ℕ,
      ((Sᶜ.filter fun y => (G.neighborFinset y ∩ S).card ≤ m).card : ℝ) ≤
        2 * m * (S.card : ℝ) ^ (2 - (1 : ℝ) / m)

/-- **The middle range, for graphs without a triangle.** There are `ε > 0`, `C` and `N₀` such
that every graph without a four-cycle and without a triangle on `N ≥ N₀` vertices has a
maximum independent set `S`, of size `s`, for which at most `C * s ^ (2 - ε)` vertices outside
`S` have at least `1 / ε` and at most `s ^ ε` neighbours in `S`. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ (C : ℝ) (N₀ : ℕ),
    ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], N₀ ≤ N →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ∃ S : Finset (Fin N), G.IsMaximumIndepSet S ∧
        ((Sᶜ.filter fun y =>
          1 / ε ≤ ((G.neighborFinset y ∩ S).card : ℝ) ∧
            ((G.neighborFinset y ∩ S).card : ℝ) ≤ (S.card : ℝ) ^ ε).card : ℝ) ≤
          C * (S.card : ℝ) ^ (2 - ε)

/-- The two counts in the graphs without a triangle
(`card_le_of_small_blocks_of_middle_range`) give the bound of the step, with the exponent
`2 - min ε 1` and the constant `max C 0 + 2 / ε + 3 + N₀`. The hypothesis of the step on the
degrees is not used. -/
theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R2.H1 := by
  intro h1 h2
  obtain ⟨ε, hε, C, N₀, h⟩ := h2
  have hA : (1 : ℝ) ≤ max C 0 + 2 / ε + 3 + (N₀ : ℝ) := by
    have h0 := le_max_right C 0
    have h3 : 0 ≤ 2 / ε := div_nonneg zero_le_two hε.le
    have h4 : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
    linarith
  refine ⟨min ε 1, max C 0 + 2 / ε + 3 + (N₀ : ℝ), lt_min hε one_pos, hA, ?_⟩
  intro n m G hn free tri hind _
  exact card_le_of_small_blocks_of_middle_range h1 hε h n m G hn free tri hind

end OMA.R_Erdos159_erdos_159_R2_H1_R1
