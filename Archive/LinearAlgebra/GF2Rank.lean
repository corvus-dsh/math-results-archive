import Archive.LinearAlgebra.GF2Elim
/-!
# GF2Rank: witness, solution space and rank-nullity over GF(2)

The recursive solver peels one column at a time:

* no pivot in the column: the variable is free, both values extend a solution;
* pivot present: the pivot row determines the variable from the remaining ones.

`findWitness` is the polynomial decision/witness procedure (it never enumerates
assignments), `solveAll` is the semantic baseline of the whole solution space, and
`rank` counts the pivots. The main theorem is `2 ^ (n - rank)` solutions when the
system is consistent - the rank-nullity count.
-/

namespace Archive.LinearAlgebra
open GF2

/-! ## Row helpers -/

/-- A row with a head is its head consed onto its tail. -/
theorem eq_cons_of_head? {r : Row} {a : GF2} (h : r.head? = some a) : r = a :: r.tail := by
  cases r with
  | nil => simp at h
  | cons b t =>
      simp only [List.head?_cons, Option.some.injEq] at h
      rw [h]
      rfl

/-- A row of positive length whose head is not one starts with zero. -/
theorem head_eq_zero {r : Row} {n : Nat} (h : r.length = n + 1) (h1 : r.head? ≠ some GF2.one) :
    ∃ t, r = GF2.zero :: t := by
  obtain ⟨a, t, rfl⟩ := row_eq_cons h
  have ha : a ≠ GF2.one := by
    intro hc
    exact h1 (by simp [hc])
  rcases GF2.eq_zero_or_one a with hz | ho
  · exact ⟨t, by rw [hz]⟩
  · exact absurd ho ha

theorem dot_zero_cons (t : Row) (d : GF2) (x : Row) :
    dot (GF2.zero :: t) (d :: x) = dot t x := by
  rw [dot_cons, GF2.zero_mul, GF2.zero_add]

theorem dot_one_cons (r : Row) (d : GF2) (t : Row) :
    dot (GF2.one :: r) (d :: t) = GF2.add d (dot r t) := by
  rw [dot_cons, GF2.one_mul]

/-! ## The two cases of one column -/

/-- No pivot in the column: the head variable is free. -/
theorem solves_tails_none {S : System} {n : Nat} (hlen : AllRowsLen S (n + 1))
    (hno : NoHeadOne S) (d : GF2) (t : Row) :
    Solves S (d :: t) ↔ Solves (tails S) t := by
  constructor
  · intro h e he
    obtain ⟨⟨r, b⟩, hg, rfl⟩ := List.mem_map.mp he
    obtain ⟨r', rfl⟩ := head_eq_zero (hlen (r, b) hg) (hno (r, b) hg)
    exact (dot_zero_cons r' d t).symm.trans (h (GF2.zero :: r', b) hg)
  · intro h ⟨r, b⟩ hg
    obtain ⟨r', rfl⟩ := head_eq_zero (hlen (r, b) hg) (hno (r, b) hg)
    exact (dot_zero_cons r' d t).trans (h (r', b) (List.mem_map_of_mem hg))

/-- Pivot in the column: the head variable is determined by the others. -/
theorem solves_tails_some {p : LinEq} {others : System} {n : Nat}
    (hp : p.1.head? = some GF2.one) (hno : NoHeadOne others)
    (hlen : AllRowsLen others (n + 1)) (d : GF2) (t : Row) :
    Solves (p :: others) (d :: t) ↔
      d = GF2.add p.2 (dot p.1.tail t) ∧ Solves (tails others) t := by
  have hp' : p.1 = GF2.one :: p.1.tail := eq_cons_of_head? hp
  have hdot : dot p.1 (d :: t) = GF2.add d (dot p.1.tail t) := by
    rw [hp', dot_one_cons, List.tail_cons]
  have hothers : Solves others (d :: t) ↔ Solves (tails others) t :=
    solves_tails_none hlen hno d t
  rw [show p :: others = [p] ++ others from rfl, solves_append, solves_singleton, hdot,
    hothers]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [← h1]
    exact (add_add_self d (dot p.1.tail t)).symm
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1]
    exact add_add_self p.2 (dot p.1.tail t)

/-! ## Zero-variable base case -/

/-- At zero variables every right-hand side must be zero. -/
def allRhsZero (S : System) : Bool := S.all (fun e => e.2 == GF2.zero)

theorem allRhsZero_eq_true {S : System} : allRhsZero S = true ↔ ∀ e ∈ S, e.2 = GF2.zero := by
  unfold allRhsZero
  rw [List.all_eq_true]
  constructor
  · intro h e he
    simpa using h e he
  · intro h e he
    simpa using h e he

theorem length_zero_eq_nil {x : Row} (h : x.length = 0) : x = [] := by
  cases x with
  | nil => rfl
  | cons a t => simp at h

/-- At zero variables a system is solved exactly when its right-hand sides vanish. -/
theorem solves_zero {S : System} (hlen : AllRowsLen S 0) {x : Row} (hx : x.length = 0) :
    Solves S x ↔ ∀ e ∈ S, e.2 = GF2.zero := by
  have hx' : x = [] := length_zero_eq_nil hx
  subst hx'
  constructor
  · intro h e he
    have hel : e.1 = [] := length_zero_eq_nil (hlen e he)
    have hh := h e he
    rw [hel] at hh
    exact hh.symm
  · intro h e he
    have hel : e.1 = [] := length_zero_eq_nil (hlen e he)
    rw [hel]
    exact (h e he).symm

/-! ## Witness search -/

/-- A particular solution found by elimination, or `none` when inconsistent. -/
def findWitness : (n : Nat) → System → Option Row
| 0, S => if allRhsZero S then some [] else none
| n + 1, S =>
    match elimStep S with
    | none => (findWitness n (tails S)).map (fun t => GF2.zero :: t)
    | some (p, others) =>
        (findWitness n (tails others)).map (fun t => GF2.add p.2 (dot p.1.tail t) :: t)

theorem AllRowsLen_elimCol {S : System} {n : Nat} (h : AllRowsLen S n) :
    AllRowsLen (elimCol S) n := by
  unfold elimCol
  split
  · exact h
  · rename_i p others hstep
    obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec hstep
    have hperm := takePivot_some_perm htake
    have hpl : p.1.length = n := h p (hperm.mem_iff.mpr (List.mem_cons_self ..))
    intro e he
    rw [hmap] at he
    rcases List.mem_cons.mp he with rfl | he'
    · exact hpl
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he'
      have hgS : g ∈ S := hperm.mem_iff.mpr (List.mem_cons_of_mem _ hg)
      have hgl : g.1.length = n := h g hgS
      rw [elimAgainst_length (hpl.trans hgl.symm)]
      exact hgl

/-- `Solves` transfer across the column step, with the length hypothesis phrased
for an arbitrary assignment length. -/
theorem solves_elimCol' (S : System) (x : Row) (m : Nat) (hlen : AllRowsLen S m)
    (hx : x.length = m) : Solves S x ↔ Solves (elimCol S) x :=
  solves_elimCol S x (by rw [hx]; exact hlen)

/-- The witness search is sound: a returned assignment has the right length and
solves the system. -/
theorem findWitness_sound {n : Nat} {S : System} (hlen : AllRowsLen S n) {x : Row}
    (h : findWitness n S = some x) : x.length = n ∧ Solves S x := by
  induction n generalizing S x with
  | zero =>
      rw [findWitness] at h
      split at h
      · rename_i hall
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨rfl, ?_⟩
        rw [solves_zero hlen rfl]
        exact allRhsZero_eq_true.mp hall
      · exact absurd h (by simp)
  | succ n ih =>
      rw [findWitness] at h
      split at h
      · rename_i hnone
        cases hw : findWitness n (tails S) with
        | none => rw [hw] at h; exact absurd h (by simp)
        | some t =>
            rw [hw] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            have hno : NoHeadOne S := takePivot_none_head (takePivot_eq_none_of_elimStep_none hnone)
            have htl : AllRowsLen (tails S) n := AllRowsLen_tails hlen
            obtain ⟨htlen, htsol⟩ := ih htl hw
            exact ⟨by simp [htlen], (solves_tails_none hlen hno GF2.zero t).mpr htsol⟩
      · rename_i p others hstep
        obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec hstep
        cases hw : findWitness n (tails others) with
        | none => rw [hw] at h; exact absurd h (by simp)
        | some t =>
            rw [hw] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            have hEc : elimCol S = p :: others := by rw [elimCol, hstep]
            have hS' : AllRowsLen (elimCol S) (n + 1) := AllRowsLen_elimCol hlen
            rw [hEc] at hS'
            have hol : AllRowsLen others (n + 1) := fun e he => hS' e (List.mem_cons_of_mem _ he)
            have htl : AllRowsLen (tails others) n := AllRowsLen_tails hol
            obtain ⟨htlen, htsol⟩ := ih htl hw
            refine ⟨by simp [htlen], ?_⟩
            rw [solves_elimCol' S (GF2.add p.2 (dot p.1.tail t) :: t) (n + 1) hlen (by simp [htlen]),
              hEc]
            exact (solves_tails_some hp hno hol (GF2.add p.2 (dot p.1.tail t)) t).mpr ⟨rfl, htsol⟩

/-- The witness search is complete: every solution forces one. -/
theorem findWitness_complete {n : Nat} {S : System} (hlen : AllRowsLen S n) {x : Row}
    (hx : x.length = n) (h : Solves S x) : findWitness n S ≠ none := by
  induction n generalizing S x with
  | zero =>
      rw [findWitness]
      have hall : allRhsZero S = true := allRhsZero_eq_true.mpr ((solves_zero hlen hx).mp h)
      rw [hall]
      simp
  | succ n ih =>
      obtain ⟨d, t, rfl⟩ := row_eq_cons (n := n) hx
      have htlen : t.length = n := by simpa using hx
      rw [findWitness]
      split
      · rename_i hnone
        have hno : NoHeadOne S := takePivot_none_head (takePivot_eq_none_of_elimStep_none hnone)
        have htl : AllRowsLen (tails S) n := AllRowsLen_tails hlen
        have htsol : Solves (tails S) t := (solves_tails_none hlen hno d t).mp h
        cases hw : findWitness n (tails S) with
        | none => exact absurd hw (ih htl htlen htsol)
        | some u => simp
      · rename_i p others hstep
        obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec hstep
        have hEc : elimCol S = p :: others := by rw [elimCol, hstep]
        have hS' : AllRowsLen (elimCol S) (n + 1) := AllRowsLen_elimCol hlen
        rw [hEc] at hS'
        have hol : AllRowsLen others (n + 1) := fun e he => hS' e (List.mem_cons_of_mem _ he)
        have htl : AllRowsLen (tails others) n := AllRowsLen_tails hol
        have hsol : Solves (p :: others) (d :: t) := by
          rw [← hEc]
          exact (solves_elimCol' S (d :: t) (n + 1) hlen (by simpa using hx)).mp h
        obtain ⟨_, htsol⟩ := (solves_tails_some hp hno hol d t).mp hsol
        cases hw : findWitness n (tails others) with
        | none => exact absurd hw (ih htl htlen htsol)
        | some u => simp

/-- `findWitness` decides consistency: it returns `none` exactly when the system
has no solution over `n` variables. This packages soundness and completeness into
the decision statement used by the cost model. -/
theorem findWitness_ne_none_iff {n : Nat} {S : System} (hlen : AllRowsLen S n) :
    findWitness n S ≠ none ↔ ∃ x, x.length = n ∧ Solves S x := by
  constructor
  · intro h
    cases hw : findWitness n S with
    | none => exact absurd hw h
    | some x => exact ⟨x, findWitness_sound hlen hw⟩
  · rintro ⟨x, hx, hsol⟩
    exact findWitness_complete hlen hx hsol

/-! ## The whole solution space -/

/-- All solutions over `n` variables. This is the semantic baseline of the
solution space: it lists the `2 ^ (n - rank)` solutions, it does not search the
`2 ^ n` assignments. -/
def solveAll : (n : Nat) → System → List Row
| 0, S => if allRhsZero S then [[]] else []
| n + 1, S =>
    match elimStep S with
    | none => (solveAll n (tails S)).flatMap (fun t => [GF2.zero :: t, GF2.one :: t])
    | some (p, others) =>
        (solveAll n (tails others)).map (fun t => GF2.add p.2 (dot p.1.tail t) :: t)

/-- Number of pivots: the rank of the system. -/
def rank : (n : Nat) → System → Nat
| 0, _ => 0
| n + 1, S =>
    match elimStep S with
    | none => rank n (tails S)
    | some (_, others) => 1 + rank n (tails others)

/-! ### Membership of the doubled branch -/

theorem mem_bind_extend {ts : List Row} {x : Row} :
    x ∈ ts.flatMap (fun t => [GF2.zero :: t, GF2.one :: t]) ↔
      ∃ t ∈ ts, x = GF2.zero :: t ∨ x = GF2.one :: t := by
  induction ts with
  | nil => simp
  | cons a t ih =>
      rw [List.flatMap_cons, List.mem_append, ih]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | ⟨u, hu, hx⟩)
        · rcases h with rfl | rfl
          · exact ⟨a, Or.inl rfl, Or.inl rfl⟩
          · exact ⟨a, Or.inl rfl, Or.inr rfl⟩
        · exact ⟨u, Or.inr hu, hx⟩
      · rintro ⟨u, hu, hx⟩
        rcases hu with rfl | hu
        · rcases hx with rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨u, hu, hx⟩

/-- Soundness and completeness of the solution-space baseline. -/
theorem solveAll_spec {n : Nat} {S : System} (hlen : AllRowsLen S n) {x : Row} :
    x ∈ solveAll n S ↔ x.length = n ∧ Solves S x := by
  induction n generalizing S x with
  | zero =>
      rw [solveAll]
      by_cases hc : allRhsZero S
      · rw [if_pos hc]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro rfl
          exact ⟨rfl, fun e he => (solves_zero hlen rfl).mpr (allRhsZero_eq_true.mp hc) e he⟩
        · rintro ⟨hx, _⟩
          exact length_zero_eq_nil hx
      · rw [if_neg hc]
        constructor
        · intro hf
          cases hf
        · rintro ⟨hx, hsol⟩
          exact (hc (allRhsZero_eq_true.mpr ((solves_zero hlen hx).mp hsol))).elim
  | succ n ih =>
      rw [solveAll]
      split
      · rename_i hnone
        rw [mem_bind_extend]
        have hno : NoHeadOne S := takePivot_none_head (takePivot_eq_none_of_elimStep_none hnone)
        have htl : AllRowsLen (tails S) n := AllRowsLen_tails hlen
        constructor
        · rintro ⟨t, ht, rfl | rfl⟩
          · obtain ⟨htlen, htsol⟩ := (ih htl).mp ht
            exact ⟨by simp [htlen], (solves_tails_none hlen hno GF2.zero t).mpr htsol⟩
          · obtain ⟨htlen, htsol⟩ := (ih htl).mp ht
            exact ⟨by simp [htlen], (solves_tails_none hlen hno GF2.one t).mpr htsol⟩
        · rintro ⟨hx, hsol⟩
          obtain ⟨d, t, rfl⟩ := row_eq_cons hx
          have htlen : t.length = n := by simpa using hx
          have htsol : Solves (tails S) t := (solves_tails_none hlen hno d t).mp hsol
          refine ⟨t, (ih htl).mpr ⟨htlen, htsol⟩, ?_⟩
          cases d
          · exact Or.inl rfl
          · exact Or.inr rfl
      · rename_i p others hstep
        rw [List.mem_map]
        obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec hstep
        have hEc : elimCol S = p :: others := by rw [elimCol, hstep]
        have hS' : AllRowsLen (elimCol S) (n + 1) := AllRowsLen_elimCol hlen
        rw [hEc] at hS'
        have hol : AllRowsLen others (n + 1) := fun e he => hS' e (List.mem_cons_of_mem _ he)
        have htl : AllRowsLen (tails others) n := AllRowsLen_tails hol
        constructor
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨htlen, htsol⟩ := (ih htl).mp ht
          refine ⟨by simp [htlen], ?_⟩
          rw [solves_elimCol' S (GF2.add p.2 (dot p.1.tail t) :: t) (n + 1) hlen (by simp [htlen]),
            hEc]
          exact (solves_tails_some hp hno hol (GF2.add p.2 (dot p.1.tail t)) t).mpr ⟨rfl, htsol⟩
        · rintro ⟨hx, hsol⟩
          obtain ⟨d, t, rfl⟩ := row_eq_cons hx
          have htlen : t.length = n := by simpa using hx
          have hsol' : Solves (p :: others) (d :: t) := by
            rw [← hEc]
            exact (solves_elimCol' S (d :: t) (n + 1) hlen hx).mp hsol
          obtain ⟨hd, htsol⟩ := (solves_tails_some hp hno hol d t).mp hsol'
          refine ⟨t, (ih htl).mpr ⟨htlen, htsol⟩, ?_⟩
          rw [hd]

/-! ### The count -/

theorem length_bind_extend (ts : List Row) :
    (ts.flatMap (fun t => [GF2.zero :: t, GF2.one :: t])).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons a t ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      show 2 + 2 * t.length = 2 * (t.length + 1)
      rw [Nat.mul_succ, Nat.add_comm]

/-- The rank never exceeds the number of variables. -/
theorem rank_le (n : Nat) (S : System) : rank n S ≤ n := by
  induction n generalizing S with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      rw [rank]
      split
      · exact Nat.le_succ_of_le (ih (tails S))
      · rename_i p others hstep
        have := ih (tails others)
        omega

/-- Rank-nullity: a nonempty solution space has exactly `2 ^ (n - rank)` elements. -/
theorem solveAll_length {n : Nat} {S : System} (h : solveAll n S ≠ []) :
    (solveAll n S).length = 2 ^ (n - rank n S) := by
  induction n generalizing S with
  | zero =>
      rw [solveAll] at h ⊢
      by_cases hc : allRhsZero S
      · rw [if_pos hc]
        show 1 = 2 ^ (0 - 0)
        rw [Nat.sub_self]
      · rw [if_neg hc] at h
        exact absurd rfl h
  | succ n ih =>
      rw [solveAll] at h
      split at h
      · rename_i hnone
        have htail : solveAll n (tails S) ≠ [] := by
          intro hc
          exact h (by rw [hc]; rfl)
        have hdef : solveAll (n + 1) S =
            (solveAll n (tails S)).flatMap (fun t => [GF2.zero :: t, GF2.one :: t]) := by
          rw [solveAll, hnone]
        have hrank : rank (n + 1) S = rank n (tails S) := by
          simp only [rank, hnone]
        rw [hdef, length_bind_extend, ih htail, hrank]
        have hr := rank_le n (tails S)
        have hsub : n + 1 - rank n (tails S) = (n - rank n (tails S)) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      · rename_i p others hstep
        have htail : solveAll n (tails others) ≠ [] := by
          intro hc
          exact h (by rw [hc]; rfl)
        have hdef : solveAll (n + 1) S =
            (solveAll n (tails others)).map (fun t => GF2.add p.2 (dot p.1.tail t) :: t) := by
          rw [solveAll, hstep]
        have hrank : rank (n + 1) S = 1 + rank n (tails others) := by
          simp only [rank, hstep]
        rw [hdef, List.length_map, ih htail, hrank]
        show 2 ^ (n - rank n (tails others)) = 2 ^ (n + 1 - (1 + rank n (tails others)))
        rw [Nat.add_comm 1 (rank n (tails others)), Nat.succ_sub_succ]

/-- Rank-nullity in its usual shape: a consistent system over `n` variables has
exactly `2 ^ (n - rank)` solutions. The list `solveAll` is complete, so this is
the size of the solution space. -/
theorem solution_count {n : Nat} {S : System} (hlen : AllRowsLen S n)
    (h : ∃ x, x.length = n ∧ Solves S x) :
    (solveAll n S).length = 2 ^ (n - rank n S) := by
  have hne : solveAll n S ≠ [] := by
    intro hc
    obtain ⟨x, hx, hsol⟩ := h
    have hmem : x ∈ solveAll n S := (solveAll_spec hlen).mpr ⟨hx, hsol⟩
    rw [hc] at hmem
    exact List.not_mem_nil hmem
  exact solveAll_length hne

end Archive.LinearAlgebra
/-!
# The rank bridge: pivot rank = row-space dimension = column-space dimension

`rank` counts pivots of one elimination run; `spanDim` is the dimension of the
span of a family. This section proves

* `rank_eq_spanDim : rank n S = spanDim n (S.map (fun e => e.1))` for `AllRowsLen S n`
  (the pivot rank is the dimension of the row space), and
* `spanDim_eq_spanDim_columns : spanDim n M = spanDim M.length (columns M n)` for
  `AllLen M n` (row rank equals column rank).

The first is an induction on the number of variables that follows the recursion of
`rank`: a zero leading column lifts the row family by a zero head
(`spanDim_map_cons_zero`), and a pivot splits off one dimension
(`spanDim_cons_one_cons_map_zero`), because adding the pivot into the other rows
does not change the span (`spanDim_cons_map_elimAgainst`).

The second bounds the column rank by the row rank: if `B` is a basis of the row
space, every row is a unique combination of `B`, and the indicator vectors of the
members of `B` span every column of `M`. Transposing twice (`columns_columns`)
gives the reverse inequality.
-/

namespace Archive.LinearAlgebra
namespace GF2Span

/-! ## Lifting a family by a zero head -/

/-- The zero vector one step longer is the zero vector with a zero head. -/
theorem zeroVec_succ (n : Nat) : zeroVec (n + 1) = GF2.zero :: zeroVec n := rfl

/-- Prefixing every row by a zero commutes with the sum. -/
theorem sumRows_map_cons_zero (n : Nat) (T : Fam) :
    sumRows (n + 1) (T.map (fun r => GF2.zero :: r)) = GF2.zero :: sumRows n T := by
  induction T with
  | nil => rfl
  | cons r rs ih =>
      rw [List.map_cons, sumRows_cons, ih, sumRows_cons]
      show GF2.add GF2.zero GF2.zero :: rowAdd r (sumRows n rs)
        = GF2.zero :: rowAdd r (sumRows n rs)
      rw [GF2.zero_add]

/-- A sum of rows that all start with a zero starts with that zero. -/
theorem sumRows_eq_cons_sumRows_tail {n : Nat} {T : Fam}
    (h : ∀ r ∈ T, ∃ s, r = GF2.zero :: s) :
    sumRows (n + 1) T = GF2.zero :: sumRows n (T.map List.tail) := by
  induction T with
  | nil => rfl
  | cons r rs ih =>
      obtain ⟨s, hs⟩ := h r (by simp)
      have hrs : ∀ u ∈ rs, ∃ t, u = GF2.zero :: t := fun u hu => h u (by simp [hu])
      rw [hs, sumRows_cons, ih hrs]
      show GF2.add GF2.zero GF2.zero :: rowAdd s (sumRows n (List.map List.tail rs))
        = GF2.zero :: rowAdd s (sumRows n (List.map List.tail rs))
      rw [GF2.zero_add]

/-- Stripping a zero head after prefixing gives the family back. -/
theorem map_tail_map_cons_zero (S : Fam) :
    (S.map (fun r => GF2.zero :: r)).map List.tail = S := by
  rw [List.map_map]
  exact List.map_id'' (fun _ => rfl) S

/-- Membership in a zero-lifted span is membership in the span, one dimension down. -/
theorem inSpan_map_cons_zero {n : Nat} {S : Fam} {v : Vec} :
    InSpan (n + 1) (S.map (fun r => GF2.zero :: r)) (GF2.zero :: v) ↔ InSpan n S v := by
  constructor
  · rintro ⟨hlen, T, hT, hsum⟩
    have hT' : (T.map List.tail).Sublist S := by
      have h := hT.map List.tail
      rwa [map_tail_map_cons_zero] at h
    refine ⟨fun r hr => ?_, T.map List.tail, hT', ?_⟩
    · have hz : GF2.zero :: r ∈ S.map (fun r => GF2.zero :: r) := List.mem_map_of_mem hr
      have hl := hlen (GF2.zero :: r) hz
      simpa using hl
    · have h1 : ∀ r ∈ T, ∃ s, r = GF2.zero :: s := by
        intro r hr
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp (hT.subset hr)
        exact ⟨s, rfl⟩
      rw [sumRows_eq_cons_sumRows_tail h1] at hsum
      exact (List.cons.inj hsum).2
  · rintro ⟨hlen, T, hT, hsum⟩
    refine ⟨fun r hr => ?_, T.map (fun r => GF2.zero :: r), hT.map _, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      simp [hlen s hs]
    · rw [sumRows_map_cons_zero, hsum]

/-- The greedy basis commutes with the zero lift: dimension is preserved. -/
theorem basis_map_cons_zero (n : Nat) (S : Fam) :
    basis (n + 1) (S.map (fun r => GF2.zero :: r))
      = (basis n S).map (fun r => GF2.zero :: r) := by
  induction S with
  | nil => rfl
  | cons r rs ih =>
      rw [List.map_cons, basis, ih, basis]
      by_cases h : InSpan n (basis n rs) r
      · rw [ite_eq_left h, ite_eq_left (inSpan_map_cons_zero.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (fun hc => h (inSpan_map_cons_zero.mp hc))]
        rfl

/-- A zero head does not change the dimension. -/
theorem spanDim_map_cons_zero {n : Nat} {M : Fam} :
    spanDim (n + 1) (M.map (fun r => GF2.zero :: r)) = spanDim n M := by
  rw [spanDim, spanDim, basis_map_cons_zero, List.length_map]

/-! ## A family of rows with zero heads -/

/-- A sum of rows with zero heads has a zero head. -/
theorem head?_sumRows_eq_some_zero {n : Nat} {T : Fam} (hlen : AllLen T (n + 1))
    (hz : ∀ r ∈ T, r.head? = some GF2.zero) :
    (sumRows (n + 1) T).head? = some GF2.zero := by
  induction T with
  | nil => rfl
  | cons r rs ih =>
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp (hz r (by simp))
      have hlen' : AllLen rs (n + 1) := fun u hu => hlen u (by simp [hu])
      have hz' : ∀ u ∈ rs, u.head? = some GF2.zero := fun u hu => hz u (by simp [hu])
      have hinner := ih hlen' hz'
      obtain ⟨u, hu⟩ := List.head?_eq_some_iff.mp hinner
      rw [sumRows_cons, hu]
      show (GF2.add GF2.zero GF2.zero :: rowAdd t u).head? = some GF2.zero
      rw [GF2.zero_add]
      rfl

/-- Every member of a span of zero-headed rows has a zero head. -/
theorem head?_eq_some_zero_of_inSpan {n : Nat} {S : Fam} {v : Vec}
    (h : InSpan (n + 1) S v) (hS : ∀ r ∈ S, r.head? = some GF2.zero) :
    v.head? = some GF2.zero := by
  obtain ⟨hlen, T, hT, hsum⟩ := h
  rw [← hsum]
  exact head?_sumRows_eq_some_zero (AllLen_sublist hlen hT) (fun r hr => hS r (hT.subset hr))

/-- A vector with a one head is not in a span of zero-headed rows. -/
theorem not_mem_inSpan_of_head_one {n : Nat} {S : Fam} {v : Vec}
    (hS : ∀ r ∈ S, r.head? = some GF2.zero) (hv : v.head? = some GF2.one) :
    ¬ InSpan (n + 1) S v := by
  intro h
  have hz := head?_eq_some_zero_of_inSpan h hS
  rw [hv] at hz
  exact GF2.zero_ne_one (Option.some.inj hz).symm

/-- A pivot row splits off one dimension: `(one :: v) :: (zero :: ·) M` has
dimension `spanDim n M + 1`. -/
theorem spanDim_cons_one_cons_map_zero {n : Nat} {v : Vec} {M : Fam} (_hlen : AllLen M n) :
    spanDim (n + 1) ((GF2.one :: v) :: M.map (fun r => GF2.zero :: r)) = spanDim n M + 1 := by
  have hhead : ∀ r ∈ (basis n M).map (fun r => GF2.zero :: r), r.head? = some GF2.zero := by
    intro r hr
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hr
    rfl
  have hbasis : basis (n + 1) ((GF2.one :: v) :: M.map (fun r => GF2.zero :: r))
      = (GF2.one :: v) :: (basis n M).map (fun r => GF2.zero :: r) := by
    rw [basis, basis_map_cons_zero, ite_eq_right (not_mem_inSpan_of_head_one hhead rfl)]
  rw [spanDim, spanDim, hbasis, List.length_cons, List.length_map]

/-! ## The span is closed under addition, without a duplicate-free hypothesis -/

/-- A sublist-sum witness for a subset of a source, for a duplicate-free family. -/
theorem exists_sublist_sumRows_eq_of_subset_nodup {M S : Fam} {n : Nat} (hMS : M ⊆ S)
    (hM : M.Nodup) (hlen : AllLen S n) :
    ∃ U : Fam, U.Sublist S ∧ sumRows n U = sumRows n M := by
  induction S generalizing M with
  | nil =>
      have hM0 : M = [] := List.subset_nil.mp hMS
      subst hM0
      exact ⟨[], List.nil_sublist [], rfl⟩
  | cons b S' ih =>
      have hlen' : AllLen S' n := fun r hr => hlen r (by simp [hr])
      by_cases hb : b ∈ M
      · have hM' : M.erase b ⊆ S' := by
          intro x hx
          have hxM : x ∈ M := List.erase_subset hx
          rcases List.mem_cons.mp (hMS hxM) with hxb | hx'
          · subst hxb
            exact absurd hx hM.not_mem_erase
          · exact hx'
        obtain ⟨U', hU', hsum'⟩ := ih hM' (hM.erase b) hlen'
        refine ⟨b :: U', List.Sublist.cons_cons b hU', ?_⟩
        rw [sumRows_cons, hsum', ← sumRows_cons]
        exact (sumRows_perm (List.perm_cons_erase hb)).symm
      · have hM' : M ⊆ S' := by
          intro x hx
          rcases List.mem_cons.mp (hMS hx) with hxb | hx'
          · exact absurd (hxb ▸ hx) hb
          · exact hx'
        obtain ⟨U, hU, hsum⟩ := ih hM' hM hlen'
        exact ⟨U, hU.cons b, hsum⟩

/-- A sublist-sum witness for a subset: no duplicate-free hypothesis on the source.
The parity sublist of `M` has the same sum, is duplicate-free, and lies in `S`. -/
theorem exists_sublist_sumRows_eq_of_subset' {M S : Fam} {n : Nat} (hMS : M ⊆ S)
    (hlen : AllLen S n) : ∃ U : Fam, U.Sublist S ∧ sumRows n U = sumRows n M := by
  have hMlen : AllLen M n := AllLen_subset hlen hMS
  obtain ⟨U, hU, hsum⟩ := exists_sublist_sumRows_eq_of_subset_nodup (n := n)
    (M := parityList M) (S := S) (fun x hx => hMS (parityList_subset M hx))
    (parityList_nodup M) hlen
  exact ⟨U, hU, hsum.trans (sumRows_parityList hMlen)⟩

/-- The span is closed under addition (no duplicate-free hypothesis). -/
theorem inSpan_add' {n : Nat} {S : Fam} {v w : Vec} (hv : InSpan n S v) (hw : InSpan n S w) :
    InSpan n S (rowAdd v w) := by
  obtain ⟨hlen, T1, hT1, rfl⟩ := hv
  obtain ⟨-, T2, hT2, rfl⟩ := hw
  have hl1 : AllLen T1 n := AllLen_sublist hlen hT1
  have hl2 : AllLen T2 n := AllLen_sublist hlen hT2
  have h12 : AllLen (T1 ++ T2) n := AllLen_append hl1 hl2
  have hpar : sumRows n (T1 ++ T2) = sumRows n (parityList (T1 ++ T2)) :=
    (sumRows_parityList h12).symm
  have hsub : parityList (T1 ++ T2) ⊆ S := fun x hx =>
    match List.mem_append.mp (parityList_subset (T1 ++ T2) hx) with
    | Or.inl h => hT1.subset h
    | Or.inr h => hT2.subset h
  obtain ⟨U, hU, hsum⟩ := exists_sublist_sumRows_eq_of_subset' hsub hlen
  refine ⟨hlen, U, hU, ?_⟩
  rw [hsum, ← hpar]
  exact sumRows_append hl1 hl2

/-! ## Row operations do not change the span -/

/-- Adding a multiple of one row into another does not change the span. -/
theorem spanDim_cons_map_elimAgainst {n : Nat} {p : LinEq} {M : System}
    (hp : p.1.length = n) (hlen : AllRowsLen M n) :
    spanDim n (p.1 :: (M.map (elimAgainst p)).map (fun e => e.1)) =
      spanDim n (p.1 :: M.map (fun e => e.1)) := by
  have hcase : ∀ e ∈ M, (elimAgainst p e).1 = e.1 ∨ (elimAgainst p e).1 = rowAdd e.1 p.1 := by
    intro e _
    unfold elimAgainst
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hlen2 : AllLen (p.1 :: M.map (fun e => e.1)) n := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hp
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
      exact hlen e he
  have hlen1 : AllLen (p.1 :: (M.map (elimAgainst p)).map (fun e => e.1)) n := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hp
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      rcases hcase e0 he0 with hc | hc
      · rw [hc]
        exact hlen e0 he0
      · rw [hc]
        show (rowAdd e0.1 p.1).length = n
        have hlenp : e0.1.length = p.1.length := by rw [hlen e0 he0, hp]
        rw [rowAdd_length hlenp]
        exact hlen e0 he0
  refine Nat.le_antisymm ?_ ?_
  · refine spanDim_le_of_span_subset hlen1 hlen2 (fun r hr => ?_)
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact inSpan_of_mem hlen2 (by simp)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      have hfe : e0.1 ∈ p.1 :: M.map (fun e => e.1) :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem he0)
      rcases hcase e0 he0 with hc | hc
      · rw [hc]
        exact inSpan_of_mem hlen2 hfe
      · rw [hc]
        exact inSpan_add' (inSpan_of_mem hlen2 hfe) (inSpan_of_mem hlen2 (by simp))
  · refine spanDim_le_of_span_subset hlen2 hlen1 (fun r hr => ?_)
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact inSpan_of_mem hlen1 (by simp)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
      have hfe : (elimAgainst p e).1 ∈ p.1 :: (M.map (elimAgainst p)).map (fun e => e.1) :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem he))
      have hspan : InSpan n (p.1 :: (M.map (elimAgainst p)).map (fun e => e.1))
          ((elimAgainst p e).1) := inSpan_of_mem hlen1 hfe
      rcases hcase e he with hc | hc
      · rw [← hc]
        exact hspan
      · have hrec : e.1 = rowAdd (elimAgainst p e).1 p.1 := by
          rw [hc]
          have hlen_eq : p.1.length = e.1.length := hp.trans (hlen e he).symm
          calc e.1 = rowAdd p.1 (rowAdd p.1 e.1) := (rowAdd_self_cancel hlen_eq).symm
            _ = rowAdd p.1 (rowAdd e.1 p.1) := by rw [rowAdd_comm e.1 p.1]
            _ = rowAdd (rowAdd e.1 p.1) p.1 := rowAdd_comm p.1 _
        rw [hrec]
        exact inSpan_add' hspan (inSpan_of_mem hlen1 (by simp))

/-! ## Permutations and the zero-headed reconstruction -/

/-- Every row of a family has length `n`, transported along a permutation. -/
theorem AllLen_of_perm {S T : Fam} {n : Nat} (h : S.Perm T) (hlen : AllLen S n) : AllLen T n :=
  fun r hr => hlen r (h.mem_iff.mpr hr)

/-- The dimension does not depend on the order of the family. -/
theorem spanDim_perm {n : Nat} {S T : Fam} (h : S.Perm T) (hlen : AllLen T n) :
    spanDim n S = spanDim n T := by
  have hlenS : AllLen S n := AllLen_of_perm h.symm hlen
  refine Nat.le_antisymm ?_ ?_
  · exact spanDim_le_of_span_subset hlenS hlen (fun r hr => inSpan_of_mem hlen (h.mem_iff.mp hr))
  · exact spanDim_le_of_span_subset hlen hlenS (fun r hr => inSpan_of_mem hlenS (h.mem_iff.mpr hr))

/-- A family of positive-length rows with no one head is recovered from its tails. -/
theorem map_cons_zero_tail {n : Nat} {M : Fam} (hlen : AllLen M (n + 1))
    (hno : ∀ r ∈ M, r.head? ≠ some GF2.one) :
    (M.map List.tail).map (fun r => GF2.zero :: r) = M := by
  rw [List.map_map]
  have hcongr : ∀ r ∈ M, ((fun r => GF2.zero :: r) ∘ List.tail) r = (id : Vec → Vec) r := by
    intro r hr
    have hrl : r.length = n + 1 := hlen r hr
    obtain ⟨a, t, rfl⟩ := row_eq_cons hrl
    have ha : a ≠ GF2.one := by
      intro hc
      exact hno _ hr (by rw [hc]; rfl)
    rcases GF2.eq_zero_or_one a with hz | ho
    · rw [hz]
      rfl
    · exact absurd ho ha
  have h := List.map_congr_left (l := M) (f := (fun r => GF2.zero :: r) ∘ List.tail)
    (g := (id : Vec → Vec)) hcongr
  rwa [List.map_id] at h

/-- The span of a family at zero variables is trivial. -/
theorem spanDim_eq_zero_of_allLen_zero {M : Fam} (hlen : AllLen M 0) : spanDim 0 M = 0 := by
  have hle : spanDim 0 M ≤ spanDim 0 [] := by
    refine spanDim_le_of_span_subset hlen (AllLen_nil 0) (fun r hr => ?_)
    have hrl : r.length = 0 := hlen r hr
    refine ⟨AllLen_nil 0, [], List.nil_sublist [], ?_⟩
    show sumRows 0 [] = r
    rw [length_zero_eq_nil hrl]
    rfl
  rw [spanDim_nil] at hle
  exact Nat.le_antisymm hle (Nat.zero_le _)

/-! ## Pivot rank = row-space dimension -/

/-- Every row of a system is a member of its row family. -/
theorem AllLen_map_fst {S : System} {n : Nat} (h : AllRowsLen S n) :
    AllLen (S.map (fun e => e.1)) n := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  exact h e he

/-- A permutation of a system keeps the row-length invariant. -/
theorem AllRowsLen_of_perm {S T : System} {n : Nat} (h : S.Perm T) (hlen : AllRowsLen S n) :
    AllRowsLen T n := fun e he => hlen e (h.mem_iff.mpr he)

/-- **The pivot rank is the dimension of the row space.** -/
theorem rank_eq_spanDim : ∀ (n : Nat) (S : System), AllRowsLen S n →
    rank n S = spanDim n (S.map (fun e => e.1))
  | 0, S, hlen => by
      have h0 : spanDim 0 (S.map (fun e => e.1)) = 0 :=
        spanDim_eq_zero_of_allLen_zero (AllLen_map_fst hlen)
      rw [h0]
      rfl
  | n + 1, S, hlen => by
      rw [rank]
      split
      · rename_i hnone
        have hno : NoHeadOne S := takePivot_none_head (takePivot_eq_none_of_elimStep_none hnone)
        have htl : AllRowsLen (tails S) n := AllRowsLen_tails hlen
        rw [rank_eq_spanDim n (tails S) htl]
        have hlenM : AllLen (S.map (fun e => e.1)) (n + 1) := AllLen_map_fst hlen
        have hnoM : ∀ r ∈ S.map (fun e => e.1), r.head? ≠ some GF2.one := by
          intro r hr
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
          exact hno e he
        have hlift : ((S.map (fun e => e.1)).map List.tail).map (fun r => GF2.zero :: r)
            = S.map (fun e => e.1) := map_cons_zero_tail hlenM hnoM
        have hm : (tails S).map (fun e => e.1) = (S.map (fun e => e.1)).map List.tail := by
          rw [tails, List.map_map, List.map_map]
          rfl
        have hstep : spanDim (n + 1) (S.map (fun e => e.1))
            = spanDim n ((S.map (fun e => e.1)).map List.tail) := by
          have h1 : spanDim (n + 1) (((S.map (fun e => e.1)).map List.tail).map (fun r => GF2.zero :: r))
              = spanDim n ((S.map (fun e => e.1)).map List.tail) := spanDim_map_cons_zero
          rwa [hlift] at h1
        rw [hm, ← hstep]
      · rename_i p others hstep
        obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec hstep
        have hperm := takePivot_some_perm htake
        have hS' : AllRowsLen (p :: others0) (n + 1) := AllRowsLen_of_perm hperm hlen
        have hp1 : p.1.length = n + 1 := hS' p (by simp)
        have ho0 : AllRowsLen others0 (n + 1) := fun e he => hS' e (by simp [he])
        have hol : AllRowsLen others (n + 1) := by
          rw [hmap]
          exact AllRowsLen_map (f := elimAgainst p)
            (fun e he => elimAgainst_length (hp1.trans (ho0 e he).symm)) ho0
        have htl : AllRowsLen (tails others) n := AllRowsLen_tails hol
        rw [rank_eq_spanDim n (tails others) htl]
        have hpermF : (S.map (fun e => e.1)).Perm ((p :: others0).map (fun e => e.1)) :=
          hperm.map _
        have hlenP : AllLen ((p :: others0).map (fun e => e.1)) (n + 1) :=
          AllLen_map_fst hS'
        rw [spanDim_perm hpermF hlenP, List.map_cons]
        rw [← spanDim_cons_map_elimAgainst hp1 ho0]
        rw [← hmap]
        have hzeroOthers : ∀ r ∈ others.map (fun e => e.1), r.head? = some GF2.zero := by
          intro r hr
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
          obtain ⟨a, t, ht⟩ := row_eq_cons (hol e he)
          have ha : a ≠ GF2.one := by
            intro hc
            exact hno e he (by rw [ht, hc]; rfl)
          rw [ht]
          rcases GF2.eq_zero_or_one a with hz | ho
          · rw [hz]
            rfl
          · exact absurd ho ha
        have htails : (others.map (fun e => e.1)).map List.tail =
            (tails others).map (fun e => e.1) := by
          rw [tails, List.map_map, List.map_map]
          rfl
        have hrec : others.map (fun e => e.1) =
            ((tails others).map (fun e => e.1)).map (fun r => GF2.zero :: r) := by
          rw [← htails]
          exact (map_cons_zero_tail (AllLen_map_fst hol)
            (fun r hr => by
              rw [hzeroOthers r hr]
              exact fun hc => GF2.zero_ne_one (Option.some.inj hc))).symm
        rw [hrec, show p.1 = GF2.one :: p.1.tail from eq_cons_of_head? hp,
          spanDim_cons_one_cons_map_zero (AllLen_map_fst htl)]
        omega

/-! ## Column rank equals row rank -/

/-- The XOR of a list of field elements. -/
def xorList : List GF2 → GF2
  | [] => GF2.zero
  | a :: L => GF2.add a (xorList L)

@[simp] theorem xorList_nil : xorList [] = GF2.zero := rfl

@[simp] theorem xorList_cons (a : GF2) (L : List GF2) :
    xorList (a :: L) = GF2.add a (xorList L) := rfl

/-- The XOR only depends on the multiset. -/
theorem xorList_perm {L1 L2 : List GF2} (h : L1.Perm L2) : xorList L1 = xorList L2 := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [xorList_cons, xorList_cons, ih]
  | swap a b l =>
      calc xorList (b :: a :: l) = GF2.add b (GF2.add a (xorList l)) := rfl
        _ = GF2.add (GF2.add b a) (xorList l) := (GF2.add_assoc b a _).symm
        _ = GF2.add (GF2.add a b) (xorList l) := by rw [GF2.add_comm b a]
        _ = GF2.add a (GF2.add b (xorList l)) := GF2.add_assoc a b _
        _ = xorList (a :: b :: l) := rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The XOR of a mapped family respects a pointwise equality on the family. -/
theorem xorList_map_congr {L : Fam} {f g : Vec → GF2} (h : ∀ x ∈ L, f x = g x) :
    xorList (L.map f) = xorList (L.map g) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      rw [List.map_cons, List.map_cons, xorList_cons, xorList_cons, h a (by simp),
        ih (fun x hx => h x (by simp [hx]))]

/-- Adding two mapped families adds them pointwise. -/
theorem rowAdd_map_map {M : Fam} (f g : Vec → GF2) :
    rowAdd (M.map f) (M.map g) = M.map (fun m => GF2.add (f m) (g m)) := by
  induction M with
  | nil => rfl
  | cons a t ih =>
      show GF2.add (f a) (g a) :: rowAdd (t.map f) (t.map g)
        = GF2.add (f a) (g a) :: t.map (fun m => GF2.add (f m) (g m))
      rw [ih]

/-- Summing a matrix of rows `m ↦ g m t` over a family `L` transposes into the
pointwise XOR over `L`. -/
theorem sumRows_map_map {M : Fam} (g : Vec → Vec → GF2) (L : Fam) :
    sumRows M.length (L.map (fun t => M.map (fun m => g m t)))
      = M.map (fun m => xorList (L.map (fun t => g m t))) := by
  induction L with
  | nil =>
      rw [List.map_nil, sumRows_nil, zeroVec, ← List.map_const']
      apply List.map_congr_left
      intro m _
      rfl
  | cons t ts ih =>
      rw [List.map_cons, sumRows_cons, ih]
      show rowAdd (M.map (fun m => g m t)) (M.map (fun m => xorList (List.map (fun t => g m t) ts)))
        = M.map (fun m => xorList (List.map (fun t => g m t) (t :: ts)))
      rw [rowAdd_map_map]
      apply List.map_congr_left
      intro m _
      rw [List.map_cons, xorList_cons]

/-- Filtering before mapping equals mapping with a zero default. -/
theorem xorList_filter_map {L : Fam} (p : Vec → Bool) (h : Vec → GF2) :
    xorList ((L.filter p).map h)
      = xorList (L.map (fun x => if p x then h x else GF2.zero)) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      rw [List.filter_cons]
      split
      · rename_i ha
        rw [List.map_cons, xorList_cons, List.map_cons, xorList_cons, ite_eq_left ha,
          ← ih]
      · rename_i ha
        rw [List.map_cons, xorList_cons, ite_eq_right ha, GF2.zero_add, ← ih]

/-- A membership `if` only keeps the subfamily. -/
theorem xorList_map_ite_mem {L T : Fam} (hL : L.Nodup) (hT : T.Sublist L) (F : Vec → GF2) :
    xorList (L.map (fun x => if x ∈ T then F x else GF2.zero)) = xorList (T.map F) := by
  induction L generalizing T with
  | nil =>
      have hT0 : T = [] := List.sublist_nil.mp hT
      subst hT0
      rfl
  | cons b L' ih =>
      have hbL' : b ∉ L' := (List.nodup_cons.mp hL).1
      have hL' : L'.Nodup := (List.nodup_cons.mp hL).2
      rw [List.map_cons, xorList_cons]
      rcases List.sublist_cons_iff.mp hT with hT' | ⟨T', rfl, hT'⟩
      · have hbT : b ∉ T := fun hb => hbL' (hT'.subset hb)
        rw [ite_eq_right hbT, GF2.zero_add, ih hL' hT']
      · rw [ite_eq_left (List.mem_cons_self ..)]
        rw [show xorList (L'.map (fun x => if x ∈ b :: T' then F x else GF2.zero))
            = xorList (L'.map (fun x => if x ∈ T' then F x else GF2.zero)) from by
          apply xorList_map_congr
          intro x hx
          have hxb : x ≠ b := fun h => hbL' (h ▸ hx)
          by_cases hxT : x ∈ T'
          · rw [ite_eq_left (List.mem_cons_of_mem _ hxT), ite_eq_left hxT]
          · rw [ite_eq_right (fun h => hxT ((List.mem_cons.mp h).resolve_left hxb)),
              ite_eq_right hxT]]
        rw [ih hL' hT', List.map_cons, xorList_cons]

/-- The `j`-th entry of a row sum is the XOR of the entries. -/
theorem getD_rowAdd {r s : Vec} {j : Nat} (hr : j < r.length) (hs : j < s.length) :
    (rowAdd r s).getD j GF2.zero = GF2.add (r.getD j GF2.zero) (s.getD j GF2.zero) := by
  induction r generalizing s j with
  | nil => simp at hr
  | cons a t ih =>
      cases s with
      | nil => simp at hs
      | cons b u =>
          cases j with
          | zero => rfl
          | succ k =>
              show (rowAdd t u).getD k GF2.zero
                = GF2.add (t.getD k GF2.zero) (u.getD k GF2.zero)
              exact ih (by simpa using hr) (by simpa using hs)

/-- An entry of the zero vector inside its length is zero. -/
theorem getD_zeroVec {n j : Nat} (hj : j < n) : (zeroVec n).getD j GF2.zero = GF2.zero := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
      cases j with
      | zero => rfl
      | succ k =>
          rw [zeroVec_succ, List.getD_cons_succ]
          exact ih (by omega)

/-- The `j`-th entry of a sum of rows is the XOR of the entries. -/
theorem getD_sumRows {n : Nat} {T : Fam} (hlen : AllLen T n) {j : Nat} (hj : j < n) :
    (sumRows n T).getD j GF2.zero = xorList (T.map (fun r => r.getD j GF2.zero)) := by
  induction T with
  | nil =>
      rw [sumRows_nil, getD_zeroVec hj]
      rfl
  | cons r rs ih =>
      have hr : r.length = n := hlen r (by simp)
      have hrs : AllLen rs n := fun u hu => hlen u (by simp [hu])
      have hsumlen : (sumRows n rs).length = n := sumRows_length hrs
      rw [sumRows_cons, getD_rowAdd (by rw [hr]; exact hj) (by rw [hsumlen]; exact hj), ih hrs,
        List.map_cons, xorList_cons]

/-! ## Disjoint supports

Two rows have disjoint supports when a `1` entry of one is a `0` entry of the
other.  A family of pairwise disjoint-support rows is linearly independent: in a
nonempty subfamily take a row and a coordinate where it is `1`; no other member
can be `1` there, so the XOR is `1`, not `0`.  A duplicate-free family of nonzero
such rows is therefore maximal, and its span dimension is its length. -/

/-- `r` and `s` have disjoint supports: a `1` entry of `r` is a `0` entry of `s`. -/
def DisjointSupport (r s : Vec) : Prop :=
  ∀ j, r.getD j GF2.zero = GF2.one → s.getD j GF2.zero = GF2.zero

/-- Disjoint support is symmetric. -/
theorem disjointSupport_symm {r s : Vec} (h : DisjointSupport r s) : DisjointSupport s r := by
  intro j hj
  rcases GF2.eq_zero_or_one (r.getD j GF2.zero) with h0 | h1
  · exact h0
  · have hz := h j h1
    rw [hj] at hz
    exact absurd hz (fun hh => GF2.zero_ne_one hh.symm)

/-- A vector all of whose entries are `0` is the zero vector. -/
theorem eq_zeroVec_of_forall_getD_zero {r : Vec}
    (h : ∀ j, r.getD j GF2.zero = GF2.zero) : r = zeroVec r.length := by
  induction r with
  | nil => rfl
  | cons a t ih =>
      have ha : a = GF2.zero := by have h0 := h 0; simpa using h0
      have ht : t = zeroVec t.length := ih (fun j => by
        have h1 := h (j + 1)
        simpa using h1)
      rw [ha, ht]
      simp [zeroVec, List.replicate_succ]

/-- A nonzero row of length `n` has a `1` entry inside `n`. -/
theorem exists_getD_one {n : Nat} {r : Vec} (hlen : r.length = n) (h : r ≠ zeroVec n) :
    ∃ j, j < n ∧ r.getD j GF2.zero = GF2.one := by
  have hz : ¬ ∀ j, r.getD j GF2.zero = GF2.zero := by
    intro hz
    exact h (by rw [eq_zeroVec_of_forall_getD_zero hz, hlen])
  rcases Classical.not_forall.mp hz with ⟨j, hj⟩
  rcases GF2.eq_zero_or_one (r.getD j GF2.zero) with h0 | h1
  · exact absurd h0 hj
  · refine ⟨j, ?_, h1⟩
    have hlt : j < r.length := by
      rcases hsome : r[j]? with _ | x
      · rw [List.getD_eq_getElem?_getD, hsome] at h1
        exact absurd h1 GF2.zero_ne_one
      · exact List.getElem?_eq_some_iff.mp hsome |>.1
    omega

/-- **A pairwise disjoint-support family is linearly independent.** -/
theorem linearIndependent_of_pairwiseDisjoint {n : Nat} {S : Fam}
    (hlen : AllLen S n) (hnd : S.Nodup)
    (hdisj : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → DisjointSupport r s)
    (hnz : ∀ r ∈ S, r ≠ zeroVec n) : LinearIndependent n S := by
  refine ⟨hlen, fun T hT => ?_⟩
  constructor
  · intro hsum
    cases T with
    | nil => rfl
    | cons r0 T' =>
        exfalso
        have hr0 : r0 ∈ S := hT.subset (by simp)
        have hndT : (r0 :: T').Nodup := hT.nodup hnd
        have hlenT : AllLen (r0 :: T') n := AllLen_sublist hlen hT
        obtain ⟨j, hj, hjr0⟩ := exists_getD_one (hlenT r0 (by simp)) (hnz r0 hr0)
        have hget := getD_sumRows hlenT hj
        rw [hsum, getD_zeroVec hj] at hget
        have hmap : ((r0 :: T').map (fun r => r.getD j GF2.zero))
            = ((r0 :: T').map (fun r => if r ∈ [r0] then GF2.one else GF2.zero)) := by
          apply List.map_congr_left
          intro r hr
          by_cases h : r = r0
          · subst h
            rw [if_pos (by simp), hjr0]
          · rw [if_neg (by simp [h])]
            exact hdisj r0 hr0 r (hT.subset hr) (fun hh => h hh.symm) j hjr0
        rw [hmap, xorList_map_ite_mem hndT (singleton_sublist (by simp)) (fun _ => GF2.one)]
          at hget
        have hone : xorList ([r0].map (fun _ => GF2.one)) = GF2.one := by
          rw [List.map_cons, List.map_nil, xorList_cons, xorList_nil, GF2.add_zero]
        rw [hone] at hget
        exact GF2.zero_ne_one hget
  · intro h
    rw [h]
    exact sumRows_nil n

/-- **The span dimension of a duplicate-free family of nonzero rows with
pairwise disjoint supports is its length**: such a family is independent and
already maximal. -/
theorem spanDim_eq_length_of_pairwiseDisjoint {n : Nat} {S : Fam}
    (hlen : AllLen S n) (hnd : S.Nodup)
    (hdisj : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → DisjointSupport r s)
    (hnz : ∀ r ∈ S, r ≠ zeroVec n) : spanDim n S = S.length := by
  have hind := linearIndependent_of_pairwiseDisjoint hlen hnd hdisj hnz
  have hmax : MaximalIndependent n S S :=
    ⟨List.Sublist.refl S, hind, fun r hr => inSpan_of_mem hlen hr⟩
  exact (spanDim_eq_of_maximal hlen hmax).symm

/-- Duplicate-freeness in `spanDim_eq_length_of_pairwiseDisjoint` is needed:
two equal nonzero rows have span dimension one, not two. -/
theorem spanDim_pair_eq_one : spanDim 1 [[GF2.one], [GF2.one]] = 1 := by decide

/-- Nonzero is needed: the zero row has span dimension zero. -/
theorem spanDim_zeroVec_eq_zero : spanDim 2 [zeroVec 2] = 0 := by decide

/-- Disjointness is sufficient but not necessary: these two rows are independent
although they share the support coordinate `0`. -/
theorem spanDim_not_disjoint : spanDim 2 [[GF2.one, GF2.zero], [GF2.one, GF2.one]] = 2 := by
  decide

/-- A duplicate-free list filtered by membership in one of its sublists gives the
sublist back. -/
theorem filter_mem_eq_of_sublist {L T : Fam} (hL : L.Nodup) (hT : T.Sublist L) :
    L.filter (fun x => decide (x ∈ T)) = T := by
  induction L generalizing T with
  | nil =>
      have hT0 : T = [] := List.sublist_nil.mp hT
      subst hT0
      rfl
  | cons b L' ih =>
      have hbL' : b ∉ L' := (List.nodup_cons.mp hL).1
      have hL' : L'.Nodup := (List.nodup_cons.mp hL).2
      rcases List.sublist_cons_iff.mp hT with hT' | ⟨T', rfl, hT'⟩
      · have hbT : b ∉ T := fun hb => hbL' (hT'.subset hb)
        rw [List.filter_cons, ite_eq_right (by rw [decide_eq_false hbT]; simp)]
        exact ih hL' hT'
      · rw [List.filter_cons, ite_eq_left (by simp)]
        rw [show L'.filter (fun x => decide (x ∈ b :: T')) = L'.filter (fun x => decide (x ∈ T')) from by
          apply List.filter_congr
          intro x hx
          have hxb : x ≠ b := fun h => hbL' (h ▸ hx)
          exact decide_congr (by simp [hxb])]
        rw [ih hL' hT']

/-- The coefficient subfamily of a member of a span, chosen by search. -/
def coeffOf (n : Nat) (B : Fam) (m : Vec) : Fam :=
  ((sublists B).find? (fun U => sumRows n U == m)).getD []

/-- The chosen coefficient subfamily is a subfamily of the basis and sums to the vector. -/
theorem coeffOf_spec {n : Nat} {B : Fam} {m : Vec} (hm : InSpan n B m) :
    (coeffOf n B m).Sublist B ∧ sumRows n (coeffOf n B m) = m := by
  obtain ⟨-, U, hU, hsum⟩ := hm
  have hUmem : U ∈ sublists B := mem_sublists.mpr hU
  have hpred : (fun U => sumRows n U == m) U = true := beq_iff_eq.mpr hsum
  have hs : ((sublists B).find? (fun U => sumRows n U == m)).isSome :=
    List.find?_isSome.mpr ⟨U, hUmem, hpred⟩
  cases hf : (sublists B).find? (fun U => sumRows n U == m) with
  | none => rw [hf] at hs; exact absurd hs (by simp)
  | some V =>
      have hcV : coeffOf n B m = V := by
        rw [coeffOf, hf]
        rfl
      refine ⟨?_, ?_⟩
      · rw [hcV]
        exact mem_sublists.mp (List.mem_of_find?_eq_some hf)
      · rw [hcV]
        have hV := List.find?_some hf
        exact beq_iff_eq.mp hV

/-- The indicator of one basis member: which rows use it. -/
def indicator (n : Nat) (B M : Fam) (b : Vec) : Vec :=
  M.map (fun m => if b ∈ coeffOf n B m then GF2.one else GF2.zero)

/-- Every column of `M` lies in the span of the indicators of a basis of the row space. -/
theorem column_inSpan_indicator {M : Fam} {n : Nat} (hlen : AllLen M n) {j : Nat} (hj : j < n) :
    InSpan M.length ((basis n M).map (indicator n (basis n M) M)) (column M j) := by
  have hB : LinearIndependent n (basis n M) := basis_independent hlen
  have hBl : AllLen (basis n M) n := hB.1
  have hBnd : (basis n M).Nodup := linearIndependent_nodup hB
  have hmax : ∀ m ∈ M, InSpan n (basis n M) m := basis_maximal hlen
  have hC : AllLen ((basis n M).map (indicator n (basis n M) M)) M.length := by
    intro c hc
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
    exact List.length_map ..
  refine ⟨hC, ((basis n M).filter (fun b => b.getD j GF2.zero == GF2.one)).map
    (indicator n (basis n M) M), List.filter_sublist.map _, ?_⟩
  unfold indicator
  rw [sumRows_map_map (fun m b => if b ∈ coeffOf n (basis n M) m then GF2.one else GF2.zero)]
  rw [column]
  apply List.map_congr_left
  intro m hm
  obtain ⟨hcoefSub, hcoefSum⟩ := coeffOf_spec (n := n) (B := basis n M) (m := m) (hmax m hm)
  have hcoefLen : AllLen (coeffOf n (basis n M) m) n := AllLen_sublist hBl hcoefSub
  have hcoefNod : (coeffOf n (basis n M) m).Nodup := hcoefSub.nodup hBnd
  rw [xorList_filter_map]
  rw [show (fun x => if (x.getD j GF2.zero == GF2.one) then
        (if x ∈ coeffOf n (basis n M) m then GF2.one else GF2.zero) else GF2.zero)
      = (fun x => if x ∈ coeffOf n (basis n M) m then x.getD j GF2.zero else GF2.zero) from by
    funext b
    by_cases hbm : b ∈ coeffOf n (basis n M) m
    · rw [ite_eq_left hbm]
      rcases GF2.eq_zero_or_one (b.getD j GF2.zero) with hz | ho
      · rw [hz, ite_eq_left hbm]
        rfl
      · rw [ho, ite_eq_left hbm]
        rfl
    · rw [ite_eq_right hbm, ite_eq_right hbm]
      rcases GF2.eq_zero_or_one (b.getD j GF2.zero) with hz | ho
      · rw [hz]
        rfl
      · rw [ho]
        rfl]
  rw [xorList_map_ite_mem hBnd hcoefSub (fun b => b.getD j GF2.zero),
    ← getD_sumRows hcoefLen hj, hcoefSum]

/-- Column rank is at most row rank. -/
theorem spanDim_columns_le {M : Fam} {n : Nat} (hlen : AllLen M n) :
    spanDim M.length (columns M n) ≤ spanDim n M := by
  have hC : AllLen ((basis n M).map (indicator n (basis n M) M)) M.length := by
    intro c hc
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
    exact List.length_map ..
  have hcols : AllLen (columns M n) M.length := columns_allLen M n
  have h1 : spanDim M.length (columns M n)
      ≤ spanDim M.length ((basis n M).map (indicator n (basis n M) M)) := by
    refine spanDim_le_of_span_subset hcols hC (fun c hc => ?_)
    obtain ⟨j, hj, rfl⟩ := mem_columns.mp hc
    exact column_inSpan_indicator hlen hj
  have h2 : spanDim M.length ((basis n M).map (indicator n (basis n M) M)) ≤ spanDim n M := by
    have h := spanDim_le_length M.length ((basis n M).map (indicator n (basis n M) M))
    rw [List.length_map] at h
    exact h
  exact Nat.le_trans h1 h2

/-- **Row rank equals column rank.** -/
theorem spanDim_eq_spanDim_columns {M : Fam} {n : Nat} (hlen : AllLen M n) :
    spanDim n M = spanDim M.length (columns M n) := by
  refine Nat.le_antisymm ?_ (spanDim_columns_le hlen)
  have h2 := spanDim_columns_le (M := columns M n) (n := M.length) (columns_allLen M n)
  have hlen' : (columns M n).length = n := by rw [columns, List.length_map, List.length_range]
  rw [hlen', columns_columns hlen] at h2
  exact h2



