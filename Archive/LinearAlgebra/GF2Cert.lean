import Archive.LinearAlgebra.GF2Rank
/-!
# GF2Cert: kernel structure, contradiction certificate and bit cost

* `solves_coset`: the solution set of a system is a coset of the solution set of
  its homogeneous part (the kernel structure).
* `reduceAll`: the elimination run to the end. If the system is inconsistent the
  reached system contains the explicit contradiction `0 = 1`.
* `bitOpsSolve`: the structural search counted in *bit* operations, bounded by
  `O(m n²)` - the count is over coefficients, not over abstract field operations.
-/

namespace Archive.LinearAlgebra
open GF2

/-! ## Kernel structure -/

/-- The homogeneous system of `S`: the same rows with zero right-hand sides. -/
def homogenize (S : System) : System := S.map (fun e => (e.1, GF2.zero))

/-- The solution set of a system is a coset of the kernel: with a particular
solution `x0`, `x` is a solution iff `x + x0` solves the homogeneous system. -/
theorem solves_coset {S : System} {x x0 : Row} (hlen : AllRowsLen S x.length)
    (h0 : Solves S x0) (hxx0 : x.length = x0.length) :
    Solves S x ↔ Solves (homogenize S) (rowAdd x x0) := by
  constructor
  · intro h e he
    obtain ⟨⟨r, b⟩, hg, rfl⟩ := List.mem_map.mp he
    have hr : r.length = x.length := hlen (r, b) hg
    show dot r (rowAdd x x0) = GF2.zero
    rw [dot_add_second r x x0 hr (hr.trans hxx0), h (r, b) hg, h0 (r, b) hg, add_self]
  · intro h e he
    have hr : e.1.length = x.length := hlen e he
    have hsum : dot e.1 (rowAdd x x0) = GF2.zero := h (e.1, GF2.zero) (List.mem_map_of_mem he)
    rw [dot_add_second e.1 x x0 hr (hr.trans hxx0), h0 e he] at hsum
    have hc := add_add_self (dot e.1 x) e.2
    rw [hsum, GF2.zero_add] at hc
    exact hc.symm

/-! ## Contradiction certificate -/

/-- The elimination run to the end, used only to expose the contradiction. -/
def reduceAll : (n : Nat) → System → System
| 0, S => S
| n + 1, S =>
    match elimStep S with
    | none => reduceAll n (tails S)
    | some (_, others) => reduceAll n (tails others)

theorem reduceAll_rows_empty {n : Nat} {S : System} (hlen : AllRowsLen S n) :
    ∀ e ∈ reduceAll n S, e.1 = [] := by
  induction n generalizing S with
  | zero =>
      intro e he
      exact length_zero_eq_nil (hlen e he)
  | succ n ih =>
      rw [reduceAll]
      split
      · rename_i hnone
        exact ih (AllRowsLen_tails hlen)
      · rename_i p others hstep
        obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec hstep
        have hEc : elimCol S = p :: others := by rw [elimCol, hstep]
        have hS' : AllRowsLen (elimCol S) (n + 1) := AllRowsLen_elimCol hlen
        rw [hEc] at hS'
        exact ih (AllRowsLen_tails (fun e he => hS' e (List.mem_cons_of_mem _ he)))

/-- A nonzero right-hand side of a length-zero row is one. -/
theorem exists_rhs_one {S : System} (h : ¬ allRhsZero S = true) : ∃ e ∈ S, e.2 = GF2.one := by
  by_cases hc : ∃ e ∈ S, e.2 = GF2.one
  · exact hc
  · exact absurd (allRhsZero_eq_true.mpr (fun e he => by
      rcases GF2.eq_zero_or_one e.2 with hz | ho
      · exact hz
      · exact absurd ⟨e, he, ho⟩ hc)) h

theorem flatMap_extend_eq_nil (ts : List Row) :
    ts.flatMap (fun t => [GF2.zero :: t, GF2.one :: t]) = [] ↔ ts = [] := by
  rw [List.flatMap_eq_nil_iff]
  constructor
  · intro h
    cases ts with
    | nil => rfl
    | cons a t => exact absurd (h a (by simp)) (by simp)
  · intro h
    rw [h]
    simp

/-- The solution space is empty exactly when the elimination reaches a system
containing the explicit contradiction `0 = 1`. -/
theorem solveAll_eq_nil_iff_cert {n : Nat} {S : System} :
    solveAll n S = [] ↔ ∃ e ∈ reduceAll n S, e.2 = GF2.one := by
  induction n generalizing S with
  | zero =>
      rw [solveAll, reduceAll]
      by_cases hc : allRhsZero S
      · rw [if_pos hc]
        constructor
        · intro hf
          exact absurd hf (by simp)
        · rintro ⟨e, he, h1⟩
          have h0 : e.2 = GF2.zero := allRhsZero_eq_true.mp hc e he
          exact (GF2.zero_ne_one (h0.symm.trans h1)).elim
      · rw [if_neg hc]
        exact ⟨fun _ => exists_rhs_one hc, fun _ => rfl⟩
  | succ n ih =>
      rw [solveAll]
      split
      · rename_i hnone
        rw [flatMap_extend_eq_nil, ih, reduceAll, hnone]
      · rename_i p others hstep
        rw [List.map_eq_nil_iff, ih, reduceAll, hstep]

/-- Inconsistency certificate: when no assignment solves the system, the
elimination reaches a system containing `0 = 1`. -/
theorem inconsistent_certificate {n : Nat} {S : System} (hlen : AllRowsLen S n)
    (h : ∀ x, x.length = n → ¬ Solves S x) : ∃ e ∈ reduceAll n S, e.2 = GF2.one := by
  rw [← solveAll_eq_nil_iff_cert]
  by_cases hne : solveAll n S = []
  · exact hne
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    exact absurd ((solveAll_spec hlen).mp hx).2 (h x ((solveAll_spec hlen).mp hx).1)

/-- Conversely the certificate refutes every assignment. -/
theorem certificate_inconsistent {n : Nat} {S : System} (hlen : AllRowsLen S n)
    (h : ∃ e ∈ reduceAll n S, e.2 = GF2.one) : ∀ x, x.length = n → ¬ Solves S x := by
  rw [← solveAll_eq_nil_iff_cert] at h
  intro x hx hsol
  have hmem : x ∈ solveAll n S := (solveAll_spec hlen).mpr ⟨hx, hsol⟩
  rw [h] at hmem
  exact List.not_mem_nil hmem

/-! ## Bit cost -/

/-- Bit operations charged by one column step: a head test per row plus one XOR
pass over the pivot row for every remaining row. -/
def bitOpsStep (n m : Nat) : Nat := (n + 1) * (m + 1)

/-- The charge `bitOpsStep` is smaller than the work its own description
attributes to one column step (`m` head tests plus `m` XOR passes of `n + 1`
bits, i.e. `m * (n + 2)`) whenever there are more rows than remaining coordinates
plus one. So `bitOpsStep` is not, as defined, an upper bound on the described
operations; the `O(m n²)` theorem below bounds the definition, not the machine
work. -/
theorem bitOpsStep_lt_row_work {n m : Nat} (h : n + 1 < m) :
    bitOpsStep n m < m * (n + 2) := by
  unfold bitOpsStep
  have h1 : m * (n + 2) = m * (n + 1) + m := by rw [Nat.mul_succ]
  have h2 : (n + 1) * (m + 1) = m * (n + 1) + (n + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (n + 1) m]
  rw [h1, h2]
  omega

/-- Total bit operations of the structural search: one pass per column, each over
at most all rows. -/
def bitOpsSolve : (n : Nat) → System → Nat
| 0, S => S.length
| n + 1, S =>
    bitOpsStep n S.length +
    match elimStep S with
    | none => bitOpsSolve n (tails S)
    | some (_, others) => bitOpsSolve n (tails others)

theorem takePivot_some_length {S : System} {p : LinEq} {others : System}
    (h : takePivot S = some (p, others)) : S.length = others.length + 1 := by
  have hp := takePivot_some_perm h
  rw [hp.length_eq]
  rfl

/-- The pivot rank is also bounded by the number of rows, the second half of the
classical `rank ≤ min(m, n)` bound (`rank_le` is the first half). -/
theorem rank_le_length (n : Nat) (S : System) : rank n S ≤ S.length := by
  induction n generalizing S with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      rw [rank]
      split
      · rename_i hnone
        have hlen : (tails S).length = S.length := by simp [tails]
        exact hlen ▸ ih (tails S)
      · rename_i p others hstep
        obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec hstep
        have hlen : S.length = others.length + 1 := by
          rw [hmap, List.length_map]
          exact takePivot_some_length htake
        have hih := ih (tails others)
        rw [show (tails others).length = others.length by simp [tails]] at hih
        omega

/-- The elementary inequality behind the `O(m n²)` bound. -/
theorem arith_bound (n m : Nat) :
    (n + 1) * (m + 1) + (m + 1) * (n + 1) * (n + 1) ≤ (m + 1) * (n + 2) * (n + 2) := by
  calc (n + 1) * (m + 1) + (m + 1) * (n + 1) * (n + 1)
      = (m + 1) * ((n + 1) + (n + 1) * (n + 1)) := by
        rw [Nat.mul_comm (n + 1) (m + 1), Nat.mul_assoc, ← Nat.mul_add]
    _ ≤ (m + 1) * ((n + 2) * (n + 2)) := by
        apply Nat.mul_le_mul_left
        have h2 : (n + 1) + (n + 1) * (n + 1) = (n + 1) * (n + 2) := by
          have h3 : (n + 1) * (n + 2) = (n + 1) * (n + 1) + (n + 1) := by
            rw [show n + 2 = (n + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
          rw [h3, Nat.add_comm]
        rw [h2]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = (m + 1) * (n + 2) * (n + 2) := by rw [Nat.mul_assoc]

/-- The structural search costs at most `(m + 1) (n + 1)²` bit operations. -/
theorem bitOpsSolve_le (n : Nat) (S : System) :
    bitOpsSolve n S ≤ (S.length + 1) * (n + 1) * (n + 1) := by
  induction n generalizing S with
  | zero =>
      rw [bitOpsSolve]
      omega
  | succ n ih =>
      rw [bitOpsSolve]
      split
      · rename_i hnone
        have hlen : (tails S).length = S.length := by simp [tails]
        have hih := ih (tails S)
        rw [hlen] at hih
        rw [bitOpsStep]
        calc (n + 1) * (S.length + 1) + bitOpsSolve n (tails S)
            ≤ (n + 1) * (S.length + 1) + (S.length + 1) * (n + 1) * (n + 1) :=
              Nat.add_le_add_left hih _
          _ ≤ (S.length + 1) * (n + 2) * (n + 2) := arith_bound n S.length
      · rename_i p others hstep
        obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec hstep
        have hlen : others.length + 1 = S.length := by
          rw [hmap]
          simp
          exact (takePivot_some_length htake).symm
        have hih := ih (tails others)
        have htl : (tails others).length = others.length := by simp [tails]
        rw [htl] at hih
        rw [bitOpsStep]
        calc (n + 1) * (S.length + 1) + bitOpsSolve n (tails others)
            ≤ (n + 1) * (S.length + 1) + (others.length + 1) * (n + 1) * (n + 1) :=
              Nat.add_le_add_left hih _
          _ ≤ (n + 1) * (S.length + 1) + (S.length + 1) * (n + 1) * (n + 1) := by
              have hle : others.length + 1 ≤ S.length + 1 := by omega
              exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)) _
          _ ≤ (S.length + 1) * (n + 2) * (n + 2) := arith_bound n S.length

/-! ## Tagged elimination and certificate provenance

`reduceAll` discards where each reached row came from. The tagged run below
keeps, for every reached equation, the input equations that sum to it. The
invariant is that the sum of a tag is the reached row prefixed by one zero for
every coordinate the run has dropped, and the final contradiction row therefore
carries an explicit combination `0 = 1` - a `Certificate`.
-/

/-- A row of the tagged elimination: a reached equation together with the input
equations it came from. -/
abbrev TaggedSystem : Type := List (LinEq × System)

/-- The sum of the coefficient rows of a tag, over `N` coordinates. -/
def tagRowSum (N : Nat) (P : System) : Row := GF2Span.sumRows N (P.map (fun e => e.1))

/-- The sum of the right-hand sides of a tag. -/
def tagRhsSum (P : System) : GF2 := GF2Span.xorList (P.map (fun e => e.2))

/-! ### Prefix arithmetic for the dropped coordinates -/

theorem replicate_zero_succ (d : Nat) :
    List.replicate (d + 1) GF2.zero = GF2.zero :: List.replicate d GF2.zero := rfl

theorem replicate_zero_append_singleton (d : Nat) :
    List.replicate d GF2.zero ++ [GF2.zero] = List.replicate (d + 1) GF2.zero := by
  induction d with
  | zero => rfl
  | succ d ih =>
      show GF2.zero :: (List.replicate d GF2.zero ++ [GF2.zero])
        = GF2.zero :: List.replicate (d + 1) GF2.zero
      rw [ih]

theorem replicate_zero_append_cons (d : Nat) (r : Row) :
    List.replicate d GF2.zero ++ (GF2.zero :: r) = List.replicate (d + 1) GF2.zero ++ r := by
  rw [show GF2.zero :: r = [GF2.zero] ++ r from rfl, ← List.append_assoc,
    replicate_zero_append_singleton]

theorem rowAdd_replicate_zero (d : Nat) (r s : Row) :
    GF2Span.rowAdd (List.replicate d GF2.zero ++ r) (List.replicate d GF2.zero ++ s)
      = List.replicate d GF2.zero ++ GF2Span.rowAdd r s := by
  induction d with
  | zero => rfl
  | succ d ih =>
      show GF2.zero :: GF2Span.rowAdd (List.replicate d GF2.zero ++ r)
          (List.replicate d GF2.zero ++ s)
        = GF2.zero :: (List.replicate d GF2.zero ++ GF2Span.rowAdd r s)
      rw [ih]

theorem xorList_append (L1 L2 : List GF2) :
    GF2Span.xorList (L1 ++ L2) = GF2.add (GF2Span.xorList L1) (GF2Span.xorList L2) := by
  induction L1 with
  | nil => rw [List.nil_append, GF2Span.xorList_nil, GF2.zero_add]
  | cons a t ih =>
      rw [List.cons_append, GF2Span.xorList_cons, ih, GF2Span.xorList_cons, GF2.add_assoc]

theorem tagRowSum_append {N : Nat} {P Q : System} (hP : AllRowsLen P N) (hQ : AllRowsLen Q N) :
    tagRowSum N (P ++ Q) = GF2Span.rowAdd (tagRowSum N P) (tagRowSum N Q) := by
  unfold tagRowSum
  rw [List.map_append, GF2Span.sumRows_append (GF2Span.AllLen_map_fst hP) (GF2Span.AllLen_map_fst hQ)]

theorem tagRhsSum_append (P Q : System) :
    tagRhsSum (P ++ Q) = GF2.add (tagRhsSum P) (tagRhsSum Q) := by
  unfold tagRhsSum
  rw [List.map_append, xorList_append]

theorem AllRowsLen_of_mem {S P : System} {N : Nat} (hlen : AllRowsLen S N)
    (h : ∀ e ∈ P, e ∈ S) : AllRowsLen P N := fun e he => hlen e (h e he)

/-! ### The tagged run -/

/-- Drop the leading coordinate of a reached equation; the tag is untouched. -/
def tagTail (t : LinEq × System) : LinEq × System := ((t.1.1.tail, t.1.2), t.2)

/-- Add the pivot into `g` when `g` starts with a one, recording that the tag of
`g` now also uses the tag of the pivot. -/
def taggedAgainst (p g : LinEq × System) : LinEq × System :=
  if g.1.1.head? = some GF2.one then (eqAdd g.1 p.1, g.2 ++ p.2) else g

/-- The first tagged equation whose leading coefficient is one, with the rest. -/
def takePivotTagged : TaggedSystem → Option ((LinEq × System) × TaggedSystem)
  | [] => none
  | e :: rest =>
      if e.1.1.head? = some GF2.one then some (e, rest)
      else match takePivotTagged rest with
           | none => none
           | some (p, others) => some (p, e :: others)

/-- One tagged column step. -/
def elimStepTagged (T : TaggedSystem) : Option ((LinEq × System) × TaggedSystem) :=
  match takePivotTagged T with
  | none => none
  | some (p, others) => some (p, others.map (taggedAgainst p))

/-- The tagged elimination run to the end, with the same branch structure as
`reduceAll`. -/
def reduceAllTagged : (n : Nat) → TaggedSystem → TaggedSystem
  | 0, T => T
  | n + 1, T =>
      match elimStepTagged T with
      | none => reduceAllTagged n (T.map tagTail)
      | some (_, others) => reduceAllTagged n (others.map tagTail)

/-! ### The tagged run projects onto the untagged one -/

theorem takePivotTagged_project (T : TaggedSystem) :
    (takePivotTagged T).map (fun q : (LinEq × System) × TaggedSystem =>
        (q.1.1, q.2.map (fun t => t.1)))
      = takePivot (T.map (fun t => t.1)) := by
  induction T with
  | nil => rfl
  | cons e rest ih =>
      rw [takePivotTagged, List.map_cons, takePivot]
      by_cases hhead : e.1.1.head? = some GF2.one
      · rw [if_pos hhead, if_pos hhead]
        rfl
      · rw [if_neg hhead, if_neg hhead]
        cases h : takePivotTagged rest with
        | none =>
            have ih' : takePivot (rest.map (fun t => t.1)) = none := by
              have hh := ih
              rw [h] at hh
              simpa using hh.symm
            rw [ih']
            rfl
        | some q =>
            obtain ⟨p, others⟩ := q
            have ih' : takePivot (rest.map (fun t => t.1))
                = some (p.1, others.map (fun t => t.1)) := by
              have hh := ih
              rw [h] at hh
              simpa using hh.symm
            rw [ih']
            rfl

theorem map_fst_taggedAgainst (p : LinEq × System) (L : TaggedSystem) :
    (L.map (taggedAgainst p)).map (fun t => t.1) = (L.map (fun t => t.1)).map (elimAgainst p.1) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro t _
  show (taggedAgainst p t).1 = elimAgainst p.1 t.1
  unfold taggedAgainst elimAgainst
  by_cases hhead : t.1.1.head? = some GF2.one
  · rw [if_pos hhead, if_pos hhead]
  · rw [if_neg hhead, if_neg hhead]

theorem elimStepTagged_project (T : TaggedSystem) :
    (elimStepTagged T).map (fun q : (LinEq × System) × TaggedSystem =>
        (q.1.1, q.2.map (fun t => t.1)))
      = elimStep (T.map (fun t => t.1)) := by
  unfold elimStepTagged elimStep
  split
  · rename_i h
    have h' : takePivot (T.map (fun t => t.1)) = none := by
      have hh := takePivotTagged_project T
      rw [h] at hh
      simpa using hh.symm
    simp [h']
  · rename_i p others h
    have h' : takePivot (T.map (fun t => t.1)) = some (p.1, others.map (fun t => t.1)) := by
      have hh := takePivotTagged_project T
      rw [h] at hh
      simpa using hh.symm
    rw [h']
    show some (p.1, (others.map (taggedAgainst p)).map (fun t => t.1))
      = some (p.1, (others.map (fun t => t.1)).map (elimAgainst p.1))
    rw [map_fst_taggedAgainst]

theorem map_tagTail (T : TaggedSystem) :
    (T.map tagTail).map (fun t => t.1) = (T.map (fun t => t.1)).map (fun e => (e.1.tail, e.2)) := by
  rw [List.map_map, List.map_map]
  rfl

theorem reduceAllTagged_project (n : Nat) (T : TaggedSystem) :
    (reduceAllTagged n T).map (fun t => t.1) = reduceAll n (T.map (fun t => t.1)) := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
      rw [reduceAllTagged, reduceAll]
      split
      · rename_i h
        have h' : elimStep (T.map (fun t => t.1)) = none := by
          have hh := elimStepTagged_project T
          rw [h] at hh
          simpa using hh.symm
        rw [h']
        rw [ih (T.map tagTail), map_tagTail]
        rfl
      · rename_i p others h
        have h' : elimStep (T.map (fun t => t.1)) = some (p.1, others.map (fun t => t.1)) := by
          have hh := elimStepTagged_project T
          rw [h] at hh
          simpa using hh.symm
        rw [h']
        rw [ih (others.map tagTail), map_tagTail]
        rfl

/-! ### The invariant of the tagged run

One tagged row `(e, P)` at a stage with `n` remaining coordinates and `d` dropped
ones satisfies: `e` has `n` coefficients, every equation of `P` is an input
equation, the coefficient rows of `P` sum to `e`'s row prefixed by `d` zeros, and
the right-hand sides of `P` sum to `e`'s right-hand side. -/

/-- The invariant of one tagged row. -/
def TaggedRowInv (S : System) (N d n : Nat) (t : LinEq × System) : Prop :=
  t.1.1.length = n ∧ (∀ e ∈ t.2, e ∈ S) ∧
    tagRowSum N t.2 = List.replicate d GF2.zero ++ t.1.1 ∧
    tagRhsSum t.2 = t.1.2

/-- Every row of a tagged system satisfies the row invariant. -/
def TaggedInv (S : System) (N d n : Nat) (T : TaggedSystem) : Prop :=
  ∀ t ∈ T, TaggedRowInv S N d n t

theorem takePivotTagged_some_head {T : TaggedSystem} {p : LinEq × System} {others : TaggedSystem}
    (h : takePivotTagged T = some (p, others)) : p.1.1.head? = some GF2.one := by
  induction T generalizing p others with
  | nil => simp [takePivotTagged] at h
  | cons e rest ih =>
      rw [takePivotTagged] at h
      split at h
      · rename_i hhead
        obtain ⟨rfl, rfl⟩ := h
        exact hhead
      · split at h
        · exact absurd h (by simp)
        · rename_i p' others' hsome
          have hh : p'.1.1.head? = some GF2.one := ih hsome
          obtain ⟨rfl, rfl⟩ := h
          exact hh

theorem takePivotTagged_some_perm {T : TaggedSystem} {p : LinEq × System} {others : TaggedSystem}
    (h : takePivotTagged T = some (p, others)) : T.Perm (p :: others) := by
  induction T generalizing p others with
  | nil => simp [takePivotTagged] at h
  | cons e rest ih =>
      rw [takePivotTagged] at h
      split at h
      · obtain ⟨rfl, rfl⟩ := h
        exact List.Perm.refl _
      · split at h
        · exact absurd h (by simp)
        · rename_i p' others' hsome
          have hp : rest.Perm (p' :: others') := ih hsome
          obtain ⟨rfl, rfl⟩ := h
          exact (List.Perm.cons e hp).trans (List.Perm.swap p e others')

theorem takePivotTagged_eq_none_of_elimStepTagged_none {T : TaggedSystem}
    (h : elimStepTagged T = none) : takePivotTagged T = none := by
  unfold elimStepTagged at h
  split at h
  · assumption
  · exact absurd h (by simp)

theorem elimStepTagged_some_spec {T : TaggedSystem} {p : LinEq × System} {others : TaggedSystem}
    (h : elimStepTagged T = some (p, others)) :
    p.1.1.head? = some GF2.one ∧
      ∃ others0, takePivotTagged T = some (p, others0) ∧
        others = others0.map (taggedAgainst p) := by
  unfold elimStepTagged at h
  split at h
  · exact absurd h (by simp)
  · rename_i p0 others0 hsome
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨takePivotTagged_some_head hsome, others0, hsome, rfl⟩

/-- Adding the pivot to a row keeps the row invariant: the tags concatenate, the
rows add and the right-hand sides add. -/
theorem taggedAgainst_inv {S : System} {N d n : Nat} {p t : LinEq × System}
    (hlen : AllRowsLen S N) (hp : TaggedRowInv S N d (n + 1) p)
    (ht : TaggedRowInv S N d (n + 1) t) :
    TaggedRowInv S N d (n + 1) (taggedAgainst p t) := by
  obtain ⟨hpl, hps, hpsum, hprhs⟩ := hp
  obtain ⟨htl, hts, htsum, htrhs⟩ := ht
  unfold taggedAgainst
  by_cases hhead : t.1.1.head? = some GF2.one
  · rw [if_pos hhead]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (rowAdd t.1.1 p.1.1).length = n + 1
      rw [rowAdd_length (htl.trans hpl.symm), htl]
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact hts e h
      · exact hps e h
    · show tagRowSum N (t.2 ++ p.2) = List.replicate d GF2.zero ++ rowAdd t.1.1 p.1.1
      rw [tagRowSum_append (AllRowsLen_of_mem hlen hts) (AllRowsLen_of_mem hlen hps),
        htsum, hpsum, rowAdd_replicate_zero]
      rfl
    · show tagRhsSum (t.2 ++ p.2) = GF2.add t.1.2 p.1.2
      rw [tagRhsSum_append, htrhs, hprhs]
  · rw [if_neg hhead]
    exact ⟨htl, hts, htsum, htrhs⟩

theorem fst_taggedAgainst (p g : LinEq × System) :
    (taggedAgainst p g).1 = elimAgainst p.1 g.1 := by
  unfold taggedAgainst elimAgainst
  by_cases hhead : g.1.1.head? = some GF2.one
  · rw [if_pos hhead, if_pos hhead]
  · rw [if_neg hhead, if_neg hhead]

/-- Mapping the pivot into every row keeps the invariant. -/
theorem taggedInv_map_against {S : System} {N d n : Nat} {T : TaggedSystem} {p : LinEq × System}
    (hlen : AllRowsLen S N) (h : TaggedInv S N d (n + 1) T)
    (hp : TaggedRowInv S N d (n + 1) p) :
    TaggedInv S N d (n + 1) (T.map (taggedAgainst p)) := by
  intro t' ht'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
  exact taggedAgainst_inv hlen hp (h t ht)

/-- Dropping the leading coordinate keeps the invariant, with one more zero in the
prefix: the head that is dropped is zero because no row starts with a one. -/
theorem taggedInv_map_tail {S : System} {N d n : Nat} {T : TaggedSystem}
    (h : TaggedInv S N d (n + 1) T) (hno : ∀ t ∈ T, t.1.1.head? ≠ some GF2.one) :
    TaggedInv S N (d + 1) n (T.map tagTail) := by
  intro t' ht'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
  obtain ⟨htl, hts, htsum, htrhs⟩ := h t ht
  have hrow : t.1.1 = GF2.zero :: t.1.1.tail := by
    cases hr : t.1.1 with
    | nil =>
        rw [hr] at htl
        exact absurd htl (by simp only [List.length_nil]; omega)
    | cons a tail =>
        have ha : a ≠ GF2.one := by
          intro hc
          exact hno t ht (by rw [hr, hc]; rfl)
        rcases GF2.eq_zero_or_one a with hz | ho
        · rw [hz, List.tail_cons]
        · exact absurd ho ha
  have htl' : t.1.1.tail.length = n := by
    have hh := htl
    rw [hrow] at hh
    simpa using hh
  refine ⟨htl', hts, ?_, htrhs⟩
  show tagRowSum N t.2 = List.replicate (d + 1) GF2.zero ++ t.1.1.tail
  have hh := htsum
  rw [hrow, replicate_zero_append_cons] at hh
  exact hh

/-- The tagged run preserves the invariant, and every dropped coordinate
contributes one zero to the prefix. -/
theorem taggedInv_reduceAllTagged {S : System} {N : Nat} (hlen : AllRowsLen S N)
    (n : Nat) (T : TaggedSystem) (d : Nat) (h : TaggedInv S N d n T) :
    TaggedInv S N (d + n) 0 (reduceAllTagged n T) := by
  induction n generalizing T d with
  | zero => exact h
  | succ n ih =>
      rw [reduceAllTagged]
      split
      · rename_i hnone
        have htake : takePivotTagged T = none := takePivotTagged_eq_none_of_elimStepTagged_none hnone
        have hproj : takePivot (T.map (fun t => t.1)) = none := by
          have hh := takePivotTagged_project T
          rw [htake] at hh
          exact hh.symm
        have hno : ∀ t ∈ T, t.1.1.head? ≠ some GF2.one := by
          intro t ht hc
          exact takePivot_none_head hproj t.1 (List.mem_map_of_mem ht) hc
        have h' : TaggedInv S N (d + 1) n (T.map tagTail) := taggedInv_map_tail h hno
        have hh := ih (T.map tagTail) (d + 1) h'
        rwa [show d + 1 + n = d + (n + 1) by omega] at hh
      · rename_i p others hstep
        obtain ⟨hhead, others0, htake, hmap⟩ := elimStepTagged_some_spec hstep
        have hperm := takePivotTagged_some_perm htake
        have hpT : p ∈ T := hperm.mem_iff.mpr (List.mem_cons_self ..)
        have ho0 : ∀ u ∈ others0, u ∈ T := fun u hu =>
          hperm.mem_iff.mpr (List.mem_cons_of_mem _ hu)
        have hsub : TaggedInv S N d (n + 1) others0 := fun u hu => h u (ho0 u hu)
        have hmapinv : TaggedInv S N d (n + 1) (others0.map (taggedAgainst p)) :=
          taggedInv_map_against hlen hsub (h p hpT)
        have hno : ∀ t ∈ others0.map (taggedAgainst p), t.1.1.head? ≠ some GF2.one := by
          intro t ht hc
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          have hX : ∀ e ∈ (others0.map (fun t => t.1)).map (elimAgainst p.1),
              e.1.head? ≠ some GF2.one := elimCol_noHeadOne_others hhead
          have hmem : elimAgainst p.1 u.1 ∈ (others0.map (fun t => t.1)).map (elimAgainst p.1) :=
            List.mem_map_of_mem (List.mem_map_of_mem hu)
          exact hX _ hmem (by rwa [fst_taggedAgainst] at hc)
        have h' : TaggedInv S N (d + 1) n (others.map tagTail) := by
          rw [hmap]
          exact taggedInv_map_tail hmapinv hno
        have hh := ih (others.map tagTail) (d + 1) h'
        rwa [show d + 1 + n = d + (n + 1) by omega] at hh

/-- At the start every input equation is tagged by itself. -/
theorem taggedInv_initial {S : System} {N : Nat} (hlen : AllRowsLen S N) :
    TaggedInv S N 0 N (S.map (fun e => (e, [e]))) := by
  intro t ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  refine ⟨hlen e he, ?_, ?_, ?_⟩
  · intro f hf
    rw [List.mem_singleton] at hf
    rwa [hf]
  · show tagRowSum N [e] = List.replicate 0 GF2.zero ++ e.1
    rw [tagRowSum, List.map_cons, List.map_nil,
      GF2Span.sumRows_singleton (by rw [hlen e he]; exact Nat.le_refl N)]
    rfl
  · show tagRhsSum [e] = e.2
    rw [tagRhsSum, List.map_cons, List.map_nil, GF2Span.xorList_cons, GF2Span.xorList_nil,
      GF2.add_zero]

/-! ### The certificate -/

/-- A traceable inconsistency certificate: a list of input equations whose rows
sum to the zero row and whose right-hand sides sum to one. `sum_row` and `sum_rhs`
are the two sums, and the last two fields state that the combination is `0 = 1`. -/
structure Certificate (S : System) (n : Nat) where
  /-- The input equations used by the combination. -/
  coeffs : System
  /-- The sum of their coefficient rows. -/
  sum_row : Row
  /-- The sum of their right-hand sides. -/
  sum_rhs : GF2
  /-- The combination only uses equations of the system. -/
  coeffs_subset : ∀ e ∈ coeffs, e ∈ S
  /-- `sum_row` is the coefficient sum of `coeffs`. -/
  sum_row_def : sum_row = tagRowSum n coeffs
  /-- `sum_rhs` is the right-hand-side sum of `coeffs`. -/
  sum_rhs_def : sum_rhs = tagRhsSum coeffs
  /-- The coefficient sum vanishes. -/
  sum_row_eq : sum_row = List.replicate n GF2.zero
  /-- The right-hand-side sum is one. -/
  sum_rhs_eq : sum_rhs = GF2.one

/-- A contradiction row of a finished tagged run is a certificate. -/
def taggedInv_certificate_row {S : System} {N : Nat} {T : TaggedSystem} {t : LinEq × System}
    (h : TaggedInv S N N 0 T) (ht : t ∈ T) (hone : t.1.2 = GF2.one) : Certificate S N :=
  let ⟨htl, hts, htsum, htrhs⟩ := h t ht
  have hrow : t.1.1 = [] := length_zero_eq_nil htl
  ⟨t.2, tagRowSum N t.2, tagRhsSum t.2, hts, rfl, rfl,
    by rw [htsum, hrow, List.append_nil], by rw [htrhs, hone]⟩

/-- The first tagged row with right-hand side one. -/
def firstOne : TaggedSystem → Option (LinEq × System)
  | [] => none
  | t :: rest => if t.1.2 = GF2.one then some t else firstOne rest

theorem firstOne_mem {T : TaggedSystem} {t : LinEq × System} (h : firstOne T = some t) : t ∈ T := by
  induction T with
  | nil => simp [firstOne] at h
  | cons u rest ih =>
      rw [firstOne] at h
      split at h
      · rename_i hone
        rw [Option.some.injEq] at h
        rw [h]
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

theorem firstOne_rhs {T : TaggedSystem} {t : LinEq × System} (h : firstOne T = some t) :
    t.1.2 = GF2.one := by
  induction T with
  | nil => simp [firstOne] at h
  | cons u rest ih =>
      rw [firstOne] at h
      split at h
      · rename_i hone
        rw [Option.some.injEq] at h
        rw [← h]
        exact hone
      · exact ih h

theorem firstOne_none {T : TaggedSystem} (h : firstOne T = none) :
    ∀ t ∈ T, t.1.2 ≠ GF2.one := by
  induction T with
  | nil => intro t ht; cases ht
  | cons u rest ih =>
      rw [firstOne] at h
      split at h
      · exact absurd h (by simp)
      · rename_i hone
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hone
        · exact ih h t ht'

/-- The singleton tagging projects back to the system. -/
theorem map_singleton_tag (S : System) :
    (S.map (fun e => (e, [e]))).map (fun t => t.1) = S := by
  induction S with
  | nil => rfl
  | cons e rest ih => simp [ih]

/-- **The inconsistency certificate as traceable data.** If no
assignment solves the system, the tagged elimination ends at an explicit
combination of input equations that sums to `0 = 1`. The certificate is
computed from the tagged run, so this is data, not a bare existential. -/
def inconsistent_certificate_data {n : Nat} {S : System} (hlen : AllRowsLen S n)
    (h : ∀ x, x.length = n → ¬ Solves S x) : Certificate S n :=
  let T := reduceAllTagged n (S.map (fun e => (e, [e])))
  match hfirst : firstOne T with
  | some t =>
      taggedInv_certificate_row (by
        have hinv0 : TaggedInv S n 0 n (S.map (fun e => (e, [e]))) := taggedInv_initial hlen
        have hinv := taggedInv_reduceAllTagged hlen n (S.map (fun e => (e, [e]))) 0 hinv0
        rwa [Nat.zero_add] at hinv) (firstOne_mem hfirst) (firstOne_rhs hfirst)
  | none =>
      False.elim (by
        have hnone := firstOne_none hfirst
        obtain ⟨e, he, hone⟩ := inconsistent_certificate hlen h
        have hproj := reduceAllTagged_project n (S.map (fun e => (e, [e])))
        have hmap : (S.map (fun e => (e, [e]))).map (fun t => t.1) = S := map_singleton_tag S
        rw [hmap] at hproj
        have he' : e ∈ T.map (fun t => t.1) := by
          rw [hproj]
          exact he
        obtain ⟨t, ht, hte⟩ := List.mem_map.mp he'
        exact hnone t ht (by rw [hte]; exact hone))

/-! ## Faithful bit cost

`bitOpsStep` charges `(n + 1) (m + 1)` for a column step whose described work is
`m` head tests plus `m` XOR passes over `n + 1` bits, i.e. `m (n + 2)`. The charge
below is that faithful count. The `O(m n²)` bound is reproved for it, so the
bound no longer depends on an under-count.

This is still an arithmetic model: it counts the described bit operations of one
column pass, not the allocation, pointer or pattern-match work of `findWitness`.
No operational semantics is defined here, so `bitOpsSolve_le` and
`bitOpsSolveFaithful_le` are bounds on counts, never on running time.
-/

/-- Bit operations charged by one column step, following the operations the step
performs: one head test per row (`m`) plus one XOR pass over the `n + 1`
remaining coefficients of the pivot row for every row (`m * (n + 1)`). -/
def bitOpsStepFaithful (n m : Nat) : Nat := m * (n + 2)

/-- The faithful charge is the described work: `m` head tests plus `m` XOR
passes of `n + 1` bits. -/
theorem bitOpsStepFaithful_eq (n m : Nat) :
    bitOpsStepFaithful n m = m + m * (n + 1) := by
  unfold bitOpsStepFaithful
  rw [show n + 2 = (n + 1) + 1 by omega, Nat.mul_succ, Nat.add_comm]

/-- The old charge is at most the faithful one exactly when rows outnumber
coordinates plus one: this is the exact threshold of the under-count proved in
`bitOpsStep_lt_row_work`. -/
theorem bitOpsStep_le_faithful_iff {n m : Nat} :
    bitOpsStep n m ≤ bitOpsStepFaithful n m ↔ n + 1 ≤ m := by
  have h1 : bitOpsStep n m = m * (n + 1) + (n + 1) := by
    unfold bitOpsStep
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (n + 1) m]
  have h2 : bitOpsStepFaithful n m = m * (n + 1) + m := by
    unfold bitOpsStepFaithful
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.mul_succ]
  rw [h1, h2]
  generalize m * (n + 1) = k
  constructor <;> intro hh <;> omega

/-- Total bit operations of the structural search, charged faithfully. -/
def bitOpsSolveFaithful : (n : Nat) → System → Nat
  | 0, S => S.length
  | n + 1, S =>
      bitOpsStepFaithful n S.length +
      match elimStep S with
      | none => bitOpsSolveFaithful n (tails S)
      | some (_, others) => bitOpsSolveFaithful n (tails others)

/-- The elementary inequality behind the faithful `O(m n²)` bound. -/
theorem arith_bound_faithful (n m : Nat) :
    m * (n + 2) + (m + 1) * (n + 1) * (n + 1) ≤ (m + 1) * (n + 2) * (n + 2) := by
  have h1 : m * (n + 2) ≤ (m + 1) * (n + 2) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (n + 2) + (n + 1) * (n + 1) ≤ (n + 2) * (n + 2) := by
    have hh : (n + 1) * (n + 1) ≤ (n + 2) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    calc (n + 2) + (n + 1) * (n + 1)
        ≤ (n + 2) + (n + 2) * (n + 1) := Nat.add_le_add_left hh _
      _ = (n + 2) * (n + 2) := by rw [Nat.add_comm, ← Nat.mul_succ]
  calc m * (n + 2) + (m + 1) * (n + 1) * (n + 1)
      = m * (n + 2) + (m + 1) * ((n + 1) * (n + 1)) := by rw [Nat.mul_assoc]
    _ ≤ (m + 1) * (n + 2) + (m + 1) * ((n + 1) * (n + 1)) := Nat.add_le_add_right h1 _
    _ = (m + 1) * ((n + 2) + (n + 1) * (n + 1)) := by rw [← Nat.mul_add]
    _ ≤ (m + 1) * ((n + 2) * (n + 2)) := Nat.mul_le_mul_left _ h2
    _ = (m + 1) * (n + 2) * (n + 2) := by rw [Nat.mul_assoc]

/-- **The faithful charge still yields `O(m n²)`.** -/
theorem bitOpsSolveFaithful_le (n : Nat) (S : System) :
    bitOpsSolveFaithful n S ≤ (S.length + 1) * (n + 1) * (n + 1) := by
  induction n generalizing S with
  | zero =>
      rw [bitOpsSolveFaithful]
      omega
  | succ n ih =>
      rw [bitOpsSolveFaithful]
      split
      · rename_i hnone
        have hlen : (tails S).length = S.length := by simp [tails]
        have hih := ih (tails S)
        rw [hlen] at hih
        rw [bitOpsStepFaithful]
        calc S.length * (n + 2) + bitOpsSolveFaithful n (tails S)
            ≤ S.length * (n + 2) + (S.length + 1) * (n + 1) * (n + 1) :=
              Nat.add_le_add_left hih _
          _ ≤ (S.length + 1) * (n + 2) * (n + 2) := arith_bound_faithful n S.length
      · rename_i p others hstep
        obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec hstep
        have hlen : others.length + 1 = S.length := by
          rw [hmap]
          simp
          exact (takePivot_some_length htake).symm
        have hih := ih (tails others)
        have htl : (tails others).length = others.length := by simp [tails]
        rw [htl] at hih
        rw [bitOpsStepFaithful]
        calc S.length * (n + 2) + bitOpsSolveFaithful n (tails others)
            ≤ S.length * (n + 2) + (others.length + 1) * (n + 1) * (n + 1) :=
              Nat.add_le_add_left hih _
          _ ≤ S.length * (n + 2) + (S.length + 1) * (n + 1) * (n + 1) := by
              have hle : (others.length + 1) * (n + 1) * (n + 1)
                  ≤ (S.length + 1) * (n + 1) * (n + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
              exact Nat.add_le_add_left hle _
          _ ≤ (S.length + 1) * (n + 2) * (n + 2) := arith_bound_faithful n S.length

/-! ## A certificate refutes every solution

A `Certificate S n` is a combination of input equations whose coefficient rows sum
to the zero row of length `n` and whose right-hand sides sum to one. The dot
product is linear in the row, so an assignment of length `n` that solved the
system would make the same combination evaluate to both `0` and `1`.

Linearity is proved for rows of length at least `n`. That is not an extra
restriction: a row sum is truncated to its shortest row, and the certificate's own
`sum_row_eq` says the sum is the zero row of length `n`, so every row it uses
already has length at least `n`. -/

/-- The dot product of the zero row with any assignment vanishes. -/
theorem dot_zeroVec (n : Nat) (x : Row) : dot (GF2Span.zeroVec n) x = GF2.zero := by
  induction x generalizing n with
  | nil =>
      cases n with
      | zero => rfl
      | succ k =>
          rw [GF2Span.zeroVec_succ]
          rfl
  | cons a t ih =>
      cases n with
      | zero => rfl
      | succ k =>
          rw [GF2Span.zeroVec_succ, dot_zero_cons]
          exact ih k

/-- Truncating a row to `k` coordinates is invisible to an assignment of length at
most `k`: `dot` only reads the first `x.length` entries. -/
theorem dot_take_left (r x : Row) {k : Nat} (hk : x.length ≤ k) :
    dot (r.take k) x = dot r x := by
  induction r generalizing x k with
  | nil => cases k <;> rfl
  | cons a rs ih =>
      cases x with
      | nil => cases k <;> rfl
      | cons b xs =>
          cases k with
          | zero => exact absurd hk (by simp)
          | succ k' =>
              rw [List.take_succ_cons, dot_cons, dot_cons]
              rw [ih xs (by simpa using hk)]

/-- The dot product is additive in the row as soon as the assignment is no longer
than the row. -/
theorem dot_rowAdd_of_le {r s x : Row} (hr : x.length ≤ r.length) (hs : s.length = x.length) :
    dot (GF2Span.rowAdd r s) x = GF2.add (dot r x) (dot s x) := by
  induction r generalizing s x with
  | nil =>
      have hx : x = [] := length_zero_eq_nil (Nat.eq_zero_of_le_zero hr)
      subst hx
      cases s <;> rfl
  | cons a rs ih =>
      cases s with
      | nil =>
          have hx : x = [] := length_zero_eq_nil hs.symm
          subst hx
          rfl
      | cons b ss =>
          cases x with
          | nil => rfl
          | cons c xs =>
              simp only [List.length_cons, Nat.succ.injEq] at hs
              have hr' : xs.length ≤ rs.length := by
                simp only [List.length_cons] at hr
                omega
              show GF2.add (GF2.mul (GF2.add a b) c) (dot (GF2Span.rowAdd rs ss) xs)
                = GF2.add (GF2.add (GF2.mul a c) (dot rs xs))
                    (GF2.add (GF2.mul b c) (dot ss xs))
              rw [ih hr' hs, GF2.right_distrib, add_swap_mid]

/-- A sum of rows all of length at least `n` has length exactly `n`. -/
theorem sumRows_length_of_le {L : GF2Span.Fam} {n : Nat} (h : ∀ r ∈ L, n ≤ r.length) :
    (GF2Span.sumRows n L).length = n := by
  induction L with
  | nil => exact GF2Span.zeroVec_length n
  | cons r rs ih =>
      have hr : n ≤ r.length := h r (by simp)
      have hrs : ∀ u ∈ rs, n ≤ u.length := fun u hu => h u (by simp [hu])
      show (GF2Span.rowAdd r (GF2Span.sumRows n rs)).length = n
      rw [GF2Span.rowAdd, List.length_zipWith, ih hrs, Nat.min_eq_right hr]

/-- A row sum is never longer than `n`. -/
theorem sumRows_length_le (n : Nat) (L : GF2Span.Fam) : (GF2Span.sumRows n L).length ≤ n := by
  induction L with
  | nil => exact Nat.le_of_eq (GF2Span.zeroVec_length n)
  | cons r rs ih =>
      show (GF2Span.rowAdd r (GF2Span.sumRows n rs)).length ≤ n
      rw [GF2Span.rowAdd, List.length_zipWith]
      exact Nat.le_trans (Nat.min_le_right r.length (GF2Span.sumRows n rs).length) ih

/-- If a row sum has length `n`, every row it sums has length at least `n`: the
sum is truncated to the shortest row. -/
theorem le_left_of_min_eq {a b n : Nat} (h : min a b = n) : n ≤ a := by
  rw [← h]; exact Nat.min_le_left a b

theorem le_right_of_min_eq {a b n : Nat} (h : min a b = n) : n ≤ b := by
  rw [← h]; exact Nat.min_le_right a b

theorem le_length_of_sumRows_length_eq {L : GF2Span.Fam} {n : Nat}
    (h : (GF2Span.sumRows n L).length = n) : ∀ r ∈ L, n ≤ r.length := by
  induction L with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
      have hmin : min r.length (GF2Span.sumRows n rs).length = n := by
        have hh := h
        rwa [GF2Span.sumRows_cons, GF2Span.rowAdd, List.length_zipWith] at hh
      have hr : n ≤ r.length := by
        rw [← hmin]
        exact Nat.min_le_left _ _
      have hs : (GF2Span.sumRows n rs).length = n :=
        Nat.le_antisymm (sumRows_length_le n rs) (le_right_of_min_eq hmin)
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hr
      · exact ih hs u hu'

/-- The dot product is linear over a row sum of rows of length at least `n`. -/
theorem dot_sumRows_of_le {L : GF2Span.Fam} {n : Nat} {x : Row}
    (hlen : ∀ r ∈ L, n ≤ r.length) (hx : x.length = n) :
    dot (GF2Span.sumRows n L) x = GF2Span.xorList (L.map (fun r => dot r x)) := by
  induction L with
  | nil =>
      rw [GF2Span.sumRows_nil, List.map_nil, GF2Span.xorList_nil]
      exact dot_zeroVec n x
  | cons r rs ih =>
      have hr : n ≤ r.length := hlen r (by simp)
      have hrs : ∀ u ∈ rs, n ≤ u.length := fun u hu => hlen u (by simp [hu])
      rw [GF2Span.sumRows_cons, List.map_cons, GF2Span.xorList_cons]
      rw [dot_rowAdd_of_le (x := x) (by rw [hx]; exact hr)
        (by rw [sumRows_length_of_le hrs, hx])]
      rw [ih hrs]

/-- The dot product of a certificate's row sum with a solution equals the
certificate's right-hand side sum. -/
theorem certificate_dot {S : System} {n : Nat} (C : Certificate S n) {x : Row}
    (hx : x.length = n) (hxs : Solves S x) :
    dot C.sum_row x = C.sum_rhs := by
  have hlen_sum : (tagRowSum n C.coeffs).length = n := by
    rw [← C.sum_row_def, C.sum_row_eq]
    exact GF2Span.zeroVec_length n
  have hlen : ∀ r ∈ C.coeffs.map (fun e => e.1), n ≤ r.length :=
    le_length_of_sumRows_length_eq hlen_sum
  have hdot := dot_sumRows_of_le (L := C.coeffs.map (fun e => e.1)) hlen hx
  rw [C.sum_row_def, C.sum_rhs_def]
  show dot (GF2Span.sumRows n (C.coeffs.map (fun e => e.1))) x
      = GF2Span.xorList (C.coeffs.map (fun e => e.2))
  have hmap : (C.coeffs.map (fun e => e.1)).map (fun r => dot r x)
      = C.coeffs.map (fun e => e.2) := by
    rw [List.map_map]
    exact List.map_congr_left (fun e he => hxs e (C.coeffs_subset e he))
  rw [hdot, hmap]

/-- **The bridge theorem.** A certificate refutes every assignment of the right
length that solves the system: the combination would be both `0` and `1`. -/
theorem certificate_sound {S : System} {n : Nat} (C : Certificate S n) {x : Row}
    (hx : x.length = n) (hxs : Solves S x) : False := by
  have hdot := certificate_dot C hx hxs
  have hzero : dot C.sum_row x = GF2.zero := by
    rw [C.sum_row_eq]
    exact dot_zeroVec n x
  rw [hzero, C.sum_rhs_eq] at hdot
  exact GF2.zero_ne_one hdot

/-- A certificate refutes every assignment of the right length. -/
theorem certificate_not_solves {S : System} {n : Nat} (C : Certificate S n) {x : Row}
    (hx : x.length = n) : ¬ Solves S x :=
  fun hxs => certificate_sound C hx hxs

/-! ## Three concrete systems -/

/-- A solvable system: one equation, `x₀ = 1`. -/
def certSolvableSystem : System := [([GF2.one], GF2.one)]

theorem certSolvableSystem_solution : Solves certSolvableSystem [GF2.one] := by
  intro e he
  rcases (by simpa [certSolvableSystem] using he) with rfl
  rfl

/-- No contradiction certificate exists for a solvable system. -/
theorem certSolvableSystem_no_certificate : ¬ Nonempty (Certificate certSolvableSystem 1) := by
  rintro ⟨c⟩
  exact certificate_not_solves c (x := [GF2.one]) rfl certSolvableSystem_solution

/-- A consistent system with a repeated equation. -/
def certDuplicateSystem : System := [([GF2.one], GF2.one), ([GF2.one], GF2.one)]

theorem certDuplicateSystem_solution : Solves certDuplicateSystem [GF2.one] := by
  intro e he
  rcases (by simpa [certDuplicateSystem] using he) with rfl | rfl <;> rfl

/-- Repeating an equation does not create a contradiction certificate. -/
theorem certDuplicateSystem_no_certificate : ¬ Nonempty (Certificate certDuplicateSystem 1) := by
  rintro ⟨c⟩
  exact certificate_not_solves c (x := [GF2.one]) rfl certDuplicateSystem_solution

/-- An inconsistent system: `x₀ = 0` and `x₀ = 1`. -/
def certInconsistentSystem : System := [([GF2.one], GF2.zero), ([GF2.one], GF2.one)]

theorem certInconsistentSystem_rows : AllRowsLen certInconsistentSystem 1 := by
  intro e he
  rcases (by simpa [certInconsistentSystem] using he) with rfl | rfl <;> rfl

theorem certInconsistentSystem_no_solution :
    ∀ x, x.length = 1 → ¬ Solves certInconsistentSystem x := by
  intro x _ hsol
  have h1 : dot [GF2.one] x = GF2.zero :=
    hsol ([GF2.one], GF2.zero) (by simp [certInconsistentSystem])
  have h2 : dot [GF2.one] x = GF2.one :=
    hsol ([GF2.one], GF2.one) (by simp [certInconsistentSystem])
  exact GF2.zero_ne_one (h1.symm.trans h2)

/-- The certificate the tagged elimination computes for the inconsistent system. -/
def certInconsistentCertificate : Certificate certInconsistentSystem 1 :=
  inconsistent_certificate_data certInconsistentSystem_rows certInconsistentSystem_no_solution

/-- The computed certificate's coefficient sum is the zero row (checked by
evaluation, not by quoting the structure field). -/
theorem certInconsistentCertificate_sum_row :
    certInconsistentCertificate.sum_row = List.replicate 1 GF2.zero := rfl

/-- The computed certificate's right-hand side sum is one (checked by
evaluation). -/
theorem certInconsistentCertificate_sum_rhs :
    certInconsistentCertificate.sum_rhs = GF2.one := rfl

/-- The generated certificate, fed to the bridge theorem, refutes the system. -/
theorem certInconsistentSystem_refuted :
    ¬ ∃ x : Row, x.length = 1 ∧ Solves certInconsistentSystem x := by
  rintro ⟨x, hx, hxs⟩
  exact certificate_not_solves certInconsistentCertificate hx hxs

end Archive.LinearAlgebra