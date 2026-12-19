import Archive.LinearAlgebra.GF2Cert
/-!
# GF2CertOps: an operational semantics for the solver's bit operations

`GF2Cert` proves the faithful charge `bitOpsSolveFaithful_le`, but the charge is
a number, not the cost of a run: there is no machine, no step relation and no
theorem relating `bitOpsSolveFaithful` to what the code does. This file supplies
one, for the structural search that `bitOpsSolveFaithful` follows.

## The machine

One column step of the solver is three loops, each mirrored by an inductive
relation whose cost index counts elementary bit operations:

* `XorRun g p g' k`: `k` single-bit XORs turn the coefficient row `g` into `g'`
  using the pivot row `p`. It follows `GF2Span.rowAdd` (`List.zipWith GF2.add`)
  bit by bit and stops when either row is exhausted, exactly like `zipWith`.
* `ElimRun p S out k`: the pass `S.map (elimAgainst p)`. Every row costs one
  head test, and a row whose head is one costs one `XorRun` over the pivot row.
* `ScanRun skipped rest res k`: the pivot scan `takePivot`. Every row examined
  costs one head test; the rows already examined are carried along so that the
  result is the pivot together with *all* the other rows in their original order.
* `ColRun S res k`: one column step, scan then elimination, ending in
  `elimStep S`.
* `SolveRun n S k`: the whole search, one `ColRun` per remaining coordinate,
  following `elimStep` exactly like `bitOpsSolveFaithful`.

## What is proved

* `colRun_spec`, `solveRun_spec`: a run of `k` elementary bit operations
  computes exactly `elimStep S` (resp. the search) and `k` is exactly
  `colCost N S` (resp. `opsSolve n S`).
* `colCost_le_charge`: `colCost N S ≤ bitOpsStepFaithful (N - 1) S.length`.
* `opsSolve_le_bitOpsSolveFaithful`: the whole run is dominated by the faithful
  charge, hence by `O(m n²)` through `bitOpsSolveFaithful_le`.

## What is not proved, and why

* `steps = charge` is **false**, not merely unproved: the charge budgets one XOR
  pass for every row, but only rows *after* the pivot can have head one (rows
  before it have head zero), and the pivot scan's head tests trade off against
  them. `charge_not_tight` exhibits a system whose run is strictly cheaper.
* `charge ≤ steps` is false too, for the same example, so the two counts are
  equal in neither direction; the charge is a strict upper bound in general.
* The right-hand-side XOR `GF2.add e.2 p.2` performed by `eqAdd` is one further
  bit operation per pivoted row. It is a state change of the machine but not
  part of its cost index, because the charge model of `GF2Cert` counts
  coefficient bit operations only (`bitOpsStepFaithful`'s own description is
  "`m` head tests plus `m` XOR passes of `n + 1` bits"). `rhsXor_exceeds_charge`
  proves that charging it as well breaks the bound once rows outnumber
  coordinates: the remaining gap is not a proof obligation but a mismatch
  between the charge model and the code.

-- NOT PROVED: `steps = charge`. Refuted by `charge_not_tight` (the charge is
strictly larger), so no proof can exist.
-- NOT PROVED: `charge ≤ steps`. Refuted by the same example.
-- NOT PROVED: the charge dominates the machine once the right-hand-side XOR is
charged. Refuted by `rhsXor_exceeds_charge`.
-/

namespace Archive.LinearAlgebra
open GF2

/-! ## The bit-XOR pass

`GF2Span.rowAdd r s` is `List.zipWith GF2.add r s`. The relation below performs the
same recursion one bit at a time; `xorRun_spec` says its cost is the number of
bits actually consumed. -/

/-- `XorRun g p g' k`: exactly `k` single-bit XORs of the pivot row `p` into the
row `g` produce `g'`. One step consumes one bit of each row, and the pass stops
when either row is exhausted, exactly like `List.zipWith`. -/
inductive XorRun : Row → Row → Row → Nat → Prop where
  /-- The row is exhausted. -/
  | nil (p : Row) : XorRun [] p [] 0
  /-- One bit XOR, then the rest. -/
  | cons (a b : GF2) {g p g' : Row} {k : Nat} :
      XorRun g p g' k → XorRun (a :: g) (b :: p) (GF2.add a b :: g') (k + 1)
  /-- The pivot row is exhausted: the pass stops, as `zipWith` does. -/
  | consRight (a : GF2) {g : Row} : XorRun (a :: g) [] [] 0

/-- A bit-XOR pass computes the row sum and costs one operation per consumed bit. -/
theorem xorRun_spec {g p g' : Row} {k : Nat} (h : XorRun g p g' k) :
    g' = GF2Span.rowAdd g p ∧ k = min g.length p.length := by
  induction h with
  | nil p => exact ⟨rfl, by show 0 = min 0 p.length; exact Nat.zero_min p.length⟩
  | cons a b _ ih =>
      obtain ⟨hg, hk⟩ := ih
      refine ⟨?_, ?_⟩
      · rw [hg]
        rfl
      · rw [hk, List.length_cons, List.length_cons]
        omega
  | consRight a => exact ⟨rfl, by show 0 = min (g.length + 1) 0; exact (Nat.min_zero _).symm⟩

/-- Every row pair admits the bit-XOR pass, with the cost `zipWith` really pays. -/
theorem xorRun_total (g p : Row) :
    XorRun g p (GF2Span.rowAdd g p) (min g.length p.length) := by
  induction g generalizing p with
  | nil => exact XorRun.nil p
  | cons a g ih =>
      cases p with
      | nil => exact XorRun.consRight a
      | cons b t =>
          have h := XorRun.cons a b (ih t)
          have hmin : min (a :: g).length (b :: t).length = min g.length t.length + 1 := by
            rw [List.length_cons, List.length_cons]
            omega
          rw [hmin]
          exact h

/-! ## Rows with a one head

The XOR pass is only performed on rows whose leading coefficient is one, so the
cost of a column step is stated with the number of such rows. -/

/-- Number of rows whose leading coefficient is one: the rows on which the
column step performs an XOR pass. -/
def countHeadOne : System → Nat
  | [] => 0
  | e :: S => (if e.1.head? = some GF2.one then 1 else 0) + countHeadOne S

/-- A row with head one contributes one to the count. -/
theorem countHeadOne_cons_of_head_one {e : LinEq} {S : System}
    (h : e.1.head? = some GF2.one) : countHeadOne (e :: S) = 1 + countHeadOne S := by
  rw [countHeadOne, ite_eq_left h]

/-- A row with head not one contributes nothing to the count. -/
theorem countHeadOne_cons_of_head_ne {e : LinEq} {S : System}
    (h : e.1.head? ≠ some GF2.one) : countHeadOne (e :: S) = countHeadOne S := by
  rw [countHeadOne, ite_eq_right h, Nat.zero_add]

theorem countHeadOne_le_length (S : System) : countHeadOne S ≤ S.length := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons e S ih =>
      by_cases h : e.1.head? = some GF2.one
      · rw [countHeadOne_cons_of_head_one h, List.length_cons]
        omega
      · rw [countHeadOne_cons_of_head_ne h, List.length_cons]
        omega

theorem countHeadOne_append (S T : System) :
    countHeadOne (S ++ T) = countHeadOne S + countHeadOne T := by
  induction S with
  | nil => rw [List.nil_append, countHeadOne, Nat.zero_add]
  | cons e S ih =>
      rw [List.cons_append]
      by_cases h : e.1.head? = some GF2.one
      · rw [countHeadOne_cons_of_head_one h, countHeadOne_cons_of_head_one h, ih,
          Nat.add_assoc]
      · rw [countHeadOne_cons_of_head_ne h, countHeadOne_cons_of_head_ne h, ih]

theorem countHeadOne_eq_zero {S : System} (h : NoHeadOne S) : countHeadOne S = 0 := by
  induction S with
  | nil => rfl
  | cons e S ih =>
      have he : e.1.head? ≠ some GF2.one := h e (List.mem_cons_self ..)
      have hS : NoHeadOne S := fun g hg => h g (List.mem_cons_of_mem _ hg)
      rw [countHeadOne_cons_of_head_ne he, ih hS]

/-! ## The elimination pass

`elimAgainst p e` tests the head of `e` and, when it is one, replaces `e` by
`eqAdd e p`. The relation performs exactly that, with one head test per row and
one bit-XOR pass per pivoted row. -/

/-- The row operation of the pass, in the two cases of the head test. -/
theorem elimAgainst_of_head_eq {p e : LinEq} (h : e.1.head? = some GF2.one) :
    elimAgainst p e = (GF2Span.rowAdd e.1 p.1, GF2.add e.2 p.2) := by
  unfold elimAgainst
  rw [ite_eq_left h]
  rfl

/-- The row operation of the pass when the head is not one: the row is kept. -/
theorem elimAgainst_of_head_ne {p e : LinEq} (h : e.1.head? ≠ some GF2.one) :
    elimAgainst p e = e := by
  unfold elimAgainst
  rw [ite_eq_right h]

/-- `ElimRun p S out k`: the elimination pass `S.map (elimAgainst p)` on `S`,
performed in exactly `k` elementary bit operations: one head test per row plus,
for every row whose head is one, one `XorRun` over the pivot row. The
right-hand side is updated as `eqAdd` does; that one-bit XOR is a state change
but is not part of `k` (see the module header). -/
inductive ElimRun (p : LinEq) : System → System → Nat → Prop where
  /-- No rows left. -/
  | nil : ElimRun p [] [] 0
  /-- A row whose head is not one: one head test, the row is kept. -/
  | skip (e : LinEq) (S out : System) (k : Nat) (h : e.1.head? ≠ some GF2.one) :
      ElimRun p S out k → ElimRun p (e :: S) (e :: out) (1 + k)
  /-- A row whose head is one: one head test, one bit-XOR pass, then the rest. -/
  | xor (e : LinEq) (S out : System) (k j : Nat) (e' : Row)
      (h : e.1.head? = some GF2.one) (hx : XorRun e.1 p.1 e' j) :
      ElimRun p S out k → ElimRun p (e :: S) ((e', GF2.add e.2 p.2) :: out) (1 + j + k)

/-- An elimination pass computes `S.map (elimAgainst p)`, and its cost is one
head test per row plus one `N`-bit XOR pass per row with head one. -/
theorem elimRun_spec {N : Nat} {p : LinEq} {S out : System} {k : Nat}
    (hp : p.1.length = N) (hlen : AllRowsLen S N) (h : ElimRun p S out k) :
    out = S.map (elimAgainst p) ∧ k = S.length + N * countHeadOne S := by
  revert hlen
  induction h with
  | nil =>
      intro _
      refine ⟨rfl, ?_⟩
      show 0 = 0 + N * 0
      rw [Nat.mul_zero, Nat.add_zero]
  | skip e S' out' k' hhead hrest ih =>
      intro hlen
      have hS : AllRowsLen S' N := fun g hg => hlen g (List.mem_cons_of_mem _ hg)
      obtain ⟨hout, hk⟩ := ih hS
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, elimAgainst_of_head_ne hhead, hout]
      · rw [hk, countHeadOne_cons_of_head_ne hhead, List.length_cons]
        omega
  | xor e S' out' k' j e' hhead hx hrest ih =>
      intro hlen
      have he : e.1.length = N := hlen e (List.mem_cons_self ..)
      have hS : AllRowsLen S' N := fun g hg => hlen g (List.mem_cons_of_mem _ hg)
      obtain ⟨hout, hk⟩ := ih hS
      obtain ⟨hx', hj⟩ := xorRun_spec hx
      have hjN : j = N := by rw [hj, he, hp, Nat.min_self]
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, elimAgainst_of_head_eq hhead, hx', hout]
      · rw [hk, hjN, countHeadOne_cons_of_head_one hhead, List.length_cons]
        have hmul : N * (1 + countHeadOne S') = N + N * countHeadOne S' := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [hmul]
        omega

/-- The elimination pass is always available, at the cost counted above. -/
theorem elimRun_total {N : Nat} {p : LinEq} (hp : p.1.length = N) (S : System)
    (hlen : AllRowsLen S N) :
    ElimRun p S (S.map (elimAgainst p)) (S.length + N * countHeadOne S) := by
  induction S with
  | nil => exact ElimRun.nil
  | cons e S ih =>
      have he : e.1.length = N := hlen e (List.mem_cons_self ..)
      have hS : AllRowsLen S N := fun g hg => hlen g (List.mem_cons_of_mem _ hg)
      by_cases hhead : e.1.head? = some GF2.one
      · have hx : XorRun e.1 p.1 (GF2Span.rowAdd e.1 p.1) N := by
          have h := xorRun_total e.1 p.1
          have hmin : min e.1.length p.1.length = N := by rw [he, hp, Nat.min_self]
          rwa [hmin] at h
        have hstep : ElimRun p (e :: S)
            ((GF2Span.rowAdd e.1 p.1, GF2.add e.2 p.2) :: S.map (elimAgainst p))
            (1 + N + (S.length + N * countHeadOne S)) :=
          ElimRun.xor e S _ _ _ _ hhead hx (ih hS)
        have hmap : (e :: S).map (elimAgainst p)
            = (GF2Span.rowAdd e.1 p.1, GF2.add e.2 p.2) :: S.map (elimAgainst p) := by
          rw [List.map_cons, elimAgainst_of_head_eq hhead]
        have hc : countHeadOne (e :: S) = 1 + countHeadOne S :=
          countHeadOne_cons_of_head_one hhead
        rw [hmap, hc]
        have hcost : (e :: S).length + N * (1 + countHeadOne S)
            = 1 + N + (S.length + N * countHeadOne S) := by
          rw [List.length_cons, Nat.mul_add, Nat.mul_one]
          omega
        rw [hcost]
        exact hstep
      · have hstep : ElimRun p (e :: S) (e :: S.map (elimAgainst p))
            (1 + (S.length + N * countHeadOne S)) :=
          ElimRun.skip e S _ _ hhead (ih hS)
        have hmap : (e :: S).map (elimAgainst p) = e :: S.map (elimAgainst p) := by
          rw [List.map_cons, elimAgainst_of_head_ne hhead]
        have hc : countHeadOne (e :: S) = countHeadOne S :=
          countHeadOne_cons_of_head_ne hhead
        rw [hmap, hc]
        have hcost : (e :: S).length + N * countHeadOne S
            = 1 + (S.length + N * countHeadOne S) := by
          rw [List.length_cons]
          omega
        rw [hcost]
        exact hstep

/-! ## The pivot scan

`takePivot` walks the rows until it finds one whose head is one; the others keep
their order. The scan below carries the already-tested prefix, so its result is
exactly `takePivot`'s, and it costs one head test per row examined. -/

/-- Head tests performed by `takePivot` on a system: one per row examined. -/
def scanCost : System → Nat
  | [] => 0
  | e :: rest => 1 + if e.1.head? = some GF2.one then 0 else scanCost rest

theorem scanCost_cons_of_head_one {e : LinEq} {rest : System}
    (h : e.1.head? = some GF2.one) : scanCost (e :: rest) = 1 := by
  rw [scanCost, ite_eq_left h, Nat.add_zero]

theorem scanCost_cons_of_head_ne {e : LinEq} {rest : System}
    (h : e.1.head? ≠ some GF2.one) : scanCost (e :: rest) = 1 + scanCost rest := by
  rw [scanCost, ite_eq_right h]

/-- A scan that reaches the end tests every row. -/
theorem scanCost_eq_length_of_takePivot_none {S : System} (h : takePivot S = none) :
    scanCost S = S.length := by
  induction S with
  | nil => rfl
  | cons e rest ih =>
      rw [takePivot] at h
      split at h
      · exact absurd h (by simp)
      · rename_i hhead
        have hrest : takePivot rest = none := by
          cases ht : takePivot rest with
          | none => rfl
          | some q => rw [ht] at h; exact absurd h (by simp)
        rw [scanCost_cons_of_head_ne hhead, ih hrest, List.length_cons]
        omega

/-- A system with no one head has no pivot. -/
theorem takePivot_eq_none_of_noHeadOne {S : System} (h : NoHeadOne S) : takePivot S = none := by
  induction S with
  | nil => rfl
  | cons e rest ih =>
      have he : e.1.head? ≠ some GF2.one := h e (List.mem_cons_self ..)
      have hrest : NoHeadOne rest := fun g hg => h g (List.mem_cons_of_mem _ hg)
      rw [takePivot, ite_eq_right he, ih hrest]

/-- The pivot scan on a prefix with no one head skips the prefix unchanged. -/
theorem takePivot_append_of_noHeadOne {skipped rest : System} (h : NoHeadOne skipped) :
    takePivot (skipped ++ rest)
      = (takePivot rest).map (fun q : LinEq × System => (q.1, skipped ++ q.2)) := by
  induction skipped with
  | nil => simp
  | cons e t ih =>
      have he : e.1.head? ≠ some GF2.one := h e (List.mem_cons_self ..)
      have ht : NoHeadOne t := fun g hg => h g (List.mem_cons_of_mem _ hg)
      rw [List.cons_append, takePivot, ite_eq_right he, ih ht]
      cases takePivot rest with
      | none => rfl
      | some q =>
          obtain ⟨p, o⟩ := q
          rfl

/-- The pivot scan of a row with head one stops immediately. -/
theorem takePivot_cons_of_head_one {e : LinEq} {rest : System}
    (h : e.1.head? = some GF2.one) : takePivot (e :: rest) = some (e, rest) := by
  rw [takePivot, ite_eq_left h]

/-- The pivot scan of a row with head not one continues on the tail and puts the
row back in front of the other rows. -/
theorem takePivot_cons_of_head_ne {e : LinEq} {rest : System}
    (h : e.1.head? ≠ some GF2.one) :
    takePivot (e :: rest) = (takePivot rest).map (fun q : LinEq × System => (q.1, e :: q.2)) := by
  rw [takePivot, ite_eq_right h]
  cases takePivot rest with
  | none => rfl
  | some q =>
      obtain ⟨p, o⟩ := q
      rfl

/-- `ScanRun skipped rest res k`: looking for a pivot in `rest` performs exactly
`k` head tests and returns `res`; `skipped` is the prefix already tested (in
order) and found not to start with one. -/
inductive ScanRun : System → System → Option (LinEq × System) → Nat → Prop where
  /-- The rows are exhausted without a pivot. -/
  | done (skipped : System) : ScanRun skipped [] none 0
  /-- The first row with head one is the pivot; the others keep their order. -/
  | found (skipped : System) (e : LinEq) (rest : System) (h : e.1.head? = some GF2.one) :
      ScanRun skipped (e :: rest) (some (e, skipped ++ rest)) 1
  /-- A row whose head is not one: one head test, the row joins the skipped prefix. -/
  | skip (skipped : System) (e : LinEq) (rest : System) (res : Option (LinEq × System))
      (k : Nat) (h : e.1.head? ≠ some GF2.one) :
      ScanRun (skipped ++ [e]) rest res k → ScanRun skipped (e :: rest) res (1 + k)

/-- A scan computes `takePivot` on the concatenation, at cost `scanCost`. -/
theorem scanRun_spec {skipped rest : System} {res : Option (LinEq × System)} {k : Nat}
    (hskip : NoHeadOne skipped) (h : ScanRun skipped rest res k) :
    takePivot (skipped ++ rest) = res ∧ k = scanCost rest := by
  induction h with
  | done skipped =>
      refine ⟨?_, rfl⟩
      rw [List.append_nil]
      exact takePivot_eq_none_of_noHeadOne hskip
  | found skipped e rest hhead =>
      refine ⟨?_, ?_⟩
      · rw [takePivot_append_of_noHeadOne hskip, takePivot_cons_of_head_one hhead]
        rfl
      · rw [scanCost_cons_of_head_one hhead]
  | skip skipped e rest res k hhead hrest ih =>
      have hskip' : NoHeadOne (skipped ++ [e]) := by
        intro g hg
        rcases List.mem_append.mp hg with hg' | hg'
        · exact hskip g hg'
        · rw [List.mem_singleton] at hg'
          rw [hg']
          exact hhead
      obtain ⟨hres, hk⟩ := ih hskip'
      refine ⟨?_, ?_⟩
      · rw [show skipped ++ (e :: rest) = (skipped ++ [e]) ++ rest from
          (List.append_assoc skipped [e] rest).symm]
        exact hres
      · rw [hk, scanCost_cons_of_head_ne hhead]

/-- The scan is always available, at cost `scanCost`. -/
theorem scanRun_total (rest : System) :
    ∀ skipped : System,
      ScanRun skipped rest ((takePivot rest).map (fun q : LinEq × System => (q.1, skipped ++ q.2)))
        (scanCost rest) := by
  induction rest with
  | nil => intro skipped; exact ScanRun.done skipped
  | cons e rest ih =>
      intro skipped
      by_cases hhead : e.1.head? = some GF2.one
      · rw [takePivot_cons_of_head_one hhead, scanCost_cons_of_head_one hhead]
        exact ScanRun.found skipped e rest hhead
      · rw [takePivot_cons_of_head_ne hhead, scanCost_cons_of_head_ne hhead]
        have hmap : ((takePivot rest).map (fun q : LinEq × System => (q.1, e :: q.2))).map
              (fun q : LinEq × System => (q.1, skipped ++ q.2))
            = (takePivot rest).map
              (fun q : LinEq × System => (q.1, (skipped ++ [e]) ++ q.2)) := by
          cases takePivot rest with
          | none => rfl
          | some q =>
              obtain ⟨p, o⟩ := q
              show (some (p, skipped ++ (e :: o)) : Option (LinEq × System))
                = some (p, (skipped ++ [e]) ++ o)
              rw [List.append_assoc]
              rfl
        rw [hmap]
        exact ScanRun.skip skipped e rest _ _ hhead (ih (skipped ++ [e]))

/-! ## One column step

`elimStep S` is `takePivot` followed by the elimination pass. The cost is the
sum, and the run ends in `elimStep S`. -/

/-- Bit operations of one column step: the head tests of the pivot scan plus,
for every remaining row, one head test and, when its head is one, one XOR pass
over the `N` coefficients of the pivot row. -/
def colCost (N : Nat) (S : System) : Nat :=
  match takePivot S with
  | none => scanCost S
  | some (_, others) => scanCost S + (others.length + N * countHeadOne others)

/-- Right-hand-side XORs of one column step: `eqAdd` adds the pivot's right-hand
side into every pivoted row, one bit each. They are state changes of the machine
but not part of `colCost`, matching the charge model, which counts coefficient
bit operations only. -/
def colRhsCost (S : System) : Nat :=
  match takePivot S with
  | none => 0
  | some (_, others) => countHeadOne others

theorem colCost_of_takePivot_none {N : Nat} {S : System} (h : takePivot S = none) :
    colCost N S = scanCost S := by
  unfold colCost
  rw [h]

theorem colCost_of_takePivot_some {N : Nat} {S : System} {p : LinEq} {others : System}
    (h : takePivot S = some (p, others)) :
    colCost N S = scanCost S + (others.length + N * countHeadOne others) := by
  unfold colCost
  rw [h]

/-- `ColRun S res k`: one column step on `S` in exactly `k` elementary bit
operations, ending in `res` (which `colRun_spec` identifies with `elimStep S`). -/
inductive ColRun (S : System) : Option (LinEq × System) → Nat → Prop where
  /-- No pivot: only the scan runs. -/
  | none (k : Nat) (hs : ScanRun [] S none k) : ColRun S none k
  /-- A pivot: the scan, then the elimination pass. -/
  | some (p : LinEq) (others out : System) (k1 k2 : Nat)
      (hs : ScanRun [] S (some (p, others)) k1) (he : ElimRun p others out k2) :
      ColRun S (some (p, out)) (k1 + k2)

/-- A column run performs exactly `elimStep` and costs exactly `colCost`. -/
theorem colRun_spec {N : Nat} {S : System} {res : Option (LinEq × System)} {k : Nat}
    (hlen : AllRowsLen S N) (h : ColRun S res k) :
    res = elimStep S ∧ k = colCost N S := by
  induction h with
  | none k hs =>
      obtain ⟨htake, hk⟩ := scanRun_spec (fun e he => by cases he) hs
      rw [List.nil_append] at htake
      have helim : elimStep S = none := by rw [elimStep, htake]
      refine ⟨by rw [helim], ?_⟩
      rw [hk, colCost_of_takePivot_none htake]
  | some p others out k1 k2 hs he =>
      obtain ⟨htake, hk1⟩ := scanRun_spec (fun e he => by cases he) hs
      rw [List.nil_append] at htake
      have hperm := takePivot_some_perm htake
      have hS' : AllRowsLen (p :: others) N := GF2Span.AllRowsLen_of_perm hperm hlen
      have hp : p.1.length = N := hS' p (List.mem_cons_self ..)
      have ho : AllRowsLen others N := fun g hg => hS' g (List.mem_cons_of_mem _ hg)
      obtain ⟨hout, hk2⟩ := elimRun_spec hp ho he
      have helim : elimStep S = some (p, others.map (elimAgainst p)) := by rw [elimStep, htake]
      refine ⟨?_, ?_⟩
      · rw [helim, hout]
      · rw [hk1, hk2, colCost_of_takePivot_some htake]

/-- The column step is always available, at cost `colCost`. -/
theorem colRun_total {N : Nat} {S : System} (hlen : AllRowsLen S N) :
    ColRun S (elimStep S) (colCost N S) := by
  cases h : takePivot S with
  | none =>
      have hscan := scanRun_total S []
      rw [h] at hscan
      have helim : elimStep S = none := by rw [elimStep, h]
      rw [helim, colCost_of_takePivot_none h]
      exact ColRun.none _ hscan
  | some q =>
      obtain ⟨p, others⟩ := q
      have hscan := scanRun_total S []
      rw [h] at hscan
      have hperm := takePivot_some_perm h
      have hS' : AllRowsLen (p :: others) N := GF2Span.AllRowsLen_of_perm hperm hlen
      have hp : p.1.length = N := hS' p (List.mem_cons_self ..)
      have ho : AllRowsLen others N := fun g hg => hS' g (List.mem_cons_of_mem _ hg)
      have helim : elimStep S = some (p, others.map (elimAgainst p)) := by rw [elimStep, h]
      rw [helim, colCost_of_takePivot_some h]
      exact ColRun.some p others _ _ _ hscan (elimRun_total hp others ho)

/-! ## The column cost is dominated by the faithful charge

The charge for a column of width `N` is `bitOpsStepFaithful (N - 1) m = m (N + 1)`
(`m` rows): one head test and one `N`-bit XOR pass per row. The run is cheaper
because a row before the pivot has head zero and skips its XOR pass. -/

/-- The elimination part of a pivot column is within the charge, given at least
one remaining coordinate. -/
theorem scanCost_add_elim_le {N : Nat} (hN : 1 ≤ N) (S : System) :
    ∀ {p : LinEq} {others : System}, takePivot S = some (p, others) →
      scanCost S + others.length + N * countHeadOne others ≤ S.length * (N + 1) := by
  induction S with
  | nil =>
      intro p others h
      rw [takePivot] at h
      exact absurd h (by simp)
  | cons e rest ih =>
      intro p others h
      rw [takePivot] at h
      split at h
      · rename_i hhead
        have hpp : p = e ∧ others = rest := by
          rw [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨h.1.symm, h.2.symm⟩
        obtain ⟨hp, hpo⟩ := hpp
        subst hp
        rw [hpo, scanCost_cons_of_head_one hhead, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hc : countHeadOne rest ≤ rest.length := countHeadOne_le_length rest
        calc 1 + rest.length + N * countHeadOne rest
            ≤ 1 + rest.length + N * rest.length := Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _
          _ = 1 + rest.length * (N + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N rest.length]
              omega
          _ ≤ rest.length * (N + 1) + (N + 1) := by omega
      · rename_i hhead
        split at h
        · exact absurd h (by simp)
        · rename_i p' others' hsome
          have hpp : p = p' ∧ others = e :: others' := by
            rw [Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨h.1.symm, h.2.symm⟩
          obtain ⟨hp, hpo⟩ := hpp
          subst hp
          rw [hpo, scanCost_cons_of_head_ne hhead, countHeadOne_cons_of_head_ne hhead,
            List.length_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have hih := ih hsome
          omega

/-- The operational cost of one column step is at most the faithful charge. -/
theorem colCost_le_charge {N : Nat} (hN : 1 ≤ N) (S : System) :
    colCost N S ≤ bitOpsStepFaithful (N - 1) S.length := by
  have hsub : N - 1 + 2 = N + 1 := by omega
  rw [bitOpsStepFaithful, hsub]
  cases h : takePivot S with
  | none =>
      rw [colCost_of_takePivot_none h, scanCost_eq_length_of_takePivot_none h]
      have : S.length * 1 ≤ S.length * (N + 1) := Nat.mul_le_mul_left _ (by omega)
      simpa using this
  | some q =>
      obtain ⟨p, others⟩ := q
      rw [colCost_of_takePivot_some h]
      rw [← Nat.add_assoc]
      exact scanCost_add_elim_le hN S h

/-! ## The whole search

`bitOpsSolveFaithful` recurses on `elimStep`: one column, then the tails of the
pivot-free rows (or of the non-pivot rows). The machine below takes one
`ColRun` per coordinate, so a run of the whole search is a concatenation of
column runs. -/

/-- The system the search continues on after a column step. -/
def nextSystem (S : System) : Option (LinEq × System) → System
  | none => tails S
  | some (_, others) => tails others

/-- Right-hand-side tests at the base case, following `allRhsZero` (which stops
at the first nonzero right-hand side). -/
def rhsTests : System → Nat
  | [] => 0
  | e :: S => 1 + if e.2 = GF2.zero then rhsTests S else 0

/-- `RhsRun S k`: the base-case test of the right-hand sides in `k` steps. -/
inductive RhsRun : System → Nat → Prop where
  /-- No rows left. -/
  | nil : RhsRun [] 0
  /-- A zero right-hand side: one test, then the rest. -/
  | zero (e : LinEq) (S : System) (k : Nat) (h : e.2 = GF2.zero) :
      RhsRun S k → RhsRun (e :: S) (1 + k)
  /-- A nonzero right-hand side: one test and the search stops. -/
  | one (e : LinEq) (S : System) (h : e.2 ≠ GF2.zero) : RhsRun (e :: S) 1

/-- The base-case run costs exactly `rhsTests`. -/
theorem rhsRun_spec {S : System} {k : Nat} (h : RhsRun S k) : k = rhsTests S := by
  induction h with
  | nil => rfl
  | zero e S k h _ ih => rw [ih, rhsTests, ite_eq_left h]
  | one e S h => rw [rhsTests, ite_eq_right h]

/-- The base-case run is always available. -/
theorem rhsRun_total (S : System) : RhsRun S (rhsTests S) := by
  induction S with
  | nil => exact RhsRun.nil
  | cons e S ih =>
      by_cases h : e.2 = GF2.zero
      · rw [rhsTests, ite_eq_left h]
        exact RhsRun.zero e S _ h ih
      · rw [rhsTests, ite_eq_right h]
        exact RhsRun.one e S h

theorem rhsTests_le_length (S : System) : rhsTests S ≤ S.length := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons e S ih =>
      by_cases h : e.2 = GF2.zero
      · rw [rhsTests, ite_eq_left h, List.length_cons]
        omega
      · rw [rhsTests, ite_eq_right h, List.length_cons]
        omega

/-- Bit operations of the whole structural search, following `elimStep` exactly
like `bitOpsSolveFaithful`. -/
def opsSolve : (n : Nat) → System → Nat
  | 0, S => rhsTests S
  | n + 1, S => colCost (n + 1) S + opsSolve n (nextSystem S (elimStep S))

/-- `SolveRun n S k`: the whole search over `n` remaining coordinates in `k`
elementary bit operations, one `ColRun` per coordinate. -/
inductive SolveRun : (n : Nat) → System → Nat → Prop where
  /-- No coordinates left: the right-hand sides are tested. -/
  | base (S : System) (k : Nat) (h : RhsRun S k) : SolveRun 0 S k
  /-- One column step, then the search on the next system. -/
  | step (n : Nat) (S : System) (res : Option (LinEq × System)) (k1 k2 : Nat)
      (hc : ColRun S res k1) (hs : SolveRun n (nextSystem S res) k2) :
      SolveRun (n + 1) S (k1 + k2)

/-- The system after one column step keeps the row-length invariant. -/
theorem AllRowsLen_nextSystem {S : System} {n : Nat} (hlen : AllRowsLen S (n + 1)) :
    AllRowsLen (nextSystem S (elimStep S)) n := by
  cases h : elimStep S with
  | none => exact AllRowsLen_tails hlen
  | some q =>
      obtain ⟨p, others⟩ := q
      have hEc : elimCol S = p :: others := by rw [elimCol, h]
      have hS' : AllRowsLen (elimCol S) (n + 1) := AllRowsLen_elimCol hlen
      rw [hEc] at hS'
      exact AllRowsLen_tails (fun e he => hS' e (List.mem_cons_of_mem _ he))

/-- A run of the search performs exactly `opsSolve`. -/
theorem solveRun_spec {n : Nat} {S : System} {k : Nat} (hlen : AllRowsLen S n)
    (h : SolveRun n S k) : k = opsSolve n S := by
  revert hlen
  induction h with
  | base S k hr =>
      intro _
      rw [rhsRun_spec hr]
      rfl
  | step n S res k1 k2 hc hs ih =>
      intro hlen
      obtain ⟨hres, hk1⟩ := colRun_spec hlen hc
      have hlen' : AllRowsLen (nextSystem S res) n := by
        rw [hres]
        exact AllRowsLen_nextSystem hlen
      have hk2 := ih hlen'
      rw [hres] at hk2
      rw [hk1, hk2]
      rfl

/-- The whole search is always available, at cost `opsSolve`. -/
theorem solveRun_total {n : Nat} {S : System} (hlen : AllRowsLen S n) :
    SolveRun n S (opsSolve n S) := by
  induction n generalizing S with
  | zero => exact SolveRun.base S _ (rhsRun_total S)
  | succ n ih =>
      have hcol : ColRun S (elimStep S) (colCost (n + 1) S) := colRun_total hlen
      have hlen' : AllRowsLen (nextSystem S (elimStep S)) n := AllRowsLen_nextSystem hlen
      exact SolveRun.step n S _ _ _ hcol (ih hlen')

/-- **The operational run is dominated by the faithful charge.** -/
theorem opsSolve_le_bitOpsSolveFaithful (n : Nat) (S : System) (hlen : AllRowsLen S n) :
    opsSolve n S ≤ bitOpsSolveFaithful n S := by
  induction n generalizing S with
  | zero =>
      rw [opsSolve, bitOpsSolveFaithful]
      exact rhsTests_le_length S
  | succ n ih =>
      have hdef : opsSolve (n + 1) S
          = colCost (n + 1) S + opsSolve n (nextSystem S (elimStep S)) := rfl
      rw [hdef]
      have hcol : colCost (n + 1) S ≤ bitOpsStepFaithful n S.length := by
        have h := colCost_le_charge (N := n + 1) (by omega) S
        rwa [show n + 1 - 1 = n by omega] at h
      cases h : elimStep S with
      | none =>
          have hnext : nextSystem S none = tails S := rfl
          have hlen' : AllRowsLen (tails S) n := AllRowsLen_tails hlen
          have hih := ih (tails S) hlen'
          rw [hnext, bitOpsSolveFaithful, h]
          exact Nat.add_le_add hcol hih
      | some q =>
          obtain ⟨p, others⟩ := q
          obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec h
          have hnext : nextSystem S (some (p, others)) = tails others := rfl
          have hperm : S.Perm (p :: others0) := takePivot_some_perm htake
          have hS' : AllRowsLen (p :: others0) (n + 1) := GF2Span.AllRowsLen_of_perm hperm hlen
          have ho0 : AllRowsLen others0 (n + 1) := fun g hg => hS' g (List.mem_cons_of_mem _ hg)
          have hol : AllRowsLen others (n + 1) := by
            rw [hmap]
            exact AllRowsLen_map (f := elimAgainst p)
              (fun e he => elimAgainst_length
                ((hS' p (List.mem_cons_self ..)).trans (ho0 e he).symm)) ho0
          have hlen' : AllRowsLen (tails others) n := AllRowsLen_tails hol
          have hih := ih (tails others) hlen'
          rw [hnext, bitOpsSolveFaithful, h]
          show colCost (n + 1) S + opsSolve n (tails others)
            ≤ bitOpsStepFaithful n S.length + bitOpsSolveFaithful n (tails others)
          exact Nat.add_le_add hcol hih

/-! ## The charge is not tight

Two concrete systems, evaluated by the kernel. A finite enumeration is only a
semantic baseline, but here it *refutes* a general claim, which is exactly what
an example can do: no proof of the refuted statement can exist.
-/

/-- One equation `x₀ = 0`. -/
def tightExample : System := [([GF2.one], GF2.zero)]

/-- The run of the single column: one head test finds the pivot and no rows remain. -/
theorem tightExample_cost : colCost 1 tightExample = 1 := rfl

/-- The charge for that column: two bit operations, one per row of the budget. -/
theorem tightExample_charge : bitOpsStepFaithful 0 tightExample.length = 2 := rfl

/-- **The charge is not the number of steps**: it is strictly larger. The charge
budgets an XOR pass for the pivot row itself, which no longer needs one. -/
theorem charge_not_tight :
    colCost 1 tightExample < bitOpsStepFaithful 0 tightExample.length := by
  rw [tightExample_cost, tightExample_charge]
  omega

/-- Three equations `x₀ = 0`. -/
def rhsExample : System :=
  [([GF2.one], GF2.zero), ([GF2.one], GF2.zero), ([GF2.one], GF2.zero)]

/-- The coefficient cost of that column: one scan test, two head tests and two
one-bit XOR passes. -/
theorem rhsExample_cost : colCost 1 rhsExample = 5 := rfl

/-- The charge: three rows, two bit operations each. -/
theorem rhsExample_charge : bitOpsStepFaithful 0 rhsExample.length = 6 := rfl

/-- The right-hand-side XORs of that column: one for each of the two eliminated rows. -/
theorem rhsExample_rhsCost : colRhsCost rhsExample = 2 := rfl

/-- **Charging the right-hand-side XOR breaks the bound.** The column performs
two further one-bit XORs (`GF2.add e.2 p.2`), so the full count `5 + 2 = 7`
exceeds the charge `6`: the charge model and the code differ by the right-hand
side, not by a missing proof. -/
theorem rhsXor_exceeds_charge :
    bitOpsStepFaithful 0 rhsExample.length < colCost 1 rhsExample + colRhsCost rhsExample := by
  rw [rhsExample_cost, rhsExample_charge, rhsExample_rhsCost]
  omega

end Archive.LinearAlgebra