import Archive.LinearAlgebra.GF2Linear
/-!
# GF2Matrix: matrices, vectors and elementary row operations over GF(2)

The matrix view of a GF(2) linear system and the elementary row operations that
preserve its solution set.

A system is a finite list of equations `(row, rhs)`, and `Solves S x` is the
conjunction of `dot row x = rhs`. Over GF(2) the only invertible scaling is the
identity, so E1 is proved for scaling by `one` and *refuted* for scaling by `zero`
(the solution set strictly grows) - the failure is recorded, not hidden.
-/

namespace Archive.LinearAlgebra
open GF2

/-- A row of GF(2) coefficients. -/
abbrev Row : Type := List GF2

/-- A matrix: a finite list of rows. -/
abbrev Mat : Type := List Row

/-- A linear equation over GF(2): coefficients and right-hand side. -/
abbrev LinEq : Type := Row × GF2

/-- A linear system: a finite conjunction of equations. -/
abbrev System : Type := List LinEq

/-- `x` solves every equation of `S`. -/
def Solves (S : System) (x : Row) : Prop := ∀ e ∈ S, dot e.1 x = e.2

/-! ## Ring identities used by the row operations -/

theorem add_swap_mid (a b c d : GF2) :
    GF2.add (GF2.add a b) (GF2.add c d) = GF2.add (GF2.add a c) (GF2.add b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- In characteristic two, adding an element twice is the identity. -/
theorem add_add_self (a b : GF2) : GF2.add (GF2.add a b) b = a := by
  cases a <;> cases b <;> rfl

/-- Cancelling a common right summand. -/
theorem add_right_cancel {a b c : GF2} (h : GF2.add a c = GF2.add b c) : a = b := by
  have := congrArg (GF2.add · c) h
  simpa [add_add_self] using this

/-- In characteristic two every element is its own negative. -/
theorem add_self (a : GF2) : GF2.add a a = GF2.zero := by
  cases a <;> rfl

/-! ## Row operations -/

/-- Componentwise sum of two rows (XOR of coefficient vectors). -/
def rowAdd (r s : Row) : Row := List.zipWith GF2.add r s

/-- Scaling a row by a field element. -/
def rowScale (a : GF2) (r : Row) : Row := r.map (GF2.mul a)

/-- Scaling an equation: the row and the right-hand side are scaled together. -/
def eqScale (a : GF2) (e : LinEq) : LinEq := (rowScale a e.1, GF2.mul a e.2)

/-- Adding one equation into another (E3). -/
def eqAdd (e f : LinEq) : LinEq := (rowAdd e.1 f.1, GF2.add e.2 f.2)

theorem rowAdd_length {r s : Row} (h : r.length = s.length) : (rowAdd r s).length = r.length := by
  simp [rowAdd, List.length_zipWith, h]

theorem rowScale_length (a : GF2) (r : Row) : (rowScale a r).length = r.length := by
  simp [rowScale]

/-- The dot product is additive in the row. Proved for `zipWith` so that the
induction hypothesis stays syntactically applicable. -/
theorem dot_zipWith_add (r s x : Row) (hs : r.length = s.length) (hx : r.length = x.length) :
    dot (List.zipWith GF2.add r s) x = GF2.add (dot r x) (dot s x) := by
  induction r generalizing s x with
  | nil =>
      cases s with
      | nil =>
          cases x with
          | nil => rfl
          | cons c xs => rfl
      | cons b ss => simp at hs
  | cons a rs ih =>
      cases s with
      | nil => simp at hs
      | cons b ss =>
          cases x with
          | nil => simp at hx
          | cons c xs =>
              simp only [List.length_cons, Nat.succ.injEq] at hs hx
              simp only [List.zipWith_cons_cons, dot_cons, ih ss xs hs hx, GF2.right_distrib,
                add_swap_mid]

/-- The dot product is additive in the row. -/
theorem dot_rowAdd (r s x : Row) (hs : r.length = s.length) (hx : r.length = x.length) :
    dot (rowAdd r s) x = GF2.add (dot r x) (dot s x) :=
  dot_zipWith_add r s x hs hx

/-- The dot product is additive in the assignment as well. -/
theorem dot_add_second (r x y : Row) (hx : r.length = x.length) (hy : r.length = y.length) :
    dot r (rowAdd x y) = GF2.add (dot r x) (dot r y) := by
  induction r generalizing x y with
  | nil =>
      have hx0 : x = [] := by simpa using hx.symm
      have hy0 : y = [] := by simpa using hy.symm
      rw [hx0, hy0]
      rfl
  | cons a rs ih =>
      cases x with
      | nil => simp at hx
      | cons b xs =>
          cases y with
          | nil => simp at hy
          | cons c ys =>
              simp only [List.length_cons, Nat.succ.injEq] at hx hy
              have hrow : rowAdd (b :: xs) (c :: ys) = GF2.add b c :: rowAdd xs ys := rfl
              simp only [hrow, dot_cons, ih xs ys hx hy, GF2.left_distrib, add_swap_mid]

/-- Adding a row twice returns the original row. -/
theorem zipWith_add_add (r s : Row) (h : r.length = s.length) :
    List.zipWith GF2.add (List.zipWith GF2.add r s) s = r := by
  induction r generalizing s with
  | nil =>
      cases s with
      | nil => rfl
      | cons b ss => simp at h
  | cons a rs ih =>
      cases s with
      | nil => simp at h
      | cons b ss =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp only [List.zipWith_cons_cons, add_add_self, ih ss h]

/-- Adding a row twice returns the original row. -/
theorem rowAdd_rowAdd (r s : Row) (h : r.length = s.length) : rowAdd (rowAdd r s) s = r :=
  zipWith_add_add r s h

/-- Scaling by `one` is the identity on rows. -/
theorem map_mul_one (r : Row) : r.map (GF2.mul GF2.one) = r := by
  induction r with
  | nil => rfl
  | cons a rs ih => rw [List.map_cons, GF2.one_mul, ih]

/-- Scaling by `one` is the identity on rows. -/
theorem rowScale_one (r : Row) : rowScale GF2.one r = r := map_mul_one r

/-! ## E2: permuting the equations preserves the solution set -/

theorem solves_perm {S T : System} (h : S.Perm T) (x : Row) : Solves S x ↔ Solves T x := by
  constructor
  · intro hS e he
    exact hS e ((h.mem_iff).mpr he)
  · intro hT e he
    exact hT e ((h.mem_iff).mp he)

/-! ## E1: scaling one equation -/

/-- E1 for the only invertible scalar: scaling by `one` preserves the solution set. -/
theorem solves_scale_one (S : System) (x : Row) :
    Solves (S.map (eqScale GF2.one)) x ↔ Solves S x := by
  constructor
  · intro h e he
    have := h (eqScale GF2.one e) (List.mem_map_of_mem he)
    simpa [eqScale, rowScale_one, GF2.mul_one, GF2.one_mul] using this
  · intro h e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    simpa [eqScale, rowScale_one, GF2.mul_one, GF2.one_mul] using h f hf

/-- Scaling by `zero` never loses a solution: the scaled equation is weaker. -/
theorem solves_scale_zero_mp (S : System) (x : Row) :
    Solves S x → Solves (S.map (eqScale GF2.zero)) x := by
  intro h e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  have hf' := h f hf
  show dot (rowScale GF2.zero f.1) x = GF2.mul GF2.zero f.2
  rw [rowScale, dot_smul GF2.zero f.1 x, hf']

/-- The one-variable system `x = 1`, used by the E1 counterexample. -/
def oneVarSystem : System := [([GF2.one], GF2.one)]

/-- ...but the converse fails: `[zero]` solves the scaled system, not the original. -/
theorem solves_scale_zero_not_iff :
    ¬ ∀ x : Row, Solves (oneVarSystem.map (eqScale GF2.zero)) x ↔ Solves oneVarSystem x := by
  intro h
  have hs : Solves (oneVarSystem.map (eqScale GF2.zero)) [GF2.zero] := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    simp only [oneVarSystem, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    simp [eqScale, rowScale, dot_cons, dot_nil, GF2.mul_zero, GF2.zero_mul, GF2.add_zero]
  have h0 : Solves oneVarSystem [GF2.zero] := (h [GF2.zero]).mp hs
  have hdot : dot ([GF2.one] : Row) [GF2.zero] = GF2.one :=
    h0 ([GF2.one], GF2.one) (by simp [oneVarSystem])
  have hzero : dot ([GF2.one] : Row) [GF2.zero] = GF2.zero := rfl
  exact GF2.zero_ne_one (hdot.symm.trans hzero).symm

/-! ## E3: adding one equation into another preserves the solution set -/

/-- Adding the equation `f` into `e` preserves the solution set, provided the
rows have the same length as the assignment. Both directions are proved: the
operation is its own inverse over GF(2). -/
theorem solves_addEq (e f : LinEq) (x : Row)
    (hl : e.1.length = f.1.length) (hx : e.1.length = x.length) :
    Solves [eqAdd e f, f] x ↔ Solves [e, f] x := by
  constructor
  · intro h
    have h1 : dot (rowAdd e.1 f.1) x = GF2.add e.2 f.2 := h (eqAdd e f) (by simp)
    have h2 : dot f.1 x = f.2 := h f (by simp)
    have he : dot e.1 x = e.2 := by
      apply add_right_cancel (c := f.2)
      rw [← h2, ← dot_rowAdd e.1 f.1 x hl hx, h1, h2]
    intro g hg
    rcases (by simpa using hg) with rfl | rfl
    · exact he
    · exact h2
  · intro h
    have h1 : dot e.1 x = e.2 := h e (by simp)
    have h2 : dot f.1 x = f.2 := h f (by simp)
    intro g hg
    rcases (by simpa using hg) with rfl | rfl
    · show dot (rowAdd e.1 f.1) x = GF2.add e.2 f.2
      rw [dot_rowAdd e.1 f.1 x hl hx, h1, h2]
    · exact h2

/-- The length hypotheses of `solves_addEq` are necessary: over ragged rows
`rowAdd` truncates, and adding a short equation into a long one can destroy a
solution. For `e = ([1,1], 1)`, `f = ([], 0)` and `x = [1,0]`, `x` solves
`[e, f]` but not `[e + f, f]` (whose first row is `([], 1)`). -/
theorem solves_addEq_length_needed :
    ¬ (∀ (e f : LinEq) (x : Row), Solves [eqAdd e f, f] x ↔ Solves [e, f] x) := by
  intro h
  have hsol : Solves [([GF2.one, GF2.one], GF2.one), ([], GF2.zero)] [GF2.one, GF2.zero] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · rfl
    · rfl
  have hnot : ¬ Solves
      [eqAdd ([GF2.one, GF2.one], GF2.one) ([], GF2.zero), ([], GF2.zero)]
      [GF2.one, GF2.zero] := by
    intro hc
    have h1 := hc (eqAdd ([GF2.one, GF2.one], GF2.one) ([], GF2.zero)) (by simp)
    simp [eqAdd, rowAdd] at h1
    exact GF2.zero_ne_one h1
  exact hnot ((h _ _ _).mpr hsol)

/-! ## E2 executable: exchanging two equations

`solves_perm` states E2 semantically, but row exchange had no executable form: the
only permutation in the elimination is `takePivot`'s, certified by
`takePivot_some_perm`. This section defines an executable `swap S i j` that
exchanges the equations at positions `i` and `j`, and proves that it is a
`List.Perm` of `S` (hence preserves the solution set).
-/

/-- Insert an equation at position `k`; past the end it is appended. -/
def insertAt : System → Nat → LinEq → System
  | [], _, e => [e]
  | S, 0, e => e :: S
  | f :: rest, k + 1, e => f :: insertAt rest k e

/-- Inserting an equation gives a permutation of the system with it consed on. -/
theorem insertAt_perm (L : System) (k : Nat) (e : LinEq) :
    (insertAt L k e).Perm (e :: L) := by
  induction L generalizing k with
  | nil => cases k <;> exact List.Perm.refl _
  | cons f rest ih =>
      cases k with
      | zero => exact List.Perm.refl _
      | succ k =>
          show (f :: insertAt rest k e).Perm (e :: f :: rest)
          exact (List.Perm.cons f (ih k)).trans (List.Perm.swap e f rest)

/-- Remove the equation at position `k`, returning it together with the rest. -/
def takeAt : System → Nat → Option (LinEq × System)
  | [], _ => none
  | e :: rest, 0 => some (e, rest)
  | e :: rest, k + 1 =>
      match takeAt rest k with
      | none => none
      | some (f, rest') => some (f, e :: rest')

/-- Removing an equation gives a permutation of the system with it consed on. -/
theorem takeAt_perm : ∀ {S : System} {k : Nat} {e : LinEq} {rest : System},
    takeAt S k = some (e, rest) → S.Perm (e :: rest) := by
  intro S
  induction S with
  | nil =>
      intro k e rest h
      cases k <;> simp [takeAt] at h
  | cons f fs ih =>
      intro k e rest h
      cases k with
      | zero =>
          simp only [takeAt, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact List.Perm.refl _
      | succ k =>
          simp only [takeAt] at h
          split at h
          · exact absurd h (by simp)
          · rename_i g rest' hsome
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact (List.Perm.cons f (ih hsome)).trans (List.Perm.swap g f rest')

/-- Exchange the equations at positions `i` and `j` when `i < j`: take both out
and insert them back in the opposite order. Out-of-range indices (or `j ≤ i`)
leave the system unchanged. -/
def swapAux (S : System) (i j : Nat) : System :=
  if i < j then
    match takeAt S i with
    | none => S
    | some (e, S1) =>
        match takeAt S1 (j - 1) with
        | none => S
        | some (f, S2) => insertAt (insertAt S2 i f) j e
  else S

/-- Exchange two equations: the executable form of E2. -/
def swap (S : System) (i j : Nat) : System :=
  if i ≤ j then swapAux S i j else swapAux S j i

/-- `swapAux` is a permutation: it only moves two equations. -/
theorem swapAux_perm (S : System) (i j : Nat) : (swapAux S i j).Perm S := by
  unfold swapAux
  split
  · split
    · exact List.Perm.refl _
    · rename_i e S1 htake
      split
      · exact List.Perm.refl _
      · rename_i f S2 htake2
        exact ((insertAt_perm _ _ _).trans (List.Perm.cons e (insertAt_perm _ _ _))).trans
          ((List.Perm.cons e (takeAt_perm htake2).symm).trans (takeAt_perm htake).symm)
  · exact List.Perm.refl _

/-- **Exchanging two equations is a `List.Perm` of the system.** -/
theorem swap_perm (S : System) (i j : Nat) : (swap S i j).Perm S := by
  unfold swap
  split
  · exact swapAux_perm S i j
  · exact swapAux_perm S j i

/-- Exchanging two equations preserves the length. -/
theorem swap_length (S : System) (i j : Nat) : (swap S i j).length = S.length :=
  (swap_perm S i j).length_eq

/-- Exchanging two equations preserves membership. -/
theorem swap_mem_iff {S : System} {i j : Nat} {e : LinEq} :
    e ∈ swap S i j ↔ e ∈ S :=
  (swap_perm S i j).mem_iff

/-- Exchanging an equation with itself changes nothing. -/
theorem swap_self (S : System) (i : Nat) : swap S i i = S := by
  unfold swap swapAux
  rw [ite_eq_left (Nat.le_refl i), ite_eq_right (Nat.lt_irrefl i)]

/-- **Exchanging two equations preserves the solution set (E2).** -/
theorem solves_swap (S : System) (i j : Nat) (x : Row) :
    Solves (swap S i j) x ↔ Solves S x :=
  solves_perm (swap_perm S i j) x

end Archive.LinearAlgebra
/-!
# Dimension-safe vectors, matrices and systems

`Row`, the assignment and the column vector are all `List GF2`, and `Mat` has no
width field: `dot`, `rowAdd`, `zip` and `zipWith` silently truncate to the shorter
operand. The theorems above guard against that with `AllRowsLen S n` and explicit
`x.length = n` hypotheses, but the types do not enforce it.

This section adds a *length-indexed* layer on top of the existing API; nothing
above is replaced or weakened. `Vec2 n` is a list together with a proof that it
has exactly `n` entries, `Mat2 n` is a list of such rows, and `System2 n` is a
system whose equations all have width `n`. On `Vec2 n` the operations `zip`,
`rowAdd` and `dot` are total and need no length side condition, because the
length equality is carried by the type.

`GF2Elim` imports this file, so `AllRowsLen` and `solves_take` cannot be
referenced here (that would be an import cycle). The corresponding statements are
therefore proved locally under different names - `dot_take_eq`, `solves_take_iff`
- and the bridge back to `Solves` is `solves2_iff_solves`,
`solves2_iff_solves_take` and `solves2_ofSystem_iff`.
-/

namespace Archive.LinearAlgebra
open GF2

/-- Over GF(2) the dot product is symmetric once the two lists have equal
length: with unequal lengths the old truncation would break symmetry. -/
theorem dot_comm_of_length_eq (r x : List GF2) (h : r.length = x.length) :
    Archive.LinearAlgebra.dot r x = Archive.LinearAlgebra.dot x r := by
  induction r generalizing x with
  | nil =>
      cases x with
      | nil => rfl
      | cons b xs => simp at h
  | cons a rs ih =>
      cases x with
      | nil => simp at h
      | cons b xs =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          rw [dot_cons, dot_cons, ih xs h, GF2.mul_comm]

/-- A GF(2) vector of exactly `n` coordinates. -/
structure Vec2 (n : Nat) where
  /-- The underlying list of coefficients. -/
  toList : List GF2
  /-- It has exactly `n` entries. -/
  length_toList : toList.length = n

namespace Vec2

variable {n : Nat}

/-- Build a width-`n` vector from a list and a length proof. -/
def ofList (l : List GF2) (h : l.length = n) : Vec2 n := ⟨l, h⟩

@[simp] theorem ofList_toList (l : List GF2) (h : l.length = n) :
    (ofList l h).toList = l := rfl

/-- The zero vector of width `n`. -/
def zeros (m : Nat) : Vec2 m := ⟨List.replicate m GF2.zero, List.length_replicate⟩

@[simp] theorem zeros_toList (m : Nat) : (zeros m).toList = List.replicate m GF2.zero := rfl

/-- Two vectors with the same entries are equal (the length field is a proof). -/
theorem eq_of_toList_eq {v w : Vec2 n} (h : v.toList = w.toList) : v = w := by
  obtain ⟨vl, hl⟩ := v
  obtain ⟨wl, hw⟩ := w
  simp only at h
  subst h
  rfl

/-- Pointwise combination of two equal-width vectors. Both operands have width
`n` by type, so `List.zipWith` never truncates here. -/
def zip (f : GF2 → GF2 → GF2) (v w : Vec2 n) : Vec2 n :=
  ⟨List.zipWith f v.toList w.toList, by
    rw [List.length_zipWith, v.length_toList, w.length_toList, Nat.min_self]⟩

@[simp] theorem zip_toList (f : GF2 → GF2 → GF2) (v w : Vec2 n) :
    (zip f v w).toList = List.zipWith f v.toList w.toList := rfl

/-- Componentwise sum (XOR) of two width-`n` vectors: total, no truncation. -/
def rowAdd (v w : Vec2 n) : Vec2 n := zip GF2.add v w

@[simp] theorem rowAdd_toList (v w : Vec2 n) :
    (rowAdd v w).toList = Archive.LinearAlgebra.rowAdd v.toList w.toList := rfl

/-- `rowAdd` keeps the width - here it is immediate, because the result is a
`Vec2 n`. -/
@[simp] theorem rowAdd_length (v w : Vec2 n) : (rowAdd v w).toList.length = n :=
  (rowAdd v w).length_toList

/-- The dot product of two width-`n` vectors. The multiplication is zipped
against equal lengths, so the truncation of the `List` version can never bite. -/
def dot (v w : Vec2 n) : GF2 := (zip GF2.mul v w).toList.foldr GF2.add GF2.zero

/-- The indexed dot product is the old one on the underlying lists. -/
@[simp] theorem dot_toList (v w : Vec2 n) :
    dot v w = Archive.LinearAlgebra.dot v.toList w.toList := rfl

/-- Equal lengths make the old dot product agree with the indexed one: this is
the well-definedness statement the `List` API can only state as a hypothesis. -/
theorem dot_ofList (r x : List GF2) (hr : r.length = n) (hx : x.length = n) :
    Archive.LinearAlgebra.dot r x = dot (ofList r hr) (ofList x hx) := rfl

/-- Bilinearity in the first argument, with no length hypothesis. -/
theorem dot_add_left (u v w : Vec2 n) :
    dot (rowAdd u v) w = GF2.add (dot u w) (dot v w) :=
  Archive.LinearAlgebra.dot_rowAdd u.toList v.toList w.toList
    (by rw [u.length_toList, v.length_toList])
    (by rw [u.length_toList, w.length_toList])

/-- Bilinearity in the second argument, with no length hypothesis. -/
theorem dot_add_right (u v w : Vec2 n) :
    dot u (rowAdd v w) = GF2.add (dot u v) (dot u w) :=
  Archive.LinearAlgebra.dot_add_second u.toList v.toList w.toList
    (by rw [u.length_toList, v.length_toList])
    (by rw [u.length_toList, w.length_toList])

/-- Appending coordinates to the assignment never changes the value: the
length-indexed counterpart of `dot_append_right`. -/
theorem dot_append (v w : Vec2 n) (extra : List GF2) :
    Archive.LinearAlgebra.dot v.toList (w.toList ++ extra) = dot v w :=
  Archive.LinearAlgebra.dot_append_right v.toList w.toList extra
    (by rw [v.length_toList, w.length_toList]; exact Nat.le_refl n)

/-- The dot product is symmetric on equal-width vectors. -/
theorem dot_comm (v w : Vec2 n) : dot v w = dot w v :=
  dot_comm_of_length_eq v.toList w.toList (by rw [v.length_toList, w.length_toList])

/-- Componentwise sum is commutative. -/
theorem rowAdd_comm (v w : Vec2 n) : rowAdd v w = rowAdd w v :=
  eq_of_toList_eq (List.zipWith_comm_of_comm GF2.add_comm)

end Vec2

/-- `Subtype.val` on `List.attach` is the identity. -/
theorem map_attach_val {α : Type} (l : List α) : l.attach.map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.attach_cons]
      simp

/-- A width-`n` matrix: every row has exactly `n` entries. -/
abbrev Mat2 (n : Nat) : Type := List (Vec2 n)

/-- Forget the width index of a matrix. -/
def Mat2.toMat {n : Nat} (M : Mat2 n) : Mat := M.map Vec2.toList

/-- Bundle a matrix whose rows all have width `n`. -/
def Mat2.ofMat {n : Nat} (M : Mat) (hlen : ∀ r ∈ M, r.length = n) : Mat2 n :=
  M.attach.map (fun r => (⟨r.1, hlen r.1 r.2⟩ : Vec2 n))

/-- Bundling then forgetting is the identity. -/
theorem Mat2.toMat_ofMat {n : Nat} (M : Mat) (hlen : ∀ r ∈ M, r.length = n) :
    (Mat2.ofMat M hlen).toMat = M := by
  unfold Mat2.ofMat Mat2.toMat
  rw [List.map_map]
  have hfun : ((fun v : Vec2 n => v.toList) ∘
      (fun r : { x // x ∈ M } => (⟨r.1, hlen r.1 r.2⟩ : Vec2 n))) = Subtype.val := by
    funext r
    rfl
  rw [hfun]
  exact map_attach_val M

/-- A width-`n` linear system: every equation has a width-`n` row. -/
abbrev System2 (n : Nat) : Type := List (Vec2 n × GF2)

/-- Forget the width index of a system. -/
def System2.toSystem {n : Nat} (S : System2 n) : System := S.map (fun e => (e.1.toList, e.2))

/-- The length-indexed solution predicate: the assignment is a `Vec2 n`, so no
`x.length = n` side condition is needed. -/
def Solves2 {n : Nat} (S : System2 n) (x : Vec2 n) : Prop := ∀ e ∈ S, Vec2.dot e.1 x = e.2

/-- **The bridge**: the indexed predicate is the old one on the underlying
lists. -/
theorem solves2_iff_solves {n : Nat} (S : System2 n) (x : Vec2 n) :
    Solves2 S x ↔ Solves S.toSystem x.toList := by
  constructor
  · intro h e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact h f hf
  · intro h f hf
    exact h _ (List.mem_map_of_mem hf)

/-- A row of length at most `n` cannot see coordinates beyond `n`. This is the
local counterpart of `GF2Elim.dot_take` (GF2Elim imports this file, so it cannot
be imported here). -/
theorem dot_take_eq (r x : Row) {n : Nat} (h : r.length ≤ n) :
    Archive.LinearAlgebra.dot r (x.take n) = Archive.LinearAlgebra.dot r x := by
  induction r generalizing x n with
  | nil => rfl
  | cons a rs ih =>
      cases x with
      | nil => simp
      | cons b xs =>
          cases n with
          | zero => simp at h
          | succ k =>
              rw [List.take_succ_cons, dot_cons, dot_cons, ih xs (by simpa using h)]

/-- With every row of width `n`, `Solves` depends only on the first `n`
coordinates: the `x.length = n` side conditions are a convention, not a
restriction. Local counterpart of `GF2Elim.solves_take`. -/
theorem solves_take_iff {S : System} {n : Nat} (hlen : ∀ e ∈ S, e.1.length = n) (x : Row) :
    Solves S x ↔ Solves S (x.take n) := by
  constructor
  · intro h e he
    rw [dot_take_eq e.1 x (by rw [hlen e he]; exact Nat.le_refl n)]
    exact h e he
  · intro h e he
    rw [← dot_take_eq e.1 x (by rw [hlen e he]; exact Nat.le_refl n)]
    exact h e he

/-- The indexed predicate only reads the first `n` coordinates too. -/
theorem solves2_iff_solves_take {n : Nat} (S : System2 n) (x : Vec2 n) :
    Solves2 S x ↔ Solves S.toSystem (x.toList.take n) :=
  (solves2_iff_solves S x).trans
    (solves_take_iff (S := S.toSystem) (n := n) (x := x.toList) (fun e he => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact f.1.length_toList))

/-- Bundle a system whose rows all have width `n`. -/
def System2.ofSystem {n : Nat} (S : System) (hlen : ∀ e ∈ S, e.1.length = n) : System2 n :=
  S.attach.map (fun e => (⟨e.1.1, hlen e.1 e.2⟩, e.1.2))

/-- Bundling then forgetting is the identity. -/
theorem System2.toSystem_ofSystem {n : Nat} {S : System} (hlen : ∀ e ∈ S, e.1.length = n) :
    (System2.ofSystem S hlen).toSystem = S := by
  unfold System2.ofSystem System2.toSystem
  rw [List.map_map]
  have hfun : ((fun e : Vec2 n × GF2 => (e.1.toList, e.2)) ∘
      (fun e : { x // x ∈ S } => (⟨e.1.1, hlen e.1 e.2⟩, e.1.2))) = Subtype.val := by
    funext e
    rfl
  rw [hfun]
  exact map_attach_val S

/-- The full bridge for an arbitrary width-`n` system: `Solves` on the old lists
is the indexed predicate on the bundled system. -/
theorem solves2_ofSystem_iff {n : Nat} {S : System} (hlen : ∀ e ∈ S, e.1.length = n)
    (x : Vec2 n) : Solves2 (System2.ofSystem S hlen) x ↔ Solves S x.toList := by
  rw [solves2_iff_solves, System2.toSystem_ofSystem]

end Archive.LinearAlgebra