import Archive.LinearAlgebra.GF2
/-!
# GF2Linear: dot products and row scaling over GF(2)

The linear algebra vocabulary of a GF(2) linear system.

`dot r x` is the row/assignment pairing. `dot_smul` is linearity in the row:
scaling a row scales its value, and `dot_smul_zero` says a row that vanishes on
`x` keeps vanishing after scaling - the E1 row-scaling operation preserves the
solution set of a homogeneous system.
-/

namespace Archive.LinearAlgebra
open GF2

/-- Dot product of a row with an assignment over GF(2). Entries beyond the
shorter list are ignored, so callers pass equal lengths. -/
def dot (r x : List GF2) : GF2 :=
  (List.zipWith GF2.mul r x).foldr GF2.add GF2.zero

/-- The empty dot product is zero. -/
theorem dot_nil (x : List GF2) : dot [] x = GF2.zero := by
  cases x <;> rfl

/-- One step of the dot product. -/
theorem dot_cons (a b : GF2) (r x : List GF2) :
    dot (a :: r) (b :: x) = GF2.add (GF2.mul a b) (dot r x) := rfl

/-- The dot product only reads the first `r.length` entries of the assignment:
appending coordinates to the assignment never changes the value. This is the
dimension convention behind `Solves`: extra coordinates are ignored, and every
main theorem states `x.length = n` explicitly. -/
theorem dot_append_right (r x y : List GF2) (h : r.length ≤ x.length) :
    dot r (x ++ y) = dot r x := by
  induction r generalizing x with
  | nil => rfl
  | cons a rs ih =>
      cases x with
      | nil => simp at h
      | cons b xs =>
          rw [List.cons_append, dot_cons, dot_cons, ih xs (by simpa using h)]

/-- Linearity in the row: scaling a row scales the value. No length hypothesis is
needed: `dot` truncates to the shorter list and the identity holds on the prefix. -/
theorem dot_smul (a : GF2) (r x : List GF2) :
    dot (r.map (GF2.mul a)) x = GF2.mul a (dot r x) := by
  induction r generalizing x with
  | nil =>
      rw [List.map_nil]
      cases x with
      | nil =>
          show GF2.zero = GF2.mul a GF2.zero
          rw [GF2.mul_zero]
      | cons b t =>
          show GF2.zero = GF2.mul a GF2.zero
          rw [GF2.mul_zero]
  | cons c rs ih =>
      cases x with
      | nil =>
          show GF2.zero = GF2.mul a GF2.zero
          rw [GF2.mul_zero]
      | cons b xs =>
          rw [List.map_cons, dot_cons, dot_cons, ih xs, GF2.mul_assoc, ← GF2.left_distrib]

/-- E1 row scaling preserves a homogeneous solution: a row that vanishes on `x`
still vanishes after being scaled. -/
theorem dot_smul_zero {a : GF2} {r x : List GF2} (hr : dot r x = GF2.zero) :
    dot (r.map (GF2.mul a)) x = GF2.zero := by
  rw [dot_smul a r x, hr, GF2.mul_zero]

end Archive.LinearAlgebra
/-!
# Span, independence and dimension over GF(2)

This second half of the file is the span / linear-independence development. It
lives in the nested namespace `GF2Span` so that its vocabulary (`AllLen`,
`rowAdd`, `sumRows`, `InSpan`, `symmDiff`, ...) cannot collide with the matrix
layer of `GF2Matrix` / `GF2Rank`.

Rows are plain lists and the row sum truncates to the shorter operand, so every
vector-space statement carries the length invariant `AllLen M n`.

The mathematical core is the parity lemma
`sumRows_append_eq_sumRows_symmDiff`: the sum of `T1 ++ T2` depends only on the
multiset modulo pairs, hence equals the sum over the symmetric difference.
This is what makes the span closed under addition: over GF(2) `x + x = 0`, so
the witness for a sum of two span witnesses cannot be `T1 ++ T2` (which is only
a sublist of `S ++ S`) but must be the symmetric difference.
-/

namespace Archive.LinearAlgebra
namespace GF2Span

/-! ## Vectors, families and the equal-length invariant -/

/-- A GF(2) vector: a row of coefficients. -/
abbrev Vec : Type := List GF2

/-- A finite family of GF(2) vectors. -/
abbrev Fam : Type := List Vec

/-- Every vector of the family has exactly `n` coordinates. -/
def AllLen (L : Fam) (n : Nat) : Prop := ∀ r ∈ L, r.length = n

theorem AllLen_nil (n : Nat) : AllLen [] n := by
  intro r hr
  cases hr

theorem AllLen_cons {L : Fam} {n : Nat} {r : Vec} (h : AllLen (r :: L) n) :
    r.length = n ∧ AllLen L n :=
  ⟨h r (by simp), fun s hs => h s (by simp [hs])⟩

theorem AllLen_append {L1 L2 : Fam} {n : Nat} (h1 : AllLen L1 n) (h2 : AllLen L2 n) :
    AllLen (L1 ++ L2) n := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h1 r h
  · exact h2 r h

theorem AllLen_sublist {L1 L2 : Fam} {n : Nat} (h2 : AllLen L2 n) (h : L1.Sublist L2) :
    AllLen L1 n := fun r hr => h2 r (h.subset hr)

theorem AllLen_subset {L1 L2 : Fam} {n : Nat} (h2 : AllLen L2 n) (h : L1 ⊆ L2) :
    AllLen L1 n := fun r hr => h2 r (h hr)

/-! ## The additive structure on rows

`rowAdd` is `List.zipWith GF2.add`, which truncates to the shorter list. For
`zipWith` the truncation lengths on the two sides of an associativity equation
agree, and the pointwise operation is associative and commutative, so `rowAdd`
is associative and commutative for ragged rows as well.
-/

/-- The zero vector with `n` coordinates. -/
def zeroVec (n : Nat) : Vec := List.replicate n GF2.zero

@[simp] theorem zeroVec_length (n : Nat) : (zeroVec n).length = n := List.length_replicate

/-- Componentwise sum (XOR) of two vectors. -/
def rowAdd (r s : Vec) : Vec := List.zipWith GF2.add r s

theorem rowAdd_nil_left (r : Vec) : rowAdd [] r = [] := rfl

theorem rowAdd_nil_right (r : Vec) : rowAdd r [] = [] := by
  cases r <;> rfl

theorem rowAdd_comm (a b : Vec) : rowAdd a b = rowAdd b a :=
  List.zipWith_comm_of_comm GF2.add_comm

theorem rowAdd_assoc (a b c : Vec) : rowAdd (rowAdd a b) c = rowAdd a (rowAdd b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
          cases c with
          | nil => rfl
          | cons z zs =>
              show GF2.add (GF2.add x y) z :: rowAdd (rowAdd xs ys) zs =
                GF2.add x (GF2.add y z) :: rowAdd xs (rowAdd ys zs)
              rw [GF2.add_assoc, ih ys zs]

theorem rowAdd_length {r s : Vec} (h : r.length = s.length) : (rowAdd r s).length = r.length := by
  simp [rowAdd, h]

/-- Adding a row to itself yields the zero vector of the same length. -/
theorem rowAdd_self (r : Vec) : rowAdd r r = zeroVec r.length := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
      show GF2.add x x :: rowAdd xs xs = zeroVec (x :: xs).length
      have hx : GF2.add x x = GF2.zero := GF2.add_neg x
      rw [hx, ih]
      rfl

theorem zeroVec_rowAdd_left {r : Vec} {n : Nat} (h : r.length ≤ n) : rowAdd (zeroVec n) r = r := by
  induction r generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
      cases n with
      | zero => simp at h
      | succ k =>
          show GF2.add GF2.zero x :: rowAdd (zeroVec k) xs = x :: xs
          rw [GF2.zero_add, ih (by simpa using h)]

theorem zeroVec_rowAdd_right {r : Vec} {n : Nat} (h : r.length ≤ n) : rowAdd r (zeroVec n) = r := by
  rw [rowAdd_comm]
  exact zeroVec_rowAdd_left h

/-- `rowAdd` is its own inverse on rows of equal length. -/
theorem rowAdd_self_cancel {r s : Vec} (h : r.length = s.length) : rowAdd r (rowAdd r s) = s := by
  rw [← rowAdd_assoc, rowAdd_self]
  exact zeroVec_rowAdd_left (Nat.le_of_eq h.symm)

/-- Cancelling a common summand in the middle: `a + (x + (a + y)) = x + y`. -/
theorem rowAdd_middle {a x y : Vec} (h : a.length = y.length) :
    rowAdd a (rowAdd x (rowAdd a y)) = rowAdd x y := by
  rw [← rowAdd_assoc a x (rowAdd a y), rowAdd_comm a x,
    rowAdd_assoc x a (rowAdd a y), rowAdd_self_cancel h]

/-! ## Finite sums of rows -/

/-- The GF(2) sum of a family of rows; the empty sum is the zero row of length `n`. -/
def sumRows (n : Nat) : Fam → Vec
  | [] => zeroVec n
  | r :: rs => rowAdd r (sumRows n rs)

@[simp] theorem sumRows_nil (n : Nat) : sumRows n [] = zeroVec n := rfl

@[simp] theorem sumRows_cons (n : Nat) (r : Vec) (rs : Fam) :
    sumRows n (r :: rs) = rowAdd r (sumRows n rs) := rfl

theorem sumRows_length {L : Fam} {n : Nat} (h : AllLen L n) : (sumRows n L).length = n := by
  induction L with
  | nil => simp [zeroVec]
  | cons r rs ih =>
      have hr : r.length = n := h r (by simp)
      have hrs : AllLen rs n := fun e he => h e (by simp [he])
      show (rowAdd r (sumRows n rs)).length = n
      rw [rowAdd_length (hr.trans (ih hrs).symm), hr]

/-- Splitting a sum along `++`. -/
theorem sumRows_append {L1 L2 : Fam} {n : Nat} (h1 : AllLen L1 n) (h2 : AllLen L2 n) :
    sumRows n (L1 ++ L2) = rowAdd (sumRows n L1) (sumRows n L2) := by
  induction L1 generalizing L2 with
  | nil =>
      rw [List.nil_append]
      show sumRows n L2 = rowAdd (zeroVec n) (sumRows n L2)
      exact (zeroVec_rowAdd_left (by rw [sumRows_length h2]; exact Nat.le_refl n)).symm
  | cons r rs ih =>
      have hrs : AllLen rs n := fun e he => h1 e (by simp [he])
      show rowAdd r (sumRows n (rs ++ L2)) = rowAdd (rowAdd r (sumRows n rs)) (sumRows n L2)
      rw [ih hrs h2, rowAdd_assoc]

/-- The sum only depends on the multiset of the family. -/
theorem sumRows_perm {L1 L2 : Fam} {n : Nat} (h : L1.Perm L2) : sumRows n L1 = sumRows n L2 := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (rowAdd a) ih
  | swap a b l =>
      show rowAdd b (rowAdd a (sumRows n l)) = rowAdd a (rowAdd b (sumRows n l))
      calc rowAdd b (rowAdd a (sumRows n l))
          = rowAdd (rowAdd b a) (sumRows n l) := (rowAdd_assoc b a _).symm
        _ = rowAdd (rowAdd a b) (sumRows n l) := by rw [rowAdd_comm b a]
        _ = rowAdd a (rowAdd b (sumRows n l)) := rowAdd_assoc a b _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- A singleton sum is the row itself. -/
theorem sumRows_singleton {r : Vec} {n : Nat} (h : r.length ≤ n) : sumRows n [r] = r :=
  zeroVec_rowAdd_right h

/-! ## Erasing one member of a family -/

/-- The sum of a duplicate-free family peels off any of its members. -/
theorem sumRows_erase_of_mem {T : Fam} {n : Nat} {a : Vec} (hnd : T.Nodup) (ha : a ∈ T)
    (hlen : AllLen T n) : sumRows n T = rowAdd a (sumRows n (T.erase a)) := by
  induction T with
  | nil => exact absurd ha (List.not_mem_nil)
  | cons b t ih =>
      have hb : b ∉ t := (List.nodup_cons.mp hnd).1
      have ht : t.Nodup := (List.nodup_cons.mp hnd).2
      have htl : AllLen t n := fun e he => hlen e (by simp [he])
      rcases List.mem_cons.mp ha with rfl | ha'
      · rw [List.erase_cons_head]
        rfl
      · have hne : a ≠ b := fun h => hb (h ▸ ha')
        have hba : ¬ (b == a) := by
          intro h
          exact hne ((beq_iff_eq.mp h).symm)
        rw [List.erase_cons_tail hba]
        show rowAdd b (sumRows n t) = rowAdd a (rowAdd b (sumRows n (t.erase a)))
        rw [ih ht ha' htl]
        calc rowAdd b (rowAdd a (sumRows n (t.erase a)))
            = rowAdd (rowAdd b a) (sumRows n (t.erase a)) := (rowAdd_assoc b a _).symm
          _ = rowAdd (rowAdd a b) (sumRows n (t.erase a)) := by rw [rowAdd_comm b a]
          _ = rowAdd a (rowAdd b (sumRows n (t.erase a))) := rowAdd_assoc a b _

/-! ## Symmetric difference and the parity lemma

Over GF(2) every vector is its own negative, so the sum of a family only
depends on each vector's parity of occurrence. The parity of `T1 ++ T2` is the
symmetric difference of `T1` and `T2`: this is why the span is closed under
addition, and why the witness for `v + w` cannot be `T1 ++ T2` (which is only a
sublist of `S ++ S`).
-/

/-- The symmetric difference of two families: the members of exactly one. -/
def symmDiff (T1 T2 : Fam) : Fam :=
  (T1.filter fun r => decide (r ∉ T2)) ++ (T2.filter fun r => decide (r ∉ T1))

theorem mem_symmDiff {T1 T2 : Fam} {r : Vec} :
    r ∈ symmDiff T1 T2 ↔ (r ∈ T1 ∧ r ∉ T2) ∨ (r ∈ T2 ∧ r ∉ T1) := by
  simp only [symmDiff, List.mem_append, List.mem_filter, decide_eq_true_iff]

theorem nodup_symmDiff {T1 T2 : Fam} (h1 : T1.Nodup) (h2 : T2.Nodup) :
    (symmDiff T1 T2).Nodup := by
  rw [symmDiff]
  refine List.nodup_append.mpr ⟨h1.sublist List.filter_sublist,
    h2.sublist List.filter_sublist, ?_⟩
  intro r hr s hs hrs
  rw [List.mem_filter] at hr hs
  have hr2 : r ∉ T2 := by
    have h := hr.2
    rw [decide_eq_true_iff] at h
    exact h
  have hs2 : s ∈ T2 := hs.1
  rw [← hrs] at hs2
  exact hr2 hs2

theorem symmDiff_subset {T1 T2 S : Fam} (h1 : T1 ⊆ S) (h2 : T2 ⊆ S) : symmDiff T1 T2 ⊆ S := by
  intro r hr
  rcases mem_symmDiff.mp hr with ⟨h, _⟩ | ⟨h, _⟩
  · exact h1 h
  · exact h2 h

/-- `decide` respects logical equivalence. -/
theorem decide_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q :=
  decide_eq_decide.mpr h

/-- Cons step of `filter` when the head is kept. Stated with an explicit
`p a = true` so that the caller controls the `Decidable` instance. -/
theorem filter_cons_of_pos' {p : Vec → Bool} {a : Vec} {T : Fam} (h : p a = true) :
    (a :: T).filter p = a :: T.filter p := by
  rw [List.filter_cons, ite_eq_left h]

/-- Cons step of `filter` when the head is dropped. -/
theorem filter_cons_of_neg' {p : Vec → Bool} {a : Vec} {T : Fam} (h : ¬ (p a = true)) :
    (a :: T).filter p = T.filter p := by
  rw [List.filter_cons, ite_eq_right h]

/-- The parity recurrence at a member: a vector that already occurs in `T2`
cancels. -/
theorem symmDiff_cons_of_mem {T1 T2 : Fam} {a : Vec} (h1 : (a :: T1).Nodup) (h2 : T2.Nodup)
    (ha : a ∈ T2) : symmDiff (a :: T1) T2 = symmDiff T1 (T2.erase a) := by
  have hna : a ∉ T1 := (List.nodup_cons.mp h1).1
  have hpa : ¬ (decide (a ∉ T2) = true) := by
    have h : decide (a ∉ T2) = false := decide_eq_false (fun hc => hc ha)
    rw [h]
    simp
  simp only [symmDiff]
  rw [filter_cons_of_neg' hpa]
  have h1eq : T1.filter (fun r => decide (r ∉ T2)) =
      T1.filter (fun r => decide (r ∉ T2.erase a)) := by
    apply List.filter_congr
    intro r hr
    have hra : r ≠ a := fun h => hna (h ▸ hr)
    exact decide_congr ⟨fun h hmem => h (List.erase_subset hmem),
      fun h hmem => h ((List.mem_erase_of_ne hra).mpr hmem)⟩
  have h2eq : T2.filter (fun r => decide (r ∉ a :: T1)) =
      (T2.erase a).filter (fun r => decide (r ∉ T1)) := by
    rw [List.Nodup.erase_eq_filter h2, List.filter_filter]
    apply List.filter_congr
    intro r _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne]
    simp [and_comm]
  rw [h1eq, h2eq]

/-- The parity recurrence at a non-member: adding a fresh vector keeps it. -/
theorem symmDiff_cons_of_not_mem {T1 T2 : Fam} {a : Vec} (h1 : (a :: T1).Nodup)
    (_h2 : T2.Nodup) (ha : a ∉ T2) : symmDiff (a :: T1) T2 = a :: symmDiff T1 T2 := by
  simp only [symmDiff]
  rw [filter_cons_of_pos' (decide_eq_true ha)]
  have hq : T2.filter (fun r => decide (r ∉ a :: T1)) = T2.filter (fun r => decide (r ∉ T1)) := by
    apply List.filter_congr
    intro r hr
    have hra : r ≠ a := fun h => ha (h ▸ hr)
    exact decide_congr (by
      constructor
      · intro h
        have h' : r ≠ a ∧ r ∉ T1 := by simpa using h
        exact h'.2
      · intro h hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hra rfl
        · exact h hmem)
  rw [hq, List.cons_append]

/-- **The parity lemma.** The sum of `T1 ++ T2` equals the sum over the
symmetric difference: duplicated vectors cancel because `x + x = 0`. -/
theorem sumRows_append_eq_sumRows_symmDiff {T1 T2 : Fam} {n : Nat}
    (h1 : T1.Nodup) (h2 : T2.Nodup) (hl1 : AllLen T1 n) (hl2 : AllLen T2 n) :
    sumRows n (T1 ++ T2) = sumRows n (symmDiff T1 T2) := by
  induction T1 generalizing T2 with
  | nil =>
      have h : T2.filter (fun r => decide (r ∉ ([] : Fam))) = T2 := by
        rw [List.filter_eq_self]
        intro r _
        simp
      simp only [List.nil_append, symmDiff, List.filter_nil, h]
  | cons a T1' ih =>
      have hna : a ∉ T1' := (List.nodup_cons.mp h1).1
      have h1' : T1'.Nodup := (List.nodup_cons.mp h1).2
      have hla : a.length = n := hl1 a (by simp)
      have hl1' : AllLen T1' n := fun e he => hl1 e (by simp [he])
      by_cases ha : a ∈ T2
      · have h2' : (T2.erase a).Nodup := h2.erase a
        have hl2' : AllLen (T2.erase a) n := fun e he => hl2 e (List.erase_subset he)
        have hsum2 : sumRows n T2 = rowAdd a (sumRows n (T2.erase a)) :=
          sumRows_erase_of_mem h2 ha hl2
        have hsymm := symmDiff_cons_of_mem h1 h2 ha
        calc sumRows n ((a :: T1') ++ T2)
            = rowAdd a (sumRows n (T1' ++ T2)) := rfl
          _ = rowAdd a (rowAdd (sumRows n T1') (sumRows n T2)) := by rw [sumRows_append hl1' hl2]
          _ = rowAdd a (rowAdd (sumRows n T1') (rowAdd a (sumRows n (T2.erase a)))) := by
                rw [hsum2]
          _ = rowAdd (sumRows n T1') (sumRows n (T2.erase a)) :=
                rowAdd_middle (a := a) (x := sumRows n T1') (y := sumRows n (T2.erase a))
                  (by rw [hla, sumRows_length hl2'])
          _ = sumRows n (T1' ++ T2.erase a) := (sumRows_append hl1' hl2').symm
          _ = sumRows n (symmDiff T1' (T2.erase a)) := ih h1' h2' hl1' hl2'
          _ = sumRows n (symmDiff (a :: T1') T2) := by rw [hsymm]
      · have hsymm := symmDiff_cons_of_not_mem h1 h2 ha
        calc sumRows n ((a :: T1') ++ T2)
            = rowAdd a (sumRows n (T1' ++ T2)) := rfl
          _ = rowAdd a (sumRows n (symmDiff T1' T2)) := by rw [ih h1' h2 hl1' hl2]
          _ = sumRows n (a :: symmDiff T1' T2) := rfl
          _ = sumRows n (symmDiff (a :: T1') T2) := by rw [hsymm]

/-! ## The span of a family -/

/-- `v` is a GF(2) linear combination of a sublist of `S` (coefficients `0`/`1`),
and every row of `S` has length `n`. -/
def InSpan (n : Nat) (S : Fam) (v : Vec) : Prop :=
  AllLen S n ∧ ∃ T : Fam, T.Sublist S ∧ sumRows n T = v

theorem InSpan.allLen {n : Nat} {S : Fam} {v : Vec} (h : InSpan n S v) : AllLen S n := h.1

theorem InSpan.length_eq {n : Nat} {S : Fam} {v : Vec} (h : InSpan n S v) : v.length = n := by
  obtain ⟨hlen, T, hT, rfl⟩ := h
  exact sumRows_length (AllLen_sublist hlen hT)

/-- The zero vector is in every span. -/
theorem inSpan_zero {n : Nat} {S : Fam} (h : AllLen S n) : InSpan n S (zeroVec n) :=
  ⟨h, [], List.nil_sublist S, rfl⟩

/-- The singleton list is a sublist of any list containing its element. -/
theorem singleton_sublist {r : Vec} {S : Fam} (h : r ∈ S) : [r].Sublist S := by
  induction S with
  | nil => cases h
  | cons s ss ih =>
      rcases List.mem_cons.mp h with h' | h'
      · rw [h']
        exact List.Sublist.cons_cons s (List.nil_sublist ss)
      · exact List.Sublist.cons s (ih h')

/-- Every member of `S` is in the span of `S`. -/
theorem inSpan_of_mem {n : Nat} {S : Fam} {r : Vec} (hlen : AllLen S n) (hr : r ∈ S) :
    InSpan n S r :=
  ⟨hlen, [r], singleton_sublist hr, sumRows_singleton (by rw [hlen r hr]; exact Nat.le_refl n)⟩

/-- A duplicate-free family of members of `S` has the same sum as some sublist of
`S`: the sublist is chosen in `S`'s own order, and the sum ignores the order. -/
theorem exists_sublist_sumRows_eq {M S : Fam} {n : Nat} (hM : M.Nodup) (hMS : M ⊆ S)
    (hS : S.Nodup) (hlen : AllLen S n) : ∃ U : Fam, U.Sublist S ∧ sumRows n U = sumRows n M := by
  induction S generalizing M with
  | nil =>
      have hM0 : M = [] := List.subset_nil.mp hMS
      subst hM0
      exact ⟨[], List.nil_sublist [], rfl⟩
  | cons b S' ih =>
      have hbS' : b ∉ S' := (List.nodup_cons.mp hS).1
      have hS' : S'.Nodup := (List.nodup_cons.mp hS).2
      have hlen' : AllLen S' n := fun e he => hlen e (List.mem_cons_of_mem _ he)
      by_cases hb : b ∈ M
      · have hM' : (M.erase b).Nodup := hM.erase b
        have hM'S : M.erase b ⊆ S' := by
          intro x hx
          have hxM : x ∈ M := List.erase_subset hx
          rcases List.mem_cons.mp (hMS hxM) with hxb | hxS
          · exact absurd (hxb ▸ hx) hM.not_mem_erase
          · exact hxS
        obtain ⟨U', hU'sub, hU'sum⟩ := ih hM' hM'S hS' hlen'
        refine ⟨b :: U', List.Sublist.cons_cons b hU'sub, ?_⟩
        show rowAdd b (sumRows n U') = sumRows n M
        rw [hU'sum, sumRows_erase_of_mem hM hb (AllLen_subset hlen hMS)]
      · have hMS' : M ⊆ S' := by
          intro x hx
          rcases List.mem_cons.mp (hMS hx) with hxb | hxS
          · exact absurd (hxb ▸ hx) hb
          · exact hxS
        obtain ⟨U, hUsub, hUsum⟩ := ih hM hMS' hS' hlen'
        exact ⟨U, hUsub.trans (List.sublist_cons_self b S'), hUsum⟩

/-- **The span is closed under addition.** Unlike the naive `T1 ++ T2` witness
(which is only a sublist of `S ++ S`), the symmetric difference is a duplicate-free
subfamily of `S`, and the parity lemma identifies its sum with `v + w`. -/
theorem inSpan_add {n : Nat} {S : Fam} {v w : Vec} (hS : S.Nodup) (hv : InSpan n S v)
    (hw : InSpan n S w) : InSpan n S (rowAdd v w) := by
  obtain ⟨hlen, T1, hT1, rfl⟩ := hv
  obtain ⟨_, T2, hT2, rfl⟩ := hw
  have hnd1 : T1.Nodup := hT1.nodup hS
  have hnd2 : T2.Nodup := hT2.nodup hS
  have hl1 : AllLen T1 n := AllLen_sublist hlen hT1
  have hl2 : AllLen T2 n := AllLen_sublist hlen hT2
  have hpar : sumRows n (T1 ++ T2) = sumRows n (symmDiff T1 T2) :=
    sumRows_append_eq_sumRows_symmDiff hnd1 hnd2 hl1 hl2
  have hnd : (symmDiff T1 T2).Nodup := nodup_symmDiff hnd1 hnd2
  have hsub : symmDiff T1 T2 ⊆ S := symmDiff_subset hT1.subset hT2.subset
  obtain ⟨U, hUsub, hUsum⟩ := exists_sublist_sumRows_eq hnd hsub hS hlen
  refine ⟨hlen, U, hUsub, ?_⟩
  rw [hUsum, ← hpar]
  exact sumRows_append hl1 hl2

/-! ## Linear independence and Steinitz exchange -/

/-- No non-empty subfamily of `S` sums to zero, and every row of `S` has length `n`. -/
def LinearIndependent (n : Nat) (S : Fam) : Prop :=
  AllLen S n ∧ ∀ T : Fam, T.Sublist S → (sumRows n T = zeroVec n ↔ T = [])

theorem linearIndependent_nil (n : Nat) : LinearIndependent n [] := by
  refine ⟨AllLen_nil n, ?_⟩
  intro T hT
  have hT' : T = [] := by cases hT; rfl
  constructor
  · intro _; exact hT'
  · intro h; rw [h]; rfl

theorem linearIndependent_sublist {n : Nat} {S T : Fam} (h : LinearIndependent n S)
    (hT : T.Sublist S) : LinearIndependent n T :=
  ⟨AllLen_sublist h.1 hT, fun U hU => h.2 U (hU.trans hT)⟩

/-- Cancelling a common left summand of equal-length rows. -/
theorem rowAdd_left_cancel {t x y : Vec} (hx : t.length = x.length) (hy : t.length = y.length)
    (h : rowAdd t x = rowAdd t y) : x = y := by
  calc x = rowAdd t (rowAdd t x) := (rowAdd_self_cancel hx).symm
    _ = rowAdd t (rowAdd t y) := by rw [h]
    _ = y := rowAdd_self_cancel hy

/-- **Steinitz exchange (GF2 form).** If `S` is independent, inserting `v` keeps
it independent exactly when `v` is not in the span of `S`. -/
theorem linearIndependent_cons_iff {n : Nat} {S : Fam} {v : Vec} (hS : LinearIndependent n S)
    (hv : v.length = n) : LinearIndependent n (v :: S) ↔ ¬ InSpan n S v := by
  constructor
  · intro h hmem
    obtain ⟨_, T, hT, hsum⟩ := hmem
    have hsub : (v :: T).Sublist (v :: S) := hT.cons_cons v
    have hne : v :: T ≠ ([] : Fam) := fun hc => nomatch hc
    have hzero : sumRows n (v :: T) = zeroVec n := by
      show rowAdd v (sumRows n T) = zeroVec n
      rw [hsum, rowAdd_self, hv]
    exact hne ((h.2 (v :: T) hsub).mp hzero)
  · intro hvS
    refine ⟨fun r hr => ?_, ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact hv
      · exact hS.1 r hr'
    · intro T hT
      constructor
      · intro hsum
        rcases List.sublist_cons_iff.mp hT with hTS | ⟨U, rfl, hU⟩
        · exact (hS.2 T hTS).mp hsum
        · have hUlen : AllLen U n := AllLen_sublist hS.1 hU
          have hsum' : rowAdd v (sumRows n U) = zeroVec n := hsum
          have hx : v.length = (sumRows n U).length := by rw [sumRows_length hUlen, hv]
          have hcancel : sumRows n U = v := by
            have h1 : rowAdd v (rowAdd v (sumRows n U)) = sumRows n U := rowAdd_self_cancel hx
            have h2 : rowAdd v (zeroVec n) = v := zeroVec_rowAdd_right (by rw [hv]; exact Nat.le_refl n)
            have h3 := congrArg (rowAdd v) hsum'
            rw [h1, h2] at h3
            exact h3
          exact absurd ⟨hS.1, U, hU, hcancel⟩ hvS
      · intro hTempty
        rw [hTempty]
        rfl

/-- An independent family contains no zero row. -/
theorem linearIndependent_no_zero {n : Nat} {S : Fam} (h : LinearIndependent n S) {r : Vec}
    (hr : r ∈ S) : r ≠ zeroVec n := by
  intro hz
  have hsub : [r].Sublist S := singleton_sublist hr
  have hlen : r.length ≤ n := by rw [h.1 r hr]; exact Nat.le_refl n
  have hsum : sumRows n [r] = zeroVec n := by rw [sumRows_singleton hlen, hz]
  have := (h.2 [r] hsub).mp hsum
  cases this

/-- An independent family is duplicate-free. -/
theorem linearIndependent_nodup {n : Nat} {S : Fam} (h : LinearIndependent n S) : S.Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | cons t T' ih =>
      have hT' : LinearIndependent n T' := linearIndependent_sublist h (List.sublist_cons_self t T')
      have htlen : t.length = n := h.1 t (by simp)
      have hnot : ¬ InSpan n T' t := (linearIndependent_cons_iff hT' htlen).mp h
      exact List.nodup_cons.mpr ⟨fun hmem => hnot (inSpan_of_mem hT'.1 hmem), ih hT'⟩

/-- A sum of vectors of the span is in the span. -/
theorem inSpan_sumRows {n : Nat} {S : Fam} (hS : S.Nodup) (hlen : AllLen S n)
    {T : Fam} (hT : ∀ t ∈ T, InSpan n S t) : InSpan n S (sumRows n T) := by
  induction T with
  | nil => exact inSpan_zero hlen
  | cons t T' ih =>
      exact inSpan_add hS (hT t (by simp)) (ih (fun e he => hT e (by simp [he])))

/-- Distinct subfamilies of an independent family have distinct sums. -/
theorem sumRows_injective {n : Nat} {T : Fam} (hT : LinearIndependent n T) :
    ∀ {U V : Fam}, U.Sublist T → V.Sublist T → sumRows n U = sumRows n V → U = V := by
  induction T with
  | nil =>
      intro U V hU hV _
      have hU' : U = [] := by cases hU; rfl
      have hV' : V = [] := by cases hV; rfl
      rw [hU', hV']
  | cons t T' ih =>
      have htlen : t.length = n := hT.1 t (by simp)
      have hT' : LinearIndependent n T' := linearIndependent_sublist hT (List.sublist_cons_self t T')
      have htspan : ¬ InSpan n T' t := (linearIndependent_cons_iff hT' htlen).mp hT
      intro U V hU hV hsum
      rcases List.sublist_cons_iff.mp hU with hU' | ⟨U', rfl, hU'⟩
      · rcases List.sublist_cons_iff.mp hV with hV' | ⟨V', rfl, hV'⟩
        · exact ih hT' hU' hV' hsum
        · exfalso
          have hUlen : AllLen U n := AllLen_sublist hT'.1 hU'
          have hVlen : AllLen V' n := AllLen_sublist hT'.1 hV'
          have hx : t.length = (sumRows n V').length := by rw [sumRows_length hVlen, htlen]
          have hsum' : sumRows n U = rowAdd t (sumRows n V') := hsum
          have ht' : t = rowAdd (sumRows n V') (sumRows n U) := by
            calc t = rowAdd (sumRows n V') (rowAdd (sumRows n V') t) := (rowAdd_self_cancel hx.symm).symm
              _ = rowAdd (sumRows n V') (rowAdd t (sumRows n V')) := by rw [rowAdd_comm (sumRows n V') t]
              _ = rowAdd (sumRows n V') (sumRows n U) := by rw [← hsum']
          have hV'span : InSpan n T' (sumRows n V') :=
            inSpan_sumRows (linearIndependent_nodup hT') hT'.1
              (fun e he => inSpan_of_mem hT'.1 (hV'.subset he))
          have hUspan : InSpan n T' (sumRows n U) :=
            inSpan_sumRows (linearIndependent_nodup hT') hT'.1
              (fun e he => inSpan_of_mem hT'.1 (hU'.subset he))
          exact htspan (ht' ▸ inSpan_add (linearIndependent_nodup hT') hV'span hUspan)
      · rcases List.sublist_cons_iff.mp hV with hV' | ⟨V', rfl, hV'⟩
        · exfalso
          have hUlen : AllLen U' n := AllLen_sublist hT'.1 hU'
          have hVlen : AllLen V n := AllLen_sublist hT'.1 hV'
          have hx : t.length = (sumRows n U').length := by rw [sumRows_length hUlen, htlen]
          have hsum' : rowAdd t (sumRows n U') = sumRows n V := hsum
          have ht' : t = rowAdd (sumRows n U') (sumRows n V) := by
            calc t = rowAdd (sumRows n U') (rowAdd (sumRows n U') t) := (rowAdd_self_cancel hx.symm).symm
              _ = rowAdd (sumRows n U') (rowAdd t (sumRows n U')) := by rw [rowAdd_comm (sumRows n U') t]
              _ = rowAdd (sumRows n U') (sumRows n V) := by rw [← hsum']
          have hU'span : InSpan n T' (sumRows n U') :=
            inSpan_sumRows (linearIndependent_nodup hT') hT'.1
              (fun e he => inSpan_of_mem hT'.1 (hU'.subset he))
          have hVspan : InSpan n T' (sumRows n V) :=
            inSpan_sumRows (linearIndependent_nodup hT') hT'.1
              (fun e he => inSpan_of_mem hT'.1 (hV'.subset he))
          exact htspan (ht' ▸ inSpan_add (linearIndependent_nodup hT') hU'span hVspan)
        · have hcancel : sumRows n U' = sumRows n V' := by
            apply rowAdd_left_cancel (t := t) (x := sumRows n U') (y := sumRows n V')
            · rw [sumRows_length (AllLen_sublist hT'.1 hU'), htlen]
            · rw [sumRows_length (AllLen_sublist hT'.1 hV'), htlen]
            · exact hsum
          rw [ih hT' hU' hV' hcancel]

/-! ## Counting: an independent family in a span is no longer than the span -/

/-- All sublists of a list. -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => sublists l ++ (sublists l).map (fun x => a :: x)

theorem mem_sublists {α : Type} {U l : List α} : U ∈ sublists l ↔ U.Sublist l := by
  induction l generalizing U with
  | nil => simp [sublists, List.sublist_nil]
  | cons a l ih =>
      rw [sublists, List.mem_append, List.mem_map]
      constructor
      · rintro (h | ⟨V, hV, rfl⟩)
        · exact (ih.mp h).cons a
        · exact (ih.mp hV).cons_cons a
      · intro h
        rcases List.sublist_cons_iff.mp h with h' | ⟨r, rfl, h'⟩
        · exact Or.inl (ih.mpr h')
        · exact Or.inr ⟨r, ih.mpr h', rfl⟩

theorem sublists_length {α : Type} (l : List α) : (sublists l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [sublists, List.length_append, List.length_map, ih]
      show 2 ^ l.length + 2 ^ l.length = 2 ^ (l.length + 1)
      rw [Nat.pow_succ]
      omega

/-- A map is duplicate-free when the function is injective on the list. -/
theorem nodup_map {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      have hnd := List.nodup_cons.mp hl
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih ?_ hnd.2⟩
      · intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨b, hb, hfb⟩ := hmem
        have hab : a = b := hinj a (by simp) b (by simp [hb]) hfb.symm
        exact hnd.1 (hab.symm ▸ hb)
      · intro x hx y hy
        exact hinj x (by simp [hx]) y (by simp [hy])

theorem nodup_sublists {α : Type} {l : List α} (h : l.Nodup) : (sublists l).Nodup := by
  induction l with
  | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | cons a l ih =>
      have hnd := List.nodup_cons.mp h
      rw [sublists]
      refine List.nodup_append.mpr ⟨ih hnd.2, ?_, ?_⟩
      · exact nodup_map (fun x _ y _ hxy => (List.cons.inj hxy).2) (ih hnd.2)
      · intro x hx y hy hxy
        rw [List.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        have hxsub : x.Sublist l := mem_sublists.mp hx
        have hxa : a ∉ x := fun hmem => hnd.1 (hxsub.subset hmem)
        exact hxa (hxy.symm ▸ List.mem_cons_self)

/-- Pigeonhole: a duplicate-free list whose elements all occur in another list
is no longer. -/
theorem length_le_of_nodup_subset {l1 l2 : List Vec}
    (h1 : l1.Nodup) (h : ∀ x, x ∈ l1 → x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a t ih =>
      have ha : a ∈ l2 := h a (by simp)
      obtain ⟨s, u, rfl⟩ := List.mem_iff_append.mp ha
      have hnd := List.nodup_cons.mp h1
      have hsub : ∀ x, x ∈ t → x ∈ s ++ u := by
        intro x hx
        have hx' : x ∈ s ++ a :: u := h x (by simp [hx])
        rcases List.mem_append.mp hx' with h' | h'
        · exact List.mem_append.mpr (Or.inl h')
        · rcases List.mem_cons.mp h' with rfl | h''
          · exact absurd hx hnd.1
          · exact List.mem_append.mpr (Or.inr h'')
      have := ih hnd.2 hsub
      simp only [List.length_cons, List.length_append] at this ⊢
      omega

/-- **Steinitz exchange, counting form.** An independent family whose members lie
in the span of `S` is no longer than `S`. The count is `2 ^ |T| ≤ 2 ^ |S|`:
distinct subfamilies of an independent family have distinct sums
(`sumRows_injective`), and every such sum is a sum of a sublist of `S`. -/
theorem length_le_of_independent_subset_span {n : Nat} {S T : Fam} (hS : S.Nodup)
    (hT : LinearIndependent n T) (hTS : ∀ t ∈ T, InSpan n S t) : T.length ≤ S.length := by
  cases T with
  | nil => exact Nat.zero_le _
  | cons t T' =>
      have hlenS : AllLen S n := (hTS t (by simp)).1
      have hL1nodup : ((sublists (t :: T')).map (sumRows n)).Nodup := by
        apply nodup_map (f := sumRows n)
        · intro U hU V hV hsum
          exact sumRows_injective hT (mem_sublists.mp hU) (mem_sublists.mp hV) hsum
        · exact nodup_sublists (linearIndependent_nodup hT)
      have hmem : ∀ x, x ∈ (sublists (t :: T')).map (sumRows n) → x ∈ (sublists S).map (sumRows n) := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨U, hU, rfl⟩ := hx
        have hUsub : U.Sublist (t :: T') := mem_sublists.mp hU
        have hUspan : InSpan n S (sumRows n U) :=
          inSpan_sumRows hS hlenS (fun e he => hTS e (hUsub.subset he))
        obtain ⟨V, hVsub, hVsum⟩ := hUspan.2
        rw [List.mem_map]
        exact ⟨V, mem_sublists.mpr hVsub, hVsum⟩
      have hle := length_le_of_nodup_subset hL1nodup hmem
      rw [List.length_map, List.length_map, sublists_length, sublists_length] at hle
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

end GF2Span

end Archive.LinearAlgebra
/-!
# A basis and the dimension of a span over GF(2)

The second half of the span development: a maximal independent sublist of `S`
built by the greedy scan, the dimension `spanDim n S` of the span, and
well-definedness (any two maximal independent sublists have the same length).

The construction is the familiar exchange argument. `basis n S` scans `S` and
keeps a vector exactly when it is not in the span of the vectors already kept.
Two facts make it a maximal independent family:

* independence is `linearIndependent_cons_iff` (Steinitz exchange): `r` may be
  prepended exactly when `r` is outside the span;
* maximality is that every member of `S` is in the span of `basis n S`.

The upper bound for arbitrary independent sublists is
`length_le_of_independent_subset_span`, and dimension well-definedness
(`maximalIndependent_length_eq`) is that bound applied in both directions.
-/

namespace Archive.LinearAlgebra
namespace GF2Span

/-! ## Deciding membership in the span

`InSpan n S v` is a finite search: the witness `T` can be taken from the
sublist enumeration `sublists S`. This makes the predicate decidable, which is
what the greedy basis below needs in order to decide whether a vector extends
an independent family. -/

instance decidableAllLen (L : Fam) (n : Nat) : Decidable (AllLen L n) :=
  decidable_of_iff (L.all (fun r => r.length == n) = true) (by
    rw [List.all_eq_true]
    exact ⟨fun h r hr => beq_iff_eq.mp (h r hr), fun h r hr => beq_iff_eq.mpr (h r hr)⟩)

instance decidableInSpan (n : Nat) (S : Fam) (v : Vec) : Decidable (InSpan n S v) :=
  decidable_of_iff (AllLen S n ∧ (sublists S).any (fun T => sumRows n T == v) = true) (by
    rw [List.any_eq_true]
    exact ⟨fun ⟨h, T, hT, hsum⟩ => ⟨h, T, mem_sublists.mp hT, beq_iff_eq.mp hsum⟩,
      fun ⟨h, T, hT, hsum⟩ => ⟨h, T, mem_sublists.mpr hT, beq_iff_eq.mpr hsum⟩⟩)

/-! ## The greedy maximal independent sublist -/

/-- Scan `S` from the right, keeping a vector exactly when it is not in the span
of the vectors already kept. The result is a maximal independent sublist. -/
def basis (n : Nat) : Fam → Fam
  | [] => []
  | r :: rs => if InSpan n (basis n rs) r then basis n rs else r :: basis n rs

theorem basis_sublist (n : Nat) (S : Fam) : (basis n S).Sublist S := by
  induction S with
  | nil => exact List.nil_sublist []
  | cons r rs ih =>
      rw [basis]
      split
      · exact ih.trans (List.sublist_cons_self r rs)
      · exact List.Sublist.cons_cons r ih

theorem basis_independent {n : Nat} {S : Fam} (hlen : AllLen S n) :
    LinearIndependent n (basis n S) := by
  induction S with
  | nil =>
      rw [basis]
      exact linearIndependent_nil n
  | cons r rs ih =>
      have hrs : AllLen rs n := fun e he => hlen e (by simp [he])
      have hr : r.length = n := hlen r (by simp)
      have hG : LinearIndependent n (basis n rs) := ih hrs
      rw [basis]
      split
      · exact hG
      · rename_i hnot
        exact (linearIndependent_cons_iff hG hr).mpr hnot

/-- Adding generators cannot leave the span. -/
theorem inSpan_mono {n : Nat} {S T : Fam} (hlen : AllLen T n) (hST : S.Sublist T)
    {v : Vec} (h : InSpan n S v) : InSpan n T v := by
  obtain ⟨-, U, hU, hsum⟩ := h
  exact ⟨hlen, U, hU.trans hST, hsum⟩

theorem basis_maximal {n : Nat} {S : Fam} (hlen : AllLen S n) :
    ∀ r ∈ S, InSpan n (basis n S) r := by
  induction S with
  | nil => intro r hr; cases hr
  | cons a as ih =>
      have has : AllLen as n := fun e he => hlen e (by simp [he])
      have ha : a.length = n := hlen a (by simp)
      have hIH : ∀ r ∈ as, InSpan n (basis n as) r := ih has
      have hGind : LinearIndependent n (basis n as) := basis_independent has
      rw [basis]
      split
      · rename_i hmem
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hmem
        · exact hIH r hr'
      · rename_i hnot
        have hlen' : AllLen (a :: basis n as) n := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact ha
          · exact hGind.1 r hr'
        intro r hr
        rcases List.mem_cons.mp hr with heq | hr'
        · rw [heq]
          exact inSpan_of_mem hlen' List.mem_cons_self
        · exact inSpan_mono hlen' (List.sublist_cons_self a (basis n as)) (hIH r hr')

/-- `M` is a maximal independent sublist of `S`: it is independent, it is a
sublist of `S`, and every member of `S` already lies in its span (so no member
of `S` can be added without breaking independence). -/
def MaximalIndependent (n : Nat) (S M : Fam) : Prop :=
  M.Sublist S ∧ LinearIndependent n M ∧ ∀ r ∈ S, InSpan n M r

theorem basis_maximalIndependent {n : Nat} {S : Fam} (hlen : AllLen S n) :
    MaximalIndependent n S (basis n S) :=
  ⟨basis_sublist n S, basis_independent hlen, basis_maximal hlen⟩

/-- **Steinitz exchange, counting form, applied to two maximal families.** An
independent family `M₁` whose members lie in the span of the independent `M₂`
is no longer than `M₂`. -/
theorem maximalIndependent_length_le {n : Nat} {S M₁ M₂ : Fam}
    (h₁ : MaximalIndependent n S M₁) (h₂ : MaximalIndependent n S M₂) :
    M₁.length ≤ M₂.length :=
  length_le_of_independent_subset_span (linearIndependent_nodup h₂.2.1) h₁.2.1
    (fun t ht => h₂.2.2 t (h₁.1.subset ht))

/-- **Dimension is well defined.** Any two maximal independent sublists of `S`
have the same length, by the exchange bound in both directions. -/
theorem maximalIndependent_length_eq {n : Nat} {S M₁ M₂ : Fam}
    (h₁ : MaximalIndependent n S M₁) (h₂ : MaximalIndependent n S M₂) :
    M₁.length = M₂.length :=
  Nat.le_antisymm (maximalIndependent_length_le h₁ h₂) (maximalIndependent_length_le h₂ h₁)

/-- The dimension of the span of `S`: the length of a maximal independent
sublist. It does not depend on which maximal sublist is chosen
(`maximalIndependent_length_eq`). -/
def spanDim (n : Nat) (S : Fam) : Nat := (basis n S).length

theorem spanDim_eq_of_maximal {n : Nat} {S M : Fam} (hlen : AllLen S n)
    (h : MaximalIndependent n S M) : M.length = spanDim n S :=
  maximalIndependent_length_eq h (basis_maximalIndependent hlen)

theorem spanDim_le_length (n : Nat) (S : Fam) : spanDim n S ≤ S.length :=
  (basis_sublist n S).length_le

/-- Every independent sublist of `S` is no longer than `spanDim n S`: the basis
is maximal among all of them. -/
theorem length_le_spanDim {n : Nat} {S T : Fam} (hlen : AllLen S n)
    (hT : LinearIndependent n T) (hTS : T.Sublist S) : T.length ≤ spanDim n S := by
  have hG : MaximalIndependent n S (basis n S) := basis_maximalIndependent hlen
  exact length_le_of_independent_subset_span (linearIndependent_nodup hG.2.1) hT
    (fun t ht => hG.2.2 t (hTS.subset ht))

/-- The basis is independent. -/
theorem spanDim_basis_independent {n : Nat} {S : Fam} (hlen : AllLen S n) :
    LinearIndependent n (basis n S) := basis_independent hlen

/-- The basis spans `S`. -/
theorem spanDim_basis_span {n : Nat} {S : Fam} (hlen : AllLen S n) :
    ∀ r ∈ S, InSpan n (basis n S) r := basis_maximal hlen
/-! ## Spans are nested by dimension

To compare two spans, a sum of rows that all lie in a span must itself lie in it.
The witness for such a sum is a concatenation of witnesses, and a concatenation
may repeat a vector; over GF(2) the repeated pairs cancel, so it can be replaced
by its parity sublist. That parity sublist is duplicate-free, which is exactly
what `exists_sublist_sumRows_eq` needs. -/

/-- The members occurring an odd number of times: over GF(2) this sublist has
the same sum as `T`, and it is duplicate-free. -/
def parityList (T : Fam) : Fam :=
  match T with
  | [] => []
  | a :: t => if a ∈ parityList t then (parityList t).erase a else a :: parityList t

theorem parityList_nodup (T : Fam) : (parityList T).Nodup := by
  induction T with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      simp only [parityList]
      split
      · exact ih.erase a
      · rename_i hnot
        exact List.nodup_cons.mpr ⟨hnot, ih⟩

theorem parityList_subset (T : Fam) : parityList T ⊆ T := by
  induction T with
  | nil => intro x hx; cases hx
  | cons a t ih =>
      simp only [parityList]
      split
      · exact fun x hx => List.mem_cons_of_mem a (ih (List.erase_subset hx))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih hx')

/-- Over GF(2) a list and its parity sublist have the same sum. -/
theorem sumRows_parityList {n : Nat} {T : Fam} (hlen : AllLen T n) :
    sumRows n (parityList T) = sumRows n T := by
  induction T with
  | nil => rfl
  | cons a t ih =>
      have ht : AllLen t n := fun e he => hlen e (by simp [he])
      have ha : a.length = n := hlen a (by simp)
      have hnd : (parityList t).Nodup := parityList_nodup t
      have hlenP : AllLen (parityList t) n :=
        fun e he => hlen e (List.mem_cons_of_mem a (parityList_subset t he))
      simp only [parityList]
      split
      · rename_i hmem
        have hsum := sumRows_erase_of_mem hnd hmem hlenP
        have h1 : sumRows n (a :: t) = rowAdd a (sumRows n (parityList t)) := by
          rw [sumRows_cons, ih ht]
        have h2 : (sumRows n ((parityList t).erase a)).length = n :=
          sumRows_length (fun e he => hlenP e (List.erase_subset he))
        rw [h1, hsum]
        exact (rowAdd_self_cancel (by rw [ha, h2])).symm
      · rw [sumRows_cons, sumRows_cons, ih ht]

/-- The sublist-sum lemma without a duplicate-free source: the parity sublist of
`M` is duplicate-free, lies in `S` and has the same sum. -/
theorem exists_sublist_sumRows_eq_of_subset {M S : Fam} {n : Nat} (hMS : M ⊆ S)
    (hS : S.Nodup) (hlen : AllLen S n) :
    ∃ U : Fam, U.Sublist S ∧ sumRows n U = sumRows n M := by
  obtain ⟨U, hU, hsum⟩ := exists_sublist_sumRows_eq (M := parityList M) (S := S) (n := n)
    (parityList_nodup M) (fun x hx => hMS (parityList_subset M hx)) hS hlen
  exact ⟨U, hU, hsum.trans (sumRows_parityList (AllLen_subset hlen hMS))⟩

/-- A sum of rows of a span is in the span, for a source list that need not be
duplicate-free. -/
theorem inSpan_sumRows_of_subset {S T : Fam} {n : Nat} (hT : T ⊆ S) (hS : S.Nodup)
    (hlen : AllLen S n) : InSpan n S (sumRows n T) := by
  obtain ⟨U, hU, hsum⟩ := exists_sublist_sumRows_eq_of_subset hT hS hlen
  exact ⟨hlen, U, hU, hsum⟩

/-- Membership in a span is transitive across a family of witnesses. -/
theorem inSpan_trans {n : Nat} {S T : Fam} {v : Vec} (hlenT : AllLen T n) (hT : T.Nodup)
    (hST : ∀ r ∈ S, InSpan n T r) (h : InSpan n S v) : InSpan n T v := by
  obtain ⟨-, U, hU, hsum⟩ := h
  rw [← hsum]
  exact inSpan_sumRows hT hlenT (fun u hu => hST u (hU.subset hu))

/-- If every member of `S` lies in the span of `T`, then the span of `S` is no
larger than the span of `T`. -/
theorem spanDim_le_of_span_subset {n : Nat} {S T : Fam} (hlen : AllLen S n)
    (hlenT : AllLen T n) (h : ∀ r ∈ S, InSpan n T r) : spanDim n S ≤ spanDim n T := by
  have hG : MaximalIndependent n S (basis n S) := basis_maximalIndependent hlen
  have hG' : MaximalIndependent n T (basis n T) := basis_maximalIndependent hlenT
  have hspan : ∀ r ∈ S, InSpan n (basis n T) r := fun r hr =>
    inSpan_trans hG'.2.1.1 (linearIndependent_nodup hG'.2.1) hG'.2.2 (h r hr)
  exact length_le_of_independent_subset_span (linearIndependent_nodup hG'.2.1) hG.2.1
    (fun t ht => hspan t (hG.1.subset ht))

/-- A sublist has no larger span. -/
theorem spanDim_mono {n : Nat} {S T : Fam} (hlen : AllLen T n) (hST : S.Sublist T) :
    spanDim n S ≤ spanDim n T := by
  have hS : AllLen S n := AllLen_sublist hlen hST
  exact spanDim_le_of_span_subset hS hlen (fun r hr => inSpan_of_mem hlen (hST.subset hr))

theorem spanDim_nil (n : Nat) : spanDim n [] = 0 := rfl
/-! ## Columns, and the transpose

The transpose of a matrix is its column family. `column M j` is the `j`-th
column; a row shorter than `j` contributes zero, so every column has length
`M.length` and no length hypothesis is needed to define it. With `AllLen M n`,
transposing twice returns the original matrix (`columns_columns`). -/

/-- The `j`-th column of a family of rows; entries beyond a short row are zero. -/
def column (M : Fam) (j : Nat) : Vec := M.map (fun r => r.getD j GF2.zero)

/-- The `n` columns of a matrix. -/
def columns (M : Fam) (n : Nat) : Fam := (List.range n).map (fun j => column M j)

theorem column_length (M : Fam) (j : Nat) : (column M j).length = M.length :=
  List.length_map _

theorem columns_allLen (M : Fam) (n : Nat) : AllLen (columns M n) M.length := by
  intro c hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
  exact column_length M j

theorem column_mem_columns {M : Fam} {n j : Nat} (hj : j < n) : column M j ∈ columns M n :=
  List.mem_map_of_mem (List.mem_range.mpr hj)

theorem mem_columns {M : Fam} {n : Nat} {c : Vec} :
    c ∈ columns M n ↔ ∃ j, j < n ∧ column M j = c := by
  rw [columns, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.mpr hj, rfl⟩

/-- The `i`-th entry of the `j`-th column is the `j`-th entry of the `i`-th row
(both zero when out of range). -/
theorem getD_column : ∀ (M : Fam) (j i : Nat),
    (column M j).getD i GF2.zero = (M.getD i []).getD j GF2.zero
  | [], _, _ => rfl
  | r :: rs, j, i => by
      cases i with
      | zero => rfl
      | succ k =>
          rw [column, List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
          exact getD_column rs j k

/-- A vector is the list of its own entries: `[v₀, …, v_{n-1}] = v`. -/
theorem map_range_getD {α : Type} (d : α) : ∀ (v : List α),
    (List.range v.length).map (fun j => v.getD j d) = v
  | [] => rfl
  | a :: t => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      have hcomp : ((fun j => (a :: t).getD j d) ∘ Nat.succ) = (fun j => t.getD j d) := by
        funext j
        exact List.getD_cons_succ
      rw [hcomp, map_range_getD d t, List.getD_cons_zero]

/-- With all rows of length `n`, the `i`-th row read through the default is the
row itself. -/
theorem getD_eq_getElem {M : Fam} {i : Nat} (hi : i < M.length) :
    M.getD i [] = M[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem length_getD {M : Fam} {n i : Nat} (hlen : AllLen M n) (hi : i < M.length) :
    (M.getD i []).length = n := by
  rw [getD_eq_getElem hi]
  exact hlen _ (List.getElem_mem hi)

/-- **Double transpose.** Transposing a matrix twice gives it back. -/
theorem columns_columns {M : Fam} {n : Nat} (hlen : AllLen M n) :
    columns (columns M n) M.length = M := by
  have h : ∀ i, i < M.length → column (columns M n) i = M.getD i [] := by
    intro i hi
    rw [column, columns, List.map_map]
    have hcomp : ((fun c => c.getD i GF2.zero) ∘ (fun j => column M j)) =
        (fun j => (M.getD i []).getD j GF2.zero) := by
      funext j
      exact getD_column M j i
    rw [hcomp, ← length_getD hlen hi, map_range_getD, getD_eq_getElem hi]
  calc columns (columns M n) M.length
      = (List.range M.length).map (fun i => M.getD i []) := by
        rw [columns]
        apply List.map_congr_left
        intro i hi
        exact h i (List.mem_range.mp hi)
    _ = M := map_range_getD [] M
