import Archive.LinearAlgebra.GF2Rank
import Archive.ListLemmas
/-!
# GF2Nodup: the solution enumeration has no duplicates

`solveAll` lists the whole solution space, and this file proves it lists every
row at most once (`solveAll_nodup`). The proof is structural in
the number of variables: the free-variable branch doubles every tail by
`zero`/`one` (disjoint pieces), and the pivot branch maps an injective function.
-/

namespace Archive.LinearAlgebra
open GF2

/-- A `flatMap` is duplicate-free when the source list is, every piece is, and
distinct pieces are disjoint. -/
theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a, (f a).Nodup)
    (hdisj : ∀ a b, a ≠ b → ∀ x, x ∈ f a → x ∈ f b → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hf a, ih hl.tail, ?_⟩
      intro x hx y hy
      rw [List.mem_flatMap] at hy
      obtain ⟨b, hb, hby⟩ := hy
      intro hxy
      subst hxy
      exact hdisj a b (fun hc => (List.rel_of_pairwise_cons hl hb) hc) x hx hby

/-- A map is duplicate-free when the function is injective. -/
theorem nodup_map {α β : Type} {l : List α} {f : α → β}
    (hf : ∀ a b, f a = f b → a = b) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hl.tail⟩
      intro hc
      rw [List.mem_map] at hc
      obtain ⟨b, hb, hbe⟩ := hc
      exact (List.rel_of_pairwise_cons hl hb) (hf b a hbe).symm

/-- The solution enumeration never lists the same row twice. -/
theorem solveAll_nodup : ∀ (n : Nat) (S : System), (solveAll n S).Nodup
  | 0, S => by
      rw [solveAll]
      by_cases hc : allRhsZero S
      · rw [ite_eq_left hc]
        exact List.pairwise_singleton _ _
      · rw [ite_eq_right hc]
        exact List.nodup_nil
  | n + 1, S => by
      rw [solveAll]
      cases h : elimStep S with
      | none =>
          apply nodup_flatMap
          · exact solveAll_nodup n (tails S)
          · intro t
            rw [List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, List.nodup_nil⟩
            · intro hc
              have hceq : GF2.zero :: t = GF2.one :: t := by simpa using hc
              exact GF2.zero_ne_one (List.cons.inj hceq).1
            · intro hc
              simp at hc
          · intro t1 t2 hne x hx1 hx2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
            rcases hx1 with hx1 | hx1 <;> rcases hx2 with hx2 | hx2
            · exact hne (List.cons.inj (hx1.symm.trans hx2)).2
            · exact GF2.zero_ne_one (List.cons.inj (hx1.symm.trans hx2)).1
            · exact GF2.zero_ne_one (List.cons.inj (hx1.symm.trans hx2)).1.symm
            · exact hne (List.cons.inj (hx1.symm.trans hx2)).2
      | some pr =>
          obtain ⟨p, others⟩ := pr
          apply nodup_map
          · intro t1 t2 heq
            have h' : GF2.add p.2 (dot p.1.tail t1) :: t1
                = GF2.add p.2 (dot p.1.tail t2) :: t2 := heq
            exact (List.cons.inj h').2
          · exact solveAll_nodup n (tails others)

/-! ## Rank invariance

The rank counts pivots of one particular elimination run. It is nevertheless a
property of the solution set: a consistent system over `n` variables has
`2 ^ (n - rank)` solutions, and powers of two are injective in the exponent.
So any transformation that preserves the solutions preserves the rank. -/

/-- Powers of two are injective in the exponent. -/
theorem pow_two_injective {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ b =>
          rw [Nat.pow_succ'] at h
          omega
  | succ a ih =>
      cases b with
      | zero =>
          rw [Nat.pow_succ'] at h
          omega
      | succ b =>
          rw [Nat.pow_succ', Nat.pow_succ'] at h
          rw [ih (Nat.mul_left_cancel (by decide) h)]

/-- Two systems with the same solutions over `n` variables have solution
enumerations of the same length (both are duplicate-free and list the same rows). -/
theorem solveAll_length_eq_of_solves {n : Nat} {S S' : System} (hlen : AllRowsLen S n)
    (hlen' : AllRowsLen S' n) (h : ∀ x, x.length = n → (Solves S x ↔ Solves S' x)) :
    (solveAll n S).length = (solveAll n S').length := by
  have hsub : ∀ x, x ∈ solveAll n S → x ∈ solveAll n S' := by
    intro x hx
    have hx' := (solveAll_spec hlen).mp hx
    exact (solveAll_spec hlen').mpr ⟨hx'.1, (h x hx'.1).mp hx'.2⟩
  have hsub' : ∀ x, x ∈ solveAll n S' → x ∈ solveAll n S := by
    intro x hx
    have hx' := (solveAll_spec hlen').mp hx
    exact (solveAll_spec hlen).mpr ⟨hx'.1, (h x hx'.1).mpr hx'.2⟩
  exact Nat.le_antisymm
    (Archive.length_le_of_nodup_subset (solveAll_nodup n S) hsub)
    (Archive.length_le_of_nodup_subset (solveAll_nodup n S') hsub')

/-- Rank invariance: for a consistent system the rank is determined by the
solution set, so every solution-preserving transformation preserves it. -/
theorem rank_eq_of_solutions {n : Nat} {S S' : System} (hlen : AllRowsLen S n)
    (hlen' : AllRowsLen S' n) (h : ∀ x, x.length = n → (Solves S x ↔ Solves S' x))
    (hne : ∃ x, x.length = n ∧ Solves S x) : rank n S = rank n S' := by
  have hne' : ∃ x, x.length = n ∧ Solves S' x :=
    hne.elim (fun x hx => ⟨x, hx.1, (h x hx.1).mp hx.2⟩)
  have hlen_eq := solveAll_length_eq_of_solves hlen hlen' h
  rw [solution_count hlen hne, solution_count hlen' hne'] at hlen_eq
  have hp := pow_two_injective hlen_eq
  have h1 := rank_le n S
  have h2 := rank_le n S'
  omega

/-- The consistency premise `hne` of `rank_eq_of_solutions` is necessary. The two
systems `[1·x = 1, 1·x = 0]` and `[0·x = 1]` are both inconsistent (hence have
the same empty solution set) but their pivot ranks are `1` and `0`. Without `hne`
the rank would not be determined by the solution set. -/
theorem rank_eq_of_solutions_consistency_needed :
    ¬ ∀ (S S' : System) (n : Nat), AllRowsLen S n → AllRowsLen S' n →
      (∀ x, x.length = n → (Solves S x ↔ Solves S' x)) → rank n S = rank n S' := by
  intro h
  have hS : AllRowsLen [([GF2.one], GF2.one), ([GF2.one], GF2.zero)] 1 := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  have hS' : AllRowsLen [([GF2.zero], GF2.one)] 1 := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl
    rfl
  have hiff : ∀ x, x.length = 1 →
      (Solves [([GF2.one], GF2.one), ([GF2.one], GF2.zero)] x ↔
       Solves [([GF2.zero], GF2.one)] x) := by
    intro x _
    constructor
    · intro hsol
      exfalso
      have h1 := hsol ([GF2.one], GF2.one) (by simp)
      have h2 := hsol ([GF2.one], GF2.zero) (by simp)
      exact GF2.zero_ne_one (h2.symm.trans h1)
    · intro hsol
      exfalso
      have h1 := hsol ([GF2.zero], GF2.one) (by simp)
      have h0 : dot ([GF2.zero] : Row) x = GF2.zero := by
        cases x <;> rfl
      rw [h0] at h1
      exact GF2.zero_ne_one h1
  have hrank := h _ _ 1 hS hS' hiff
  have hr1 : rank 1 [([GF2.one], GF2.one), ([GF2.one], GF2.zero)] = 1 := by decide
  have hr2 : rank 1 [([GF2.zero], GF2.one)] = 0 := by decide
  rw [hr1, hr2] at hrank
  omega

/-- E2 (permuting the equations) preserves the rank of a consistent system. -/
theorem rank_eq_of_perm {n : Nat} {S T : System} (hlen : AllRowsLen S n)
    (hlen' : AllRowsLen T n) (hperm : S.Perm T)
    (hne : ∃ x, x.length = n ∧ Solves S x) : rank n S = rank n T :=
  rank_eq_of_solutions hlen hlen' (fun _ _ => solves_perm hperm _) hne

/-- E1 for the only invertible scalar: scaling every equation by one preserves
the rank of a consistent system. -/
theorem rank_eq_of_scale_one {n : Nat} {S : System} (hlen : AllRowsLen S n)
    (hne : ∃ x, x.length = n ∧ Solves S x) :
    rank n (S.map (eqScale GF2.one)) = rank n S := by
  have hlen' : AllRowsLen (S.map (eqScale GF2.one)) n := by
    intro g hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    show (eqScale GF2.one e).1.length = n
    rw [eqScale, rowScale_one]
    exact hlen e he
  refine rank_eq_of_solutions hlen' hlen (fun x _ => solves_scale_one S x) ?_
  obtain ⟨x, hx, hsol⟩ := hne
  exact ⟨x, hx, (solves_scale_one S x).mpr hsol⟩

/-- E3 (adding one equation into another) preserves the rank: the two systems
have the same solutions and the operation is its own inverse. -/
theorem rank_eq_of_addEq {n : Nat} {e f : LinEq} (hel : e.1.length = n)
    (hfl : f.1.length = n) (hne : ∃ x, x.length = n ∧ Solves [e, f] x) :
    rank n [eqAdd e f, f] = rank n [e, f] := by
  have hlen1 : AllRowsLen [eqAdd e f, f] n := by
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · show (rowAdd e.1 f.1).length = n
      rw [rowAdd_length (hel.trans hfl.symm), hel]
    · exact hfl
  have hlen2 : AllRowsLen [e, f] n := by
    intro g hg
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hel
    · exact hfl
  have hne1 : ∃ x, x.length = n ∧ Solves [eqAdd e f, f] x := by
    obtain ⟨x, hx, hsol⟩ := hne
    exact ⟨x, hx, (solves_addEq e f x (hel.trans hfl.symm) (hel.trans hx.symm)).mpr hsol⟩
  exact rank_eq_of_solutions hlen1 hlen2
    (fun x hx => solves_addEq e f x (hel.trans hfl.symm) (hel.trans hx.symm)) hne1

/-- The rank is the number of variables minus the binary logarithm of the number
of solutions: rank-nullity read backwards. -/
theorem rank_eq_sub_log2 {n : Nat} {S : System} (hlen : AllRowsLen S n)
    (hne : ∃ x, x.length = n ∧ Solves S x) {k : Nat} (hk : (solveAll n S).length = 2 ^ k) :
    rank n S = n - k := by
  have h := solution_count hlen hne
  rw [hk] at h
  have h' := pow_two_injective h
  have hle := rank_le n S
  omega

/-! ## The enumeration is canonical, as a set and as a list

`solveAll` returns a specific order (free branch `zero` before `one`, pivot branch
in tail order). `solveAll_spec` and `solveAll_nodup` characterize the *set*, so the
first canonical statement is that solution-equivalent systems enumerate
permutations of each other (`solveAll_perm_of_solves`). The order turns out to be
canonical as well: `solveAll n S` is the fixed enumeration `allRows n` filtered by
the solution predicate, so the two enumerations are in fact equal
(`solveAll_eq_of_solves`, in the next section).
-/

/-- Moving one element of a list to the front is a permutation. -/
theorem perm_append_cons {α : Type} (s : List α) (a : α) (u : List α) :
    (s ++ a :: u).Perm (a :: (s ++ u)) := by
  induction s with
  | nil => exact List.Perm.refl _
  | cons b s ih =>
      exact (List.Perm.cons b ih).trans (List.Perm.swap a b (s ++ u))

/-- A duplicate-free list with the same members as another duplicate-free list is
a permutation of it. -/
theorem perm_of_nodup_of_mem_iff {α : Type} {l₁ l₂ : List α} (h₁ : l₁.Nodup)
    (h₂ : l₂.Nodup) (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      have h2 : l₂ = [] := by
        cases l₂ with
        | nil => rfl
        | cons a t => exact absurd ((h a).mpr (by simp)) (by simp)
      rw [h2]
  | cons a t ih =>
      have hat : a ∉ t := (List.nodup_cons.mp h₁).1
      have ht : t.Nodup := (List.nodup_cons.mp h₁).2
      obtain ⟨s, u, rfl⟩ := List.mem_iff_append.mp ((h a).mp (by simp))
      have h₂' : (s ++ u).Nodup :=
        (List.nodup_cons.mp ((perm_append_cons s a u).nodup h₂)).2
      have hns : a ∉ s := fun hc =>
        (List.nodup_append.mp h₂).2.2 a hc a (by simp) rfl
      have hnu : a ∉ u := (List.nodup_cons.mp (List.nodup_append.mp h₂).2.1).1
      have hm : ∀ x, x ∈ t ↔ x ∈ s ++ u := by
        intro x
        constructor
        · intro hx
          have hx' : x ∈ s ++ a :: u := (h x).mp (List.mem_cons_of_mem a hx)
          rcases List.mem_append.mp hx' with h' | h'
          · exact List.mem_append_left u h'
          · rcases List.mem_cons.mp h' with rfl | h''
            · exact absurd hx hat
            · exact List.mem_append_right s h''
        · intro hx
          have hx' : x ∈ s ++ a :: u := by
            rcases List.mem_append.mp hx with h' | h'
            · exact List.mem_append_left _ h'
            · exact List.mem_append_right _ (List.mem_cons_of_mem a h')
          have hxl : x ∈ a :: t := (h x).mpr hx'
          rcases List.mem_cons.mp hxl with rfl | h''
          · exfalso
            rcases List.mem_append.mp hx with h' | h'
            · exact hns h'
            · exact hnu h'
          · exact h''
      exact (List.Perm.cons a (ih ht h₂' hm)).trans (perm_append_cons s a u).symm

/-- **Set form**: two systems with the same solution set over `n` variables
enumerate the same rows up to order. `Nodup` plus equal membership turns the
equality of sets into a `Perm`; the stronger exact order equality is
`solveAll_eq_of_solves`. -/
theorem solveAll_perm_of_solves {n : Nat} {S S' : System} (hlen : AllRowsLen S n)
    (hlen' : AllRowsLen S' n) (h : ∀ x, x.length = n → (Solves S x ↔ Solves S' x)) :
    (solveAll n S).Perm (solveAll n S') :=
  perm_of_nodup_of_mem_iff (solveAll_nodup n S) (solveAll_nodup n S') (fun x => by
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := (solveAll_spec hlen).mp hx
      exact (solveAll_spec hlen').mpr ⟨hx1, (h x hx1).mp hx2⟩
    · intro hx
      obtain ⟨hx1, hx2⟩ := (solveAll_spec hlen').mp hx
      exact (solveAll_spec hlen).mpr ⟨hx1, (h x hx1).mpr hx2⟩)

/-! ## The enumeration order is canonical after all (order form)

The set-level statement above is not the end of the story: `solveAll`'s order is
*not* an artifact of the elimination run. `solveAll n S` is exactly the fixed
enumeration `allRows n` filtered by the solution predicate, so two systems with
the same solution set list their solutions in the same order
(`solveAll_eq_of_solves`), which is strictly stronger than the `Perm` statement.
-/

/-- The dot product ignores the assignment past the row: the empty assignment pairs to zero. -/
theorem dot_nil_right (r : Row) : dot r [] = GF2.zero := by
  unfold dot
  rw [List.zipWith_nil_right]
  rfl

/-- All rows of length `n`, in the order `solveAll` produces for the full space. -/
def allRows : Nat → List Row
  | 0 => [[]]
  | n + 1 => (allRows n).flatMap (fun t => [GF2.zero :: t, GF2.one :: t])

theorem mem_allRows {n : Nat} {x : Row} : x ∈ allRows n ↔ x.length = n := by
  induction n generalizing x with
  | zero =>
      cases x with
      | nil => simp [allRows]
      | cons a t => simp [allRows]
  | succ n ih =>
      rw [allRows, List.mem_flatMap]
      constructor
      · rintro ⟨t, ht, hx⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp [ih.mp ht]
      · intro hx
        cases x with
        | nil => simp at hx
        | cons a t =>
            have ht : t.length = n := by simpa using hx
            refine ⟨t, ih.mpr ht, ?_⟩
            rcases GF2.eq_zero_or_one a with rfl | rfl
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-- Boolean form of `Solves`, matching `allRhsZero` at the empty assignment. -/
def solvesBool (S : System) (x : Row) : Bool := S.all (fun e => e.2 == dot e.1 x)

theorem solvesBool_eq_true {S : System} {x : Row} : solvesBool S x = true ↔ Solves S x := by
  rw [solvesBool, List.all_eq_true]
  constructor
  · intro h e he
    exact (beq_iff_eq.mp (h e he)).symm
  · intro h e he
    exact beq_iff_eq.mpr (h e he).symm

theorem filter_flatMap_enum {α β : Type} (l : List α) (g : α → List β) (p : β → Bool) :
    (l.flatMap g).filter p = l.flatMap (fun a => (g a).filter p) := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, List.filter_append, List.flatMap_cons, ih]

theorem flatMap_ite {α β : Type} (l : List α) (q : α → Bool) (g : α → List β) :
    l.flatMap (fun a => if q a then g a else []) = (l.filter q).flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      cases h : q a
      · rw [ite_eq_right (by simp), ite_eq_right (by simp)]
        rfl
      · rw [ite_eq_left (by simp), ite_eq_left (by simp), List.flatMap_cons]

theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem flatMap_singleton_map {α β : Type} (l : List α) (f : α → β) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl

/-- In the free-variable branch both extensions of a tail solve, so the pair
filter keeps both. -/
theorem filter_pair_free {S : System} {n : Nat} (hlen : AllRowsLen S (n + 1))
    (hno : NoHeadOne S) (t : Row) :
    [GF2.zero :: t, GF2.one :: t].filter (solvesBool S) =
      if solvesBool (tails S) t then [GF2.zero :: t, GF2.one :: t] else [] := by
  have hb : ∀ d : GF2, solvesBool S (d :: t) = solvesBool (tails S) t := by
    intro d
    rw [Bool.eq_iff_iff, solvesBool_eq_true, solvesBool_eq_true]
    exact solves_tails_none hlen hno d t
  rw [show [GF2.zero :: t, GF2.one :: t] = (GF2.zero :: t) :: [(GF2.one :: t)] from rfl,
    List.filter_cons, List.filter_cons, List.filter_nil, hb GF2.zero, hb GF2.one]
  cases solvesBool (tails S) t <;> rfl

/-- In the pivot branch exactly one extension of a tail solves, and it is the
determined pivot value, so the pair filter keeps exactly that one. -/
theorem filter_pair_pivot {S : System} {n : Nat} {p : LinEq} {others : System}
    (hlen : AllRowsLen S (n + 1)) (hEc : elimCol S = p :: others)
    (hp : p.1.head? = some GF2.one) (hno : NoHeadOne others)
    (hol : AllRowsLen others (n + 1)) (t : Row) (ht : t.length = n) :
    [GF2.zero :: t, GF2.one :: t].filter (solvesBool S) =
      if solvesBool (tails others) t then [GF2.add p.2 (dot p.1.tail t) :: t] else [] := by
  have hsolve : ∀ d : GF2, Solves S (d :: t) ↔
      d = GF2.add p.2 (dot p.1.tail t) ∧ Solves (tails others) t := by
    intro d
    rw [solves_elimCol' S (d :: t) (n + 1) hlen (by simp [ht]), hEc]
    exact solves_tails_some hp hno hol d t
  have hb : ∀ d : GF2, solvesBool S (d :: t) =
      ((d == GF2.add p.2 (dot p.1.tail t)) && solvesBool (tails others) t) := by
    intro d
    have h1 : solvesBool S (d :: t) = true ↔
        ((d == GF2.add p.2 (dot p.1.tail t)) && solvesBool (tails others) t) = true := by
      rw [Bool.and_eq_true]
      constructor
      · intro hh
        have hs := (hsolve d).mp (solvesBool_eq_true.mp hh)
        exact ⟨beq_iff_eq.mpr hs.1, solvesBool_eq_true.mpr hs.2⟩
      · rintro ⟨hd, hq⟩
        exact solvesBool_eq_true.mpr ((hsolve d).mpr ⟨beq_iff_eq.mp hd, solvesBool_eq_true.mp hq⟩)
    exact Bool.eq_iff_iff.mpr h1
  rw [show [GF2.zero :: t, GF2.one :: t] = (GF2.zero :: t) :: [(GF2.one :: t)] from rfl,
    List.filter_cons, List.filter_cons, List.filter_nil, hb GF2.zero, hb GF2.one]
  rcases GF2.eq_zero_or_one (GF2.add p.2 (dot p.1.tail t)) with hd | hd
  · rw [hd]
    cases solvesBool (tails others) t <;> rfl
  · rw [hd]
    cases solvesBool (tails others) t <;> rfl

/-- **Canonical order**: `solveAll` is exactly the fixed enumeration `allRows`
filtered by the solution predicate, so its order is the restriction of a fixed
order and hence determined by the solution set. -/
theorem solveAll_eq_filter {n : Nat} {S : System} (hlen : AllRowsLen S n) :
    solveAll n S = (allRows n).filter (solvesBool S) := by
  induction n generalizing S with
  | zero =>
      rw [solveAll, allRows]
      have h0 : solvesBool S [] = allRhsZero S := by
        rw [Bool.eq_iff_iff, solvesBool_eq_true, allRhsZero_eq_true]
        constructor
        · intro h e he
          exact (h e he).symm.trans (dot_nil_right e.1)
        · intro h e he
          exact (dot_nil_right e.1).trans (h e he).symm
      simp only [List.filter_cons, List.filter_nil]
      rw [h0]
  | succ n ih =>
      cases h : elimStep S with
      | none =>
          have hno : NoHeadOne S := takePivot_none_head (takePivot_eq_none_of_elimStep_none h)
          have hdef : solveAll (n + 1) S =
              (solveAll n (tails S)).flatMap (fun t => [GF2.zero :: t, GF2.one :: t]) := by
            rw [solveAll, h]
          rw [hdef, allRows, filter_flatMap_enum, ih (AllRowsLen_tails hlen)]
          rw [flatMap_congr (f := fun t => [GF2.zero :: t, GF2.one :: t].filter (solvesBool S))
            (g := fun t => if solvesBool (tails S) t then [GF2.zero :: t, GF2.one :: t] else [])
            (fun t _ => filter_pair_free hlen hno t)]
          rw [flatMap_ite]
      | some pr =>
          obtain ⟨p, others⟩ := pr
          obtain ⟨hp, hno, others0, htake, hmap⟩ := elimStep_some_spec h
          have hEc : elimCol S = p :: others := by rw [elimCol, h]
          have hS' : AllRowsLen (elimCol S) (n + 1) := AllRowsLen_elimCol hlen
          rw [hEc] at hS'
          have hol : AllRowsLen others (n + 1) := fun e he => hS' e (List.mem_cons_of_mem _ he)
          have hdef : solveAll (n + 1) S =
              (solveAll n (tails others)).map
                (fun t => GF2.add p.2 (dot p.1.tail t) :: t) := by
            rw [solveAll, h]
          rw [hdef, allRows, filter_flatMap_enum, ih (AllRowsLen_tails hol)]
          rw [flatMap_congr (f := fun t => [GF2.zero :: t, GF2.one :: t].filter (solvesBool S))
            (g := fun t => if solvesBool (tails others) t
              then [GF2.add p.2 (dot p.1.tail t) :: t] else [])
            (fun t ht => filter_pair_pivot hlen hEc hp hno hol t (mem_allRows.mp ht))]
          rw [flatMap_ite, flatMap_singleton_map]

/-- **Order form**: two systems with the same solution set over `n` variables
enumerate their solutions in exactly the same order. -/
theorem solveAll_eq_of_solves {n : Nat} {S S' : System} (hlen : AllRowsLen S n)
    (hlen' : AllRowsLen S' n) (h : ∀ x, x.length = n → (Solves S x ↔ Solves S' x)) :
    solveAll n S = solveAll n S' := by
  rw [solveAll_eq_filter hlen, solveAll_eq_filter hlen']
  apply List.filter_congr
  intro x hx
  rw [mem_allRows] at hx
  rw [Bool.eq_iff_iff, solvesBool_eq_true, solvesBool_eq_true]
  exact h x hx

/-! ## Set-level cardinality

`solution_count` is a statement about `List.length`. The set-level cardinality of
the solution space is the same number, stated without a `Finset`/`Set` library:
every duplicate-free list that enumerates exactly the solutions has
`2 ^ (n - rank)` elements. This is equivalent to the list-level theorem because
any such list is a `Perm` of `solveAll`.
-/

/-- **The set-level form of rank-nullity.** Any duplicate-free list enumerating
the solution set - not just `solveAll` - has `2 ^ (n - rank)` elements. -/
theorem solution_count_set {n : Nat} {S : System} (hlen : AllRowsLen S n)
    (hne : ∃ x, x.length = n ∧ Solves S x) {L : List Row} (hnd : L.Nodup)
    (hL : ∀ x, x ∈ L ↔ x.length = n ∧ Solves S x) :
    L.length = 2 ^ (n - rank n S) := by
  have hperm : L.Perm (solveAll n S) :=
    perm_of_nodup_of_mem_iff hnd (solveAll_nodup n S)
      (fun x => (hL x).trans (solveAll_spec hlen).symm)
  rw [hperm.length_eq, solution_count hlen hne]

/-- **The set-level cardinality statement is equivalent to the list-level one.**
Forward: instantiate `L = solveAll n S`. Backward: any
duplicate-free enumeration is a `Perm` of `solveAll`, and a permutation preserves
the length. The right-hand side is exactly the conclusion of `solution_count`. -/
theorem solution_count_set_iff {n : Nat} {S : System} (hlen : AllRowsLen S n) :
    (∀ L : List Row, L.Nodup → (∀ x, x ∈ L ↔ x.length = n ∧ Solves S x) →
        L.length = 2 ^ (n - rank n S)) ↔
      (solveAll n S).length = 2 ^ (n - rank n S) := by
  constructor
  · intro h
    exact h (solveAll n S) (solveAll_nodup n S) (fun x => solveAll_spec hlen (x := x))
  · intro h L hnd hL
    have hperm : L.Perm (solveAll n S) :=
      perm_of_nodup_of_mem_iff hnd (solveAll_nodup n S)
        (fun x => (hL x).trans (solveAll_spec hlen).symm)
    rw [hperm.length_eq, h]

/-- The `Perm` form of the set-level cardinality: any duplicate-free list that is
a permutation of `solveAll` has `2 ^ (n - rank)` elements. -/
theorem solution_count_perm {n : Nat} {S : System} (hlen : AllRowsLen S n)
    (hne : ∃ x, x.length = n ∧ Solves S x) {L : List Row} (hperm : L.Perm (solveAll n S)) :
    L.length = 2 ^ (n - rank n S) := by
  rw [hperm.length_eq, solution_count hlen hne]


end Archive.LinearAlgebra