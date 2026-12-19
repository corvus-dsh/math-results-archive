import Archive.Combinatorics.BrambleInducedConnected
/-!
# The grid bramble: order `k` in the `k × k` grid

This is the construction behind the statement "grid minor implies width at
least `k - 1`". The bramble is the family of *crosses*: the union of a row
and a column of the `k × k` grid. Every two crosses meet (the row of one meets
the column of the other), so the family is pairwise touching, and every hitting
set has at least `k` vertices: if it misses a row it must meet every column, and
otherwise it meets every row.

The grid lives on `Nat × Nat`, restricted by `InBox k p := p.1 < k ∧ p.2 < k`.
The vertex type is infinite, which is fine for the bramble and its order
(`OrderAtLeast` quantifies over hitting sets, not over an enumeration); the
width bound additionally needs an enumeration `σ` of *all* vertices, so it
needs a finite vertex type, developed below.

Contents:

* `InBox`, `GridAdj`, `gridGraph` - the `k × k` grid;
* `row`, `col`, `cross` - the crosses, with membership lemmas;
* `row_walk`, `col_walk`, `to_center`, `cross_walkConnected` - a cross is walk
  connected inside itself;
* `cross_touches`, `gridParts`, `gridBramble` - the bramble;
* `length_le_of_subset_of_nodup_left`, `length_le_of_forall_exists_label`,
  `order_gridBramble` - the order is at least `k`.
-/

namespace Archive.Combinatorics
universe u

/- Everything about the grid lives in its own namespace so that the generic
names (`cross`, `row`, `col`, `to_center`, ...) do not collide with the rest of
`Archive.Combinatorics`. -/
namespace Grid

/-! ## The grid graph -/

/-- Points of the `k × k` grid inside `Nat × Nat`. -/
abbrev InBox (k : Nat) (p : Nat × Nat) : Prop := p.1 < k ∧ p.2 < k

/-- Manhattan adjacency of grid points: they differ by one in exactly one
coordinate and agree in the other. -/
def GridAdj (p q : Nat × Nat) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
  (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

theorem gridAdj_symm (p q : Nat × Nat) : GridAdj p q → GridAdj q p := by
  rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

/-- The `k × k` grid graph. Vertices outside the box are isolated. -/
def gridGraph (k : Nat) : SimpleGraph (Nat × Nat) where
  Adj p q := InBox k p ∧ InBox k q ∧ GridAdj p q
  symm := by
    rintro p q ⟨hp, hq, h⟩
    exact ⟨hq, hp, gridAdj_symm p q h⟩

instance gridGraphDecidableRel (k : Nat) : DecidableRel (gridGraph k).Adj :=
  fun p q => by
    unfold gridGraph InBox GridAdj
    infer_instance

/-! ## Rows, columns and crosses -/

/-- Row `i`: the points `(i, j)` with `j < k`. -/
def row (k i : Nat) : List (Nat × Nat) := (List.range k).map (fun j => (i, j))

/-- Column `j`: the points `(i, j)` with `i < k`. -/
def col (k j : Nat) : List (Nat × Nat) := (List.range k).map (fun i => (i, j))

/-- The cross at `(i, j)`: row `i` together with column `j`. -/
def cross (k i j : Nat) : List (Nat × Nat) := row k i ++ col k j

theorem mem_row {k i : Nat} {p : Nat × Nat} :
    p ∈ row k i ↔ p.1 = i ∧ p.2 < k := by
  constructor
  · intro h
    rw [row, List.mem_map] at h
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨rfl, List.mem_range.mp hj⟩
  · rintro ⟨h1, h2⟩
    rw [row, List.mem_map]
    exact ⟨p.2, List.mem_range.mpr h2, Prod.ext h1.symm rfl⟩

theorem mem_col {k j : Nat} {p : Nat × Nat} :
    p ∈ col k j ↔ p.2 = j ∧ p.1 < k := by
  constructor
  · intro h
    rw [col, List.mem_map] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨rfl, List.mem_range.mp hi⟩
  · rintro ⟨h1, h2⟩
    rw [col, List.mem_map]
    exact ⟨p.1, List.mem_range.mpr h2, Prod.ext rfl h1.symm⟩

theorem mem_cross {k i j : Nat} {p : Nat × Nat} :
    p ∈ cross k i j ↔ (p.1 = i ∧ p.2 < k) ∨ (p.2 = j ∧ p.1 < k) := by
  rw [cross, List.mem_append, mem_row, mem_col]

/-! ## The cross is connected inside itself -/

theorem gridGraph_adj_row {k i a : Nat} (hi : i < k) (ha : a + 1 < k) :
    (gridGraph k).Adj (i, a) (i, a + 1) := by
  have ha' : a < k := by omega
  refine ⟨⟨hi, ha'⟩, ⟨hi, ha⟩, ?_⟩
  exact Or.inl ⟨rfl, Or.inl rfl⟩

theorem gridGraph_adj_col {k j a : Nat} (hj : j < k) (ha : a + 1 < k) :
    (gridGraph k).Adj (a, j) (a + 1, j) := by
  have ha' : a < k := by omega
  refine ⟨⟨ha', hj⟩, ⟨ha, hj⟩, ?_⟩
  exact Or.inr ⟨rfl, Or.inl rfl⟩

/-- Walk along a row from `(i, a)` to `(i, a + m)`, as long as both stay in the
box. -/
theorem row_walk_add {k i a m : Nat} (hi : i < k) (hm : a + m < k) :
    Walk (gridGraph k) (i, a) (i, a + m) := by
  induction m with
  | zero => exact Walk.nil _
  | succ m ih =>
      have hm' : a + m < k := by omega
      have hstep : (gridGraph k).Adj (i, a + m) (i, a + m + 1) :=
        gridGraph_adj_row hi (by omega)
      have hw : Walk (gridGraph k) (i, a) (i, a + m + 1) :=
        Walk.trans (ih hm') (Walk.cons hstep (Walk.nil _))
      show Walk (gridGraph k) (i, a) (i, a + (m + 1))
      rw [Nat.add_succ]
      exact hw

/-- Walk along a row between two points of the row. -/
theorem row_walk {k i a b : Nat} (hi : i < k) (ha : a < k) (hb : b < k) (h : a ≤ b) :
    Walk (gridGraph k) (i, a) (i, b) := by
  have hm : a + (b - a) < k := by omega
  have hw := row_walk_add (k := k) (i := i) (a := a) (m := b - a) hi hm
  rwa [Nat.add_sub_of_le h] at hw

/-- Walk along a column between two points of the column. -/
theorem col_walk {k j a b : Nat} (hj : j < k) (ha : a < k) (hb : b < k) (h : a ≤ b) :
    Walk (gridGraph k) (a, j) (b, j) := by
  induction b with
  | zero =>
      have h0 : a = 0 := Nat.le_zero.mp h
      rw [h0]
      exact Walk.nil _
  | succ b ih =>
      by_cases hab : a ≤ b
      · have hw := ih (by omega) hab
        have hstep : (gridGraph k).Adj (b, j) (b + 1, j) :=
          gridGraph_adj_col hj (by omega)
        exact Walk.trans hw (Walk.cons hstep (Walk.nil _))
      · have h1 : a = b + 1 := by omega
        rw [h1]
        exact Walk.nil _

/-- Every point of a cross walks to the centre `(i, j)`. -/
theorem to_center {k i j : Nat} (hi : i < k) (hj : j < k) {u : Nat × Nat}
    (hu : u ∈ cross k i j) : Walk (gridGraph k) u (i, j) := by
  rcases mem_cross.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu' : u = (i, u.2) := Prod.ext h1 rfl
    rw [hu']
    rcases Nat.le_total u.2 j with hle | hle
    · exact row_walk hi h2 hj hle
    · exact Walk.symm (row_walk hi hj h2 hle)
  · have hu' : u = (u.1, j) := Prod.ext rfl h1
    rw [hu']
    rcases Nat.le_total u.1 i with hle | hle
    · exact col_walk hj h2 hi hle
    · exact Walk.symm (col_walk hj hi h2 hle)

/-- A cross is walk connected. -/
theorem cross_walkConnected {k i j : Nat} (hi : i < k) (hj : j < k) :
    WalkConnected (gridGraph k) (cross k i j) := by
  intro u hu v hv
  exact Walk.trans (to_center hi hj hu) (Walk.symm (to_center hi hj hv))

/-! ## The grid bramble -/

/-- Two crosses meet: `(i, j')` lies in row `i` of the first and column `j'` of
the second. -/
theorem cross_touches {k i j i' j' : Nat} (hi : i < k) (hj : j < k) (hi' : i' < k)
    (hj' : j' < k) : Touches (gridGraph k) (cross k i j) (cross k i' j') :=
  Or.inl ⟨(i, j'),
    mem_cross.mpr (Or.inl ⟨rfl, hj'⟩),
    mem_cross.mpr (Or.inr ⟨rfl, hi⟩)⟩

/-- The centre of a cross is in it. -/
theorem cross_mem_center {k i j : Nat} (hi : i < k) (hj : j < k) :
    (i, j) ∈ cross k i j :=
  mem_cross.mpr (Or.inl ⟨rfl, hj⟩)

/-- A cross is nonempty when the grid is. -/
theorem cross_ne_nil {k i j : Nat} (hk : 0 < k) : cross k i j ≠ [] := by
  intro h
  have hmem : (i, 0) ∈ cross k i j := mem_cross.mpr (Or.inl ⟨rfl, hk⟩)
  rw [h] at hmem
  exact List.not_mem_nil hmem

/-- All crosses of the `k × k` grid. -/
def gridParts (k : Nat) : List (List (Nat × Nat)) :=
  (List.range k).flatMap (fun i => (List.range k).map (fun j => cross k i j))

theorem mem_gridParts {k : Nat} {b : List (Nat × Nat)} :
    b ∈ gridParts k ↔ ∃ i j, i < k ∧ j < k ∧ b = cross k i j := by
  rw [gridParts, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hmem⟩
    rw [List.mem_map] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    exact ⟨i, j, List.mem_range.mp hi, List.mem_range.mp hj, rfl⟩
  · rintro ⟨i, j, hi, hj, rfl⟩
    exact ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

/-- The grid bramble: all crosses. -/
def gridBramble (k : Nat) (hk : 0 < k) : Bramble (gridGraph k) where
  parts := gridParts k
  nonempty b hb := by
    obtain ⟨i, j, _, _, rfl⟩ := mem_gridParts.mp hb
    exact cross_ne_nil hk
  connected b hb := by
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_gridParts.mp hb
    exact cross_walkConnected hi hj
  touching a ha b hb _ := by
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_gridParts.mp ha
    obtain ⟨i', j', hi', hj', rfl⟩ := mem_gridParts.mp hb
    exact cross_touches hi hj hi' hj'

/-! ## The order is at least `k` -/

/-- A duplicate-free list contained in another is no longer. -/
theorem length_le_of_subset_of_nodup_left {α : Type u} [DecidableEq α] :
    ∀ {A B : List α}, A.Nodup → (∀ x, x ∈ A → x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: A', B, hA, h => by
      rw [List.nodup_cons] at hA
      obtain ⟨haA, hA'⟩ := hA
      have haB : a ∈ B := h _ List.mem_cons_self
      have hsub : ∀ z, z ∈ A' → z ∈ removeAll a B := by
        intro z hz
        rw [mem_removeAll]
        exact ⟨h _ (List.mem_cons_of_mem a hz), fun hza => haA (hza ▸ hz)⟩
      have ih := length_le_of_subset_of_nodup_left hA' hsub
      have hlt := length_removeAll_lt haB
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)

/-- Mapping an injective-on-`l` function preserves duplicate-freeness. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hl.2 (fun b hb c hc =>
        hinj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))⟩
      intro h
      rw [List.mem_map] at h
      obtain ⟨b, hb, hfb⟩ := h
      have hab : a = b := hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hfb.symm
      exact hl.1 (hab.symm ▸ hb)

/-- If every `j < k` labels an element of `S`, then `S` has at least `k`
elements. -/
theorem length_le_of_forall_exists_label {k : Nat} {S : List (Nat × Nat)}
    (label : Nat × Nat → Nat) (h : ∀ j, j < k → ∃ v, v ∈ S ∧ label v = j) :
    k ≤ S.length := by
  classical
  let f : Nat → Nat × Nat :=
    fun j => if hj : j < k then Classical.choose (h j hj) else (0, 0)
  have hf_mem : ∀ j, j < k → f j ∈ S := by
    intro j hj
    have hdef : f j = Classical.choose (h j hj) := by
      show (if hj' : j < k then Classical.choose (h j hj') else (0, 0)) = _
      rw [dif_pos hj]
    rw [hdef]
    exact (Classical.choose_spec (h j hj)).1
  have hf_label : ∀ j, j < k → label (f j) = j := by
    intro j hj
    have hdef : f j = Classical.choose (h j hj) := by
      show (if hj' : j < k then Classical.choose (h j hj') else (0, 0)) = _
      rw [dif_pos hj]
    rw [hdef]
    exact (Classical.choose_spec (h j hj)).2
  have hnodup : ((List.range k).map f).Nodup := by
    refine nodup_map_of_inj List.nodup_range (fun a ha b hb hab => ?_)
    have ha' : a < k := List.mem_range.mp ha
    have hb' : b < k := List.mem_range.mp hb
    have h1 : label (f a) = a := hf_label a ha'
    have h2 : label (f b) = b := hf_label b hb'
    rw [hab] at h1
    omega
  have hsub : ∀ x, x ∈ (List.range k).map f → x ∈ S := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    exact hf_mem j (List.mem_range.mp hj)
  have hlen := length_le_of_subset_of_nodup_left hnodup hsub
  simpa using hlen

/-- The grid bramble has order at least `k`. -/
theorem order_gridBramble {k : Nat} (hk : 0 < k) :
    OrderAtLeast (gridBramble k hk) k := by
  intro S hS
  by_cases hmiss : ∃ i, i < k ∧ ∀ p, p ∈ S → p.1 ≠ i
  · obtain ⟨i, hi, hno⟩ := hmiss
    refine length_le_of_forall_exists_label Prod.snd (fun j hj => ?_)
    have hhit := hS (cross k i j) (mem_gridParts.mpr ⟨i, j, hi, hj, rfl⟩)
    obtain ⟨v, hv, hvS⟩ := hhit
    rcases mem_cross.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 (hno v hvS)
    · exact ⟨v, hvS, h1⟩
  · have hall : ∀ i, i < k → ∃ p, p ∈ S ∧ p.1 = i := by
      intro i hi
      by_cases hex : ∃ p, p ∈ S ∧ p.1 = i
      · exact hex
      · exact absurd ⟨i, hi, fun p hp hpi => hex ⟨p, hp, hpi⟩⟩ hmiss
    exact length_le_of_forall_exists_label Prod.fst hall

/-! ## Walks as vertex lists: the crosses are induced connected

`InducedConnected` (in `BrambleInducedConnected.lean`) is stated for walks as vertex lists
(`ChainAdj`), not for the `Walk` inductive. This section builds the explicit
lists along a row / column. -/

/-- The points visited walking from `(i, a)` along row `i` for `m` steps:
`[(i,a), (i,a+1), …, (i,a+m)]`. -/
def rowList (i a : Nat) : Nat → List (Nat × Nat)
  | 0 => [(i, a)]
  | m + 1 => (i, a) :: rowList i (a + 1) m

/-- The same for a column. -/
def colList (j a : Nat) : Nat → List (Nat × Nat)
  | 0 => [(a, j)]
  | m + 1 => (a, j) :: colList j (a + 1) m

@[simp] theorem rowList_zero (i a : Nat) : rowList i a 0 = [(i, a)] := rfl
@[simp] theorem rowList_succ (i a m : Nat) :
    rowList i a (m + 1) = (i, a) :: rowList i (a + 1) m := rfl
@[simp] theorem colList_zero (j a : Nat) : colList j a 0 = [(a, j)] := rfl
@[simp] theorem colList_succ (j a m : Nat) :
    colList j a (m + 1) = (a, j) :: colList j (a + 1) m := rfl

theorem getLast?_cons_of_ne_nil {α : Type u} {x : α} {t : List α} (h : t ≠ []) :
    (x :: t).getLast? = t.getLast? := by
  cases t with
  | nil => exact absurd rfl h
  | cons y t => rfl

theorem rowList_head (i a m : Nat) : (rowList i a m).head? = some (i, a) := by
  cases m with
  | zero => rfl
  | succ m => rfl

theorem colList_head (j a m : Nat) : (colList j a m).head? = some (a, j) := by
  cases m with
  | zero => rfl
  | succ m => rfl

theorem rowList_ne_nil (i a m : Nat) : rowList i a m ≠ [] := by
  cases m with
  | zero => exact List.cons_ne_nil _ _
  | succ m => exact List.cons_ne_nil _ _

theorem colList_ne_nil (j a m : Nat) : colList j a m ≠ [] := by
  cases m with
  | zero => exact List.cons_ne_nil _ _
  | succ m => exact List.cons_ne_nil _ _

theorem rowList_getLast (i a : Nat) :
    ∀ m, (rowList i a m).getLast? = some (i, a + m)
  | 0 => rfl
  | m + 1 => by
      rw [rowList_succ, getLast?_cons_of_ne_nil (rowList_ne_nil _ _ _),
        rowList_getLast i (a + 1) m]
      rw [Nat.add_right_comm]
      rfl

theorem colList_getLast (j a : Nat) :
    ∀ m, (colList j a m).getLast? = some (a + m, j)
  | 0 => rfl
  | m + 1 => by
      rw [colList_succ, getLast?_cons_of_ne_nil (colList_ne_nil _ _ _),
        colList_getLast j (a + 1) m]
      rw [Nat.add_right_comm]
      rfl

theorem rowList_chainAdj {k i a : Nat} (hi : i < k) :
    ∀ m, a + m < k → ChainAdj (gridGraph k) (rowList i a m)
  | 0, _ => trivial
  | 1, h => by
      exact ⟨Or.inr (gridGraph_adj_row hi (by omega)), trivial⟩
  | m + 2, h => by
      have hstep : (gridGraph k).Adj (i, a) (i, a + 1) :=
        gridGraph_adj_row hi (by omega)
      have ih : ChainAdj (gridGraph k) (rowList i (a + 1) (m + 1)) :=
        rowList_chainAdj hi (m + 1) (by omega)
      exact ⟨Or.inr hstep, ih⟩

theorem colList_chainAdj {k j a : Nat} (hj : j < k) :
    ∀ m, a + m < k → ChainAdj (gridGraph k) (colList j a m)
  | 0, _ => trivial
  | 1, h => by
      exact ⟨Or.inr (gridGraph_adj_col hj (by omega)), trivial⟩
  | m + 2, h => by
      have hstep : (gridGraph k).Adj (a, j) (a + 1, j) :=
        gridGraph_adj_col hj (by omega)
      have ih : ChainAdj (gridGraph k) (colList j (a + 1) (m + 1)) :=
        colList_chainAdj hj (m + 1) (by omega)
      exact ⟨Or.inr hstep, ih⟩

theorem rowList_mem {i a m : Nat} {p : Nat × Nat} (h : p ∈ rowList i a m) : p.1 = i := by
  induction m generalizing a with
  | zero =>
      rw [rowList_zero, List.mem_singleton] at h
      rw [h]
  | succ m ih =>
      rw [rowList_succ, List.mem_cons] at h
      rcases h with h | h
      · rw [h]
      · exact ih (a := a + 1) h

theorem colList_mem {j a m : Nat} {p : Nat × Nat} (h : p ∈ colList j a m) : p.2 = j := by
  induction m generalizing a with
  | zero =>
      rw [colList_zero, List.mem_singleton] at h
      rw [h]
  | succ m ih =>
      rw [colList_succ, List.mem_cons] at h
      rcases h with h | h
      · rw [h]
      · exact ih (a := a + 1) h

/-- Exact membership in a row walk. -/
theorem mem_rowList {i a m : Nat} {p : Nat × Nat} :
    p ∈ rowList i a m ↔ p.1 = i ∧ ∃ t, t ≤ m ∧ p.2 = a + t := by
  induction m generalizing a with
  | zero =>
      rw [rowList_zero, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨rfl, 0, Nat.le_refl 0, rfl⟩
      · rintro ⟨h1, t, ht, h2⟩
        have ht0 : t = 0 := Nat.le_zero.mp ht
        subst ht0
        rw [Nat.add_zero] at h2
        exact Prod.ext h1 h2
  | succ m ih =>
      rw [rowList_succ, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨rfl, 0, Nat.zero_le _, rfl⟩
        · obtain ⟨h1, t, ht, h2⟩ := ih.mp h
          exact ⟨h1, t + 1, by omega, by omega⟩
      · rintro ⟨h1, t, ht, h2⟩
        rcases t with _ | t
        · exact Or.inl (Prod.ext h1 (by omega))
        · exact Or.inr (ih.mpr ⟨h1, t, by omega, by omega⟩)

/-- Exact membership in a column walk. -/
theorem mem_colList {j a m : Nat} {p : Nat × Nat} :
    p ∈ colList j a m ↔ p.2 = j ∧ ∃ t, t ≤ m ∧ p.1 = a + t := by
  induction m generalizing a with
  | zero =>
      rw [colList_zero, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨rfl, 0, Nat.le_refl 0, rfl⟩
      · rintro ⟨h1, t, ht, h2⟩
        have ht0 : t = 0 := Nat.le_zero.mp ht
        subst ht0
        rw [Nat.add_zero] at h2
        exact Prod.ext h2 h1
  | succ m ih =>
      rw [colList_succ, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨rfl, 0, Nat.zero_le _, rfl⟩
        · obtain ⟨h1, t, ht, h2⟩ := ih.mp h
          exact ⟨h1, t + 1, by omega, by omega⟩
      · rintro ⟨h1, t, ht, h2⟩
        rcases t with _ | t
        · exact Or.inl (Prod.ext (by omega) h1)
        · exact Or.inr (ih.mpr ⟨h1, t, by omega, by omega⟩)

/-! ## Reversing a chain walk -/

variable {V : Type u}

theorem head?_append_of_ne_nil {α : Type u} {l₁ l₂ : List α} (h : l₁ ≠ []) :
    (l₁ ++ l₂).head? = l₁.head? := by
  cases l₁ with
  | nil => exact absurd rfl h
  | cons x t => rfl

theorem getLast?_reverse {α : Type u} (l : List α) : l.reverse.getLast? = l.head? := by
  cases l with
  | nil => rfl
  | cons x t =>
      rw [List.reverse_cons, getLast?_append_of_ne_nil (List.cons_ne_nil x [])]
      rfl

/-- Appending a vertex adjacent to the last one keeps a chain walk. -/
theorem chainAdj_append_snoc {G : SimpleGraph V} {l : List V} (hl : ChainAdj G l)
    {b a : V} (hlast : l.getLast? = some b) (hab : a = b ∨ G.Adj a b) :
    ChainAdj G (l ++ [a]) := by
  induction l with
  | nil => cases hlast
  | cons x t ih =>
      cases t with
      | nil =>
          rw [List.getLast?_cons] at hlast
          injection hlast with hb
          subst hb
          rcases hab with h | h
          · rw [h]
            exact ⟨Or.inl rfl, trivial⟩
          · exact ⟨Or.inr (G.symm h), trivial⟩
      | cons y t =>
          have htail : ChainAdj G (y :: t) := hl.2
          have hlast' : (y :: t).getLast? = some b := by
            simpa using hlast
          have := ih htail hlast'
          exact ⟨hl.1, this⟩

/-- Reversal keeps a chain walk. -/
theorem chainAdj_reverse {G : SimpleGraph V} {l : List V} (h : ChainAdj G l) :
    ChainAdj G l.reverse := by
  induction l with
  | nil => trivial
  | cons x t ih =>
      cases t with
      | nil => trivial
      | cons y t =>
          have htail : ChainAdj G (y :: t) := h.2
          have ih' := ih htail
          rw [List.reverse_cons]
          exact chainAdj_append_snoc ih' (getLast?_reverse (y :: t)) h.1

/-- Walking inside `S`, then inside `S`, is walking inside `S`. -/
theorem walkIn_trans {G : SimpleGraph V} {S : List V} {u v w : V}
    (h1 : WalkIn G S u v) (h2 : WalkIn G S v w) : WalkIn G S u w := by
  obtain ⟨l1, hh1, hl1, hs1, hc1⟩ := h1
  obtain ⟨l2, hh2, hl2, hs2, hc2⟩ := h2
  have hne1 : l1 ≠ [] := by
    intro h
    rw [h] at hh1
    exact absurd hh1 (by simp)
  have hne2 : l2 ≠ [] := by
    intro h
    rw [h] at hh2
    exact absurd hh2 (by simp)
  refine ⟨l1 ++ l2, ?_, ?_, ?_, ?_⟩
  · rw [head?_append_of_ne_nil hne1, hh1]
  · rw [getLast?_append_of_ne_nil hne2, hl2]
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hs1 z hz
    · exact hs2 z hz
  · exact chainAdj_append hc1 hc2 (by rw [hl1, hh2])

/-- A point of `rowList i a m` does not go past column `a + m`. -/
theorem rowList_snd_le {i a m : Nat} {p : Nat × Nat} (h : p ∈ rowList i a m) :
    p.2 ≤ a + m := by
  induction m generalizing a with
  | zero =>
      rw [rowList_zero, List.mem_singleton] at h
      rw [h]
      omega
  | succ m ih =>
      rw [rowList_succ, List.mem_cons] at h
      rcases h with h | h
      · rw [h]
        omega
      · have := ih (a := a + 1) h
        omega

/-- A point of `colList j a m` does not go past row `a + m`. -/
theorem colList_fst_le {j a m : Nat} {p : Nat × Nat} (h : p ∈ colList j a m) :
    p.1 ≤ a + m := by
  induction m generalizing a with
  | zero =>
      rw [colList_zero, List.mem_singleton] at h
      rw [h]
      omega
  | succ m ih =>
      rw [colList_succ, List.mem_cons] at h
      rcases h with h | h
      · rw [h]
        omega
      · have := ih (a := a + 1) h
        omega

theorem head?_reverse {α : Type u} (l : List α) : l.reverse.head? = l.getLast? := by
  have h := (getLast?_reverse l.reverse).symm
  rwa [List.reverse_reverse] at h

/-- A point of a row is joined to the centre of its cross by a walk staying in
the cross. -/
theorem row_to_center_walkIn {k i j a : Nat} (hi : i < k) (hj : j < k) (ha : a < k) :
    WalkIn (gridGraph k) (cross k i j) (i, a) (i, j) := by
  rcases Nat.le_total a j with hle | hle
  · refine ⟨rowList i a (j - a), rowList_head i a (j - a), ?_, ?_, ?_⟩
    · rw [rowList_getLast, Nat.add_sub_of_le hle]
    · intro z hz
      rw [mem_cross]
      exact Or.inl ⟨rowList_mem hz, by have := rowList_snd_le hz; omega⟩
    · exact rowList_chainAdj hi (j - a) (by omega)
  · refine ⟨(rowList i j (a - j)).reverse, ?_, ?_, ?_, ?_⟩
    · rw [head?_reverse, rowList_getLast, Nat.add_sub_of_le hle]
    · rw [getLast?_reverse, rowList_head]
    · intro z hz
      rw [List.mem_reverse] at hz
      rw [mem_cross]
      exact Or.inl ⟨rowList_mem hz, by have := rowList_snd_le hz; omega⟩
    · exact chainAdj_reverse (rowList_chainAdj hi (a - j) (by omega))

/-- A point of a column is joined to the centre of its cross by a walk staying
in the cross. -/
theorem col_to_center_walkIn {k i j a : Nat} (hi : i < k) (hj : j < k) (ha : a < k) :
    WalkIn (gridGraph k) (cross k i j) (a, j) (i, j) := by
  rcases Nat.le_total a i with hle | hle
  · refine ⟨colList j a (i - a), colList_head j a (i - a), ?_, ?_, ?_⟩
    · rw [colList_getLast, Nat.add_sub_of_le hle]
    · intro z hz
      rw [mem_cross]
      exact Or.inr ⟨colList_mem hz, by have := colList_fst_le hz; omega⟩
    · exact colList_chainAdj hj (i - a) (by omega)
  · refine ⟨(colList j i (a - i)).reverse, ?_, ?_, ?_, ?_⟩
    · rw [head?_reverse, colList_getLast, Nat.add_sub_of_le hle]
    · rw [getLast?_reverse, colList_head]
    · intro z hz
      rw [List.mem_reverse] at hz
      rw [mem_cross]
      exact Or.inr ⟨colList_mem hz, by have := colList_fst_le hz; omega⟩
    · exact chainAdj_reverse (colList_chainAdj hj (a - i) (by omega))

/-- A walk inside `S` from `u` to `v` gives one from `v` to `u`. -/
theorem walkIn_symm {G : SimpleGraph V} {S : List V} {u v : V} (h : WalkIn G S u v) :
    WalkIn G S v u := by
  obtain ⟨l, hh, hl, hs, hc⟩ := h
  exact ⟨l.reverse, by rw [head?_reverse, hl], by rw [getLast?_reverse, hh],
    fun z hz => hs z (List.mem_reverse.mp hz), chainAdj_reverse hc⟩

/-- Every cross is connected inside itself: this is the hypothesis the bramble
bound needs for each bramble part. -/
theorem cross_inducedConnected {k i j : Nat} (hi : i < k) (hj : j < k) :
    InducedConnected (gridGraph k) (cross k i j) := by
  have hcenter : ∀ {p : Nat × Nat}, p ∈ cross k i j →
      WalkIn (gridGraph k) (cross k i j) p (i, j) := by
    intro p hp
    rcases mem_cross.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp' : p = (i, p.2) := Prod.ext h1 rfl
      rw [hp']
      exact row_to_center_walkIn hi hj h2
    · have hp' : p = (p.1, j) := Prod.ext rfl h1
      rw [hp']
      exact col_to_center_walkIn hi hj h2
  intro u hu v hv
  exact walkIn_trans (hcenter hu) (walkIn_symm (hcenter hv))

/-! ## The finite vertex type

The width bound needs an elimination order enumerating *all* vertices, so it
needs a finite vertex type. `Box k` is the subtype of `Nat × Nat` inside the box.
-/

/-- The vertices of the `k × k` grid as a finite subtype. -/
abbrev Box (k : Nat) : Type := {p : Nat × Nat // InBox k p}

instance boxDecidableEq (k : Nat) : DecidableEq (Box k) := by
  unfold Box
  infer_instance

/-- The `k × k` grid on its finite vertex set. -/
def boxGraph (k : Nat) : SimpleGraph (Box k) where
  Adj u v := GridAdj u.val v.val
  symm := by
    rintro u v h
    exact gridAdj_symm u.val v.val h

theorem boxGraph_adj_val {k : Nat} {u v : Box k} :
    (boxGraph k).Adj u v = GridAdj u.val v.val := rfl

instance boxGraphDecidableRel (k : Nat) : DecidableRel (boxGraph k).Adj :=
  fun u v => by
    unfold boxGraph GridAdj
    infer_instance

/-- Edges of the finite grid are edges of the grid on `Nat × Nat`. -/
theorem boxGraph_adj_gridGraph {k : Nat} {u v : Box k} (h : (boxGraph k).Adj u v) :
    (gridGraph k).Adj u.val v.val :=
  ⟨u.2, v.2, h⟩

/-- The embedding of the finite vertex type into `Nat × Nat` is injective. -/
theorem boxVal_injective (k : Nat) : ∀ u v : Box k, u.val = v.val → u = v :=
  fun _ _ h => Subtype.ext h

/-! ## Lifting walks to the finite vertex type -/

/-- A walk between points of the box lifts to the finite grid. -/
theorem walk_liftBox {k : Nat} {u v : Nat × Nat} (hu : InBox k u) (hv : InBox k v)
    (h : Walk (gridGraph k) u v) : Walk (boxGraph k) ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | nil x =>
      have hEq : (⟨x, hu⟩ : Box k) = ⟨x, hv⟩ := Subtype.ext rfl
      rw [hEq]
      exact Walk.nil _
  | cons e rest ih =>
      exact Walk.cons (u := (⟨_, hu⟩ : Box k)) (v := (⟨_, e.2.1⟩ : Box k)) e.2.2
        (ih e.2.1 hv)

/-- A chain walk starting at `u` is a walk from `u` to its last vertex. -/
theorem chainAdj_to_walk_aux {G : SimpleGraph V} :
    ∀ (u : V) {l : List V}, ChainAdj G (u :: l) → ∀ (v : V),
      (u :: l).getLast? = some v → Walk G u v
  | u, [], _, v, hl => by
      have h1 : (u :: ([] : List V)).getLast? = some u := rfl
      rw [h1] at hl
      injection hl with hvu
      rw [← hvu]
      exact Walk.nil _
  | u, y :: t, h, v, hl => by
      have htail : ChainAdj G (y :: t) := h.2
      have hl' : (y :: t).getLast? = some v := by simpa using hl
      have ih := chainAdj_to_walk_aux y htail v hl'
      rcases h.1 with hxy | hxy
      · rw [hxy]
        exact ih
      · exact Walk.cons hxy ih

/-- A chain walk list is a walk between its endpoints. -/
theorem chainAdj_to_walk {G : SimpleGraph V} {l : List V} (h : ChainAdj G l) {u v : V}
    (hh : l.head? = some u) (hl : l.getLast? = some v) : Walk G u v := by
  cases l with
  | nil => simp at hh
  | cons x t =>
      have hu : x = u := by simpa using hh
      subst hu
      exact chainAdj_to_walk_aux x h v hl

/-! ## The cross bramble on the finite vertex type -/

/-- Points of a cross lie in the box. -/
theorem cross_mem_box {k i j : Nat} (hi : i < k) (hj : j < k) {p : Nat × Nat}
    (hp : p ∈ cross k i j) : InBox k p := by
  rcases mem_cross.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by omega, h2⟩
  · exact ⟨h2, by omega⟩

/-- All grid points of the `k × k` grid, as a list. -/
def pairs (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap (fun i => (List.range k).map (fun j => (i, j)))

theorem mem_pairs {k i j : Nat} : (i, j) ∈ pairs k ↔ i < k ∧ j < k := by
  rw [pairs, List.mem_flatMap]
  constructor
  · rintro ⟨i', hi', hmem⟩
    rw [List.mem_map] at hmem
    obtain ⟨j', hj', heq⟩ := hmem
    cases heq
    exact ⟨List.mem_range.mp hi', List.mem_range.mp hj'⟩
  · rintro ⟨hi, hj⟩
    exact ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

/-- A `flatMap` of duplicate-free, pairwise disjoint lists over a duplicate-free
index list is duplicate-free. -/
theorem nodup_flatMap {α β : Type} {f : α → List β} {l : List α}
    (hl : l.Nodup) (hnd : ∀ a ∈ l, (f a).Nodup)
    (hdis : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∈ f b → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hnd a List.mem_cons_self,
        ih hl.2 (fun b hb => hnd b (List.mem_cons_of_mem _ hb))
          (fun b hb c hc hbc => hdis b (List.mem_cons_of_mem _ hb) c
            (List.mem_cons_of_mem _ hc) hbc), ?_⟩
      intro x hx y hy hxy
      obtain ⟨b, hb, hb'⟩ := List.mem_flatMap.mp hy
      rw [hxy] at hx
      exact hdis a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
        (fun h => hl.1 (h ▸ hb)) y hx hb'

theorem pairs_nodup (k : Nat) : (pairs k).Nodup := by
  rw [pairs]
  refine nodup_flatMap List.nodup_range (fun i _ => ?_) (fun i _ j _ hij x hx hy => ?_)
  · exact nodup_map_of_inj List.nodup_range (fun a _ b _ hab => congrArg Prod.snd hab)
  · rw [List.mem_map] at hx hy
    obtain ⟨a, _, hxa⟩ := hx
    obtain ⟨b, _, hyb⟩ := hy
    have h : (i, a) = (j, b) := by rw [hxa, hyb]
    exact hij (congrArg Prod.fst h)

/-- The grid has `k * k` points. -/
theorem pairs_length (k : Nat) : (pairs k).length = k * k := by
  rw [pairs, List.length_flatMap]
  rw [show (List.range k).map (fun i => ((List.range k).map (fun j => (i, j))).length)
        = (List.range k).map (fun _ => k) from
      List.map_congr_left (fun i _ => by rw [List.length_map, List.length_range])]
  rw [List.map_const', List.length_range]
  have h : ∀ k c, (List.replicate k c).sum = k * c := by
    intro i c
    induction i with
    | zero => rw [List.replicate_zero, List.sum_nil, Nat.zero_mul]
    | succ j ih =>
        rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]
  exact h k k

/-- All vertices of the finite grid, as a list (the enumeration `σ`). -/
def boxVertices (k : Nat) : List (Box k) :=
  (pairs k).attach.map (fun p =>
    (⟨p.1, ⟨(mem_pairs.mp p.2).1, (mem_pairs.mp p.2).2⟩⟩ : Box k))

/-- Every vertex of the finite grid appears in `boxVertices k`. -/
theorem mem_boxVertices {k : Nat} (v : Box k) : v ∈ boxVertices k := by
  obtain ⟨⟨i, j⟩, h⟩ := v
  obtain ⟨hi, hj⟩ := h
  rw [boxVertices, List.mem_map]
  exact ⟨⟨(i, j), mem_pairs.mpr ⟨hi, hj⟩⟩, List.mem_attach _ _, Subtype.ext rfl⟩

/-- The enumeration lists every grid vertex once: it has `k * k` entries. -/
theorem boxVertices_length (k : Nat) : (boxVertices k).length = k * k := by
  rw [boxVertices, List.length_map, List.length_attach, pairs_length]

/-- The cross at `(i, j)` on the finite vertex type. No proof arguments: it is
the filter of the vertex list by membership in the grid cross. -/
def boxCross (k i j : Nat) : List (Box k) :=
  (boxVertices k).filter (fun v => decide (v.val ∈ cross k i j))

theorem mem_boxCross {k i j : Nat} {v : Box k} :
    v ∈ boxCross k i j ↔ v.val ∈ cross k i j := by
  rw [boxCross, List.mem_filter]
  constructor
  · rintro ⟨_, h⟩
    simpa using h
  · intro h
    exact ⟨mem_boxVertices v, by simpa using h⟩

/-- A list whose image is duplicate-free is duplicate-free. -/
theorem nodup_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
      rw [List.map_cons, List.nodup_cons] at h
      refine List.nodup_cons.mpr ⟨?_, nodup_of_nodup_map h.2⟩
      intro hmem
      exact h.1 (List.mem_map.mpr ⟨a, hmem, rfl⟩)

/-- The enumeration `σ` is duplicate-free. -/
theorem boxVertices_nodup (k : Nat) : (boxVertices k).Nodup := by
  have hmap : (boxVertices k).map Subtype.val = pairs k := by
    rw [boxVertices, List.map_map]
    show (pairs k).attach.map (fun i => id i.val) = pairs k
    rw [List.attach_map_val, List.map_id]
  refine nodup_of_nodup_map (f := Subtype.val) ?_
  rw [hmap]
  exact pairs_nodup k

/-! ## The crosses are induced connected in the finite grid -/

/-- A total, uniform version of the embedding: on box points it is the subtype
constructor, outside the box a fixed dummy. Being uniform (no membership proof
in the value), it can be used inside a list without proof-term mismatches. -/
def boxOf (k : Nat) (hk : 0 < k) (p : Nat × Nat) : Box k :=
  if h : InBox k p then ⟨p, h⟩ else ⟨(0, 0), ⟨hk, hk⟩⟩

theorem boxOf_val {k : Nat} {hk : 0 < k} {p : Nat × Nat} (h : InBox k p) :
    (boxOf k hk p).val = p := by
  unfold boxOf
  rw [dif_pos h]

theorem boxOf_eq {k : Nat} (hk : 0 < k) {p : Nat × Nat} (h : InBox k p) :
    boxOf k hk p = ⟨p, h⟩ := by
  unfold boxOf
  rw [dif_pos h]

/-- Mapping a chain walk by `boxOf` keeps it a chain walk in the finite grid. -/
theorem chainAdj_boxOf {k : Nat} (hk : 0 < k) :
    ∀ {l : List (Nat × Nat)},
      ChainAdj (gridGraph k) l → ChainAdj (boxGraph k) (l.map (boxOf k hk))
  | [], _ => trivial
  | [_], _ => trivial
  | p :: q :: t, h => ⟨by
      rcases h.1 with hpq | hpq
      · exact Or.inl (by rw [hpq])
      · refine Or.inr ?_
        show GridAdj (boxOf k hk p).val (boxOf k hk q).val
        rw [boxOf_val hpq.1, boxOf_val hpq.2.1]
        exact hpq.2.2, chainAdj_boxOf hk h.2⟩

/-- Every cross is induced connected in the finite grid. -/
theorem boxCross_inducedConnected {k i j : Nat} (hi : i < k) (hj : j < k) :
    InducedConnected (boxGraph k) (boxCross k i j) := by
  have hk : 0 < k := by omega
  intro u hu v hv
  have hu' : u.val ∈ cross k i j := mem_boxCross.mp hu
  have hv' : v.val ∈ cross k i j := mem_boxCross.mp hv
  obtain ⟨l, hhead, hlast, hsub, hchain⟩ := cross_inducedConnected hi hj u.val hu' v.val hv'
  have hchain' : ChainAdj (boxGraph k) (l.map (boxOf k hk)) := chainAdj_boxOf hk hchain
  have hhead' : (l.map (boxOf k hk)).head? = some u := by
    rw [List.head?_map, hhead]
    show some (boxOf k hk u.val) = some u
    rw [boxOf_eq hk (cross_mem_box hi hj hu')]
  have hlast' : (l.map (boxOf k hk)).getLast? = some v := by
    rw [List.getLast?_map, hlast]
    show some (boxOf k hk v.val) = some v
    rw [boxOf_eq hk (cross_mem_box hi hj hv')]
  exact ⟨l.map (boxOf k hk), hhead', hlast', fun z hz => by
    rw [List.mem_map] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    rw [mem_boxCross, boxOf_val (cross_mem_box hi hj (hsub p hp))]
    exact hsub p hp, hchain'⟩

/-- All crosses on the finite vertex type. -/
def boxParts (k : Nat) : List (List (Box k)) :=
  (pairs k).map (fun p => boxCross k p.1 p.2)

theorem mem_boxParts {k : Nat} {b : List (Box k)} :
    b ∈ boxParts k ↔ ∃ i j, i < k ∧ j < k ∧ b = boxCross k i j := by
  rw [boxParts, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, p.2, (mem_pairs.mp hp).1, (mem_pairs.mp hp).2, rfl⟩
  · rintro ⟨i, j, hi, hj, rfl⟩
    exact ⟨(i, j), mem_pairs.mpr ⟨hi, hj⟩, rfl⟩

/-- The cross bramble on the finite vertex type. -/
def boxBramble (k : Nat) (hk : 0 < k) : Bramble (boxGraph k) where
  parts := boxParts k
  nonempty b hb := by
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp hb
    intro h
    have hmem : (⟨(i, j), ⟨hi, hj⟩⟩ : Box k) ∈ boxCross k i j :=
      mem_boxCross.mpr (cross_mem_center hi hj)
    rw [h] at hmem
    exact List.not_mem_nil hmem
  connected b hb := by
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp hb
    intro u hu v hv
    have hu' : u.val ∈ cross k i j := mem_boxCross.mp hu
    have hv' : v.val ∈ cross k i j := mem_boxCross.mp hv
    obtain ⟨l, hhead, hlast, _, hchain⟩ := cross_inducedConnected hi hj u.val hu' v.val hv'
    have hgrid : Walk (gridGraph k) u.val v.val := chainAdj_to_walk hchain hhead hlast
    have hbox := walk_liftBox (cross_mem_box hi hj hu') (cross_mem_box hi hj hv') hgrid
    rw [show u = ⟨u.val, cross_mem_box hi hj hu'⟩ from Subtype.ext rfl,
      show v = ⟨v.val, cross_mem_box hi hj hv'⟩ from Subtype.ext rfl]
    exact hbox
  touching a ha b hb _ := by
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp ha
    obtain ⟨i', j', hi', hj', rfl⟩ := mem_boxParts.mp hb
    exact Or.inl ⟨⟨(i, j'), cross_mem_box hi hj' (mem_cross.mpr (Or.inl ⟨rfl, hj'⟩))⟩,
      mem_boxCross.mpr (mem_cross.mpr (Or.inl ⟨rfl, hj'⟩)),
      mem_boxCross.mpr (mem_cross.mpr (Or.inr ⟨rfl, hi⟩))⟩

/-- The order of the finite cross bramble: a hitting set of the finite crosses is
one of the grid crosses after projecting to `Nat × Nat`. -/
theorem order_boxBramble {k : Nat} (hk : 0 < k) :
    OrderAtLeast (boxBramble k hk) k := by
  intro S hS
  have hS' : IsHittingSet (S.map Subtype.val) (gridBramble k hk) := by
    intro b hb
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_gridParts.mp hb
    have hb' : boxCross k i j ∈ (boxBramble k hk).parts :=
      mem_boxParts.mpr ⟨i, j, hi, hj, rfl⟩
    obtain ⟨v, hv, hvS⟩ := hS _ hb'
    exact ⟨v.val, mem_boxCross.mp hv, List.mem_map.mpr ⟨v, hvS, rfl⟩⟩
  have h := order_gridBramble hk (S.map Subtype.val) hS'
  have hlen : (S.map Subtype.val).length = S.length := by simp
  omega

/-! ## The width lower bound -/

/-- A chain walk persists when edges are added. -/
theorem chainAdj_mono {G H : SimpleGraph V} (h : G.Le H) :
    ∀ {l : List V}, ChainAdj G l → ChainAdj H l
  | [], _ => trivial
  | [_], _ => trivial
  | p :: q :: t, hc => ⟨by
      rcases hc.1 with hpq | hpq
      · exact Or.inl hpq
      · exact Or.inr (h hpq), chainAdj_mono h hc.2⟩

/-- An inside-`S` walk persists when edges are added. -/
theorem walkIn_mono {G H : SimpleGraph V} (h : G.Le H) {S : List V} {u v : V}
    (hw : WalkIn G S u v) : WalkIn H S u v := by
  obtain ⟨l, hh, hl, hs, hc⟩ := hw
  exact ⟨l, hh, hl, hs, chainAdj_mono h hc⟩

/-! ## Unions of chained induced-connected sets -/

/-- Consecutive members of a list of vertex sets touch. -/
def ChainTouches {V : Type u} (G : SimpleGraph V) : List (List V) → Prop
  | [] => True
  | [_] => True
  | a :: b :: r => Touches G a b ∧ ChainTouches G (b :: r)

/-- A walk inside a subset is a walk inside any larger subset. -/
theorem walkIn_subset {G : SimpleGraph V} {S T : List V} (h : ∀ z, z ∈ S → z ∈ T) {u v : V}
    (hw : WalkIn G S u v) : WalkIn G T u v := by
  obtain ⟨l, hh, hl, hs, hc⟩ := hw
  exact ⟨l, hh, hl, fun z hz => h _ (hs z hz), hc⟩

/-- A single edge is a walk inside any set containing both endpoints. -/
theorem walkIn_edge {G : SimpleGraph V} {U : List V} {u v : V} (huv : G.Adj u v)
    (hu : u ∈ U) (hv : v ∈ U) : WalkIn G U u v :=
  ⟨[u, v], rfl, rfl, by
    intro z hz
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · rw [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hv
      · exact absurd hz (by simp), ⟨Or.inr huv, trivial⟩⟩

/-- The union of a chain of induced-connected sets that pairwise touch
consecutively is induced connected. -/
theorem inducedConnected_flatten {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {l : List (List V)}, (∀ A ∈ l, InducedConnected G A) → ChainTouches G l →
      InducedConnected G l.flatten
  | [], _, _ => by
      intro u hu
      exact absurd hu (List.not_mem_nil)
  | [A], hcon, _ => by
      have hA : InducedConnected G A := hcon A List.mem_cons_self
      simpa using hA
  | A :: B :: r, hcon, htouches => by
      have hA : InducedConnected G A := hcon A List.mem_cons_self
      have hrest : ∀ X ∈ B :: r, InducedConnected G X :=
        fun X hX => hcon X (List.mem_cons_of_mem _ hX)
      have hchain : ChainTouches G (B :: r) := htouches.2
      have ih : InducedConnected G (B :: r).flatten := inducedConnected_flatten hrest hchain
      have hAB : Touches G A B := htouches.1
      have htouch : Touches G A (B :: r).flatten := by
        rcases hAB with ⟨w, hwA, hwB⟩ | ⟨x, hxA, y, hyB, hxy⟩
        · exact Or.inl ⟨w, hwA, List.mem_append.mpr (Or.inl hwB)⟩
        · exact Or.inr ⟨x, hxA, y, List.mem_append.mpr (Or.inl hyB), hxy⟩
      have hsubA : ∀ z, z ∈ A → z ∈ A ++ (B :: r).flatten :=
        fun z hz => List.mem_append.mpr (Or.inl hz)
      have hsubR : ∀ z, z ∈ (B :: r).flatten → z ∈ A ++ (B :: r).flatten :=
        fun z hz => List.mem_append.mpr (Or.inr hz)
      rw [List.flatten_cons]
      intro u hu v hv
      rcases List.mem_append.mp hu with huA | huR
      · rcases List.mem_append.mp hv with hvA | hvR
        · exact walkIn_subset hsubA (hA u huA v hvA)
        · rcases htouch with ⟨w, hwA, hwR⟩ | ⟨x, hxA, y, hyR, hxy⟩
          · exact walkIn_trans (walkIn_subset hsubA (hA u huA w hwA))
              (walkIn_subset hsubR (ih w hwR v hvR))
          · exact walkIn_trans (walkIn_subset hsubA (hA u huA x hxA))
              (walkIn_trans (walkIn_edge hxy (hsubA x hxA) (hsubR y hyR))
                (walkIn_subset hsubR (ih y hyR v hvR)))
      · rcases List.mem_append.mp hv with hvA | hvR
        · exact walkIn_symm (by
            rcases htouch with ⟨w, hwA, hwR⟩ | ⟨x, hxA, y, hyR, hxy⟩
            · exact walkIn_trans (walkIn_subset hsubA (hA v hvA w hwA))
                (walkIn_subset hsubR (ih w hwR u huR))
            · exact walkIn_trans (walkIn_subset hsubA (hA v hvA x hxA))
                (walkIn_trans (walkIn_edge hxy (hsubA x hxA) (hsubR y hyR))
                  (walkIn_subset hsubR (ih y hyR u huR))))
        · exact walkIn_subset hsubR (ih u huR v hvR)

/-- **The grid width lower bound**: for every elimination order `σ` of the finite
`k × k` grid that lists every vertex once, `width ≥ k - 1`. The cross bramble
has order `k` (`order_boxBramble`), and the bramble width bound turns that into
`k - 1 ≤ width`. -/
theorem grid_width_lower_bound {k : Nat} (hk : 0 < k) {σ : List (Box k)}
    (hσ : σ.Nodup) (henum : ∀ v : Box k, v ∈ σ) : k - 1 ≤ width (boxGraph k) σ := by
  have hle : (boxGraph k).Le (fillOrder (boxGraph k) σ) := fillOrder_le _ _
  have hord : OrderAtLeast ((boxBramble k hk).castLE hle) k :=
    OrderAtLeast.castLE hle (order_boxBramble hk)
  have hind : ∀ b, b ∈ ((boxBramble k hk).castLE hle).parts →
      InducedConnected (fillOrder (boxGraph k) σ) b := by
    intro b hb
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp hb
    exact fun u hu v hv => walkIn_mono hle (boxCross_inducedConnected hi hj u hu v hv)
  obtain ⟨S, hS, hlen⟩ :=
    brambleHittingSetBound_of_inducedConnectivity (boxGraph k) σ hσ henum
      ((boxBramble k hk).castLE hle) hind
  have := hord S hS
  omega

/-- The bound survives adding edges on the same vertex set: every supergraph of
the finite `k × k` grid still has width at least `k - 1` in every elimination
order. The bramble is the same; only the graph it lives in changes. -/
theorem width_lower_bound_of_le {k : Nat} (hk : 0 < k) {H : SimpleGraph (Box k)}
    [DecidableRel H.Adj] (hGH : (boxGraph k).Le H) {σ : List (Box k)} (hσ : σ.Nodup)
    (henum : ∀ v : Box k, v ∈ σ) : k - 1 ≤ width H σ := by
  have hle : H.Le (fillOrder H σ) := fillOrder_le _ _
  have hord : OrderAtLeast ((boxBramble k hk).castLE (hGH.trans hle)) k :=
    OrderAtLeast.castLE (hGH.trans hle) (order_boxBramble hk)
  have hind : ∀ b, b ∈ ((boxBramble k hk).castLE (hGH.trans hle)).parts →
      InducedConnected (fillOrder H σ) b := by
    intro b hb
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp hb
    exact fun u hu v hv =>
      walkIn_mono hle (walkIn_mono hGH (boxCross_inducedConnected hi hj u hu v hv))
  obtain ⟨S, hS, hlen⟩ :=
    brambleHittingSetBound_of_inducedConnectivity H σ hσ henum
      ((boxBramble k hk).castLE (hGH.trans hle)) hind
  have := hord S hS
  omega

/-! ## A walk covering a whole cross -/

/-- A walk covering the whole cross: along the row to its end, back to the
centre, up to the top of the column, then down the column to its end. -/
def crossWalk (k i j : Nat) : List (Nat × Nat) :=
  rowList i 0 (k - 1) ++ (rowList i j (k - 1 - j)).reverse ++
    (colList j 0 i).reverse ++ colList j 0 (k - 1)

/-- Reversing a nonempty list keeps it nonempty. -/
theorem reverse_ne_nil {α : Type u} {l : List α} (h : l ≠ []) : l.reverse ≠ [] := by
  intro hr
  exact h (by simpa using congrArg List.reverse hr)

theorem crossWalk_chainAdj {k i j : Nat} (hi : i < k) (hj : j < k) :
    ChainAdj (gridGraph k) (crossWalk k i j) := by
  have h1 : ChainAdj (gridGraph k) (rowList i 0 (k - 1)) :=
    rowList_chainAdj hi (k - 1) (by omega)
  have h2 : ChainAdj (gridGraph k) ((rowList i j (k - 1 - j)).reverse) :=
    chainAdj_reverse (rowList_chainAdj hi (k - 1 - j) (by omega))
  have h3 : ChainAdj (gridGraph k) ((colList j 0 i).reverse) :=
    chainAdj_reverse (colList_chainAdj hj i (by omega))
  have h4 : ChainAdj (gridGraph k) (colList j 0 (k - 1)) :=
    colList_chainAdj hj (k - 1) (by omega)
  have hne2 : (rowList i j (k - 1 - j)).reverse ≠ [] :=
    reverse_ne_nil (rowList_ne_nil _ _ _)
  have hne3 : (colList j 0 i).reverse ≠ [] := reverse_ne_nil (colList_ne_nil _ _ _)
  have j1 : (rowList i 0 (k - 1)).getLast? = ((rowList i j (k - 1 - j)).reverse).head? := by
    rw [rowList_getLast, head?_reverse, rowList_getLast]
    congr 1
    rw [Nat.zero_add, Nat.add_sub_of_le (by omega)]
  have j2 : ((rowList i j (k - 1 - j)).reverse).getLast? = ((colList j 0 i).reverse).head? := by
    rw [getLast?_reverse, rowList_head, head?_reverse, colList_getLast]
    rw [Nat.zero_add]
  have j3 : ((colList j 0 i).reverse).getLast? = (colList j 0 (k - 1)).head? := by
    rw [getLast?_reverse, colList_head, colList_head]
  have h12 : ChainAdj (gridGraph k)
      (rowList i 0 (k - 1) ++ (rowList i j (k - 1 - j)).reverse) :=
    chainAdj_append h1 h2 j1
  have h123 : ChainAdj (gridGraph k)
      (rowList i 0 (k - 1) ++ (rowList i j (k - 1 - j)).reverse ++
        (colList j 0 i).reverse) := by
    refine chainAdj_append h12 h3 ?_
    rw [getLast?_append_of_ne_nil hne2]
    exact j2
  exact chainAdj_append h123 h4 (by
    rw [getLast?_append_of_ne_nil hne3]
    exact j3)

theorem crossWalk_subset {k i j : Nat} (hi : i < k) (hj : j < k) {p : Nat × Nat}
    (h : p ∈ crossWalk k i j) : p ∈ cross k i j := by
  rw [crossWalk, List.mem_append, List.mem_append, List.mem_append] at h
  rw [mem_cross]
  rcases h with ((h | h) | h) | h
  · have hb : p.2 ≤ k - 1 := by simpa using rowList_snd_le h
    exact Or.inl ⟨rowList_mem h, by omega⟩
  · rw [List.mem_reverse] at h
    have hb : p.2 ≤ k - 1 := by
      have h1 := rowList_snd_le h
      have hsub : j + (k - 1 - j) = k - 1 := Nat.add_sub_of_le (by omega)
      omega
    exact Or.inl ⟨rowList_mem h, by omega⟩
  · rw [List.mem_reverse] at h
    have hb : p.1 ≤ i := by simpa using colList_fst_le h
    exact Or.inr ⟨colList_mem h, by omega⟩
  · have hb : p.1 ≤ k - 1 := by simpa using colList_fst_le h
    exact Or.inr ⟨colList_mem h, by omega⟩

/-- A row point is on the covering walk. -/
theorem row_mem_crossWalk {k i j a : Nat} (hj : j < k) (ha : a < k) :
    (i, a) ∈ crossWalk k i j := by
  rw [crossWalk, List.mem_append, List.mem_append, List.mem_append]
  left; left; left
  exact mem_rowList.mpr ⟨rfl, a, by omega, (Nat.zero_add a).symm⟩

/-! ## Grid minors -/

/-- A model of the `k × k` grid as a minor of `G`: one nonempty induced-connected
branch set per grid vertex, pairwise disjoint, with an edge between the branch
sets of adjacent grid vertices. -/
structure GridMinor {V : Type u} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (k : Nat) where
  /-- The branch set of a grid vertex. -/
  branch : Nat × Nat → List V
  /-- Branch sets of grid vertices are nonempty. -/
  nonempty : ∀ p, InBox k p → branch p ≠ []
  /-- Branch sets are connected inside themselves. -/
  inducedConnected : ∀ p, InBox k p → InducedConnected G (branch p)
  /-- Distinct branch sets are disjoint. -/
  disjoint : ∀ p q, p ≠ q → ∀ v, v ∈ branch p → v ∈ branch q → False
  /-- Adjacent grid vertices have adjacent branch sets. -/
  adjacent : ∀ p q, InBox k p → InBox k q → GridAdj p q →
    ∃ u, u ∈ branch p ∧ ∃ v, v ∈ branch q ∧ G.Adj u v

/-- The bramble part over a cross: the union of the branch sets along a walk
covering the cross. -/
def minorPart {V : Type u} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {k : Nat} (M : GridMinor G k) (i j : Nat) : List V :=
  (crossWalk k i j).flatMap M.branch

/-- Consecutive sets of the branch list over a chain walk touch. -/
theorem chainTouches_branch {V : Type u} {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {k : Nat} {M : GridMinor G k} {l : List (Nat × Nat)}
    (hc : ChainAdj (gridGraph k) l) (hin : ∀ p ∈ l, InBox k p) :
    ChainTouches G (l.map M.branch) := by
  induction l with
  | nil => trivial
  | cons p t ih =>
      cases t with
      | nil => trivial
      | cons q t =>
          refine ⟨?_, ih hc.2 (fun r hr => hin r (List.mem_cons_of_mem _ hr))⟩
          rcases hc.1 with hpq | hpq
          · rw [hpq]
            obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (M.nonempty q (hin q (by simp)))
            exact Or.inl ⟨w, hw, hw⟩
          · exact Or.inr (M.adjacent p q (hin p (by simp)) (hin q (by simp)) hpq.2.2)

/-- The parts of a grid-minor bramble are induced connected. -/
theorem minorPart_inducedConnected {V : Type u} {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {k : Nat} {M : GridMinor G k} {i j : Nat}
    (hi : i < k) (hj : j < k) : InducedConnected G (minorPart M i j) := by
  have hflat : minorPart M i j = ((crossWalk k i j).map M.branch).flatten := rfl
  rw [hflat]
  refine inducedConnected_flatten (fun A hA => ?_) (chainTouches_branch
    (crossWalk_chainAdj hi hj) (fun p hp => cross_mem_box hi hj (crossWalk_subset hi hj hp)))
  rw [List.mem_map] at hA
  obtain ⟨p, hp, rfl⟩ := hA
  exact M.inducedConnected p (cross_mem_box hi hj (crossWalk_subset hi hj hp))

/-- An induced-connected set is walk connected. -/
theorem walkConnected_of_inducedConnected {V : Type u} {G : SimpleGraph V}
    {S : List V} (h : InducedConnected G S) : WalkConnected G S := by
  intro u hu v hv
  obtain ⟨l, hhead, hlast, _, hc⟩ := h u hu v hv
  exact chainAdj_to_walk hc hhead hlast

/-- A column point is on the covering walk. -/
theorem col_mem_crossWalk {k i j a : Nat} (ha : a < k) :
    (a, j) ∈ crossWalk k i j := by
  rw [crossWalk, List.mem_append, List.mem_append, List.mem_append]
  right
  exact mem_colList.mpr ⟨rfl, a, by omega, (Nat.zero_add a).symm⟩

/-- The covering walk covers the whole cross: this completes the definition
`crossWalk` (it was only known to be a chain inside the cross, with the two
families of points on it). -/
theorem mem_crossWalk {k i j : Nat} (hi : i < k) (hj : j < k) {p : Nat × Nat}
    (h : p ∈ cross k i j) : p ∈ crossWalk k i j := by
  rcases mem_cross.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp : p = (i, p.2) := Prod.ext h1 rfl
    rw [hp]
    exact row_mem_crossWalk hj h2
  · have hp : p = (p.1, j) := Prod.ext rfl h1
    rw [hp]
    exact col_mem_crossWalk (i := i) (j := j) h2

/-- The bramble of a grid-minor model. -/
def minorBramble {V : Type u} {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {k : Nat} (M : GridMinor G k) (hk : 0 < k) : Bramble G where
  parts := (pairs k).map (fun p => minorPart M p.1 p.2)
  nonempty b hb := by
    rw [List.mem_map] at hb
    obtain ⟨p, hp, rfl⟩ := hb
    obtain ⟨hi, hj⟩ := mem_pairs.mp hp
    intro h
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (M.nonempty (p.1, 0) ⟨hi, hk⟩)
    have hmem : v ∈ minorPart M p.1 p.2 :=
      List.mem_flatMap.mpr ⟨(p.1, 0), row_mem_crossWalk hj hk, hv⟩
    rw [h] at hmem
    exact List.not_mem_nil hmem
  connected b hb := by
    rw [List.mem_map] at hb
    obtain ⟨p, hp, rfl⟩ := hb
    obtain ⟨hi, hj⟩ := mem_pairs.mp hp
    exact walkConnected_of_inducedConnected (minorPart_inducedConnected hi hj)
  touching a ha b hb _ := by
    rw [List.mem_map] at ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    obtain ⟨hi, hj⟩ := mem_pairs.mp hp
    obtain ⟨hi', hj'⟩ := mem_pairs.mp hq
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (M.nonempty (p.1, q.2) ⟨hi, hj'⟩)
    exact Or.inl ⟨w,
      List.mem_flatMap.mpr ⟨(p.1, q.2), row_mem_crossWalk hj hj', hw⟩,
      List.mem_flatMap.mpr ⟨(p.1, q.2), col_mem_crossWalk (i := q.1) (j := q.2) (a := p.1) hi,
        hw⟩⟩

/-! ## The order of a grid-minor bramble -/

/-- The grid point whose branch set contains `v`, if any. -/
noncomputable def branchLabel {V : Type u} {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {k : Nat} (M : GridMinor G k) (v : V) : Option (Nat × Nat) := by
  classical
  exact if h : ∃ p, v ∈ M.branch p then some (Classical.choose h) else none

/-- A vertex of a branch set is labelled by a grid point whose branch set still
contains it. -/
theorem branchLabel_spec {V : Type u} {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {k : Nat} {M : GridMinor G k} {v : V} {p : Nat × Nat}
    (hv : v ∈ M.branch p) :
    ∃ q, branchLabel M v = some q ∧ v ∈ M.branch q := by
  have hex : ∃ p, v ∈ M.branch p := ⟨p, hv⟩
  classical
  refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
  show (if h : ∃ p, v ∈ M.branch p then some (Classical.choose h) else none) = _
  rw [dif_pos hex]

/-- The grid-minor bramble has order at least `k`. -/
theorem order_minorBramble {V : Type u} {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {k : Nat} (M : GridMinor G k) (hk : 0 < k) :
    OrderAtLeast (minorBramble M hk) k := by
  intro S hS
  have hhit : IsHittingSet (S.filterMap (fun v => branchLabel M v)) (gridBramble k hk) := by
    intro b hb
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_gridParts.mp hb
    have hb' : minorPart M i j ∈ (minorBramble M hk).parts :=
      List.mem_map.mpr ⟨(i, j), mem_pairs.mpr ⟨hi, hj⟩, rfl⟩
    obtain ⟨s, hs, hsS⟩ := hS _ hb'
    have hs' : s ∈ (crossWalk k i j).flatMap M.branch := hs
    rw [List.mem_flatMap] at hs'
    obtain ⟨p, hp, hsp⟩ := hs'
    obtain ⟨q, hq, hvq⟩ := branchLabel_spec hsp
    have hpq : p = q := by
      by_cases hne : p = q
      · exact hne
      · exact (M.disjoint p q hne s hsp hvq).elim
    have hmem : q ∈ cross k i j := by
      rw [← hpq]
      exact crossWalk_subset hi hj hp
    exact ⟨q, hmem, List.mem_filterMap.mpr ⟨s, hsS, hq⟩⟩
  have h := order_gridBramble hk (S.filterMap (fun v => branchLabel M v)) hhit
  have hlen : (S.filterMap (fun v => branchLabel M v)).length ≤ S.length :=
    length_filterMap_le _ S
  omega

/-- **Grid minors force width `k - 1`**: if the `k × k` grid is a minor of `G`
(in the branch-set sense) then every elimination order of `G` that lists every
vertex has width at least `k - 1`. -/
theorem grid_minor_width_lower_bound {V : Type u} {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {k : Nat} (M : GridMinor G k) (hk : 0 < k) {σ : List V}
    (hσ : σ.Nodup) (henum : ∀ v : V, v ∈ σ) : k - 1 ≤ width G σ := by
  have hle : G.Le (fillOrder G σ) := fillOrder_le _ _
  have hord : OrderAtLeast ((minorBramble M hk).castLE hle) k :=
    OrderAtLeast.castLE hle (order_minorBramble M hk)
  have hind : ∀ b, b ∈ ((minorBramble M hk).castLE hle).parts →
      InducedConnected (fillOrder G σ) b := by
    intro b hb
    have hb' : b ∈ (minorBramble M hk).parts := hb
    rw [show (minorBramble M hk).parts = (pairs k).map (fun p => minorPart M p.1 p.2)
      from rfl] at hb'
    rw [List.mem_map] at hb'
    obtain ⟨p, hp, rfl⟩ := hb'
    obtain ⟨hi, hj⟩ := mem_pairs.mp hp
    exact fun u hu v hv => walkIn_mono hle (minorPart_inducedConnected hi hj u hu v hv)
  obtain ⟨S, hS, hlen⟩ :=
    brambleHittingSetBound_of_inducedConnectivity G σ hσ henum
      ((minorBramble M hk).castLE hle) hind
  have := hord S hS
  omega

/-- **The cut corollary of the bramble order**: no vertex set of fewer than `k`
vertices meets every row-column cross of the `k × k` grid.  This is the "cut"
reading of `order_boxBramble`: a boundary smaller than `k` cannot cut every
cross, so some cross survives it. -/
theorem exists_cross_disjoint {k : Nat} (hk : 0 < k) {S : List (Box k)}
    (hS : S.length < k) :
    ∃ i j, i < k ∧ j < k ∧ ∀ v, v ∈ boxCross k i j → v ∉ S := by
  apply Classical.byContradiction
  intro hd
  have hhit : IsHittingSet S (boxBramble k hk) := by
    intro b hb
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp hb
    apply Classical.byContradiction
    intro hne
    exact hd ⟨i, j, hi, hj, fun v hv hvS => hne ⟨v, hv, hvS⟩⟩
  have hord := order_boxBramble hk S hhit
  omega

/-- The `j`-th column as a vertex set. -/
def boxColumn (k j : Nat) (hj : j < k) : List (Box k) :=
  (List.range k).attach.map (fun i =>
    (⟨(i.1, j), ⟨List.mem_range.mp i.2, hj⟩⟩ : Box k))

/-- A column has `k` vertices. -/
theorem boxColumn_length {k j : Nat} (hj : j < k) : (boxColumn k j hj).length = k := by
  rw [boxColumn, List.length_map, List.length_attach, List.length_range]

/-- A column meets every cross: it meets row `i` at `(i, j)`. -/
theorem isHittingSet_boxColumn {k j : Nat} (hj : j < k) :
    IsHittingSet (boxColumn k j hj) (boxBramble k (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)) := by
  intro b hb
  obtain ⟨i, j', hi, hj', rfl⟩ := mem_boxParts.mp hb
  refine ⟨(⟨(i, j), ⟨hi, hj⟩⟩ : Box k), ?_, ?_⟩
  · have hmem : ((i, j) : Nat × Nat) ∈ cross k i j' :=
      mem_cross.mpr (Or.inl ⟨rfl, hj⟩)
    exact mem_boxCross.mpr hmem
  · rw [boxColumn, List.mem_map]
    exact ⟨⟨i, List.mem_range.mpr hi⟩, List.mem_attach _ _, rfl⟩

/-- **The bramble order is exactly `k`** (the upper half): a column is a hitting
set of `k` vertices.  Together with `order_boxBramble` (`k ≤` every hitting set)
this pins the order. -/
theorem hasHittingSetLe_boxBramble {k : Nat} (hk : 0 < k) :
    HasHittingSetLe (boxBramble k hk) k := by
  have hhit : IsHittingSet (boxColumn k 0 hk) (boxBramble k hk) :=
    isHittingSet_boxColumn hk
  exact ⟨boxColumn k 0 hk, hhit, Nat.le_of_eq (boxColumn_length hk)⟩

/-! ## The separator bridge

A vertex set that separates two rows of the grid has at least `k` vertices: a
column joins the two rows, so every column must meet the set, and the `k`
columns are pairwise disjoint. Equivalently such a set hits every cross, so the
bramble order (`order_boxBramble`) applies directly. -/

/-- The vertices of the grid left after deleting `S`. -/
def boxAvoid (k : Nat) (S : List (Box k)) : List (Box k) :=
  (boxVertices k).filter (fun z => decide (z ∉ S))

theorem mem_boxAvoid {k : Nat} {S : List (Box k)} {z : Box k} :
    z ∈ boxAvoid k S ↔ z ∈ boxVertices k ∧ z ∉ S := by
  rw [boxAvoid, List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩

/-- A vertex is in column `j` exactly when its second coordinate is `j`. -/
theorem mem_boxColumn_iff {k j : Nat} (hj : j < k) {z : Box k} :
    z ∈ boxColumn k j hj ↔ z.val.2 = j := by
  rw [boxColumn, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    rfl
  · intro h
    obtain ⟨p, hp⟩ := z
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy⟩ := hp
    have h' : y = j := h
    refine ⟨⟨x, List.mem_range.mpr hx⟩, List.mem_attach _ _, ?_⟩
    exact Subtype.ext (Prod.ext rfl h'.symm)

/-- Two vertices of one column are joined by a walk inside the column. -/
theorem boxColumn_walkIn {k j : Nat} (hj : j < k) {a b : Nat} (ha : a < k) (hb : b < k)
    (h : a ≤ b) :
    WalkIn (boxGraph k) (boxColumn k j hj) ⟨(a, j), ⟨ha, hj⟩⟩ ⟨(b, j), ⟨hb, hj⟩⟩ := by
  have hk : 0 < k := by omega
  have hchain : ChainAdj (gridGraph k) (colList j a (b - a)) :=
    colList_chainAdj hj (b - a) (by omega)
  have hchain' : ChainAdj (boxGraph k) ((colList j a (b - a)).map (boxOf k hk)) :=
    chainAdj_boxOf hk hchain
  refine ⟨(colList j a (b - a)).map (boxOf k hk), ?_, ?_, ?_, hchain'⟩
  · rw [List.head?_map, colList_head]
    exact congrArg some (boxOf_eq hk ⟨ha, hj⟩)
  · rw [List.getLast?_map, colList_getLast, Nat.add_sub_of_le h]
    exact congrArg some (boxOf_eq hk ⟨hb, hj⟩)
  · intro z hz
    rw [List.mem_map] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    rw [mem_boxColumn_iff]
    rw [boxOf_val (p := p) ⟨by have := colList_fst_le hp; omega,
      by have := colList_mem hp; omega⟩]
    exact colList_mem hp

/-- The column walk avoids `S` when `S` has no point on that column. -/
theorem boxColumn_avoid {k j : Nat} (hj : j < k) {S : List (Box k)}
    (hno : ∀ z, z ∈ S → z.val.2 ≠ j) {a b : Nat} (ha : a < k) (hb : b < k) (h : a ≤ b) :
    WalkIn (boxGraph k) (boxAvoid k S) ⟨(a, j), ⟨ha, hj⟩⟩ ⟨(b, j), ⟨hb, hj⟩⟩ :=
  walkIn_subset (fun z hz => mem_boxAvoid.mpr ⟨mem_boxVertices z, fun hzS =>
    hno z hzS ((mem_boxColumn_iff hj).mp hz)⟩) (boxColumn_walkIn hj ha hb h)

/-- **The separator bridge**: if `S` separates `u` from `v` and `u` reaches a
whole row `i₁` while `v` reaches a whole row `i₂` inside the complement of `S`,
then `S` has at least `k` vertices. -/
theorem length_ge_of_separates_rows {k : Nat} (hk : 0 < k) {S : List (Box k)}
    {i₁ i₂ : Nat} (h₁ : i₁ < k) (h₂ : i₂ < k) {u v : Box k}
    (hu : ∀ (a : Nat) (ha : a < k), WalkIn (boxGraph k) (boxAvoid k S) u ⟨(i₁, a), ⟨h₁, ha⟩⟩)
    (hv : ∀ (a : Nat) (ha : a < k), WalkIn (boxGraph k) (boxAvoid k S) v ⟨(i₂, a), ⟨h₂, ha⟩⟩)
    (hsep : ¬ WalkIn (boxGraph k) (boxAvoid k S) u v) :
    k ≤ S.length := by
  have hcol : ∀ j, j < k → ∃ z, z ∈ S ∧ z.val.2 = j := by
    intro j hj
    apply Classical.byContradiction
    intro hno
    have hno' : ∀ z, z ∈ S → z.val.2 ≠ j := fun z hz hzj => hno ⟨z, hz, hzj⟩
    have hw : WalkIn (boxGraph k) (boxAvoid k S)
        (⟨(i₁, j), ⟨h₁, hj⟩⟩ : Box k) ⟨(i₂, j), ⟨h₂, hj⟩⟩ := by
      rcases Nat.le_total i₁ i₂ with hle | hle
      · exact boxColumn_avoid hj hno' h₁ h₂ hle
      · exact walkIn_symm (boxColumn_avoid hj hno' h₂ h₁ hle)
    exact hsep (walkIn_trans (hu j hj) (walkIn_trans hw (walkIn_symm (hv j hj))))
  have hhit : IsHittingSet S (boxBramble k hk) := by
    intro b hb
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp hb
    obtain ⟨z, hzS, hzj⟩ := hcol j hj
    exact ⟨z, mem_boxCross.mpr (mem_cross.mpr (Or.inr ⟨hzj, z.2.1⟩)), hzS⟩
  exact order_boxBramble hk S hhit

/-! ## The full-row hypothesis is not removable

The full-row hypothesis of `length_ge_of_separates_rows` is not removable: one
vertex per row does not separate-count.  At `k = 3` the two-point set
`{(0,1), (1,0)}` isolates `(0,0)` from `(2,2)`. -/

/-- A walk whose head has property `P`, whose vertices all have `Q`, and whose
steps preserve `P` when taken from a `Q` vertex, has every vertex `P`. -/
theorem chainAdj_forall_of_head {V : Type u} {G : SimpleGraph V} {Q P : V → Prop} :
    ∀ {l : List V}, ChainAdj G l → (∀ z ∈ l, Q z) →
      (∀ z, l.head? = some z → P z) →
      (∀ x, P x → ∀ y, Q y → (x = y ∨ G.Adj x y) → P y) → ∀ z ∈ l, P z
  | [], _, _, _, _ => by intro z hz; cases hz
  | [x], _, _, hhead, _ => by
      intro z hz
      rw [List.mem_singleton] at hz
      rw [hz]
      exact hhead x rfl
  | x :: y :: t, hchain, hQ, hhead, hstep => by
      have hx : P x := hhead x rfl
      have hy : P y := hstep x hx y (hQ y (by simp)) hchain.1
      have hQ' : ∀ z ∈ y :: t, Q z := fun z hz => hQ z (List.mem_cons_of_mem _ hz)
      have hhead' : ∀ z, (y :: t).head? = some z → P z := fun z hz => by
        have hyz : y = z := by simpa using hz
        rw [← hyz]
        exact hy
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · exact chainAdj_forall_of_head (l := y :: t) hchain.2 hQ' hhead' hstep z hz'

/-- The two-point set `{(0,1), (1,0)}` of the `3 × 3` grid; it isolates `(0,0)`. -/
def cutS : List (Box 3) := [⟨(0, 1), by decide⟩, ⟨(1, 0), by decide⟩]

/-- `cutS` separates the origin from `(2,2)`: the origin has no neighbour outside
`cutS`, so no walk avoiding `cutS` can leave it. -/
theorem not_walkIn_cutS :
    ¬ WalkIn (boxGraph 3) (boxAvoid 3 cutS) ⟨(0, 0), by decide⟩ ⟨(2, 2), by decide⟩ := by
  rintro ⟨l, hhead, hlast, hsub, hchain⟩
  have hkey : ∀ z ∈ l, z = (⟨(0, 0), by decide⟩ : Box 3) := by
    refine chainAdj_forall_of_head (G := boxGraph 3)
      (Q := fun z => z ∈ boxAvoid 3 cutS)
      (P := fun z => z = (⟨(0, 0), by decide⟩ : Box 3)) hchain hsub ?_ ?_
    · intro z hz
      rw [hhead] at hz
      simpa using hz.symm
    · intro x hx y hy hadj
      rw [hx] at hadj
      rcases hadj with hxy | hadj
      · exact hxy.symm
      · exfalso
        have hyS : y ∈ cutS := by
          have hadj' : GridAdj ((0, 0) : Nat × Nat) y.val := hadj
          rcases hadj' with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
          · have hyv : y = ⟨(0, 1), by decide⟩ := Subtype.ext (Prod.ext h1.symm h2.symm)
            rw [hyv]
            rw [cutS]
            exact List.mem_cons_self
          · omega
          · have hyv : y = ⟨(1, 0), by decide⟩ := Subtype.ext (Prod.ext h2.symm h1.symm)
            rw [hyv]
            rw [cutS]
            exact List.mem_cons_of_mem _ List.mem_cons_self
          · omega
        exact (mem_boxAvoid.mp hy).2 hyS
  have hmem : (⟨(2, 2), by decide⟩ : Box 3) ∈ l := mem_of_getLast?_eq_some hlast
  have hval : ((2, 2) : Nat × Nat) = (0, 0) := congrArg Subtype.val (hkey _ hmem)
  exact absurd hval (by decide)

/-- A vertex of the walk set walks to itself inside it. -/
theorem walkIn_refl {V : Type u} {G : SimpleGraph V} {S : List V} {u : V} (hu : u ∈ S) :
    WalkIn G S u u :=
  ⟨[u], rfl, rfl, fun z hz => by
    rw [List.mem_singleton] at hz
    rw [hz]
    exact hu, trivial⟩

/-- **The single-vertex version of `length_ge_of_separates_rows` is false**: it
is not enough that each side contains *one* vertex of its row.  At `k = 3` the
two-point set `cutS` separates `(0,0)` from `(2,2)`, and both endpoints are
vertices of their rows. -/
theorem single_vertex_insufficient :
    ¬ ∀ (S : List (Box 3)) (i₁ i₂ a b : Nat) (h₁ : i₁ < 3) (h₂ : i₂ < 3)
      (ha : a < 3) (hb : b < 3) (u v : Box 3),
      WalkIn (boxGraph 3) (boxAvoid 3 S) u ⟨(i₁, a), ⟨h₁, ha⟩⟩ →
      WalkIn (boxGraph 3) (boxAvoid 3 S) v ⟨(i₂, b), ⟨h₂, hb⟩⟩ →
      ¬ WalkIn (boxGraph 3) (boxAvoid 3 S) u v → 3 ≤ S.length := by
  intro h
  have hu : (⟨(0, 0), by decide⟩ : Box 3) ∈ boxAvoid 3 cutS :=
    mem_boxAvoid.mpr ⟨mem_boxVertices _, by decide⟩
  have hv : (⟨(2, 2), by decide⟩ : Box 3) ∈ boxAvoid 3 cutS :=
    mem_boxAvoid.mpr ⟨mem_boxVertices _, by decide⟩
  have := h cutS 0 2 0 2 (by decide) (by decide) (by decide) (by decide)
    ⟨(0, 0), by decide⟩ ⟨(2, 2), by decide⟩ (walkIn_refl hu) (walkIn_refl hv) not_walkIn_cutS
  have hlen : cutS.length = 2 := rfl
  omega

/-! ## The column form of the bridge

The column orientation of the bridge: a set separating two columns has at
least `k` vertices.  The proof is the row-column mirror of the one above, with
the row walk in place of the column walk. -/

/-- The `i`-th row as a vertex set. -/
def boxRow (k i : Nat) (hi : i < k) : List (Box k) :=
  (List.range k).attach.map (fun j =>
    (⟨(i, j.1), ⟨hi, List.mem_range.mp j.2⟩⟩ : Box k))

/-- A vertex is in row `i` exactly when its first coordinate is `i`. -/
theorem mem_boxRow_iff {k i : Nat} (hi : i < k) {z : Box k} :
    z ∈ boxRow k i hi ↔ z.val.1 = i := by
  rw [boxRow, List.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    rfl
  · intro h
    obtain ⟨p, hp⟩ := z
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy⟩ := hp
    have h' : x = i := h
    refine ⟨⟨y, List.mem_range.mpr hy⟩, List.mem_attach _ _, ?_⟩
    exact Subtype.ext (Prod.ext h'.symm rfl)

/-- Two vertices of one row are joined by a walk inside the row. -/
theorem boxRow_walkIn {k i : Nat} (hi : i < k) {a b : Nat} (ha : a < k) (hb : b < k)
    (h : a ≤ b) :
    WalkIn (boxGraph k) (boxRow k i hi) ⟨(i, a), ⟨hi, ha⟩⟩ ⟨(i, b), ⟨hi, hb⟩⟩ := by
  have hk : 0 < k := by omega
  have hchain : ChainAdj (gridGraph k) (rowList i a (b - a)) :=
    rowList_chainAdj hi (b - a) (by omega)
  have hchain' : ChainAdj (boxGraph k) ((rowList i a (b - a)).map (boxOf k hk)) :=
    chainAdj_boxOf hk hchain
  refine ⟨(rowList i a (b - a)).map (boxOf k hk), ?_, ?_, ?_, hchain'⟩
  · rw [List.head?_map, rowList_head]
    exact congrArg some (boxOf_eq hk ⟨hi, ha⟩)
  · rw [List.getLast?_map, rowList_getLast, Nat.add_sub_of_le h]
    exact congrArg some (boxOf_eq hk ⟨hi, hb⟩)
  · intro z hz
    rw [List.mem_map] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    rw [mem_boxRow_iff]
    rw [boxOf_val (p := p) ⟨by have := rowList_mem hp; omega,
      by have := rowList_snd_le hp; omega⟩]
    exact rowList_mem hp

/-- **The column form of the bridge**: if `S` separates `u` from `v`, `u`
reaches a whole column `j₁` and `v` reaches a whole column `j₂` inside the
complement of `S`, then `S` has at least `k` vertices. This is the form a
column cut of the grid uses. -/
theorem length_ge_of_separates_cols {k : Nat} (hk : 0 < k) {S : List (Box k)}
    {j₁ j₂ : Nat} (hj₁ : j₁ < k) (hj₂ : j₂ < k) {u v : Box k}
    (hu : ∀ (a : Nat) (ha : a < k), WalkIn (boxGraph k) (boxAvoid k S) u ⟨(a, j₁), ⟨ha, hj₁⟩⟩)
    (hv : ∀ (a : Nat) (ha : a < k), WalkIn (boxGraph k) (boxAvoid k S) v ⟨(a, j₂), ⟨ha, hj₂⟩⟩)
    (hsep : ¬ WalkIn (boxGraph k) (boxAvoid k S) u v) :
    k ≤ S.length := by
  have hrow : ∀ i, i < k → ∃ z, z ∈ S ∧ z.val.1 = i := by
    intro i hi
    apply Classical.byContradiction
    intro hno
    have hno' : ∀ z, z ∈ S → z.val.1 ≠ i := fun z hz hzi => hno ⟨z, hz, hzi⟩
    have hw : WalkIn (boxGraph k) (boxAvoid k S)
        (⟨(i, j₁), ⟨hi, hj₁⟩⟩ : Box k) ⟨(i, j₂), ⟨hi, hj₂⟩⟩ := by
      rcases Nat.le_total j₁ j₂ with hle | hle
      · exact walkIn_subset (fun z hz => mem_boxAvoid.mpr ⟨mem_boxVertices z, fun hzS =>
          hno' z hzS ((mem_boxRow_iff hi).mp hz)⟩) (boxRow_walkIn hi hj₁ hj₂ hle)
      · exact walkIn_symm (walkIn_subset (fun z hz => mem_boxAvoid.mpr ⟨mem_boxVertices z,
          fun hzS => hno' z hzS ((mem_boxRow_iff hi).mp hz)⟩) (boxRow_walkIn hi hj₂ hj₁ hle))
    exact hsep (walkIn_trans (hu i hi) (walkIn_trans hw (walkIn_symm (hv i hi))))
  have hhit : IsHittingSet S (boxBramble k hk) := by
    intro b hb
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp hb
    obtain ⟨z, hzS, hzi⟩ := hrow i hi
    exact ⟨z, mem_boxCross.mpr (mem_cross.mpr (Or.inl ⟨hzi, z.2.2⟩)), hzS⟩
  exact order_boxBramble hk S hhit

/-- **The single-vertex version of `length_ge_of_separates_cols` is false**:
the same corner witness as for the row form, read along columns. -/
theorem single_vertex_insufficient_cols :
    ¬ ∀ (S : List (Box 3)) (j₁ j₂ a b : Nat) (h₁ : j₁ < 3) (h₂ : j₂ < 3)
      (ha : a < 3) (hb : b < 3) (u v : Box 3),
      WalkIn (boxGraph 3) (boxAvoid 3 S) u ⟨(a, j₁), ⟨ha, h₁⟩⟩ →
      WalkIn (boxGraph 3) (boxAvoid 3 S) v ⟨(b, j₂), ⟨hb, h₂⟩⟩ →
      ¬ WalkIn (boxGraph 3) (boxAvoid 3 S) u v → 3 ≤ S.length := by
  intro h
  have hu : (⟨(0, 0), by decide⟩ : Box 3) ∈ boxAvoid 3 cutS :=
    mem_boxAvoid.mpr ⟨mem_boxVertices _, by decide⟩
  have hv : (⟨(2, 2), by decide⟩ : Box 3) ∈ boxAvoid 3 cutS :=
    mem_boxAvoid.mpr ⟨mem_boxVertices _, by decide⟩
  have := h cutS 0 2 0 2 (by decide) (by decide) (by decide) (by decide)
    ⟨(0, 0), by decide⟩ ⟨(2, 2), by decide⟩ (walkIn_refl hu) (walkIn_refl hv) not_walkIn_cutS
  have hlen : cutS.length = 2 := rfl
  omega

/-! ## Sharpness of the bridge

The bound `k` is attained: a row separates the rows above it from the rows below
it, and it has exactly `k` vertices. -/

theorem boxRow_length (k i : Nat) (hi : i < k) : (boxRow k i hi).length = k := by
  rw [boxRow, List.length_map, List.length_attach, List.length_range]

/-- A chain whose vertices avoid row `r` and whose head is above `r` stays above
`r`: a grid step changes the first coordinate by at most one. -/
theorem chainAdj_fst_lt_of_head {k r : Nat} {l : List (Box k)} (hchain : ChainAdj (boxGraph k) l)
    (havoid : ∀ z ∈ l, z.val.1 ≠ r) {p : Box k} (hhead : l.head? = some p) (hp : p.val.1 < r) :
    ∀ z ∈ l, z.val.1 < r :=
  chainAdj_forall_of_head hchain havoid
    (fun z hz => by
      rw [hhead] at hz
      have hzp : z = p := by simpa using hz.symm
      rw [hzp]
      exact hp)
    (fun x hx y hy hadj => by
      rcases hadj with rfl | hadj
      · exact hx
      · have hle : y.val.1 ≤ x.val.1 + 1 := by
          rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
        omega)

/-- A row separator keeps every row it does not contain reachable: the walk
stays inside that row. -/
theorem rowSeparator_reaches {k r i : Nat} (hr : r < k) (hir : i ≠ r) (hi : i < k) :
    ∀ (a : Nat) (ha : a < k),
      WalkIn (boxGraph k) (boxAvoid k (boxRow k r hr))
        ⟨(i, 0), ⟨hi, by omega⟩⟩ ⟨(i, a), ⟨hi, ha⟩⟩ := by
  intro a ha
  refine walkIn_subset (fun z hz => mem_boxAvoid.mpr ⟨mem_boxVertices z, fun hzS => ?_⟩)
    (boxRow_walkIn hi (Nat.zero_lt_of_lt hi) ha (Nat.zero_le a))
  have h1 : z.val.1 = i := (mem_boxRow_iff hi).mp hz
  have h2 : z.val.1 = r := (mem_boxRow_iff hr).mp hzS
  omega

/-- A row separator separates the rows above it from the rows below it: a walk
avoiding row `r` cannot change from first coordinate `< r` to `> r`. -/
theorem rowSeparator_separates {k r i₁ i₂ : Nat} (hr : r < k) (h₁ : i₁ < r) (h₂ : r < i₂)
    (h₂k : i₂ < k) :
    ¬ WalkIn (boxGraph k) (boxAvoid k (boxRow k r hr))
      ⟨(i₁, 0), ⟨by omega, by omega⟩⟩ ⟨(i₂, 0), ⟨by omega, by omega⟩⟩ := by
  rintro ⟨l, hhead, hlast, hsub, hchain⟩
  have havoid : ∀ z ∈ l, z.val.1 ≠ r := fun z hz hzr =>
    (mem_boxAvoid.mp (hsub z hz)).2 ((mem_boxRow_iff hr).mpr hzr)
  have hlt := chainAdj_fst_lt_of_head hchain havoid hhead
    (p := (⟨(i₁, 0), ⟨by omega, by omega⟩⟩ : Box k)) (by omega)
  have hmem : (⟨(i₂, 0), ⟨by omega, by omega⟩⟩ : Box k) ∈ l := mem_of_getLast?_eq_some hlast
  have h := hlt _ hmem
  have hv : (⟨(i₂, 0), ⟨by omega, by omega⟩⟩ : Box k).val.1 = i₂ := rfl
  omega

/-- **The separator bound in every supergraph of the grid**: if `H` contains the
`k × k` grid, a set separating two full columns of `H` still has at least `k`
vertices. The bramble is the same; only the graph it lives in changes. -/
theorem length_ge_of_separates_cols_of_le {k : Nat} (hk : 0 < k) {H : SimpleGraph (Box k)}
    (hGH : (boxGraph k).Le H) {S : List (Box k)}
    {j₁ j₂ : Nat} (hj₁ : j₁ < k) (hj₂ : j₂ < k) {u v : Box k}
    (hu : ∀ (a : Nat) (ha : a < k), WalkIn H (boxAvoid k S) u ⟨(a, j₁), ⟨ha, hj₁⟩⟩)
    (hv : ∀ (a : Nat) (ha : a < k), WalkIn H (boxAvoid k S) v ⟨(a, j₂), ⟨ha, hj₂⟩⟩)
    (hsep : ¬ WalkIn H (boxAvoid k S) u v) :
    k ≤ S.length := by
  have hrow : ∀ i, i < k → ∃ z, z ∈ S ∧ z.val.1 = i := by
    intro i hi
    apply Classical.byContradiction
    intro hno
    have hno' : ∀ z, z ∈ S → z.val.1 ≠ i := fun z hz hzi => hno ⟨z, hz, hzi⟩
    have hw : WalkIn H (boxAvoid k S)
        (⟨(i, j₁), ⟨hi, hj₁⟩⟩ : Box k) ⟨(i, j₂), ⟨hi, hj₂⟩⟩ := by
      rcases Nat.le_total j₁ j₂ with hle | hle
      · exact walkIn_mono hGH (walkIn_subset (fun z hz => mem_boxAvoid.mpr ⟨mem_boxVertices z,
          fun hzS => hno' z hzS ((mem_boxRow_iff hi).mp hz)⟩) (boxRow_walkIn hi hj₁ hj₂ hle))
      · exact walkIn_mono hGH (walkIn_symm (walkIn_subset (fun z hz => mem_boxAvoid.mpr
          ⟨mem_boxVertices z, fun hzS => hno' z hzS ((mem_boxRow_iff hi).mp hz)⟩)
          (boxRow_walkIn hi hj₂ hj₁ hle)))
    exact hsep (walkIn_trans (hu i hi) (walkIn_trans hw (walkIn_symm (hv i hi))))
  have hhit : IsHittingSet S (boxBramble k hk) := by
    intro b hb
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp hb
    obtain ⟨z, hzS, hzi⟩ := hrow i hi
    exact ⟨z, mem_boxCross.mpr (mem_cross.mpr (Or.inl ⟨hzi, z.2.2⟩)), hzS⟩
  exact order_boxBramble hk S hhit

/-! ## The separator number of the grid

The left-right separator number of the `k × k` grid is exactly `k`: at least
`k` by the row argument, and an interior column attains it. -/

/-- **A left-right separator of the `k × k` grid has at least `k` vertices**: if
no walk avoiding `S` joins a vertex of column `0` to a vertex of column `k - 1`,
then every row meets `S`. -/
theorem separator_cols_length_ge {k : Nat} (hk : 0 < k) {S : List (Box k)}
    (hsep : ∀ u ∈ boxColumn k 0 hk, ∀ v ∈ boxColumn k (k - 1) (by omega),
      ¬ WalkIn (boxGraph k) (boxAvoid k S) u v) :
    k ≤ S.length := by
  have hrow : ∀ i, i < k → ∃ z, z ∈ S ∧ z.val.1 = i := by
    intro i hi
    apply Classical.byContradiction
    intro hno
    have hno' : ∀ z, z ∈ S → z.val.1 ≠ i := fun z hz hzi => hno ⟨z, hz, hzi⟩
    have hset : ∀ z, z ∈ boxRow k i hi → z ∈ boxAvoid k S := fun z hz =>
      mem_boxAvoid.mpr ⟨mem_boxVertices z, fun hzS => hno' z hzS ((mem_boxRow_iff hi).mp hz)⟩
    have hw : WalkIn (boxGraph k) (boxAvoid k S) ⟨(i, 0), ⟨hi, hk⟩⟩
        ⟨(i, k - 1), ⟨hi, by omega⟩⟩ :=
      walkIn_subset hset (boxRow_walkIn hi hk (by omega) (Nat.zero_le _))
    exact hsep ⟨(i, 0), ⟨hi, hk⟩⟩ ((mem_boxColumn_iff hk).mpr rfl)
      ⟨(i, k - 1), ⟨hi, by omega⟩⟩ ((mem_boxColumn_iff (by omega)).mpr rfl) hw
  have hhit : IsHittingSet S (boxBramble k hk) := by
    intro b hb
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp hb
    obtain ⟨z, hzS, hzi⟩ := hrow i hi
    exact ⟨z, mem_boxCross.mpr (mem_cross.mpr (Or.inl ⟨hzi, z.2.2⟩)), hzS⟩
  exact order_boxBramble hk S hhit

/-- A chain whose vertices avoid column `c` and whose head is left of `c` stays
left of `c`: a grid step changes the second coordinate by at most one. -/
theorem chainAdj_snd_lt_of_head {k c : Nat} {l : List (Box k)} (hchain : ChainAdj (boxGraph k) l)
    (havoid : ∀ z ∈ l, z.val.2 ≠ c) {p : Box k} (hhead : l.head? = some p) (hp : p.val.2 < c) :
    ∀ z ∈ l, z.val.2 < c :=
  chainAdj_forall_of_head hchain havoid
    (fun z hz => by
      rw [hhead] at hz
      have hzp : z = p := by simpa using hz.symm
      rw [hzp]
      exact hp)
    (fun x hx y hy hadj => by
      rcases hadj with rfl | hadj
      · exact hx
      · have hle : y.val.2 ≤ x.val.2 + 1 := by
          rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
        omega)

/-- A column strictly inside the grid separates its left side from its right
side: no walk avoiding it joins column `0` to column `k - 1`. -/
theorem boxColumn_separates {k c : Nat} (hk : 0 < k) (hc : c < k) (h0 : 0 < c) :
    ∀ u ∈ boxColumn k 0 hk, ∀ v ∈ boxColumn k (k - 1) (by omega),
      ¬ WalkIn (boxGraph k) (boxAvoid k (boxColumn k c hc)) u v := by
  intro u hu v hv
  rintro ⟨l, hhead, hlast, hsub, hchain⟩
  have havoid : ∀ z ∈ l, z.val.2 ≠ c := fun z hz hzc =>
    (mem_boxAvoid.mp (hsub z hz)).2 ((mem_boxColumn_iff hc).mpr hzc)
  have hu2 : u.val.2 = 0 := (mem_boxColumn_iff hk).mp hu
  have hlt := chainAdj_snd_lt_of_head hchain havoid hhead (p := u) (by rw [hu2]; exact h0)
  have hmem : v ∈ l := mem_of_getLast?_eq_some hlast
  have hv2 : v.val.2 = k - 1 := (mem_boxColumn_iff (by omega)).mp hv
  have := hlt v hmem
  omega

/-- The upper half: with `1 < k` an interior column is a separator of `k`
vertices, so the lower bound `separator_cols_length_ge` is attained. -/
theorem exists_separator_cols_length_eq {k : Nat} (hk : 1 < k) :
    ∃ S : List (Box k), S.length = k ∧
      (∀ u ∈ boxColumn k 0 (by omega), ∀ v ∈ boxColumn k (k - 1) (by omega),
        ¬ WalkIn (boxGraph k) (boxAvoid k S) u v) :=
  ⟨boxColumn k 1 (by omega), boxColumn_length (by omega),
    boxColumn_separates (by omega) (by omega) (by omega)⟩

/-- **The row form of the separator bound**: if no walk avoiding `S` joins row
`0` to row `k - 1`, then every column meets `S`, so `S` has at least `k`
vertices. -/
theorem separator_rows_length_ge {k : Nat} (hk : 0 < k) {S : List (Box k)}
    (hsep : ∀ u ∈ boxRow k 0 hk, ∀ v ∈ boxRow k (k - 1) (by omega),
      ¬ WalkIn (boxGraph k) (boxAvoid k S) u v) :
    k ≤ S.length := by
  have hcol : ∀ j, j < k → ∃ z, z ∈ S ∧ z.val.2 = j := by
    intro j hj
    apply Classical.byContradiction
    intro hno
    have hno' : ∀ z, z ∈ S → z.val.2 ≠ j := fun z hz hzj => hno ⟨z, hz, hzj⟩
    have hset : ∀ z, z ∈ boxColumn k j hj → z ∈ boxAvoid k S := fun z hz =>
      mem_boxAvoid.mpr ⟨mem_boxVertices z, fun hzS => hno' z hzS ((mem_boxColumn_iff hj).mp hz)⟩
    have hw : WalkIn (boxGraph k) (boxAvoid k S) ⟨(0, j), ⟨hk, hj⟩⟩
        ⟨(k - 1, j), ⟨by omega, hj⟩⟩ :=
      walkIn_subset hset (boxColumn_walkIn hj hk (by omega) (Nat.zero_le _))
    exact hsep ⟨(0, j), ⟨hk, hj⟩⟩ ((mem_boxRow_iff hk).mpr rfl)
      ⟨(k - 1, j), ⟨by omega, hj⟩⟩ ((mem_boxRow_iff (by omega)).mpr rfl) hw
  have hhit : IsHittingSet S (boxBramble k hk) := by
    intro b hb
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_boxParts.mp hb
    obtain ⟨z, hzS, hzj⟩ := hcol j hj
    exact ⟨z, mem_boxCross.mpr (mem_cross.mpr (Or.inr ⟨hzj, z.2.1⟩)), hzS⟩
  exact order_boxBramble hk S hhit

/-- An interior row separates the top row from the bottom row: no walk avoiding
it joins row `0` to row `k - 1`. -/
theorem boxRow_separates {k c : Nat} (hk : 0 < k) (hc : c < k) (h0 : 0 < c) :
    ∀ u ∈ boxRow k 0 hk, ∀ v ∈ boxRow k (k - 1) (by omega),
      ¬ WalkIn (boxGraph k) (boxAvoid k (boxRow k c hc)) u v := by
  intro u hu v hv
  rintro ⟨l, hhead, hlast, hsub, hchain⟩
  have havoid : ∀ z ∈ l, z.val.1 ≠ c := fun z hz hzc =>
    (mem_boxAvoid.mp (hsub z hz)).2 ((mem_boxRow_iff hc).mpr hzc)
  have hu1 : u.val.1 = 0 := (mem_boxRow_iff hk).mp hu
  have hlt := chainAdj_fst_lt_of_head hchain havoid hhead (p := u) (by rw [hu1]; exact h0)
  have hmem : v ∈ l := mem_of_getLast?_eq_some hlast
  have hv1 : v.val.1 = k - 1 := (mem_boxRow_iff (by omega)).mp hv
  have := hlt v hmem
  omega

/-- The upper half in the row orientation: an interior row is a separator of
`k` vertices. -/
theorem exists_separator_rows_length_eq {k : Nat} (hk : 1 < k) :
    ∃ S : List (Box k), S.length = k ∧
      (∀ u ∈ boxRow k 0 (by omega), ∀ v ∈ boxRow k (k - 1) (by omega),
        ¬ WalkIn (boxGraph k) (boxAvoid k S) u v) :=
  ⟨boxRow k 1 (by omega), boxRow_length k 1 (by omega),
    boxRow_separates (by omega) (by omega) (by omega)⟩

/-- A column `i` stays reachable from its bottom vertex after removing another
column: the walk stays inside column `i`. -/
theorem colSeparator_reaches {k c i : Nat} (hc : c < k) (hci : i ≠ c) (hi : i < k) :
    ∀ (a : Nat) (ha : a < k),
      WalkIn (boxGraph k) (boxAvoid k (boxColumn k c hc))
        ⟨(0, i), ⟨by omega, hi⟩⟩ ⟨(a, i), ⟨ha, hi⟩⟩ := by
  intro a ha
  refine walkIn_subset (fun z hz => mem_boxAvoid.mpr ⟨mem_boxVertices z, fun hzS => ?_⟩)
    (boxColumn_walkIn hi (Nat.zero_lt_of_lt hi) ha (Nat.zero_le a))
  have h1 : z.val.2 = i := (mem_boxColumn_iff hi).mp hz
  have h2 : z.val.2 = c := (mem_boxColumn_iff hc).mp hzS
  omega

/-- **The column bridge is sharp in its own form**: with `2 < k` there is a
separator of exactly `k` vertices such that both whole boundary columns are
reachable inside its complement and the two columns are separated - the exact
hypotheses of `length_ge_of_separates_cols` at `j₁ = 0`, `j₂ = k - 1`. -/
theorem exists_bridge_cols_sharp {k : Nat} (hk : 2 < k) :
    ∃ S : List (Box k), S.length = k ∧
      (∀ (a : Nat) (ha : a < k),
        WalkIn (boxGraph k) (boxAvoid k S) ⟨(0, 0), ⟨by omega, by omega⟩⟩
          ⟨(a, 0), ⟨ha, by omega⟩⟩) ∧
      (∀ (a : Nat) (ha : a < k),
        WalkIn (boxGraph k) (boxAvoid k S) ⟨(k - 1, k - 1), ⟨by omega, by omega⟩⟩
          ⟨(a, k - 1), ⟨ha, by omega⟩⟩) ∧
      ¬ WalkIn (boxGraph k) (boxAvoid k S) ⟨(0, 0), ⟨by omega, by omega⟩⟩
        ⟨(k - 1, k - 1), ⟨by omega, by omega⟩⟩ := by
  refine ⟨boxColumn k 1 (by omega), boxColumn_length (by omega), ?_, ?_, ?_⟩
  · intro a ha
    exact colSeparator_reaches (k := k) (c := 1) (i := 0) (by omega) (by omega) (by omega) a ha
  · intro a ha
    exact walkIn_trans
      (walkIn_symm (colSeparator_reaches (k := k) (c := 1) (i := k - 1) (by omega) (by omega)
        (by omega) (k - 1) (by omega)))
      (colSeparator_reaches (k := k) (c := 1) (i := k - 1) (by omega) (by omega) (by omega) a ha)
  · exact boxColumn_separates (k := k) (c := 1) (by omega) (by omega) (by omega)
      ⟨(0, 0), ⟨by omega, by omega⟩⟩ ((mem_boxColumn_iff (by omega)).mpr rfl)
      ⟨(k - 1, k - 1), ⟨by omega, by omega⟩⟩ ((mem_boxColumn_iff (by omega)).mpr rfl)

end Grid

end Archive.Combinatorics