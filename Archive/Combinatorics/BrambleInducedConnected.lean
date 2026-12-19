import Archive.Combinatorics.BrambleHelly
/-!
# The bramble bound for parts connected inside themselves

`BrambleHelly.lean` reduces the bramble hitting-set bound to the rootedness of the
bag families `bagsMeeting G σ b` of the bramble parts.  For a general part that
rootedness can fail: `Bramble.Connected` only asks for a walk in the graph, and
that walk may leave the part.  This file proves the statement for parts that are
*connected inside themselves*: `InducedConnected G b` says every two vertices of
`b` are joined by a walk that stays inside `b`.

A walk is represented here by the list of the vertices it visits (`ChainAdj`:
consecutive vertices are adjacent, equal consecutive vertices allowed so that
walks concatenate).  For an induced-connected part the bags meeting it are the
union of the bag families of its vertices along a walk that visits all of them,
and a union of pairwise intersecting rooted subtrees is again rooted
(`rooted_union` of `BrambleHelly.lean`).  The Helly property (`rooted_helly`) then
produces a single bag hitting every part, and that bag has at most `width + 1`
vertices (`bagOf_length_le`).

Contents:

* `ChainAdj`, `WalkIn` -- walks as vertex lists, and `InducedConnected`;
* `exists_walk_covering` -- a walk inside `S` visiting every vertex of a list;
* `bagFamily` -- the bags containing one fixed vertex;
* `exists_rooted_of_chain` -- the bag families along a walk have a rooted union;
* `rooted_bagsMeeting_of_inducedConnected` -- the bags meeting an induced-connected
  part form a rooted subtree;
* `brambleHittingSetBound_of_inducedConnectivity` -- the bound for induced-connected parts.
-/

namespace Archive.Combinatorics
universe u

variable {V : Type u}

/-! ## Walks as vertex lists -/

/-- The list `l` is a walk in `G`: consecutive vertices are adjacent.  Equal
consecutive vertices are allowed, so that two walks can be concatenated at a
common endpoint without losing the last vertex of the first one. -/
def ChainAdj (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: l => (u = v ∨ G.Adj u v) ∧ ChainAdj G (v :: l)

/-- The tail of a walk is a walk. -/
theorem chainAdj_tail {G : SimpleGraph V} : ∀ {l : List V}, ChainAdj G l → ChainAdj G l.tail
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => h.2

/-- The first edge of a walk. -/
theorem chainAdj_adj {G : SimpleGraph V} {u v : V} {l : List V}
    (h : ChainAdj G (u :: v :: l)) : u = v ∨ G.Adj u v := h.1

/-- Concatenating two walks that meet at an endpoint gives a walk. -/
theorem chainAdj_append {G : SimpleGraph V} {l₂ : List V} :
    ∀ {l₁ : List V}, ChainAdj G l₁ → ChainAdj G l₂ → l₁.getLast? = l₂.head? →
      ChainAdj G (l₁ ++ l₂)
  | [], h₁, _, _ => by rwa [List.nil_append]
  | [x], h₁, h₂, hlast => by
      have hx : l₂.head? = some x := by rw [← hlast]; rfl
      cases l₂ with
      | nil => exact h₂
      | cons y l₂' =>
          have hyx : y = x := by injection hx
          rw [← hyx]
          exact ⟨Or.inl rfl, h₂⟩
  | u :: v :: rest, h₁, h₂, hlast => by
      have ih := chainAdj_append (l₂ := l₂) h₁.2 h₂ (l₁ := v :: rest) hlast
      rw [List.cons_append] at ih ⊢
      exact ⟨h₁.1, ih⟩

/-- `u` and `v` are joined by a walk in `G` all of whose vertices lie in `S`. -/
def WalkIn (G : SimpleGraph V) (S : List V) (u v : V) : Prop :=
  ∃ l : List V, l.head? = some u ∧ l.getLast? = some v ∧
    (∀ z, z ∈ l → z ∈ S) ∧ ChainAdj G l

/-- Every two vertices of `S` are joined by a walk that stays inside `S`. -/
def InducedConnected (G : SimpleGraph V) (S : List V) : Prop :=
  ∀ u, u ∈ S → ∀ v, v ∈ S → WalkIn G S u v

/-! ## Small list lemmas -/

/-- The head of a list is a member. (The `_walk` suffix keeps the name distinct.) -/
theorem mem_of_head?_eq_some_walk {α : Type u} : ∀ {l : List α} {a : α}, l.head? = some a → a ∈ l
  | [], _, h => by cases h
  | b :: _, _, h => by
      injection h with h'
      rw [← h']
      exact List.mem_cons_self

/-- The last element of a list is a member. -/
theorem mem_of_getLast?_eq_some {α : Type u} :
    ∀ {l : List α} {a : α}, l.getLast? = some a → a ∈ l
  | [], _, h => by cases h
  | [b], a, h => by
      have hba : b = a := by injection h
      rw [hba]
      exact List.mem_cons_self
  | b :: c :: l, a, h => by
      have h' : (c :: l).getLast? = some a := h
      exact List.mem_cons_of_mem b (mem_of_getLast?_eq_some h')

/-- The head of an append is the head of the first list, when it is nonempty. -/
theorem head?_append_of_ne_nil {α : Type u} {l m : List α} (h : l ≠ []) :
    (l ++ m).head? = l.head? := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

/-- The last element of an append is the last element of the second list, when it
is nonempty. -/
theorem getLast?_append_of_ne_nil {α : Type u} {l m : List α} (hm : m ≠ []) :
    (l ++ m).getLast? = m.getLast? := by
  induction l with
  | nil => rw [List.nil_append]
  | cons a l ih =>
      have hne : l ++ m ≠ [] := by
        cases l with
        | nil => rwa [List.nil_append]
        | cons b l => exact List.cons_ne_nil _ _
      cases h : l ++ m with
      | nil => rw [h] at hne; exact absurd rfl hne
      | cons b rest =>
          rw [h] at ih
          rw [List.cons_append, h]
          exact ih

/-! ## A walk visiting every vertex of a list -/

/-- A walk from `z0` that visits every vertex of a list `L`, all of whose members
lie in `S`. -/
theorem exists_walk_covering {G : SimpleGraph V} {S : List V}
    (hc : InducedConnected G S) :
    ∀ (L : List V) (z0 : V), (∀ z, z ∈ L → z ∈ S) → z0 ∈ S →
      ∃ w, ∃ l : List V, ChainAdj G l ∧ l.head? = some z0 ∧ l.getLast? = some w ∧
        (∀ z, z ∈ l → z ∈ S) ∧ ∀ z, z ∈ L → z ∈ l
  | [], z0, _, hz0 =>
      ⟨z0, [z0], trivial, rfl, rfl, fun z hz => by rw [List.mem_singleton] at hz; rwa [hz],
        fun z hz => absurd hz List.not_mem_nil⟩
  | a :: L, z0, hL, hz0 => by
      have hL' : ∀ z, z ∈ L → z ∈ S := fun z hz => hL z (List.mem_cons_of_mem a hz)
      have haS : a ∈ S := hL a List.mem_cons_self
      obtain ⟨w, l, hl, hhead, hlast, hsub, hcov⟩ := exists_walk_covering hc L z0 hL' hz0
      obtain ⟨l₂, hhead₂, hlast₂, hsub₂, hl₂⟩ := hc w (hsub w (mem_of_getLast?_eq_some hlast)) a haS
      have hne : l ≠ [] := by
        intro h
        rw [h] at hhead
        cases hhead
      have hl₂ne : l₂ ≠ [] := by
        intro h
        rw [h] at hhead₂
        cases hhead₂
      refine ⟨a, l ++ l₂, chainAdj_append hl hl₂ ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlast, hhead₂]
      · rw [head?_append_of_ne_nil hne, hhead]
      · rw [getLast?_append_of_ne_nil hl₂ne, hlast₂]
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hsub z hz
        · exact hsub₂ z hz
      · intro z hz
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact List.mem_append.mpr (Or.inr (mem_of_getLast?_eq_some hlast₂))
        · exact List.mem_append.mpr (Or.inl (hcov z hz))

/-! ## Bag families -/

/-- The bags of `σ` that contain the vertex `z`. -/
def bagFamily (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (σ : List V) (z : V) : List V :=
  σ.filter (fun x => decide (z ∈ bagOf G σ x))

/-- Membership in a bag family. -/
theorem mem_bagFamily {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} {z x : V} :
    x ∈ bagFamily G σ z ↔ x ∈ σ ∧ z ∈ bagOf G σ x := by
  rw [bagFamily, List.mem_filter]
  exact ⟨fun ⟨hx, hd⟩ => ⟨hx, of_decide_eq_true hd⟩, fun ⟨hx, hz⟩ => ⟨hx, decide_eq_true hz⟩⟩

/-- `Rooted` only depends on membership in the vertex set. -/
theorem Rooted.of_iff {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {σ T T' : List V} {r : V} (h : Rooted G σ T r) (hiff : ∀ x, x ∈ T ↔ x ∈ T') :
    Rooted G σ T' r := by
  obtain ⟨hr, hsub, hseg⟩ := h
  refine ⟨(hiff r).mp hr, fun x hx => hsub x ((hiff x).mpr hx), ?_⟩
  intro x hxT'
  have hxT : x ∈ T := (hiff x).mpr hxT'
  obtain ⟨hrx, hseg'⟩ := hseg x hxT
  exact ⟨hrx, fun y hy hyr => (hiff y).mp (hseg' y hy hyr)⟩

/-- The union of two intersecting rooted subtrees is rooted. -/
theorem exists_rooted_append {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) {T T' : List V} {r r' : V}
    (hT : Rooted G σ T r) (hT' : Rooted G σ T' r')
    (hint : ∃ v, v ∈ T ∧ v ∈ T') : ∃ r'', Rooted G σ (T ++ T') r'' := by
  rcases Nat.le_total (chain G σ r').length (chain G σ r).length with hle | hle
  · exact ⟨r', rooted_union G hσ hT hT' hint hle⟩
  · obtain ⟨v, h1, h2⟩ := hint
    have h := rooted_union G hσ hT' hT ⟨v, h2, h1⟩ hle
    refine ⟨r, h.of_iff ?_⟩
    intro x
    rw [List.mem_append, List.mem_append]
    exact Or.comm

/-! ## The bag families along a walk have a rooted union -/

/-- Along a walk, the bag families of the visited vertices have a rooted union
covering exactly those vertices. -/
theorem exists_rooted_of_chain (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {σ : List V} (hσ : σ.Nodup) (henum : ∀ v : V, v ∈ σ)
    {l : List V} (hl : ChainAdj (fillOrder G σ) l) (hne : l ≠ []) :
    ∃ T r, Rooted G σ T r ∧
      ∀ x, x ∈ T ↔ x ∈ σ ∧ ∃ z, z ∈ l ∧ z ∈ bagOf G σ x := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a l ih =>
      cases l with
      | nil =>
          refine ⟨bagFamily G σ a, a, rooted_bagOf G hσ (henum a), ?_⟩
          intro x
          rw [mem_bagFamily]
          constructor
          · rintro ⟨hx, hz⟩
            exact ⟨hx, a, List.mem_cons_self, hz⟩
          · rintro ⟨hx, z, hz, hzb⟩
            rw [List.mem_singleton] at hz
            exact ⟨hx, hz ▸ hzb⟩
      | cons b l =>
          have hh : ChainAdj (fillOrder G σ) (a :: b :: l) := hl
          have htl : ChainAdj (fillOrder G σ) (b :: l) := hh.2
          have hne' : b :: l ≠ [] := List.cons_ne_nil b l
          obtain ⟨T', r', hroot', hmem'⟩ := ih htl hne'
          have haσ : a ∈ σ := henum a
          have hbσ : b ∈ σ := henum b
          have hbT' : b ∈ T' :=
            (hmem' b).mpr ⟨hbσ, b, List.mem_cons_self, bagOf_self_mem G hbσ⟩
          have hinter : ∃ y, y ∈ bagFamily G σ a ∧ y ∈ T' := by
            rcases hh.1 with hab | hab
            · refine ⟨a, mem_bagFamily.mpr ⟨haσ, ?_⟩, ?_⟩
              · rw [hab]; exact bagOf_self_mem G hbσ
              · rw [hab]; exact hbT'
            · obtain ⟨y, hyσ, hay, hby⟩ := bagOf_edge G hσ haσ hbσ hab
              exact ⟨y, mem_bagFamily.mpr ⟨hyσ, hay⟩,
                (hmem' y).mpr ⟨hyσ, b, List.mem_cons_self, hby⟩⟩
          obtain ⟨r'', hroot''⟩ :=
            exists_rooted_append hσ (rooted_bagOf G hσ haσ) hroot' hinter
          refine ⟨bagFamily G σ a ++ T', r'', hroot'', ?_⟩
          intro x
          rw [List.mem_append, mem_bagFamily, hmem']
          constructor
          · rintro (⟨hx, hzx⟩ | ⟨hx, z, hz, hzx⟩)
            · exact ⟨hx, a, List.mem_cons_self, hzx⟩
            · exact ⟨hx, z, List.mem_cons_of_mem a hz, hzx⟩
          · rintro ⟨hx, z, hz, hzx⟩
            rw [List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact Or.inl ⟨hx, hzx⟩
            · exact Or.inr ⟨hx, z, hz, hzx⟩

/-! ## The bags meeting an induced-connected part are rooted -/

/-- The bags meeting a part connected inside itself form a rooted subtree of the
elimination forest. -/
theorem rooted_bagsMeeting_of_inducedConnected (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {σ : List V} (hσ : σ.Nodup) (henum : ∀ v : V, v ∈ σ)
    {b : List V} (hbne : b ≠ []) (hind : InducedConnected (fillOrder G σ) b) :
    ∃ r, Rooted G σ (bagsMeeting G σ b) r := by
  obtain ⟨z0, hz0⟩ := List.exists_mem_of_ne_nil b hbne
  obtain ⟨w, l, hl, hhead, hlast, hsub, hcov⟩ :=
    exists_walk_covering hind b z0 (fun _ hz => hz) hz0
  have hne : l ≠ [] := by
    intro h
    rw [h] at hhead
    cases hhead
  obtain ⟨T, r, hroot, hmem⟩ := exists_rooted_of_chain G hσ henum hl hne
  refine ⟨r, hroot.of_iff ?_⟩
  intro x
  rw [hmem, mem_bagsMeeting]
  constructor
  · rintro ⟨hx, z, hz, hzb⟩
    exact ⟨hx, z, hsub z hz, hzb⟩
  · rintro ⟨hx, z, hz, hzb⟩
    exact ⟨hx, z, hcov z hz, hzb⟩

/-! ## The bound -/

/-- For induced-connected bramble parts: one bag of at most `width + 1`
vertices hits every part. -/
theorem brambleHittingSetBound_of_inducedConnectivity
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (σ : List V) (hσ : σ.Nodup) (henum : ∀ v : V, v ∈ σ)
    (B : Bramble (fillOrder G σ))
    (hind : ∀ b, b ∈ B.parts → InducedConnected (fillOrder G σ) b) :
    ∃ S : List V, IsHittingSet S B ∧ S.length ≤ width G σ + 1 := by
  by_cases hne : B.parts = []
  · exact ⟨[], (fun b hb => by rw [hne] at hb; exact absurd hb List.not_mem_nil),
      Nat.zero_le _⟩
  · obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil B.parts hne
    obtain ⟨z0, _⟩ := List.exists_mem_of_ne_nil b0 (B.nonempty b0 hb0)
    have hroot : ∀ b, b ∈ B.parts →
        ∃ r, Rooted G σ (bagsMeeting G σ b) r :=
      fun b hb => rooted_bagsMeeting_of_inducedConnected G hσ henum (B.nonempty b hb) (hind b hb)
    let root : List V → V := fun b =>
      if h : b ∈ B.parts then (hroot b h).choose else z0
    have hroot' : ∀ b, b ∈ B.parts →
        Rooted G σ (bagsMeeting G σ b) (root b) := by
      intro b hb
      have hval : root b = (hroot b hb).choose := by
        simp only [root]
        exact dite_eq_left hb
      rw [hval]
      exact (hroot b hb).choose_spec
    obtain ⟨x, hxσ, hHit⟩ := exists_bag_hitting_of_rooted G hσ henum hroot' hne
    exact ⟨bagOf G σ x, hHit, bagOf_length_le G hσ hxσ⟩
