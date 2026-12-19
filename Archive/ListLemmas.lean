import Init

/-!
# Generic list lemmas

Lean 4.36 core provides `List.Perm`, `List.Nodup`, `List.Sublist` and basic
membership lemmas, but not the cardinality/`flatMap` lemmas needed below.
Everything here is proved, not assumed.
-/

namespace Archive
universe u v

variable {α : Type u} {β : Type v}

/-- If every element of a duplicate-free list occurs in another list, the first
list is no longer than the second. (Pigeonhole principle, proved by induction.) -/
theorem length_le_of_nodup_subset {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h : ∀ x, x ∈ l₁ → x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
      have ha : a ∈ l₂ := h a (by simp)
      obtain ⟨s, u, rfl⟩ := List.mem_iff_append.mp ha
      have hnd := List.nodup_cons.mp h₁
      have ht : t.Nodup := hnd.2
      have hsub : ∀ x, x ∈ t → x ∈ s ++ u := by
        intro x hx
        have hx' : x ∈ s ++ a :: u := h x (by simp [hx])
        rcases List.mem_append.mp hx' with h' | h'
        · exact List.mem_append.mpr (Or.inl h')
        · rcases List.mem_cons.mp h' with rfl | h''
          · exact absurd hx hnd.1
          · exact List.mem_append.mpr (Or.inr h'')
      have := ih (l₂ := s ++ u) ht hsub
      simp only [List.length_cons, List.length_append] at this ⊢
      omega

/-- Two duplicate-free complete enumerations of the same type have the same length. -/
theorem length_eq_of_nodup_complete {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₁c : ∀ x, x ∈ l₁) (h₂ : l₂.Nodup) (h₂c : ∀ x, x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm (length_le_of_nodup_subset h₁ (fun x _ => h₂c x))
    (length_le_of_nodup_subset h₂ (fun x _ => h₁c x))

/-- Mapping an injective-on-the-list function preserves `Nodup`. -/
theorem nodup_map {l : List α} {f : α → β}
    (h : l.Nodup) (hinj : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have hnd := List.nodup_cons.mp h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2 ?_⟩
      · intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨b, hb, hfb⟩ := hmem
        have hab : a = b := hinj a (by simp) b (by simp [hb]) hfb.symm
        exact hnd.1 (hab ▸ hb)
      · exact fun a' ha' b hb hf => hinj a' (by simp [ha']) b (by simp [hb]) hf

/-- Concatenation of two lists is empty iff both are empty. -/
theorem append_eq_nil_iff {l₁ l₂ : List α} : l₁ ++ l₂ = [] ↔ l₁ = [] ∧ l₂ = [] := by
  cases l₁ <;> simp

/-- `flatMap` is duplicate-free when the input list is duplicate-free, every image
list is duplicate-free, and distinct inputs have disjoint image lists. -/
theorem nodup_flatMap {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a, a ∈ l → (f a).Nodup)
    (hdisj : ∀ a, a ∈ l → ∀ b, b ∈ l → a ≠ b → ∀ x, x ∈ f a → x ∈ f b → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.flatMap_cons, List.nodup_append]
      have hnd := List.nodup_cons.mp hl
      refine ⟨hf a (by simp), ih hnd.2 (fun b hb => hf b (by simp [hb]))
        (fun b hb c hc hbc => hdisj b (by simp [hb]) c (by simp [hc]) hbc), ?_⟩
      intro x hx y hy
      rw [List.mem_flatMap] at hy
      obtain ⟨b, hb, hyb⟩ := hy
      intro hxy
      exact hdisj a (by simp) b (by simp [hb]) (fun h => hnd.1 (h.symm ▸ hb)) x hx
        (hxy.symm ▸ hyb)

/-- Mapping to `[]` means the list was empty. -/
@[simp] theorem map_eq_nil_iff {l : List α} {f : α → β} : l.map f = [] ↔ l = [] := by
  cases l <;> simp

/-- `flatMap` is empty iff every image list is empty. -/
theorem flatMap_eq_nil_iff {l : List α} {f : α → List β} :
    l.flatMap f = [] ↔ ∀ a, a ∈ l → f a = [] := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.flatMap_cons, append_eq_nil_iff, ih]
      constructor
      · rintro ⟨hfa, hft⟩ b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hfa
        · exact hft b hb'
      · intro h
        exact ⟨h a (by simp), fun b hb => h b (by simp [hb])⟩

/-- If the input list and every image list are non-empty, the `flatMap` is non-empty. -/
theorem flatMap_ne_nil {l : List α} {f : α → List β}
    (hl : l ≠ []) (hf : ∀ a, a ∈ l → f a ≠ []) : l.flatMap f ≠ [] := by
  intro h
  rw [flatMap_eq_nil_iff] at h
  cases l with
  | nil => exact hl rfl
  | cons a t => exact hf a (by simp) (h a (by simp))

/-- A non-empty list has an element. -/
theorem exists_mem_of_ne_nil {l : List α} (h : l ≠ []) : ∃ a, a ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨a, by simp⟩

/-- Every list is either empty or a cons. Constructive, no decidable equality needed. -/
theorem eq_nil_or_exists_cons (l : List α) : l = [] ∨ ∃ a t, l = a :: t := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a t => exact Or.inr ⟨a, t, rfl⟩

/-- Sum of a constant-mapped list is `length * constant`. -/
theorem sum_map_const (l : List α) (k : Nat) : (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      rw [Nat.succ_mul]
      exact Nat.add_comm _ _

/-- For natural-number products, permutation does not change the product. -/
theorem Perm.prod_eq {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.prod = l₂.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
      simp only [List.prod_cons]
      rw [Nat.mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Filtering a duplicate-free list stays duplicate-free. -/
theorem nodup_filter (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.filter_cons]
      have hnd := List.nodup_cons.mp h
      by_cases hp : p a = true
      · rw [ite_eq_left hp, List.nodup_cons]
        exact ⟨fun hmem => hnd.1 (List.mem_filter.mp hmem).1, ih hnd.2⟩
      · rw [ite_eq_right hp]
        exact ih hnd.2

/-- If a mapped list is duplicate-free, so was the original. -/
theorem nodup_of_map {l : List α} {f : α → β} :
    (l.map f).Nodup → l.Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
      intro h
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.nodup_cons]
      exact ⟨fun ha => h.1 (List.mem_map_of_mem ha), ih h.2⟩

/-- Attaching membership proofs preserves duplicate-freeness. -/
theorem nodup_attach {l : List α} (h : l.Nodup) : l.attach.Nodup := by
  apply nodup_of_map (f := Subtype.val)
  rw [show l.attach.map Subtype.val = l from by simp]
  exact h

/-- A sum of terms each bounded by `k` is bounded by `length * k`. -/
theorem sum_map_le (l : List α) (g : α → Nat) (k : Nat) (h : ∀ a, a ∈ l → g a ≤ k) :
    (l.map g).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 : g a ≤ k := h a (by simp)
      have h2 : (t.map g).sum ≤ t.length * k := ih (fun b hb => h b (by simp [hb]))
      omega

/-- A sum of terms each bounded by `k` equals `length * k` iff every term equals `k`. -/
theorem sum_map_eq_iff (l : List α) (g : α → Nat) (k : Nat) (h : ∀ a, a ∈ l → g a ≤ k) :
    (l.map g).sum = l.length * k ↔ ∀ a, a ∈ l → g a = k := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 : g a ≤ k := h a (by simp)
      have h2 : (t.map g).sum ≤ t.length * k := sum_map_le t g k (fun b hb => h b (by simp [hb]))
      have ihh := ih (fun b hb => h b (by simp [hb]))
      constructor
      · intro heq
        have hga : g a = k := by omega
        have hsum : (t.map g).sum = t.length * k := by omega
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hbt
        · exact hga
        · exact ihh.mp hsum b hbt
      · rintro h'
        have hga : g a = k := h' a (by simp)
        have hsum : (t.map g).sum = t.length * k :=
          ihh.mpr (fun b hb => h' b (by simp [hb]))
        rw [hga, hsum]
        omega

/-- Mapping after a `flatMap`: push the map inside. -/
theorem flatMap_map {α β γ : Type} (X : List α) (f : α → List β) (g : β → γ) :
    (X.flatMap f).map g = X.flatMap (fun x => (f x).map g) := by
  induction X with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, List.map_append, List.flatMap_cons, ih]

/-- `flatMap` after a map: the map is absorbed into the function. -/
theorem map_flatMap {α β γ : Type} (X : List α) (f : α → β) (g : β → List γ) :
    (X.map f).flatMap g = X.flatMap (fun x => g (f x)) := by
  induction X with
  | nil => rfl
  | cons a t ih => rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]

/-- The pair form of a nested `flatMap`: the two families are indexed by a pair. -/
theorem flatMap_prod {α β γ : Type} (X : List α) (Y : α → List β) (G : α → β → List γ) :
    X.flatMap (fun x => (Y x).flatMap (fun y => G x y))
      = (X.flatMap (fun x => (Y x).map (fun y => (x, y)))).flatMap (fun p => G p.1 p.2) := by
  induction X with
  | nil => rfl
  | cons a t ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ih]
      rw [map_flatMap]

/-- The sum of a `flatMap` of natural numbers is the sum of the inner sums. -/
theorem sum_flatMap {α : Type} (l : List α) (f : α → List Nat) :
    (l.flatMap f).sum = (l.map (fun x => (f x).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons, List.sum_append, ih]; rfl

/-- Factoring a constant out of a sum of a map. -/
theorem sum_map_mul_right {α : Type} (l : List α) (c : Nat) (g : α → Nat) :
    (l.map (fun x => c * g x)).sum = c * (l.map g).sum := by
  induction l with
  | nil => rw [List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, Nat.mul_zero]
  | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Nat.mul_add]

end Archive