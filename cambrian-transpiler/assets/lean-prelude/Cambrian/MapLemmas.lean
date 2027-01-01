-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

  /-- Reading the key just written. -/
  theorem lookup_insert_self {K V : Type} [DecidableEq K] [Inhabited V] (m : AddressMap K V) (k : K) (v : V) :
      lookup (insert m k v) k = some v := by
    induction m with
    | nil => simp [insert, lookup]
    | cons p rest ih =>
      simp only [insert]; split
      · simp [lookup]
      · rename_i h; simpa [lookup, h] using ih

  /-- A write leaves the other keys alone. -/
  theorem lookup_insert_ne {K V : Type} [DecidableEq K] [Inhabited V] (m : AddressMap K V) {k k' : K} (v : V) (h : k' ≠ k) :
      lookup (insert m k v) k' = lookup m k' := by
    induction m with
    | nil => simp [insert, lookup, Ne.symm h]
    | cons p rest ih =>
      simp only [insert]; split
      · rename_i hp; simp [lookup, hp, Ne.symm h]
      · by_cases hp : p.1 = k'
        · simp [lookup, hp]
        · simpa [lookup, hp] using ih

  /-- The keys after a write: a new key goes last, a known one keeps its place. -/
  theorem keys_insert {K V : Type} [DecidableEq K] (m : AddressMap K V) (k : K) (v : V) :
      keys (insert m k v) = pushKeyIfNew (keys m) k := by
    induction m with
    | nil => simp [insert, keys, pushKeyIfNew]
    | cons p rest ih =>
      simp only [insert]; split
      · rename_i h; simp [keys, pushKeyIfNew, h]
      · rename_i h
        have h' : (k == p.1) = false := by simpa using fun e : k = p.1 => h e.symm
        simp only [keys, pushKeyIfNew, List.map_cons, List.contains_cons, h', Bool.false_or] at ih ⊢
        rw [ih]; split <;> simp

  private theorem find_remove_self {K V : Type} [DecidableEq K] (m : AddressMap K V) (k : K) : (remove m k).find? (fun p => p.1 = k) = none := by
    unfold remove; split
    · rename_i h
      rcases List.eq_nil_or_concat m with rfl | ⟨xs, last, rfl⟩
      · simp
      · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
        have hn := h.2
        simp only [keys, List.concat_eq_append, List.map_append, List.map_cons, List.map_nil, List.nodup_append] at hn
        split
        · rename_i hl
          simp only [List.find?_eq_none, decide_eq_true_eq]
          intro q hq e
          exact hn.2.2 q.1 (List.mem_map_of_mem hq) last.1 (by simp) (e.trans hl.symm)
        · rename_i hl
          simp only [List.find?_eq_none, decide_eq_true_eq, List.mem_map]
          rintro q ⟨r, _, rfl⟩
          split <;> assumption
    · simp

  private theorem find_remove_ne {K V : Type} [DecidableEq K] (m : AddressMap K V) {k k' : K} (hk : k' ≠ k) :
      (remove m k).find? (fun p => p.1 = k') = m.find? (fun p => p.1 = k') := by
    unfold remove; split
    · rename_i h
      rcases List.eq_nil_or_concat m with rfl | ⟨xs, last, rfl⟩
      · simp
      · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
        have hn := h.2
        have hm := h.1
        simp only [keys, List.concat_eq_append, List.map_append, List.map_cons, List.map_nil, List.nodup_append] at hn
        split
        · rename_i hl
          have : ¬ last.1 = k' := fun e => hk (e.symm.trans hl)
          simp [List.find?_append, this]
        · rename_i hl
          have hin : k ∈ keys xs := by
            simp only [keys, List.concat_eq_append, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hm ⊢
            exact hm.resolve_right (Ne.symm hl)
          clear h hm
          have hlast : ∀ q ∈ xs, q.1 ≠ last.1 := fun q hq => hn.2.2 q.1 (List.mem_map_of_mem hq) last.1 (by simp)
          clear hn
          induction xs with
          | nil => simp [keys] at hin
          | cons q rest ih =>
            by_cases hq : q.1 = k
            · have hq' : ¬ q.1 = k' := fun e => hk (e.symm.trans hq)
              by_cases hl' : last.1 = k'
              · have hr : rest.find? (fun p => decide (p.1 = k')) = none := by
                  simp only [List.find?_eq_none, decide_eq_true_eq]
                  intro r hr e
                  exact hlast r (List.mem_cons_of_mem _ hr) (e.trans hl'.symm)
                simp [hq, hl', hr, List.find?_append, Ne.symm hk]
              · simp only [List.map_cons, hq, if_true, List.cons_append, List.find?_cons, hl', decide_false, Ne.symm hk]
                rw [List.find?_append]
                simp only [List.find?_cons, hl', decide_false, List.find?_nil, Option.or_none]
                clear ih hin hlast
                induction rest with
                | nil => simp
                | cons r rs ihr =>
                  by_cases hr : r.1 = k
                  · simp only [List.map_cons, hr, if_true, List.find?_cons, hl', decide_false, Ne.symm hk]; exact ihr
                  · by_cases hr' : r.1 = k'
                    · simp [hr', hk]
                    · simp only [List.map_cons, hr, if_false, List.find?_cons, hr', decide_false]; exact ihr
            · by_cases hq' : q.1 = k'
              · simp [hq', hk]
              · have hin' : k ∈ keys rest := by
                  simp only [keys, List.map_cons, List.mem_cons] at hin ⊢
                  exact hin.resolve_left (Ne.symm hq)
                have := ih hin' (fun r hr => hlast r (List.mem_cons_of_mem _ hr))
                simp only [List.map_cons, hq, if_false, List.cons_append, List.find?_cons, hq', decide_false]
                exact this
    · rw [List.find?_filter]; congr 1; funext p
      by_cases h : p.1 = k' <;> simp [h, hk]

  /-- A removed key reads as zero. -/
  theorem lookup_remove_self {K V : Type} [DecidableEq K] [Inhabited V] (m : AddressMap K V) (k : K) : lookup (remove m k) k = some default := by
    simp [lookup, find_remove_self]
  /-- A removal leaves the other keys alone, wherever it moves them. -/
  theorem lookup_remove_ne {K V : Type} [DecidableEq K] [Inhabited V] (m : AddressMap K V) {k k' : K} (h : k' ≠ k) : lookup (remove m k) k' = lookup m k' := by
    simp [lookup, find_remove_ne m h]
