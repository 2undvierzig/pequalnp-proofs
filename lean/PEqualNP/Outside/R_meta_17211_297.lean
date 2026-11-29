import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

open PEqualNP.HeptadCover PEqualNP.GenericRejection

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.R_meta_17211_297
  (internal :
    ∀ (D : Circuit),
    let S := PEqualNP.HeptadCover.singerLines3
    let X := PEqualNP.GenericRejection.incidenceInput (n := 13) (m := 13)
    let Q (T : Finset (Fin 13)) := X T (PEqualNP.HeptadCover.missLines S T)
    let A (t : Gate) :=
      (t.op = .and ∨ t.op = .or) ∧ t.inputs.length ≤ 2 ∧ ∀ i ∈ t.inputs, i < 26 + D.size
    let W (w : ℕ) (x : List Bool) := (D.wires x).getD w false
    let E (t : Gate) (x : List Bool) := t.op.eval (t.inputs.map fun i => W i x)

    let Sep (f g : List Bool → Bool) :=
      (∀ a b u v : Fin 13, (f (X {a,b} {u,v}) || g (X {a,b} {u,v})) =
        decide (a ∈ S u ∨ a ∈ S v ∨ b ∈ S u ∨ b ∈ S v)) ∧
      (∀ T, PEqualNP.HeptadCover.IsQuadrangle S T → f (Q T) = false ∧ g (Q T) = false) ∧
      (∃ p l, p ∈ S l ∧ f (X {p} {l}) = true ∧ g (X {p} {l}) = false) ∧
      (∃ p l, p ∈ S l ∧ g (X {p} {l}) = true ∧ f (X {p} {l}) = false)

    ∀ (s t : Gate), Monotone2 D → ReadsBack 26 D → D.size ≤ 60 →
      A s → A t → (∀ i ∈ s.inputs, 26 ≤ i) → (∀ i ∈ t.inputs, 26 ≤ i) →
      Sep (E s) (E t) → False)
  (guarded :
    ∀ (D : Circuit),
    let S := PEqualNP.HeptadCover.singerLines3
    let X := PEqualNP.GenericRejection.incidenceInput (n := 13) (m := 13)
    let Q (T : Finset (Fin 13)) := X T (PEqualNP.HeptadCover.missLines S T)
    let A (t : Gate) :=
      (t.op = .and ∨ t.op = .or) ∧ t.inputs.length ≤ 2 ∧ ∀ i ∈ t.inputs, i < 26 + D.size
    let W (w : ℕ) (x : List Bool) := (D.wires x).getD w false
    let E (t : Gate) (x : List Bool) := t.op.eval (t.inputs.map fun i => W i x)

    let Sep (f g : List Bool → Bool) :=
      (∀ a b u v : Fin 13, (f (X {a,b} {u,v}) || g (X {a,b} {u,v})) =
        decide (a ∈ S u ∨ a ∈ S v ∨ b ∈ S u ∨ b ∈ S v)) ∧
      (∀ T, PEqualNP.HeptadCover.IsQuadrangle S T → f (Q T) = false ∧ g (Q T) = false) ∧
      (∃ p l, p ∈ S l ∧ f (X {p} {l}) = true ∧ g (X {p} {l}) = false) ∧
      (∃ p l, p ∈ S l ∧ g (X {p} {l}) = true ∧ f (X {p} {l}) = false)

    ∀ (r : Fin 26) (w : ℕ) (t : Gate), Monotone2 D → ReadsBack 26 D → D.size ≤ 60 →
      26 ≤ w → w < 26 + D.size → A t → (∀ i ∈ t.inputs, 26 ≤ i) →
      Sep (fun x => W r.val x && W w x) (E t) → False)
  (singleEdge :
    ∀ (D : Circuit),
    let S := PEqualNP.HeptadCover.singerLines3
    let X := PEqualNP.GenericRejection.incidenceInput (n := 13) (m := 13)
    let Q (T : Finset (Fin 13)) := X T (PEqualNP.HeptadCover.missLines S T)
    let A (t : Gate) :=
      (t.op = .and ∨ t.op = .or) ∧ t.inputs.length ≤ 2 ∧ ∀ i ∈ t.inputs, i < 26 + D.size
    let W (w : ℕ) (x : List Bool) := (D.wires x).getD w false
    let E (t : Gate) (x : List Bool) := t.op.eval (t.inputs.map fun i => W i x)

    ∀ (p l : Fin 13) (t : Gate), Monotone2 D → ReadsBack 26 D → D.size ≤ 60 →
      A t → (∀ i ∈ t.inputs, 26 ≤ i) → p ∈ S l →
      (∀ a b : Fin 13, E t (X {a} {b}) = decide (a ∈ S b ∧ (a ≠ p ∨ b ≠ l))) →
      (∀ T, PEqualNP.HeptadCover.IsQuadrangle S T → E t (Q T) = false) →
      (∀ a b u v : Fin 13, ¬ (a ∈ S u ∨ a ∈ S v ∨ b ∈ S u ∨ b ∈ S v) →
        E t (X {a,b} {u,v}) = false) → False) :
  (have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}; have x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x2 x3 : Fin (13 : ℕ)) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x2)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x3); have x3 : Finset (Fin (13 : ℕ)) → List Bool := fun (x3 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 ∈ x3)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (∀ x5 ∈ x3, x5 - x4 ∉ x1); ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 x6 x7 : ℕ), PEqualNP.TopForm.IsAO2 (26 : ℕ) x4 → (∀ x9 ∈ x4.gates, x9.inputs.Nodup) → x4.output = (26 : ℕ) + x5 → x4.gates[x5]? = Option.some { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [x6, x7] : PEqualNP.CircuitLowerBounds.Gate } → (26 : ℕ) ≤ x6 → (26 : ℕ) ≤ x7 → (∀ (x14 x15 : Fin (13 : ℕ)), x4.eval (x2 x14 x15) = Decidable.decide (x14 - x15 ∈ x1)) → (∀ (x15 : Finset (Fin (13 : ℕ))), x15.card = (4 : ℕ) → (∀ (x17 : Fin (13 : ℕ)), {x18 ∈ x15 | x18 - x17 ∈ x1}.card ≤ (2 : ℕ)) → x4.eval (x3 x15) = Bool.false) → (∃ (x16 : Fin (13 : ℕ)) (x17 : Fin (13 : ℕ)), x16 - x17 ∈ x1 ∧ (x4.wires (x2 x16 x17)).getD x6 Bool.false = Bool.true ∧ (x4.wires (x2 x16 x17)).getD x7 Bool.false = Bool.false) → (∃ (x17 : Fin (13 : ℕ)) (x18 : Fin (13 : ℕ)), x17 - x18 ∈ x1 ∧ (x4.wires (x2 x17 x18)).getD x7 Bool.false = Bool.true ∧ (x4.wires (x2 x17 x18)).getD x6 Bool.false = Bool.false) → (64 : ℕ) ≤ x4.size) := by
  let offsets : Finset (Fin 13) := {0, 1, 3, 9}

  let IsQuad (Q : Finset (Fin 13)) : Prop :=
    Q.card = 4 ∧ ∀ l : Fin 13, (Q.filter fun p => p - l ∈ offsets).card ≤ 2

  let quadsThroughZero : List (Finset (Fin 13)) := [
    {0, 1, 2, 5},
    {0, 1, 2, 6},
    {0, 1, 2, 7},
    {0, 1, 2, 11},
    {0, 1, 4, 6},
    {0, 1, 4, 8},
    {0, 1, 4, 11},
    {0, 1, 4, 12},
    {0, 1, 5, 10},
    {0, 1, 5, 11},
    {0, 1, 5, 12},
    {0, 1, 6, 7},
    {0, 1, 6, 12},
    {0, 1, 7, 8},
    {0, 1, 7, 10},
    {0, 1, 8, 10},
    {0, 1, 8, 11},
    {0, 1, 10, 12},
    {0, 2, 3, 4},
    {0, 2, 3, 6},
    {0, 2, 3, 7},
    {0, 2, 3, 10},
    {0, 2, 4, 6},
    {0, 2, 4, 9},
    {0, 2, 4, 11},
    {0, 2, 5, 6},
    {0, 2, 5, 9},
    {0, 2, 5, 10},
    {0, 2, 7, 10},
    {0, 2, 7, 11},
    {0, 2, 9, 10},
    {0, 2, 9, 11},
    {0, 3, 4, 8},
    {0, 3, 4, 10},
    {0, 3, 4, 11},
    {0, 3, 5, 6},
    {0, 3, 5, 8},
    {0, 3, 5, 10},
    {0, 3, 5, 12},
    {0, 3, 6, 7},
    {0, 3, 6, 8},
    {0, 3, 7, 11},
    {0, 3, 7, 12},
    {0, 3, 8, 11},
    {0, 3, 10, 12},
    {0, 3, 11, 12},
    {0, 4, 6, 8},
    {0, 4, 6, 9},
    {0, 4, 8, 10},
    {0, 4, 9, 10},
    {0, 4, 9, 12},
    {0, 4, 10, 12},
    {0, 4, 11, 12},
    {0, 5, 6, 9},
    {0, 5, 6, 12},
    {0, 5, 8, 9},
    {0, 5, 8, 10},
    {0, 5, 8, 11},
    {0, 5, 9, 11},
    {0, 5, 11, 12},
    {0, 6, 7, 8},
    {0, 6, 7, 12},
    {0, 6, 8, 9},
    {0, 6, 9, 12},
    {0, 7, 8, 9},
    {0, 7, 8, 11},
    {0, 7, 9, 10},
    {0, 7, 9, 11},
    {0, 7, 9, 12},
    {0, 7, 10, 12},
    {0, 8, 9, 10},
    {0, 9, 11, 12}]

  let throughPoint : List Nat := [0xffffffffffffffffff, 0x3ffff, 0xfffc000f, 0x3fff003c0000, 0x1fc00701c400f0, 0xfe000780e000701, 0xf060c18802481812, 0x3f3000068030106804, 0x43538149110001a020, 0xddc4a68000c4800000, 0x64010b10225822c100, 0x8a0e102a04a1010248, 0xb0a85c344000021480]
  let avoidingLine : List Nat := [0x0, 0x9bfee02fd800000000, 0x75f00fc0000002f8b0, 0x4f07800000fc01e30d, 0x0, 0xbc001e3606f1b40000, 0xb193877000387e0, 0x808c74800087c016db, 0x20204014e81a3a5d07, 0x210004b85215d287e, 0x0, 0x4041a3c13b4eec0000, 0x0]

  let quadWitness (b u v : Fin 13) : Finset (Fin 13) :=
    let eligible := throughPoint.getD b.val 0 &&& avoidingLine.getD u.val 0 &&& avoidingLine.getD v.val 0
    quadsThroughZero.getD eligible.log2 ∅

  have quadWitness_spec : ∀ b u v : Fin 13,
      0 - u ∉ offsets → 0 - v ∉ offsets → b - u ∉ offsets → b - v ∉ offsets →
      let Q := quadWitness b u v
      IsQuad Q ∧ 0 ∈ Q ∧ b ∈ Q ∧ (∀ p ∈ Q, p - u ∉ offsets) ∧ (∀ p ∈ Q, p - v ∉ offsets) := by
    intro b
    fin_cases b <;> (unfold IsQuad; decide +kernel)

  have extendPairs (a b u v : Fin 13)
      (hau : a - u ∉ offsets) (hav : a - v ∉ offsets)
      (hbu : b - u ∉ offsets) (hbv : b - v ∉ offsets) :
      ∃ Q : Finset (Fin 13), IsQuad Q ∧ a ∈ Q ∧ b ∈ Q ∧
        (∀ p ∈ Q, p - u ∉ offsets) ∧ (∀ p ∈ Q, p - v ∉ offsets) := by
    obtain ⟨⟨hcard, hlines⟩, hzero, hb, hu, hv⟩ :=
      quadWitness_spec (b - a) (u - a) (v - a)
        (by convert hau using 1 ; abel_nf)
        (by convert hav using 1 ; abel_nf)
        (by convert hbu using 1 ; abel_nf)
        (by convert hbv using 1 ; abel_nf)
    let e : Fin 13 ≃ Fin 13 := Equiv.addRight a
    let T := quadWitness (b - a) (u - a) (v - a)
    have diff (x l : Fin 13) : e x - l = x - (l - a) := by
      change x + a - l = x - (l - a)
      abel
    refine ⟨T.map e.toEmbedding, ⟨by rwa [Finset.card_map], ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro l
      have same : (Finset.map e.toEmbedding T).filter (fun p => p - l ∈ offsets) =
          (T.filter (fun p => p - (l - a) ∈ offsets)).map e.toEmbedding := by
        ext z
        constructor
        · intro hz
          obtain ⟨ht, hi⟩ := Finset.mem_filter.mp hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ht
          exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa only [Equiv.toEmbedding_apply, diff] using hi⟩, rfl⟩
        · intro hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
          obtain ⟨ht, hi⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, ht, rfl⟩, by simpa only [Equiv.toEmbedding_apply, diff] using hi⟩
      rw [same, Finset.card_map]
      exact hlines (l - a)
    · exact Finset.mem_map.mpr ⟨0, hzero, by change 0 + a = a; simp⟩
    · exact Finset.mem_map.mpr ⟨b - a, hb, by change b - a + a = b; simp⟩
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      change e x - u ∉ offsets
      rw [diff]
      exact hu x hx
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      change e x - v ∉ offsets
      rw [diff]
      exact hv x hx


  let pairInput := PEqualNP.LowMerge.pointLineInput 13 13

  let quadInput (Q : Finset (Fin 13)) : List Bool :=
    (List.ofFn fun i : Fin 13 => decide (i ∈ Q)) ++
      List.ofFn fun l : Fin 13 => decide (∀ p ∈ Q, p - l ∉ offsets)

  let BitLE (b c : Bool) : Prop := b = true → c = true

  let PreservesBits (f : List Bool → Bool) : Prop :=
    ∀ ⦃x y : List Bool⦄, List.Forall₂ BitLE x y → f x = true → f y = true

  have readLE {x y : List Bool} (h : List.Forall₂ BitLE x y) (k : ℕ) :
      BitLE (x.getD k false) (y.getD k false) := by
    induction h generalizing k with
    | nil => intro h; cases h
    | cons h _ ih =>
      cases k with
      | zero => exact h
      | succ j => exact ih j

  have gateLE {g : Gate} (hop : g.op = .and ∨ g.op = .or)
      {x y : List Bool} (h : List.Forall₂ BitLE x y) :
      BitLE (g.op.eval (g.inputs.map fun k => x.getD k false))
        (g.op.eval (g.inputs.map fun k => y.getD k false)) := by
    rcases hop with hop | hop
    · have e (xs : List Bool) : GateOp.eval .and xs = xs.all id := rfl
      simp only [hop, BitLE, e, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
      exact fun ha k hk => readLE h k (ha k hk)
    · have e (xs : List Bool) : GateOp.eval .or xs = xs.any id := rfl
      simp only [hop, BitLE, e, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
      rintro ⟨k, hk, hv⟩
      exact ⟨k, hk, readLE h k hv⟩

  have evalWiresLE (gs : List Gate) (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
      {x y : List Bool} (h : List.Forall₂ BitLE x y) :
      List.Forall₂ BitLE ((Circuit.mk gs 0).wires x) ((Circuit.mk gs 0).wires y) := by
    induction gs generalizing x y with
    | nil => exact h
    | cons g gs ih =>
      let step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]
      change List.Forall₂ BitLE ((g :: gs).foldl step x) ((g :: gs).foldl step y)
      simp only [List.foldl_cons]
      apply ih (fun j hj => hm j (List.mem_cons_of_mem _ hj))
      exact List.rel_append h (.cons (gateLE (hm g (by simp)) h) .nil)

  have wirePreservesBits (C : Circuit) (hm : Monotone2 C) (w : ℕ) :
      PreservesBits fun x => (C.wires x).getD w false := by
    intro x y h
    exact readLE (evalWiresLE C.gates (fun g hg => (hm g hg).1) h) w

  have ofFnLE (x y : Fin 13 → Bool) (h : ∀ i, BitLE (x i) (y i)) :
      List.Forall₂ BitLE (List.ofFn x) (List.ofFn y) := by
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i hi hj
    simpa only [List.get_eq_getElem, List.getElem_ofFn] using h ⟨i, by simpa using hi⟩

  have pair_le_quad (Q : Finset (Fin 13)) {p l : Fin 13} (hp : p ∈ Q)
      (hl : ∀ x ∈ Q, x - l ∉ offsets) : List.Forall₂ BitLE (pairInput p l) (quadInput Q) := by
    apply List.rel_append
    · apply ofFnLE
      intro i
      simp only [BitLE, decide_eq_true_eq]
      rintro rfl
      exact hp
    · apply ofFnLE
      intro i
      simp only [BitLE, decide_eq_true_eq]
      rintro rfl
      exact hl

  have incidence (p l : Fin 13) :
      p ∈ PEqualNP.HeptadCover.singerLines3 l ↔ p - l ∈ offsets := by
    have h : ∀ a b : Fin 13, a ∈ PEqualNP.HeptadCover.singerLines3 b ↔ a - b ∈ offsets := by
      decide +kernel
    exact h p l

  let sparseInput (a b u v : Fin 13) : List Bool :=
    (List.ofFn fun p : Fin 13 => decide (p = a ∨ p = b)) ++
      List.ofFn fun l : Fin 13 => decide (l = u ∨ l = v)

  let sparseInc (a b u v : Fin 13) : Prop :=
    a - u ∈ offsets ∨ a - v ∈ offsets ∨ b - u ∈ offsets ∨ b - v ∈ offsets

  letI decSparse (a b u v : Fin 13) : Decidable (sparseInc a b u v) :=
    inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

  have pair_le_sparse {p l a b u v : Fin 13} (hp : p = a ∨ p = b)
      (hl : l = u ∨ l = v) : List.Forall₂ BitLE (pairInput p l) (sparseInput a b u v) := by
    apply List.rel_append
    · apply ofFnLE
      intro i
      simp only [BitLE, decide_eq_true_eq]
      rintro rfl
      exact hp
    · apply ofFnLE
      intro i
      simp only [BitLE, decide_eq_true_eq]
      rintro rfl
      exact hl

  have sparse_le_quad {a b u v : Fin 13} (hn : ¬ sparseInc a b u v) :
      ∃ Q, IsQuad Q ∧ List.Forall₂ BitLE (sparseInput a b u v) (quadInput Q) := by
    simp only [sparseInc, not_or] at hn
    obtain ⟨Q, hQ, ha, hb, hu, hv⟩ := extendPairs a b u v hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
    refine ⟨Q, hQ, List.rel_append ?_ ?_⟩
    · apply ofFnLE
      intro i
      simp only [BitLE, decide_eq_true_eq]
      rintro (rfl | rfl)
      · exact ha
      · exact hb
    · apply ofFnLE
      intro i
      simp only [BitLE, decide_eq_true_eq]
      rintro (rfl | rfl)
      · exact hu
      · exact hv

  let SparseReject (f : List Bool → Bool) : Prop :=
    ∀ a b u v, ¬ sparseInc a b u v → f (sparseInput a b u v) = false

  have sparseReject (f : List Bool → Bool) (hf : PreservesBits f)
      (hq : ∀ Q, IsQuad Q → f (quadInput Q) = false) : SparseReject f := by
    intro a b u v hn
    obtain ⟨Q, hQ, hle⟩ := sparse_le_quad hn
    cases he : f (sparseInput a b u v)
    · rfl
    · have h := hf hle he
      rw [hq Q hQ] at h
      cases h

  let SparseExact (f g : List Bool → Bool) : Prop :=
    ∀ a b u v, (f (sparseInput a b u v) || g (sparseInput a b u v)) =
      Decidable.decide (sparseInc a b u v)

  have sparseExact (f g : List Bool → Bool) (hf : PreservesBits f) (hg : PreservesBits g)
      (hp : ∀ p l, (f (pairInput p l) || g (pairInput p l)) = decide (p - l ∈ offsets))
      (hq : ∀ Q, IsQuad Q → f (quadInput Q) = false ∧ g (quadInput Q) = false) :
      SparseExact f g := by
    intro a b u v
    by_cases hi : sparseInc a b u v
    · rw [decide_eq_true hi, Bool.or_eq_true]
      have lift {p l : Fin 13} (h1 : p = a ∨ p = b) (h2 : l = u ∨ l = v)
          (h : p - l ∈ offsets) : f (sparseInput a b u v) = true ∨ g (sparseInput a b u v) = true := by
        have htest := hp p l
        rw [decide_eq_true h, Bool.or_eq_true] at htest
        exact htest.imp (hf (pair_le_sparse h1 h2)) (hg (pair_le_sparse h1 h2))
      rcases hi with h | h | h | h
      · exact lift (Or.inl rfl) (Or.inl rfl) h
      · exact lift (Or.inl rfl) (Or.inr rfl) h
      · exact lift (Or.inr rfl) (Or.inl rfl) h
      · exact lift (Or.inr rfl) (Or.inr rfl) h
    · rw [decide_eq_false hi, Bool.or_eq_false_iff]
      exact ⟨sparseReject f hf (fun Q hQ => (hq Q hQ).1) _ _ _ _ hi,
        sparseReject g hg (fun Q hQ => (hq Q hQ).2) _ _ _ _ hi⟩

  have andPreserves {f g : List Bool → Bool} (hf : PreservesBits f) (hg : PreservesBits g) :
      PreservesBits fun x => f x && g x := by
    intro x y h hxy
    rw [Bool.and_eq_true] at hxy ⊢
    exact ⟨hf h hxy.1, hg h hxy.2⟩

  let EvalGate (D : Circuit) (g : Gate) (x : List Bool) : Bool :=
    g.op.eval (g.inputs.map fun i => (D.wires x).getD i false)

  have gatePreserves (D : Circuit) (h : Monotone2 D) (g : Gate)
      (op : g.op = .and ∨ g.op = .or) : PreservesBits (EvalGate D g) := by
    intro x y hxy
    exact gateLE op (evalWiresLE D.gates (fun g hg => (h g hg).1) hxy)

  -- The detachment and raw-input cases follow R-meta-17211-428 (PR 65666).
  -- The two-point, two-line tests come from R-meta-3791-714 (PR 8386).
  have evalAnd (values : List Bool) : GateOp.eval .and values = values.all id := rfl
  have evalOr (values : List Bool) : GateOp.eval .or values = values.any id := rfl

  -- The fold length and preservation invariants follow L-meta-4838 (PR 9417).
  let wireStep (w : List Bool) (g : Gate) : List Bool :=
    w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
  have wireLength (gs : List Gate) (w : List Bool) :
      (gs.foldl wireStep w).length = w.length + gs.length := by
    induction gs generalizing w with
    | nil => simp
    | cons g gs ih =>
      rw [List.foldl_cons, ih]
      simp [wireStep]
      omega
  have wireKeep (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
      (gs.foldl wireStep w).getD i false = w.getD i false := by
    induction gs generalizing w with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.foldl_cons]
      have hlt : i < (wireStep w g).length := by simp [wireStep]; omega
      rw [ih (wireStep w g) hlt]
      exact List.getD_append w _ _ i hi
  have outputOrPrefix (n : ℕ) (C : Circuit) (j a b : ℕ)
      (hAO : PEqualNP.TopForm.IsAO2 n C) (hNodup : ∀ g ∈ C.gates, g.inputs.Nodup)
      (hOut : C.output = n + j)
      (hGate : C.gates[j]? = some ⟨GateOp.or, [a, b]⟩) :
      let D : Circuit := ⟨C.gates.take j, 0⟩
      D.size = j ∧ j + 1 ≤ C.size ∧ Monotone2 D ∧ ReadsBack n D ∧
      PEqualNP.TopForm.IsAO2 n D ∧ (∀ g ∈ D.gates, g.inputs.Nodup) ∧
      a < n + D.size ∧ b < n + D.size ∧
      (∀ x : List Bool, x.length = n →
        (∀ i < n + D.size, (D.wires x).getD i false = (C.wires x).getD i false) ∧
        C.eval x = ((D.wires x).getD a false || (D.wires x).getD b false)) := by
    let D : Circuit := ⟨C.gates.take j, 0⟩
    change D.size = j ∧ _
    have hj : j < C.gates.length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at hGate
      contradiction
    have hDj : D.size = j := List.length_take_of_le (Nat.le_of_lt hj)
    have hCj : j + 1 ≤ C.size := hj
    have hAt : gateAt C j = ⟨GateOp.or, [a, b]⟩ := by
      change C.gates.getD j ⟨.or, []⟩ = _
      simp [List.getD_eq_getElem?_getD, hGate]
    have hGet : C.gates[j]'hj = ⟨GateOp.or, [a, b]⟩ :=
      (List.getD_eq_getElem C.gates ⟨GateOp.or, []⟩ hj).symm.trans hAt
    have hBack : ReadsBack n D := by
      intro k hk i hi
      have hk' : k < j := by
        change k < D.size at hk
        omega
      have hsame : gateAt D k = gateAt C k := by
        change (C.gates.take j).getD k ⟨.or, []⟩ = C.gates.getD k ⟨.or, []⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk']
      exact hAO.2.1 k (hk'.trans hj) i (hsame ▸ hi)
    have hMono : Monotone2 D := by
      intro g hg
      have hm : g ∈ C.gates := List.mem_of_mem_take hg
      exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hAO.1 g hm,
        (hAO.2.2 g hm).le⟩
    have ha : a < n + D.size := by
      rw [hDj]
      exact hAO.2.1 j hj a (by simp [hAt])
    have hb : b < n + D.size := by
      rw [hDj]
      exact hAO.2.1 j hj b (by simp [hAt])
    have hAO' : PEqualNP.TopForm.IsAO2 n D :=
      ⟨fun g hg => hAO.1 g (List.mem_of_mem_take hg), hBack,
        fun g hg => hAO.2.2 g (List.mem_of_mem_take hg)⟩
    refine ⟨hDj, hCj, hMono, hBack, hAO', fun g hg => hNodup g (List.mem_of_mem_take hg), ha, hb, ?_⟩
    intro x hx
    have hw : (D.wires x).length = n + D.size := by
      change ((C.gates.take j).foldl wireStep x).length = _
      rw [wireLength, hx]
      rfl
    have hWires : C.wires x = (C.gates.drop j).foldl wireStep (D.wires x) := by
      change C.gates.foldl wireStep x = (C.gates.drop j).foldl wireStep ((C.gates.take j).foldl wireStep x)
      rw [← List.foldl_append, List.take_append_drop]
    constructor
    · intro i hi
      rw [hWires]
      exact (wireKeep _ _ i (by rwa [hw])).symm
    · have hdrop : C.gates.drop j = ⟨GateOp.or, [a, b]⟩ :: C.gates.drop (j + 1) := by
        exact (List.drop_eq_getElem_cons hj).trans
          (congrArg (fun g => g :: C.gates.drop (j + 1)) hGet)
      change (C.wires x).getD C.output false = _
      rw [hOut, hWires, hdrop, List.foldl_cons]
      rw [wireKeep _ _ (n + j) (by simp [wireStep, hw, hDj])]
      rw [show n + j = (D.wires x).length by rw [hw, hDj]]
      unfold wireStep
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil]
      cases ((D.wires x).getD a false) <;> cases ((D.wires x).getD b false) <;> rfl
  have suppressOutputs : ∀ (x1 : ℕ) (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x3 x4 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x2 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack x1 x2 →       ∃ (x7 : PEqualNP.CircuitLowerBounds.Circuit),         x7.size = x2.size ∧           PEqualNP.MetaComplexity.Monotone2 x7 ∧             PEqualNP.MetaComplexity.NestedCover.ReadsBack x1 x7 ∧               (∀ x8 ∈ x7.gates, x3 ∉ x8.inputs ∧ x4 ∉ x8.inputs) ∧                 ∀ (x8 : List Bool),                   x8.length = x1 →                     have x10 : Bool := (x2.wires x8).getD x3 Bool.false;                     have x11 : Bool := (x2.wires x8).getD x4 Bool.false;                     have x12 : Bool := (x7.wires x8).getD x3 Bool.false;                     have x13 : Bool := (x7.wires x8).getD x4 Bool.false;                     (x12 || x13) = (x10 || x11) ∧ (x10 = Bool.true → x11 = Bool.false → x12 = Bool.true ∧ x13 = Bool.false) ∧ (x11 = Bool.true → x10 = Bool.false → x13 = Bool.true ∧ x12 = Bool.false) := by
    -- Suppressing reads of the two outputs follows L-meta-6009 (PR 11625).
    -- A missing wire reads as false.
    let read (w : List Bool) (i : Option ℕ) : Bool :=
      i.elim false (fun j => w.getD j false)
    let value (g : Gate) (w : List Bool) : Bool :=
      g.op.eval (g.inputs.map fun i => w.getD i false)
    let run (gs : List Gate) (w : List Bool) : List Bool :=
      (Circuit.mk gs 0).wires w
    have run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
        run (g :: gs) w = run gs (w ++ [value g w]) := rfl
    have run_preserves (gs : List Gate) (w : List Bool) (i : ℕ)
        (hi : i < w.length) : (run gs w).getD i false = w.getD i false := by
      induction gs generalizing w with
      | nil => rfl
      | cons g gs ih =>
        rw [run_cons, ih _ (by simp; omega)]
        exact List.getD_append _ _ _ _ hi
    -- An OR gate ignores missing inputs. An AND gate with a missing input becomes an empty OR.
    let _ : DecidableEq GateOp := gateOpDecEq
    let mapGate (f : ℕ → Option ℕ) (g : Gate) : Gate :=
      if g.op = .and ∧ g.inputs.any (fun i => (f i).isNone) = true
      then ⟨.or, []⟩ else ⟨g.op, g.inputs.filterMap f⟩
    have mapped_inputs (f : ℕ → Option ℕ) (g : Gate) :
        (mapGate f g).inputs = [] ∨ (mapGate f g).inputs = g.inputs.filterMap f := by
      dsimp only [mapGate]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have mapGate_valid (f : ℕ → Option ℕ) (g : Gate)
        (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
        (mapGate f g).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
          (mapGate f g).inputs.length ≤ 2 := by
      constructor
      · dsimp only [mapGate]
        split_ifs
        · simp
        · exact hg.1
      · rcases mapped_inputs f g with h | h
        · simp [h]
        · rw [h]
          exact (List.length_filterMap_le ..).trans hg.2
    have any_project (f : ℕ → Option ℕ) (p : ℕ → Bool) (xs : List ℕ) :
        (xs.filterMap f).any p = xs.any (fun i => (f i).elim false p) := by
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        cases h : f i with
        | none =>
          simp only [List.filterMap_cons_none h, List.any_cons, h, Option.elim_none,
            Bool.false_or, ih]
        | some j =>
          simp only [List.filterMap_cons_some h, List.any_cons, h, Option.elim_some, ih]
    have all_project (f : ℕ → Option ℕ) (p : ℕ → Bool) (xs : List ℕ) :
        ((xs.filterMap f).all p && !(xs.any (fun i => (f i).isNone))) =
          xs.all (fun i => (f i).elim false p) := by
      induction xs with
      | nil => rfl
      | cons i xs ih =>
        cases h : f i with
        | none =>
          simp only [List.filterMap_cons_none h, List.any_cons, List.all_cons, h,
            Option.isNone_none, Bool.true_or, Bool.not_true, Bool.and_false,
            Option.elim_none, Bool.false_and]
        | some j =>
          simp only [List.filterMap_cons_some h, List.any_cons, List.all_cons, h,
            Option.isNone_some, Bool.false_or, Option.elim_some, Bool.and_assoc, ih]
    have mapGate_value (f : ℕ → Option ℕ) (g : Gate) (v : List Bool)
        (hop : g.op = .and ∨ g.op = .or) :
        value (mapGate f g) v = g.op.eval (g.inputs.map (fun i => read v (f i))) := by
      rcases g with ⟨op, ins⟩
      change op = .and ∨ op = .or at hop
      rcases hop with rfl | rfl
      · cases h : ins.any (fun i => (f i).isNone) <;>
          simp only [value, mapGate, h, Bool.false_eq_true, eq_self, true_and, ite_true, ite_false] <;>
          simpa [h, evalAnd, evalOr, List.all_map, Function.comp_def, read, -List.all_filterMap]
            using all_project f (fun i => v.getD i false) ins
      · have hOr : GateOp.or ≠ .and := by intro h; cases h
        simp only [value, mapGate, hOr, false_and, ite_false]
        simpa [evalOr, List.any_map, Function.comp_def, read, -List.any_filterMap] using any_project f (fun i => v.getD i false) ins
    have bool_flow : ∀ (t b b' c c' : Bool),
        (b = t → b' = t) → (c = t → c' = t) →
        ((b && c) = t → (b' && c') = t) ∧ ((b || c) = t → (b' || c') = t) := by
      decide +kernel
    have gate_flow (t : Bool) (op : GateOp) (hop : op = .and ∨ op = .or)
        (ins : List ℕ) (p q : ℕ → Bool) (h : ∀ i, p i = t → q i = t) :
        op.eval (ins.map p) = t → op.eval (ins.map q) = t := by
      induction ins with
      | nil => exact id
      | cons i ins ih =>
        rcases hop with rfl | rfl
        · simp only [evalAnd, List.map_cons, List.all_cons, id_eq] at ih ⊢
          exact (bool_flow t _ _ _ _ (h i) ih).1
        · simp only [evalOr, List.map_cons, List.any_cons, id_eq] at ih ⊢
          exact (bool_flow t _ _ _ _ (h i) ih).2
    let drop2 (a b : ℕ) (i : ℕ) : Option ℕ := if i = a ∨ i = b then none else some i
    have drop2_spec (a b i : ℕ) : drop2 a b i = none ∨ drop2 a b i = some i := by
      unfold drop2; split_ifs <;> simp
    have getD_snoc (l : List Bool) (x : Bool) (i : ℕ) :
        (l ++ [x]).getD i false =
          if i < l.length then l.getD i false else if i = l.length then x else false := by
      split_ifs with h1 h2
      · exact List.getD_append _ _ _ _ h1
      · subst h2; simp
      · rw [List.getD_eq_default]; simp; omega
    -- Forcing wires to false only lowers the values of a monotone circuit.
    have mono_run (f : ℕ → Option ℕ) (hf : ∀ i, f i = none ∨ f i = some i)
        (gs : List Gate) (w v : List Bool) (hlen : w.length = v.length)
        (hops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
        (h : ∀ i, v.getD i false = true → w.getD i false = true) :
        ∀ i, (run (gs.map (mapGate f)) v).getD i false = true →
          (run gs w).getD i false = true := by
      induction gs generalizing w v with
      | nil => exact h
      | cons g gs ih =>
        simp only [List.map_cons, run_cons]
        have hg := hops g List.mem_cons_self
        have hstep : value (mapGate f g) v = true → value g w = true := by
          rw [mapGate_value f g v hg]
          apply gate_flow true g.op hg g.inputs
          intro i hi
          rcases hf i with h1 | h1
          · simp [h1, read] at hi
          · rw [h1] at hi; exact h i hi
        apply ih _ _ (by simp [hlen]) (fun a ha => hops a (List.mem_cons_of_mem _ ha))
        intro i hi
        rw [getD_snoc] at hi ⊢
        rw [← hlen] at hi
        split_ifs at hi ⊢ with h1 h2
        · exact h i hi
        · exact hstep hi
    -- Below a bound where every forced wire is already false, nothing changes.
    have eq_run (f : ℕ → Option ℕ) (hf : ∀ i, f i = none ∨ f i = some i) (B : ℕ)
        (gs : List Gate) (w v : List Bool) (hlen : w.length = v.length)
        (hops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
        (hrb : ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < w.length + j)
        (hF : ∀ i < B, f i = none → (run gs w).getD i false = false)
        (h0 : ∀ i < w.length, i ≤ B → v.getD i false = w.getD i false) :
        ∀ i ≤ B, (run (gs.map (mapGate f)) v).getD i false = (run gs w).getD i false := by
      induction gs generalizing w v with
      | nil =>
        intro i hi
        by_cases hl : i < w.length
        · exact h0 i hl hi
        · change v.getD i false = w.getD i false
          rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      | cons g gs ih =>
        simp only [List.map_cons, run_cons]
        have hg := hops g List.mem_cons_self
        have hstep : w.length ≤ B → value (mapGate f g) v = value g w := by
          intro hB
          rw [mapGate_value f g v hg]
          unfold value
          congr 1
          apply List.map_congr_left
          intro i hi
          have hi' : i < w.length := by
            have := hrb 0 (by simp) i (by simpa using hi)
            simpa using this
          rcases hf i with h1 | h1
          · rw [h1]
            simp only [read, Option.elim_none]
            have := hF i (by omega) h1
            rw [run_cons, run_preserves _ _ _ (by simp; omega),
              List.getD_append _ _ _ _ hi'] at this
            exact this.symm
          · rw [h1]
            simp only [read, Option.elim_some]
            exact h0 i hi' (by omega)
        apply ih (w ++ [value g w]) (v ++ [value (mapGate f g) v]) (by simp [hlen])
          (fun a ha => hops a (List.mem_cons_of_mem _ ha))
        · intro j hj i hi
          have := hrb (j + 1) (by simp; omega) i (by simpa using hi)
          simp
          omega
        · intro i hi hn
          exact hF i hi hn
        · intro i hi hiB
          rw [getD_snoc, getD_snoc, ← hlen]
          simp only [List.length_append, List.length_singleton] at hi
          split_ifs with h1 h2
          · exact h0 i h1 hiB
          · exact hstep (by omega)
          · omega
    intro x1 x2 x3 x4 hm hb
    let f := drop2 x3 x4
    have hf : ∀ i, f i = none ∨ f i = some i := drop2_spec x3 x4
    have hops : ∀ g ∈ x2.gates, g.op = .and ∨ g.op = .or := fun g hg => by
      simpa using (hm g hg).1
    refine ⟨⟨x2.gates.map (mapGate f), x2.output⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.length_map _
    · intro g hg
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
      exact mapGate_valid f q (hm q hq)
    · intro j hj i hi
      change j < (x2.gates.map (mapGate f)).length at hj
      rw [List.length_map] at hj
      change i ∈ ((x2.gates.map (mapGate f)).getD j ⟨GateOp.or, []⟩).inputs at hi
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map] at hi
      apply hb j hj
      change i ∈ (x2.gates.getD j ⟨.or, []⟩).inputs
      rw [List.getD_eq_getElem _ _ hj]
      rcases mapped_inputs f x2.gates[j] with h | h
      · simp [h] at hi
      · rw [h] at hi
        obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hi
        rcases hf a with h1 | h1
        · rw [h1] at hfa; cases hfa
        · rw [h1] at hfa; cases hfa; exact ha
    · intro g hg
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
      have key : ∀ z, z ∈ (mapGate f q).inputs → z ≠ x3 ∧ z ≠ x4 := by
        intro z hz
        rcases mapped_inputs f q with h | h
        · simp [h] at hz
        · rw [h] at hz
          obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hz
          simp only [f, drop2] at hfa
          split_ifs at hfa with hc
          cases hfa
          exact not_or.mp hc
      exact ⟨fun h => (key x3 h).1 rfl, fun h => (key x4 h).2 rfl⟩
    · intro x8 hx8
      dsimp only
      have hW : x2.wires x8 = run x2.gates x8 := rfl
      have hV : (Circuit.mk (x2.gates.map (mapGate f)) x2.output).wires x8 =
          run (x2.gates.map (mapGate f)) x8 := rfl
      rw [hW, hV]
      have hrb : ∀ j < x2.gates.length, ∀ i ∈ (x2.gates.getD j ⟨GateOp.or, []⟩).inputs,
          i < x8.length + j := by
        rw [hx8]; exact hb
      have mono := mono_run f hf x2.gates x8 x8 rfl hops (fun i h => h)
      have eqr := fun B hF => eq_run f hf B x2.gates x8 x8 rfl hops hrb hF (fun i _ _ => rfl)
      have E1 : ∀ i ≤ min x3 x4, (run (x2.gates.map (mapGate f)) x8).getD i false =
          (run x2.gates x8).getD i false := by
        apply eqr
        intro i hi hn
        exfalso
        simp only [f, drop2] at hn
        split_ifs at hn with hc
        · omega
      have E2 : (run x2.gates x8).getD (min x3 x4) false = false →
          ∀ i ≤ max x3 x4, (run (x2.gates.map (mapGate f)) x8).getD i false =
            (run x2.gates x8).getD i false := by
        intro h0
        apply eqr
        intro i hi hn
        simp only [f, drop2] at hn
        split_ifs at hn with hc
        · have : i = min x3 x4 := by omega
          rw [this]; exact h0
      rcases le_total x3 x4 with h | h
      · rw [min_eq_left h] at E1 E2
        rw [max_eq_right h] at E2
        have e1 := E1 x3 le_rfl
        have e2 := fun h0 => E2 h0 x4 le_rfl
        have m4 := mono x4
        revert e1 e2 m4
        generalize (run x2.gates x8).getD x3 false = a
        generalize (run x2.gates x8).getD x4 false = b
        generalize (run (x2.gates.map (mapGate f)) x8).getD x3 false = c
        generalize (run (x2.gates.map (mapGate f)) x8).getD x4 false = d
        cases a <;> cases b <;> cases c <;> cases d <;> simp
      · rw [min_eq_right h] at E1 E2
        rw [max_eq_left h] at E2
        have e1 := E1 x4 le_rfl
        have e2 := fun h0 => E2 h0 x3 le_rfl
        have m3 := mono x3
        revert e1 e2 m3
        generalize (run x2.gates x8).getD x3 false = a
        generalize (run x2.gates x8).getD x4 false = b
        generalize (run (x2.gates.map (mapGate f)) x8).getD x3 false = c
        generalize (run (x2.gates.map (mapGate f)) x8).getD x4 false = d
        cases a <;> cases b <;> cases c <;> cases d <;> simp
  have stripPair : ∀ (x1 : ℕ),   have x2 : PEqualNP.CircuitLowerBounds.Circuit → PEqualNP.CircuitLowerBounds.Gate → Prop := fun (x2 : PEqualNP.CircuitLowerBounds.Circuit) (x3 : PEqualNP.CircuitLowerBounds.Gate) => (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ x3.inputs.length ≤ (2 : ℕ) ∧ ∀ x4 ∈ x3.inputs, x4 < x1 + x2.size;   have x3 : PEqualNP.CircuitLowerBounds.Circuit → PEqualNP.CircuitLowerBounds.Gate → (Fin x1 → Bool) → Bool := fun (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : PEqualNP.CircuitLowerBounds.Gate) (x5 : Fin x1 → Bool) => x4.op.eval (List.map (fun (x6 : ℕ) => (x3.wires (List.ofFn x5)).getD x6 Bool.false) x4.inputs);   have x4 : Bool → Bool × Bool → Bool × Bool := fun (x4 : Bool) (x5 : Bool × Bool) => if x4 = Bool.true then x5.swap else x5;   ∀ (x5 : PEqualNP.CircuitLowerBounds.Circuit) (x6 x7 : ℕ),     PEqualNP.MetaComplexity.Monotone2 x5 →       PEqualNP.MetaComplexity.NestedCover.ReadsBack x1 x5 →         x1 ≤ x6 →           x1 ≤ x7 →             x6 < x1 + x5.size →               x7 < x1 + x5.size →                 x6 ≠ x7 →                   (∀ x15 ∈ x5.gates, x6 ∉ x15.inputs ∧ x7 ∉ x15.inputs) →                     ∀ (x16 : Equiv.Perm (Fin x1)) (x17 : Bool),                       ∃ (x18 : PEqualNP.CircuitLowerBounds.Circuit) (x19 : PEqualNP.CircuitLowerBounds.Gate) (x20 : PEqualNP.CircuitLowerBounds.Gate),                         x18.size + (2 : ℕ) ≤ x5.size ∧                           PEqualNP.MetaComplexity.Monotone2 x18 ∧                             PEqualNP.MetaComplexity.NestedCover.ReadsBack x1 x18 ∧                               x2 x18 x19 ∧                                 x2 x18 x20 ∧                                   ∀ (x21 : Fin x1 → Bool),                                     have x22 : List Bool := x5.wires (List.ofFn (x21 ∘ ⇑x16));                                     (x3 x18 x19 x21, x3 x18 x20 x21) = x4 x17 (x22.getD x6 Bool.false, x22.getD x7 Bool.false) := by
    -- Deleting the two terminal gates follows L-meta-17649 (PR 22340).
    let F (w : List Bool) (g : Gate) : List Bool :=
      w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
    have wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl F x := rfl
    have getD_F (w : List Bool) (g : Gate) (i : ℕ) : (F w g).getD i false =
        if i < w.length then w.getD i false
        else if i = w.length then g.op.eval (g.inputs.map fun i => w.getD i false) else false := by
      unfold F
      split_ifs with h1 h2
      · exact List.getD_append _ _ _ _ h1
      · subst h2; rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp
      · rw [List.getD_eq_default _ _ (by simp; omega)]
    have pref (gs : List Gate) : ∀ (w : List Bool) (i : ℕ), i < w.length →
        (gs.foldl F w).getD i false = w.getD i false := by
      induction gs with
      | nil => intros; rfl
      | cons g gs ih =>
        intro w i h
        rw [List.foldl_cons, ih _ i (by simp [F]; omega), getD_F, ite_eq_left h]
    have gateval (gs : List Gate) : ∀ (w : List Bool) (k : ℕ) (hk : k < gs.length),
        (gs.foldl F w).getD (w.length + k) false =
          (gs[k]).op.eval ((gs[k]).inputs.map fun i =>
            if i < w.length + k then (gs.foldl F w).getD i false else false) := by
      induction gs with
      | nil => intro w k hk; simp at hk
      | cons g gs ih =>
        intro w k hk
        cases k with
        | zero =>
          simp only [List.foldl_cons, List.getElem_cons_zero, Nat.add_zero]
          rw [pref gs (F w g) w.length (by simp [F]), getD_F, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
          congr 1
          apply List.map_congr_left
          intro i _
          split_ifs with h
          · rw [pref gs (F w g) i (by simp [F]; omega), getD_F, ite_eq_left h]
          · rw [List.getD_eq_default _ _ (by omega)]
        | succ k =>
          simp only [List.foldl_cons, List.getElem_cons_succ]
          have h1 := ih (F w g) k (by simpa using hk)
          have hl : (F w g).length = w.length + 1 := by simp [F]
          rw [hl] at h1
          rw [show w.length + (k + 1) = w.length + 1 + k by omega, h1]
    let bits (n : Nat) := Fin n → Bool
    let v {n : Nat} (c : Circuit) (x : bits n) (i : Nat) := (c.wires (List.ofFn x)).getD i false
    have inp {n : Nat} (c : Circuit) (x : bits n) (i : Nat) (h : i < n) :
        v c x i = x ⟨i,h⟩ := by
      unfold v
      rw [wires_eq, pref _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
      simp only [List.getElem_ofFn]
    let atG (c : Circuit) (j : Nat) := gateAt c j
    have at_eq (c : Circuit) {j : Nat} (h : j < c.size) : atG c j = c.gates[j]'h :=
      List.getD_eq_getElem _ _ h
    have at_value {n : Nat} (c : Circuit) (back : ReadsBack n c) (x : bits n) {j : Nat} (hj : j<c.size) :
        v c x (n+j) = (atG c j).op.eval ((atG c j).inputs.map (v c x)) := by
      have h := gateval c.gates (List.ofFn x) j hj
      simp only [List.length_ofFn, ← wires_eq, ← at_eq c hj] at h
      rw [show v c x (n+j) = _ from h]
      congr 1
      apply List.map_congr_left
      intro i hi
      simp [v, back j hj i hi]
    let rnk (R : Finset ℕ) (j : ℕ) : ℕ := ((List.range j).filter (fun i => decide (i ∉ R))).length
    have rnk_le (R : Finset ℕ) (j : ℕ) : rnk R j ≤ j := by
      unfold rnk; exact le_trans (List.length_filter_le _ _) (by simp)
    have rnk_mono (R : Finset ℕ) {i j : ℕ} (h : i ≤ j) : rnk R i ≤ rnk R j := by
      unfold rnk
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [List.range_add, List.filter_append, List.length_append]
      omega
    have rnk_succ_of_not_mem (R : Finset ℕ) {j : ℕ} (h : j ∉ R) : rnk R (j + 1) = rnk R j + 1 := by
      unfold rnk
      rw [List.range_succ, List.filter_append, List.length_append]
      simp [h]
    have rnk_lt (R : Finset ℕ) {i j : ℕ} (hi : i ∉ R) (h : i < j) : rnk R i < rnk R j := by
      have := rnk_mono R (show i + 1 ≤ j by omega)
      rw [rnk_succ_of_not_mem R hi] at this
      omega
    have filt_get (R : Finset ℕ) (L j : ℕ) (hj : j < L) (hjR : j ∉ R) :
        ∃ h : rnk R j < ((List.range L).filter (fun i => decide (i ∉ R))).length,
          ((List.range L).filter (fun i => decide (i ∉ R)))[rnk R j] = j := by
      obtain ⟨m, rfl⟩ : ∃ m, L = j + (m + 1) := ⟨L - j - 1, by omega⟩
      have hsplit : (List.range (j + (m + 1))).filter (fun i => decide (i ∉ R)) =
          (List.range j).filter (fun i => decide (i ∉ R)) ++
            (j :: ((List.range m).map (fun k => j + (k + 1))).filter (fun i => decide (i ∉ R))) := by
        rw [List.range_add, List.filter_append, List.range_succ_eq_map]
        simp [hjR, List.map_map, Function.comp_def]
      have hl : rnk R j < ((List.range (j + (m + 1))).filter (fun i => decide (i ∉ R))).length := by
        rw [hsplit]; simp [rnk]
      refine ⟨hl, ?_⟩
      simp only [hsplit]
      rw [List.getElem_append_right (by simp [rnk])]
      simp [rnk]
    have filt_len (R : Finset ℕ) (L : ℕ) (hR : ∀ r ∈ R, r < L) :
        ((List.range L).filter (fun i => decide (i ∉ R))).length = L - R.card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
        List.toFinset_range]
      have hsub : R ⊆ Finset.range L := fun r hr => Finset.mem_range.mpr (hR r hr)
      have : (Finset.range L).filter (fun i => decide (i ∉ R) = true) = Finset.range L \ R := by
        ext i; simp
      rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      simp
    let keep (R : Finset Nat) (L : Nat) := (List.range L).filter (fun j => decide (j∉R))
    let send {n : Nat} (p : Equiv.Perm (Fin n)) (R : Finset Nat) (w : Nat) :=
      if h : w<n then (p ⟨w,h⟩).val else n+rnk R (w-n)
    let mk {n : Nat} (c : Circuit) (p : Equiv.Perm (Fin n)) (R : Finset Nat) (j : Nat) : Gate :=
      ⟨(atG c j).op, (atG c j).inputs.map (send p R)⟩
    let strip {n : Nat} (c : Circuit) (p : Equiv.Perm (Fin n)) (R : Finset Nat) : Circuit :=
      ⟨(keep R c.size).map (mk c p R),0⟩
    have size_strip {n : Nat} (c : Circuit) (p : Equiv.Perm (Fin n)) (R : Finset Nat) : (strip c p R).size = (keep R c.size).length := List.length_map _
    have at_strip {n : Nat} (c : Circuit) (p : Equiv.Perm (Fin n)) (R : Finset Nat) {j : Nat} (h : j<c.size) (keepj : j∉R) :
        atG (strip c p R) (rnk R j) = mk c p R j := by
      obtain ⟨h',e⟩ := filt_get R c.size j h keepj
      rw [at_eq _ (by rwa [size_strip])]
      have hh : rnk R j < ((keep R c.size).map (mk c p R)).length := by simpa [keep] using h'
      change ((keep R c.size).map (mk c p R))[rnk R j]'hh = _
      rw [List.getElem_map]
      congr 1
    let safe (n : Nat) (c : Circuit) (R : Finset Nat) := ∀ j<c.size, ∀ w ∈ (atG c j).inputs, n≤w → w-n∉R
    have bound {n : Nat} (c : Circuit) (p : Equiv.Perm (Fin n)) (R : Finset Nat) (back : ReadsBack n c) (ok : safe n c R) {j w : Nat} (h : j<c.size)
        (hw : w ∈ (atG c j).inputs) : send p R w < n+rnk R j := by
      have lt := back j h w hw
      unfold send
      split_ifs with small
      · have := (p ⟨w,small⟩).isLt; omega
      · exact Nat.add_lt_add_left (rnk_lt R (ok j h w hw (by omega)) (by omega)) _
    have model {n : Nat} (c : Circuit) (p : Equiv.Perm (Fin n)) (R : Finset Nat) (mono : Monotone2 c) (back : ReadsBack n c) (ok : safe n c R) :
        Monotone2 (strip c p R) ∧ ReadsBack n (strip c p R) := by
      constructor
      · intro g hg
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
        have lt : j<c.size := List.mem_range.mp (List.mem_filter.mp hj).1
        have hm := mono _ (at_eq c lt ▸ List.getElem_mem lt)
        exact ⟨hm.1,by simpa [mk] using hm.2⟩
      · intro k hk w hw
        let ks := keep R c.size
        have hl : k < ks.length := by change k < (strip c p R).size at hk; rwa [size_strip] at hk
        let j := ks[k]
        have hm : j ∈ ks := List.getElem_mem hl
        have lt : j<c.size := List.mem_range.mp (List.mem_filter.mp hm).1
        have hj : j∉R := of_decide_eq_true (List.mem_filter.mp hm).2
        obtain ⟨h',e⟩ := filt_get R c.size j lt hj
        have nd : ks.Nodup := List.nodup_range.filter _
        have eq : rnk R j = k := nd.getElem_inj_iff.mp e
        change w ∈ (atG (strip c p R) k).inputs at hw
        rw [← eq,at_strip c p R lt hj] at hw
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
        rw [← eq]
        exact bound c p R back ok lt ha
    have evaluate {n : Nat} (c : Circuit) (p : Equiv.Perm (Fin n)) (R : Finset Nat) (mono : Monotone2 c) (back : ReadsBack n c) (ok : safe n c R)
        (x : bits n) (w : Nat) (hw : w<n+c.size) (keepw : n≤w → w-n∉R) :
        v (strip c p R) x (send p R w) = v c (x ∘ p) w := by
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        by_cases small : w<n
        · rw [inp _ _ _ (by simp [send, small]),inp _ _ _ small]
          simp [send,small]
        let j := w-n
        have hj : j<c.size := by dsimp [j]; omega
        have keepj : j∉R := keepw (by omega)
        have eq : w=n+j := by dsimp [j]; omega
        have pos : rnk R j < (strip c p R).size := by rw [size_strip]; exact (filt_get R _ j hj keepj).1
        rw [show send p R w = n+rnk R j by simp [send,small,j],
          at_value _ (model c p R mono back ok).2 _ pos,at_strip c p R hj keepj,
          eq,at_value _ back _ hj]
        simp only [mk,List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        have hlt := back j hj i hi
        exact ih i (by omega) (by omega) (ok j hj i hi)
    let finalValue {n : Nat} (d : Circuit) (g : Gate) (x : bits n) := g.op.eval (g.inputs.map (v d x))
    have terminal {n : Nat} (c : Circuit) (p : Equiv.Perm (Fin n)) (R : Finset Nat) (mono : Monotone2 c) (back : ReadsBack n c) (ok : safe n c R)
        (j : Nat) (hj : j<c.size) :
        ((mk c p R j).op = .and ∨ (mk c p R j).op = .or) ∧ (mk c p R j).inputs.length≤2 ∧
          (∀ w ∈ (mk c p R j).inputs, w<n+(strip c p R).size) := by
      have hm := mono _ (at_eq c hj ▸ List.getElem_mem hj)
      refine ⟨by simpa [mk] using hm.1,by simpa [mk] using hm.2,?_⟩
      intro w hw
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
      have h := bound c p R back ok hj ha
      have le := rnk_mono R (Nat.le_of_lt hj)
      rw [size_strip]
      change _ < n+rnk R c.size
      omega
    have finalEq {n : Nat} (c : Circuit) (p : Equiv.Perm (Fin n)) (R : Finset Nat) (mono : Monotone2 c) (back : ReadsBack n c) (ok : safe n c R)
        (j : Nat) (hj : j<c.size) (x : bits n) :
        finalValue (strip c p R) (mk c p R j) x = v c (x ∘ p) (n+j) := by
      rw [at_value _ back _ hj]
      simp only [finalValue,mk,List.map_map]
      congr 1
      apply List.map_congr_left
      intro a ha
      apply evaluate c p R mono back ok
      · have := back j hj a ha; omega
      · exact ok j hj a ha
    intro n
    dsimp only
    intro c a b mono back ha hb ba bb ne dead p swap
    let A := a-n
    let B := b-n
    have ea : n+A=a := by dsimp [A]; omega
    have eb : n+B=b := by dsimp [B]; omega
    have ab : A≠B := by omega
    have al : A<c.size := by omega
    have bl : B<c.size := by omega
    let R : Finset Nat := {A,B}
    have ok : safe n c R := by
      intro j hj w hw hn
      have gmem : atG c j ∈ c.gates := at_eq c hj ▸ List.getElem_mem hj
      obtain ⟨na,nb⟩ := dead _ gmem
      intro h
      have opts : w-n=A ∨ w-n=B := by simpa [R] using h
      rcases opts with h | h
      · exact na ((show w=a by omega) ▸ hw)
      · exact nb ((show w=b by omega) ▸ hw)
    have sz : (strip c p R).size+2≤c.size := by
      have inside : ∀ i ∈ R, i<c.size := by
        intro i hi
        have opts : i=A ∨ i=B := by simpa [R] using hi
        rcases opts with rfl | rfl <;> assumption
      have cardR : R.card=2 := by simp [R,ab]
      have minSz : 2≤c.size := by omega
      rw [size_strip]
      change ((List.range c.size).filter (fun j => decide (j ∉ R))).length + 2 ≤ c.size
      rw [filt_len R c.size inside, cardR]
      omega
    have m := model c p R mono back ok
    have eA (x : bits n) := finalEq c p R mono back ok A al x
    have eB (x : bits n) := finalEq c p R mono back ok B bl x
    simp only [ea] at eA
    simp only [eb] at eB
    cases swap with
    | false =>
      exact ⟨_,mk c p R A,mk c p R B,sz,m.1,m.2,terminal c p R mono back ok A al,
        terminal c p R mono back ok B bl,fun x => Prod.ext (eA x) (eB x)⟩
    | true =>
      exact ⟨_,mk c p R B,mk c p R A,sz,m.1,m.2,terminal c p R mono back ok B bl,
        terminal c p R mono back ok A al,fun x => Prod.ext (eB x) (eA x)⟩
  have ofFn_getD {n : ℕ} (x : List Bool) (hx : x.length = n) :
      List.ofFn (fun i : Fin n => x.getD i.val false) = x := by
    apply List.ext_getElem
    · simpa using hx.symm
    · intro i _ hi
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi]
  let exposedValue (D : Circuit) (g : Gate) (x : List Bool) : Bool :=
    g.op.eval (g.inputs.map fun i => (D.wires x).getD i false)
  let exposedGate (n : ℕ) (D : Circuit) (g : Gate) : Prop :=
    (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 ∧
      ∀ w ∈ g.inputs, w < n + D.size
  have exposeTwo (n : ℕ) (C : Circuit) (a b : ℕ)
      (mono : Monotone2 C) (back : ReadsBack n C)
      (ha : n ≤ a) (hb : n ≤ b) (baa : a < n + C.size) (bbb : b < n + C.size)
      (ne : a ≠ b) :
      ∃ D : Circuit, ∃ g h : Gate, D.size + 2 ≤ C.size ∧ Monotone2 D ∧ ReadsBack n D ∧
        exposedGate n D g ∧ exposedGate n D h ∧
        ∀ x : List Bool, x.length = n →
          let va := (C.wires x).getD a false
          let vb := (C.wires x).getD b false
          let vg := exposedValue D g x
          let vh := exposedValue D h x
          (vg || vh) = (va || vb) ∧
            (va = true → vb = false → vg = true ∧ vh = false) ∧
            (vb = true → va = false → vh = true ∧ vg = false) := by
    obtain ⟨E, hsz, hm, hr, hsink, hsim⟩ := suppressOutputs n C a b mono back
    obtain ⟨D, g, h, hds, hdm, hdr, hg, hh, sim⟩ :=
      stripPair n E a b hm hr ha hb (by rwa [hsz]) (by rwa [hsz]) ne hsink (Equiv.refl _) false
    refine ⟨D, g, h, hsz ▸ hds, hdm, hdr, hg, hh, ?_⟩
    intro x hx
    have hpair := sim (fun i : Fin n => x.getD i.val false)
    change (exposedValue D g _, exposedValue D h _) = _ at hpair
    simp only [Bool.false_eq_true, ite_false, Equiv.coe_refl, Function.comp_id, ofFn_getD x hx] at hpair
    have ea := congrArg Prod.fst hpair
    have eb := congrArg Prod.snd hpair
    change exposedValue D g x = (E.wires x).getD a false at ea
    change exposedValue D h x = (E.wires x).getD b false at eb
    dsimp only
    rw [ea, eb]
    exact hsim x hx
  have detach : have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}; have x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x2 x3 : Fin (13 : ℕ)) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x2)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x3); have x3 : Finset (Fin (13 : ℕ)) → List Bool := fun (x3 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 ∈ x3)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (∀ x5 ∈ x3, x5 - x4 ∉ x1); ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 x6 x7 : ℕ), PEqualNP.TopForm.IsAO2 (26 : ℕ) x4 → (∀ x9 ∈ x4.gates, x9.inputs.Nodup) → x4.output = (26 : ℕ) + x5 → x4.gates[x5]? = Option.some { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [x6, x7] : PEqualNP.CircuitLowerBounds.Gate } → (26 : ℕ) ≤ x6 → (26 : ℕ) ≤ x7 → (∀ (x14 x15 : Fin (13 : ℕ)), x4.eval (x2 x14 x15) = Decidable.decide (x14 - x15 ∈ x1)) → (∀ (x15 : Finset (Fin (13 : ℕ))), x15.card = (4 : ℕ) → (∀ (x17 : Fin (13 : ℕ)), {x18 ∈ x15 | x18 - x17 ∈ x1}.card ≤ (2 : ℕ)) → x4.eval (x3 x15) = Bool.false) → (∃ (x16 : Fin (13 : ℕ)) (x17 : Fin (13 : ℕ)), x16 - x17 ∈ x1 ∧ (x4.wires (x2 x16 x17)).getD x6 Bool.false = Bool.true ∧ (x4.wires (x2 x16 x17)).getD x7 Bool.false = Bool.false) → (∃ (x17 : Fin (13 : ℕ)) (x18 : Fin (13 : ℕ)), x17 - x18 ∈ x1 ∧ (x4.wires (x2 x17 x18)).getD x7 Bool.false = Bool.true ∧ (x4.wires (x2 x17 x18)).getD x6 Bool.false = Bool.false) →
      ∃ D : PEqualNP.CircuitLowerBounds.Circuit, ∃ g h : PEqualNP.CircuitLowerBounds.Gate,
        D.size + 3 ≤ x4.size ∧ PEqualNP.MetaComplexity.Monotone2 D ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack 26 D ∧
        exposedGate 26 D g ∧
        exposedGate 26 D h ∧
        (∀ p l : Fin 13,
          (exposedValue D g (x2 p l) ||
            exposedValue D h (x2 p l)) = decide (p - l ∈ x1)) ∧
        (∀ Q : Finset (Fin 13), Q.card = 4 →
          (∀ l : Fin 13, (Q.filter fun p => p - l ∈ x1).card ≤ 2) →
          exposedValue D g (x3 Q) = false ∧
          exposedValue D h (x3 Q) = false) ∧
        (∃ p l : Fin 13, p - l ∈ x1 ∧
          exposedValue D g (x2 p l) = true ∧
          exposedValue D h (x2 p l) = false) ∧
        (∃ p l : Fin 13, p - l ∈ x1 ∧
          exposedValue D h (x2 p l) = true ∧
          exposedValue D g (x2 p l) = false) := by
    intro offsets pair quad C k a b hAO hNodup hOut hGate ha hb hPair hQuad leftOnly rightOnly
    let E : PEqualNP.CircuitLowerBounds.Circuit := ⟨C.gates.take k, 0⟩
    obtain ⟨hSize, hBound, hMono, hBack, _, _, hEa, hEb, hWires⟩ :=
      outputOrPrefix 26 C k a b hAO hNodup hOut hGate
    have ne : a ≠ b := by
      intro he
      obtain ⟨p, l, _, ht, hf⟩ := leftOnly
      rw [he, hf] at ht
      cases ht
    obtain ⟨D, g, h, hDSize, hDMono, hDBack, hg, hh, sim⟩ :=
      exposeTwo 26 E a b hMono hBack ha hb hEa hEb ne
    have pairLen (p l : Fin 13) : (pair p l).length = 26 := by simp [pair]
    have quadLen (Q : Finset (Fin 13)) : (quad Q).length = 26 := by simp [quad]
    change E.size = k at hSize
    refine ⟨D, g, h, by omega, hDMono, hDBack, hg, hh, ?_, ?_, ?_, ?_⟩
    · intro p l
      exact ((sim _ (pairLen p l)).1.trans (hWires _ (pairLen p l)).2.symm).trans (hPair p l)
    · intro Q hCard hLines
      exact Bool.or_eq_false_iff.mp (((sim _ (quadLen Q)).1.trans
        (hWires _ (quadLen Q)).2.symm).trans (hQuad Q hCard hLines))
    · obtain ⟨p, l, hInc, ht, hf⟩ := leftOnly
      have hAgree := (hWires (pair p l) (pairLen p l)).1
      obtain ⟨yes, no⟩ := (sim _ (pairLen p l)).2.1 ((hAgree a hEa).trans ht) ((hAgree b hEb).trans hf)
      exact ⟨p, l, hInc, yes, no⟩
    · obtain ⟨p, l, hInc, ht, hf⟩ := rightOnly
      have hAgree := (hWires (pair p l) (pairLen p l)).1
      obtain ⟨yes, no⟩ := (sim _ (pairLen p l)).2.2 ((hAgree b hEb).trans ht) ((hAgree a hEa).trans hf)
      exact ⟨p, l, hInc, yes, no⟩
  let offsets : Finset (Fin 13) := {0, 1, 3, 9}
  let pairInput (p l : Fin 13) : List Bool :=
    (List.ofFn fun i : Fin 13 => decide (i = p)) ++ List.ofFn fun i : Fin 13 => decide (i = l)
  let quadInput (Q : Finset (Fin 13)) : List Bool :=
    (List.ofFn fun i : Fin 13 => decide (i ∈ Q)) ++
      List.ofFn fun l : Fin 13 => decide (∀ p ∈ Q, p - l ∉ offsets)
  let Quad (Q : Finset (Fin 13)) : Prop :=
    Q.card = 4 ∧ ∀ l : Fin 13, (Q.filter fun p => p - l ∈ offsets).card ≤ 2
  let Separates (f g : List Bool → Bool) : Prop :=
    (∀ p l : Fin 13, (f (pairInput p l) || g (pairInput p l)) = decide (p - l ∈ offsets)) ∧
    (∀ Q, Quad Q → f (quadInput Q) = false ∧ g (quadInput Q) = false) ∧
    (∃ p l : Fin 13, p - l ∈ offsets ∧ f (pairInput p l) = true ∧ g (pairInput p l) = false) ∧
    (∃ p l : Fin 13, p - l ∈ offsets ∧ g (pairInput p l) = true ∧ f (pairInput p l) = false)
  have separatesSymm {f g : List Bool → Bool} (hs : Separates f g) : Separates g f :=
    ⟨fun p l => (Bool.or_comm _ _).trans (hs.1 p l),
      fun q hq => ⟨(hs.2.1 q hq).2, (hs.2.1 q hq).1⟩, hs.2.2.2, hs.2.2.1⟩
  -- The explicit quadrangle witnesses are from R-meta-3791-1 (PR 8347).
  let witnessQuad (w : Fin 26) : Finset (Fin 13) :=
    if h : w.val < 13 then
      let p : Fin 13 := ⟨w.val, h⟩
      {p, p + 1, p + 2, p + 5}
    else
      let l : Fin 13 := ⟨w.val - 13, by omega⟩
      {l - 3, l - 2, l - 1, l + 2}
  have witnessQuad_spec : ∀ w : Fin 26,
      ((witnessQuad w).card = 4 ∧
        ∀ l : Fin 13, ((witnessQuad w).filter fun p => p - l ∈ offsets).card ≤ 2) ∧
      (quadInput (witnessQuad w)).getD w.val false = true := by
    dsimp [witnessQuad, offsets, quadInput]
    decide +kernel
  have rawGuard (D : Circuit) (t : Gate) (ht : exposedGate 26 D t)
      (reject : ∀ Q, Quad Q → exposedValue D t (quadInput Q) = false)
      (v : Fin 26) (hv : v.val ∈ t.inputs) :
      ∃ w, w < 26 + D.size ∧ w ≠ v.val ∧
        ∀ x, exposedValue D t x =
          ((D.wires x).getD v.val false && (D.wires x).getD w false) := by
    let Q := witnessQuad v
    have raw : (D.wires (quadInput Q)).getD v.val false = true := by
      change (D.gates.foldl wireStep (quadInput Q)).getD v.val false = true
      rw [wireKeep _ _ _ (by simp [quadInput])]
      exact (witnessQuad_spec v).2
    simp only [List.getD_eq_getElem?_getD] at raw
    have no := reject Q (witnessQuad_spec v).1
    rcases ht with ⟨hop, hlen, hbounds⟩
    cases he : t.inputs with
    | nil => simp [he] at hv
    | cons i rest =>
      cases rest with
      | nil =>
        have e : v.val = i := by simpa [he] using hv
        rcases hop with h | h <;> simp [exposedValue, he, h, evalAnd, evalOr, ← e, raw] at no
      | cons j rem =>
        cases rem with
        | nil =>
          have e : v.val = i ∨ v.val = j := by simpa [he] using hv
          rcases hop with hAnd | hOr
          · have hn : i ≠ j := by
              intro eq
              rcases e with hi | hj
              · simp [exposedValue, he, hAnd, evalAnd, ← eq, ← hi, raw] at no
              · simp [exposedValue, he, hAnd, evalAnd, eq, ← hj, raw] at no
            rcases e with hi | hj
            · refine ⟨j, hbounds j (by simp [he]), hi.symm ▸ hn.symm, ?_⟩
              intro x
              simp [exposedValue, he, hAnd, evalAnd, hi]
            · refine ⟨i, hbounds i (by simp [he]), hj.symm ▸ hn, ?_⟩
              intro x
              simp [exposedValue, he, hAnd, evalAnd, hj, Bool.and_comm]
          · rcases e with hi | hj
            · simp [exposedValue, he, hOr, evalOr, ← hi, raw] at no
            · simp [exposedValue, he, hOr, evalOr, ← hj, raw] at no
        | cons k rem => simp [he] at hlen
  have pairBit (D : Circuit) (p l : Fin 13) (i : ℕ) (hi : i < 26) :
      (D.wires (pairInput p l)).getD i false = decide (i = p.val ∨ i = 13 + l.val) := by
    change (D.gates.foldl wireStep (pairInput p l)).getD i false = _
    rw [wireKeep _ _ _ (by simpa [pairInput] using hi)]
    unfold pairInput
    by_cases h : i < 13
    · rw [List.getD_append _ _ _ _ (by simpa using h)]
      rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
      apply decide_eq_decide.mpr
      simp only [Fin.ext_iff]
      have hp : p.val < 13 := p.isLt
      omega
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn]
      have hi' : i - 13 < 13 := by omega
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_ofFn]
      apply decide_eq_decide.mpr
      simp only [Fin.ext_iff]
      have hp : p.val < 13 := p.isLt
      omega
  have edgeAfterTwoInputs (D : Circuit) (v : Fin 26) (w : ℕ)
      (hw : w < 26) (hne : w ≠ v.val) (f : List Bool → Bool)
      (hs : Separates (fun x => (D.wires x).getD v.val false && (D.wires x).getD w false) f) :
      ∃ p l : Fin 13, p - l ∈ offsets ∧
        (∀ r s : Fin 13, f (pairInput r s) =
          decide (r - s ∈ offsets ∧ (r ≠ p ∨ s ≠ l))) ∧
        ∀ Q, Quad Q → f (quadInput Q) = false := by
    obtain ⟨p, l, hinc, hfire, hmiss⟩ := hs.2.2.1
    dsimp only at hfire
    have pair_witness :
        (v.val = p.val ∧ w = 13 + l.val) ∨ (v.val = 13 + l.val ∧ w = p.val) := by
      rw [pairBit D p l v.val v.isLt, pairBit D p l w hw] at hfire
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfire
      rcases hfire with ⟨hv | hv, hw' | hw'⟩
      · exact False.elim (hne (hw'.trans hv.symm))
      · exact Or.inl ⟨hv, hw'⟩
      · exact Or.inr ⟨hv, hw'⟩
      · exact False.elim (hne (hw'.trans hv.symm))
    refine ⟨p, l, hinc, ?_, fun Q hQ => (hs.2.1 Q hQ).2⟩
    have truth (r s : Fin 13) :
        ((D.wires (pairInput r s)).getD v.val false && (D.wires (pairInput r s)).getD w false) =
          decide (r = p ∧ s = l) := by
      rw [pairBit D r s v.val v.isLt, pairBit D r s w hw]
      rw [← Bool.decide_and]
      apply decide_eq_decide.mpr
      simp only [Fin.ext_iff]
      have hr := r.isLt
      have hp := p.isLt
      rcases pair_witness with ⟨hv, hw'⟩ | ⟨hv, hw'⟩ <;> omega
    intro r s
    have cover := hs.1 r s
    dsimp only at cover
    rw [truth] at cover
    by_cases hr : r = p <;> by_cases hl : s = l
    · subst r; subst s; simpa using hmiss
    all_goals simpa [hr, hl] using cover
  let outsideGuards (v u : Fin 26) : Fin 13 :=
    if v.val ≠ 0 ∧ v.val ≠ 13 ∧ u.val ≠ 0 ∧ u.val ≠ 13 then 0
    else if v.val ≠ 1 ∧ v.val ≠ 14 ∧ u.val ≠ 1 ∧ u.val ≠ 14 then 1
    else 2
  have outsideGuards_spec : ∀ v u : Fin 26,
      let p := outsideGuards v u
      (v.val ≠ p.val ∧ v.val ≠ 13 + p.val) ∧ (u.val ≠ p.val ∧ u.val ≠ 13 + p.val) := by
    intro v u
    dsimp only
    unfold outsideGuards
    split_ifs with h0 h1
    · exact ⟨⟨h0.1, h0.2.1⟩, h0.2.2⟩
    · exact ⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩
    · push Not at h0 h1
      change (v.val ≠ 2 ∧ v.val ≠ 15) ∧ (u.val ≠ 2 ∧ u.val ≠ 15)
      omega
  have onlyOneGuard (D : Circuit) (v : Fin 26) (w : ℕ) (t : Gate)
      (ht : exposedGate 26 D t)
      (hs : Separates (fun x => (D.wires x).getD v.val false && (D.wires x).getD w false)
        (exposedValue D t)) :
      ∀ i ∈ t.inputs, 26 ≤ i := by
    intro i hi
    by_contra! hli
    let u : Fin 26 := ⟨i, hli⟩
    obtain ⟨z, _, _, hz⟩ := rawGuard D t ht (fun Q hQ => (hs.2.1 Q hQ).2) u hi
    let p := outsideGuards v u
    obtain ⟨hv, hu⟩ := outsideGuards_spec v u
    have cover := hs.1 p p
    dsimp only at cover
    rw [hz (pairInput p p), pairBit D p p v.val v.isLt, pairBit D p p u.val u.isLt] at cover
    have hdiag : p - p ∈ offsets := by simp [offsets]
    rw [decide_eq_true hdiag, Bool.or_eq_true] at cover
    simp only [Bool.and_eq_true, decide_eq_true_eq] at cover
    rcases cover with ⟨hit, _⟩ | ⟨hit, _⟩
    · exact hit.elim hv.1 hv.2
    · exact hit.elim hu.1 hu.2


  let S := PEqualNP.HeptadCover.singerLines3
  let X := PEqualNP.GenericRejection.incidenceInput (n := 13) (m := 13)
  let Q (T : Finset (Fin 13)) := X T (PEqualNP.HeptadCover.missLines S T)
  have testPair (p l : Fin 13) : X {p} {l} = pairInput p l := by
    change ((List.ofFn fun i : Fin 13 => decide (i ∈ ({p} : Finset (Fin 13)))) ++
      List.ofFn (fun i : Fin 13 => decide (i ∈ ({l} : Finset (Fin 13))))) = pairInput p l
    simp only [pairInput, Finset.mem_singleton]
  have testSparse (a b u v : Fin 13) : X {a,b} {u,v} = sparseInput a b u v := by
    change ((List.ofFn fun i : Fin 13 => decide (i ∈ ({a,b} : Finset (Fin 13)))) ++
      List.ofFn (fun i : Fin 13 => decide (i ∈ ({u,v} : Finset (Fin 13))))) = sparseInput a b u v
    simp only [sparseInput, Finset.mem_insert, Finset.mem_singleton]
  have testQuad (T : Finset (Fin 13)) : Q T = quadInput T := by
    have line_mem (l : Fin 13) : l ∈ missLines S T ↔ ∀ p ∈ T, p - l ∉ offsets := by
      change l ∈ Finset.univ.filter (fun y => Disjoint (S y) T) ↔ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h p hp hi
        exact Finset.disjoint_left.mp h ((incidence p l).mpr hi) hp
      · intro h
        apply Finset.disjoint_left.mpr
        intro p hp hT
        exact h p hT ((incidence p l).mp hp)
    have lines : (fun l : Fin 13 => decide (l ∈ missLines S T)) =
        fun l => decide (∀ p ∈ T, p - l ∉ offsets) :=
      funext fun l => decide_eq_decide.mpr (line_mem l)
    change (List.ofFn fun p : Fin 13 => decide (p ∈ T)) ++
        List.ofFn (fun l : Fin 13 => decide (l ∈ missLines S T)) = _
    rw [lines]
  have isQuad (T : Finset (Fin 13)) : IsQuadrangle S T ↔ Quad T := by
    have filter_eq (l : Fin 13) : T ∩ S l = T.filter (fun p => p - l ∈ offsets) := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_filter]
      exact and_congr_right fun _ => incidence p l
    change (T.card = 4 ∧ ∀ l : Fin 13, (T ∩ S l).card ≤ 2) ↔ Quad T
    simp only [Quad, filter_eq]
  have sparseHit (a b u v : Fin 13) :
      (a ∈ S u ∨ a ∈ S v ∨ b ∈ S u ∨ b ∈ S v) ↔ sparseInc a b u v := by
    simp only [S, incidence, sparseInc]
  let E (D : Circuit) (t : Gate) (x : List Bool) := t.op.eval (t.inputs.map fun i => (D.wires x).getD i false)
  let Sep (f g : List Bool → Bool) :=
    (∀ a b u v : Fin 13, (f (X {a,b} {u,v}) || g (X {a,b} {u,v})) =
      decide (a ∈ S u ∨ a ∈ S v ∨ b ∈ S u ∨ b ∈ S v)) ∧
    (∀ T, PEqualNP.HeptadCover.IsQuadrangle S T → f (Q T) = false ∧ g (Q T) = false) ∧
    (∃ p l, p ∈ S l ∧ f (X {p} {l}) = true ∧ g (X {p} {l}) = false) ∧
    (∃ p l, p ∈ S l ∧ g (X {p} {l}) = true ∧ f (X {p} {l}) = false)
  have sep_of {f g : List Bool → Bool} (hf : PreservesBits f) (hg : PreservesBits g)
      (s : Separates f g) : Sep f g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b u v
      rw [testSparse, decide_eq_decide.mpr (sparseHit a b u v)]
      exact sparseExact f g hf hg s.1 s.2.1 a b u v
    · intro T hT
      rw [testQuad]
      exact s.2.1 T ((isQuad T).mp hT)
    · obtain ⟨p, l, h, h1, h2⟩ := s.2.2.1
      exact ⟨p, l, (incidence p l).mpr h, by simpa only [testPair] using h1, by simpa only [testPair] using h2⟩
    · obtain ⟨p, l, h, h1, h2⟩ := s.2.2.2
      exact ⟨p, l, (incidence p l).mpr h, by simpa only [testPair] using h1, by simpa only [testPair] using h2⟩
  have ep (D : Circuit) (h : Monotone2 D) (t : Gate) (ht : exposedGate 26 D t) :
      PreservesBits (exposedValue D t) := gatePreserves D h t ht.1
  intro targetOffsets pair quad C k a b hAO hND hOut hGate ha hb hPair hQuad leftOnly rightOnly
  by_contra! small
  obtain ⟨D, s, t, hSize, hMono, hBack, hs, ht, hP, hQ, hL, hR⟩ :=
    detach C k a b hAO hND hOut hGate ha hb hPair hQuad leftOnly rightOnly
  have bound : D.size ≤ 60 := by omega
  have sep : Separates (exposedValue D s) (exposedValue D t) :=
    ⟨hP, fun Q hQ' => hQ Q hQ'.1 hQ'.2, hL, hR⟩
  have guard (u z : Gate) (hu : exposedGate 26 D u) (hz : exposedGate 26 D z)
      (split : Separates (exposedValue D u) (exposedValue D z))
      (v : ℕ) (hvm : v ∈ u.inputs) (hvl : v < 26) : False := by
    let i : Fin 26 := ⟨v, hvl⟩
    obtain ⟨w, hw, hne, he⟩ := rawGuard D u hu (fun Q hQ => (split.2.1 Q hQ).1) i hvm
    have hsplit : Separates (fun x => (D.wires x).getD i.val false && (D.wires x).getD w false)
        (exposedValue D z) := by
      rw [← funext he]
      exact split
    have hzi := onlyOneGuard D i w z hz hsplit
    by_cases hwInt : 26 ≤ w
    · exact guarded D i w z hMono hBack bound hwInt hw hz hzi
        (sep_of (andPreserves (wirePreservesBits D hMono i.val) (wirePreservesBits D hMono w)) (ep D hMono z hz) hsplit)
    · obtain ⟨p, l, hInc, hPairs, hQuad⟩ := edgeAfterTwoInputs D i w (by omega) hne _ hsplit
      refine singleEdge D p l z hMono hBack bound hz hzi ((incidence p l).mpr hInc) ?_ ?_ ?_
      · intro a b
        change exposedValue D z (X {a} {b}) = decide (a ∈ S b ∧ (a ≠ p ∨ b ≠ l))
        rw [testPair, hPairs]
        exact decide_eq_decide.mpr (and_congr (incidence a b).symm Iff.rfl)
      · intro T hT
        change exposedValue D z (Q T) = false
        rw [testQuad]
        exact hQuad T ((isQuad T).mp hT)
      · intro a b u v hni
        change exposedValue D z (X {a,b} {u,v}) = false
        rw [testSparse]
        exact sparseReject _ (ep D hMono z hz) hQuad a b u v (mt (sparseHit a b u v).mpr hni)
  by_cases sInternal : ∀ w ∈ s.inputs, 26 ≤ w
  · by_cases tInternal : ∀ w ∈ t.inputs, 26 ≤ w
    · exact internal D s t hMono hBack bound hs ht sInternal tInternal
        (sep_of (ep D hMono s hs) (ep D hMono t ht) sep)
    · push Not at tInternal
      obtain ⟨v, hv, hv'⟩ := tInternal
      exact guard t s ht hs (separatesSymm sep) v hv hv'
  · push Not at sInternal
    obtain ⟨v, hv, hv'⟩ := sInternal
    exact guard s t hs ht sep v hv hv'
