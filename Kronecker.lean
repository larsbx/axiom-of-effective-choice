import Coverage

set_option warningAsError true

namespace AEC.RootCert
open Polynomial

def equalCode (p q : Code) : Bool :=
  (p.zipWithAll (fun a b => a.getD 0 - b.getD 0) q).all (fun a => decide (a = 0))

def positiveDegree (p : Code) : Bool := !equalCode p [p.getD 0 0]

def atInt (x : ℤ) (l : List ℤ) := l.foldr (fun a b => a + x * b) 0

/-- Include both signs. The grid checker separately excludes zero sample values. -/
def divisorsAt (a : ℤ) : Code :=
  ((List.range (a.natAbs + 1)).filter (fun (i : ℕ) => decide ((i : ℤ) ∣ a))).flatMap
    (fun (i : ℕ) => [(i : ℚ), -(i : ℚ)])

abbrev Grid := List (ℚ × Code)

def differences (x v : ℚ) (rows : Grid) : Grid :=
  rows.map fun t => (t.1, t.2.map (fun b => (b - v) / (t.1 - x)))

/-- Newton interpolation, branching over the allowed values at each point. -/
def interpolate : ℕ → Grid → List Code
  | 0, _ | _, [] => [[]]
  | n+1, (x,vs)::ts =>
    vs.flatMap fun v => (interpolate n (differences x v ts)).map fun q =>
      plus [v] (times [-x,1] q)

theorem equalCode_spec (p q : Code) :
    equalCode p q = true ↔ ofCoeffList p = ofCoeffList q := by
  rw [equalCode, zero_spec, ofCoeffList_zipWithAll_sub, sub_eq_zero]

theorem positiveDegree_spec (p : Code) :
    positiveDegree p = true ↔ 0 < (ofCoeffList p).natDegree := by
  rw [positiveDegree, Bool.not_eq_true', ← Bool.not_eq_true, equalCode_spec,
    ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, ← coeff_ofCoeffList,
    Nat.pos_iff_ne_zero]
  exact not_congr ⟨fun h => by rw [h, natDegree_C], eq_C_of_natDegree_eq_zero⟩

theorem atInt_spec (x : ℤ) (l : List ℤ) : atInt x l = eval x (ofCoeffList l) := by
  induction l <;> simp_all [atInt, ofCoeffList_cons]

theorem divisorsAt_complete {a d : ℤ} (ha : a ≠ 0) (hd : d ∣ a) :
    (d : ℚ) ∈ divisorsAt a := by
  apply List.mem_flatMap.mpr
  refine ⟨d.natAbs, List.mem_filter.mpr ⟨List.mem_range.mpr
    (Nat.lt_succ_of_le (Int.natAbs_le_of_dvd_ne_zero hd ha)), ?_⟩, ?_⟩
  · rw [decide_eq_true_eq, Int.natCast_natAbs, abs_dvd]
    exact hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases Int.natAbs_eq d with h|h
    · left; simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) h
    · right; exact_mod_cast h

theorem interpolate_complete (n : ℕ) (rows : Grid) (p : ℚ[X])
    (hl : rows.length = n) (hd : p.degree < ↑n)
    (hn : (rows.map Prod.fst).Nodup) (hv : ∀ t ∈ rows, eval t.1 p ∈ t.2) :
    ∃ u ∈ interpolate n rows, ofCoeffList u = p := by
  induction n generalizing rows p with
  | zero =>
    have : p = 0 := by
      by_contra h
      exact Nat.not_lt_zero _ ((natDegree_lt_iff_degree_lt h).mpr hd)
    exact ⟨[], by simp [interpolate], by simp [this]⟩
  | succ n ih =>
    obtain _|⟨⟨x,vs⟩,ts⟩ := rows
    · simp at hl
    simp only [List.length_cons, Nat.succ.injEq] at hl
    simp only [List.map_cons, List.nodup_cons] at hn
    let v := eval x p
    let q := p /ₘ (X - C x)
    have he : (X - C x) * q = p - C v := by
      unfold q
      rw [X_sub_C_mul_divByMonic_eq_sub_modByMonic,
        modByMonic_X_sub_C_eq_C_eval]
    have hq : q.degree < ↑n := by
      by_cases h : q = 0
      · simp [h]
      have hlt : ((X - C x) * q).degree < ↑(n+1) := by
        rw [he]
        exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt hd
          (lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos n)))
      rw [← natDegree_lt_iff_degree_lt (mul_ne_zero (X_sub_C_ne_zero x) h),
        natDegree_mul (X_sub_C_ne_zero x) h, natDegree_X_sub_C] at hlt
      rw [← natDegree_lt_iff_degree_lt h]
      omega
    have hvs : ∀ t ∈ differences x v ts, eval t.1 q ∈ t.2 := by
      intro t ht
      obtain ⟨⟨y,ys⟩,hy,rfl⟩ := List.mem_map.mp ht
      have hyx : y ≠ x := fun e => hn.1 (List.mem_map.mpr ⟨(y,ys),hy,e⟩)
      refine List.mem_map.mpr ⟨eval y p, hv _ (List.mem_cons_of_mem _ hy), ?_⟩
      have he' := congrArg (eval y) he
      simp only [eval_mul, eval_sub, eval_X, eval_C] at he'
      exact (div_eq_iff (sub_ne_zero.mpr hyx)).mpr (by rw [← he', mul_comm])
    obtain ⟨u,hu,eq⟩ := ih (differences x v ts) q (by simp [differences, hl]) hq
      (by simpa [differences, Function.comp_def] using hn.2) hvs
    refine ⟨plus [v] (times [-x,1] u), List.mem_flatMap.mpr
      ⟨v, hv _ List.mem_cons_self, List.mem_map.mpr ⟨u, hu, rfl⟩⟩, ?_⟩
    rw [plus, ofCoeffList_zipWithAll_add, times_spec, eq]
    simp [ofCoeffList_cons, show -C x + X = X - C x by ring, he]

def grid (l xs : List ℤ) : Grid :=
  xs.map fun (x : ℤ) => ((x : ℚ), divisorsAt (atInt x l))

def integralCode (u : Code) := u.all (fun a => decide (a.den = 1))

def candidates (l xs : List ℤ) : List Code :=
  (interpolate xs.length (grid l xs)).filter (fun u => positiveDegree u && integralCode u)

def liftInt (l : List ℤ) : Code := l.map (Int.castRingHom ℚ)

/-- The payload is a denominator-cleared copy, its scale and a list of sample points. -/
abbrev Witness := List ℤ × ℚ × List ℤ

def kronecker (p : Code) (w : Witness) : Bool :=
  let (l,a,xs) := w
  let cs := candidates l xs
  decide (a ≠ 0 ∧ xs.Nodup ∧ l.length ≤ xs.length + 1) &&
    equalCode (liftInt l) (times [a] p) && positiveDegree (liftInt l) &&
    xs.all (fun x => decide (atInt x l ≠ 0)) &&
    cs.all (fun u => cs.all (fun v => !equalCode (liftInt l) (times u v)))

private theorem injQ : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective

theorem integral_lift {u : Code} {g : ℤ[X]}
    (eq : ofCoeffList u = g.map (Int.castRingHom ℚ)) : integralCode u = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  have e := congrArg (fun f : ℚ[X] => f.coeff i) eq
  simp only [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, coeff_map, Int.coe_castRingHom] at e
  simp [e]

theorem candidate_of_factor {l xs : List ℤ} (hn : xs.Nodup)
    (hl : l.length ≤ xs.length + 1) (hx : ∀ x ∈ xs, atInt x l ≠ 0)
    {g h : ℤ[X]} (he : ofCoeffList l = g * h) (hg : 0 < g.natDegree)
    (hh : 0 < h.natDegree) :
    ∃ u ∈ candidates l xs, ofCoeffList u = g.map (Int.castRingHom ℚ) := by
  have ng : g ≠ 0 := by rintro rfl; simp at hg
  have nh : h ≠ 0 := by rintro rfl; simp at hh
  have bound : (ofCoeffList l).natDegree ≤ xs.length := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  rw [he, natDegree_mul ng nh] at bound
  have hdeg : (g.map (Int.castRingHom ℚ)).degree < ↑xs.length := by
    rw [← natDegree_lt_iff_degree_lt (fun e => ng (Polynomial.map_injective _ injQ (e.trans (Polynomial.map_zero _).symm))),
      natDegree_map_eq_of_injective injQ]
    omega
  have hn' : ((grid l xs).map Prod.fst).Nodup := by
    rw [grid, List.map_map]
    exact hn.map (show Function.Injective (fun x : ℤ => (x : ℚ)) from Int.cast_injective)
  have hv : ∀ t ∈ grid l xs, eval t.1 (g.map (Int.castRingHom ℚ)) ∈ t.2 := by
    intro t ht
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp ht
    change eval (Int.castRingHom ℚ x) _ ∈ divisorsAt (atInt x l)
    rw [eval_map, eval₂_at_apply]
    apply divisorsAt_complete (hx x hx')
    rw [atInt_spec, he, eval_mul]
    exact dvd_mul_right _ _
  obtain ⟨u,hu,eq⟩ := interpolate_complete _ _ _ (by simp [grid]) hdeg hn' hv
  exact ⟨u, List.mem_filter.mpr ⟨hu, by
    rw [Bool.and_eq_true, positiveDegree_spec, eq, natDegree_map_eq_of_injective injQ]
    exact ⟨hg, integral_lift eq⟩⟩, eq⟩

theorem scalar_irred (p : ℚ[X]) {a : ℚ} (ha : a ≠ 0) :
    Irreducible (C a * p) ↔ Irreducible p := by
  rw [mul_comm]
  exact (associated_mul_unit_left p _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))).irreducible_iff

theorem gauss_test (f : ℤ[X]) (hf : 0 < f.natDegree)
    (test : ∀ g h : ℤ[X], f = g * h → 0 < g.natDegree → 0 < h.natDegree → False) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hc : f.content ≠ 0 := by
    rw [Ne, content_eq_zero_iff]
    rintro rfl
    simp at hf
  have unit : ∀ g : ℤ[X], g ∣ f.primPart → g.natDegree = 0 → IsUnit g := by
    intro g hg hz
    have pr := isPrimitive_of_dvd f.isPrimitive_primPart hg
    have e := eq_C_of_natDegree_eq_zero hz
    have hu := isPrimitive_iff_isUnit_of_C_dvd.mp pr _ (dvd_of_eq e.symm)
    exact e.symm ▸ (isUnit_C.mpr hu)
  have hi : Irreducible f.primPart := by
    refine irreducible_iff.mpr ⟨fun h => ?_, fun g h e => ?_⟩
    · have eq := natDegree_eq_zero_of_isUnit h
      rw [natDegree_primPart] at eq
      exact hf.ne' eq
    · by_cases hg : g.natDegree = 0
      · exact .inl (unit g (e ▸ dvd_mul_right _ _) hg)
      by_cases hh : h.natDegree = 0
      · exact .inr (unit h (e ▸ dvd_mul_left _ _) hh)
      exact (test (C f.content * g) h
        (by rw [mul_assoc, ← e]; exact f.eq_C_content_mul_primPart)
        (by rw [natDegree_C_mul hc]; exact Nat.pos_of_ne_zero hg) (Nat.pos_of_ne_zero hh)).elim
  have e := congrArg (Polynomial.map (Int.castRingHom ℚ)) f.eq_C_content_mul_primPart
  rw [Polynomial.map_mul, map_C] at e
  rw [e, scalar_irred _ (by simpa using hc)]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast f.isPrimitive_primPart).mp hi

theorem kronecker_sound {p : Code} {w : Witness} (ok : kronecker p w = true) :
    Irreducible (ofCoeffList p) := by
  obtain ⟨l,a,xs⟩ := w
  simp only [kronecker, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    equalCode_spec, positiveDegree_spec, times_spec, Bool.not_eq_true', ← Bool.not_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨ha,hn,hl⟩,eq⟩,pos⟩,hx⟩,test⟩ := ok
  rw [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero] at eq
  rw [← scalar_irred _ ha, ← eq, liftInt, ← map_ofCoeffList]
  rw [liftInt, ← map_ofCoeffList, natDegree_map_eq_of_injective injQ] at pos
  apply gauss_test _ pos
  intro g h e hg hh
  obtain ⟨u,hu,eu⟩ := candidate_of_factor hn hl hx e hg hh
  obtain ⟨v,hv,ev⟩ := candidate_of_factor hn hl hx (e.trans (mul_comm _ _)) hh hg
  apply test u hu v hv
  rw [liftInt, ← map_ofCoeffList, e, Polynomial.map_mul, eu, ev]

theorem sample_points (l : List ℤ) (hf : ofCoeffList l ≠ 0) (n : ℕ) :
    ∃ xs : List ℤ, xs.length = n ∧ xs.Nodup ∧ ∀ x ∈ xs, atInt x l ≠ 0 := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨xs,hl,hn,hx⟩ := ih
    obtain ⟨x,h⟩ := Infinite.exists_notMem_finset (xs.toFinset ∪ (ofCoeffList l).roots.toFinset)
    simp only [Finset.mem_union, List.mem_toFinset, Multiset.mem_toFinset, mem_roots hf,
      IsRoot.def, not_or] at h
    exact ⟨x :: xs, by simp [hl], List.nodup_cons.mpr ⟨h.1,hn⟩,
      List.forall_mem_cons.mpr ⟨by rw [atInt_spec]; exact h.2, hx⟩⟩

theorem clear_denominators (p : ℚ[X]) :
    ∃ (l : List ℤ) (a : ℚ), a ≠ 0 ∧ ofCoeffList (liftInt l) = C a * p := by
  obtain ⟨a,ha,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨(IsLocalization.integerNormalization (nonZeroDivisors ℤ) p).coeffList.reverse,
    a, Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha), ?_⟩
  rw [liftInt, ← map_ofCoeffList, ofCoeffList_reverse_coeffList, ← algebraMap_int_eq, he]
  simp [Algebra.smul_def]

theorem kronecker_complete {p : Code} (hi : Irreducible (ofCoeffList p)) :
    ∃ w, kronecker p w = true := by
  obtain ⟨l,a,ha,e⟩ := clear_denominators (ofCoeffList p)
  have hi' : Irreducible (ofCoeffList (liftInt l)) := e.symm ▸ (scalar_irred _ ha).mpr hi
  have nz : ofCoeffList l ≠ 0 := by
    intro h
    apply hi'.ne_zero
    rw [liftInt, ← map_ofCoeffList, h, Polynomial.map_zero]
  obtain ⟨xs,hl,hn,hx⟩ := sample_points l nz (l.length - 1)
  refine ⟨(l,a,xs), ?_⟩
  simp only [kronecker, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    equalCode_spec, positiveDegree_spec, times_spec, Bool.not_eq_true', ← Bool.not_eq_true]
  refine ⟨⟨⟨⟨⟨ha,hn,by omega⟩, by simpa [ofCoeffList_cons] using e⟩,
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi')⟩,hx⟩, ?_⟩
  intro u hu v hv he
  rcases hi'.isUnit_or_isUnit he with h|h
  · exact ((positiveDegree_spec u).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hu).2).1).ne'
      (natDegree_eq_zero_of_isUnit h)
  · exact ((positiveDegree_spec v).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hv).2).1).ne'
      (natDegree_eq_zero_of_isUnit h)

end AEC.RootCert

#print axioms AEC.RootCert.equalCode
#print axioms AEC.RootCert.positiveDegree
#print axioms AEC.RootCert.atInt
#print axioms AEC.RootCert.divisorsAt
#print axioms AEC.RootCert.Grid
#print axioms AEC.RootCert.differences
#print axioms AEC.RootCert.interpolate
#print axioms AEC.RootCert.equalCode_spec
#print axioms AEC.RootCert.positiveDegree_spec
#print axioms AEC.RootCert.atInt_spec
#print axioms AEC.RootCert.divisorsAt_complete
#print axioms AEC.RootCert.interpolate_complete
#print axioms AEC.RootCert.grid
#print axioms AEC.RootCert.integralCode
#print axioms AEC.RootCert.candidates
#print axioms AEC.RootCert.liftInt
#print axioms AEC.RootCert.Witness
#print axioms AEC.RootCert.kronecker
#print axioms AEC.RootCert.injQ
#print axioms AEC.RootCert.integral_lift
#print axioms AEC.RootCert.candidate_of_factor
#print axioms AEC.RootCert.scalar_irred
#print axioms AEC.RootCert.gauss_test
#print axioms AEC.RootCert.kronecker_sound
#print axioms AEC.RootCert.sample_points
#print axioms AEC.RootCert.clear_denominators
#print axioms AEC.RootCert.kronecker_complete
