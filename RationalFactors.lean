import FastGenerate

set_option warningAsError true

namespace AEC.RootCert.Adaptive
open Polynomial

def integers (n : ℕ) : List ℤ :=
  (List.range (2*n+1)).map fun i : ℕ => (i : ℤ) - n

theorem integers_mem {x : ℤ} {n : ℕ} (hx : x.natAbs ≤ n) : x ∈ integers n := by
  exact List.mem_map.mpr ⟨(x+n).toNat,List.mem_range.mpr (by omega),by omega⟩

def points (l : List ℤ) (n : ℕ) : List ℤ :=
  (integers n).filter (fun x => decide (atInt x l ≠ 0))

theorem points_enough (l : List ℤ) (h : ofCoeffList l ≠ 0) :
    ∃ n, l.length ≤ (points l n).length := by
  obtain ⟨xs,hl,hn,hx⟩ := sample_points l h l.length
  let n := xs.toFinset.sup Int.natAbs
  have sub : xs.toFinset ⊆ (points l n).toFinset := by
    intro x hmem
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨integers_mem (Finset.le_sup (f := Int.natAbs) hmem),
       decide_eq_true (hx x (List.mem_toFinset.mp hmem))⟩)
  refine ⟨n,?_⟩
  rw [← hl, ← List.toFinset_card_of_nodup hn]
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

def nodes (l : List ℤ) (h : ofCoeffList l ≠ 0) :=
  (points l (Nat.find (points_enough l h))).take l.length

theorem nodes_spec (l : List ℤ) (h : ofCoeffList l ≠ 0) :
    (nodes l h).length = l.length ∧ (nodes l h).Nodup ∧ ∀ x ∈ nodes l h, atInt x l ≠ 0 := by
  unfold nodes
  refine ⟨by rw [List.length_take, min_eq_left (Nat.find_spec (points_enough l h))],?_,?_⟩
  · apply List.Nodup.sublist (List.take_sublist _ _)
    apply List.Nodup.filter
    exact List.nodup_range.map (show Function.Injective (fun i : ℕ => (i : ℤ) - _) by
      intro a b he; dsimp at he; omega)
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hx)).2

def denom (b : Code) := (b.map Rat.den).prod

def clear (b : Code) : List ℤ := b.map fun a => a.num * ((denom b / a.den : ℕ) : ℤ)

theorem clearing (b : Code) :
    (denom b : ℚ) ≠ 0 ∧
    (ofCoeffList (clear b)).map (Int.castRingHom ℚ) = C (denom b : ℚ) * ofCoeffList b := by
  constructor
  · apply Nat.cast_ne_zero.mpr
    simp [denom, List.prod_eq_zero_iff, Rat.den_ne_zero]
  rw [map_ofCoeffList,clear,List.map_map,← ofCoeffList_map_mul]
  apply congrArg ofCoeffList
  apply List.map_congr_left
  intro a ha
  have hd : a.den ∣ denom b := List.dvd_prod (List.mem_map_of_mem ha)
  have he := Nat.mul_div_cancel' hd
  simp only [Function.comp_apply,Int.coe_castRingHom,Int.cast_mul,
    Int.cast_natCast]
  rw [← Rat.mul_den_eq_num, mul_assoc, ← Nat.cast_mul, he, mul_comm]

theorem clearnz {b : Code} (h : ofCoeffList b ≠ 0) : ofCoeffList (clear b) ≠ 0 := by
  intro e
  have he := (clearing b).2
  rw [e,Polynomial.map_zero] at he
  exact (mul_ne_zero (C_ne_zero.mpr (clearing b).1) h) he.symm

theorem grid_factor {l xs : List ℤ} (hl : xs.length = l.length)
    (hn : xs.Nodup) (hx : ∀ x ∈ xs, atInt x l ≠ 0) {g : ℤ[X]}
    (hd : g ∣ ofCoeffList l) (nf : ofCoeffList l ≠ 0) :
    ∃ u ∈ interpolate xs.length (grid l xs), ofCoeffList u = g.map (Int.castRingHom ℚ) := by
  have inj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have ng := ne_zero_of_dvd_ne_zero nf hd
  have bound : (ofCoeffList l).natDegree < l.length := by
    by_contra! h
    apply leadingCoeff_ne_zero.mpr nf
    rw [← coeff_natDegree,coeff_ofCoeffList,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
    rfl
  apply interpolate_complete _ _ _ (by simp [grid])
  · rw [← natDegree_lt_iff_degree_lt (fun e => ng (Polynomial.map_injective _ inj
      (e.trans (Polynomial.map_zero _).symm))), natDegree_map_eq_of_injective inj,hl]
    exact lt_of_le_of_lt (natDegree_le_of_dvd hd nf) bound
  · rw [grid,List.map_map]
    exact hn.map (show Function.Injective (fun x : ℤ => (x : ℚ)) from Int.cast_injective)
  intro t ht
  obtain ⟨x,hx',rfl⟩ := List.mem_map.mp ht
  change eval (Int.castRingHom ℚ x) _ ∈ divisorsAt (atInt x l)
  rw [eval_map,eval₂_at_apply]
  apply divisorsAt_complete (hx x hx')
  obtain ⟨q,hq⟩ := hd
  rw [atInt_spec,hq,eval_mul]
  exact dvd_mul_right _ _

theorem integral_divisor {l : List ℤ} {B : ℚ[X]} (hi : Irreducible B)
    (hd : B ∣ (ofCoeffList l).map (Int.castRingHom ℚ)) :
    ∃ g : ℤ[X], g ∣ ofCoeffList l ∧ ∃ a : ℚ, a ≠ 0 ∧ g.map (Int.castRingHom ℚ) = C a * B := by
  obtain ⟨v,a,ha,eq⟩ := clear_denominators B
  rw [liftInt,← map_ofCoeffList] at eq
  let G := ofCoeffList v
  have nz : G.content ≠ 0 := by
    rw [Ne,content_eq_zero_iff]
    intro e
    exact (mul_ne_zero (C_ne_zero.mpr ha) hi.ne_zero)
      (eq.symm.trans (by change G.map _ = 0; rw [e,Polynomial.map_zero]))
  have e := congrArg (Polynomial.map (Int.castRingHom ℚ)) G.eq_C_content_mul_primPart
  rw [Polynomial.map_mul,map_C,Int.coe_castRingHom] at e
  have hn : (G.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr nz
  have hh : G.primPart.map (Int.castRingHom ℚ) = C ((G.content : ℚ)⁻¹ * a) * B := by
    rw [map_mul, mul_assoc, ← eq, show (ofCoeffList v).map _ = _ from e,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  have hu : ((G.content : ℚ)⁻¹ * a) ≠ 0 := mul_ne_zero (inv_ne_zero hn) ha
  refine ⟨G.primPart, ?_,_,hu,hh⟩
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ G.isPrimitive_primPart,hh]
  rw [mul_comm (C _) B]
  exact dvd_trans (associated_mul_unit_left B _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu))).dvd hd

theorem trim_end (u : Code) (nz : ofCoeffList u ≠ 0) :
    ∃ t : Code, ∃ a : ℚ, Fast.trim u = t ++ [a] ∧ a ≠ 0 := by
  induction u with
  | nil => simp at nz
  | cons a u ih =>
    by_cases he : Fast.trim u = []
    · have hz := Fast.trim_spec u
      rw [he,ofCoeffList_nil] at hz
      have ha : a ≠ 0 := by rintro rfl; simp [ofCoeffList_cons, ← hz] at nz
      exact ⟨[],a,by simp [Fast.trim,he,ha],ha⟩
    have nz' : ofCoeffList u ≠ 0 := by
      intro hu
      have z := (zero_spec u).mpr hu
      apply he
      clear nz ih he
      induction u with
      | nil => rfl
      | cons b u ih =>
        rw [List.all_cons, Bool.and_eq_true,decide_eq_true_eq] at z
        simp [Fast.trim,z.1,ih ((zero_spec _).mp z.2) z.2]
    obtain ⟨t,c,ht,hc⟩ := ih nz'
    exact ⟨a :: t,c,by simp [Fast.trim,ht],hc⟩

theorem scaled (t : Code) {a : ℚ} (ha : a ≠ 0) :
    ofCoeffList (t ++ [a]) = C a * ofCoeffList (monicCode (t.map (a⁻¹ * ·))) := by
  rw [← ofCoeffList_map_mul,monicCode,List.map_append,List.map_map]
  simp [Function.comp_def,ha]

def block (c : ℚ) (xs : List ℤ) (u : Code) : Exclusion :=
  let t := Fast.trim u
  let a := t.getLast?.getD 0
  (c,t.dropLast.map (a⁻¹ * ·),t.map Rat.num,a,xs)

def factors (d : ℕ) (c : ℚ) (b : Code) : List Exclusion :=
  if b.length ≤ d+1 then [] else
  if h : equalCode b [] = true then [] else
    let l := clear b
    let xs := nodes l (clearnz (by simpa only [equalCode_spec,ofCoeffList_nil] using h))
    let pool := interpolate xs.length (grid l xs)
    let ds := pool.filter (fun u => integralCode u &&
      pool.any (fun v => equalCode (liftInt l) (times u v)))
    (ds.map (block c xs)).filter (excludes d)

theorem nums {u : Code} {g : ℤ[X]} (h : ofCoeffList u = g.map (Int.castRingHom ℚ)) :
    ofCoeffList (u.map Rat.num) = g := by
  ext i
  have e := congrArg (fun f : ℚ[X] => f.coeff i) h
  simp only [coeff_ofCoeffList,coeff_map,Int.coe_castRingHom] at e
  rw [coeff_ofCoeffList,← Rat.num_intCast (g.coeff i),← e]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases u[i]? <;> rfl

theorem certify {v : Code} {l xs : List ℤ} {a : ℚ}
    (ha : a ≠ 0) (hn : xs.Nodup) (hl : l.length ≤ xs.length + 1)
    (hx : ∀ x ∈ xs, atInt x l ≠ 0) (e : ofCoeffList (liftInt l) = C a * ofCoeffList v)
    (hi : Irreducible (ofCoeffList (liftInt l))) : kronecker v (l,a,xs) = true := by
  simp only [kronecker, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    equalCode_spec, positiveDegree_spec, times_spec, Bool.not_eq_true', ← Bool.not_eq_true]
  refine ⟨⟨⟨⟨⟨ha,hn,hl⟩, by simpa [ofCoeffList_cons] using e⟩,
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)⟩,hx⟩, ?_⟩
  intro u hu w hw he
  rcases hi.isUnit_or_isUnit he with h|h
  · exact ((positiveDegree_spec u).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hu).2).1).ne'
      (natDegree_eq_zero_of_isUnit h)
  · exact ((positiveDegree_spec w).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hw).2).1).ne'
      (natDegree_eq_zero_of_isUnit h)

theorem block_complete {l xs : List ℤ} (c : ℚ) (hn : xs.Nodup)
    (hl : xs.length = l.length) (hx : ∀ x ∈ xs, atInt x l ≠ 0)
    (nf : ofCoeffList l ≠ 0) {u : Code} {g : ℤ[X]} (hd : g ∣ ofCoeffList l)
    (hu : ofCoeffList u = g.map (Int.castRingHom ℚ))
    {B : ℚ[X]} (hi : Irreducible B) (mon : B.Monic) {a : ℚ} (ha : a ≠ 0)
    (he : g.map (Int.castRingHom ℚ) = C a * B) {d : ℕ} (deg : d < B.natDegree) :
    excludes d (block c xs u) = true ∧
    ofCoeffList (monicCode (block c xs u).2.1) = B := by
  have hir : Irreducible (ofCoeffList u) := by rw [hu,he,scalar_irred _ ha]; exact hi
  obtain ⟨t,s,ht,hs⟩ := trim_end u hir.ne_zero
  let v := t.map (s⁻¹ * ·)
  have e : ofCoeffList u = C s * ofCoeffList (monicCode v) := by
    rw [← Fast.trim_spec,ht,scaled _ hs]
  have hns := nums ((Fast.trim_spec u).trans hu)
  rw [ht] at hns
  have hlead : s = a := by
    have h := congrArg leadingCoeff (e.symm.trans (hu.trans he))
    simpa only [leadingCoeff_mul,leadingCoeff_C,mon.leadingCoeff,
      show (ofCoeffList (monicCode v)).leadingCoeff = 1 from (monic_list v).1.leadingCoeff,
      mul_one] using h
  have eq : ofCoeffList (monicCode v) = B := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hs)
    rw [← e,hu,he,hlead]
  have len : v.length = B.natDegree := by rw [← eq,monicCode,(monic_list v).2]
  have hbound : B.natDegree < l.length := by
    have hdeg := natDegree_le_of_dvd hd nf
    have hlt : (ofCoeffList l).natDegree < l.length := by
      by_contra! h
      apply leadingCoeff_ne_zero.mpr nf
      rw [← coeff_natDegree,coeff_ofCoeffList,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
      rfl
    rw [← natDegree_map_eq_of_injective
      (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) g,
      he, natDegree_C_mul ha] at hdeg
    exact lt_of_le_of_lt hdeg hlt
  have be : block c xs u = (c,v,(t ++ [s]).map Rat.num,s,xs) := by
    simp [block,ht,v]
  rw [be]
  refine ⟨?_,eq⟩
  have hu' : ofCoeffList (liftInt ((t ++ [s]).map Rat.num)) = ofCoeffList u := by
    rw [liftInt,← map_ofCoeffList,hns,hu]
  have len' : t.length = v.length := by simp [v]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (show d < v.length by omega),certify hs hn ?_ ?_ (hu'.trans e) (hu'.symm ▸ hir)⟩
  · simp only [List.length_map,List.length_append,List.length_cons,List.length_nil]; omega
  intro x hxx
  rw [atInt_spec,hns]
  intro zero
  obtain ⟨r,hr⟩ := hd
  apply hx x hxx
  rw [atInt_spec,hr,eval_mul,zero,zero_mul]

theorem factors_complete {b : Code} (nb : ofCoeffList b ≠ 0) {B : ℚ[X]}
    (hi : Irreducible B) (mon : B.Monic) (hdvd : B ∣ ofCoeffList b)
    {d : ℕ} (deg : d < B.natDegree) (c : ℚ) :
    ∃ x ∈ factors d c b, x.1 = c ∧ ofCoeffList (monicCode x.2.1) = B := by
  unfold factors
  split
  · rename_i h
    have le := natDegree_le_of_dvd hdvd nb
    exact (leadingCoeff_ne_zero.mpr nb (coeff_natDegree.symm.trans
      (Fast.coeff_high b (by omega)))).elim
  split
  · rename_i h
    simp [equalCode_spec,nb] at h
  have nf := clearnz nb
  obtain ⟨hl,hn,hx⟩ := nodes_spec _ nf
  have hd : B ∣ (ofCoeffList (clear b)).map (Int.castRingHom ℚ) := by
    rw [(clearing b).2]
    exact dvd_mul_of_dvd_right hdvd _
  obtain ⟨g,hg,a,ha,he⟩ := integral_divisor hi hd
  obtain ⟨u,hu,eq⟩ := grid_factor hl hn hx hg nf
  obtain ⟨ok,hB⟩ := block_complete c hn hl hx nf hg eq hi mon ha he deg
  obtain ⟨k,hk⟩ := hg
  obtain ⟨v,hv,ev⟩ := grid_factor hl hn hx (show k ∣ ofCoeffList (clear b) by
    rw [hk]; exact dvd_mul_left _ _) nf
  refine ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u,List.mem_filter.mpr
    ⟨hu,Bool.and_eq_true_iff.mpr ⟨integral_lift eq,List.any_eq_true.mpr ⟨v,hv,?_⟩⟩⟩,rfl⟩,ok⟩,rfl,hB⟩
  rw [equalCode_spec,liftInt,← map_ofCoeffList,hk,Polynomial.map_mul,times_spec,eq,ev]

theorem factors_ok {d : ℕ} {c : ℚ} {b : Code} {x : Exclusion} (h : x ∈ factors d c b) :
    excludes d x = true := by
  unfold factors at h
  split at h
  · contradiction
  split at h
  · contradiction
  exact (List.mem_filter.mp h).2

end AEC.RootCert.Adaptive

#print axioms AEC.RootCert.Adaptive.integers
#print axioms AEC.RootCert.Adaptive.integers_mem
#print axioms AEC.RootCert.Adaptive.points
#print axioms AEC.RootCert.Adaptive.points_enough
#print axioms AEC.RootCert.Adaptive.nodes
#print axioms AEC.RootCert.Adaptive.nodes_spec
#print axioms AEC.RootCert.Adaptive.denom
#print axioms AEC.RootCert.Adaptive.clear
#print axioms AEC.RootCert.Adaptive.clearing
#print axioms AEC.RootCert.Adaptive.clearnz
#print axioms AEC.RootCert.Adaptive.grid_factor
#print axioms AEC.RootCert.Adaptive.integral_divisor
#print axioms AEC.RootCert.Adaptive.trim_end
#print axioms AEC.RootCert.Adaptive.scaled
#print axioms AEC.RootCert.Adaptive.block
#print axioms AEC.RootCert.Adaptive.factors
#print axioms AEC.RootCert.Adaptive.nums
#print axioms AEC.RootCert.Adaptive.certify
#print axioms AEC.RootCert.Adaptive.block_complete
#print axioms AEC.RootCert.Adaptive.factors_complete
#print axioms AEC.RootCert.Adaptive.factors_ok
