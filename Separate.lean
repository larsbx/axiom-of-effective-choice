import AdaptiveGenerate

set_option warningAsError true

namespace AEC.RootCert.Radix
open Polynomial ComplexCase

variable {z : ℂ} {low : Code} {p : Equation}

theorem conjugate {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : aeval y (minpoly ℚ x) = 0) :
    ∃ e : ℂ ≃+* ℂ, e x = y := by
  let L := algebraicClosure ℚ ℂ
  have ay : IsAlgebraic ℚ y := ⟨_,minpoly.ne_zero hx.isIntegral,hy⟩
  let a : L := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
  let b : L := ⟨y,mem_algebraicClosure_iff.mpr ay⟩
  have eq (u : L) : minpoly ℚ u = minpoly ℚ (u : ℂ) :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ L ℂ)
      (IsScalarTower.toAlgHom ℚ L ℂ).injective u).symm
  have he : minpoly ℚ b = minpoly ℚ a := (eq b).trans ((minpoly.eq_of_root hx hy).trans (eq a).symm)
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic a)
    (x := b) (by rw [← he,minpoly.aeval])
  obtain ⟨e,h⟩ := exists_extension (E := ℂ) σ.toRingEquiv
  exact ⟨e, (h a).trans (congrArg (algebraMap L ℂ) hσ)⟩

def Separates (z : ℂ) (p : Equation) (c : ℚ) : Prop :=
  ∀ x y : ℂ, aeval x (equation z p) = 0 → aeval y (equation z p) = 0 →
    ∀ e : ℂ ≃+* ℂ, e (x + c*z) = y + c*z → e z = z ∧ e x = y

theorem separating (hz : IsAlgebraic ℚ z) (hp : equation z p ≠ 0) :
    ∃ n : ℕ, Separates z p n := by
  let s := ((equation z p).map (algebraMap (GeneratedField z) ℂ)).roots.toFinset
  have root : ∀ x : ℂ, aeval x (equation z p) = 0 → x ∈ s := by
    intro x h
    simpa [s,mem_roots,Polynomial.map_ne_zero hp,IsRoot.def,eval_map_algebraMap] using h
  have := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  have alg (x : ℂ) (h : aeval x (equation z p) = 0) : IsAlgebraic ℚ x :=
    (show IsAlgebraic (GeneratedField z) x from ⟨_,hp,h⟩).restrictScalars ℚ
  let conj := fun t : ℂ => ((minpoly ℚ t).map (algebraMap ℚ ℂ)).roots.toFinset
  let bad := ((s.biUnion conj) ×ˢ s ×ˢ conj z).image
    (fun a => (a.2.1 - a.1) / (a.2.2 - z))
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (n : ℂ) ∉ bad := by
    by_contra! h
    exact (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)))
      (bad.finite_toSet.subset (Set.range_subset_iff.mpr h))
  refine ⟨n,?_⟩
  intro x y hx hy e he
  rw [map_add,map_mul,map_ratCast] at he
  have ez : e z = z := by
    by_contra hne
    apply hn
    refine Finset.mem_image.mpr ⟨(e x,y,e z),Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
      ⟨x,root x hx,Multiset.mem_toFinset.mpr (conjugate_mem (alg x hx) e)⟩,
      Finset.mem_product.mpr ⟨root y hy,Multiset.mem_toFinset.mpr (conjugate_mem hz e)⟩⟩,?_⟩
    dsimp
    rw [div_eq_iff (sub_ne_zero.mpr hne)]
    push_cast at he
    linear_combination -he
  rw [ez] at he
  exact ⟨ez,add_right_cancel he⟩

theorem common {c : ℚ} (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (sep : Separates z p c)
    {B : ℚ[X]} (nb : B ≠ 0) (le : B.natDegree ≤ low.length)
    {w : ℂ} (root : aeval w (equation z p) = 0) (hb : aeval (w + c*z) B = 0) :
    w ∈ GeneratedField z ∧ Irreducible B ∧
    ∀ y : ℂ, aeval y (equation z p) = 0 → aeval (y+c*z) B = 0 → y = w := by
  let t := w + c*z
  have ht : IsAlgebraic ℚ t := ⟨B,nb,hb⟩
  have mz : z ∈ GeneratedField t := fixed_in_simple hz
    (fun e he => (sep w w root root e he).1)
  have mw : w ∈ GeneratedField t := by
    have m := IntermediateField.mem_adjoin_simple_self ℚ t
    have eq : w = t - c*z := by unfold t; ring
    rw [eq]
    exact (GeneratedField t).sub_mem m ((GeneratedField t).mul_mem (by simp) mz)
  have incl : GeneratedField z ≤ GeneratedField t := IntermediateField.adjoin_simple_le_iff.mpr mz
  have := IntermediateField.adjoin.finiteDimensional ht.isIntegral
  have hdeg : (minpoly ℚ z).natDegree ≤ (minpoly ℚ t).natDegree := by
    have h := IntermediateField.finrank_dvd_of_le_right incl
    unfold GeneratedField at h
    rw [IntermediateField.adjoin.finrank hz.isIntegral,IntermediateField.adjoin.finrank ht.isIntegral] at h
    exact Nat.le_of_dvd (minpoly.natDegree_pos ht.isIntegral) h
  have small : B.natDegree ≤ (minpoly ℚ z).natDegree := by
    rwa [← hm,monicCode,(monic_list _).2]
  have dvd : minpoly ℚ t ∣ B := minpoly.dvd ℚ t hb
  have assoc := associated_of_dvd_of_natDegree_le dvd nb (small.trans hdeg)
  have mem : w ∈ GeneratedField z := by
    by_contra out
    exact (strict_degree hz ht mz mw out).not_ge ((natDegree_le_of_dvd dvd nb).trans small)
  refine ⟨mem,assoc.irreducible_iff.mp (minpoly.irreducible ht.isIntegral),?_⟩
  intro y hy ey
  obtain ⟨e,he⟩ := conjugate ht (aeval_eq_zero_of_dvd_aeval_eq_zero assoc.symm.dvd ey)
  obtain ⟨ez,ew⟩ := sep w y root hy e he
  obtain ⟨r,hr⟩ := represent hz mem
  rw [← ew,← hr,val_map,ez]

set_option maxHeartbeats 800000 in
theorem shift_simple {c : ℚ} {u : Code} (hi : Irreducible (ofCoeffList u))
    {w : ℂ} (hw : aeval w (equation z (shiftBy c u)) = 0) :
    aeval w (derivative (equation z (shiftBy c u))) ≠ 0 := by
  let a := coeffAt z [0,c]
  let g := (ofCoeffList u).map (algebraMap ℚ (GeneratedField z))
  have eq : equation z (shiftBy c u) = g.comp (X + C a) := by
    apply equation_ext
    intro y
    rw [← ev_spec,shiftBy_spec,aeval_comp]
    simp [g,a,coeffAt,val,ofCoeffList_cons,aeval_map_algebraMap]
  rw [eq,aeval_comp] at hw
  rw [eq,derivative_comp]
  simp only [derivative_add,derivative_X,derivative_C,add_zero,one_mul,aeval_comp]
  have h : g.Separable := hi.separable.map
  exact h.aeval_derivative_ne_zero hw

set_option maxHeartbeats 800000 in
theorem linear_span {c : ℚ} (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (sep : Separates z p c)
    {u : Code} (nb : ofCoeffList u ≠ 0) (le : (ofCoeffList u).natDegree ≤ low.length) :
    ∃ (r : Code) (a b : (GeneratedField z)[X]),
      X = C (coeffAt z r) + equation z p * a + equation z (shiftBy c u) * b := by
  let f := equation z p
  let g := equation z (shiftBy c u)
  by_cases cop : IsCoprime f g
  · obtain ⟨a,b,h⟩ := cop
    refine ⟨[],a*X,b*X,?_⟩
    have e : coeffAt z [] = 0 := by ext; simp [coeffAt,val]
    rw [e,map_zero,zero_add]
    change X = f*(a*X) + g*(b*X)
    linear_combination -X*h
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (GeneratedField z) ℂ] at cop
  push Not at cop
  obtain ⟨w,hw,ew⟩ := cop
  have e (y : ℂ) : aeval y g = aeval (y+c*z) (ofCoeffList u) := by
    rw [← ev_spec,shiftBy_spec]
  obtain ⟨mem,hi,unique⟩ := common hz hm sep nb le hw ((e w).symm.trans ew)
  obtain ⟨r,hr⟩ := represent hz mem
  let l := X - C (coeffAt z r)
  have el : aeval w l = 0 := by rw [map_sub,aeval_X,aeval_C]; exact sub_eq_zero.mpr hr.symm
  have dv : l ∣ g := by
    apply dvd_iff_isRoot.mpr
    apply (algebraMap (GeneratedField z) ℂ).injective
    rw [map_zero,← eval₂_at_apply,← aeval_def]
    exact (show aeval (val z r) g = 0 by rw [hr]; exact ew)
  obtain ⟨q,hq⟩ := dv
  have cop' : IsCoprime f q := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (GeneratedField z) ℂ]
    intro y
    by_contra! h
    have hy := unique y h.1 (by rw [← e,hq,map_mul,h.2,mul_zero])
    subst y
    have ne : aeval w (derivative g) ≠ 0 := shift_simple hi ew
    apply ne
    rw [hq,derivative_mul,map_add,map_mul,map_mul,el,h.2,mul_zero,zero_mul,add_zero]
  obtain ⟨a,b,h⟩ := cop'
  refine ⟨r,a*l,b,?_⟩
  change X = C (coeffAt z r) + f * (a*l) + g*b
  rw [hq]
  unfold l at *
  linear_combination -(X - C (coeffAt z r))*h

end AEC.RootCert.Radix

#print axioms AEC.RootCert.Radix.conjugate
#print axioms AEC.RootCert.Radix.Separates
#print axioms AEC.RootCert.Radix.separating
#print axioms AEC.RootCert.Radix.common
#print axioms AEC.RootCert.Radix.shift_simple
#print axioms AEC.RootCert.Radix.linear_span
