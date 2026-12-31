import Winding

/-! A continuum orbit in the abelianization of the countable word group. -/
set_option warningAsError true
namespace AEC.Wild
open Cardinal MulAction Information

def small : AddSubgroup Table where
  carrier := {a | (Set.range a).Finite}
  zero_mem' := by
    change (Set.range (fun _ : ℕ => (0 : ℕ → Bit))).Finite
    exact (Set.finite_singleton 0).subset fun _ ⟨_, h⟩ => h ▸ rfl
  add_mem' := by
    intro a b ha hb
    exact (Set.Finite.image2 (· + ·) ha hb).subset fun _ ⟨i, hi⟩ =>
      ⟨a i, ⟨i,rfl⟩, b i, ⟨i,rfl⟩, hi⟩
  neg_mem' := by
    intro a ha
    exact (Set.Finite.image (fun x => -x) ha).subset fun _ ⟨i, hi⟩ => ⟨a i, ⟨i,rfl⟩, hi⟩

/-- The mixed term has at most two distinct rows, including on the diagonal. -/
theorem cross (u v : loops) : matrix (u*v) - (matrix u + matrix v) ∈ small := by
  let row (b : Bit) (j : ℕ) := b * ((wind j v).toAdd : Bit)
  apply (Set.finite_range row).subset
  rintro _ ⟨i,rfl⟩
  refine ⟨((wind i u).toAdd : Bit), ?_⟩
  funext j
  have e : total (u*v) i j = total u i j * total v i j := map_mul (scan i j) _ _
  simp only [row, Pi.sub_apply, Pi.add_apply, matrix, e]
  change _ = (((total u i j).z + (total v i j).z +
    (total u i j).x * (total v i j).y : ℤ) : Bit) - _
  rw [total_x, total_y, Int.cast_add, Int.cast_add, Int.cast_mul, add_sub_cancel_left]

def comparison : loops →* Multiplicative (Table ⧸ small) where
  toFun w := Multiplicative.ofAdd (matrix w : Table ⧸ small)
  map_one' := by
    have h : matrix 1 = 0 := by
      funext i j
      have e : total 1 i j = 1 := map_one (scan i j)
      rw [matrix, e]
      exact Int.cast_zero
    rw [h]
    exact congrArg Multiplicative.ofAdd (map_zero (QuotientAddGroup.mk' small))
  map_mul' u v := congrArg Multiplicative.ofAdd
    (QuotientAddGroup.eq_iff_sub_mem.mpr (cross u v))

theorem finite_rows (u v : loops)
    (h : Group.Abelianization.of u = Group.Abelianization.of v) :
    (Set.range (matrix u - matrix v)).Finite := by
  have e := congrArg (Group.Abelianization.lift comparison) h
  rw [Group.Abelianization.lift_apply_of, Group.Abelianization.lift_apply_of] at e
  exact (QuotientAddGroup.eq_iff_sub_mem (N := small)
    (x := matrix u) (y := matrix v)).mp (congrArg Multiplicative.toAdd e)

theorem natural_scan (g : Perm) (w : loops) (i j : ℕ) :
    total (relabel g w) i j = total w (g.symm i) (g.symm j) := by
  have e : (scan i j).comp (FreeGroup.map g) = scan (g.symm i) (g.symm j) := by
    apply FreeGroup.ext_hom
    intro k
    have e : FreeGroup.map g (FreeGroup.of k) = FreeGroup.of (g k) := rfl
    simp [e, scan, delta, Equiv.symm_apply_eq]
  unfold total
  change scan i j (FreeGroup.map g (w.val (({i,j} : Alphabet).map g.symm.toEmbedding))) = _
  rw [← MonoidHom.comp_apply, e, Finset.map_insert, Finset.map_singleton]
  rfl

theorem natural_winding (g : Perm) (x : Homology) (i : ℕ) :
    (winding i (g • x)).toAdd = (winding (g.symm i) x).toAdd := by
  obtain ⟨w, rfl⟩ := Group.Abelianization.surjective_of loops x
  change (wind i (relabel g w)).toAdd = (wind (g.symm i) w).toAdd
  rw [← total_x _ _ i, natural_scan, total_x]

instance liftAction : MulAction Perm Lift where
  smul g x := ⟨g • x.val, fun i => (natural_winding g x.val i).trans (x.property _)⟩
  one_smul x := Subtype.ext (one_smul Perm x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

theorem perm_bound : #Perm ≤ 𝔠 := by
  have hi : Function.Injective (fun g : Perm => (g : ℕ → ℕ)) :=
    fun _ _ e => Equiv.Perm.ext (congrFun e)
  apply (mk_le_of_injective hi).trans
  simp [aleph0_power_aleph0]

theorem orbit_size (x : Lift) : #(orbit Perm x) = 𝔠 := by
  apply le_antisymm
  · exact (mk_range_le (f := fun g : Perm => g • x)).trans perm_bound
  obtain ⟨w, hw⟩ := Group.Abelianization.surjective_of loops x.val
  have h1 : ∀ i, (wind i w).toAdd = 1 := by
    intro i
    change (winding i (Group.Abelianization.of w)).toAdd = 1
    rw [hw]
    exact x.property i
  obtain ⟨g, hg⟩ := separated (matrix w) (orientation w h1)
  let f (s : ℕ → Bool) : orbit Perm x := ⟨(g s).symm • x, _, rfl⟩
  have hi : Function.Injective f := by
    intro s t h
    have e : (g s).symm • x.val = (g t).symm • x.val :=
      congrArg (fun y : orbit Perm x => y.val.val) h
    rw [← hw] at e
    have er (p : Perm) : matrix (relabel p.symm w) = readAt (matrix w) p := by
      funext i j
      simp only [matrix, readAt, natural_scan, Equiv.symm_symm]
    have smallDiff := finite_rows (relabel (g s).symm w) (relabel (g t).symm w) e
    rw [er, er] at smallDiff
    exact hg s t smallDiff
  simpa [mk_arrow, two_power_aleph0] using mk_le_of_injective hi

theorem exact_cost : minimum Perm Lift = 𝔠 := by
  obtain ⟨x, h⟩ := attained Perm Lift
  exact h.symm.trans (orbit_size x)

theorem countable_impossible : ¬ Fits Perm Lift ℵ₀ := by
  rw [threshold, exact_cost]
  exact aleph0_lt_continuum.not_ge

/-- Any equivariant presentation providing a lift inherits the obstruction. -/
theorem transfer {X : Type} [MulAction Perm X] (f : X → Lift)
    (hf : ∀ (g : Perm) x, f (g • x) = g • f x) {κ} (h : Fits Perm X κ) : 𝔠 ≤ κ := by
  have t := project Perm X f hf h
  rwa [threshold, exact_cost] at t

/-- Transport across a comparison with a different presentation of the
all-ones fiber. Topological applications must supply that comparison. -/
theorem presentation {Y : Type} [MulAction Perm Y] (e : Y ≃ Lift)
    (he : ∀ (g : Perm) y, e (g • y) = g • e y) (κ : Cardinal.{0}) :
    Fits Perm Y κ ↔ 𝔠 ≤ κ := by
  refine ⟨transfer e he, fun h => ?_⟩
  have hs (g : Perm) (x : Lift) : e.symm (g • x) = g • e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  exact project Perm Lift e.symm hs ((threshold _ _ _).mpr (exact_cost.le.trans h))

end AEC.Wild

#print axioms AEC.Wild.small
#print axioms AEC.Wild.cross
#print axioms AEC.Wild.comparison
#print axioms AEC.Wild.finite_rows
#print axioms AEC.Wild.natural_scan
#print axioms AEC.Wild.natural_winding
#print axioms AEC.Wild.liftAction
#print axioms AEC.Wild.perm_bound
#print axioms AEC.Wild.orbit_size
#print axioms AEC.Wild.exact_cost
#print axioms AEC.Wild.countable_impossible
#print axioms AEC.Wild.transfer
#print axioms AEC.Wild.presentation
