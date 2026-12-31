import GeometricComparison

/-! Finite null homotopies can always be chosen compatibly through any
specified finite stage. The infinite extension is a different assertion. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring.Fillings
open Wild Traversal unitInterval
abbrev Square := I × I
abbrev Disk := C(Square,Space)

def front (n : ℕ) := truncate (Finset.range n)

theorem front_apply (n : ℕ) (x : Space) (i : ℕ) :
    (front n x).val i = if i < n then x.val i else 0 := by
  change (if i ∈ Finset.range n then x.val i else 0) = _
  simp

theorem front_front {n m : ℕ} (h : n ≤ m) (x : Space) :
    front n (front m x) = front n x := by
  apply Subtype.ext; funext i
  simp only [front_apply]
  by_cases k : i < n
  · simp [k,k.trans_le h]
  · simp [k]

structure Fills (p : Loop) (n : ℕ) (D : Disk) : Prop where
  start : ∀ t, D (0,t) = front n (p t)
  finish : ∀ t, D (1,t) = origin
  left : ∀ u, D (u,0) = origin
  right : ∀ u, D (u,1) = origin
  supported : ∀ z, front n (D z) = D z

def Compatible (D : ℕ → Disk) (m n : ℕ) :=
  ∀ z, front m (D n z) = D m z

theorem project (p : Loop) (D : Disk) (n : ℕ)
    (start : ∀ t, front n (D (0,t)) = front n (p t))
    (finish : ∀ t, D (1,t) = origin)
    (left : ∀ u, D (u,0) = origin) (right : ∀ u, D (u,1) = origin) :
    Fills p n ((front n).comp D) :=
  ⟨start,fun t => by rw [ContinuousMap.comp_apply,finish]; exact truncate_zero _,
    fun u => by rw [ContinuousMap.comp_apply,left]; exact truncate_zero _,
    fun u => by rw [ContinuousMap.comp_apply,right]; exact truncate_zero _,
    fun z => front_front le_rfl _⟩

theorem finite_fill (p : Loop) (n : ℕ)
    (h : retract (Finset.range n) (based p) = 1) : ∃ D, Fills p n D := by
  let q := (p.map (front n).continuous).cast (truncate_zero _).symm (truncate_zero _).symm
  have eq : based q = based (Path.refl origin) := h
  obtain ⟨H⟩ := (Path.Homotopic.Quotient.eq (p := q) (q := Path.refl origin)).mp eq
  exact ⟨_,project p ⟨H,H.continuous⟩ n
    (fun t => (congrArg (front n) (H.map_zero_left t)).trans (front_front le_rfl (p t)))
    H.map_one_left H.source H.target⟩

theorem finite_compatibility (p : Loop) (h : readLoop (based p) = 1) (N : ℕ) :
    ∃ D : ℕ → Disk, (∀ n ≤ N, Fills p n (D n)) ∧
      ∀ m n, m ≤ n → n ≤ N → Compatible D m n := by
  obtain ⟨d,hd⟩ := finite_fill p N ((invisible _).mp h _)
  refine ⟨fun n => (front n).comp d,fun n hn => ?_,fun m n hmn _ z => front_front hmn _⟩
  exact project p d n (fun t => by rw [hd.start,front_front hn]) hd.finish hd.left hd.right

theorem project_global (p : Loop) (h : based p = 1) :
    ∃ D : ℕ → Disk, (∀ n, Fills p n (D n)) ∧ ∀ m n, m ≤ n → Compatible D m n := by
  obtain ⟨H⟩ := (Path.Homotopic.Quotient.eq (p := p) (q := Path.refl origin)).mp h
  let d : Disk := ⟨H,H.continuous⟩
  exact ⟨fun n => (front n).comp d,fun n => project p d n
    (fun t => congrArg (front n) (H.map_zero_left t)) H.map_one_left H.source H.target,
    fun m n hmn z => front_front hmn _⟩

end AEC.Earring.Fillings

#print axioms AEC.Earring.Fillings.Square
#print axioms AEC.Earring.Fillings.Disk
#print axioms AEC.Earring.Fillings.front
#print axioms AEC.Earring.Fillings.front_apply
#print axioms AEC.Earring.Fillings.front_front
#print axioms AEC.Earring.Fillings.Fills
#print axioms AEC.Earring.Fillings.Compatible
#print axioms AEC.Earring.Fillings.project
#print axioms AEC.Earring.Fillings.finite_fill
#print axioms AEC.Earring.Fillings.finite_compatibility
#print axioms AEC.Earring.Fillings.project_global
