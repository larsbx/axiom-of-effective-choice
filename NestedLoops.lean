import GeometricWinding

/-! A countable nested concatenation built by coordinatewise stabilization. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring
open unitInterval
def Silent (i : ℕ) (p : Loop) := ∀ t, (p t).val i = 0

def Agrees (i : ℕ) (p q : Loop) := ∀ t, (p t).val i = (q t).val i

theorem trans_agrees {i : ℕ} {a b c d : Loop} (h : Agrees i a b) (k : Agrees i c d) :
    Agrees i (a.trans c) (b.trans d) := by
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · apply h
  · apply k

theorem trans_silent {i : ℕ} {a b : Loop} (h : Silent i a) (k : Silent i b) :
    Silent i (a.trans b) := by
  intro t
  rw [Path.trans_apply]
  split
  · apply h
  · apply k

def copies (p : Loop) : ℕ → Loop
  | 0 => Path.refl origin
  | n+1 => p.trans (copies p n)

theorem copies_agree {i : ℕ} {p q : Loop} (h : Agrees i p q) (n : ℕ) :
    Agrees i (copies p n) (copies q n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact trans_agrees h ih

theorem copies_silent {i : ℕ} {p : Loop} (h : Silent i p) (n : ℕ) :
    Silent i (copies p n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact trans_silent h ih

theorem copies_trace (p : Loop) (n : ℕ) : trace (copies p n) = n • trace p := by
  induction n with
  | zero => rw [copies,trace_zero,zero_smul]
  | succ n ih => rw [copies,trace_mul,ih,add_comm,succ_nsmul]

variable (p : ℕ → Loop) (q : ℕ → ℕ)

def approxLoop (n : ℕ) : ℕ → Loop
  | 0 => Path.refl origin
  | d+1 => (p n).trans (copies (approxLoop (n+1) d) (q n))

def Shrinks := ∀ n i, i < n → Silent i (p n)

theorem quiet (hp : Shrinks p) (i n : ℕ) (h : i < n) (d : ℕ) :
    Silent i (approxLoop p q n d) := by
  induction d generalizing n with
  | zero => exact fun _ => rfl
  | succ d ih => exact trans_silent (hp n i h) (copies_silent (ih (n+1) (by omega)) _)

theorem stabilize (hp : Shrinks p) (i n d e : ℕ) (h : i < n+d) (k : i < n+e) :
    Agrees i (approxLoop p q n d) (approxLoop p q n e) := by
  induction d generalizing n e with
  | zero => exact fun t => (quiet p q hp i n h e t).symm
  | succ d ih =>
    cases e with
    | zero => exact quiet p q hp i n k _
    | succ e =>
      exact trans_agrees (fun _ => rfl) (copies_agree (ih (n+1) e (by omega) (by omega)) _)

def limitCoord (n : ℕ) (t : I) (i : ℕ) := (approxLoop p q n (i+1) t).val i

theorem valid (hp : Shrinks p) (n : ℕ) (t : I) :
    ∃ i, ∀ j, j ≠ i → limitCoord p q n t j = 0 := by
  by_cases h : ∀ i, limitCoord p q n t i = 0
  · exact ⟨0,fun j _ => h j⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun j hj => ?_⟩
  let d := i+j+1
  have a := stabilize p q hp i n (i+1) d (by omega) (by unfold d; omega) t
  have b := stabilize p q hp j n (j+1) d (by omega) (by unfold d; omega) t
  obtain ⟨l,hl⟩ := (approxLoop p q n d t).property
  have e : i = l := by
    by_contra ne
    exact hi (a.trans (hl i ne))
  exact b.trans (hl j (e ▸ hj))

def infiniteLoop (hp : Shrinks p) (n : ℕ) : Loop where
  toFun t := ⟨limitCoord p q n t, valid p q hp n t⟩
  source' := by
    apply Subtype.ext; funext i
    change (approxLoop p q n (i+1) 0).val i = _
    rw [Path.source]
  target' := by
    apply Subtype.ext; funext i
    change (approxLoop p q n (i+1) 1).val i = _
    rw [Path.target]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (coord i).continuous.comp (approxLoop p q n (i+1)).continuous

theorem limit_quiet (hp : Shrinks p) : Shrinks (infiniteLoop p q hp) :=
  fun n i h => quiet p q hp i n h (i+1)

theorem limit_eq (hp : Shrinks p) (n : ℕ) :
    infiniteLoop p q hp n = (p n).trans (copies (infiniteLoop p q hp (n+1)) (q n)) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  funext i
  have a := stabilize p q hp i n (i+1) (i+1+1) (by omega) (by omega) t
  exact a.trans (trans_agrees (a := p n) (b := p n) (i := i) (fun _ => rfl)
    (copies_agree (p := approxLoop p q (n+1) (i+1)) (q := infiniteLoop p q hp (n+1))
      (fun _ => rfl) (q n)) t)

theorem limit_trace (hp : Shrinks p) (n : ℕ) :
    trace (infiniteLoop p q hp n) = trace (p n) + q n • trace (infiniteLoop p q hp (n+1)) := by
  rw [limit_eq p q hp n,trace_mul,copies_trace]

end AEC.Earring

#print axioms AEC.Earring.Silent
#print axioms AEC.Earring.Agrees
#print axioms AEC.Earring.trans_agrees
#print axioms AEC.Earring.trans_silent
#print axioms AEC.Earring.copies
#print axioms AEC.Earring.copies_agree
#print axioms AEC.Earring.copies_silent
#print axioms AEC.Earring.copies_trace
#print axioms AEC.Earring.approxLoop
#print axioms AEC.Earring.Shrinks
#print axioms AEC.Earring.quiet
#print axioms AEC.Earring.stabilize
#print axioms AEC.Earring.limitCoord
#print axioms AEC.Earring.valid
#print axioms AEC.Earring.infiniteLoop
#print axioms AEC.Earring.limit_quiet
#print axioms AEC.Earring.limit_eq
#print axioms AEC.Earring.limit_trace
