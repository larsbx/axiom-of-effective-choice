import GridFree

set_option warningAsError true

namespace AEC.RootCert.Radix
open Polynomial ComplexCase

/-- The mean of the roots of a monic polynomial, including multiplicity. -/
def centroid (f : Equation) : Code :=
  (f.getD (f.length-2) []).map (fun a => -a / (f.length-1 : ℕ))

/-- Try one relation on the squarefree quotient. Its coefficients need
    not be trusted. Only a full checked divisibility identity can exclude. -/
def obstruction (low : Code) (p f : Equation) : Option CoverProof := do
  let m := monicCode low
  guard (1 < f.length)
  let a := Fast.kgcd m f (Fast.derivative f)
  let g := (Fast.kdiv m f a).1
  guard (1 < g.length ∧ g.length ≤ f.length)
  let b ← Fast.relation m g 0
  guard (1 < b.length ∧ b.length ≤ low.length * (g.length-1) + 1)
  let l := b.dropLast.map Rat.num
  let block ← ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).findSome? fun q =>
    let t : Block := ⟨q,l,[]⟩
    if blockOK low.length t then some t else none
  let bs := List.replicate ((f.length-1) / (g.length-1)) block
  let v := emul (linears []) (blocks bs)
  let q := (Fast.kdiv m v (Fast.normalize m p)).1
  let r := (eadd v (eneg (emul p q))).map fun x => Fast.trim (Fast.byMonic low x).1
  return ⟨bs,q,r⟩

def probe (low : Code) (p : Equation) (r : Code) : Option ProofCode :=
  let c := Fast.localProof low p r
  if check (monicCode low) p c then some c else none

def offsets (n : ℕ) : List Code :=
  (Adaptive.integers n).map fun a : ℤ => [a,1]

/-- A successful result is either a local certificate or a complete exclusion. -/
def direct (low : Code) (p : Equation) : Option (ProofCode ⊕ CoverProof) :=
  let m := monicCode low
  let f := Fast.makeMonic m (Fast.normalize m p)
  let quick := centroid f :: Fast.probes low p
  ((quick.findSome? (probe low p)).map Sum.inl) <|>
    (((obstruction low p f).filter (verifyCover low p [])).map Sum.inr) <|>
    (((offsets p.length).findSome? (probe low p)).map Sum.inl)

theorem probe_ok {low : Code} {p : Equation} {r : Code} {c : ProofCode}
    (h : probe low p r = some c) : check (monicCode low) p c = true := by
  unfold probe at h
  dsimp only at h
  split at h
  · cases h; assumption
  contradiction

def validDirect (low : Code) (p : Equation) : ProofCode ⊕ CoverProof → Bool
  | .inl c => check (monicCode low) p c
  | .inr g => verifyCover low p [] g

theorem direct_ok {low : Code} {p : Equation} {e : ProofCode ⊕ CoverProof}
    (h : direct low p = some e) : validDirect low p e = true := by
  have ok (l : List Code) {a : ProofCode ⊕ CoverProof}
      (h : (l.findSome? (probe low p)).map Sum.inl = some a) : validDirect low p a = true := by
    obtain ⟨_,h',rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_,_,hp⟩ := List.exists_of_findSome?_eq_some h'
    exact probe_ok hp
  unfold direct at h
  dsimp only at h
  simp only [Option.orElse_eq_some] at h
  rcases h with h|⟨_,h|⟨_,h⟩⟩
  · exact ok _ h
  · obtain ⟨_,h',rfl⟩ := Option.map_eq_some_iff.mp h
    exact (Option.filter_eq_some_iff.mp h').2
  exact ok _ h

variable {z : ℂ} {low : Code} {p : Equation}

theorem nonzero_of_miss (h : Valid low) (miss : probe low p [] = none) :
    NonzeroInput low p := by
  obtain ⟨z,hz,hm⟩ := h
  refine ⟨z,hz,hm,?_⟩
  intro zero
  have hd : minpoly ℚ z ∣ ofCoeffList (substCode [] p) := by
    apply minpoly.dvd
    rw [subst_spec,zero,map_zero]
  obtain ⟨q,hq⟩ := hd
  have ok := (Fast.local_complete low p []).mpr ⟨q.coeffList.reverse,(check_spec _ _ _).mpr
    (by simpa only [hm,ofCoeffList_reverse_coeffList] using hq)⟩
  simp [probe,ok] at miss

def select (low : Code) (p : Equation) (h : Valid low) : Option ProofCode :=
  match direct low p with
  | some (.inl c) => some c
  | some (.inr _) => none
  | none =>
    match miss : probe low p [] with
    | some c => some c
    | none => scan (monicCode low) p (generateCover low p (nonzero_of_miss h miss))

theorem select_sound (hm : ofCoeffList (monicCode low) = minpoly ℚ z)
    {h : Valid low} {c : ProofCode} (hit : select low p h = some c) :
    FixedRoot z p (val z c.1) := by
  unfold select at hit
  have localOk (hc : check (monicCode low) p c = true) : FixedRoot z p (val z c.1) :=
    ⟨sound (by rw [hm,minpoly.aeval]) hc,fun e hz => by rw [val_map,hz]⟩
  split at hit
  · cases hit; exact localOk (direct_ok (by assumption : direct low p = some (.inl c)))
  · contradiction
  split at hit
  · cases hit; exact localOk (probe_ok (r := []) (by assumption))
  exact scan_sound (by rw [hm,minpoly.aeval]) hit

theorem select_absent_iff (hz : IsAlgebraic ℚ z)
    (hm : ofCoeffList (monicCode low) = minpoly ℚ z) (p : Equation) (h : Valid low) :
    select low p h = none ↔ ¬ ∃ w, FixedRoot z p w := by
  constructor
  · intro miss
    unfold select at miss
    split at miss
    · contradiction
    · rename_i g he
      exact (covered_miss_iff hz hm (cert := g) (menu := []) (direct_ok he)).mp rfl
    split at miss
    · contradiction
    rename_i hp
    have nz : equation z p ≠ 0 := by
      intro zero
      have hd : minpoly ℚ z ∣ ofCoeffList (substCode [] p) := by
        apply minpoly.dvd
        rw [subst_spec,zero,map_zero]
      obtain ⟨q,hq⟩ := hd
      have ok := (Fast.local_complete low p []).mpr ⟨q.coeffList.reverse,(check_spec _ _ _).mpr
        (by simpa only [hm,ofCoeffList_reverse_coeffList] using hq)⟩
      simp [probe,ok] at hp
    exact (miss_iff hz hm nz (generated_covers hz hm (nonzero_of_miss h hp))).mp miss
  · intro no
    cases he : select low p h with
    | none => rfl
    | some _ => exact (no ⟨_,select_sound hm he⟩).elim

theorem select_natural (e : ℂ ≃+* ℂ) (z : ℂ) (low : Code) (p : Equation) (h : Valid low) :
    ((select low p h).map (fun c => val z c.1)).map e =
      (select low p h).map (fun c => val (e z) c.1) := by
  cases select low p h <;> simp [val_map]

end AEC.RootCert.Radix

#print axioms AEC.RootCert.Radix.centroid
#print axioms AEC.RootCert.Radix.obstruction
#print axioms AEC.RootCert.Radix.probe
#print axioms AEC.RootCert.Radix.offsets
#print axioms AEC.RootCert.Radix.direct
#print axioms AEC.RootCert.Radix.probe_ok
#print axioms AEC.RootCert.Radix.validDirect
#print axioms AEC.RootCert.Radix.direct_ok
#print axioms AEC.RootCert.Radix.nonzero_of_miss
#print axioms AEC.RootCert.Radix.select
#print axioms AEC.RootCert.Radix.select_sound
#print axioms AEC.RootCert.Radix.select_absent_iff
#print axioms AEC.RootCert.Radix.select_natural
