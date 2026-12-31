import EarringSpace

/-! Separating the finite bouquet and infinite word obligations from the
degree-one homology calculation. -/
set_option warningAsError true
noncomputable section
namespace AEC.Earring
open Singular Wild

def retract (s : Alphabet) : PiOne →* PiOne where
  toFun p := (Path.Homotopic.Quotient.map p (truncate s)).cast
    (truncate_zero s).symm (truncate_zero s).symm
  map_one' := by
    change ((Path.Homotopic.Quotient.mk ((Path.refl origin).map (truncate s).continuous)).cast
      (truncate_zero s).symm (truncate_zero s).symm) = Path.Homotopic.Quotient.mk (Path.refl origin)
    rw [← Path.Homotopic.Quotient.mk_cast]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => truncate_zero s))
  map_mul' p q := by
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) p
    obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) q
    let t (a : Path origin origin) : Path origin origin :=
      (a.map (truncate s).continuous).cast (truncate_zero s).symm (truncate_zero s).symm
    change Path.Homotopic.Quotient.mk (t (p.trans q)) =
      Path.Homotopic.Quotient.mk ((t p).trans (t q))
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext u
    unfold t
    rw [Path.map_trans]
    simp only [Path.cast_coe,Path.trans_apply]

theorem retract_natural (s : Alphabet) (g : Perm) (p : PiOne) :
    retract s (rename g p) = rename g (retract (s.map g.symm.toEmbedding) p) := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective (x₀ := origin) (x₁ := origin) p
  apply congrArg (Path.Homotopic.Quotient.mk (x₀ := origin) (x₁ := origin))
  exact Path.ext (funext fun t => truncate_natural s g (p t))

/-- Circle permutations act on integral homology through based paths. -/
def act (g : Perm) : Ab origin →+ Ab origin :=
  MonoidHom.toAdditive (Group.Abelianization.map (rename g))

instance onIntegral : MulAction Perm Integral where
  smul g c := hurewicz (act g (hurewicz.symm c))
  one_smul c := by
    obtain ⟨a,rfl⟩ := hurewicz.surjective c
    change hurewicz (act 1 (hurewicz.symm (hurewicz a))) = hurewicz a
    rw [hurewicz.symm_apply_apply]
    obtain ⟨p,hp⟩ := Group.Abelianization.surjective_of PiOne a.toMul
    have e : a = Additive.ofMul (Group.Abelianization.of p) := congrArg Additive.ofMul hp.symm
    rw [e]
    exact congrArg (fun t : PiOne => hurewicz (Additive.ofMul (Group.Abelianization.of t)))
      (rename_one p)
  mul_smul g h c := by
    change hurewicz (act (g*h) (hurewicz.symm c)) = hurewicz (act g (hurewicz.symm (hurewicz (act h (hurewicz.symm c)))))
    rw [hurewicz.symm_apply_apply]
    obtain ⟨p,hp⟩ := Group.Abelianization.surjective_of PiOne (hurewicz.symm c).toMul
    have e : hurewicz.symm c = Additive.ofMul (Group.Abelianization.of p) :=
      congrArg Additive.ofMul hp.symm
    rw [e]
    exact congrArg (fun t : PiOne => hurewicz (Additive.ofMul (Group.Abelianization.of t)))
      (rename_mul g h p)

theorem act_cycle (g : Perm) (p : Path origin origin) :
    g • cycle origin p = cycle origin (p.map (permute g).continuous) := by
  change hurewicz (act g (hurewicz.symm (cycle origin p))) = _
  rw [← hurewicz_loop, hurewicz.symm_apply_apply]
  rfl

def family (read : Alphabet → PiOne →* FreeGroup ℕ) : PiOne →* Family where
  toFun p s := read s (retract s p)
  map_one' := by funext; simp
  map_mul' p q := by funext; simp

/-- Remaining geometric hypotheses, expressed before abelianization. -/
structure Reading where
  read : Alphabet → PiOne →* FreeGroup ℕ
  relabeling : ∀ s g p, read s (rename g (retract (s.map g.symm.toEmbedding) p)) =
    FreeGroup.map g (read (s.map g.symm.toEmbedding) (retract (s.map g.symm.toEmbedding) p))
  coherent : ∀ p, ∃ w : Word, w.eval = family read p
  detects : ∀ p, family read p = 1 → p = 1
  realizes : ∀ w : Word, ∃ p, family read p = w.eval

namespace Reading
variable (R : Reading)

def encode : PiOne →* loops := (family R.read).codRestrict loops R.coherent

theorem faithful : Function.Injective R.encode := by
  intro p q e
  apply div_eq_one.mp
  apply R.detects
  rw [map_div,div_eq_one]
  exact congrArg Subtype.val e

theorem full : Function.Surjective R.encode := by
  rintro ⟨_,w,rfl⟩
  obtain ⟨p,hp⟩ := R.realizes w
  exact ⟨p,Subtype.ext hp⟩

def fundamental : PiOne ≃* loops := MulEquiv.ofBijective R.encode ⟨R.faithful,R.full⟩

theorem natural (g : Perm) (p : PiOne) :
    R.fundamental (rename g p) = relabel g (R.fundamental p) := by
  apply Subtype.ext
  funext s
  change R.read s (retract s (rename g p)) = _
  rw [retract_natural]
  exact R.relabeling s g p

def abelian : Group.Abelianization PiOne ≃* Homology where
  toFun := Group.Abelianization.map R.fundamental.toMonoidHom
  invFun := Group.Abelianization.map R.fundamental.symm.toMonoidHom
  map_mul' := map_mul _
  left_inv a := by
    obtain ⟨p,rfl⟩ := Group.Abelianization.surjective_of PiOne a
    exact congrArg Group.Abelianization.of (R.fundamental.symm_apply_apply p)
  right_inv a := by
    obtain ⟨p,rfl⟩ := Group.Abelianization.surjective_of loops a
    exact congrArg Group.Abelianization.of (R.fundamental.apply_symm_apply p)

def compare : Integral ≃+ H := hurewicz.symm.trans R.abelian.toAdditive

theorem compare_cycle (p : Path origin origin) :
    R.compare (cycle origin p) = Additive.ofMul (Group.Abelianization.of
      (R.fundamental (Path.Homotopic.Quotient.mk p))) := by
  rw [← hurewicz_loop]
  simp only [compare,AddEquiv.trans_apply,hurewicz.symm_apply_apply]
  rfl

theorem equivariant (g : Perm) (c : Integral) :
    R.compare (g • c) = push g (R.compare c) := by
  change R.compare (hurewicz (act g (hurewicz.symm c))) = _
  simp only [compare,AddEquiv.trans_apply,hurewicz.symm_apply_apply]
  obtain ⟨p,hp⟩ := Group.Abelianization.surjective_of PiOne (hurewicz.symm c).toMul
  have e : hurewicz.symm c = Additive.ofMul (Group.Abelianization.of p) :=
    congrArg Additive.ofMul hp.symm
  rw [e]
  exact congrArg (fun w : loops => Additive.ofMul (Group.Abelianization.of w))
    (R.natural g p)

end Reading
end AEC.Earring

#print axioms AEC.Earring.retract
#print axioms AEC.Earring.retract_natural
#print axioms AEC.Earring.act
#print axioms AEC.Earring.onIntegral
#print axioms AEC.Earring.act_cycle
#print axioms AEC.Earring.family
#print axioms AEC.Earring.Reading
#print axioms AEC.Earring.Reading.encode
#print axioms AEC.Earring.Reading.faithful
#print axioms AEC.Earring.Reading.full
#print axioms AEC.Earring.Reading.fundamental
#print axioms AEC.Earring.Reading.natural
#print axioms AEC.Earring.Reading.abelian
#print axioms AEC.Earring.Reading.compare
#print axioms AEC.Earring.Reading.compare_cycle
#print axioms AEC.Earring.Reading.equivariant
