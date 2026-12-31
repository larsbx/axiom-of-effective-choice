import RankOne
import KernelEquations
import Mathlib.Tactic.Abel

/-! A maximal partial section with saturated image in the base. -/
set_option warningAsError true
namespace AEC.Wild
open Extension
namespace ExtensionArgument
variable {H : Type} [AddCommGroup H] (p : H →+ Base) (S : AddSubgroup H)


def Good : Prop :=
  (∀ x ∈ S, p x = 0 → x = 0) ∧
  ∀ (n : ℕ), 0 < n → ∀ b : Base, n • b ∈ S.map p → b ∈ S.map p

abbrev Modulo := Base ⧸ S.map p
abbrev proj : Base →+ Modulo p S := QuotientAddGroup.mk' (S.map p)

theorem proj_zero (b : Base) : proj p S b = 0 ↔ b ∈ S.map p :=
  QuotientAddGroup.eq_zero_iff b

theorem torsionless (h : Good p S) : Torsionless (Modulo p S) := by
  have aux (n : ℕ) (hn : 0 < n) (x : Modulo p S) (e : n • x = 0) : x = 0 := by
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (S.map p) x
    exact (proj_zero p S b).mpr (h.2 n hn b ((proj_zero p S _).mp ((map_nsmul _ _ _).trans e)))
  intro k hk x e
  cases k with
  | ofNat n => exact aux n (Nat.pos_of_ne_zero (fun h => hk (by rw [h]; rfl))) x (by rwa [← natCast_zsmul])
  | negSucc n =>
    have hh : (-(↑(n+1 : ℕ) : ℤ)) • x = 0 := e
    rw [neg_smul,neg_eq_zero,natCast_zsmul] at hh
    exact aux (n+1) (by omega) x hh

variable (surj : Function.Surjective p)
  (equations : ∀ (q : ℕ → ℕ) (c : ℕ → p.ker),
    ∃ a : ℕ → H, (∀ n, p (a n) = 0) ∧ ∀ n, a n = (c n).val + q n • a (n+1))

include surj equations in
theorem lift_tower (y : ℕ → Modulo p S) (q : ℕ → ℕ) (eq : ∀ i, y i = q i • y (i+1)) :
    ∃ u : ℕ → H, (∀ i, proj p S (p (u i)) = y i) ∧ ∀ i, u i - q i • u (i+1) ∈ S := by
  choose realize realize_spec using surj
  choose b hb using fun i => QuotientAddGroup.mk'_surjective (S.map p) (y i)
  change ∀ i, proj p S (b i) = y i at hb
  have dif (i : ℕ) : b i - q i • b (i+1) ∈ S.map p := by
    rw [← proj_zero, map_sub, map_nsmul, hb, hb, eq i, sub_self]
  choose t ht he using fun i => AddSubgroup.mem_map.mp (dif i)
  let c (i : ℕ) : p.ker := ⟨t i - (realize (b i) - q i • realize (b (i+1))), by
    rw [AddMonoidHom.mem_ker, map_sub, map_sub, he, map_nsmul, realize_spec, realize_spec, sub_self]⟩
  obtain ⟨a,ha,ea⟩ := equations q c
  refine ⟨fun i => realize (b i) + a i, fun i => ?_, fun i => ?_⟩
  · rw [map_add, realize_spec, ha, add_zero, hb]
  · dsimp only
    rw [ea i, smul_add]
    change realize (b i) + (t i - (realize (b i) - q i • realize (b (i+1))) + _) - _ ∈ S
    convert ht i using 1
    abel

def stage (u : ℕ → H) (i : ℕ) := S ⊔ AddSubgroup.zmultiples (u i)

theorem stage_mem (u : ℕ → H) (i : ℕ) (x : H) :
    x ∈ stage S u i ↔ ∃ a ∈ S, ∃ k : ℤ, a + k • u i = x := by
  simp only [stage, AddSubgroup.mem_sup, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨a,ha,_,⟨k,rfl⟩,rfl⟩
    exact ⟨a,ha,k,rfl⟩
  · rintro ⟨a,ha,k,rfl⟩
    exact ⟨a,ha,_,⟨k,rfl⟩,rfl⟩

theorem stage_image (u : ℕ → H) (i : ℕ) (b : Base) :
    b ∈ (stage S u i).map p ↔ ∃ k : ℤ, proj p S b = k • proj p S (p (u i)) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,ha,k,rfl⟩ := (stage_mem S u i x).mp hx
    refine ⟨k,?_⟩
    have hz := (proj_zero p S (p a)).mpr ⟨a,ha,rfl⟩
    rw [map_add,map_zsmul,map_add,map_zsmul,hz,zero_add]
  · rintro ⟨k,e⟩
    have ht : b - k • p (u i) ∈ S.map p := by
      rw [← proj_zero, map_sub, map_zsmul, e, sub_self]
    obtain ⟨a,ha,ea⟩ := AddSubgroup.mem_map.mp ht
    exact ⟨_,(stage_mem S u i _).mpr ⟨a,ha,k,rfl⟩,by rw [map_add,map_zsmul,ea,sub_add_cancel]⟩

include surj equations
theorem enlarge (hs : Good p S) (b : Base) (hb : b ∉ S.map p) :
    ∃ T : AddSubgroup H, Good p T ∧ S ≤ T ∧ b ∈ T.map p := by
  obtain ⟨y,q,h0,hn,eq,hd⟩ := tower (torsionless p S hs) (proj p S b) (mt (proj_zero p S b).mp hb)
  obtain ⟨u,hu,he⟩ := lift_tower p S surj equations y q eq
  have mono : Monotone (stage S u) := by
    apply monotone_nat_of_le_succ
    intro i x hx
    obtain ⟨a,ha,k,rfl⟩ := (stage_mem S u i x).mp hx
    apply (stage_mem S u (i+1) _).mpr
    refine ⟨_,S.add_mem ha (S.zsmul_mem (he i) k), k * (q i : ℤ), ?_⟩
    rw [smul_sub,mul_smul,natCast_zsmul,add_assoc,sub_add_cancel]
  let T := ⨆ i, stage S u i
  have mem (x : H) : x ∈ T ↔ ∃ i, x ∈ stage S u i :=
    AddSubgroup.mem_iSup_of_directed mono.directed_le
  have inc (i : ℕ) : stage S u i ≤ T := le_iSup (stage S u) i
  refine ⟨T, ⟨?_,?_⟩, le_sup_left.trans (inc 0), ?_⟩
  · intro x hx hz
    obtain ⟨i,hi⟩ := (mem x).mp hx
    obtain ⟨a,ha,k,rfl⟩ := (stage_mem S u i x).mp hi
    have e := congrArg (proj p S) hz
    have ha0 := (proj_zero p S (p a)).mpr ⟨a,ha,rfl⟩
    rw [map_add,map_zsmul,map_add,map_zsmul,ha0,zero_add,hu,map_zero] at e
    have hk : k = 0 := by
      by_contra h
      exact hn i (torsionless p S hs k h _ e)
    rw [hk,zero_smul,add_zero] at hz ⊢
    exact hs.1 _ ha hz
  · intro n hn' z hz
    obtain ⟨x,hx,ex⟩ := AddSubgroup.mem_map.mp hz
    obtain ⟨i,hi⟩ := (mem x).mp hx
    let j := Nat.pair (n-1) i
    have fj : factor j = n := by simp [factor,j,Nat.sub_add_cancel hn']
    obtain ⟨k,ek⟩ := (stage_image p S u j (n • z)).mp
      ⟨x,mono (Nat.right_le_pair _ _) hi,ex⟩
    rw [map_nsmul,hu,← fj] at ek
    obtain ⟨r,er⟩ := hd j _ _ ek
    apply AddSubgroup.map_mono (inc (j+1))
    exact (stage_image p S u _ _).mpr ⟨r,by rw [hu,er]⟩
  · apply AddSubgroup.map_mono (inc 0)
    exact (stage_image p S u _ _).mpr ⟨1,by rw [hu,h0,one_smul]⟩

theorem maximal_good : ∃ S : AddSubgroup H, Good p S ∧ ∀ b, b ∈ S.map p := by
  have init : Good p ⊥ := by
    constructor
    · intro x hx _
      exact hx
    · intro n hn b hb
      rw [AddSubgroup.map_bot, AddSubgroup.mem_bot] at hb ⊢
      funext i
      have e := congrFun hb i
      rw [Pi.smul_apply, nsmul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (by omega)
  have upper : ∀ c ⊆ {T : AddSubgroup H | Good p T}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ T ∈ {T : AddSubgroup H | Good p T}, ∀ z ∈ c, z ≤ T := by
    intro c hc hchain y hy
    have mem (x : H) := AddSubgroup.mem_sSup_of_directedOn (K := c) (x := x) ⟨y,hy⟩ hchain.directedOn
    refine ⟨sSup c, ⟨?_,?_⟩,fun _ hz => le_sSup hz⟩
    · intro x hx hz
      obtain ⟨s,hs,hx'⟩ := (mem x).mp hx
      exact (hc hs).1 x hx' hz
    · rintro n hn b ⟨x,hx,ex⟩
      obtain ⟨s,hs,hx'⟩ := (mem x).mp hx
      exact AddSubgroup.map_mono (le_sSup hs) ((hc hs).2 n hn b ⟨x,hx',ex⟩)
  obtain ⟨S,_,maximal⟩ := zorn_le_nonempty₀ _ upper ⊥ init
  refine ⟨S,maximal.1,fun b => ?_⟩
  by_contra h
  obtain ⟨T,ht,le,hb⟩ := enlarge p S surj equations maximal.1 b h
  exact h ((maximal.eq_of_le ht le).symm ▸ hb)

theorem additive_section : Nonempty (Splitting p) := by
  obtain ⟨S,hs,h⟩ := maximal_good p surj equations
  choose f hf he using fun b => AddSubgroup.mem_map.mp (h b)
  refine ⟨⟨AddMonoidHom.mk' f ?_,he⟩⟩
  intro x y
  apply sub_eq_zero.mp
  apply hs.1 _ (S.sub_mem (hf _) (S.add_mem (hf _) (hf _)))
  rw [map_sub,map_add,he,he,he,sub_self]

end ExtensionArgument

theorem additive_section : Nonempty (Splitting sigma) :=
  ExtensionArgument.additive_section sigma onto solve

theorem permutation_cost (κ : Cardinal.{0}) :
    Information.Fits Perm (Splitting sigma) κ ↔ Cardinal.continuum ≤ κ := by
  obtain ⟨s⟩ := additive_section
  have : Nonempty (Splitting sigma) := ⟨s⟩
  rw [Information.threshold, geometric_exact s]

end AEC.Wild

#print axioms AEC.Wild.ExtensionArgument.Good
#print axioms AEC.Wild.ExtensionArgument.Modulo
#print axioms AEC.Wild.ExtensionArgument.proj
#print axioms AEC.Wild.ExtensionArgument.proj_zero
#print axioms AEC.Wild.ExtensionArgument.torsionless
#print axioms AEC.Wild.ExtensionArgument.lift_tower
#print axioms AEC.Wild.ExtensionArgument.stage
#print axioms AEC.Wild.ExtensionArgument.stage_mem
#print axioms AEC.Wild.ExtensionArgument.stage_image
#print axioms AEC.Wild.ExtensionArgument.enlarge
#print axioms AEC.Wild.ExtensionArgument.maximal_good
#print axioms AEC.Wild.ExtensionArgument.additive_section
#print axioms AEC.Wild.additive_section
#print axioms AEC.Wild.permutation_cost
