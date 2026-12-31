import WildOrbit
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.Finset.Sort

/-! Countable words via their coherent finite alphabet restrictions.
Coherence is required before free reduction. Equality is tested after
free reduction on every finite alphabet. -/
set_option warningAsError true
namespace AEC.Wild
open Group
abbrev Alphabet := Finset ℕ
abbrev Letters := List (ℕ × Bool)
abbrev Family := Alphabet → FreeGroup ℕ

def keep (s : Alphabet) (p : ℕ × Bool) := decide (p.1 ∈ s)

structure Word where
  read : Alphabet → Letters
  restrict : ∀ {s t : Alphabet}, s ⊆ t → (read t).filter (keep s) = read s

def Word.eval (w : Word) : Family := fun s => FreeGroup.mk (w.read s)

def loops : Subgroup Family where
  carrier := Set.range Word.eval
  one_mem' := ⟨⟨fun _ => [], fun _ => rfl⟩, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨⟨fun s => a.read s ++ b.read s, fun h => by
      rw [List.filter_append, a.restrict h, b.restrict h]⟩, rfl⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨⟨fun s => FreeGroup.invRev (a.read s), ?_⟩, rfl⟩
    intro s t h
    unfold FreeGroup.invRev
    rw [List.filter_reverse, List.filter_map]
    exact congrArg (fun l : Letters => FreeGroup.invRev l) (a.restrict h)

def relabel (g : Perm) : loops →* loops where
  toFun w := ⟨fun s => FreeGroup.map g (w.val (s.map g.symm.toEmbedding)), by
    obtain ⟨_, hw⟩ := w
    obtain ⟨a, ha⟩ := hw
    refine ⟨⟨fun s => (a.read (s.map g.symm.toEmbedding)).map (fun z => (g z.1, z.2)), ?_⟩, ?_⟩
    · intro s t h
      rw [List.filter_map, ← a.restrict (Finset.map_subset_map.mpr h :
        s.map g.symm.toEmbedding ⊆ t.map g.symm.toEmbedding)]
      congr 1
      apply List.filter_congr
      simp [keep, Finset.mem_map_equiv]
    · funext s
      simp only [Word.eval, ← ha, FreeGroup.map.mk]⟩
  map_one' := by apply Subtype.ext; funext; exact map_one _
  map_mul' x y := by apply Subtype.ext; funext; exact map_mul _ _ _

theorem relabel_one (w : loops) : relabel 1 w = w := by
  apply Subtype.ext
  funext s
  change FreeGroup.map id (w.val (s.map (Equiv.refl ℕ).toEmbedding)) = w.val s
  rw [FreeGroup.map.id]
  exact congrArg w.val (by ext; simp)

theorem relabel_mul (g h : Perm) (w : loops) :
    relabel (g*h) w = relabel g (relabel h w) := by
  apply Subtype.ext
  funext s
  change FreeGroup.map (g*h : Perm) (w.val _) =
    FreeGroup.map g (FreeGroup.map h (w.val ((s.map g.symm.toEmbedding).map h.symm.toEmbedding)))
  rw [FreeGroup.map.comp, Finset.map_map]
  rfl

abbrev Homology := Group.Abelianization loops

instance renameAction : MulAction Perm Homology where
  smul g := Group.Abelianization.map (relabel g)
  one_smul x := by
    obtain ⟨w, rfl⟩ := Group.Abelianization.surjective_of loops x
    exact congrArg Group.Abelianization.of (relabel_one w)
  mul_smul g h x := by
    obtain ⟨w, rfl⟩ := Group.Abelianization.surjective_of loops x
    exact congrArg Group.Abelianization.of (relabel_mul g h w)

def ordered : Word where
  read s := (s.sort (· ≤ ·)).map fun n => (n,true)
  restrict := by
    intro s t h
    rw [List.filter_map]
    congr 1
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    · exact (t.sortedLT_sort.pairwise).filter _
    · exact s.sortedLT_sort.pairwise
    · intro n
      simp only [List.mem_filter, Finset.mem_sort, Function.comp_apply, keep, decide_eq_true_eq]
      exact ⟨And.right, fun hn => ⟨h hn, hn⟩⟩

end AEC.Wild

#print axioms AEC.Wild.Alphabet
#print axioms AEC.Wild.Letters
#print axioms AEC.Wild.Family
#print axioms AEC.Wild.keep
#print axioms AEC.Wild.Word
#print axioms AEC.Wild.Word.eval
#print axioms AEC.Wild.loops
#print axioms AEC.Wild.relabel
#print axioms AEC.Wild.relabel_one
#print axioms AEC.Wild.relabel_mul
#print axioms AEC.Wild.Homology
#print axioms AEC.Wild.renameAction
#print axioms AEC.Wild.ordered
