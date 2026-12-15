import WickerRigid
import LoomTriple

/-!
# An exponential finite-length grammar bound and non-context-freeness

Only acceptance of collision-free, half-black physical examples and
rejection of impossible words are required. This gives a counterexample
of a prescribed length against each ordinary finite grammar.
-/
namespace LangtonsAnt.Pigment.Wicker
set_option maxHeartbeats 600000
variable {α : Type} {g : Grammar α} {n m : Nat} {x y z : Feed}

def SimpleHalf (w : List Bool) :=
  Calyx.Real w ∧ Prism.span w=w.length ∧ 2*Prism.dark w=w.length

theorem chain_of_real (h : Calyx.Real (weave m x y z)) : Chain m x y z := by
  unfold weave at h
  obtain ⟨u,v⟩ := (Loom.order (by simp [cells_len]) (by simp [cells_len])).mp h
  intro i l
  have a := coordinate u (i:=i) (by rw [cells_len];exact l)
  have b := coordinate v (i:=i) (by rw [cells_len];exact l)
  rw [cells_at _ l,cells_at _ l] at a b
  exact ⟨a,b⟩

theorem payload_good (n : Nat) (xs : List Bool) : SimpleHalf (payload n xs) := by
  refine ⟨Loom.accepted _,?_⟩
  have t := Loom.price (Quilt.refl (cells (6*n) (again n xs))) (Quilt.refl _)
  rw [cells_len] at t
  rw [length,payload,diagonal,weave,t.1,t.2]
  omega

theorem fixed_length
    (yes : ∀ xs : List Bool, xs.length=144*n+32 → SimpleHalf xs → g.spells xs)
    (only : ∀ xs : List Bool, xs.length=144*n+32 → g.spells xs → Calyx.Real xs) :
    Controls g.spells n := by
  refine ⟨fun xs => yes _ (length ..) (payload_good ..),?_⟩
  intro x y z h
  exact chain_of_real (only _ (by rw [weave_len];omega) h)

theorem grammar_lower
    (yes : ∀ xs : List Bool, xs.length=144*n+32 → SimpleHalf xs → g.spells xs)
    (only : ∀ xs : List Bool, xs.length=144*n+32 → g.spells xs → Calyx.Real xs) :
    2^n≤g.labels.length*((144*n+32+1)^2*65536) :=
  grammar_bound (fixed_length yes only)

theorem obstruction (g : Grammar α) :
    ∃ xs : List Bool, xs.length=144*reach g.labels.length+32 ∧
      ((SimpleHalf xs ∧ ¬g.spells xs) ∨ (g.spells xs ∧ ¬Calyx.Real xs)) := by
  apply Classical.byContradiction
  intro h
  apply defeats g
  apply fixed_length
  · exact fun xs e p => Classical.byContradiction fun b => h ⟨xs,e,.inl ⟨p,b⟩⟩
  exact fun xs e p => Classical.byContradiction fun b => h ⟨xs,e,.inr ⟨p,b⟩⟩

def ContextFree (P : List Bool → Prop) :=
  ∃ (α : Type) (g : Grammar α), ∀ xs, g.spells xs ↔ P xs

theorem sandwich {P : List Bool → Prop} (yes : ∀ xs, SimpleHalf xs → P xs)
    (only : ∀ xs, P xs → Calyx.Real xs) : ¬ContextFree P := by
  rintro ⟨α,g,h⟩
  obtain ⟨xs,_,u|u⟩ := obstruction g
  · exact u.2 ((h xs).mpr (yes xs u.1))
  exact u.2 (only xs ((h xs).mp u.1))

theorem noncontext : ¬ContextFree Calyx.Real :=
  sandwich (fun _ h => h.1) (fun _ h => h)

theorem simple_noncontext : ¬ContextFree SimpleHalf :=
  sandwich (fun _ h => h) (fun _ h => h.1)

#print axioms chain_of_real
#print axioms payload_good
#print axioms fixed_length
#print axioms grammar_lower
#print axioms obstruction
#print axioms sandwich
#print axioms noncontext
#print axioms simple_noncontext
end LangtonsAnt.Pigment.Wicker
