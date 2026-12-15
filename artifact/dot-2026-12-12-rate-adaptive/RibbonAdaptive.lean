import RibbonLower

/-!
# Exact deterministic query complexity of the abstract grammar test

The fixed tree attains the bound. The lower bound holds for adaptive
trees and even for a tree allowed to query outside the target panel.
It is not a lower bound for the smaller family of true ant trajectories.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

inductive Tree where
  | stop (answer : Bool)
  | read (i : Nat) (yes no : Tree)

namespace Tree

def value (w : Nat → Bool) : Tree → Bool
  | .stop z => z
  | .read i a b => if w i then value w a else value w b

def path (w : Nat → Bool) : Tree → List Nat
  | .stop _ => []
  | .read i a b => i::(if w i then path w a else path w b)

def Decodes (D : Tree) : Prop :=
  ∀ w : Nat → Bool, Grammar (fun i => w i=true) →
    (value w D=true ↔ ∀ i<464, w i=true ↔ beat i)

def panel : List Nat → Tree
  | [] => .stop true
  | i::xs => if pulse i then .read i (panel xs) (.stop false)
    else .read i (.stop false) (panel xs)

def expected (i : Nat) := target.contains i

theorem same {w v : Nat → Bool} {D : Tree} (h : ∀ i∈path w D, w i=v i) :
    value w D=value v D := by
  induction D with
  | stop => rfl
  | read i a b ha hb =>
    have he := h i (by simp [path])
    cases hw : w i
    · simp [value,←he,hw]
      exact hb (fun j hj => h j (by simp [path,hw,hj]))
    · simp [value,←he,hw]
      exact ha (fun j hj => h j (by simp [path,hw,hj]))

theorem adaptive_lower {D : Tree} (hd : Decodes D) : 112≤(path expected D).length := by
  classical
  have hg : Grammar (fun i => expected i=true) := by
    simpa [expected,member] using valid_sound target_valid
  have ha : value expected D=true :=
    (hd expected hg).mpr (fun i hi => by rw [expected,List.contains_iff_mem,target_hit hi])
  apply lower
  intro f g h
  let w := fun i => decide (f i)
  have hv : Grammar (fun i => w i=true) := by simpa [w] using g
  have he : value expected D=value w D := by
    apply same
    intro i hi
    rw [Bool.eq_iff_iff,expected,List.contains_iff_mem]
    exact (h i hi).symm.trans (by simp [w])
  simpa [w] using (hd w hv).mp (he ▸ ha)

theorem panel_read (w : Nat → Bool) (xs : List Nat) :
    value w (panel xs) = xs.all (fun i => w i == pulse i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases hp : pulse i <;> cases hw : w i <;> simp [panel,value,hp,hw,ih]

theorem panel_length (w : Nat → Bool) (xs : List Nat) :
    (path w (panel xs)).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i xs ih =>
    cases hp : pulse i <;> cases hw : w i <;> simp [panel,path,hp,hw,ih]

theorem adaptive_upper : Decodes (panel probes) ∧
    ∀ w, (path w (panel probes)).length≤112 := by
  constructor
  · intro w g
    rw [panel_read,←watch,watch_iff]
    exact ⟨fun h => h.decode g,fun h i hi _ => h i hi⟩
  intro w
  exact count.1 ▸ panel_length w probes

theorem optimal (n : Nat) :
    (∃ D : Tree, Decodes D ∧ ∀ w, (path w D).length≤n) ↔ 112≤n := by
  constructor
  · rintro ⟨_,hd,hn⟩
    exact Nat.le_trans (adaptive_lower hd) (hn expected)
  intro hn
  exact ⟨_,adaptive_upper.1,fun w => Nat.le_trans (adaptive_upper.2 w) hn⟩

end Tree
end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Tree.same
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Tree.adaptive_lower
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Tree.adaptive_upper
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Tree.optimal
