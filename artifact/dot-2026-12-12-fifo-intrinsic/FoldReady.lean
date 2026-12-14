import FoldPrimitiveOrbit

/-!
# Stable finite construction without a prescribed period

A preparation is ready at fuel F if all its preterminal launches
have actually returned, rather than being reset when the fuel ran
out. Extending that fuel changes neither the resulting state nor
any part of the construction ledger. There is no assumption about
what the terminal launch does.
-/

namespace LangtonsAnt.FreshPieces.Fold

def Ready (F : Nat) : State → List Int → Prop
  | _,[] => True
  | s,y::ys => (returned F s).pos.1<0 ∧
      Ready F (launch (returned F s).board y) ys

def Settled (F : Nat) (l : List Int) := Ready F (launch (fun _ => false) 0) l

variable {s : State} {l : List Int} {F G : Nat}

theorem return_stable (hw : (returned F s).pos.1<0) (h : F≤G) :
    returned G s=returned F s ∧ duration G s=duration F s := by
  obtain ⟨ht,he,hx⟩ := duration_valid F s
  rw [he] at hw ⊢
  exact ⟨returned_at (Nat.le_trans ht h) hw hx,duration_at (Nat.le_trans ht h) hw hx⟩

theorem Ready.stable (hr : Ready F s l) (h : F≤G) :
    Ready G s l ∧ rebuild G s l=rebuild F s l ∧
      ∀ X, past G X s l=past F X s l := by
  induction l generalizing s with
  | nil => exact ⟨trivial,rfl,fun _ => rfl⟩
  | cons y ys ih =>
    rw [Ready] at hr
    obtain ⟨hw,hr⟩ := hr
    obtain ⟨he,hd⟩ := return_stable hw h
    obtain ⟨hg,hb,hh⟩ := ih hr
    rw [Ready,rebuild,rebuild,he]
    refine ⟨⟨hw,hg⟩,hb,?_⟩
    intro X
    rw [past,past,he,hd,hh]

theorem Settled.stable (hr : Settled F l) (h : F≤G) :
    Settled G l ∧ seed G l=seed F l ∧ ∀ X, prior G l X=prior F l X :=
  Ready.stable hr h

theorem Settled.unique (hr : Settled F l) (hs : Settled G l) :
    seed F l=seed G l ∧ ∀ X, prior F l X=prior G l X := by
  rcases Nat.le_total F G with h|h
  · have hu := hr.stable h
    exact ⟨hu.2.1.symm,fun X => (hu.2.2 X).symm⟩
  · exact (hs.stable h).2

#print axioms Ready.stable
#print axioms Settled.unique

end LangtonsAnt.FreshPieces.Fold
