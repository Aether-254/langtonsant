import SignLabelCofinal

/-!
# Fixed phase and heading tags on each side

The tag records both residues and both incoming headings. No equality
or inequality of the two sides' tags is forced. Admissibility records
only necessary constraints, not the realizability of every such tag.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels

open Bilateral Bilateral.Active Age

variable {α β : Type} {s : State} {P D T A B H G M n r k i j c : Nat}
  {xs ys zs : List (Nat × Nat)} {x y : Nat × Nat}
  {f : Nat × Nat → α} {L : List α} {u v : α}

abbrev Tag := (Nat × Direction) × (Nat × Direction)

def tag (s : State) (P : Nat) (x : Nat × Nat) : Tag :=
  ((x.1%P,(run s x.1).dir),(x.2%P,(run s x.2).dir))

def dirs : List Direction := [.north,.east,.south,.west]
def ends (P : Nat) := cart (List.range P) dirs
def roster (P : Nat) := cart (ends P) (ends P)

def Possible (s : State) (P : Nat) (w : Tag) :=
  w.1.1<P ∧ w.2.1<P ∧ Sink s P w.1.1 ∧ Source s P w.2.1 ∧
    w.1.2.horizontal=w.2.2.horizontal ∧
    ∀ q, q∣P → q∣4 → w.1.1%q=w.2.1%q

theorem tag_in (hp : 0<P) (s : State) (x : Nat × Nat) : tag s P x∈roster P := by
  have hh (d : Direction) : d∈dirs := by cases d <;> simp [dirs]
  exact entry (entry (List.mem_range.mpr (Nat.mod_lt _ hp)) (hh _))
    (entry (List.mem_range.mpr (Nat.mod_lt _ hp)) (hh _))

theorem roster_size (P : Nat) : (roster P).length=P*4*(P*4) := by
  simp only [roster,ends,cart_size,List.length_range]
  rfl

theorem possible (hp : 0<P) (h : Cord s P T A n M x) : Possible s P (tag s P x) := by
  refine ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp,h.sink,h.source,
    same_cell_same_axis s h.visit.same,?_⟩
  intro q hq hd
  dsimp [tag]
  rw [Nat.mod_mod_of_dvd _ hq,Nat.mod_mod_of_dvd _ hq,
    ←Nat.mod_mod_of_dvd x.1 hd,←Nat.mod_mod_of_dvd x.2 hd,Wall.clock h.visit.same]

variable {l r' : Tag}

theorem admissible (hp : 0<P)
    (h : Lasting s P D c (tag s P) l r') :
    Possible s P l ∧ Possible s P r' := by
  obtain ⟨j,_,he⟩ := h 0
  obtain ⟨n,xs,ys,_,hh⟩ := he 0 0
  have left := hh.count₁
  have right := hh.count₂
  cases xs with
  | nil => simp at left
  | cons x xs =>
    cases ys with
    | nil => simp at right
    | cons y ys =>
      rw [←hh.first x List.mem_cons_self,←hh.second y List.mem_cons_self]
      exact ⟨possible hp (hh.left.each _ List.mem_cons_self),
        possible hp (hh.right.each _ List.mem_cons_self)⟩

theorem marked (hp : 0<P) (h : Grids s P D) :
    ∃ l r', Possible s P l ∧ Possible s P r' ∧
      Lasting s P D (P*4*(P*4)) (tag s P) l r' := by
  obtain ⟨l,r',he⟩ := lasting h (tag_in hp s)
  rw [roster_size] at he
  exact ⟨l,r',(admissible hp he).1,(admissible hp he).2,he⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Interlace.Labels
