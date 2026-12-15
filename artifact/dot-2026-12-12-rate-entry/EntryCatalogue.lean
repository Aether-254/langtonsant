import EntryComplete

/-!
# Exact local first-entry catalogues at gaps 10 and 14

Normalize the first arrival to the origin facing east. The pair
consists of all intervening reads, including the origin but excluding
the final arrival, and the signed height of the latter.
-/
namespace LangtonsAnt.FinitePassage.Span.Entry

structure Gap (s : State) (n : Nat) : Prop where
  start : s.pos=(0,0)
  east : s.dir=.east
  clear : ∀ p : Point, 0≤p.1 → s.board p=false
  before : ∀ i<n, (run s i).pos.1≤0
  finish : (run s n).pos.1=1

def table (n : Nat) := words n (0,0) .east []

theorem Gap.mem {s : State} {n : Nat} (h : Gap s n) :
    (reads s n,(run s n).pos.2)∈table n := by
  have hh := words_sound (valid_start h.clear) h.before h.finish
  rwa [h.start,h.east] at hh

theorem realized_iff {n : Nat} {z : List Bool × Int} :
    z∈table n ↔ ∃ s : State, FiniteSupport s.board ∧ Gap s n ∧
      (reads s n,(run s n).pos.2)=z := by
  constructor
  · intro h
    obtain ⟨s,hp,hd,hv,hf,hb,he,hz⟩ := words_complete h
    refine ⟨s,hf,⟨hp,hd,?_,hb,he⟩,hz⟩
    intro p h
    simpa [options,h] using hv p
  rintro ⟨s,_,hs,rfl⟩
  exact hs.mem

def letters (w : String) : List Bool := w.toList.map (fun c => c=='L')

def uniqueTen := letters "RRRLLLLRLR"
def usualFourteen := letters "RRRLLRRRRLLRLR"
def alternatives : List (List Bool × Int) :=
  [(usualFourteen,1),
   (letters "RRLRRLRRLRRLLR",1),
   (letters "RRLRLLRLRRRRLR",-3),
   (letters "RRLLRRRRLLRRLR",1)]

set_option maxRecDepth 4096 in
theorem ten : table 10=[(uniqueTen,1)] := by decide +kernel

set_option maxRecDepth 4096 in
theorem fourteen : table 14=alternatives := by decide +kernel

theorem Gap.ten {s : State} (h : Gap s 10) :
    reads s 10=uniqueTen ∧ (run s 10).pos.2=1 := by
  have hh := h.mem
  rwa [Entry.ten,List.mem_singleton,Prod.mk.injEq] at hh

theorem Gap.fourteen {s : State} (h : Gap s 14) :
    (reads s 14,(run s 14).pos.2)∈alternatives := by
  rw [←Entry.fourteen]
  exact h.mem

end LangtonsAnt.FinitePassage.Span.Entry

#print axioms LangtonsAnt.FinitePassage.Span.Entry.realized_iff
#print axioms LangtonsAnt.FinitePassage.Span.Entry.ten
#print axioms LangtonsAnt.FinitePassage.Span.Entry.fourteen
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Gap.ten
#print axioms LangtonsAnt.FinitePassage.Span.Entry.Gap.fourteen
