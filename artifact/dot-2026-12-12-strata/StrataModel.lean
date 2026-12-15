import StrataTopology
import GlossDictionary

/-!
# Closedness by a maximum prefix cost

If every prefix is separately attainable at budget C, one of the
minimal prefix models realizes the entire stream. No choice of a
support radius, finite search depth or compactness axiom is needed.
-/
namespace LangtonsAnt.Pigment.Strata
open Ledger
set_option maxHeartbeats 0
variable {x y : Stream} {n k C d : Nat} {f g : FiniteState}

def trace (f : FiniteState) : Stream := readColor f.toState
def Cap (C : Nat) : Family := fun x => ∃ f, f.black.length≤C ∧ trace f=x
def Exact (C : Nat) : Family := fun x =>
  ∃ f, frame f ∧ f.black.Nodup ∧ f.black.length=C ∧ trace f=x

def Local (x : Stream) (n C : Nat) := word x n∈Gloss.dictionary n C
def board (x : Stream) (n : Nat) := model (word x n)
def price (x : Stream) (n : Nat) := (board x n).black.length

theorem local_cap : Local x n C ↔ ∃ y, Cap C y ∧ Near y x n := by
  rw [Local,Gloss.at_most]
  constructor
  · rintro ⟨f,h,e⟩
    exact ⟨trace f,⟨f,h,rfl⟩,word_eq.mp e⟩
  rintro ⟨_,⟨f,h,rfl⟩,e⟩
  exact ⟨f,h,word_eq.mpr e⟩

theorem local_exact : Local x n C ↔ ∃ y, Exact C y ∧ Near y x n := by
  rw [Local,Gloss.exact_count]
  constructor
  · rintro ⟨f,d,u,p,a,e⟩
    exact ⟨trace f,⟨f,⟨p,a⟩,d,u,rfl⟩,word_eq.mp e⟩
  rintro ⟨_,⟨f,⟨p,a⟩,d,u,rfl⟩,e⟩
  exact ⟨f,d,u,p,a,word_eq.mpr e⟩

theorem Local.realize (h : Local x n C) :
    Near (trace (board x n)) x n ∧ price x n≤C ∧ Covered (board x n) n := by
  obtain ⟨e,u⟩ := Gloss.sound h
  have b := (least (board x n) n).2.2
  rw [show tape (board x n).toState n=word x n from e] at b
  exact ⟨word_eq.mp e,u,b⟩

theorem lock (h : Local x n C) (a : frame f) (u : f.black.length≤price x n)
    (e : Near (trace f) x n) : f.toState=(board x n).toState := by
  have p := h.realize
  exact p.2.2.fixed (distinct _) u a.1 a.2 (e.trans p.1.symm)

theorem maximizer (h : ∀ n, Local x n C) : ∃ n, ∀ k, price x k≤price x n := by
  let slack (d : Nat) := ∃ k, price x k+d=C
  have s : ∃ d, slack d := by
    have u := (h 0).realize.2.1
    exact ⟨C-price x 0,0,by omega⟩
  obtain ⟨d,⟨n,e⟩,a⟩ := exists_first_nat slack s
  refine ⟨n,fun k => ?_⟩
  have l := (h k).realize.2.1
  have v : ¬C-price x k<d := fun l => a _ l ⟨k,by omega⟩
  omega

theorem realize_all (h : ∀ n, Local x n C) :
    ∃ n, trace (board x n)=x ∧ price x n≤C ∧ Covered (board x n) n := by
  obtain ⟨n,a⟩ := maximizer h
  obtain ⟨_,u,t⟩ := (h n).realize
  refine ⟨n,?_,u,t⟩
  funext i
  let k := n+i+1
  have b := (h k).realize.1
  have e := lock (f:=board x k) (h n) ⟨rfl,rfl⟩ (a k) (b.short (by unfold k;omega))
  unfold trace
  rw [←e]
  exact b i (by unfold k;omega)

theorem by_prefix : Cap C x ↔ ∀ n, Local x n C := by
  constructor
  · exact fun h n => local_cap.mpr (self h n)
  intro h
  obtain ⟨n,z,u,_⟩ := realize_all h
  exact ⟨_,u,z⟩

theorem closed (C : Nat) : Closed (Cap C) := by
  funext x
  apply propext
  exact ⟨fun h => by_prefix.mpr (fun n => local_cap.mpr (h n)),self⟩

theorem exact_closure (C : Nat) : closure (Exact C)=Cap C := by
  funext x
  apply propext
  rw [by_prefix]
  exact ⟨fun h n => local_exact.mpr (h n),fun h n => local_exact.mp (h n)⟩

#print axioms Local.realize
#print axioms lock
#print axioms realize_all
#print axioms by_prefix
#print axioms closed
#print axioms exact_closure
end LangtonsAnt.Pigment.Strata
