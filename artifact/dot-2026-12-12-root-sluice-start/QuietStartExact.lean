import QuietSlide

/-!
# Attainment at every exact starting time

Once the history is full, delaying by r after rewinding r
leaves all tested keys unchanged. Both early and late maxima
are attained by a covered finite realization with at most a
initial black sites. The first failing transition on that
realization is a single eviction without a miss.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Start
open Pigment.Ledger (Covered)
open Lexicon (mark)
open Exact (Stored)

variable {s : State} {W a r t n : Nat}

theorem suffix (s : State) (ht : W≤t) (r : Nat) :
    readSuffix (run s r) W t=readSuffix s W (r+t) := by
  rw [←Lexicon.repr,←Lexicon.repr,show r+t-W=r+(t-W) by omega,run_add]

theorem rebase (s : State) (hW : 0<W) (ha : W≤a) (r n : Nat) :
    mark (run s r) W a n=0 ↔ mark s W (r+a) n=0 := by
  rw [Exact.test hW ha,Exact.test hW (by omega : W≤r+a)]
  apply forall_congr'
  intro i
  rw [suffix s (by omega : W≤a+i),Nat.add_assoc,Exact.shifted]

theorem lift_stored (hs : Stored (run s r) W W) : Stored s W (r+W) := by
  intro p hp
  rw [run_add] at hp
  obtain ⟨i,hi,_,he⟩ := (mem_recentCells _ _ _ _).mp (hs p hp)
  rw [←run_add] at he
  exact (mem_recentCells _ _ _ _).mpr ⟨r+i,by omega,by omega,he⟩

theorem witness (hW : 0<W) (a : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length≤a ∧ Covered f a ∧
      Stored f.toState W a ∧ mark f.toState W a (peak W a)=0 := by
  by_cases ha : a≤W
  · obtain ⟨f,hd,hl,hc,hz⟩ := early_witness hW ha
    exact ⟨f,hd,hl,hc,stored ha hc,hz⟩
  have hu : W≤a := by omega
  obtain ⟨f,_,_,_,hl,hc,hs,hz,_⟩ := Exact.witness hW
  obtain ⟨g,he,hd,hb⟩ := Width.finite_rewind f (a-W)
  have hh := inherits he hc
  have ht := lift_stored (s:=g.toState) (r:=a-W) (by rwa [he] : Stored (run g.toState (a-W)) W W)
  have ha' := (rebase g.toState hW (Nat.le_refl W) (a-W) (Exact.Q W)).mp (by rwa [he])
  rw [Nat.add_sub_of_le hu] at hh
  rw [Nat.sub_add_cancel hu] at ht ha'
  rw [filled hu]
  exact ⟨g,hd,by omega,hh,ht,ha'⟩

theorem complete (hW : 0<W) :
    (∃ s : State, mark s W a n=0) ↔ n≤peak W a := by
  constructor
  · rintro ⟨s,hz⟩
    exact upper hW hz
  · intro hn
    obtain ⟨f,_,_,_,_,hz⟩ := witness hW a
    exact ⟨f.toState,TwoWay.zero hz hn⟩

theorem finite (hW : 0<W) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length≤a ∧
      Covered f a ∧ mark f.toState W a n=0) ↔ n≤peak W a := by
  constructor
  · rintro ⟨f,_,_,_,hz⟩
    exact upper hW hz
  · intro hn
    obtain ⟨f,hd,hl,hc,_,hz⟩ := witness hW a
    exact ⟨f,hd,hl,hc,TwoWay.zero hz hn⟩

theorem terminal (hW : 0<W) (hs : Stored s W a) (hz : mark s W a (peak W a)=0) :
    cacheMissBit s W (a+peak W a)=false ∧
    (cacheEviction s W (a+peak W a)).length=1 ∧
    mark s W a (peak W a+1)=1 := by
  have hm := (Stored.run hW hs ((Stored.quiet hW hs).mp hz)).no_miss
  have hn : cacheEviction s W (a+peak W a)≠[] := by
    intro he
    have hh : mark s W a (peak W a+1)=0 := by
      rw [Lexicon.split,hz,Nat.zero_add]
      simp [mark,sumFrom,eventMass,bitInt,hm,he]
    exact (Nat.not_succ_le_self _) (upper hW hh)
  have hl : (cacheEviction s W (a+peak W a)).length=1 := by
    have hu := cacheEviction_length_le_one s W (a+peak W a)
    have hp := List.length_pos_iff.mpr hn
    omega
  refine ⟨hm,hl,?_⟩
  rw [Lexicon.split,hz,Nat.zero_add]
  simp [mark,sumFrom,eventMass,bitInt,hm,hl]

theorem blank_end (hW : 0<W) :
    cacheMissBit blank W (peak W 0)=false ∧
    (cacheEviction blank W (peak W 0)).length=1 ∧
    mark blank W 0 (peak W 0+1)=1 := by
  have hs : Stored blank W 0 := by
    intro p hp
    contradiction
  have ht := terminal hW hs ((blank_iff hW).mpr (Nat.le_refl _))
  rwa [Nat.zero_add] at ht

end LangtonsAnt.BlackCountBound.Sluice.Start
