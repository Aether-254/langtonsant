import BasinLagoonReport

/-!
# A cyclic block of wall columns

The start c need not be a representative in [0,k). A half-open
interval [c,c+m) is projected modulo k, including when it wraps.
The peak filter is evaluated on the original phase positions.
-/
namespace LangtonsAnt.Basin.Strand
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

def Block (k : Nat) (l : List Int) (c : Int) (m : Nat) :=
  ∀ t : Int, c≤t → t<c+m → t%(k:Int) ∈ l

def slots (k : Nat) (c : Int) (m : Nat) (x : Int) :=
  (x-c)%(k:Int)<(m:Int)

def bill (s : State) (q : Bool) (P k : Nat) (r d c : Int) (m : Nat) :=
  (phases s q P (r+2*d) 0).filter fun i =>
    decide (((run s i).pos.1-d-c)%(k:Int)<(m:Int))

variable {s : State} {q : Bool} {r c d x y X : Int} {P k m n i j b : Nat} {l : List Int}

theorem member : i∈bill s q P k r d c m ↔ i<P ∧ rank s q i=r+2*d ∧
    slots k c m ((run s i).pos.1-d) := by
  simp only [bill,List.mem_filter,low,decide_eq_true_eq,slots,and_assoc]

theorem window (x c : Int) (u : m≤k) (a : 0<k) :
    slots k c m x ↔ ∃ t : Int, c≤t ∧ t<c+m ∧ t%(k:Int)=x%(k:Int) := by
  unfold slots
  constructor
  · intro z
    have b := Int.emod_nonneg (x-c) (show (k:Int)≠0 from by omega)
    refine ⟨c+(x-c)%(k:Int),by omega,by omega,?_⟩
    rw [Int.add_emod,Int.emod_emod,←Int.add_emod,show c+(x-c)=x by omega]
  · rintro ⟨t,p,z,e⟩
    rw [Int.sub_emod,←e,←Int.sub_emod,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem Block.accepts (v : Block k l c m) (u : m≤k) (a : 0<k) (w : slots k c m x) :
    x%(k:Int)∈l := by
  obtain ⟨t,p,z,e⟩ := (window x c u a).mp w
  rw [←e]
  exact v _ p z

theorem Block.same (v : Block k l c m) (e : x%(k:Int)=c%(k:Int)) :
    Block k l x m := by
  intro t p z
  have a := v (c+(t-x)) (by omega) (by omega)
  rw [Int.add_emod,←e,←Int.add_emod,show x+(t-x)=t by omega] at a
  exact a

theorem whole (k : Nat) (c : Int) (a : 0<k) : Block k l c k ↔ Full k l := by
  constructor
  · intro h x p z
    have u := h.accepts (Nat.le_refl _) a (x:=x) (Int.emod_lt_of_pos _ (by omega))
    rwa [Int.emod_eq_of_lt p z] at u
  · intro h t _ _
    exact h _ (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))

theorem block_filter (s : State) (q : Bool) (P : Nat) (a : 0<k) (r d c : Int) :
    bill s q P k r d c k=phases s q P (r+2*d) 0 := by
  apply List.filter_eq_self.mpr
  intro i _
  exact decide_eq_true (Int.emod_lt_of_pos _ (by omega))

theorem narrows (u : Block k (columns s q P k r) c m) (w : m≤k) (a : 0<k) :
    bill s q P k r d c m ⊆ Lagoon.matching s q P k r d := by
  intro i hi
  obtain ⟨p,v,t⟩ := member.mp hi
  exact Lagoon.member.mpr ⟨p,v,u.accepts w a t⟩

end LangtonsAnt.Basin.Strand
