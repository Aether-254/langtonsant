import MeterDue
import FuseImmediate

/-!
# Minimal finite-prefix ink in a rotated frame

The same schedule covers every offset and every horizon up to
116. Its list is a realizing seed. Any list giving these reads
must contain at least as many black cells at the corresponding pose.
-/
namespace LangtonsAnt.Pigment.Meter
open Dial Seal Fuse
set_option maxHeartbeats 0
variable {i : Fin 104} {n : Nat} {p : Point} {ps : List Point} {s : State} {f : FiniteState}

def fee (i : Fin 104) (n : Nat) := beforeTime (i.val+n) (schedule 219 (219-i.val))

def cost (i : Fin 104) (n : Nat) := (fee i n).length

def Window (s : State) (i : Fin 104) (n : Nat) := ∀ k<n, readColor s k=hue (i.val+k)

def inc (i : Fin 104) (n : Nat) := shape i (fee i n)

theorem fee_nodup (i : Fin 104) (n : Nat) : (fee i n).Nodup := distinct _ _ _

theorem queried :
    Query i.val (i.val+n) p ↔ ∃ k<n, (run (face i) k).pos=p := by
  constructor
  · rintro ⟨j,l,u,e⟩
    refine ⟨j-i.val,by omega,?_⟩
    rw [face,←run_add,show i.val+(j-i.val)=j by omega,(placed root_track root_start _).1]
    exact e
  rintro ⟨k,u,e⟩
  rw [face,←run_add,(placed root_track root_start _).1] at e
  exact ⟨i.val+k,by omega,by omega,e⟩

theorem mem_fee (h : n≤116) :
    p∈fee i n ↔ (∃ k<n, (run (face i) k).pos=p) ∧ (face i).board p=true := by
  rw [fee,exact_schedule (by omega) (by omega),show 219-(219-i.val)=i.val by omega,queried]
  rfl

theorem sub_mask (h : n≤116) : fee i n ⊆ mask i := by
  intro p m
  obtain ⟨⟨k,_,e⟩,c⟩ := (mem_fee h).mp m
  exact mem_mask.mpr ⟨zone_iff.mpr ⟨k,e⟩,c⟩

theorem incurs (h : n≤116) : Window (inc i n).toState i n := by
  apply (phase_prefix (i:=i) (b:=black (fee i n)) (n:=n)).mpr
  intro k l
  apply Bool.eq_iff_iff.mpr
  unfold black
  rw [decide_eq_true_eq,mem_fee h]
  exact and_iff_right ⟨k,l,rfl⟩

theorem necessary (h : n≤116) (a : Window (shape i ps).toState i n) : fee i n ⊆ ps := by
  have cmp := (phase_prefix (i:=i) (b:=black ps) (n:=n)).mp a
  intro p m
  obtain ⟨⟨k,l,e⟩,c⟩ := (mem_fee h).mp m
  have d := cmp k l
  rw [e] at d
  exact of_decide_eq_true (d.trans c)

theorem Window.change (h : Window s i n) (r : Direction) (v : Point) :
    Window (translate v (rotateState r s)) i n := by
  intro k l
  rw [translate_readColor,rotate_readColor]
  exact h k l

theorem Window.lower (h : Window f.toState i n) (le : n≤116) : cost i n≤f.black.length := by
  obtain ⟨r,v,ps,len,e⟩ := Fuse.normalize f i
  have a := h.change r v
  rw [e] at a
  rw [←len]
  exact (fee_nodup i n).length_le_of_subset (necessary le a)

theorem Window.shorten {m : Nat} (h : Window s i n) (a : m≤n) : Window s i m :=
  fun k l => h k (by omega)

private theorem exact_list {xs ys : List Point} (d : xs.Nodup) (a : xs ⊆ ys)
    (l : ys.length≤xs.length) : black ys=black xs := by
  have b : ys ⊆ xs := by
    intro q m
    apply Classical.byContradiction
    intro e
    have nd : (q::xs).Nodup := List.nodup_cons.mpr ⟨e,d⟩
    have k : q::xs ⊆ ys := by
      intro p t
      rcases List.mem_cons.mp t with rfl|u
      · exact m
      exact a u
    have g := nd.length_le_of_subset k
    rw [List.length_cons] at g
    omega
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [black,decide_eq_true_eq]
  exact ⟨fun m => b m,fun m => a m⟩

theorem Window.paid (h : Window f.toState i n) (le : n≤116)
    (cap : f.black.length≤cost i n) (all : (mask i).length≤cost i n) :
    Signal f.toState i := by
  obtain ⟨r,v,ps,len,e⟩ := Fuse.normalize f i
  have a := h.change r v
  rw [e] at a
  have eq := exact_list (fee_nodup i n) (necessary le a) (by rw [len];exact cap)
  have seed := exact_list (fee_nodup i n) (sub_mask le) all
  have g : Signal (shape i ps).toState i := by
    change Reads i (black ps)
    rw [eq,←seed]
    exact base_reads i
  rw [←e] at g
  intro k
  have c := g k
  rw [translate_readColor,rotate_readColor] at c
  exact c

#print axioms fee_nodup
#print axioms mem_fee
#print axioms sub_mask
#print axioms incurs
#print axioms necessary
#print axioms Window.lower
#print axioms Window.paid
end LangtonsAnt.Pigment.Meter
