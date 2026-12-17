import SnowFareSearch
import SnowBeacon

/-!
# Realizing a finite tape with exactly B initial marks

A valid read prefix determines the color at each first query.
Its canonical seed contains all and only the required black sites.
The extra marks for an exact, rather than upper, budget are placed
strictly east of the entire queried region. No assumption on a
future continuation is made.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Quay
open Survey Review Winding.Fare.Word

def extra (d : Int) (bs : List Point) : Nat → List Point
  | 0 => bs
  | k+1 => (d+k+1,0)::extra d bs k

def zone (xs : List Bool) : Int := ↑(xs.length/2)

def paint (B : Nat) (xs : List Bool) : FiniteState :=
  ⟨extra (zone xs) (seed xs).black (B-ink xs),(0,0),.north⟩

def Legal (B R : Nat) (xs : List Bool) : Prop :=
  parity xs=true ∧ ink xs≤B ∧ xs.length≤volume xs+R

variable {xs ys : List Bool} {B R N M : Nat} {d : Int} {bs : List Point}

theorem extend (hd : bs.Nodup) (hb : ∀ p∈bs, p.1≤d) (k : Nat) :
    (extra d bs k).Nodup ∧ (extra d bs k).length=bs.length+k ∧
    (∀ p∈extra d bs k, p.1≤d+k) ∧
    (∀ p : Point, p.1≤d → (p∈extra d bs k ↔ p∈bs)) := by
  induction k with
  | zero =>
    refine ⟨hd,rfl,?_,fun _ _ => .rfl⟩
    intro p hp
    have := hb p hp
    omega
  | succ k ih =>
    obtain ⟨hh,hl,hu,he⟩ := ih
    rw [extra,List.nodup_cons,List.length_cons,hl]
    refine ⟨⟨?_,hh⟩,by omega,?_,?_⟩
    · intro h
      have hh : d+k+1≤d+k := hu _ h
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · change d+k+1≤d+↑(k+1)
        omega
      have := hu p hp
      omega
    intro p hp
    have hn : p≠(d+k+1,0) := by
      rintro rfl
      change d+k+1≤d at hp
      omega
    simp only [List.mem_cons,hn,false_or,he p hp]

theorem ceiling (xs : List Bool) (i : Nat) (hi : i<xs.length) :
    (run (seed xs).toState i).pos.1≤zone xs := by
  have hh := (Chord.Tripod.close (seed xs).toState (T:=0) (P:=xs.length) (i:=0)
    (j:=i) (by omega) (by omega) (by omega) (by omega)).1
  have ht := Int.le_trans (Chord.mag_ge _) hh
  change (run (seed xs).toState i).pos.1-0≤↑(xs.length/2) at ht
  unfold zone
  omega

theorem marks (h : parity xs=true) (B : Nat) :
    (paint B xs).black.Nodup ∧ (paint B xs).black.length=ink xs+(B-ink xs) ∧
    ∀ p : Point, p.1≤zone xs → (p∈(paint B xs).black ↔ p∈(seed xs).black) := by
  have hb (p : Point) (hp : p∈(seed xs).black) : p.1≤zone xs := by
    obtain ⟨i,hi,rfl⟩ := covered h p hp
    exact ceiling xs i hi
  obtain ⟨hc,hl,_,he⟩ := extend (nodup xs) hb (B-ink xs)
  exact ⟨hc,hl,he⟩

theorem same (h : parity xs=true) (B : Nat) :
    Same (seed xs).toState (paint B xs).toState xs.length := by
  apply (same_iff (s:=(seed xs).toState) (t:=(paint B xs).toState) ⟨rfl,rfl⟩).mpr
  intro i hi
  let p := (run (seed xs).toState i).pos
  change decide (p∈(seed xs).black)=decide (p∈(paint B xs).black)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ((marks h B).2.2 p (ceiling xs i hi)).symm

theorem pose (h : parity xs=true) (B : Nat) (i : Nat) (hi : i≤xs.length) :
    Footprint.Match (run (seed xs).toState i) (run (paint B xs).toState i) := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have hp := ih (by omega)
    have he := same h B i (by omega)
    unfold readColor at he
    rw [←hp.1] at he
    exact Footprint.advance hp he

theorem unused_extra (h : parity xs=true) {z : Point} (hm : z∈(paint B xs).black)
    (he : z∉(seed xs).black) : ¬Seen (paint B xs).toState xs.length z := by
  rintro ⟨i,hi,rfl⟩
  have ht := ceiling xs i hi
  rw [(pose h B i (by omega)).1] at ht
  exact he (((marks h B).2.2 _ ht).mp hm)

theorem paints (h : parity xs=true) (B : Nat) : Shows (paint B xs).toState xs := by
  intro i hi
  rw [build h i hi,same h B i hi]

theorem Legal.realize (h : Legal B R xs) :
    let f := paint B xs
    f.black.Nodup ∧ f.black.length=B ∧ Shows f.toState xs ∧
      reach f.toState xs.length=volume xs ∧ xs.length≤reach f.toState xs.length+R := by
  obtain ⟨hp,hi,hr⟩ := h
  obtain ⟨hd,hl,_⟩ := marks hp B
  have ht := paints hp B
  have hv := (counts ht).1
  have hb : (paint B xs).black.length=B := by omega
  have hq : xs.length≤reach (paint B xs).toState xs.length+R := by omega
  exact ⟨hd,hb,ht,hv.symm,hq⟩

theorem accept {f : FiniteState} (hb : f.black.length=B)
    (hx : Shows f.toState xs) (hr : xs.length≤reach f.toState xs.length+R) :
    Legal B R xs := by
  have ht := charge (s:=f.toState) (ps:=f.black) (fun _ h => of_decide_eq_true h) xs.length
  obtain ⟨hv,hi⟩ := counts hx
  exact ⟨accepts hx,by omega,by omega⟩

theorem legal_iff : Legal B R xs ↔ ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
    Shows f.toState xs ∧ xs.length≤reach f.toState xs.length+R := by
  constructor
  · intro h
    obtain ⟨hd,hb,hx,_,hr⟩ := h.realize
    exact ⟨paint B xs,hd,hb,hx,hr⟩
  rintro ⟨f,_,hb,hx,hr⟩
  exact accept hb hx hr

theorem Legal.initial (h : Legal B R (xs++ys)) : Legal B R xs := by
  obtain ⟨f,_,hb,hx,hr⟩ := legal_iff.mp h
  have hi : Shows f.toState xs := by
    intro i hi
    have he := hx i (by simp;omega)
    rwa [List.getElem?_append_left hi] at he
  have := Harbor.truncate f.toState xs.length (xs++ys).length
  rw [List.length_append] at hr this
  exact accept hb hi (by omega)

#print axioms extend
#print axioms ceiling
#print axioms marks
#print axioms same
#print axioms pose
#print axioms unused_extra
#print axioms paints
#print axioms Legal.realize
#print axioms accept
#print axioms legal_iff
#print axioms Legal.initial
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Quay
