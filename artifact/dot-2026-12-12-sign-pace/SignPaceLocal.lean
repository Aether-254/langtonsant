import SignTracePrice

/-!
# Local lower bound on retained chronological travel

A return-free band of gaps (W,n] prices every route on any window of
length ≤n starting after the cut. An actual stable read limit, unlike
the source, has the same return ceiling across all window lengths.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Pace

open Bilateral Bilateral.Active Price

variable {s z : State} {P T U W A R a b i j m n t K : Nat} {xs : List Nat}

def Band (s : State) (R W n : Nat) :=
  ∀ i j, R≤i → i≤j → j-i≤n → site s i=site s j → j-i≤W

def Ceiling (s : State) (W : Nat) :=
  ∀ i j, i≤j → site s i=site s j → j-i≤W

theorem band (h : Stable s P) (hp : 0<P) (hc : Core s P U W) (n : Nat) :
    ∃ R, U≤R ∧ Band s R W n := by
  obtain ⟨V,hv⟩ := desert h hp hc n
  refine ⟨max U V,by omega,?_⟩
  intro i j hi hj ht he
  apply Nat.le_of_not_lt
  intro hu
  apply hv i (j-i) (by omega) hu ht
  rw [Hit,Delta.Same,Nat.add_sub_cancel' hj]
  exact he.symm

theorem ceiling (h : Stable s P) (hp : 0<P) (hc : Core s P U W)
    (hz : Cluster s z) : Ceiling z W := by
  obtain ⟨r,hr⟩ := label hp hz
  intro i j hi he
  by_cases hd : 0<j-i
  · apply hc.bound ((r+i)%P) (j-i)
    apply (hr.hit h i hd).mp
    rw [Hit,Delta.Same,Nat.add_sub_cancel' hi]
    exact he.symm
  omega

theorem Band.retained (h : Band s R W n) (ha : R≤a) (ht : t-a≤n)
    (hx : Trace s a t xs) : t-a≤(W+1)*xs.length+W := by
  induction xs generalizing a with
  | nil =>
    have he := h a t ha hx.ordered ht hx.path
    simpa using he
  | cons i xs ih =>
    obtain ⟨hi,hj,he,hh⟩ := Price.tail hx
    have hu := h a i ha hi (by omega) he
    have hv := ih (by omega : R≤i+1) (by omega) hh
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem Band.bill (h : Band s R W n) (ha : R≤a) (hb : a≤b) (ht : b≤t)
    (hn : t-a≤n) : t-b≤(W+1)*Price.bill s a b t+W := by
  obtain ⟨p,ys,hp,hp',hr,hl⟩ := Price.attained s hb (Nat.le_trans hb ht)
  have hh := h.retained (by omega : R≤p) (by omega) hr
  rw [hl] at hh
  omega

theorem Ceiling.bill (h : Ceiling z W) (ha : a≤b) (hb : b≤t) :
    t-b≤(W+1)*Price.bill z a b t+W := by
  have hh : Band z a W (t-a) := fun i j _ hi _ => h i j hi
  exact hh.bill (Nat.le_refl _) ha hb (Nat.le_refl _)

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Pace
