import BasinGridTurn

/-!
# Overlap and separation on the escaping side

Neighboring columns share a height because the head crosses that
edge. Columns eight apart cannot share a height. Thus disjointness
at stride eight has one direction: reversing it would require a
change of at least sixteen, but the two ends can move by at most
seven each. The sign only changes coordinates on the occupied set;
we never assume reflection preserves the turn rule.
-/
namespace LangtonsAnt.Basin.Grid

def sign (q : Bool) (y : Int) := if q then -y else y

def At (s : State) (q : Bool) (x y : Int) := Seen s x (sign q y)

structure Slabs (s : State) (q : Bool) (A : Int) (b : Int → Int) : Prop where
  origin : s.pos.1<A
  tiles : ∀ x, A≤x → ∀ y, At s q x y ↔ b x≤y ∧ y≤b x+7
  near : ∀ x, A≤x → b x-7≤b (x+1) ∧ b (x+1)≤b x+7
  apart : ∀ x z, A≤x → x+8≤z → b z≤b x-8 ∨ b x+8≤b z

def Drops (A : Int) (b : Int → Int) := ∀ x, A≤x → b (x+8)≤b x-8

variable {s : State} {A x y z : Int} {q : Bool} {b : Int → Int}

theorem sign_twice (q : Bool) (y : Int) : sign q (sign q y)=y := by
  cases q <;> simp [sign]

theorem East.overlap (he : East s) (hx : s.pos.1<x) :
    ∃ y, Seen s x y ∧ Seen s (x+1) y := by
  obtain ⟨N,hn⟩ := he (x+1)
  obtain ⟨n,_,hm,hp⟩ := Spray.crossing (by omega : s.pos.1<x+1) hn
  have hz : n≠0 := by intro h;rw [h,run_zero] at hm;omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hh := hp i (by omega)
  have eq : (run s i).pos.1=x ∧ (run s (i+1)).pos.2=(run s i).pos.2 := by
    simp only [run_succ,step] at hm ⊢
    cases h : turn ((run s i).board (run s i).pos) (run s i).dir <;>
      simp only [h,move] at hm ⊢ <;> first | omega | exact ⟨by omega,True.intro⟩
  exact ⟨_,⟨i,Prod.ext eq.1 rfl⟩,⟨i+1,Prod.ext hm eq.2⟩⟩

theorem Narrow.slabs (h : Narrow s) (he : East s) (hs : s.pos.1<A)
    (ht : ∀ x, A≤x → ∀ y, At s q x y ↔ b x≤y ∧ y≤b x+7) :
    Slabs s q A b := by
  refine ⟨hs,ht,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hz⟩ := he.overlap (by omega : s.pos.1<x)
    have h0 : At s q x (sign q y) := by unfold At;rw [sign_twice];exact hy
    have h1 : At s q (x+1) (sign q y) := by unfold At;rw [sign_twice];exact hz
    have := (ht _ hx _).mp h0
    have := (ht _ (by omega) _).mp h1
    omega
  · intro x z hx hz
    by_cases hn : b z≤b x-8
    · exact .inl hn
    right
    by_cases hm : b x+8≤b z
    · exact hm
    have h0 := (ht x hx (max (b x) (b z))).mpr (by omega)
    have h1 := (ht z (by omega) (max (b x) (b z))).mpr (by omega)
    have := h.horizontal h0 h1
    omega

theorem Slabs.coherent (h : Slabs s q A b) (h0 : b (A+8)≤b A-8) :
    Drops A b := by
  suffices hh : ∀ n : Nat, b (A+n+8)≤b (A+n)-8 by
    intro x hx
    have := hh (x-A).toNat
    rwa [show A+(x-A).toNat=x by omega] at this
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h1 := h.near (A+n) (by omega)
    have h2 := h.near (A+n+8) (by omega)
    have h3 := h.apart (A+n+1) (A+n+1+8) (by omega) (by omega)
    rw [show A+n+8+1=A+n+1+8 by omega] at h2
    rw [show A+(n.succ:Int)=A+n+1 by omega]
    omega

theorem Narrow.sign_choice (h : Narrow s) (o : Oct.Checked)
    (hf : FiniteSupport s.board) (he : East s) :
    ∃ (q : Bool) (A : Int) (b : Int → Int), Slabs s q A b ∧ Drops A b := by
  obtain ⟨A,hs,ht⟩ := h.complete o hf he
  have ht' (x : Int) : Tile (Seen s (max A x)) := ht _ (Int.le_max_left _ _)
  let b := fun x => Classical.choose (ht' x)
  have hb (x : Int) (hx : A≤x) (y : Int) : Seen s x y ↔ b x≤y ∧ y≤b x+7 := by
    have hh : Seen s (max A x) y ↔ b x≤y ∧ y≤b x+7 := Classical.choose_spec (ht' x) y
    rwa [Int.max_eq_right hx] at hh
  have hi : Slabs s false A b := h.slabs he hs hb
  rcases hi.apart A (A+8) (Int.le_refl _) (Int.le_refl _) with hd|hd
  · exact ⟨false,A,b,hi,hi.coherent hd⟩
  let c := fun x => -b x-7
  have hj : Slabs s true A c := by
    apply h.slabs he hs
    intro x hx y
    change Seen s x (-y) ↔ _
    rw [hb x hx]
    unfold c;omega
  exact ⟨true,A,c,hj,hj.coherent (by unfold c;omega)⟩

end LangtonsAnt.Basin.Grid
