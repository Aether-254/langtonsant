import SignTracePhase

/-!
# Finite reference contacts with an explicit count

After a P-periodic start each fixed site has at most 2P query
times. Two, not four, directions suffice at one site on an orbit.
The following list covers all contacts, not just a finite prefix.
-/

namespace LangtonsAnt.SignTrace

abbrev Ticket := Point × Bool × Nat

def cards (X : List Point) (P : Nat) : List Ticket :=
  X.flatMap fun p =>
    (List.range P).map (fun i => (p,false,i)) ++
    (List.range P).map (fun i => (p,true,i))

variable {R : Board} {s : State} {T P i : Nat} {X : List Point}

theorem length_cards (X : List Point) (P : Nat) :
    (cards X P).length=2*P*X.length := by
  induction X with
  | nil => simp [cards]
  | cons p X ih =>
    rw [cards,List.flatMap_cons,List.length_append,←cards,ih,List.length_cons,Nat.mul_succ]
    simp only [List.length_append,List.length_map,List.length_range]
    omega

theorem covered (hp : 0<P) :
    ticket s P i∈cards X P ↔ (run s i).pos∈X := by
  constructor
  · intro hh
    obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hh
    rcases List.mem_append.mp hq with ha|ha <;>
      obtain ⟨j,_,he⟩ := List.mem_map.mp ha <;>
      exact (show p=(run s i).pos from congrArg (fun z : Ticket => z.1) he) ▸ hp
  intro hx
  refine List.mem_flatMap.mpr ⟨_,hx,List.mem_append.mpr ?_⟩
  have hi := List.mem_range.mpr (Nat.mod_lt i hp)
  unfold ticket
  cases sign (run s i).dir
  · exact Or.inl (List.mem_map.mpr ⟨_,hi,rfl⟩)
  exact Or.inr (List.mem_map.mpr ⟨_,hi,rfl⟩)

theorem inverse (h : Repeats (signal R s) T P) (D : List Ticket) :
    ∃ I : List Nat, I.length≤D.length ∧
      ∀ i, i∈I ↔ T≤i ∧ ticket s P i∈D := by
  induction D with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons v D ih =>
    obtain ⟨I,hl,he⟩ := ih
    by_cases hv : ∃ i, T≤i ∧ ticket s P i=v
    · obtain ⟨j,hj,hv⟩ := hv
      refine ⟨j::I,Nat.succ_le_succ hl,?_⟩
      intro i
      rw [List.mem_cons,List.mem_cons,he]
      constructor
      · rintro (rfl|⟨hi,hi'⟩)
        · exact ⟨hj,Or.inl hv⟩
        exact ⟨hi,Or.inr hi'⟩
      rintro ⟨hi,hh|hh⟩
      · exact Or.inl (injective h hi hj (hh.trans hv.symm))
      exact Or.inr ⟨hi,hh⟩
    refine ⟨I,Nat.le_trans hl (Nat.le_succ _),?_⟩
    intro i
    rw [he,List.mem_cons]
    exact ⟨fun h => ⟨h.1,Or.inr h.2⟩,fun h =>
      ⟨h.1,h.2.resolve_left (fun heq => hv ⟨i,h.1,heq⟩)⟩⟩

theorem contacts (h : Repeats (signal R s) T P) (hp : 0<P) (X : List Point) :
    ∃ I : List Nat, I.length≤2*P*X.length ∧
      ∀ i, i∈I ↔ T≤i ∧ (run s i).pos∈X := by
  obtain ⟨I,hl,he⟩ := inverse h (cards X P)
  rw [length_cards] at hl
  exact ⟨I,hl,fun i => by rw [he,covered hp]⟩

theorem tail (h : Repeats (signal R s) T P) (hp : 0<P) (X : List Point) :
    ∃ U, T≤U ∧ ∀ i, U≤i → (run s i).pos∉X := by
  obtain ⟨I,_,he⟩ := contacts h hp X
  by_cases hz : I=[]
  · refine ⟨T,Nat.le_refl _,?_⟩
    intro i hi hx
    have hh := (he i).mpr ⟨hi,hx⟩
    simp [hz] at hh
  refine ⟨T+I.max hz+1,by omega,?_⟩
  intro i hi hx
  have hm := (he i).mpr ⟨by omega,hx⟩
  have : i≤I.max hz := List.le_max_of_mem hm
  omega

end LangtonsAnt.SignTrace
