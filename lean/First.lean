import Prefix
namespace Prefix

-- Exhaustive finite table. The general transfer argument is in Prefix.
theorem coverage : ([2,3,4,5,6,7] : List Nat).all
    (fun n => covered (networks n) (lin n)) = true := by native_decide

theorem throughSeven (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 7)
    (a : List Int) (D : Int) (b : Nat) :
    attainable (networks n) a D b ↔ attainable (lin n) a D b := by
  have e : n ∈ [2,3,4,5,6,7] := by simp; omega
  exact exactOf (List.all_eq_true.mp coverage n e) a D b

def arrivals : List Int := [5,4,3,2,0,0,1,6]
def test (b : Nat) (p : Plan) :=
  decide (p.gates.length ≤ b) && fits p.h (allowances arrivals 7)

def exactCost (space : List Plan) (a : List Int) (D : Int) (b : Nat) :=
  attainable space a D b ∧ ¬ attainable space a D (b-1)

theorem test_spec (ps : List Plan) (b : Nat) :
    ps.any (test b) = true ↔ attainable ps arrivals 7 b := by
  simp only [List.any_eq_true, test, Bool.and_eq_true, decide_eq_true_eq, attainable]

-- Process one last row at a time to avoid retaining width-eight matrices.
def finish (m : Matrix) := (extend 7 m 7 [0] [] m.out.gates).map Matrix.out
def possible (b : Nat) := (matrices 7).any fun m => (finish m).any (test b)

theorem possible_spec (b : Nat) :
    possible b = true ↔ attainable (networks 8) arrivals 7 b := by
  rw [← test_spec]
  unfold networks possible
  rw [show matrices 8 = (matrices 7).flatMap (fun m => extend 7 m 7 [0] [] m.out.gates) from matrices.eq_2 7]
  simp only [List.any_eq_true,finish,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨m,hm,p,⟨k,hk,rfl⟩,hp⟩
    exact ⟨_,⟨k,⟨m,hm,hk⟩,rfl⟩,hp⟩
  rintro ⟨p,⟨k,⟨m,hm,hk⟩,rfl⟩,hp⟩
  exact ⟨m,hm,_,⟨k,hk,rfl⟩,hp⟩

theorem atEight :
    exactCost (networks 8) arrivals 7 14 ∧ exactCost (lin 8) arrivals 7 15 := by
  have check : possible 14 = true ∧ possible 13 = false ∧
      (lin 8).any (test 15) = true ∧ (lin 8).any (test 14) = false := by native_decide
  obtain ⟨a,b,c,d⟩ := check
  exact ⟨⟨(possible_spec 14).mp a,fun e => Bool.false_ne_true (b.symm.trans ((possible_spec 13).mpr e))⟩,
    ⟨(test_spec _ 15).mp c,fun e => Bool.false_ne_true (d.symm.trans ((test_spec _ 14).mpr e))⟩⟩

theorem firstFailure :
    (∀ n, 2 ≤ n → n < 8 → ∀ a D b,
       attainable (networks n) a D b ↔ attainable (lin n) a D b) ∧
    (attainable (networks 8) arrivals 7 14 ∧ ¬attainable (lin 8) arrivals 7 14) :=
  ⟨fun n l h => throughSeven n l (by omega), atEight.1.1, atEight.2.2⟩
#print axioms transfer
#print axioms exactOf
#print axioms coverage
#print axioms throughSeven
#print axioms atEight
#print axioms firstFailure
end Prefix

-- Reports for the remaining results.
#print axioms Prefix.test_spec
#print axioms Prefix.possible_spec
