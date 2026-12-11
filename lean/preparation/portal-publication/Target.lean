import Mathlib

def wishpool_target_prop : Prop :=
  let terminal : Bool → Bool → Nat × Nat := fun _ _ => (0, 0)
  let outcome := fun (moves : List Nat) (convention : Bool × Bool) (heap : Nat) =>
    let history := Nat.rec (motive := fun _ => Array (Bool → Bool → Nat × Nat))
      Array.empty
      (fun currentHeap previous =>
        previous.push (fun moverFriendly opponentFriendly =>
          moves.foldl (fun (best : Nat × Nat) move =>
            if 0 < move ∧ move ≤ currentHeap then
              let continuation := (previous.getD (currentHeap - move) terminal)
                opponentFriendly moverFriendly
              let candidate := (move + continuation.2, continuation.1)
              if best.1 < candidate.1 then candidate
              else if candidate.1 < best.1 then best
              else if moverFriendly then (best.1, max best.2 candidate.2)
              else (best.1, min best.2 candidate.2)
            else best) (0, 0)))
      (heap + 1)
    (history.getD heap terminal) convention.1 convention.2
  let discrepancy := fun (moves : List Nat) (source target : Bool × Bool) (heap : Nat) =>
    let before := outcome moves source heap
    let after := outcome moves target heap
    (Int.ofNat after.1 - Int.ofNat before.1, Int.ofNat after.2 - Int.ofNat before.2)
  ∀ (moves : List Nat), moves ≠ [] → (∀ move ∈ moves, 0 < move) → moves.Nodup →
    ∀ (source target : Bool × Bool), ∃ threshold : Nat, ∀ heap : Nat, threshold ≤ heap →
      discrepancy moves source target (heap + 2 * moves.foldl max 0) =
        discrepancy moves source target heap
