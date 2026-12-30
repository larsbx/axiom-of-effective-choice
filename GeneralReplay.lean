import GeneralControls

open AEC.RootCert AEC.RootCert.Tests

def main : IO Unit := do
  let low : Code := [-2,0]
  let p : Equation := [[-3],[],[1]]
  let b : Exclusion := (1,[1,0,-10,0],[1,0,-10,0,1],1,[0,2,-2,4])
  let q : Equation := [[-7,0,6],[0,4],[1]]
  let r : Equation := [[10,0,1],[0,4]]
  let proof : GeneralProof := ([],[b],q,r)
  unless verifyGeneral low p proof do throw <| IO.userError "quartic rejected"
  for bad in [([],[(0,b.2)],q,r), ([],[b],[],r), ([],[b],q,[])] do
    if verifyGeneral low p bad then throw <| IO.userError "altered quartic accepted"
  unless (select low p [.inl ([],[]),.inr proof] valid_two).isNone do
    throw <| IO.userError "expected absence"
  unless select low [[0,-1],[1]] [.inl ([],[]),.inl ([0,1],[])] valid_two == some ([0,1],[]) do
    throw <| IO.userError "expected the marked root"
  unless (select low [] [] valid_two).isSome do throw <| IO.userError "zero equation missed"
  IO.println "General search passed. Quartic exclusion, three mutations, local hit and unhinted zero."
